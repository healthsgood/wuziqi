import Wuziqi.Spec
import Wuziqi.Pairing
import Wuziqi.ErdosSelfridge

/-!
# Wuziqi.DrawCert — General Sound Draw-Proof Certificate Checker (Pairing + Erdős–Selfridge)

A tiny, kernel-verified certificate format proving `¬ Wins defPlayer.opp b defPlayer`:
- `esLeaf`: `esSum b defPlayer < 32` (discharged by `ErdosSelfridge.es_prevents_win`).
- `pairLeaf P`: valid static pairing `P` (discharged by `Pairing.pairing_prevents_win`).
- `defMove d child`: `defPlayer` plays empty cell `d`, then `child` handles ALL legal
  replies `m` of `defPlayer.opp` without letting `defPlayer.opp` win immediately.
- `oppAll fallback overrides`: on `defPlayer.opp`'s turn, for every empty cell `m`,
  use the matching override certificate (if any) or `fallback` (evaluated on `b.set m opp`),
  proving `¬ WonBy (b.set m opp) opp` and `¬ Wins opp ((b.set m opp)) defPlayer`.

Note: Zero `sorry`, zero `native_decide` — pure Lean 4 kernel!
-/

namespace Wuziqi

namespace DrawCert

open ErdosSelfridge Pairing

/-- Certificate proving `¬ Wins defPlayer.opp b defPlayer` (on `defPlayer`'s turn),
    or `¬ Wins defPlayer.opp b defPlayer.opp` (on `defPlayer.opp`'s turn). -/
inductive DefCert (n : Nat) where
  | esLeaf : DefCert n
  | pairLeaf (P : Pairing n) : DefCert n
  | stepPair (d : Pos n) (P : Pairing n) : DefCert n
  | step (d : Pos n) (replies : List (Pos n × DefCert n)) (fallback : DefCert n) : DefCert n
  | oppNode (replies : List (Pos n × DefCert n)) (fallback : DefCert n) : DefCert n

/-- Lookup a cell in an override list. -/
def lookupCert {n : Nat} (m : Pos n) : List (Pos n × DefCert n) → Option (DefCert n)
  | [] => none
  | (k, c) :: rest => if k = m then some c else lookupCert m rest

/-- Decidable check for `¬ WonBy b p`. -/
def notWonBool {n : Nat} (b : Board n) (p : Player) : Bool :=
  !(wonByBool b p)

theorem notWonBool_iff {n : Nat} (b : Board n) (p : Player) :
    notWonBool b p = true ↔ ¬ WonBy b p := by
  simp only [notWonBool, Bool.not_eq_true', Bool.eq_false_iff, not_congr (wonByBool_iff b p)]

/-- Fuel-based executable checker for `DefCert` (on `defPlayer`'s turn for `esLeaf`/`step`,
    `defPlayer.opp`'s turn for `oppNode`, either turn for `pairLeaf`). -/
def checkDef {n : Nat} (fuel : Nat) (b : Board n) (defPlayer : Player) : DefCert n → Bool
  | .esLeaf => decide (esSum b defPlayer < 32)
  | .pairLeaf P => validBool b defPlayer P
  | .stepPair d P => notWonBool b defPlayer.opp && decide (b d = none) && validBool (b.set d defPlayer) defPlayer P
  | .step d replies fallback =>
    match fuel with
    | 0 => false
    | f + 1 =>
      notWonBool b defPlayer.opp &&
      decide (b d = none) &&
      let b1 := b.set d defPlayer
      let empties := (allPos n).filter fun m => (b1 m).isNone
      if empties.isEmpty then
        notWonBool b1 defPlayer.opp
      else
        empties.all fun m =>
          let b2 := b1.set m defPlayer.opp
          notWonBool b2 defPlayer.opp &&
          match lookupCert m replies with
          | some c => checkDef f b2 defPlayer c
          | none => checkDef f b2 defPlayer fallback
  | .oppNode _ _ => false

/-- Checker for `defPlayer.opp`'s turn (used when `1.B p₀` has already been played and
    we prove `¬ Wins .white (empty.set p₀ .black) .white`). -/
def checkOpp {n : Nat} (fuel : Nat) (b : Board n) (defPlayer : Player) : DefCert n → Bool
  | .pairLeaf P => validBool b defPlayer P
  | .oppNode replies fallback =>
    match fuel with
    | 0 => false
    | f + 1 =>
      notWonBool b defPlayer.opp &&
      let empties := (allPos n).filter fun m => (b m).isNone
      empties.all fun m =>
        let b1 := b.set m defPlayer.opp
        notWonBool b1 defPlayer.opp &&
        match lookupCert m replies with
        | some c => checkDef f b1 defPlayer c
        | none => checkDef f b1 defPlayer fallback
  | _ => false

private theorem wins_def_cases' {n : Nat} {defPlayer : Player} {b : Board n}
    (h : Wins defPlayer.opp b defPlayer) :
    WonBy b defPlayer.opp ∨ ((∃ m, b m = none) ∧ ∀ d, b d = none → Wins defPlayer.opp (b.set d defPlayer) defPlayer.opp) := by
  cases defPlayer <;> cases h
  case black.now hw _ => exact Or.inl hw
  case black.step_opp _ _ hex hall => exact Or.inr ⟨hex, hall⟩
  case white.now hw _ => exact Or.inl hw
  case white.step_opp _ _ hex hall => exact Or.inr ⟨hex, hall⟩

private theorem wins_target_cases' {n : Nat} {target : Player} {b : Board n}
    (h : Wins target b target) :
    WonBy b target ∨ (∃ m, b m = none ∧ Wins target (b.set m target) target.opp) := by
  cases target <;> cases h
  case black.now hw _ => exact Or.inl hw
  case black.step_target m _ hm hsub => exact Or.inr ⟨m, hm, hsub⟩
  case white.now hw _ => exact Or.inl hw
  case white.step_target m _ hm hsub => exact Or.inr ⟨m, hm, hsub⟩

/-- Soundness of `checkDef`: if it returns `true`, `defPlayer.opp` cannot force a win
    from `b` with `defPlayer` to move! -/
theorem checkDef_sound {n : Nat} (fuel : Nat) (b : Board n) (defPlayer : Player) (cert : DefCert n)
    (h : checkDef fuel b defPlayer cert = true) :
    ¬ Wins defPlayer.opp b defPlayer := by
  induction fuel generalizing b cert with
  | zero =>
    cases cert with
    | esLeaf =>
      simp only [checkDef, decide_eq_true_eq] at h
      exact es_prevents_win b defPlayer h
    | pairLeaf P =>
      simp only [checkDef, validBool_iff] at h
      exact pairing_prevents_win h
    | stepPair d P =>
      simp only [checkDef, Bool.and_eq_true, notWonBool_iff, decide_eq_true_eq, validBool_iff] at h
      intro hw
      rcases wins_def_cases' hw with hwin | ⟨_, hall⟩
      · exact h.1.1 hwin
      · exact pairing_prevents_win h.2 (hall d h.1.2)
    | step d rs fb => simp [checkDef] at h
    | oppNode rs fb => simp [checkDef] at h
  | succ f ih =>
    cases cert with
    | esLeaf =>
      simp only [checkDef, decide_eq_true_eq] at h
      exact es_prevents_win b defPlayer h
    | pairLeaf P =>
      simp only [checkDef, validBool_iff] at h
      exact pairing_prevents_win h
    | stepPair d P =>
      simp only [checkDef, Bool.and_eq_true, notWonBool_iff, decide_eq_true_eq, validBool_iff] at h
      intro hw
      rcases wins_def_cases' hw with hwin | ⟨_, hall⟩
      · exact h.1.1 hwin
      · exact pairing_prevents_win h.2 (hall d h.1.2)
    | oppNode rs fb => simp [checkDef] at h
    | step d replies fallback =>
      simp only [checkDef, Bool.and_eq_true, decide_eq_true_eq, notWonBool_iff] at h
      obtain ⟨⟨hnow, hd⟩, hrest⟩ := h
      intro hw
      rcases wins_def_cases' hw with hwin | ⟨_, hall⟩
      · exact hnow hwin
      · have hsub := hall d hd
        let empties := (allPos n).filter fun m => ((b.set d defPlayer) m).isNone
        by_cases hemp : empties.isEmpty = true
        · rw [ite_eq_left hemp] at hrest
          simp only [notWonBool_iff] at hrest
          rcases wins_target_cases' hsub with hwin1 | ⟨m, hm, _⟩
          · exact hrest hwin1
          · have hmem : m ∈ empties := List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩
            have hnil : empties = [] := by
              cases hlist : empties with
              | nil => rfl
              | cons _ _ => simp [hlist] at hemp
            rw [hnil] at hmem; cases hmem
        · rw [ite_eq_right hemp] at hrest
          simp only [List.all_eq_true] at hrest
          rcases wins_target_cases' hsub with hwin1 | ⟨m, hm, hwin_next⟩
          · cases hlist : empties with
            | nil => exact hemp (by simp [hlist])
            | cons m0 ms =>
              have hmem0 : m0 ∈ empties := by rw [hlist]; exact List.mem_cons_self
              have hcheck0 := hrest m0 hmem0
              have hm0_none : (b.set d defPlayer) m0 = none := by
                have := (List.mem_filter.mp hmem0).2
                cases hval : (b.set d defPlayer) m0 <;> simp [hval] at this ⊢
              have hwin2 : WonBy ((b.set d defPlayer).set m0 defPlayer.opp) defPlayer.opp := by
                rcases hwin1 with ⟨w, hwf⟩
                refine ⟨w, fun k => ?_⟩
                have hne' : w.cell k ≠ m0 := fun heq => by
                  have := hwf k; rw [heq, hm0_none] at this; cases this
                rw [Board.set_ne _ _ hne']; exact hwf k
              simp only [Bool.and_eq_true, notWonBool_iff] at hcheck0
              exact hcheck0.1 hwin2
          · have hmem : m ∈ empties := List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩
            have hcm := hrest m hmem
            simp only [Bool.and_eq_true] at hcm
            have hwn : ¬ Wins defPlayer.opp ((b.set d defPlayer).set m defPlayer.opp) defPlayer := by
              cases hlk : lookupCert m replies with
              | some c =>
                rw [hlk] at hcm
                exact ih _ c hcm.2
              | none =>
                rw [hlk] at hcm
                exact ih _ fallback hcm.2
            exact hwn (by simpa [Player.opp_opp] using hwin_next)

/-- Soundness of `checkOpp`: proves `¬ Wins defPlayer.opp b defPlayer.opp`. -/
theorem checkOpp_sound {n : Nat} (fuel : Nat) (b : Board n) (defPlayer : Player) (cert : DefCert n)
    (h : checkOpp fuel b defPlayer cert = true) :
    ¬ Wins defPlayer.opp b defPlayer.opp := by
  cases cert with
  | pairLeaf P =>
    simp only [checkOpp, validBool_iff] at h
    exact pairing_prevents_win h
  | esLeaf => simp [checkOpp] at h
  | stepPair _ _ => simp [checkOpp] at h
  | step _ _ _ => simp [checkOpp] at h
  | oppNode replies fallback =>
    cases fuel with
    | zero => simp [checkOpp] at h
    | succ f =>
      simp only [checkOpp, Bool.and_eq_true, notWonBool_iff, List.all_eq_true] at h
      obtain ⟨hnow, h⟩ := h
      intro hw
      rcases wins_target_cases' hw with hwin | ⟨m, hm, hwin_next⟩
      · exact hnow hwin
      · have hmem : m ∈ (allPos n).filter fun m => (b m).isNone :=
          List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩
        have hcm := h m hmem
        have hwn : ¬ Wins defPlayer.opp (b.set m defPlayer.opp) defPlayer := by
          cases hlk : lookupCert m replies with
          | some c =>
            have h2 := hcm.2; rw [hlk] at h2
            exact checkDef_sound f _ defPlayer c h2
          | none =>
            have h2 := hcm.2; rw [hlk] at h2
            exact checkDef_sound f _ defPlayer fallback h2
        exact hwn (by simpa [Player.opp_opp] using hwin_next)

end DrawCert

end Wuziqi
