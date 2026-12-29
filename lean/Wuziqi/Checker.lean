import Wuziqi.Spec
import Wuziqi.Pairing

/-!
# Wuziqi.Checker — Sound Executable Certificate Checker (WinTree + Pairing)

Defines compact proof certificates for:
1. `WinCert n` — forced win certificates (AND/OR trees), with `checkWins_sound`.
2. `NoLossCert n` — non-losing defense certificates (explicit reply trees terminated by
   `Pairing` defense leaves!), with `checkNoLoss_sound`.
3. `checkDraw` — combines two `NoLossCert`s to certify `DrawPos n p₀`, with `checkDraw_sound`.

Zero `sorry`, zero `native_decide`, zero custom axioms!
-/

namespace Wuziqi

/-- A forced-win certificate for `target`. -/
inductive WinCert (n : Nat) where
  | winNow : WinCert n
  | move (m : Pos n) (sub : WinCert n) : WinCert n
  | branch (replies : List (Pos n × WinCert n)) : WinCert n

/-- Look up a reply certificate for position `m`. -/
def lookupReply {n : Nat} {α : Type} (m : Pos n) : List (Pos n × α) → Option α
  | [] => none
  | (p, sub) :: rest => if p = m then some sub else lookupReply m rest

theorem sizeOf_lookupReply_lt {n : Nat} {α : Type} [SizeOf α]
    {m : Pos n} {replies : List (Pos n × α)} {sub : α}
    (h : lookupReply m replies = some sub) : sizeOf sub < sizeOf replies := by
  induction replies with
  | nil => simp [lookupReply] at h
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [lookupReply] at h
    by_cases hp : p = m
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega
    · simp only [hp, ↓reduceIte] at h
      have := ih h
      simp only [List.cons.sizeOf_spec]
      omega

/-- Executable forced-win certificate checker. -/
def checkWins {n : Nat} (b : Board n) (turn target : Player) : WinCert n → Bool
  | .winNow =>
      wonByBool b target && !(wonByBool b target.opp)
  | .move m sub =>
      (turn == target) &&
      !(wonByBool b target.opp) &&
      (b m).isNone &&
      checkWins (b.set m target) target.opp target sub
  | .branch replies =>
      (turn == target.opp) &&
      !(wonByBool b target) &&
      !(wonByBool b target.opp) &&
      let empties := (allPos n).filter fun p => (b p).isNone
      !(empties.isEmpty) &&
      empties.all fun m =>
        match hlu : lookupReply m replies with
        | none => false
        | some sub =>
            have _ : sizeOf sub < 1 + sizeOf replies := by
              have := sizeOf_lookupReply_lt hlu; omega
            checkWins (b.set m target.opp) target target sub
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := sizeOf_lookupReply_lt hlu; omega)

/-- Soundness of `checkWins`: if the checker accepts `c`, then `Wins target b turn` holds. -/
theorem checkWins_sound {n : Nat} {b : Board n} {turn target : Player} {c : WinCert n}
    (h : checkWins b turn target c = true) : Wins target b turn := by
  match c with
  | .winNow =>
    unfold checkWins at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', wonByBool_iff] at h
    exact Wins.now h.1 (by rw [← wonByBool_iff]; simp [h.2])
  | .move m sub =>
    unfold checkWins at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨ht, hno⟩, hm⟩, hsub⟩
    subst turn
    have hmb : b m = none := by cases hbm : b m <;> simp [hbm] at hm ⊢
    have hno' : ¬ WonBy b target.opp := by rw [← wonByBool_iff]; simp [hno]
    exact Wins.step_target m hno' hmb (checkWins_sound hsub)
  | .branch replies =>
    unfold checkWins at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
    rcases h with ⟨⟨⟨ht, hnt⟩, hno⟩, hne, hall⟩
    subst turn
    have hnt' : ¬ WonBy b target := by rw [← wonByBool_iff]; simp [hnt]
    have hno' : ¬ WonBy b target.opp := by rw [← wonByBool_iff]; simp [hno]
    have hex : ∃ m : Pos n, b m = none := by
      let es := (allPos n).filter fun p => (b p).isNone
      cases he : es with
      | nil => simp [es, he] at hne
      | cons m _ =>
        have hmem : m ∈ es := by simp [he]
        have hp := (List.mem_filter.mp hmem).2
        exact ⟨m, by cases hbm : b m <;> simp [hbm] at hp ⊢⟩
    refine Wins.step_opp hnt' hno' hex fun m hm => ?_
    have hmem : m ∈ (allPos n).filter fun p => (b p).isNone :=
      List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩
    have hm_ok := hall m hmem
    split at hm_ok
    · simp at hm_ok
    · rename_i sub hlu
      have _ : sizeOf sub < 1 + sizeOf replies := by
        have := sizeOf_lookupReply_lt hlu; omega
      exact checkWins_sound hm_ok
termination_by sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := sizeOf_lookupReply_lt hlu; omega)

/-- A non-losing (defense) certificate for `defPlayer`, proving `¬ Wins defPlayer.opp b turn`.
    Supports pairing defense leaves to truncate deep draw subtrees! -/
inductive NoLossCert (n : Nat) where
  | pairing (P : Pairing n) : NoLossCert n
  | alreadyWon : NoLossCert n
  | fullDraw : NoLossCert n
  | defend (m : Pos n) (sub : NoLossCert n) : NoLossCert n
  | branch (replies : List (Pos n × NoLossCert n)) : NoLossCert n

/-- Executable non-losing defense certificate checker. -/
def checkNoLoss {n : Nat} (b : Board n) (turn defPlayer : Player) : NoLossCert n → Bool
  | .pairing P =>
      Pairing.validBool b defPlayer P
  | .alreadyWon =>
      wonByBool b defPlayer
  | .fullDraw =>
      !(wonByBool b defPlayer.opp) &&
      ((allPos n).all fun p => (b p).isSome)
  | .defend m sub =>
      (turn == defPlayer) &&
      !(wonByBool b defPlayer.opp) &&
      (b m).isNone &&
      checkNoLoss (b.set m defPlayer) defPlayer.opp defPlayer sub
  | .branch replies =>
      (turn == defPlayer.opp) &&
      !(wonByBool b defPlayer.opp) &&
      let empties := (allPos n).filter fun p => (b p).isNone
      empties.all fun m =>
        match hlu : lookupReply m replies with
        | none => false
        | some sub =>
            have _ : sizeOf sub < 1 + sizeOf replies := by
              have := sizeOf_lookupReply_lt hlu; omega
            checkNoLoss (b.set m defPlayer.opp) defPlayer defPlayer sub
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := sizeOf_lookupReply_lt hlu; omega)

private theorem wins_self_cases {n : Nat} {target : Player} {b : Board n}
    (h : Wins target b target) :
    WonBy b target ∨
    (∃ m, b m = none ∧ Wins target (b.set m target) target.opp) := by
  cases target <;> cases h
  case black.now hw _ => exact Or.inl hw
  case black.step_target m _ hm hsub => exact Or.inr ⟨m, hm, hsub⟩
  case white.now hw _ => exact Or.inl hw
  case white.step_target m _ hm hsub => exact Or.inr ⟨m, hm, hsub⟩

/-- Soundness of `checkNoLoss`: if accepted, `defPlayer.opp` cannot force a win. -/
theorem checkNoLoss_sound {n : Nat} {b : Board n} {turn defPlayer : Player} {c : NoLossCert n}
    (h : checkNoLoss b turn defPlayer c = true) : ¬ Wins defPlayer.opp b turn := by
  match c with
  | .pairing P =>
    unfold checkNoLoss at h
    rw [Pairing.validBool_iff] at h
    exact Pairing.pairing_prevents_win h
  | .alreadyWon =>
    unfold checkNoLoss at h
    rw [wonByBool_iff] at h
    intro hw
    cases hw with
    | now _ hno => exact hno (by simpa [Player.opp_opp] using h)
    | step_target _ hno _ _ => exact hno (by simpa [Player.opp_opp] using h)
    | step_opp _ hno _ _ => exact hno (by simpa [Player.opp_opp] using h)
  | .fullDraw =>
    unfold checkNoLoss at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rcases h with ⟨hno, hfull⟩
    have hno' : ¬ WonBy b defPlayer.opp := by rw [← wonByBool_iff]; simp [hno]
    have hnone : ∀ m : Pos n, b m ≠ none := by
      intro m hm
      have := hfull m (mem_allPos m)
      simp [hm] at this
    intro hw
    cases hw with
    | now hwin _ => exact hno' hwin
    | step_target m _ hm _ => exact hnone m hm
    | step_opp _ _ hex _ => rcases hex with ⟨m, hm⟩; exact hnone m hm
  | .defend m sub =>
    unfold checkNoLoss at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨ht, hno⟩, hm⟩, hsub⟩
    subst turn
    have hmb : b m = none := by cases hbm : b m <;> simp [hbm] at hm ⊢
    have hno' : ¬ WonBy b defPlayer.opp := by rw [← wonByBool_iff]; simp [hno]
    intro hw
    have hstep : WonBy b defPlayer.opp ∨
        (∀ q, b q = none → Wins defPlayer.opp (b.set q defPlayer) defPlayer.opp) := by
      cases defPlayer <;> cases hw
      case black.now hwin _ => exact Or.inl hwin
      case black.step_opp _ _ _ hall => exact Or.inr hall
      case white.now hwin _ => exact Or.inl hwin
      case white.step_opp _ _ _ hall => exact Or.inr hall
    rcases hstep with hwin | hall
    · exact hno' hwin
    · exact checkNoLoss_sound hsub (hall m hmb)
  | .branch replies =>
    unfold checkNoLoss at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.all_eq_true] at h
    rcases h with ⟨⟨ht, hno⟩, hall⟩
    subst turn
    have hno' : ¬ WonBy b defPlayer.opp := by rw [← wonByBool_iff]; simp [hno]
    intro hw
    rcases wins_self_cases hw with hwin | ⟨m, hm, hsub⟩
    · exact hno' hwin
    · have hmem : m ∈ (allPos n).filter fun p => (b p).isNone :=
        List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩
      have hm_ok := hall m hmem
      split at hm_ok
      · simp at hm_ok
      · rename_i sub hlu
        have _ : sizeOf sub < 1 + sizeOf replies := by
          have := sizeOf_lookupReply_lt hlu; omega
        exact checkNoLoss_sound hm_ok (by simpa [Player.opp_opp] using hsub)
termination_by sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := sizeOf_lookupReply_lt hlu; omega)

/-- Check that a fixed first move `p₀` by Black is a theoretical Draw. -/
def checkDraw (n : Nat) (p₀ : Pos n) (cWhite cBlack : NoLossCert n) : Bool :=
  let b := Board.empty.set p₀ .black
  checkNoLoss b .white .white cWhite &&
  checkNoLoss b .white .black cBlack

theorem checkDraw_sound {n : Nat} {p₀ : Pos n} {cWhite cBlack : NoLossCert n}
    (h : checkDraw n p₀ cWhite cBlack = true) : DrawPos n p₀ := by
  simp only [checkDraw, Bool.and_eq_true] at h
  exact ⟨checkNoLoss_sound h.1, checkNoLoss_sound h.2⟩

end Wuziqi
