import Wuziqi.Spec
import Wuziqi.Pairing

/-!
# Wuziqi.ResHyper — Residual-Hypergraph + Outer-Pairing Draw Theorem

Generalizes static pairing (`Pairing.lean`) by partitioning empty cells into:
- **Outer disjoint pairs `P`** (zero branching: when `opp` plays `u`, `defP` plays `v`,
  leaving the residual Maker-Breaker state `(R, edges)` 100% unchanged!);
- **A small residual set `R`** where `defP` plays a verified `Maker-Breaker` Breaker strategy
  against `Active = { w ∩ R | w ∈ Line5 n, not blocked by defP, not covered by P }`.
- Unpaired outer cells outside `P ∪ R` are handled via `passOk` (pessimistically treated as
  `opp` passing on `R` while keeping all of `w \ R` owned by `opp`).

All theorems are **100% pure Lean 4 kernel** (`0 sorry`, `0 native_decide`).
-/

namespace Wuziqi
namespace ResHyper

/-- Executable Maker-Breaker checker on a tiny residual set `R`.
    Returns `true` iff `Breaker` can hit every edge in `edges`! -/
def mbCheck {n : Nat} (fuel : Nat) (R : List (Pos n)) (edges : List (List (Pos n))) (bTurn : Bool) : Bool :=
  if edges.isEmpty then true
  else if edges.any (·.isEmpty) then false
  else match fuel with
    | 0 => false
    | f + 1 =>
      if bTurn then
        R.any fun d =>
          mbCheck f (R.erase d) (edges.filter (fun e => !e.contains d)) false
      else
        mbCheck f R edges true &&
        R.all fun r =>
          mbCheck f (R.erase r) (edges.map (fun e => e.filter (fun q => q != r))) true

def validResState {n : Nat} (b : Board n) (defP : Player)
    (P : Pairing n) (R : List (Pos n)) (edges : List (List (Pos n))) (pending : Option (Pos n)) : Prop :=
  P.endpoints.Nodup ∧
  R.Nodup ∧
  (∀ p ∈ P.endpoints, b p = none) ∧
  (∀ p ∈ R, b p = none) ∧
  (∀ p ∈ R, p ∉ P.endpoints) ∧
  (match pending with
   | none => True
   | some v => b v = none ∧ v ∉ P.endpoints ∧ v ∉ R) ∧
  (∀ w : Line5 n,
    w.BlockedBy b defP ∨
    (∃ pr ∈ P, w.Contains pr.1 ∧ w.Contains pr.2) ∨
    (match pending with
     | none => False
     | some v => w.Contains v) ∨
    (∃ e ∈ edges, ∀ q ∈ e, q ∈ R ∧ w.Contains q))

private theorem mem_erase_of_ne {α : Type _} [BEq α] [LawfulBEq α] {x y : α} {l : List α}
    (h : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases ha : (a == y) = true
    · rw [ite_eq_left ha]
      have hay : a = y := eq_of_beq ha
      subst hay
      rcases List.mem_cons.mp h with rfl | ht
      · exact absurd rfl hne
      · exact ht
    · rw [ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht)

private theorem not_mem_of_nodup_erase {α : Type _} [BEq α] [LawfulBEq α] {x : α} {l : List α}
    (hnd : l.Nodup) : x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.erase_cons]
    by_cases ha : (a == x) = true
    · rw [ite_eq_left ha]; have := eq_of_beq ha; subst this; exact hnd.1
    · rw [ite_eq_right ha]; simp only [List.mem_cons, not_or]
      exact ⟨fun h => ha (beq_iff_eq.mpr h.symm), ih hnd.2⟩

private theorem mem_endpoints_fst {n : Nat} {a : Pos n × Pos n} {l : Pairing n}
    (h : a ∈ l) : a.1 ∈ l.endpoints := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih ht))

private theorem mem_endpoints_snd {n : Nat} {a : Pos n × Pos n} {l : Pairing n}
    (h : a ∈ l) : a.2 ∈ l.endpoints := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih ht))

private theorem pair_ne_of_nodup {n : Nat} {P : Pairing n} {pr : Pos n × Pos n}
    (hnd : P.endpoints.Nodup) (hmem : pr ∈ P) : pr.1 ≠ pr.2 := by
  induction P with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [Pairing.endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact hnd.1.1
    · exact ih hnd.2.2 ht

private theorem find_pair_of_mem_endpoints {n : Nat} {P : Pairing n} {u : Pos n}
    (h : u ∈ P.endpoints) : ∃ pr ∈ P, pr.1 = u ∨ pr.2 = u := by
  induction P with
  | nil => cases h
  | cons hd tl ih =>
    simp only [Pairing.endpoints, List.mem_cons] at h
    rcases h with rfl | rfl | ht
    · exact ⟨hd, List.mem_cons_self, Or.inl rfl⟩
    · exact ⟨hd, List.mem_cons_self, Or.inr rfl⟩
    · rcases ih ht with ⟨pr, hpr, hp⟩
      exact ⟨pr, List.mem_cons_of_mem _ hpr, hp⟩

private theorem erase_pair_props {n : Nat} {P : Pairing n} {pr : Pos n × Pos n}
    (hnd : P.endpoints.Nodup) (hmem : pr ∈ P) :
    ∃ P' : Pairing n,
      P'.endpoints.Nodup ∧
      (∀ q ∈ P'.endpoints, q ∈ P.endpoints ∧ q ≠ pr.1 ∧ q ≠ pr.2) ∧
      (∀ pr' ∈ P, pr' = pr ∨ pr' ∈ P') := by
  induction P with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [Pairing.endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨h12, h1t⟩, h2t, hndt⟩
    rcases List.mem_cons.mp hmem with rfl | ht
    · refine ⟨tl, hndt, ?_, ?_⟩
      · intro q hq
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq),
          fun he => h1t (by rwa [← he]), fun he => h2t (by rwa [← he])⟩
      · intro pr' hpr'; exact List.mem_cons.mp hpr'
    · obtain ⟨P', hnd', hsub', hcov'⟩ := ih hndt ht
      refine ⟨hd :: P', ?_, ?_, ?_⟩
      · simp only [Pairing.endpoints, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨h12, fun h => h1t (hsub' _ h).1⟩, fun h => h2t (hsub' _ h).1, hnd'⟩
      · intro q hq
        simp only [Pairing.endpoints, List.mem_cons] at hq
        rcases hq with rfl | rfl | hqt
        · exact ⟨List.mem_cons_self,
            fun he => h1t (by rw [he]; exact mem_endpoints_fst ht),
            fun he => h1t (by rw [he]; exact mem_endpoints_snd ht)⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
            fun he => h2t (by rw [he]; exact mem_endpoints_fst ht),
            fun he => h2t (by rw [he]; exact mem_endpoints_snd ht)⟩
        · obtain ⟨h1, h2, h3⟩ := hsub' q hqt
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), h2, h3⟩
      · intro pr' hpr'
        rcases List.mem_cons.mp hpr' with rfl | ht'
        · exact Or.inr List.mem_cons_self
        · rcases hcov' pr' ht' with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem not_wonBy_of_valid {n : Nat} {b : Board n} {defP : Player}
    {P : Pairing n} {R : List (Pos n)} {edges : List (List (Pos n))} {pending : Option (Pos n)}
    (hv : validResState b defP P R edges pending)
    (hne : edges.any (·.isEmpty) = false) :
    ¬ WonBy b defP.opp := by
  rintro ⟨w, hw⟩
  obtain ⟨_, _, hPe, hRe, _, hpend, hcov⟩ := hv
  rcases hcov w with ⟨k, hk⟩ | ⟨pr, hpr, ⟨k1, hk1⟩, _⟩ | hpv | ⟨e, he, hsub⟩
  · have := hw k; rw [hk] at this; exact absurd (Option.some.inj this) (Player.ne_opp defP)
  · have hnone := hPe pr.1 (mem_endpoints_fst hpr)
    have := hw k1; rw [hk1, hnone] at this; cases this
  · cases pending with
    | none => exact hpv
    | some v =>
      rcases hpv with ⟨k, hk⟩
      have := hw k; rw [hk, hpend.1] at this; cases this
  · cases e with
    | nil =>
      have : edges.any (·.isEmpty) = true := List.any_eq_true.mpr ⟨[], he, rfl⟩
      rw [this] at hne; cases hne
    | cons q qs =>
      obtain ⟨hqR, k, hk⟩ := hsub q List.mem_cons_self
      have := hw k; rw [hk, hRe q hqR] at this; cases this

private theorem mbCheck_not_empty {n : Nat} {fuel : Nat} {R : List (Pos n)}
    {edges : List (List (Pos n))} {bTurn : Bool}
    (h : mbCheck fuel R edges bTurn = true) :
    edges.any (·.isEmpty) = false := by
  unfold mbCheck at h
  by_cases he : edges.isEmpty = true
  · have := List.isEmpty_iff.mp he; subst this; rfl
  · rw [ite_eq_right he] at h
    by_cases ha : edges.any (·.isEmpty) = true
    · rw [ite_eq_left ha] at h; cases h
    · exact Bool.eq_false_iff.mpr ha

/-- Main soundness theorem: if `validResState` holds and `mbCheck` succeeds, then
    `defP.opp` has NO forced win! -/
theorem resHyper_sound {n : Nat} (fuel : Nat) (defP : Player) (b : Board n) (turn : Player)
    (P : Pairing n) (R : List (Pos n)) (edges : List (List (Pos n))) (pending : Option (Pos n))
    (hw : Wins defP.opp b turn)
    (hv : validResState b defP P R edges pending)
    (hmb : mbCheck fuel R edges (match pending with | some _ => false | none => decide (turn = defP)) = true)
    (hp : turn = defP.opp → pending = none) : False := by
  induction hw generalizing fuel P R edges pending with
  | now hwin _ =>
    exact not_wonBy_of_valid hv (mbCheck_not_empty hmb) hwin
  | @step_target b' m _ hm hsub ih =>
    have hpend_none : pending = none := hp rfl
    subst hpend_none
    have hturn_f : decide (defP.opp = defP) = false := decide_eq_false (Player.opp_ne defP)
    dsimp only at hmb
    rw [hturn_f] at hmb
    obtain ⟨hndP, hndR, hPe, hRe, hdisj, _, hcov⟩ := hv
    have block_keep : ∀ w : Line5 n, w.BlockedBy b' defP → w.BlockedBy (b'.set m defP.opp) defP := by
      rintro w ⟨k, hk⟩
      have hne : w.cell k ≠ m := fun h => by rw [h, hm] at hk; cases hk
      exact ⟨k, by rw [Board.set_ne _ _ hne]; exact hk⟩
    -- If `m ∈ P.endpoints`, `defP` will answer pairmate `v` next ply, keeping `(R, edges, fuel)` unchanged!
    by_cases hmP : m ∈ P.endpoints
    · obtain ⟨pr, hpr, hside⟩ := find_pair_of_mem_endpoints hmP
      obtain ⟨P', hndP', hsubP', hcovP'⟩ := erase_pair_props hndP hpr
      let v := if pr.1 = m then pr.2 else pr.1
      have hne_pr : pr.1 ≠ pr.2 := pair_ne_of_nodup hndP hpr
      have hvm : v ≠ m := by
        dsimp [v]; by_cases h1 : pr.1 = m
        · rw [ite_eq_left h1]; intro h2; exact hne_pr (h1.trans h2.symm)
        · rw [ite_eq_right h1]; exact h1
      have hv_in : v ∈ P.endpoints := by
        dsimp [v]; by_cases h1 : pr.1 = m
        · rw [ite_eq_left h1]; exact mem_endpoints_snd hpr
        · rw [ite_eq_right h1]; exact mem_endpoints_fst hpr
      have hv_not_P' : v ∉ P'.endpoints := by
        intro hv'; obtain ⟨_, h1, h2⟩ := hsubP' v hv'
        dsimp [v] at h1 h2
        by_cases hp1 : pr.1 = m
        · rw [ite_eq_left hp1] at h2; exact h2 rfl
        · rw [ite_eq_right hp1] at h1; exact h1 rfl
      have hv_not_R : v ∉ R := fun h => hdisj v h hv_in
      have hv' : validResState (b'.set m defP.opp) defP P' R edges (some v) := by
        refine ⟨hndP', hndR, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp'; obtain ⟨hpP, hp1, hp2⟩ := hsubP' p hp'
          have hpm : p ≠ m := by rcases hside with rfl | rfl <;> assumption
          rw [Board.set_ne _ _ hpm]; exact hPe p hpP
        · intro p hp'; rw [Board.set_ne _ _ (fun h => hdisj p hp' (by rwa [h]))]; exact hRe p hp'
        · intro p hp' hp2; exact hdisj p hp' (hsubP' p hp2).1
        · exact ⟨by rw [Board.set_ne _ _ hvm]; exact hPe v hv_in, hv_not_P', hv_not_R⟩
        · intro w
          rcases hcov w with hb | ⟨pr', hpr', hc1, hc2⟩ | hpv | he
          · exact Or.inl (block_keep w hb)
          · rcases hcovP' pr' hpr' with hpeq | hmem'
            · subst hpeq
              right; right; left; dsimp [v]; by_cases h1 : pr'.1 = m
              · rw [ite_eq_left h1]; exact hc2
              · rw [ite_eq_right h1]; exact hc1
            · exact Or.inr (Or.inl ⟨pr', hmem', hc1, hc2⟩)
          · exact False.elim hpv
          · exact Or.inr (Or.inr (Or.inr he))
      exact ih fuel P' R edges (some v) hv' hmb
        (fun h => absurd (by simpa [Player.opp_opp] using h) (Player.ne_opp defP))
    · -- `m ∉ P.endpoints`
      unfold mbCheck at hmb
      by_cases hempty : edges.isEmpty = true
      · have henil : edges = [] := List.isEmpty_iff.mp hempty
        subst henil
        let R' := if m ∈ R then R.erase m else R
        have hv' : validResState (b'.set m defP.opp) defP P R' [] none := by
          refine ⟨hndP, ?_, ?_, ?_, ?_, trivial, ?_⟩
          · dsimp [R']; split
            · exact hndR.erase m
            · exact hndR
          · intro p hp'; rw [Board.set_ne _ _ (fun h => hmP (by rwa [← h]))]; exact hPe p hp'
          · intro p hp'
            dsimp [R'] at hp'; by_cases hmR : m ∈ R
            · rw [ite_eq_left hmR] at hp'
              have hpm : p ≠ m := fun h => by subst h; exact not_mem_of_nodup_erase hndR hp'
              rw [Board.set_ne _ _ hpm]; exact hRe p (List.mem_of_mem_erase hp')
            · rw [ite_eq_right hmR] at hp'
              rw [Board.set_ne _ _ (fun h => hmR (by rwa [← h]))]; exact hRe p hp'
          · intro p hp'
            dsimp [R'] at hp'; split at hp'
            · exact hdisj p (List.mem_of_mem_erase hp')
            · exact hdisj p hp'
          · intro w
            rcases hcov w with hb | hp' | hpv | ⟨e, he, _⟩
            · exact Or.inl (block_keep w hb)
            · exact Or.inr (Or.inl hp')
            · exact False.elim hpv
            · cases he
        exact ih 0 P R' [] none hv' rfl (fun _ => rfl)
      · rw [ite_eq_right hempty] at hmb
        by_cases ha : edges.any (·.isEmpty) = true
        · rw [ite_eq_left ha] at hmb; cases hmb
        · rw [ite_eq_right ha] at hmb
          cases fuel with
          | zero => cases hmb
          | succ f =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hmb
            obtain ⟨hpass, hRall⟩ := hmb
            by_cases hmR : m ∈ R
            · have hm_ok := hRall m hmR
              have hv' : validResState (b'.set m defP.opp) defP P (R.erase m)
                  (edges.map (fun e => e.filter (fun q => q != m))) none := by
                refine ⟨hndP, hndR.erase m, ?_, ?_, ?_, trivial, ?_⟩
                · intro p hp'; rw [Board.set_ne _ _ (fun h => hmP (by rwa [← h]))]; exact hPe p hp'
                · intro p hp'
                  have hpm : p ≠ m := fun h => by subst h; exact not_mem_of_nodup_erase hndR hp'
                  rw [Board.set_ne _ _ hpm]; exact hRe p (List.mem_of_mem_erase hp')
                · intro p hp'; exact hdisj p (List.mem_of_mem_erase hp')
                · intro w
                  rcases hcov w with hb | hp' | hpv | ⟨e, he, hsube⟩
                  · exact Or.inl (block_keep w hb)
                  · exact Or.inr (Or.inl hp')
                  · exact False.elim hpv
                  · right; right; right
                    refine ⟨e.filter (fun q => q != m), List.mem_map_of_mem he, ?_⟩
                    intro q hq
                    have hqf := List.mem_filter.mp hq
                    exact ⟨mem_erase_of_ne (hsube q hqf.1).1 (bne_iff_ne.mp hqf.2), (hsube q hqf.1).2⟩
              exact ih f P (R.erase m) (edges.map (fun e => e.filter (fun q => q != m))) none hv'
                (by dsimp only; rw [Player.opp_opp, decide_eq_true rfl]; exact hm_ok) (fun _ => rfl)
            · have hv' : validResState (b'.set m defP.opp) defP P R edges none := by
                refine ⟨hndP, hndR, ?_, ?_, hdisj, trivial, ?_⟩
                · intro p hp'; rw [Board.set_ne _ _ (fun h => hmP (by rwa [← h]))]; exact hPe p hp'
                · intro p hp'; rw [Board.set_ne _ _ (fun h => hmR (by rwa [← h]))]; exact hRe p hp'
                · intro w
                  rcases hcov w with hb | hp' | hpv | he
                  · exact Or.inl (block_keep w hb)
                  · exact Or.inr (Or.inl hp')
                  · exact False.elim hpv
                  · exact Or.inr (Or.inr (Or.inr he))
              exact ih f P R edges none hv'
                (by dsimp only; rw [Player.opp_opp, decide_eq_true rfl]; exact hpass) (fun _ => rfl)
  | @step_opp b' hnt hno hex hall ih =>
    obtain ⟨hndP, hndR, hPe, hRe, hdisj, hpend, hcov⟩ := hv
    have block_add : ∀ (d : Pos n) (w : Line5 n), w.BlockedBy b' defP → w.BlockedBy (b'.set d defP) defP := by
      rintro d w ⟨k, hk⟩
      by_cases h : w.cell k = d
      · exact ⟨k, by rw [h, Board.set_self]⟩
      · exact ⟨k, by rw [Board.set_ne _ _ h]; exact hk⟩
    cases pending with
    | some v =>
      obtain ⟨hv_emp, hv_not_P, hv_not_R⟩ := hpend
      have hv' : validResState (b'.set v defP) defP P R edges none := by
        refine ⟨hndP, hndR, ?_, ?_, hdisj, trivial, ?_⟩
        · intro p hp'; rw [Board.set_ne _ _ (fun h => hv_not_P (by rwa [← h]))]; exact hPe p hp'
        · intro p hp'; rw [Board.set_ne _ _ (fun h => hv_not_R (by rwa [← h]))]; exact hRe p hp'
        · intro w
          rcases hcov w with hb | hp' | ⟨k, hk⟩ | he
          · exact Or.inl (block_add v w hb)
          · exact Or.inr (Or.inl hp')
          · exact Or.inl ⟨k, by rw [hk, Board.set_self]⟩
          · exact Or.inr (Or.inr (Or.inr he))
      exact ih v hv_emp fuel P R edges none (by simpa [Player.opp_opp] using hv')
        (by dsimp only at hmb ⊢; rw [decide_eq_false (Player.opp_ne defP)]; exact hmb)
        (fun _ => rfl)
    | none =>
      dsimp only at hmb
      rw [Player.opp_opp, decide_eq_true rfl] at hmb
      unfold mbCheck at hmb
      by_cases hempty : edges.isEmpty = true
      · have henil : edges = [] := List.isEmpty_iff.mp hempty
        subst henil
        have hvP : Pairing.Valid b' defP P := by
          refine ⟨hndP, hPe, ?_⟩
          intro w hnb
          rcases hcov w with hb | hp' | hf | ⟨e, he, _⟩
          · exact absurd hb hnb
          · exact hp'
          · exact False.elim hf
          · cases he
        exact Pairing.pairing_prevents_win hvP (Wins.step_opp hnt hno hex hall)
      · rw [ite_eq_right hempty] at hmb
        by_cases ha : edges.any (·.isEmpty) = true
        · rw [ite_eq_left ha] at hmb; cases hmb
        · rw [ite_eq_right ha] at hmb
          cases fuel with
          | zero => cases hmb
          | succ f =>
            simp only [↓reduceIte, List.any_eq_true] at hmb
            obtain ⟨d, hdR, hd_ok⟩ := hmb
            let edges' := edges.filter (fun e => !e.contains d)
            have hv' : validResState (b'.set d defP) defP P (R.erase d) edges' none := by
              refine ⟨hndP, hndR.erase d, ?_, ?_, ?_, trivial, ?_⟩
              · intro p hp'; rw [Board.set_ne _ _ (fun h => hdisj d hdR (by rwa [← h]))]; exact hPe p hp'
              · intro p hp'
                have hpd : p ≠ d := fun h => by subst h; exact not_mem_of_nodup_erase hndR hp'
                rw [Board.set_ne _ _ hpd]; exact hRe p (List.mem_of_mem_erase hp')
              · intro p hp'; exact hdisj p (List.mem_of_mem_erase hp')
              · intro w
                rcases hcov w with hb | hp' | hpv | ⟨e, he, hsube⟩
                · exact Or.inl (block_add d w hb)
                · exact Or.inr (Or.inl hp')
                · exact False.elim hpv
                · by_cases hde : e.contains d = true
                  · obtain ⟨_, k, hk⟩ := hsube d (List.mem_of_elem_eq_true hde)
                    exact Or.inl ⟨k, by rw [hk, Board.set_self]⟩
                  · right; right; right
                    have hdef : e.contains d = false := Bool.eq_false_iff.mpr hde
                    refine ⟨e, List.mem_filter.mpr ⟨he, by rw [hdef]; rfl⟩, ?_⟩
                    intro q hq
                    have hqd : q ≠ d := fun h => by
                      subst h; have := List.elem_eq_true_of_mem hq
                      rw [show e.contains q = true from this] at hdef; cases hdef
                    exact ⟨mem_erase_of_ne (hsube q hq).1 hqd, (hsube q hq).2⟩
            exact ih d (hRe d hdR) f P (R.erase d) edges' none
              (by simpa [Player.opp_opp] using hv')
              (by dsimp only; rw [decide_eq_false (Player.opp_ne defP)]; exact hd_ok)
              (fun _ => rfl)

/-- Convenient top-level corollary: given a verified residual state with `pending = none`
    and `mbCheck fuel R edges (decide (turn = defP)) = true`, `¬ Wins defP.opp b turn`. -/
theorem not_wins_of_resHyper {n : Nat} {fuel : Nat} {defP : Player} {b : Board n} {turn : Player}
    {P : Pairing n} {R : List (Pos n)} {edges : List (List (Pos n))}
    (hv : validResState b defP P R edges none)
    (hmb : mbCheck fuel R edges (decide (turn = defP)) = true) :
    ¬ Wins defP.opp b turn :=
  fun hw => resHyper_sound fuel defP b turn P R edges none hw hv hmb (fun _ => rfl)

/-- Proof-carrying Maker-Breaker strategy tree on `R`.
    Unlike `mbCheck` (which searches all `d ∈ R` on `bTurn = true`), `MBStrat` supplies the
    exact winning Breaker move `d` at each node, so the Lean 4 kernel checks even `|R| = 18`
    certificates in milliseconds with **0 `native_decide`**! -/
inductive MBStrat (n : Nat) where
  | done
  | bMove (d : Pos n) (sub : MBStrat n)
  | mBranch (passSub : MBStrat n) (replies : List (Pos n × MBStrat n))

def lookupStrat {n : Nat} (r : Pos n) : List (Pos n × MBStrat n) → Option (MBStrat n)
  | [] => none
  | (k, s) :: rest => if k == r then some s else lookupStrat r rest

def checkMBStrat {n : Nat} : Nat → List (Pos n) → List (List (Pos n)) → Bool → MBStrat n → Bool
  | _, _, edges, _, .done => edges.isEmpty
  | 0, _, edges, _, _ => edges.isEmpty
  | f + 1, R, edges, bTurn, .bMove d sub =>
    if edges.isEmpty then true
    else if !bTurn || edges.any (·.isEmpty) || !R.contains d then false
    else checkMBStrat f (R.erase d) (edges.filter (fun e => !e.contains d)) false sub
  | f + 1, R, edges, bTurn, .mBranch passSub reps =>
    if edges.isEmpty then true
    else if bTurn || edges.any (·.isEmpty) then false
    else
      checkMBStrat f R edges true passSub &&
      R.all fun r =>
        match lookupStrat r reps with
        | none => false
        | some s => checkMBStrat f (R.erase r) (edges.map (fun e => e.filter (fun q => q != r))) true s

private theorem checkMBStrat_not_empty {n : Nat} {fuel : Nat} {R : List (Pos n)} {edges : List (List (Pos n))}
    {bTurn : Bool} {st : MBStrat n}
    (h : checkMBStrat fuel R edges bTurn st = true) :
    edges.any (·.isEmpty) = false := by
  cases fuel with
  | zero =>
    cases st <;> (simp only [checkMBStrat] at h; have := List.isEmpty_iff.mp h; subst this; rfl)
  | succ f =>
    cases st with
    | done =>
      simp only [checkMBStrat] at h
      have := List.isEmpty_iff.mp h; subst this; rfl
    | bMove d sub =>
      simp only [checkMBStrat] at h
      by_cases he : edges.isEmpty = true
      · have := List.isEmpty_iff.mp he; subst this; rfl
      · rw [ite_eq_right he] at h
        by_cases ha : edges.any (·.isEmpty) = true
        · have : (!bTurn || edges.any (·.isEmpty) || !R.contains d) = true := by simp [ha]
          rw [ite_eq_left this] at h; cases h
        · exact Bool.eq_false_iff.mpr ha
    | mBranch ps rs =>
      simp only [checkMBStrat] at h
      by_cases he : edges.isEmpty = true
      · have := List.isEmpty_iff.mp he; subst this; rfl
      · rw [ite_eq_right he] at h
        by_cases ha : edges.any (·.isEmpty) = true
        · have : (bTurn || edges.any (·.isEmpty)) = true := by simp [ha]
          rw [ite_eq_left this] at h; cases h
        · exact Bool.eq_false_iff.mpr ha

/-- Soundness of proof-carrying `MBStrat` (100% pure Lean 4 kernel!). -/
theorem mbStrat_sound {n : Nat} (fuel : Nat) (defP : Player) (b : Board n) (turn : Player)
    (P : Pairing n) (R : List (Pos n)) (edges : List (List (Pos n))) (pending : Option (Pos n))
    (st : MBStrat n)
    (hw : Wins defP.opp b turn)
    (hv : validResState b defP P R edges pending)
    (hmb : checkMBStrat fuel R edges (match pending with | some _ => false | none => decide (turn = defP)) st = true)
    (hp : turn = defP.opp → pending = none) : False := by
  induction hw generalizing fuel P R edges pending st with
  | now hwin _ =>
    exact not_wonBy_of_valid hv (checkMBStrat_not_empty hmb) hwin
  | @step_target b' m _ hm hsub ih =>
    have hpend_none : pending = none := hp rfl
    subst hpend_none
    have hturn_f : decide (defP.opp = defP) = false := decide_eq_false (Player.opp_ne defP)
    dsimp only at hmb; rw [hturn_f] at hmb
    obtain ⟨hndP, hndR, hPe, hRe, hdisj, _, hcov⟩ := hv
    have block_keep : ∀ w : Line5 n, w.BlockedBy b' defP → w.BlockedBy (b'.set m defP.opp) defP := by
      rintro w ⟨k, hk⟩
      have hne : w.cell k ≠ m := fun h => by rw [h, hm] at hk; cases hk
      exact ⟨k, by rw [Board.set_ne _ _ hne]; exact hk⟩
    by_cases hmP : m ∈ P.endpoints
    · obtain ⟨pr, hpr, hside⟩ := find_pair_of_mem_endpoints hmP
      obtain ⟨P', hndP', hsubP', hcovP'⟩ := erase_pair_props hndP hpr
      let v := if pr.1 = m then pr.2 else pr.1
      have hne_pr : pr.1 ≠ pr.2 := pair_ne_of_nodup hndP hpr
      have hvm : v ≠ m := by
        dsimp [v]; by_cases h1 : pr.1 = m
        · rw [ite_eq_left h1]; intro h2; exact hne_pr (h1.trans h2.symm)
        · rw [ite_eq_right h1]; exact h1
      have hv_in : v ∈ P.endpoints := by
        dsimp [v]; by_cases h1 : pr.1 = m
        · rw [ite_eq_left h1]; exact mem_endpoints_snd hpr
        · rw [ite_eq_right h1]; exact mem_endpoints_fst hpr
      have hv_not_P' : v ∉ P'.endpoints := by
        intro hv'; obtain ⟨_, h1, h2⟩ := hsubP' v hv'
        dsimp [v] at h1 h2
        by_cases hp1 : pr.1 = m
        · rw [ite_eq_left hp1] at h2; exact h2 rfl
        · rw [ite_eq_right hp1] at h1; exact h1 rfl
      have hv_not_R : v ∉ R := fun h => hdisj v h hv_in
      have hv' : validResState (b'.set m defP.opp) defP P' R edges (some v) := by
        refine ⟨hndP', hndR, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp'; obtain ⟨hpP, hp1, hp2⟩ := hsubP' p hp'
          have hpm : p ≠ m := by rcases hside with rfl | rfl <;> assumption
          rw [Board.set_ne _ _ hpm]; exact hPe p hpP
        · intro p hp'; rw [Board.set_ne _ _ (fun h => hdisj p hp' (by rwa [h]))]; exact hRe p hp'
        · intro p hp' hp2; exact hdisj p hp' (hsubP' p hp2).1
        · exact ⟨by rw [Board.set_ne _ _ hvm]; exact hPe v hv_in, hv_not_P', hv_not_R⟩
        · intro w
          rcases hcov w with hb | ⟨pr', hpr', hc1, hc2⟩ | hpv | he
          · exact Or.inl (block_keep w hb)
          · rcases hcovP' pr' hpr' with hpeq | hmem'
            · subst hpeq
              right; right; left; dsimp [v]; by_cases h1 : pr'.1 = m
              · rw [ite_eq_left h1]; exact hc2
              · rw [ite_eq_right h1]; exact hc1
            · exact Or.inr (Or.inl ⟨pr', hmem', hc1, hc2⟩)
          · exact False.elim hpv
          · exact Or.inr (Or.inr (Or.inr he))
      exact ih fuel P' R edges (some v) st hv' hmb
        (fun h => absurd (by simpa [Player.opp_opp] using h) (Player.ne_opp defP))
    · by_cases hempty : edges.isEmpty = true
      · have henil : edges = [] := List.isEmpty_iff.mp hempty
        subst henil
        let R' := if m ∈ R then R.erase m else R
        have hv' : validResState (b'.set m defP.opp) defP P R' [] none := by
          refine ⟨hndP, ?_, ?_, ?_, ?_, trivial, ?_⟩
          · dsimp [R']; split
            · exact hndR.erase m
            · exact hndR
          · intro p hp'; rw [Board.set_ne _ _ (fun h => hmP (by rwa [← h]))]; exact hPe p hp'
          · intro p hp'
            dsimp [R'] at hp'; by_cases hmR : m ∈ R
            · rw [ite_eq_left hmR] at hp'
              have hpm : p ≠ m := fun h => by subst h; exact not_mem_of_nodup_erase hndR hp'
              rw [Board.set_ne _ _ hpm]; exact hRe p (List.mem_of_mem_erase hp')
            · rw [ite_eq_right hmR] at hp'
              rw [Board.set_ne _ _ (fun h => hmR (by rwa [← h]))]; exact hRe p hp'
          · intro p hp'
            dsimp [R'] at hp'; split at hp'
            · exact hdisj p (List.mem_of_mem_erase hp')
            · exact hdisj p hp'
          · intro w
            rcases hcov w with hb | hp' | hpv | ⟨e, he, _⟩
            · exact Or.inl (block_keep w hb)
            · exact Or.inr (Or.inl hp')
            · exact False.elim hpv
            · cases he
        exact ih 0 P R' [] none .done hv' (by dsimp only [checkMBStrat]; rfl) (fun _ => rfl)
      · cases fuel with
        | zero => cases st <;> (simp only [checkMBStrat] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb)
        | succ f =>
          cases st with
          | done => simp only [checkMBStrat] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb
          | bMove d sub =>
            simp only [checkMBStrat] at hmb
            rw [ite_eq_right hempty] at hmb
            have : (!false || edges.any (·.isEmpty) || !R.contains d) = true := by simp
            rw [ite_eq_left this] at hmb; cases hmb
          | mBranch passSub reps =>
            simp only [checkMBStrat] at hmb
            rw [ite_eq_right hempty] at hmb
            by_cases ha : edges.any (·.isEmpty) = true
            · have : (false || edges.any (·.isEmpty)) = true := by simp [ha]
              rw [ite_eq_left this] at hmb; cases hmb
            · have hguard : (false || edges.any (·.isEmpty)) = false := by simp [Bool.eq_false_iff.mpr ha]
              rw [ite_eq_right (by simp [hguard])] at hmb
              simp only [Bool.and_eq_true, List.all_eq_true] at hmb
              obtain ⟨hpass, hRall⟩ := hmb
              by_cases hmR : m ∈ R
              · have hm_ok := hRall m hmR
                cases hlk : lookupStrat m reps with
                | none => rw [hlk] at hm_ok; cases hm_ok
                | some sub =>
                  rw [hlk] at hm_ok
                  have hv' : validResState (b'.set m defP.opp) defP P (R.erase m)
                      (edges.map (fun e => e.filter (fun q => q != m))) none := by
                    refine ⟨hndP, hndR.erase m, ?_, ?_, ?_, trivial, ?_⟩
                    · intro p hp'; rw [Board.set_ne _ _ (fun h => hmP (by rwa [← h]))]; exact hPe p hp'
                    · intro p hp'
                      have hpm : p ≠ m := fun h => by subst h; exact not_mem_of_nodup_erase hndR hp'
                      rw [Board.set_ne _ _ hpm]; exact hRe p (List.mem_of_mem_erase hp')
                    · intro p hp'; exact hdisj p (List.mem_of_mem_erase hp')
                    · intro w
                      rcases hcov w with hb | hp' | hpv | ⟨e, he, hsube⟩
                      · exact Or.inl (block_keep w hb)
                      · exact Or.inr (Or.inl hp')
                      · exact False.elim hpv
                      · right; right; right
                        refine ⟨e.filter (fun q => q != m), List.mem_map_of_mem he, ?_⟩
                        intro q hq
                        have hqf := List.mem_filter.mp hq
                        exact ⟨mem_erase_of_ne (hsube q hqf.1).1 (bne_iff_ne.mp hqf.2), (hsube q hqf.1).2⟩
                  exact ih f P (R.erase m) (edges.map (fun e => e.filter (fun q => q != m))) none sub hv'
                    (by dsimp only; rw [Player.opp_opp, decide_eq_true rfl]; exact hm_ok) (fun _ => rfl)
              · have hv' : validResState (b'.set m defP.opp) defP P R edges none := by
                  refine ⟨hndP, hndR, ?_, ?_, hdisj, trivial, ?_⟩
                  · intro p hp'; rw [Board.set_ne _ _ (fun h => hmP (by rwa [← h]))]; exact hPe p hp'
                  · intro p hp'; rw [Board.set_ne _ _ (fun h => hmR (by rwa [← h]))]; exact hRe p hp'
                  · intro w
                    rcases hcov w with hb | hp' | hpv | he
                    · exact Or.inl (block_keep w hb)
                    · exact Or.inr (Or.inl hp')
                    · exact False.elim hpv
                    · exact Or.inr (Or.inr (Or.inr he))
                exact ih f P R edges none passSub hv'
                  (by dsimp only; rw [Player.opp_opp, decide_eq_true rfl]; exact hpass) (fun _ => rfl)
  | @step_opp b' hnt hno hex hall ih =>
    obtain ⟨hndP, hndR, hPe, hRe, hdisj, hpend, hcov⟩ := hv
    have block_add : ∀ (d : Pos n) (w : Line5 n), w.BlockedBy b' defP → w.BlockedBy (b'.set d defP) defP := by
      rintro d w ⟨k, hk⟩
      by_cases h : w.cell k = d
      · exact ⟨k, by rw [h, Board.set_self]⟩
      · exact ⟨k, by rw [Board.set_ne _ _ h]; exact hk⟩
    cases pending with
    | some v =>
      obtain ⟨hv_emp, hv_not_P, hv_not_R⟩ := hpend
      have hv' : validResState (b'.set v defP) defP P R edges none := by
        refine ⟨hndP, hndR, ?_, ?_, hdisj, trivial, ?_⟩
        · intro p hp'; rw [Board.set_ne _ _ (fun h => hv_not_P (by rwa [← h]))]; exact hPe p hp'
        · intro p hp'; rw [Board.set_ne _ _ (fun h => hv_not_R (by rwa [← h]))]; exact hRe p hp'
        · intro w
          rcases hcov w with hb | hp' | ⟨k, hk⟩ | he
          · exact Or.inl (block_add v w hb)
          · exact Or.inr (Or.inl hp')
          · exact Or.inl ⟨k, by rw [hk, Board.set_self]⟩
          · exact Or.inr (Or.inr (Or.inr he))
      exact ih v hv_emp fuel P R edges none st (by simpa [Player.opp_opp] using hv')
        (by dsimp only at hmb ⊢; rw [decide_eq_false (Player.opp_ne defP)]; exact hmb)
        (fun _ => rfl)
    | none =>
      dsimp only at hmb
      rw [Player.opp_opp, decide_eq_true rfl] at hmb
      by_cases hempty : edges.isEmpty = true
      · have henil : edges = [] := List.isEmpty_iff.mp hempty
        subst henil
        have hvP : Pairing.Valid b' defP P := by
          refine ⟨hndP, hPe, ?_⟩
          intro w hnb
          rcases hcov w with hb | hp' | hf | ⟨e, he, _⟩
          · exact absurd hb hnb
          · exact hp'
          · exact False.elim hf
          · cases he
        exact Pairing.pairing_prevents_win hvP (Wins.step_opp hnt hno hex hall)
      · cases fuel with
        | zero => cases st <;> (simp only [checkMBStrat] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb)
        | succ f =>
          cases st with
          | done => simp only [checkMBStrat] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb
          | mBranch ps rs =>
            simp only [checkMBStrat] at hmb
            rw [ite_eq_right hempty] at hmb
            have : (true || edges.any (·.isEmpty)) = true := by simp
            rw [ite_eq_left this] at hmb; cases hmb
          | bMove d sub =>
            simp only [checkMBStrat] at hmb
            rw [ite_eq_right hempty] at hmb
            by_cases hbad : (!true || edges.any (·.isEmpty) || !R.contains d) = true
            · rw [ite_eq_left hbad] at hmb; cases hmb
            · rw [ite_eq_right hbad] at hmb
              have hcontain : R.contains d = true := by
                by_cases hc : R.contains d = true
                · exact hc
                · exfalso; apply hbad
                  have hrc : R.contains d = false := Bool.eq_false_iff.mpr hc
                  rw [hrc]; simp
              have hdR : d ∈ R := List.mem_of_elem_eq_true hcontain
              let edges' := edges.filter (fun e => !e.contains d)
              have hv' : validResState (b'.set d defP) defP P (R.erase d) edges' none := by
                refine ⟨hndP, hndR.erase d, ?_, ?_, ?_, trivial, ?_⟩
                · intro p hp'; rw [Board.set_ne _ _ (fun h => hdisj d hdR (by rwa [← h]))]; exact hPe p hp'
                · intro p hp'
                  have hpd : p ≠ d := fun h => by subst h; exact not_mem_of_nodup_erase hndR hp'
                  rw [Board.set_ne _ _ hpd]; exact hRe p (List.mem_of_mem_erase hp')
                · intro p hp'; exact hdisj p (List.mem_of_mem_erase hp')
                · intro w
                  rcases hcov w with hb | hp' | hpv | ⟨e, he, hsube⟩
                  · exact Or.inl (block_add d w hb)
                  · exact Or.inr (Or.inl hp')
                  · exact False.elim hpv
                  · by_cases hde : e.contains d = true
                    · obtain ⟨_, k, hk⟩ := hsube d (List.mem_of_elem_eq_true hde)
                      exact Or.inl ⟨k, by rw [hk, Board.set_self]⟩
                    · right; right; right
                      have hdef : e.contains d = false := Bool.eq_false_iff.mpr hde
                      refine ⟨e, List.mem_filter.mpr ⟨he, by rw [hdef]; rfl⟩, ?_⟩
                      intro q hq
                      have hqd : q ≠ d := fun h => by
                        subst h; have := List.elem_eq_true_of_mem hq
                        rw [show e.contains q = true from this] at hdef; cases hdef
                      exact ⟨mem_erase_of_ne (hsube q hq).1 hqd, (hsube q hq).2⟩
              exact ih d (hRe d hdR) f P (R.erase d) edges' none sub
                (by simpa [Player.opp_opp] using hv')
                (by dsimp only; rw [decide_eq_false (Player.opp_ne defP)]; exact hmb)
                (fun _ => rfl)

/-- Top-level pure-kernel corollary for proof-carrying `MBStrat`. -/
theorem not_wins_of_mbStrat {n : Nat} {fuel : Nat} {defP : Player} {b : Board n} {turn : Player}
    {P : Pairing n} {R : List (Pos n)} {edges : List (List (Pos n))} {st : MBStrat n}
    (hv : validResState b defP P R edges none)
    (hmb : checkMBStrat fuel R edges (decide (turn = defP)) st = true) :
    ¬ Wins defP.opp b turn :=
  fun hw => mbStrat_sound fuel defP b turn P R edges none st hw hv hmb (fun _ => rfl)

/-- Decidable executable check for `validResState b defP P R edges none`! -/
def validResStateBool {n : Nat} (b : Board n) (defP : Player)
    (P : Pairing n) (R : List (Pos n)) (edges : List (List (Pos n))) : Bool :=
  P.endpoints.Nodup &&
  R.Nodup &&
  P.endpoints.all (fun p => b p == none) &&
  R.all (fun p => b p == none) &&
  R.all (fun p => !P.endpoints.contains p) &&
  (Line5.allWindows n).all fun w =>
    (List.finRange 5).any (fun k => b (w.cell k) == some defP) ||
    P.any (fun pr => (List.finRange 5).any (fun k => w.cell k == pr.1) &&
                     (List.finRange 5).any (fun k => w.cell k == pr.2)) ||
    edges.any (fun e => e.all fun q =>
      R.contains q && (List.finRange 5).any (fun k => w.cell k == q))

theorem validResStateBool_sound {n : Nat} {b : Board n} {defP : Player}
    {P : Pairing n} {R : List (Pos n)} {edges : List (List (Pos n))}
    (h : validResStateBool b defP P R edges = true) :
    validResState b defP P R edges none := by
  simp only [validResStateBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hndP, hndR⟩, hPe⟩, hRe⟩, hdisj⟩, hcov⟩ := h
  refine ⟨hndP, hndR, hPe, hRe, ?_, trivial, ?_⟩
  · intro p hp hpP
    have := hdisj p hp
    have := List.elem_eq_true_of_mem hpP
    simp_all
  · intro w
    rcases hcov w (Line5.mem_allWindows w) with (⟨k, _, hk⟩ | ⟨pr, hpr, ⟨k1, _, hk1⟩, ⟨k2, _, hk2⟩⟩) | ⟨e, he, hsub⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr (Or.inl ⟨pr, hpr, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨e, he, fun q hq => ?_⟩))
      obtain ⟨hqr, k, _, hk⟩ := hsub q hq
      exact ⟨List.mem_of_elem_eq_true hqr, k, hk⟩

end ResHyper
end Wuziqi
