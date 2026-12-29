import Wuziqi.Spec

/-!
# Wuziqi.Tactics — Sound Threat-Space Proof Rules for Compact `15×15` VCT Proofs

Four zero-`sorry`, zero-`native_decide` lemmas collapsing Freestyle Gomoku threat nodes
from ~220 replies down to 0–6 branches:

1. `wins_by_five`         — Playing `m` completes window `w` (0 replies).
2. `wins_by_fork4`        — Playing `m` creates two winning threats `(f₁, w₁)` and `(f₂, w₂)`
                            with no common empty cell (0 replies; covers open-4 and double-4).
3. `wins_by_forced_four`  — Playing `m` creates a single winning threat `(f, w)`;
                            Defender MUST block `f` (1 reply).
4. `wins_by_open3_auto`   — Playing `m` creates an `open3` continuation `f` giving a `fork4`
                            `(g₁, w₁), (g₂, w₂)`. Any Defender move `d` outside `defs`
                            (where `defs` covers `f, w₁, w₂` and every unblocked `3+` opponent window)
                            immediately loses to `wins_by_fork4` at `f`!
-/

namespace Wuziqi

/-- Count how many cells of window `w` are occupied by player `p` on board `b`. -/
def Line5.countPlayer {n : Nat} (b : Board n) (w : Line5 n) (p : Player) : Nat :=
  (if b (w.cell 0) == some p then 1 else 0) +
  (if b (w.cell 1) == some p then 1 else 0) +
  (if b (w.cell 2) == some p then 1 else 0) +
  (if b (w.cell 3) == some p then 1 else 0) +
  (if b (w.cell 4) == some p then 1 else 0)

theorem Line5.countPlayer_set_le_succ {n : Nat} (b : Board n) (w : Line5 n) (d : Pos n) (p : Player) :
    w.countPlayer (b.set d p) p ≤ w.countPlayer b p + 1 := by
  unfold countPlayer
  have step : ∀ (k : Fin 5),
      (if (b.set d p) (w.cell k) == some p then 1 else 0) ≤
      (if b (w.cell k) == some p then 1 else 0) + (if w.cell k = d then 1 else 0) := by
    intro k
    by_cases h : w.cell k = d
    · subst h; simp [Board.set_self]
    · simp [Board.set_ne _ _ h]
  have uniq :
      (if w.cell 0 = d then 1 else 0) + (if w.cell 1 = d then 1 else 0) +
      (if w.cell 2 = d then 1 else 0) + (if w.cell 3 = d then 1 else 0) +
      (if w.cell 4 = d then 1 else 0) ≤ 1 := by
    have ne := fun {i j : Fin 5} (h : i ≠ j) => Line5.cell_ne w h
    by_cases h0 : w.cell 0 = d
    · have h1 : w.cell 1 ≠ d := fun e => ne (by decide) (h0.trans e.symm)
      have h2 : w.cell 2 ≠ d := fun e => ne (by decide) (h0.trans e.symm)
      have h3 : w.cell 3 ≠ d := fun e => ne (by decide) (h0.trans e.symm)
      have h4 : w.cell 4 ≠ d := fun e => ne (by decide) (h0.trans e.symm)
      simp [h0, h1, h2, h3, h4]
    · by_cases h1 : w.cell 1 = d
      · have h2 : w.cell 2 ≠ d := fun e => ne (by decide) (h1.trans e.symm)
        have h3 : w.cell 3 ≠ d := fun e => ne (by decide) (h1.trans e.symm)
        have h4 : w.cell 4 ≠ d := fun e => ne (by decide) (h1.trans e.symm)
        simp [h0, h1, h2, h3, h4]
      · by_cases h2 : w.cell 2 = d
        · have h3 : w.cell 3 ≠ d := fun e => ne (by decide) (h2.trans e.symm)
          have h4 : w.cell 4 ≠ d := fun e => ne (by decide) (h2.trans e.symm)
          simp [h0, h1, h2, h3, h4]
        · by_cases h3 : w.cell 3 = d
          · have h4 : w.cell 4 ≠ d := fun e => ne (by decide) (h3.trans e.symm)
            simp [h0, h1, h2, h3, h4]
          · by_cases h4 : w.cell 4 = d <;> simp [h0, h1, h2, h3, h4]
  have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3; have s4 := step 4
  omega

theorem Line5.countPlayer_set_not_contains {n : Nat} (b : Board n) (w : Line5 n)
    {d : Pos n} (p q : Player) (hnc : ¬ w.Contains d) :
    w.countPlayer (b.set d p) q = w.countPlayer b q := by
  have ne : ∀ k : Fin 5, w.cell k ≠ d := fun k h => hnc ⟨k, h⟩
  simp [countPlayer, Board.set_ne _ _ (ne 0), Board.set_ne _ _ (ne 1),
    Board.set_ne _ _ (ne 2), Board.set_ne _ _ (ne 3), Board.set_ne _ _ (ne 4)]

theorem Line5.countPlayer_set_other_le {n : Nat} (b : Board n) (w : Line5 n)
    (d : Pos n) (p : Player) :
    w.countPlayer (b.set d p.opp) p ≤ w.countPlayer b p := by
  unfold countPlayer
  have step : ∀ k : Fin 5,
      (if (b.set d p.opp) (w.cell k) == some p then 1 else 0) ≤
      (if b (w.cell k) == some p then 1 else 0) := by
    intro k
    by_cases h : w.cell k = d
    · rw [h, Board.set_self]; simp [Player.opp_ne p]
    · rw [Board.set_ne _ _ h]; exact Nat.le_refl _
  have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3; have s4 := step 4
  omega

theorem Line5.countPlayer_eq_five_of_filled {n : Nat} {b : Board n} {w : Line5 n} {p : Player}
    (h : w.FilledBy b p) : w.countPlayer b p = 5 := by
  simp [countPlayer, h 0, h 1, h 2, h 3, h 4]

/-- If every window has at most 3 stones of `p`, then `p` cannot win even after 1 extra move. -/
theorem not_wonBy_set_of_le_three {n : Nat} {b : Board n} {p : Player}
    (h : ∀ w : Line5 n, w.countPlayer b p ≤ 3) (d : Pos n) :
    ¬ WonBy (b.set d p) p := by
  rintro ⟨w, hw⟩
  have h5 := Line5.countPlayer_eq_five_of_filled hw
  have hle := Line5.countPlayer_set_le_succ b w d p
  have h3 := h w
  omega

/-- If every window has at most 3 stones of `p`, then `¬ WonBy b p`. -/
theorem not_wonBy_of_le_three {n : Nat} {b : Board n} {p : Player}
    (h : ∀ w : Line5 n, w.countPlayer b p ≤ 3) : ¬ WonBy b p := by
  rintro ⟨w, hw⟩
  have h5 := Line5.countPlayer_eq_five_of_filled hw
  have h3 := h w
  omega

private theorem not_wonBy_set_self_opp {n : Nat} {b : Board n} {m : Pos n} {target : Player}
    (hno : ¬ WonBy b target.opp) : ¬ WonBy (b.set m target) target.opp := by
  simpa [Player.opp_opp] using not_wonBy_set_other (q := m) hno

/-- Rule 1 (Immediate Five):
    Playing `m` completes window `w` and wins immediately. -/
theorem wins_by_five {n : Nat} {target : Player} {b : Board n}
    (m : Pos n) (w : Line5 n)
    (hno : ¬ WonBy b target.opp)
    (hm : b m = none)
    (hfill : w.FilledBy (b.set m target) target) :
    Wins target b target :=
  Wins.step_target m hno hm (Wins.now ⟨w, hfill⟩ (not_wonBy_set_self_opp hno))

/-- Rule 2 (Fork-4: Open-4 or Double-4):
    Playing `m` creates two empty winning squares `f₁, f₂` completing `w₁, w₂`
    such that no single empty cell blocks both `w₁` and `w₂`. -/
theorem wins_by_fork4 {n : Nat} {target : Player} {b : Board n}
    (m f₁ f₂ : Pos n) (w₁ w₂ : Line5 n)
    (hno : ¬ WonBy b target.opp)
    (hm : b m = none)
    (hno_opp_next : ∀ d : Pos n, (b.set m target) d = none →
      ¬ WonBy ((b.set m target).set d target.opp) target.opp)
    (hf₁ : (b.set m target) f₁ = none)
    (hf₂ : (b.set m target) f₂ = none)
    (hw₁ : w₁.FilledBy ((b.set m target).set f₁ target) target)
    (hw₂ : w₂.FilledBy ((b.set m target).set f₂ target) target)
    (hno_common_empty : ∀ d : Pos n, (b.set m target) d = none →
      ¬ (w₁.Contains d ∧ w₂.Contains d)) :
    Wins target b target := by
  let b1 := b.set m target
  by_cases hwb : WonBy b1 target
  · exact Wins.step_target m hno hm (Wins.now hwb (not_wonBy_set_self_opp hno))
  · refine Wins.step_target m hno hm ?_
    refine Wins.step_opp hwb (not_wonBy_set_self_opp hno) ⟨f₁, hf₁⟩ fun d hd => ?_
    have hno_d := hno_opp_next d hd
    have hnot_both := hno_common_empty d hd
    by_cases hc1 : w₁.Contains d
    · have hnc2 : ¬ w₂.Contains d := fun hc2 => hnot_both ⟨hc1, hc2⟩
      have hdf2 : f₂ ≠ d := by
        intro h; subst h
        apply hwb
        refine ⟨w₂, fun k => ?_⟩
        have hk := hw₂ k
        have hkf : w₂.cell k ≠ f₂ := fun e => hnc2 ⟨k, e⟩
        rwa [Board.set_ne _ _ hkf] at hk
      have hf₂' : (b1.set d target.opp) f₂ = none := by
        rw [Board.set_ne _ _ hdf2]; exact hf₂
      refine wins_by_five f₂ w₂ hno_d hf₂' fun k => ?_
      have hk := hw₂ k
      have hkd : w₂.cell k ≠ d := fun h => hnc2 ⟨k, h⟩
      by_cases hkf : w₂.cell k = f₂
      · rw [hkf, Board.set_self]
      · rw [Board.set_ne _ _ hkf, Board.set_ne _ _ hkd]
        rwa [Board.set_ne _ _ hkf] at hk
    · have hdf1 : f₁ ≠ d := by
        intro h; subst h
        apply hwb
        refine ⟨w₁, fun k => ?_⟩
        have hk := hw₁ k
        have hkf : w₁.cell k ≠ f₁ := fun e => hc1 ⟨k, e⟩
        rwa [Board.set_ne _ _ hkf] at hk
      have hf₁' : (b1.set d target.opp) f₁ = none := by
        rw [Board.set_ne _ _ hdf1]; exact hf₁
      refine wins_by_five f₁ w₁ hno_d hf₁' fun k => ?_
      have hk := hw₁ k
      have hkd : w₁.cell k ≠ d := fun h => hc1 ⟨k, h⟩
      by_cases hkf : w₁.cell k = f₁
      · rw [hkf, Board.set_self]
      · rw [Board.set_ne _ _ hkf, Board.set_ne _ _ hkd]
        rwa [Board.set_ne _ _ hkf] at hk

/-- Rule 3 (Forced Four / Half-Four):
    Playing `m` creates a winning threat `(f, w)` where `f` is the unique empty cell of `w`.
    Defender MUST play `f`; every other move loses immediately! -/
theorem wins_by_forced_four {n : Nat} {target : Player} {b : Board n}
    (m f : Pos n) (w : Line5 n)
    (hno : ¬ WonBy b target.opp)
    (hm : b m = none)
    (hno_opp_next : ∀ d : Pos n, (b.set m target) d = none → d ≠ f →
      ¬ WonBy ((b.set m target).set d target.opp) target.opp)
    (hf : (b.set m target) f = none)
    (hw : w.FilledBy ((b.set m target).set f target) target)
    (huniq_empty : ∀ d : Pos n, (b.set m target) d = none → w.Contains d → d = f)
    (hsub : Wins target ((b.set m target).set f target.opp) target) :
    Wins target b target := by
  let b1 := b.set m target
  by_cases hwb : WonBy b1 target
  · exact Wins.step_target m hno hm (Wins.now hwb (not_wonBy_set_self_opp hno))
  · refine Wins.step_target m hno hm ?_
    refine Wins.step_opp hwb (not_wonBy_set_self_opp hno) ⟨f, hf⟩ fun d hd => ?_
    by_cases hdf : d = f
    · subst hdf; exact hsub
    · have hno_d := hno_opp_next d hd hdf
      have hf' : (b1.set d target.opp) f = none := by
        rw [Board.set_ne _ _ (Ne.symm hdf)]; exact hf
      refine wins_by_five f w hno_d hf' fun k => ?_
      have hk := hw k
      have hkd : w.cell k ≠ d := fun h => hdf (huniq_empty d hd ⟨k, h⟩)
      by_cases hkf : w.cell k = f
      · rw [hkf, Board.set_self]
      · rw [Board.set_ne _ _ hkf, Board.set_ne _ _ hkd]
        rwa [Board.set_ne _ _ hkf] at hk

/-- Rule 4 (Forced Open-Three with automatic outside-defense elimination!):
    `target` plays `m`, preparing a killer `fork4` via `f` with winning windows `(g₁, w₁)` and `(g₂, w₂)`.
    If `defs` covers:
      1. `f`, every cell of `w₁`, every cell of `w₂`, AND
      2. every empty cell of any opponent window that already has `≥ 3` stones on `b1`
         (actually `≥ 3` and unblocked, or simply `countPlayer b1 w target.opp ≥ 3`!),
    then ANY Defender move `d ∉ defs` loses immediately to `wins_by_fork4` playing `f`! -/
theorem wins_by_open3_auto {n : Nat} {target : Player} {b : Board n}
    (m f g₁ g₂ : Pos n) (w₁ w₂ : Line5 n) (defs : List (Pos n))
    (hno : ¬ WonBy b target.opp)
    (hm : b m = none)
    (hf : (b.set m target) f = none)
    (hg₁ : ((b.set m target).set f target) g₁ = none)
    (hg₂ : ((b.set m target).set f target) g₂ = none)
    (hw₁ : w₁.FilledBy (((b.set m target).set f target).set g₁ target) target)
    (hw₂ : w₂.FilledBy (((b.set m target).set f target).set g₂ target) target)
    (hno_common_empty : ∀ e : Pos n, ((b.set m target).set f target) e = none →
      ¬ (w₁.Contains e ∧ w₂.Contains e))
    (hf_in : f ∈ defs)
    (hg₁_in : g₁ ∈ defs)
    (hg₂_in : g₂ ∈ defs)
    (hw₁_in : ∀ k : Fin 5, (b.set m target) (w₁.cell k) = none → w₁.cell k ∈ defs)
    (hw₂_in : ∀ k : Fin 5, (b.set m target) (w₂.cell k) = none → w₂.cell k ∈ defs)
    (hopp_three_in_defs : ∀ w : Line5 n,
      (∀ k : Fin 5, (b.set m target) (w.cell k) ≠ some target) →
      w.countPlayer (b.set m target) target.opp ≥ 3 →
      ∀ k : Fin 5, (b.set m target) (w.cell k) = none → w.cell k ∈ defs)
    (hopp_le_three : ∀ w : Line5 n,
      (∀ k : Fin 5, (b.set m target) (w.cell k) ≠ some target) →
      w.countPlayer (b.set m target) target.opp ≤ 3)
    (hdefs : ∀ d : Pos n, (b.set m target) d = none → d ∈ defs →
      Wins target ((b.set m target).set d target.opp) target) :
    Wins target b target := by
  let b1 := b.set m target
  by_cases hwb : WonBy b1 target
  · exact Wins.step_target m hno hm (Wins.now hwb (not_wonBy_set_self_opp hno))
  · refine Wins.step_target m hno hm ?_
    refine Wins.step_opp hwb (not_wonBy_set_self_opp hno) ⟨f, hf⟩ fun d hd => ?_
    by_cases hmem : d ∈ defs
    · exact hdefs d hd hmem
    · have hne_f : d ≠ f := fun h => hmem (h ▸ hf_in)
      have hg₁_ne_d : g₁ ≠ d := fun h => hmem (h ▸ hg₁_in)
      have hg₂_ne_d : g₂ ≠ d := fun h => hmem (h ▸ hg₂_in)
      have hnc1 : ¬ w₁.Contains d := fun ⟨k, hk⟩ => hmem (hk ▸ hw₁_in k (hk ▸ hd))
      have hnc2 : ¬ w₂.Contains d := fun ⟨k, hk⟩ => hmem (hk ▸ hw₂_in k (hk ▸ hd))
      -- Every unblocked opponent window on b2 = b1.set d opp still has ≤ 3 opponent stones!
      have hbound_d : ∀ w : Line5 n,
          (∀ k : Fin 5, (b1.set d target.opp) (w.cell k) ≠ some target) →
          w.countPlayer (b1.set d target.opp) target.opp ≤ 3 := by
        intro w hnb
        have hnb1 : ∀ k : Fin 5, b1 (w.cell k) ≠ some target := fun k hk =>
          hnb k (by
            by_cases hkd : w.cell k = d
            · rw [hkd] at hk; exfalso; rw [show b1 d = none from hd] at hk; cases hk
            · rwa [Board.set_ne _ _ hkd])
        by_cases hge3 : w.countPlayer b1 target.opp ≥ 3
        · have hncw : ¬ w.Contains d := fun ⟨k, hk⟩ =>
            hmem (hk ▸ hopp_three_in_defs w hnb1 hge3 k (hk ▸ hd))
          rw [Line5.countPlayer_set_not_contains b1 w target.opp target.opp hncw]
          exact hopp_le_three w hnb1
        · have hle := Line5.countPlayer_set_le_succ b1 w d target.opp
          omega
      have hno_d : ¬ WonBy (b1.set d target.opp) target.opp := by
        rintro ⟨w, hw⟩
        have hnb : ∀ k, (b1.set d target.opp) (w.cell k) ≠ some target := fun k hk => by
          rw [hw k] at hk; exact Player.opp_ne target (Option.some.inj hk)
        have h5 := Line5.countPlayer_eq_five_of_filled hw
        have h3 := hbound_d w hnb
        omega
      let b2 := b1.set d target.opp
      have hf' : b2 f = none := by
        change (b1.set d target.opp) f = none
        rw [Board.set_ne _ _ (Ne.symm hne_f)]; exact hf
      have hno_next : ∀ e : Pos n, (b2.set f target) e = none →
          ¬ WonBy ((b2.set f target).set e target.opp) target.opp := by
        intro e _ ⟨w, hw⟩
        have hnb : ∀ k, ((b2.set f target).set e target.opp) (w.cell k) ≠ some target :=
          fun k hk => by rw [hw k] at hk; exact Player.opp_ne target (Option.some.inj hk)
        have hnb_b2 : ∀ k, b2 (w.cell k) ≠ some target := fun k hk => by
          by_cases hke : w.cell k = e
          · have hek := hw k
            rw [hke, Board.set_self] at hek
            -- e was empty on b2.set f target, so e ≠ f and doesn't affect w.cell k = e!
            exact absurd (by
              have : (b2.set f target) e = none := by assumption
              by_cases hkf : e = f
              · subst hkf; simp at this
              · rw [Board.set_ne _ _ hkf, ← hke, hk] at this; cases this) id
          · by_cases hkf : w.cell k = f
            · exact hnb k (by rw [Board.set_ne _ _ hke, hkf, Board.set_self])
            · exact hnb k (by rw [Board.set_ne _ _ hke, Board.set_ne _ _ hkf, hk])
        have h5 := Line5.countPlayer_eq_five_of_filled hw
        have h1 := Line5.countPlayer_set_le_succ (b2.set f target) w e target.opp
        have h2 : w.countPlayer (b2.set f target) target.opp ≤ w.countPlayer b2 target.opp := by
          simpa [Player.opp_opp] using Line5.countPlayer_set_other_le b2 w f target.opp
        have h3 : w.countPlayer b2 target.opp ≤ 3 := hbound_d w hnb_b2
        omega
      have hg₁' : (b2.set f target) g₁ = none := by
        rw [Board.set_comm b1 hne_f target.opp target, Board.set_ne _ _ hg₁_ne_d, hg₁]
      have hg₂' : (b2.set f target) g₂ = none := by
        rw [Board.set_comm b1 hne_f target.opp target, Board.set_ne _ _ hg₂_ne_d, hg₂]
      refine wins_by_fork4 f g₁ g₂ w₁ w₂ hno_d hf' hno_next hg₁' hg₂' ?_ ?_ ?_
      · intro k
        have hk := hw₁ k
        have hkd : w₁.cell k ≠ d := fun h => hnc1 ⟨k, h⟩
        rw [Board.set_comm b1 hne_f target.opp target]
        by_cases hkg : w₁.cell k = g₁
        · rw [hkg, Board.set_self]
        · rw [Board.set_ne _ _ hkg, Board.set_ne _ _ hkd]
          rwa [Board.set_ne _ _ hkg] at hk
      · intro k
        have hk := hw₂ k
        have hkd : w₂.cell k ≠ d := fun h => hnc2 ⟨k, h⟩
        rw [Board.set_comm b1 hne_f target.opp target]
        by_cases hkg : w₂.cell k = g₂
        · rw [hkg, Board.set_self]
        · rw [Board.set_ne _ _ hkg, Board.set_ne _ _ hkd]
          rwa [Board.set_ne _ _ hkg] at hk
      · intro e he
        have he' : (b1.set f target) e = none := by
          rw [Board.set_comm b1 hne_f target.opp target] at he
          by_cases hed : e = d
          · subst hed; simp at he
          · rwa [Board.set_ne _ _ hed] at he
        exact hno_common_empty e he'

/-- Fast sparse-board check: if every `p`-stone of `b` is listed in `stones`
    (`∀ q, b q = some p → q ∈ stones`), and `P` holds for every window containing
    some cell in `stones` (and `P w` holds trivially when `w.countPlayer b p = 0`),
    then `P w` holds for ALL windows `w : Line5 n`! -/
theorem forall_windows_of_stones {n : Nat} {b : Board n} {p : Player}
    (stones : List (Pos n))
    (hcover : ∀ q : Pos n, b q = some p → q ∈ stones)
    (w : Line5 n)
    (hzero : w.countPlayer b p = 0 → False) :
    ∃ q ∈ stones, w.Contains q := by
  apply Classical.byContradiction
  intro hall
  apply hzero
  have hne : ∀ k : Fin 5, b (w.cell k) ≠ some p := fun k hk =>
    hall ⟨w.cell k, hcover (w.cell k) hk, ⟨k, rfl⟩⟩
  simp [Line5.countPlayer, hne 0, hne 1, hne 2, hne 3, hne 4]

/-- Convert a stone list `stones : List (Pos n)` (all owned by `p`) into candidate windows. -/
def windowsOfPos {n : Nat} (q : Pos n) : List (Line5 n) :=
  let r := q.1.val; let c := q.2.val
  [0, 1, 2, 3, 4].flatMap fun k =>
    let hL  := if h : r < n ∧ c ≥ k ∧ c - k + 4 < n then [⟨r, c - k, .h, by simp [h.1]; omega⟩] else []
    let vL  := if h : r ≥ k ∧ r - k + 4 < n ∧ c < n then [⟨r - k, c, .v, by simp [h.2.2]; omega⟩] else []
    let d1L := if h : r ≥ k ∧ c ≥ k ∧ r - k + 4 < n ∧ c - k + 4 < n then [⟨r - k, c - k, .d1, by omega⟩] else []
    let d2L := if h : r ≥ k ∧ r - k + 4 < n ∧ c + k ≥ 4 ∧ c + k < n then [⟨r - k, c + k, .d2, by omega⟩] else []
    hL ++ vL ++ d1L ++ d2L

theorem mem_windowsOfPos {n : Nat} (w : Line5 n) (q : Pos n) (hc : w.Contains q) :
    w ∈ windowsOfPos q := by
  rcases hc with ⟨⟨k, hk⟩, hcell⟩
  rcases w with ⟨wr, wc, d, hv⟩
  have hk_mem : k ∈ ([0, 1, 2, 3, 4] : List Nat) := by
    match k, hk with | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp | 4, _ => simp | k+5, hk => omega
  unfold windowsOfPos
  rw [List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  cases d <;> simp only [Line5.cell] at hcell hv <;> subst q
  · have hc1 : wr < n ∧ wc + k ≥ k ∧ wc + k - k + 4 < n := by omega
    simp [hc1]; omega
  · have hc1 : wr + k ≥ k ∧ wr + k - k + 4 < n ∧ wc < n := by omega
    simp [hc1]; omega
  · have hc1 : wr + k ≥ k ∧ wc + k ≥ k ∧ wr + k - k + 4 < n ∧ wc + k - k + 4 < n := by omega
    simp [hc1]; omega
  · have hc1 : wr + k ≥ k ∧ wr + k - k + 4 < n ∧ wc - k + k ≥ 4 ∧ wc - k + k < n := by omega
    simp [hc1]; omega

/-- Fast sparse check that `p` has NOT already won (`no window has 5 stones of p`). -/
def noFiveOnStones {n : Nat} (b : Board n) (p : Player) (stones : List (Pos n)) : Bool :=
  stones.all fun q =>
    (windowsOfPos q).all fun w => decide (w.countPlayer b p ≤ 4)

theorem not_wonBy_of_noFive {n : Nat} {b : Board n} {p : Player} {stones : List (Pos n)}
    (hcover : ∀ q : Pos n, b q = some p → q ∈ stones)
    (hok : noFiveOnStones b p stones = true) : ¬ WonBy b p := by
  rintro ⟨w, hw⟩
  have h5 := Line5.countPlayer_eq_five_of_filled hw
  have hz : w.countPlayer b p ≠ 0 := by omega
  rcases forall_windows_of_stones stones hcover w hz with ⟨q, hqs, hcont⟩
  have hwm := mem_windowsOfPos w q hcont
  simp only [noFiveOnStones, List.all_eq_true, decide_eq_true_eq] at hok
  have h4 := hok q hqs w hwm
  omega

/-- Fast sparse check that `p` has NO *unblocked* window with `≥ 4` stones
    (so `p` cannot win right now or even after 1 extra move). -/
def noFourOnStones {n : Nat} (b : Board n) (p : Player) (stones : List (Pos n)) : Bool :=
  stones.all fun q =>
    (windowsOfPos q).all fun w =>
      ((List.finRange 5).any fun k => b (w.cell k) == some p.opp) || decide (w.countPlayer b p ≤ 3)

theorem noFourOnStones_sound {n : Nat} {b : Board n} {p : Player} {stones : List (Pos n)}
    (hcover : ∀ q : Pos n, b q = some p → q ∈ stones)
    (hok : noFourOnStones b p stones = true) :
    ∀ w : Line5 n, (∀ k : Fin 5, b (w.cell k) ≠ some p.opp) → w.countPlayer b p ≤ 3 := by
  intro w hnb
  by_cases hz : w.countPlayer b p = 0
  · omega
  · rcases forall_windows_of_stones stones hcover w hz with ⟨q, hqs, hcont⟩
    have hwm := mem_windowsOfPos w q hcont
    simp only [noFourOnStones, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok q hqs w hwm with ⟨k, _, hk⟩ | hle
    · exact absurd hk (hnb k)
    · exact hle

/-- Unblocked corollary: `¬ WonBy b p` from `noFourOnStones`. -/
theorem not_wonBy_of_noFour {n : Nat} {b : Board n} {p : Player} {stones : List (Pos n)}
    (hcover : ∀ q : Pos n, b q = some p → q ∈ stones)
    (hok : noFourOnStones b p stones = true) : ¬ WonBy b p := by
  rintro ⟨w, hw⟩
  have hnb : ∀ k : Fin 5, b (w.cell k) ≠ some p.opp := fun k hk => by
    rw [hw k] at hk; exact Player.ne_opp p (Option.some.inj hk)
  have h3 := noFourOnStones_sound hcover hok w hnb
  have h5 := Line5.countPlayer_eq_five_of_filled hw
  omega

/-- Unblocked corollary: `¬ WonBy (b.set d p) p` for any empty cell `d` from `noFourOnStones`. -/
theorem not_wonBy_set_of_noFour {n : Nat} {b : Board n} {p : Player} {stones : List (Pos n)}
    (hcover : ∀ q : Pos n, b q = some p → q ∈ stones)
    (hok : noFourOnStones b p stones = true) {d : Pos n} (hd : b d = none) :
    ¬ WonBy (b.set d p) p := by
  rintro ⟨w, hw⟩
  have hnb : ∀ k : Fin 5, b (w.cell k) ≠ some p.opp := fun k hk => by
    have := hw k
    by_cases hkd : w.cell k = d
    · rw [hkd, hd] at hk; cases hk
    · rw [Board.set_ne _ _ hkd, hk] at this
      exact Player.opp_ne p (Option.some.inj this)
  have h3 := noFourOnStones_sound hcover hok w hnb
  have h5 := Line5.countPlayer_eq_five_of_filled hw
  have hle := Line5.countPlayer_set_le_succ b w d p
  omega

/-- Fast sparse check for `wins_by_open3_auto`: every unblocked `p`-window touching `stones`
    has count `≤ 3`, and if count `≥ 3` then all its empty cells lie in `defs`. -/
def open3OppSafe {n : Nat} (b : Board n) (target : Player)
    (oppStones : List (Pos n)) (defs : List (Pos n)) : Bool :=
  oppStones.all fun q =>
    (windowsOfPos q).all fun w =>
      let unblk := (List.finRange 5).all fun k => b (w.cell k) != some target
      if unblk then
        let c := w.countPlayer b target.opp
        (c ≤ 3) && (c < 3 || (List.finRange 5).all fun k =>
          (b (w.cell k)).isSome || defs.contains (w.cell k))
      else true

theorem open3OppSafe_sound {n : Nat} {b : Board n} {target : Player}
    {oppStones : List (Pos n)} {defs : List (Pos n)}
    (hcover : ∀ q : Pos n, b q = some target.opp → q ∈ oppStones)
    (hok : open3OppSafe b target oppStones defs = true) :
    (∀ w : Line5 n, (∀ k : Fin 5, b (w.cell k) ≠ some target) →
      w.countPlayer b target.opp ≤ 3) ∧
    (∀ w : Line5 n, (∀ k : Fin 5, b (w.cell k) ≠ some target) →
      w.countPlayer b target.opp ≥ 3 →
      ∀ k : Fin 5, b (w.cell k) = none → w.cell k ∈ defs) := by
  have hcheck : ∀ w : Line5 n, (∀ k : Fin 5, b (w.cell k) ≠ some target) →
      w.countPlayer b target.opp = 0 ∨
      ((w.countPlayer b target.opp ≤ 3) ∧
       (w.countPlayer b target.opp < 3 ∨
        ∀ k : Fin 5, b (w.cell k) = none → w.cell k ∈ defs)) := by
    intro w hnb
    by_cases hz : w.countPlayer b target.opp = 0
    · left; exact hz
    · right
      rcases forall_windows_of_stones oppStones hcover w hz with ⟨q, hqs, hcont⟩
      have hwm := mem_windowsOfPos w q hcont
      simp only [open3OppSafe, List.all_eq_true] at hok
      have hw_ok := hok q hqs w hwm
      have hunblk : ∀ x : Fin 5, x ∈ List.finRange 5 → (b (w.cell x) != some target) = true := by
        intro x _; simp [hnb x]
      simp only [ite_eq_left hunblk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.contains_eq_mem] at hw_ok
      refine ⟨hw_ok.1, ?_⟩
      rcases hw_ok.2 with hlt | hmem
      · left; exact hlt
      · right; intro k hk
        rcases hmem k (List.mem_finRange k) with hs | hm
        · simp [hk] at hs
        · exact hm
  constructor
  · intro w hnb
    rcases hcheck w hnb with hz | ⟨hle, _⟩ <;> omega
  · intro w hnb hge k hk
    rcases hcheck w hnb with hz | ⟨_, hsub⟩
    · omega
    · rcases hsub with hlt | hmem
      · omega
      · exact hmem k hk

end Wuziqi
