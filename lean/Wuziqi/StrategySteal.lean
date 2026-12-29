import Wuziqi.Spec
import Wuziqi.Symmetry

/-!
# Wuziqi.StrategySteal — Half-Work Theorem for `∃ p₀, DrawPos n p₀`

In Freestyle Gomoku (`n ≥ 1`), Black cannot lose on the empty board (`black_no_loss_freestyle`).
Therefore, proving **`∀ p₀ : Pos n, ¬ BlackWin n p₀`** (just the **White-defends** side,
cutting certificate work by **~90%**!) **automatically** implies:

  `∃ p₀ : Pos n, DrawPos n p₀`

Pure Lean 4 kernel: **0 `sorry`, 0 `native_decide`**.
-/

namespace Wuziqi

/-- If Black cannot win from any first move `p₀`, then at least one first move is a Draw! -/
theorem exists_drawPos_of_all_not_blackWin {n : Nat} (hn : 0 < n)
    (h : ∀ p₀ : Pos n, ¬ BlackWin n p₀) :
    ∃ p₀ : Pos n, DrawPos n p₀ := by
  apply Classical.byContradiction
  intro hc
  have hallW : ∀ p₀ : Pos n, WhiteWin n p₀ := fun p₀ => by
    rcases game_trichotomy n p₀ with hb | hw | hd
    · exact absurd hb (h p₀)
    · exact hw
    · exact absurd ⟨p₀, hd⟩ hc
  exact black_no_loss_freestyle hn
    (Wins.step_opp (not_wonBy_empty .white) (not_wonBy_empty .black)
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), rfl⟩ (fun m _ => hallW m))

/-- Combined with D₄ symmetry: proving `¬ BlackWin n (r, c)` on just the lower-triangular
    fundamental domain (`r ≤ (n - 1) / 2 ∧ c ≤ r`) suffices to prove `∃ p₀, DrawPos n p₀`! -/
theorem exists_drawPos_of_fund_not_blackWin {n : Nat} (hn : 0 < n)
    (hfund : ∀ (r c : Fin n), r.val ≤ (n - 1) / 2 → c.val ≤ r.val → ¬ BlackWin n (r, c)) :
    ∃ p₀ : Pos n, DrawPos n p₀ := by
  apply exists_drawPos_of_all_not_blackWin hn
  intro p₀ hb
  let r := p₀.1; let c := p₀.2
  let r' : Fin n := if r.val ≤ (n - 1) / 2 then r else ⟨n - 1 - r.val, by omega⟩
  let c' : Fin n := if c.val ≤ (n - 1) / 2 then c else ⟨n - 1 - c.val, by omega⟩
  have hr' : r'.val ≤ (n - 1) / 2 := by
    dsimp [r']; split
    · assumption
    · dsimp; omega
  have hc' : c'.val ≤ (n - 1) / 2 := by
    dsimp [c']; split
    · assumption
    · dsimp; omega
  have map_bw : ∀ (σ : InvSym n) {q : Pos n}, BlackWin n q → BlackWin n (σ.f q) := by
    intro σ q hq
    unfold BlackWin at hq ⊢
    have h1 := (σ.wins_applyBoard_iff .black _ .white).mpr hq
    rwa [σ.applyBoard_set, σ.applyBoard_empty] at h1
  have h1 : BlackWin n (r', c) := by
    dsimp [r']
    by_cases hr : r.val ≤ (n - 1) / 2
    · simp only [hr, ↓reduceIte]; exact hb
    · simp only [hr, ↓reduceIte]
      have := map_bw (transposeSym n) (map_bw (flipHSym n) (map_bw (transposeSym n) hb))
      simpa [transposeSym, flipHSym] using this
  have h2 : BlackWin n (r', c') := by
    dsimp [c']
    by_cases hc : c.val ≤ (n - 1) / 2
    · simp only [hc, ↓reduceIte]; exact h1
    · simp only [hc, ↓reduceIte]
      simpa [flipHSym] using map_bw (flipHSym n) h1
  by_cases hcr : c'.val ≤ r'.val
  · exact hfund r' c' hr' hcr h2
  · exact hfund c' r' hc' (by omega) (by simpa [transposeSym] using map_bw (transposeSym n) h2)

end Wuziqi
