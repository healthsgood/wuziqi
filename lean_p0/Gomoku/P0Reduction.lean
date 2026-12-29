import Gomoku.Classes

namespace Gomoku
open Color

/-- After color swap (`1.B p0, 2.W H8` ↦ `B:{H8}, W:{p0}` with Black/White swapped),
    White's forced win from `1.B p0` reduces to showing `BW (classRootP0 w p0) d`
    for every legal third move `w ∉ {center, p0}`. -/
def whiteWinRootP0 (p0 : Cell) : Position :=
  ⟨put (put empty.board white p0) black center, white⟩

theorem p0_symmetry (s : Sym) (w p0 : Cell) (d : Nat) :
    BW (classRootP0 (s.cell w) (s.cell p0)) d ↔ BW (classRootP0 w p0) d := by
  unfold classRootP0
  have eq1 := s.on_put first white w
  rw [s.fixedFirst] at eq1
  have eq2 := s.on_put (put first white w) white p0
  rw [← eq1] at eq2
  rw [eq2, s.bw]

theorem classRootP0_comm {w p0 : Cell} (hne : w ≠ p0) :
    classRootP0 w p0 = classRootP0 p0 w := by
  unfold classRootP0
  congr 1
  funext q
  by_cases hqw : q = w
  · subst hqw; simp [put, hne]
  · by_cases hqp : q = p0
    · subst hqp; simp [put, Ne.symm hne]
    · simp [put, hqw, hqp]

theorem whiteReply_short_p0 (p0 w : Cell) :
    ¬ Five (put (put (put empty.board white p0) black center) white w) white := by
  -- Only two white stones exist (`p0` and `w`); a 5-window has 5 distinct cells.
  rintro ⟨win, hw⟩
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have only_two : ∀ p, put (put (put empty.board white p0) black center) white w p = some white →
      p = w ∨ p = p0 := by
    intro p hp
    by_cases hpw : p = w
    · exact Or.inl hpw
    · rw [put_other hpw] at hp
      by_cases hpc : p = center
      · subst hpc; simp [put] at hp
      · rw [put_other hpc] at hp
        by_cases hpp : p = p0
        · exact Or.inr hpp
        · simp [put, empty, hpp] at hp
  rcases only_two _ h0 with e0 | e0 <;>
  rcases only_two _ h1 with e1 | e1 <;>
  rcases only_two _ h2 with e2 | e2
  · exact absurd (cell_injective win (e0.trans e1.symm)) (by decide)
  · exact absurd (cell_injective win (e0.trans e1.symm)) (by decide)
  · exact absurd (cell_injective win (e0.trans e2.symm)) (by decide)
  · exact absurd (cell_injective win (e1.trans e2.symm)) (by decide)
  · exact absurd (cell_injective win (e1.trans e2.symm)) (by decide)
  · exact absurd (cell_injective win (e0.trans e2.symm)) (by decide)
  · exact absurd (cell_injective win (e0.trans e1.symm)) (by decide)
  · exact absurd (cell_injective win (e0.trans e1.symm)) (by decide)

theorem white_after_p0_board (p0 w : Cell) (hne_pc : p0 ≠ center) :
    put (put (put empty.board white p0) black center) white w = (classRootP0 w p0).board := by
  unfold classRootP0 first
  dsimp only
  funext q
  by_cases hqw : q = w
  · subst hqw
    by_cases hqp : q = p0
    · subst hqp; simp [put]
    · simp [put, hqp]
  · rw [put_other hqw]
    by_cases hqp : q = p0
    · subst hqp
      simp [put, hne_pc]
    · simp [put, empty, hqw, hqp]

/-- General D₄-cover reduction for `WhiteWin 15 p0` (in `Gomoku.BW` color-swapped form):
    If `cover` is a finite list of `(w', p0')` pairs with `BW (classRootP0 w' p0') d` (`d ≤ b`)
    such that every legal move `q ∉ {center, p0}` maps under some `s ∈ D₄` to either `(w', p0')`
    or `(p0', w')` in `cover`, then White forces a win after `1.B p0, 2.W H8` in `≤ b + 1` plies. -/
theorem p0_reduction {p0 : Cell} {b : Nat} (hne_pc : p0 ≠ center)
    (cover : List (Cell × Cell))
    (hcover : ∀ q : Cell, q ≠ center → q ≠ p0 →
      ∃ s : Sym, ∃ pair ∈ cover, pair.1 ≠ pair.2 ∧
        ((s.cell q = pair.1 ∧ s.cell p0 = pair.2) ∨
         (s.cell q = pair.2 ∧ s.cell p0 = pair.1)))
    (hcerts : ∀ pair ∈ cover, ∃ d, d ≤ b ∧ BW (classRootP0 pair.1 pair.2) d) :
    BW (whiteWinRootP0 p0) (b + 1) := by
  unfold whiteWinRootP0
  rw [BW]
  refine ⟨⟨?_, ?_⟩, fun q hq => ?_⟩
  · exact if p0 = (0, 0) then (0, 1) else (0, 0)
  · by_cases hp : p0 = (0, 0)
    · subst hp; simp [put, empty, center]
    · simp [put, empty, center, hp, Ne.symm hp]
  · have hqc : q ≠ center := by
      intro h; subst h; simp [put] at hq
    have hqp : q ≠ p0 := by
      intro h; subst h; simp [put, hne_pc] at hq
    refine ⟨whiteReply_short_p0 p0 q, ?_⟩
    rw [white_after_p0_board p0 q hne_pc]
    obtain ⟨s, pair, hmem, hne_pair, hmap⟩ := hcover q hqc hqp
    obtain ⟨d, hle, hwin⟩ := hcerts pair hmem
    rcases hmap with ⟨hq_eq, hp_eq⟩ | ⟨hq_eq, hp_eq⟩
    · have h1 : BW (classRootP0 (s.cell q) (s.cell p0)) d := by rwa [hq_eq, hp_eq]
      exact ((p0_symmetry s q p0 d).mp h1).mono hle
    · have h1 : BW (classRootP0 pair.2 pair.1) d := by
        rwa [classRootP0_comm (Ne.symm hne_pair)]
      have h2 : BW (classRootP0 (s.cell q) (s.cell p0)) d := by rwa [hq_eq, hp_eq]
      exact ((p0_symmetry s q p0 d).mp h2).mono hle

/-- Full color-swapped `WhiteWin` check for `1.B p0` (with 2nd move `2.W H8` replying to `p0`),
    in `≤ b + 2` plies. Note `Gomoku.BW` is from the winning player's (here, White's) perspective. -/
theorem p0_white_win_of_cover {p0 : Cell} {b : Nat} (hne_pc : p0 ≠ center)
    (cover : List (Cell × Cell))
    (hcover : ∀ q : Cell, q ≠ center → q ≠ p0 →
      ∃ s : Sym, ∃ pair ∈ cover, pair.1 ≠ pair.2 ∧
        ((s.cell q = pair.1 ∧ s.cell p0 = pair.2) ∨
         (s.cell q = pair.2 ∧ s.cell p0 = pair.1)))
    (hcerts : ∀ pair ∈ cover, ∃ d, d ≤ b ∧ BW (classRootP0 pair.1 pair.2) d) :
    BW ⟨put empty.board white p0, black⟩ (b + 2) := by
  change BW ⟨put empty.board white p0, black⟩ ((b + 1) + 1)
  rw [BW]
  refine ⟨center, by simp [put, empty, Ne.symm hne_pc], .inr ⟨?_, ?_⟩⟩
  · apply singleStone (a := center)
    intro p hp
    by_cases hpc : p = center
    · exact hpc
    · rw [put_other hpc] at hp
      by_cases hpp : p = p0
      · subst hpp; simp [put] at hp
      · simp [put, empty, hpp] at hp
  · exact p0_reduction hne_pc cover hcover hcerts

end Gomoku
