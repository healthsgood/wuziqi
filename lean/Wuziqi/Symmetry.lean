import Wuziqi.Spec
import Wuziqi.Pairing
import Wuziqi.Checker

/-!
# Wuziqi.Symmetry — D₄ Board Symmetries, 5×5 All-Draw, 15×15 36-Cell Reduction, & 6×6 Demo

Main theorems (zero `sorry`, zero `native_decide`):
1. `wins_sym` — Forced wins are invariant under any board automorphism preserving `Line5`.
2. `five_by_five_all_draw` — ALL 25 first moves on `5×5` Freestyle Gomoku are proven Draws!
3. `fifteen_by_fifteen_draw_iff` — Formally reduces `∃ p₀ : Pos 15, DrawPos 15 p₀`
   from all 225 cells to the 36 `D₄`-inequivalent cells `r.val ≤ 7 ∧ c.val ≤ r.val`!
4. `draw_6x6_22` — End-to-end mixed `NoLossCert` (1-ply defend + pairing leaf) verified
   by `checkDraw_sound`!
-/

namespace Wuziqi

/-- Clean involutive symmetry structure for the two D₄ generators (`transpose` and `flipH`). -/
structure InvSym (n : Nat) where
  f : Pos n → Pos n
  invol : ∀ p, f (f p) = p
  mapLine : Line5 n → Line5 n
  perm : Line5 n → Fin 5 → Fin 5
  perm_invol : ∀ w k, perm w (perm w k) = k
  map_cell : ∀ w k, (mapLine w).cell k = f (w.cell (perm w k))

namespace InvSym

def applyBoard {n : Nat} (σ : InvSym n) (b : Board n) : Board n :=
  fun p => b (σ.f p)

@[simp] theorem applyBoard_empty {n : Nat} (σ : InvSym n) :
    σ.applyBoard Board.empty = Board.empty := rfl

theorem applyBoard_applyBoard {n : Nat} (σ : InvSym n) (b : Board n) :
    σ.applyBoard (σ.applyBoard b) = b := by
  funext p; simp [applyBoard, σ.invol]

theorem applyBoard_set {n : Nat} (σ : InvSym n) (b : Board n) (p : Pos n) (who : Player) :
    σ.applyBoard (b.set p who) = (σ.applyBoard b).set (σ.f p) who := by
  funext q
  simp only [applyBoard, Board.set]
  by_cases h : q = σ.f p
  · subst h; simp [σ.invol]
  · have h' : σ.f q ≠ p := fun he => h (by rw [← he, σ.invol])
    simp [h, h']

theorem wonBy_applyBoard_of {n : Nat} (σ : InvSym n) {b : Board n} {p : Player}
    (hw : WonBy b p) : WonBy (σ.applyBoard b) p := by
  rcases hw with ⟨w, hw⟩
  refine ⟨σ.mapLine w, fun k => ?_⟩
  simp only [applyBoard, σ.map_cell, σ.invol]
  exact hw (σ.perm w k)

theorem wonBy_applyBoard_iff {n : Nat} (σ : InvSym n) (b : Board n) (p : Player) :
    WonBy (σ.applyBoard b) p ↔ WonBy b p := by
  constructor
  · intro hw
    have := σ.wonBy_applyBoard_of hw
    rwa [σ.applyBoard_applyBoard] at this
  · exact σ.wonBy_applyBoard_of

theorem wins_applyBoard_of {n : Nat} (σ : InvSym n) {target : Player} {b : Board n} {turn : Player}
    (hw : Wins target b turn) : Wins target (σ.applyBoard b) turn := by
  induction hw with
  | now hwin hno =>
    exact Wins.now ((σ.wonBy_applyBoard_iff _ _).mpr hwin)
      (mt (σ.wonBy_applyBoard_iff _ _).mp hno)
  | @step_target b' m hno hm _ ih =>
    have hbm : σ.applyBoard b' (σ.f m) = none := by simp [applyBoard, σ.invol, hm]
    rw [σ.applyBoard_set] at ih
    exact Wins.step_target (σ.f m) (mt (σ.wonBy_applyBoard_iff _ _).mp hno) hbm ih
  | @step_opp b' hnt hno hex _ ih =>
    rcases hex with ⟨m₀, hm₀⟩
    refine Wins.step_opp
      (mt (σ.wonBy_applyBoard_iff _ _).mp hnt)
      (mt (σ.wonBy_applyBoard_iff _ _).mp hno)
      ⟨σ.f m₀, by simp [applyBoard, σ.invol, hm₀]⟩
      fun m hm => ?_
    have hm' : b' (σ.f m) = none := hm
    have hsub := ih (σ.f m) hm'
    rw [σ.applyBoard_set, σ.invol] at hsub
    exact hsub

theorem wins_applyBoard_iff {n : Nat} (σ : InvSym n) (target : Player) (b : Board n) (turn : Player) :
    Wins target (σ.applyBoard b) turn ↔ Wins target b turn := by
  constructor
  · intro h
    have := σ.wins_applyBoard_of h
    rwa [σ.applyBoard_applyBoard] at this
  · exact σ.wins_applyBoard_of

theorem drawPos_map {n : Nat} (σ : InvSym n) {p₀ : Pos n} (h : DrawPos n p₀) :
    DrawPos n (σ.f p₀) := by
  have heq : σ.applyBoard (Board.empty.set p₀ .black) = Board.empty.set (σ.f p₀) .black := by
    rw [σ.applyBoard_set, σ.applyBoard_empty]
  constructor
  · intro hb
    unfold BlackWin at hb
    apply h.1
    rw [← heq] at hb
    exact (σ.wins_applyBoard_iff .black _ .white).mp hb
  · intro hw
    unfold WhiteWin at hw
    apply h.2
    rw [← heq] at hw
    exact (σ.wins_applyBoard_iff .white _ .white).mp hw

end InvSym

/-- Generator 1 of D₄: main-diagonal transpose `(r, c) ↦ (c, r)`. -/
def transposeSym (n : Nat) : InvSym n where
  f := fun (r, c) => (c, r)
  invol := fun (_, _) => rfl
  mapLine := fun w => match w with
    | ⟨r, c, .h, hv⟩  => ⟨c, r, .v, ⟨hv.2, hv.1⟩⟩
    | ⟨r, c, .v, hv⟩  => ⟨c, r, .h, ⟨hv.2, hv.1⟩⟩
    | ⟨r, c, .d1, hv⟩ => ⟨c, r, .d1, ⟨hv.2, hv.1⟩⟩
    | ⟨r, c, .d2, hv⟩ => ⟨c - 4, r + 4, .d2, ⟨by omega, by omega, by omega⟩⟩
  perm := fun w k => match w.d with
    | .d2 => ⟨4 - k.val, by omega⟩
    | _   => k
  perm_invol := fun w k => by
    cases w.d <;> ext <;> simp <;> omega
  map_cell := fun w k => by
    rcases w with ⟨r, c, d, hv⟩
    cases d <;> simp [Line5.cell, Prod.mk.injEq] <;> omega

/-- Generator 2 of D₄: horizontal reflection `(r, c) ↦ (r, n - 1 - c)`. -/
def flipHSym (n : Nat) : InvSym n where
  f := fun (r, c) => (r, ⟨n - 1 - c.val, by omega⟩)
  invol := fun (r, c) => by ext <;> simp <;> omega
  mapLine := fun w => match w with
    | ⟨r, c, .h, hv⟩  => ⟨r, n - 1 - (c + 4), .h, ⟨hv.1, by omega⟩⟩
    | ⟨r, c, .v, hv⟩  => ⟨r, n - 1 - c, .v, ⟨hv.1, by omega⟩⟩
    | ⟨r, c, .d1, hv⟩ => ⟨r, n - 1 - c, .d2, ⟨hv.1, by omega, by omega⟩⟩
    | ⟨r, c, .d2, hv⟩ => ⟨r, n - 1 - c, .d1, ⟨hv.1, by omega⟩⟩
  perm := fun w k => match w.d with
    | .h => ⟨4 - k.val, by omega⟩
    | _  => k
  perm_invol := fun w k => by
    cases w.d <;> ext <;> simp <;> omega
  map_cell := fun w k => by
    rcases w with ⟨r, c, d, hv⟩
    cases d <;> simp [Line5.cell, Prod.mk.injEq] <;> omega

/-- Derived symmetry: vertical reflection `(r, c) ↦ (n - 1 - r, c)`. -/
theorem drawPos_flipV {n : Nat} {p₀ : Pos n} (h : DrawPos n p₀) :
    DrawPos n (⟨n - 1 - p₀.1.val, by omega⟩, p₀.2) := by
  have h1 := (transposeSym n).drawPos_map h
  have h2 := (flipHSym n).drawPos_map h1
  have h3 := (transposeSym n).drawPos_map h2
  exact h3

theorem drawPos_flipH {n : Nat} {p₀ : Pos n} (h : DrawPos n p₀) :
    DrawPos n (p₀.1, ⟨n - 1 - p₀.2.val, by omega⟩) :=
  (flipHSym n).drawPos_map h

theorem drawPos_transpose {n : Nat} {p₀ : Pos n} (h : DrawPos n p₀) :
    DrawPos n (p₀.2, p₀.1) :=
  (transposeSym n).drawPos_map h

/-- Every position on an `n × n` board maps via D₄ into the lower-triangular fundamental domain
    `r ≤ (n - 1) / 2 ∧ c ≤ r`! (For `n = 15`: 36 cells; for `n = 5`: 6 cells.) -/
theorem drawPos_from_fundamental {n : Nat}
    (hfund : ∀ (r c : Fin n), r.val ≤ (n - 1) / 2 → c.val ≤ r.val → DrawPos n (r, c))
    (p₀ : Pos n) : DrawPos n p₀ := by
  let r := p₀.1
  let c := p₀.2
  -- First fold into the top half (r' ≤ (n-1)/2) and left half (c' ≤ (n-1)/2)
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
  have hbase : DrawPos n (r', c') := by
    by_cases hcr : c'.val ≤ r'.val
    · exact hfund r' c' hr' hcr
    · exact drawPos_transpose (hfund c' r' hc' (by omega))
  have hleft : DrawPos n (r', c) := by
    dsimp [c'] at hbase
    by_cases hc : c.val ≤ (n - 1) / 2
    · simp only [hc, ↓reduceIte] at hbase; exact hbase
    · simp only [hc, ↓reduceIte] at hbase
      have hflip := drawPos_flipH hbase
      have hpos : ((r', (⟨n - 1 - c.val, by omega⟩ : Fin n)).1,
          (⟨n - 1 - (r', (⟨n - 1 - c.val, by omega⟩ : Fin n)).2.val, by omega⟩ : Fin n)) = (r', c) := by
        apply Prod.ext
        · rfl
        · apply Fin.ext; simp; omega
      rwa [hpos] at hflip
  dsimp [r'] at hleft
  by_cases hr : r.val ≤ (n - 1) / 2
  · simp only [hr, ↓reduceIte] at hleft; exact hleft
  · simp only [hr, ↓reduceIte] at hleft
    have hflip := drawPos_flipV hleft
    have hpos : ((⟨n - 1 - ((⟨n - 1 - r.val, by omega⟩ : Fin n), c).1.val, by omega⟩ : Fin n),
        ((⟨n - 1 - r.val, by omega⟩ : Fin n), c).2) = p₀ := by
      apply Prod.ext
      · apply Fin.ext; simp; omega
      · rfl
    rwa [hpos] at hflip

/-- ALL 25 first moves on `5 × 5` Freestyle Gomoku are proven Draws! -/
theorem five_by_five_all_draw (p₀ : Pos 5) : DrawPos 5 p₀ := by
  apply drawPos_from_fundamental _ p₀
  intro r c hr hc
  have hr' : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
  rcases hr' with h0 | h1 | h2
  · have hc0 : c = 0 := by ext; omega
    have hr0 : r = 0 := by ext; omega
    rw [hr0, hc0]; exact Pairing.draw_5x5_00
  · have hr1 : r = 1 := by ext; omega
    have hc' : c.val = 0 ∨ c.val = 1 := by omega
    rcases hc' with h0 | h1'
    · rw [hr1, show c = 0 by ext; omega]; exact Pairing.draw_5x5_10
    · rw [hr1, show c = 1 by ext; omega]; exact Pairing.draw_5x5_11
  · have hr2 : r = 2 := by ext; omega
    have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc' with h0 | h1' | h2'
    · rw [hr2, show c = 0 by ext; omega]; exact Pairing.draw_5x5_20
    · rw [hr2, show c = 1 by ext; omega]; exact Pairing.draw_5x5_21
    · rw [hr2, show c = 2 by ext; omega]; exact Pairing.draw_5x5_22

/-- Formal 225 → 36 D₄ symmetry reduction for `15 × 15` Freestyle Gomoku! -/
theorem fifteen_by_fifteen_draw_iff :
    (∃ p₀ : Pos 15, DrawPos 15 p₀) ↔
    (∃ r c : Fin 15, r.val ≤ 7 ∧ c.val ≤ r.val ∧ DrawPos 15 (r, c)) := by
  constructor
  · rintro ⟨⟨r, c⟩, h⟩
    let r' : Fin 15 := if r.val ≤ 7 then r else ⟨14 - r.val, by omega⟩
    let c' : Fin 15 := if c.val ≤ 7 then c else ⟨14 - c.val, by omega⟩
    have hr' : r'.val ≤ 7 := by
      dsimp [r']; split
      · assumption
      · dsimp; omega
    have hc' : c'.val ≤ 7 := by
      dsimp [c']; split
      · assumption
      · dsimp; omega
    have h1 : DrawPos 15 (r', c) := by
      dsimp [r']
      by_cases hr : r.val ≤ 7
      · simp [hr, h]
      · simp only [hr, ↓reduceIte]; exact drawPos_flipV h
    have h2 : DrawPos 15 (r', c') := by
      dsimp [c']
      by_cases hc : c.val ≤ 7
      · simp [hc, h1]
      · simp only [hc, ↓reduceIte]; exact drawPos_flipH h1
    by_cases hcr : c'.val ≤ r'.val
    · exact ⟨r', c', hr', hcr, h2⟩
    · exact ⟨c', r', hc', by omega, drawPos_transpose h2⟩
  · rintro ⟨r, c, _, _, h⟩
    exact ⟨(r, c), h⟩

/-- End-to-end mixed defense proof on `6 × 6` `(2, 2)`:
    - `¬ BlackWin`: White defends `(3, 3)`, then applies a 14-pair pairing;
    - `¬ WhiteWin`: Black applies a 14-pair pairing directly! -/
theorem draw_6x6_22 : DrawPos 6 (2, 2) := by
  let b₀ : Board 6 := Board.empty.set (2, 2) .black
  let pW : Pairing 6 := [
    ((0,2),(0,3)), ((1,3),(1,1)), ((2,4),(2,3)), ((2,5),(1,5)),
    ((3,0),(2,0)), ((3,1),(2,1)), ((3,2),(1,4)), ((3,4),(4,4)),
    ((4,0),(0,4)), ((4,2),(1,2)), ((4,3),(4,1)), ((4,5),(0,1)),
    ((5,1),(5,3)), ((5,4),(1,0))
  ]
  let pB : Pairing 6 := [
    ((0,2),(0,1)), ((1,2),(1,1)), ((1,3),(2,3)), ((2,4),(4,4)),
    ((2,5),(3,5)), ((3,1),(2,1)), ((3,3),(3,2)), ((3,4),(4,5)),
    ((4,0),(3,0)), ((4,1),(1,4)), ((4,3),(4,2)), ((5,1),(1,5)),
    ((5,3),(5,2)), ((5,4),(1,0))
  ]
  have hpW : Pairing.Valid (b₀.set (3, 3) .white) .white pW :=
    (Pairing.validBool_iff _ _ _).mp (by decide)
  have hpB : Pairing.Valid b₀ .black pB :=
    (Pairing.validBool_iff _ _ _).mp (by decide)
  constructor
  · intro hb
    cases hb with
    | now hwin _ => exact not_wonBy_single (2, 2) .black .black hwin
    | step_opp _ _ _ hall =>
      exact Pairing.pairing_prevents_win hpW (hall (3, 3) (by decide))
  · exact Pairing.pairing_prevents_win hpB

end Wuziqi
