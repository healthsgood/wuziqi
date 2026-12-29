/-!
# Wuziqi.Spec — Parametric n×n Freestyle Gomoku Specification & Core Theorems

Rules:
- Board is `n × n` grid of positions `Pos n := Fin n × Fin n`.
- Two players: `black` and `white`.
- Freestyle Gomoku: 5 or more consecutive stones of the same color
  (horizontal, vertical, main diagonal, anti-diagonal) wins.
- No forbidden moves.

Core theorems proven in this module (zero `sorry`, zero `native_decide`):
1. `WonBy.mono` — Monotonicity of winning lines (extra own stones never hurt).
2. `wins_exclusive` — Both players cannot simultaneously have a forced win.
3. `zermelo` — Every position has a unique game value: BlackWin, WhiteWin, or Draw.
4. `wins_mono` — General monotonicity of forced wins (Freestyle extra-stone lemma).
5. `black_no_loss_freestyle` — Strategy-stealing theorem: on any board `n ≥ 1`,
   if Black may choose the first move freely, Black cannot lose.
-/

namespace Wuziqi

/-- The two players. -/
inductive Player where
  | black
  | white
  deriving DecidableEq, Repr, Inhabited

namespace Player

def opp : Player → Player
  | .black => .white
  | .white => .black

@[simp] theorem opp_opp (p : Player) : p.opp.opp = p := by
  cases p <;> rfl

theorem opp_ne (p : Player) : p.opp ≠ p := by
  cases p <;> decide

theorem ne_opp (p : Player) : p ≠ p.opp := by
  cases p <;> decide

theorem eq_or_opp (x p : Player) : x = p ∨ x = p.opp := by
  cases x <;> cases p <;> simp [opp]

end Player

/-- A position on an `n × n` board. -/
abbrev Pos (n : Nat) := Fin n × Fin n

/-- A board state maps each position to an optional occupying player. -/
abbrev Board (n : Nat) := Pos n → Option Player

namespace Board

def empty {n : Nat} : Board n := fun _ => none

def set {n : Nat} (b : Board n) (p : Pos n) (who : Player) : Board n :=
  fun q => if q = p then some who else b q

@[simp] theorem set_self {n : Nat} (b : Board n) (p : Pos n) (who : Player) :
    (b.set p who) p = some who := by
  simp [set]

theorem set_ne {n : Nat} (b : Board n) {p q : Pos n} (who : Player) (h : q ≠ p) :
    (b.set p who) q = b q := by
  simp [set, h]

theorem set_comm {n : Nat} (b : Board n) {p q : Pos n} (hpq : p ≠ q) (wp wq : Player) :
    (b.set p wp).set q wq = (b.set q wq).set p wp := by
  funext x
  by_cases hxp : x = p
  · subst hxp; simp [set_self, set_ne _ _ hpq]
  · by_cases hxq : x = q
    · subst hxq; simp [set_self, set_ne _ _ (Ne.symm hpq)]
    · simp [set_ne _ _ hxp, set_ne _ _ hxq]

/-- Swap black and white stones on the board. -/
def swap {n : Nat} (b : Board n) : Board n :=
  fun q => (b q).map Player.opp

@[simp] theorem swap_swap {n : Nat} (b : Board n) : b.swap.swap = b := by
  funext q
  simp only [swap]
  cases b q <;> simp

@[simp] theorem swap_empty {n : Nat} : (Board.empty (n := n)).swap = Board.empty := by
  funext q; rfl

theorem swap_set {n : Nat} (b : Board n) (p : Pos n) (who : Player) :
    (b.set p who).swap = b.swap.set p who.opp := by
  funext q
  by_cases h : q = p <;> simp [swap, set, h]

end Board

/-- The four winning line directions. -/
inductive Dir where
  | h   -- horizontal: (0, +1)
  | v   -- vertical: (+1, 0)
  | d1  -- main diagonal: (+1, +1)
  | d2  -- anti-diagonal: (+1, -1)
  deriving DecidableEq, Repr

/-- A 5-cell winning window on an `n × n` board. -/
structure Line5 (n : Nat) where
  r : Nat
  c : Nat
  d : Dir
  valid : match d with
    | .h  => r < n ∧ c + 4 < n
    | .v  => r + 4 < n ∧ c < n
    | .d1 => r + 4 < n ∧ c + 4 < n
    | .d2 => r + 4 < n ∧ 4 ≤ c ∧ c < n
  deriving DecidableEq

namespace Line5

/-- The `k`-th cell (0 ≤ k < 5) of a 5-cell window. -/
def cell {n : Nat} (w : Line5 n) (k : Fin 5) : Pos n :=
  match w with
  | ⟨r, c, .h, hv⟩  => (⟨r, hv.1⟩, ⟨c + k.val, by omega⟩)
  | ⟨r, c, .v, hv⟩  => (⟨r + k.val, by omega⟩, ⟨c, hv.2⟩)
  | ⟨r, c, .d1, hv⟩ => (⟨r + k.val, by omega⟩, ⟨c + k.val, by omega⟩)
  | ⟨r, c, .d2, hv⟩ => (⟨r + k.val, by omega⟩, ⟨c - k.val, by omega⟩)

/-- A window `w` is completely filled by player `p` on board `b`. -/
def FilledBy {n : Nat} (b : Board n) (w : Line5 n) (p : Player) : Prop :=
  ∀ k : Fin 5, b (w.cell k) = some p

/-- A window `w` contains position `q`. -/
def Contains {n : Nat} (w : Line5 n) (q : Pos n) : Prop :=
  ∃ k : Fin 5, w.cell k = q

/-- A window `w` is blocked by player `p` if `p` occupies at least one cell of `w`. -/
def BlockedBy {n : Nat} (b : Board n) (w : Line5 n) (p : Player) : Prop :=
  ∃ k : Fin 5, b (w.cell k) = some p

/-- Decidable check for `FilledBy`. -/
def filledByBool {n : Nat} (b : Board n) (w : Line5 n) (p : Player) : Bool :=
  (b (w.cell 0) == some p) &&
  (b (w.cell 1) == some p) &&
  (b (w.cell 2) == some p) &&
  (b (w.cell 3) == some p) &&
  (b (w.cell 4) == some p)

theorem filledByBool_iff {n : Nat} (b : Board n) (w : Line5 n) (p : Player) :
    filledByBool b w p = true ↔ w.FilledBy b p := by
  constructor
  · intro h ⟨k, hk⟩
    simp only [filledByBool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | k + 5, hk => omega
  · intro h
    simp only [filledByBool, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩

theorem cell_ne {n : Nat} (w : Line5 n) {j k : Fin 5} (hjk : j ≠ k) :
    w.cell j ≠ w.cell k := by
  rcases w with ⟨r, c, d, hv⟩
  cases d <;> simp only [cell, ne_eq, Prod.mk.injEq, Fin.mk.injEq] <;> omega

/-- Enumerate all 5-cell windows on an `n × n` board. -/
def allWindows (n : Nat) : List (Line5 n) :=
  (List.range n).flatMap fun r =>
    (List.range n).flatMap fun c =>
      let hL  := if h : r < n ∧ c + 4 < n then [⟨r, c, .h, h⟩] else []
      let vL  := if h : r + 4 < n ∧ c < n then [⟨r, c, .v, h⟩] else []
      let d1L := if h : r + 4 < n ∧ c + 4 < n then [⟨r, c, .d1, h⟩] else []
      let d2L := if h : r + 4 < n ∧ 4 ≤ c ∧ c < n then [⟨r, c, .d2, h⟩] else []
      hL ++ vL ++ d1L ++ d2L

theorem mem_allWindows {n : Nat} (w : Line5 n) : w ∈ allWindows n := by
  rcases w with ⟨r, c, d, valid⟩
  have hr : r ∈ List.range n := by
    cases d <;> simp only [List.mem_range] at valid ⊢ <;> omega
  have hc : c ∈ List.range n := by
    cases d <;> simp only [List.mem_range] at valid ⊢ <;> omega
  unfold allWindows
  rw [List.mem_flatMap]
  refine ⟨r, hr, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  cases d <;> simp [valid]

end Line5

/-- Enumerate all positions on an `n × n` board. -/
def allPos (n : Nat) : List (Pos n) :=
  (List.finRange n).flatMap fun r =>
    (List.finRange n).map fun c => (r, c)

theorem mem_allPos {n : Nat} (p : Pos n) : p ∈ allPos n := by
  unfold allPos
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_finRange p.2, rfl⟩

/-- Player `p` has won on board `b` (5 or more in a row). -/
def WonBy {n : Nat} (b : Board n) (p : Player) : Prop :=
  ∃ w : Line5 n, w.FilledBy b p

/-- Decidable check for `WonBy`. -/
def wonByBool {n : Nat} (b : Board n) (p : Player) : Bool :=
  (Line5.allWindows n).any fun w => w.filledByBool b p

theorem wonByBool_iff {n : Nat} (b : Board n) (p : Player) :
    wonByBool b p = true ↔ WonBy b p := by
  unfold wonByBool WonBy
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨w, (Line5.filledByBool_iff b w p).mp hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, Line5.mem_allWindows w, (Line5.filledByBool_iff b w p).mpr hw⟩

instance instDecidableWonBy {n : Nat} (b : Board n) (p : Player) : Decidable (WonBy b p) :=
  decidable_of_iff (wonByBool b p = true) (wonByBool_iff b p)

theorem WonBy.mono {n : Nat} {b₁ b₂ : Board n} {p : Player}
    (hsub : ∀ q, b₁ q = some p → b₂ q = some p) (hw : WonBy b₁ p) : WonBy b₂ p := by
  rcases hw with ⟨w, hw⟩
  exact ⟨w, fun k => hsub (w.cell k) (hw k)⟩

theorem wonBy_swap {n : Nat} (b : Board n) (p : Player) :
    WonBy b.swap p ↔ WonBy b p.opp := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, fun k => ?_⟩
    have hk := hw k
    simp only [Board.swap] at hk
    cases h : b (w.cell k) with
    | none => simp [h] at hk
    | some x =>
      simp only [h, Option.map_some, Option.some.injEq] at hk
      rw [← hk, Player.opp_opp]
  · rintro ⟨w, hw⟩
    exact ⟨w, fun k => by simp [Board.swap, hw k]⟩

theorem not_wonBy_empty {n : Nat} (p : Player) : ¬ WonBy (Board.empty (n := n)) p := by
  rintro ⟨w, hw⟩
  have := hw 0
  simp [Board.empty] at this

theorem not_wonBy_single {n : Nat} (p₀ : Pos n) (who p : Player) :
    ¬ WonBy (Board.empty.set p₀ who) p := by
  rintro ⟨w, hw⟩
  have h0 := hw 0
  have h1 := hw 1
  by_cases e0 : w.cell 0 = p₀
  · by_cases e1 : w.cell 1 = p₀
    · exact Line5.cell_ne w (by decide : (0 : Fin 5) ≠ 1) (e0.trans e1.symm)
    · rw [Board.set_ne _ _ e1, Board.empty] at h1; cases h1
  · rw [Board.set_ne _ _ e0, Board.empty] at h0; cases h0

theorem not_wonBy_set_other {n : Nat} {b : Board n} {q : Pos n} {p : Player}
    (hno : ¬ WonBy b p) : ¬ WonBy (b.set q p.opp) p := by
  intro hw
  apply hno
  apply WonBy.mono (p := p) _ hw
  intro x hx
  by_cases hxq : x = q
  · subst hxq
    simp only [Board.set_self, Option.some.injEq] at hx
    exact absurd hx (Player.opp_ne p)
  · rwa [Board.set_ne b p.opp hxq] at hx

/-- `Wins b turn target` means starting from board `b` with `turn` to move,
    `target` has a forced winning strategy in Freestyle Gomoku.
    Keeping `target` as a parameter makes induction proofs ultra clean. -/
inductive Wins {n : Nat} (target : Player) : Board n → Player → Prop where
  | now {b turn} :
      WonBy b target → ¬ WonBy b target.opp → Wins target b turn
  | step_target {b} (m : Pos n) :
      ¬ WonBy b target.opp →
      b m = none →
      Wins target (b.set m target) target.opp →
      Wins target b target
  | step_opp {b} :
      ¬ WonBy b target →
      ¬ WonBy b target.opp →
      (∃ m, b m = none) →
      (∀ m, b m = none → Wins target (b.set m target.opp) target) →
      Wins target b target.opp

/-- A winning strategy is preserved under swapping both colors and board stones. -/
theorem wins_swap {n : Nat} {b : Board n} {turn target : Player}
    (h : Wins target b turn) : Wins target.opp b.swap turn.opp := by
  induction h with
  | now hw hno =>
    exact Wins.now
      (by rwa [wonBy_swap, Player.opp_opp])
      (by rwa [Player.opp_opp, wonBy_swap])
  | step_target m hno hm _ ih =>
    apply Wins.step_target m
    · rwa [Player.opp_opp, wonBy_swap]
    · simp [Board.swap, hm]
    · rw [← Board.swap_set]; simpa [Player.opp_opp] using ih
  | @step_opp b' hnt hno hex _ ih =>
    apply Wins.step_opp
    · rwa [wonBy_swap, Player.opp_opp]
    · rwa [Player.opp_opp, wonBy_swap]
    · rcases hex with ⟨m, hm⟩
      exact ⟨m, by simp [Board.swap, hm]⟩
    · intro m hm
      have hm' : b' m = none := by
        simp only [Board.swap] at hm
        cases hbm : b' m <;> simp [hbm] at hm ⊢
      have := ih m hm'
      simpa [Board.swap_set, Player.opp_opp] using this

theorem wins_swap_iff {n : Nat} (b : Board n) (turn target : Player) :
    Wins target.opp b.swap turn.opp ↔ Wins target b turn := by
  constructor
  · intro h
    have := wins_swap h
    simpa [Board.swap_swap, Player.opp_opp] using this
  · exact wins_swap

/-- Count empty cells on board `b`. -/
def emptyCount {n : Nat} (b : Board n) : Nat :=
  ((allPos n).filter fun p => (b p).isNone).length

theorem emptyCount_pos_of_empty {n : Nat} {b : Board n} {m : Pos n} (hm : b m = none) :
    0 < emptyCount b :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩)

theorem emptyCount_set_lt {n : Nat} {b : Board n} {m : Pos n} {who : Player}
    (hm : b m = none) : emptyCount (b.set m who) < emptyCount b := by
  unfold emptyCount
  have aux : ∀ (l : List (Pos n)),
      (l.filter fun p => ((b.set m who) p).isNone).length ≤
      (l.filter fun p => (b p).isNone).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hx : x = m
      · subst hx
        simp only [Board.set_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          hm, Option.isNone_none, List.length_cons]
        omega
      · simp only [Board.set_ne b who hx]
        cases (b x).isNone <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  have aux_lt : ∀ (l : List (Pos n)), m ∈ l →
      (l.filter fun p => ((b.set m who) p).isNone).length <
      (l.filter fun p => (b p).isNone).length := by
    intro l hml
    induction l with
    | nil => cases hml
    | cons x xs ih =>
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hml with rfl | hxs
      · simp only [Board.set_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          hm, Option.isNone_none, List.length_cons]
        have := aux xs; omega
      · have := ih hxs
        by_cases hx : x = m
        · subst hx
          simp only [Board.set_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            hm, Option.isNone_none, List.length_cons]
          have := aux xs; omega
        · simp only [Board.set_ne b who hx]
          cases (b x).isNone <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  exact aux_lt (allPos n) (mem_allPos m)

/-- Both players cannot simultaneously have a forced winning strategy. -/
theorem wins_exclusive {n : Nat} {b : Board n} {turn p : Player}
    (h1 : Wins p b turn) (h2 : Wins p.opp b turn) : False := by
  suffices ∀ (k : Nat) (b : Board n) (turn p : Player),
      emptyCount b ≤ k → Wins p b turn → Wins p.opp b turn → False from
    this (emptyCount b) b turn p (Nat.le_refl _) h1 h2
  intro k
  induction k with
  | zero =>
    intro b turn p hle h1 h2
    cases h1 with
    | now hw hno =>
      cases h2 with
      | now hw2 _ => exact hno hw2
      | step_target _ hno2 _ _ => exact hno2 (by simpa [Player.opp_opp] using hw)
      | step_opp _ hno2 _ _ => exact hno2 (by simpa [Player.opp_opp] using hw)
    | step_target m _ hm _ =>
      have := emptyCount_pos_of_empty hm; omega
    | step_opp _ _ hex _ =>
      rcases hex with ⟨m, hm⟩
      have := emptyCount_pos_of_empty hm; omega
  | succ k ih =>
    intro b turn p hle h1 h2
    cases p <;> cases h1 <;> cases h2
    case black.now.now hw hno hw2 _ => exact hno hw2
    case black.now.step_target hw _ _ hno2 _ _ => exact hno2 hw
    case black.now.step_opp hw _ _ hno2 _ _ => exact hno2 hw
    case black.step_target.now _ hno _ _ hw2 _ => exact hno hw2
    case black.step_target.step_opp m _ hm hsub1 _ _ _ hall2 =>
      exact ih (b.set m .black) .white .black (by have := emptyCount_set_lt (who := .black) hm; omega)
        hsub1 (hall2 m hm)
    case black.step_opp.now _ _ hno _ _ hw2 _ => exact hno hw2
    case black.step_opp.step_target _ _ _ hall1 m _ hm hsub2 =>
      exact ih (b.set m .white) .black .black (by have := emptyCount_set_lt (who := .white) hm; omega)
        (hall1 m hm) hsub2
    case white.now.now hw hno hw2 _ => exact hno hw2
    case white.now.step_target hw _ _ hno2 _ _ => exact hno2 hw
    case white.now.step_opp hw _ _ hno2 _ _ => exact hno2 hw
    case white.step_target.now _ hno _ _ hw2 _ => exact hno hw2
    case white.step_target.step_opp m _ hm hsub1 _ _ _ hall2 =>
      exact ih (b.set m .white) .black .white (by have := emptyCount_set_lt (who := .white) hm; omega)
        hsub1 (hall2 m hm)
    case white.step_opp.now _ _ hno _ _ hw2 _ => exact hno hw2
    case white.step_opp.step_target _ _ _ hall1 m _ hm hsub2 =>
      exact ih (b.set m .black) .white .white (by have := emptyCount_set_lt (who := .black) hm; omega)
        (hall1 m hm) hsub2

/-- Position `b` with `turn` to move is a theoretical draw if neither player has a forced win. -/
def IsDraw {n : Nat} (b : Board n) (turn : Player) : Prop :=
  ¬ Wins .black b turn ∧ ¬ Wins .white b turn

/-- Zermelo's theorem for finite Freestyle Gomoku: every position is uniquely
    a Black win, a White win, or a Draw. -/
theorem zermelo {n : Nat} (b : Board n) (turn : Player) :
    Wins .black b turn ∨ Wins .white b turn ∨ IsDraw b turn := by
  suffices ∀ k (b : Board n) (turn : Player), emptyCount b ≤ k →
      Wins .black b turn ∨ Wins .white b turn ∨ IsDraw b turn from
    this (emptyCount b) b turn (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro b turn hle
    have hnone : ∀ m : Pos n, b m ≠ none := fun m hm => by
      have := emptyCount_pos_of_empty hm; omega
    by_cases hb : WonBy b .black
    · by_cases hw : WonBy b .white
      · right; right
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | now _ hno => exact hno hw
          | step_target _ hno _ _ => exact hno hw
          | step_opp _ hno _ _ => exact hno hw
        · cases h with
          | now _ hno => exact hno hb
          | step_target _ hno _ _ => exact hno hb
          | step_opp _ hno _ _ => exact hno hb
      · left; exact Wins.now hb hw
    · by_cases hw : WonBy b .white
      · right; left; exact Wins.now hw hb
      · right; right
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | now hwb _ => exact hb hwb
          | step_target m _ hm _ => exact hnone m hm
          | step_opp _ _ hex _ => rcases hex with ⟨m, hm⟩; exact hnone m hm
        · cases h with
          | now hww _ => exact hw hww
          | step_target m _ hm _ => exact hnone m hm
          | step_opp _ _ hex _ => rcases hex with ⟨m, hm⟩; exact hnone m hm
  | succ k ih =>
    intro b turn hle
    by_cases hb : WonBy b .black
    · by_cases hw : WonBy b .white
      · right; right
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | now _ hno => exact hno hw
          | step_target _ hno _ _ => exact hno hw
          | step_opp _ hno _ _ => exact hno hw
        · cases h with
          | now _ hno => exact hno hb
          | step_target _ hno _ _ => exact hno hb
          | step_opp _ hno _ _ => exact hno hb
      · left; exact Wins.now hb hw
    · by_cases hw : WonBy b .white
      · right; left; exact Wins.now hw hb
      · let empties := (allPos n).filter fun p => (b p).isNone
        by_cases hempty : empties = []
        · right; right
          have hnone : ∀ m : Pos n, b m ≠ none := fun m hm => by
            have hmem : m ∈ empties := List.mem_filter.mpr ⟨mem_allPos m, by simp [hm]⟩
            simp [hempty] at hmem
          refine ⟨fun h => ?_, fun h => ?_⟩
          · cases h with
            | now hwb _ => exact hb hwb
            | step_target m _ hm _ => exact hnone m hm
            | step_opp _ _ hex _ => rcases hex with ⟨m, hm⟩; exact hnone m hm
          · cases h with
            | now hww _ => exact hw hww
            | step_target m _ hm _ => exact hnone m hm
            | step_opp _ _ hex _ => rcases hex with ⟨m, hm⟩; exact hnone m hm
        · have hex : ∃ m : Pos n, b m = none := by
            cases he : empties with
            | nil => exact absurd he hempty
            | cons m _ =>
              have hmem : m ∈ empties := by simp [he]
              have hpred := (List.mem_filter.mp hmem).2
              exact ⟨m, by cases hbm : b m <;> simp [hbm] at hpred ⊢⟩
          cases turn with
          | black =>
            by_cases hexW : ∃ m, b m = none ∧ Wins .black (b.set m .black) .white
            · rcases hexW with ⟨m, hm, hwin⟩
              left; exact Wins.step_target m hw hm hwin
            · by_cases hexD : ∃ m, b m = none ∧ ¬ Wins .white (b.set m .black) .white
              · rcases hexD with ⟨m, hm, hnw⟩
                right; right
                refine ⟨fun h => ?_, fun h => ?_⟩
                · cases h with
                  | now hwb _ => exact hb hwb
                  | step_target m' _ hm' hwin => exact hexW ⟨m', hm', hwin⟩
                · cases h with
                  | now hww _ => exact hw hww
                  | step_opp _ _ _ hall => exact hnw (hall m hm)
              · right; left
                refine Wins.step_opp hw hb hex fun m hm => ?_
                exact Classical.byContradiction fun hnw => hexD ⟨m, hm, hnw⟩
          | white =>
            by_cases hexW : ∃ m, b m = none ∧ Wins .white (b.set m .white) .black
            · rcases hexW with ⟨m, hm, hwin⟩
              right; left; exact Wins.step_target m hb hm hwin
            · by_cases hexD : ∃ m, b m = none ∧ ¬ Wins .black (b.set m .white) .black
              · rcases hexD with ⟨m, hm, hnb⟩
                right; right
                refine ⟨fun h => ?_, fun h => ?_⟩
                · cases h with
                  | now hwb _ => exact hb hwb
                  | step_opp _ _ _ hall => exact hnb (hall m hm)
                · cases h with
                  | now hww _ => exact hw hww
                  | step_target m' _ hm' hwin => exact hexW ⟨m', hm', hwin⟩
              · left
                refine Wins.step_opp hb hw hex fun m hm => ?_
                exact Classical.byContradiction fun hnb => hexD ⟨m, hm, hnb⟩

/-- `ExtraTarget target b₁ b₂`: `b₂` has the exact same `target.opp` stones as `b₁`,
    and at least all the `target` stones of `b₁`. -/
def ExtraTarget {n : Nat} (target : Player) (b₁ b₂ : Board n) : Prop :=
  (∀ q, b₁ q = some target → b₂ q = some target) ∧
  (∀ q, b₁ q = some target.opp ↔ b₂ q = some target.opp)

theorem ExtraTarget.wonBy_opp_iff {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) : WonBy b₂ target.opp ↔ WonBy b₁ target.opp :=
  ⟨WonBy.mono fun q hq => (he.2 q).mpr hq, WonBy.mono fun q hq => (he.2 q).mp hq⟩

theorem ExtraTarget.eq_none_of_eq_none {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) {q : Pos n} (hq : b₂ q = none) : b₁ q = none := by
  cases h1 : b₁ q with
  | none => rfl
  | some y =>
    rcases Player.eq_or_opp y target with rfl | rfl
    · have := he.1 q h1; simp [hq] at this
    · have := (he.2 q).mp h1; simp [hq] at this

theorem ExtraTarget.eq_target_of_ne_none {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) {q : Pos n} (h1 : b₁ q = none) (h2 : b₂ q ≠ none) :
    b₂ q = some target := by
  cases hb : b₂ q with
  | none => exact absurd hb h2
  | some y =>
    rcases Player.eq_or_opp y target with rfl | rfl
    · rfl
    · have := (he.2 q).mpr hb; simp [h1] at this

theorem ExtraTarget.set_target_both {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) (m : Pos n) :
    ExtraTarget target (b₁.set m target) (b₂.set m target) := by
  constructor
  · intro q hq
    by_cases h : q = m
    · subst h; simp
    · simp only [Board.set_ne _ _ h] at hq ⊢; exact he.1 q hq
  · intro q
    by_cases h : q = m
    · subst h; simp [Player.ne_opp target]
    · simp only [Board.set_ne _ _ h]; exact he.2 q

theorem ExtraTarget.set_target_left {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) {m : Pos n} (hm : b₂ m = some target) :
    ExtraTarget target (b₁.set m target) b₂ := by
  constructor
  · intro q hq
    by_cases h : q = m
    · subst h; exact hm
    · simp only [Board.set_ne _ _ h] at hq; exact he.1 q hq
  · intro q
    by_cases h : q = m
    · subst h; simp [hm, Player.ne_opp target]
    · simp only [Board.set_ne _ _ h]; exact he.2 q

theorem ExtraTarget.set_target_right {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) {m : Pos n} (hm : b₁ m = none) :
    ExtraTarget target b₁ (b₂.set m target) := by
  constructor
  · intro q hq
    by_cases h : q = m
    · subst h; simp [hm] at hq
    · rw [Board.set_ne _ _ h]; exact he.1 q hq
  · intro q
    by_cases h : q = m
    · subst h; simp [hm, Player.ne_opp target]
    · simp only [Board.set_ne _ _ h]; exact he.2 q

theorem ExtraTarget.set_opp_both {n : Nat} {target : Player} {b₁ b₂ : Board n}
    (he : ExtraTarget target b₁ b₂) (m : Pos n) :
    ExtraTarget target (b₁.set m target.opp) (b₂.set m target.opp) := by
  constructor
  · intro q hq
    by_cases h : q = m
    · subst h; simp [Player.opp_ne target] at hq
    · simp only [Board.set_ne _ _ h] at hq ⊢; exact he.1 q hq
  · intro q
    by_cases h : q = m
    · subst h; simp
    · simp only [Board.set_ne _ _ h]; exact he.2 q

/-- If `b₂` has every `target` stone of `b₁` and owns every cell empty in `b₁`,
    any forced win for `target` on `b₁` already gives `WonBy b₂ target`. -/
theorem wonBy_of_full_extra {n : Nat} {target : Player} {b₁ b₂ : Board n} {turn : Player}
    (hsub : ∀ q, b₁ q = some target → b₂ q = some target)
    (hcov : ∀ q, b₁ q = none → b₂ q = some target)
    (hw : Wins target b₁ turn) : WonBy b₂ target := by
  induction hw with
  | now hwin _ => exact WonBy.mono hsub hwin
  | step_target m _ hm _ ih =>
    apply ih
    · intro q hq
      by_cases h : q = m
      · rw [h]; exact hcov m hm
      · simp only [Board.set_ne _ _ h] at hq; exact hsub q hq
    · intro q hq
      by_cases h : q = m
      · subst h; simp at hq
      · simp only [Board.set_ne _ _ h] at hq; exact hcov q hq
  | step_opp _ _ hex _ ih =>
    rcases hex with ⟨m, hm⟩
    apply ih m hm
    · intro q hq
      by_cases h : q = m
      · subst h; simp [Player.opp_ne target] at hq
      · simp only [Board.set_ne _ _ h] at hq; exact hsub q hq
    · intro q hq
      by_cases h : q = m
      · subst h; simp at hq
      · simp only [Board.set_ne _ _ h] at hq; exact hcov q hq

/-- Monotonicity of forced wins in Freestyle Gomoku:
    adding extra `target` stones (without adding opponent stones) preserves `Wins`. -/
theorem wins_mono {n : Nat} {target : Player} {b₁ b₂ : Board n} {turn : Player}
    (he : ExtraTarget target b₁ b₂)
    (hw : Wins target b₁ turn) : Wins target b₂ turn := by
  induction hw generalizing b₂ with
  | now hwin hno =>
    exact Wins.now (WonBy.mono he.1 hwin) (mt he.wonBy_opp_iff.mp hno)
  | @step_target b₁ m hno hm hsub ih =>
    have hno2 : ¬ WonBy b₂ target.opp := mt he.wonBy_opp_iff.mp hno
    by_cases hwb : WonBy b₂ target
    · exact Wins.now hwb hno2
    · cases hm2 : b₂ m with
      | none =>
        exact Wins.step_target m hno2 hm2 (ih (he.set_target_both m))
      | some x =>
        have hm2' : b₂ m = some target :=
          he.eq_target_of_ne_none hm (by simp [hm2])
        by_cases hex : ∃ q : Pos n, b₂ q = none
        · rcases hex with ⟨q, hq⟩
          have hq1 : b₁ q = none := he.eq_none_of_eq_none hq
          have hmq : m ≠ q := fun h => by subst h; simp [hq] at hm2'
          have he' := (he.set_target_right hq1).set_target_left (m := m) (by
            rw [Board.set_ne _ _ hmq]; exact hm2')
          exact Wins.step_target q hno2 hq (ih he')
        · have hcov : ∀ q, (b₁.set m target) q = none → b₂ q = some target := by
            intro q hq
            have hqm : q ≠ m := fun h => by subst h; simp at hq
            rw [Board.set_ne _ _ hqm] at hq
            exact he.eq_target_of_ne_none hq (fun hn => hex ⟨q, hn⟩)
          exact Wins.now (wonBy_of_full_extra (he.set_target_left hm2').1 hcov hsub) hno2
  | @step_opp b₁ hnt hno hex₁ hall ih =>
    have hno2 : ¬ WonBy b₂ target.opp := mt he.wonBy_opp_iff.mp hno
    by_cases hwb : WonBy b₂ target
    · exact Wins.now hwb hno2
    · by_cases hex : ∃ m : Pos n, b₂ m = none
      · refine Wins.step_opp hwb hno2 hex fun m hm => ?_
        exact ih m (he.eq_none_of_eq_none hm) (he.set_opp_both m)
      · have hcov : ∀ q, b₁ q = none → b₂ q = some target := fun q hq =>
          he.eq_target_of_ne_none hq (fun hn => hex ⟨q, hn⟩)
        exact Wins.now (wonBy_of_full_extra he.1 hcov (Wins.step_opp hnt hno hex₁ hall)) hno2

/-- Strategy-Stealing Theorem (Freestyle Gomoku):
    On any `n × n` board with `n ≥ 1`, if Black chooses the first move freely,
    White cannot have a forced winning strategy. -/
theorem black_no_loss_freestyle {n : Nat} (hn : 0 < n) :
    ¬ Wins .white (Board.empty (n := n)) .black := by
  intro hw
  have hB : Wins .black (Board.empty (n := n)) .white := by
    simpa [Board.swap_empty, Player.opp] using wins_swap hw
  cases hw with
  | now hww _ => exact not_wonBy_empty .white hww
  | step_opp _ _ _ hall =>
    let p₀ : Pos n := (⟨0, hn⟩, ⟨0, hn⟩)
    have hW' : Wins .white (Board.empty.set p₀ .black) .white := hall p₀ rfl
    have he : ExtraTarget .black Board.empty (Board.empty.set p₀ .black) := by
      constructor
      · intro q hq; simp [Board.empty] at hq
      · intro q
        by_cases h : q = p₀
        · subst h; simp [Board.empty, Player.opp]
        · simp [Board.set_ne _ _ h, Board.empty]
    have hB' : Wins .black (Board.empty.set p₀ .black) .white := wins_mono he hB
    exact wins_exclusive hB' hW'

/-- Public game outcome for a fixed first move `p₀` by Black. -/
def BlackWin (n : Nat) (p₀ : Pos n) : Prop :=
  Wins .black (Board.empty.set p₀ .black) .white

def WhiteWin (n : Nat) (p₀ : Pos n) : Prop :=
  Wins .white (Board.empty.set p₀ .black) .white

def DrawPos (n : Nat) (p₀ : Pos n) : Prop :=
  ¬ BlackWin n p₀ ∧ ¬ WhiteWin n p₀

theorem game_trichotomy (n : Nat) (p₀ : Pos n) :
    BlackWin n p₀ ∨ WhiteWin n p₀ ∨ DrawPos n p₀ :=
  zermelo (Board.empty.set p₀ .black) .white

end Wuziqi
