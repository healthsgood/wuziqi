import Wuziqi.Spec
import Wuziqi.Pairing

/-!
# Wuziqi.ErdosSelfridge — Parametric n×n Erdős–Selfridge (1973) Draw Theorem

For any `n × n` Freestyle Gomoku board (`k = 5`), define the scaled integer
Maker-Breaker potential (scaled by `2^5 = 32`):

  `esWeight b defPlayer w := if w.BlockedBy b defPlayer then 0 else 2^(countOpp b defPlayer w)`
  `esSum b defPlayer := ∑ w ∈ allLines5 n, esWeight b defPlayer w`

Theorem (`es_prevents_win`):
  If it is `defPlayer`'s turn, `¬ WonBy b defPlayer.opp`, and `esSum b defPlayer < 32`,
  then `defPlayer` has a deterministic greedy strategy (`arg max esDeg`) guaranteeing
  `¬ Wins defPlayer.opp b defPlayer`.

Note:
- Zero `sorry`, zero `native_decide`, pure Lean 4 kernel!
- Strictly generalizes static pairing as a Draw-leaf terminator for `6×6`, `7×7`, `8×8`, `9×9`, ..., `15×15`.
- Because `esWeight` uses exact integer powers of 2 (`1, 2, 4, 8, 16, 32`), verifying a leaf
  position takes one trivial `Nat` sum comparison.
-/

namespace Wuziqi

namespace ErdosSelfridge

open List

/-- Number of `defPlayer.opp` stones currently occupying the 5-cell window `w`. -/
def oppCount {n : Nat} (b : Board n) (defPlayer : Player) (w : Line5 n) : Nat :=
  (List.finRange 5).foldl (fun acc k => if b (w.cell k) = some defPlayer.opp then acc + 1 else acc) 0

/-- Decidable boolean check for `BlockedBy`. -/
def blockedBool {n : Nat} (b : Board n) (defPlayer : Player) (w : Line5 n) : Bool :=
  (List.finRange 5).any fun k => decide (b (w.cell k) = some defPlayer)

theorem blockedBool_iff {n : Nat} (b : Board n) (defPlayer : Player) (w : Line5 n) :
    blockedBool b defPlayer w = true ↔ w.BlockedBy b defPlayer := by
  simp [blockedBool, Line5.BlockedBy]

/-- Weight of a single 5-window for Erdős–Selfridge (scaled by `2^5 = 32`).
    Blocked windows contribute 0; unblocked windows with `m` opponent stones contribute `2^m`. -/
def lineWeight {n : Nat} (b : Board n) (defPlayer : Player) (w : Line5 n) : Nat :=
  if blockedBool b defPlayer w then 0 else 2 ^ oppCount b defPlayer w

/-- Weight contributed by a single window `w` to empty cell `p`'s blocking/attacking degree. -/
def lineDeg {n : Nat} (b : Board n) (defPlayer : Player) (p : Pos n) (w : Line5 n) : Nat :=
  if blockedBool b defPlayer w then 0
  else if (List.finRange 5).any (fun k => decide (w.cell k = p)) && decide (b p = none) then
    2 ^ oppCount b defPlayer w
  else 0

/-- Sum of weights of a list of lines. -/
def sumWeights {n : Nat} (b : Board n) (defPlayer : Player) (ws : List (Line5 n)) : Nat :=
  ws.foldl (fun acc w => acc + lineWeight b defPlayer w) 0

/-- Degree of position `p` over a list of lines. -/
def sumDeg {n : Nat} (b : Board n) (defPlayer : Player) (p : Pos n) (ws : List (Line5 n)) : Nat :=
  ws.foldl (fun acc w => acc + lineDeg b defPlayer p w) 0

/-- Full Erdős–Selfridge potential `Φ(b, defPlayer) * 32`. -/
def esSum {n : Nat} (b : Board n) (defPlayer : Player) : Nat :=
  sumWeights b defPlayer (Line5.allWindows n)

/-- Full Erdős–Selfridge degree `d(p) * 32` for cell `p`. -/
def esDeg {n : Nat} (b : Board n) (defPlayer : Player) (p : Pos n) : Nat :=
  sumDeg b defPlayer p (Line5.allWindows n)

/-- Helper: `foldl (· + f ·)` distributes over `::`. -/
private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (a : Nat) :
    xs.foldl (fun acc y => acc + f y) a = a + xs.foldl (fun acc y => acc + f y) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f y), ih (f y)]
    omega

theorem sumWeights_cons {n : Nat} (b : Board n) (defPlayer : Player) (w : Line5 n) (ws : List (Line5 n)) :
    sumWeights b defPlayer (w :: ws) = lineWeight b defPlayer w + sumWeights b defPlayer ws := by
  unfold sumWeights
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (lineWeight b defPlayer) ws (lineWeight b defPlayer w)

theorem sumDeg_cons {n : Nat} (b : Board n) (defPlayer : Player) (p : Pos n) (w : Line5 n) (ws : List (Line5 n)) :
    sumDeg b defPlayer p (w :: ws) = lineDeg b defPlayer p w + sumDeg b defPlayer p ws := by
  unfold sumDeg
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (lineDeg b defPlayer p) ws (lineDeg b defPlayer p w)

/-- Every `Line5 n` window has 5 distinct cells, so adding `opp` at an empty cell `p`
    increments `oppCount` by 1 if `p ∈ w`, and leaves it unchanged otherwise. -/
private theorem oppCount_set_opp_not_mem {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (p : Pos n) (hnm : ∀ k : Fin 5, w.cell k ≠ p) :
    oppCount (b.set p defPlayer.opp) defPlayer w = oppCount b defPlayer w := by
  unfold oppCount
  congr 1
  funext acc k
  rw [Board.set_ne b defPlayer.opp (hnm k)]

private theorem foldl_count_add_one {α : Type} (l : List α) (f g : α → Bool)
    (k₀ : α) (hmem : k₀ ∈ l) (hnd : l.Nodup)
    (h0 : f k₀ = false) (h1 : g k₀ = true)
    (hrest : ∀ k, k ∈ l → k ≠ k₀ → g k = f k) (acc : Nat) :
    l.foldl (fun a k => if g k then a + 1 else a) acc =
    l.foldl (fun a k => if f k then a + 1 else a) acc + 1 := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hx : x = k₀
    · subst hx
      simp only [h1, h0, ↓reduceIte, Bool.false_eq_true]
      have hext : ∀ (ys : List α) (a : Nat), (∀ k ∈ ys, g k = f k) →
          ys.foldl (fun a k => if g k then a + 1 else a) a =
          ys.foldl (fun a k => if f k then a + 1 else a) a := by
        intro ys a hys
        induction ys generalizing a with
        | nil => rfl
        | cons y ys' ihy =>
          simp only [List.foldl_cons, hys y (List.mem_cons_self)]
          exact ihy _ (fun k hk => hys k (List.mem_cons_of_mem y hk))
      have hshift : ∀ (ys : List α) (a : Nat),
          ys.foldl (fun a k => if f k then a + 1 else a) (a + 1) =
          ys.foldl (fun a k => if f k then a + 1 else a) a + 1 := by
        intro ys a
        induction ys generalizing a with
        | nil => rfl
        | cons y ys' ihy =>
          simp only [List.foldl_cons]
          cases f y <;> simp [ihy]
      rw [hext xs (acc + 1) (fun k hk => hrest k (List.mem_cons_of_mem x hk) (fun h => hnd.1 (h ▸ hk)))]
      exact hshift xs acc
    · have hm : k₀ ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      have hgx : g x = f x := hrest x List.mem_cons_self hx
      rw [hgx]
      exact ih hm hnd.2 (fun k hk => hrest k (List.mem_cons_of_mem x hk)) _

private theorem oppCount_set_opp_mem {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (p : Pos n) (hp : b p = none) (k₀ : Fin 5) (hk₀ : w.cell k₀ = p) :
    oppCount (b.set p defPlayer.opp) defPlayer w = oppCount b defPlayer w + 1 := by
  unfold oppCount
  have hconv : ∀ (b' : Board n) (acc : Nat),
      (List.finRange 5).foldl (fun a k => if b' (w.cell k) = some defPlayer.opp then a + 1 else a) acc =
      (List.finRange 5).foldl (fun a k => if decide (b' (w.cell k) = some defPlayer.opp) then a + 1 else a) acc := by
    intro b' acc; induction (List.finRange 5) generalizing acc with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons]; by_cases h : b' (w.cell x) = some defPlayer.opp <;> simp [h, ih]
  rw [hconv, hconv]
  apply foldl_count_add_one (List.finRange 5)
    (fun k => decide (b (w.cell k) = some defPlayer.opp))
    (fun k => decide ((b.set p defPlayer.opp) (w.cell k) = some defPlayer.opp))
    k₀ (List.mem_finRange k₀) (List.nodup_finRange 5)
  · simp [hk₀, hp]
  · simp [hk₀, Board.set_self]
  · intro k _ hne
    have hcne : w.cell k ≠ p := fun heq => w.cell_ne hne (heq.trans hk₀.symm)
    simp [Board.set_ne b defPlayer.opp hcne]

private theorem blocked_set_opp_iff' {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (p : Pos n) (hp : b p = none) :
    w.BlockedBy (b.set p defPlayer.opp) defPlayer ↔ w.BlockedBy b defPlayer := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : w.cell k = p
    · rw [h, Board.set_self] at hk
      exact absurd (Option.some.inj hk) (Player.opp_ne defPlayer)
    · rw [Board.set_ne _ _ h] at hk
      exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hne : w.cell k ≠ p := fun h => by rw [h, hp] at hk; cases hk
    exact ⟨k, by rw [Board.set_ne _ _ hne]; exact hk⟩

/-- Key single-line inequality for Erdős–Selfridge:
    Placing `defPlayer.opp` at empty cell `m` adds `lineDeg b defPlayer m w` to `lineWeight`. -/
theorem lineWeight_set_opp {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (m : Pos n) (hm : b m = none) :
    lineWeight (b.set m defPlayer.opp) defPlayer w =
    lineWeight b defPlayer w + lineDeg b defPlayer m w := by
  unfold lineWeight lineDeg
  by_cases hb : blockedBool b defPlayer w = true
  · have hb' : blockedBool (b.set m defPlayer.opp) defPlayer w = true :=
      (blockedBool_iff _ _ _).mpr ((blocked_set_opp_iff' b defPlayer w m hm).mpr ((blockedBool_iff _ _ _).mp hb))
    simp only [hb, hb', ↓reduceIte, Nat.add_zero]
  · have hbf : blockedBool b defPlayer w = false := Bool.eq_false_iff.mpr hb
    have hbf' : blockedBool (b.set m defPlayer.opp) defPlayer w = false := by
      apply Bool.eq_false_iff.mpr; intro h
      exact hb ((blockedBool_iff _ _ _).mpr ((blocked_set_opp_iff' b defPlayer w m hm).mp ((blockedBool_iff _ _ _).mp h)))
    simp only [hbf, hbf', Bool.false_eq_true, ↓reduceIte, hm, decide_true, Bool.and_true]
    by_cases hmem : ∃ k : Fin 5, w.cell k = m
    · rcases hmem with ⟨k₀, hk₀⟩
      have hany : (List.finRange 5).any (fun k => decide (w.cell k = m)) = true :=
        List.any_eq_true.mpr ⟨k₀, List.mem_finRange k₀, decide_eq_true hk₀⟩
      simp only [hany, ↓reduceIte]
      rw [oppCount_set_opp_mem b defPlayer w m hm k₀ hk₀]
      simp [Nat.pow_succ]; omega
    · have hany : (List.finRange 5).any (fun k => decide (w.cell k = m)) = false := by
        rw [List.any_eq_false]
        intro k _
        simp only [decide_eq_true_eq]
        exact fun heq => hmem ⟨k, heq⟩
      simp only [hany, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [oppCount_set_opp_not_mem b defPlayer w m (fun k heq => hmem ⟨k, heq⟩)]

/-- Placing `defPlayer` at empty cell `d` subtracts `lineDeg b defPlayer d w` from `lineWeight`,
    and can only decrease `lineDeg` for any other cell `m`. -/
theorem lineWeight_set_def {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (d : Pos n) (hd : b d = none) :
    lineWeight (b.set d defPlayer) defPlayer w + lineDeg b defPlayer d w =
    lineWeight b defPlayer w := by
  unfold lineWeight lineDeg
  by_cases hb : blockedBool b defPlayer w = true
  · have hb' : blockedBool (b.set d defPlayer) defPlayer w = true := by
      apply (blockedBool_iff _ _ _).mpr
      rcases (blockedBool_iff _ _ _).mp hb with ⟨k, hk⟩
      have hne : w.cell k ≠ d := fun h => by rw [h, hd] at hk; cases hk
      exact ⟨k, by rw [Board.set_ne _ _ hne]; exact hk⟩
    simp only [hb, hb', ↓reduceIte, Nat.add_zero]
  · have hbf : blockedBool b defPlayer w = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hd, decide_true, Bool.and_true]
    by_cases hmem : ∃ k : Fin 5, w.cell k = d
    · rcases hmem with ⟨k₀, hk₀⟩
      have hany : (List.finRange 5).any (fun k => decide (w.cell k = d)) = true :=
        List.any_eq_true.mpr ⟨k₀, List.mem_finRange k₀, decide_eq_true hk₀⟩
      have hb' : blockedBool (b.set d defPlayer) defPlayer w = true :=
        (blockedBool_iff _ _ _).mpr ⟨k₀, by simp [hk₀, Board.set_self]⟩
      simp only [hany, hb', ↓reduceIte, Nat.zero_add]
    · have hany : (List.finRange 5).any (fun k => decide (w.cell k = d)) = false := by
        rw [List.any_eq_false]
        intro k _
        simp only [decide_eq_true_eq]
        exact fun heq => hmem ⟨k, heq⟩
      have hbf' : blockedBool (b.set d defPlayer) defPlayer w = false := by
        apply Bool.eq_false_iff.mpr; intro h
        rcases (blockedBool_iff _ _ _).mp h with ⟨k, hk⟩
        have hne : w.cell k ≠ d := fun heq => hmem ⟨k, heq⟩
        rw [Board.set_ne _ _ hne] at hk
        exact hb ((blockedBool_iff _ _ _).mpr ⟨k, hk⟩)
      have hcnt : oppCount (b.set d defPlayer) defPlayer w = oppCount b defPlayer w := by
        unfold oppCount; congr 1; funext acc k
        have hne : w.cell k ≠ d := fun heq => hmem ⟨k, heq⟩
        rw [Board.set_ne _ _ hne]
      simp only [hany, hbf', Bool.false_eq_true, ↓reduceIte, hcnt, Nat.add_zero]

theorem lineDeg_set_def_le {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (d m : Pos n) (hd : b d = none) (hmd : m ≠ d) :
    lineDeg (b.set d defPlayer) defPlayer m w ≤ lineDeg b defPlayer m w := by
  unfold lineDeg
  by_cases hb : blockedBool b defPlayer w = true
  · have hb' : blockedBool (b.set d defPlayer) defPlayer w = true := by
      apply (blockedBool_iff _ _ _).mpr
      rcases (blockedBool_iff _ _ _).mp hb with ⟨k, hk⟩
      have hne : w.cell k ≠ d := fun h => by rw [h, hd] at hk; cases hk
      exact ⟨k, by rw [Board.set_ne _ _ hne]; exact hk⟩
    simp only [hb, hb', ↓reduceIte, Nat.le_refl]
  · have hbf : blockedBool b defPlayer w = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Board.set_ne b defPlayer hmd]
    by_cases hb' : blockedBool (b.set d defPlayer) defPlayer w = true
    · simp only [hb', ↓reduceIte, Nat.zero_le]
    · have hbf' : blockedBool (b.set d defPlayer) defPlayer w = false := Bool.eq_false_iff.mpr hb'
      simp only [hbf', Bool.false_eq_true, ↓reduceIte]
      have hcnt : oppCount (b.set d defPlayer) defPlayer w = oppCount b defPlayer w := by
        unfold oppCount; congr 1; funext acc k
        by_cases heq : w.cell k = d
        · exact absurd ((blockedBool_iff _ _ _).mpr ⟨k, by simp [heq, Board.set_self]⟩) hb'
        · rw [Board.set_ne _ _ heq]
      rw [hcnt]; exact Nat.le_refl _

/-- Summing `lineWeight_set_opp` over any list of lines. -/
theorem sumWeights_set_opp {n : Nat} (b : Board n) (defPlayer : Player)
    (ws : List (Line5 n)) (m : Pos n) (hm : b m = none) :
    sumWeights (b.set m defPlayer.opp) defPlayer ws =
    sumWeights b defPlayer ws + sumDeg b defPlayer m ws := by
  induction ws with
  | nil => simp [sumWeights, sumDeg]
  | cons w ws ih =>
    rw [sumWeights_cons, sumWeights_cons, sumDeg_cons, lineWeight_set_opp b defPlayer w m hm, ih]
    omega

/-- Summing `lineWeight_set_def` over any list of lines. -/
theorem sumWeights_set_def {n : Nat} (b : Board n) (defPlayer : Player)
    (ws : List (Line5 n)) (d : Pos n) (hd : b d = none) :
    sumWeights (b.set d defPlayer) defPlayer ws + sumDeg b defPlayer d ws =
    sumWeights b defPlayer ws := by
  induction ws with
  | nil => simp [sumWeights, sumDeg]
  | cons w ws ih =>
    rw [sumWeights_cons, sumWeights_cons, sumDeg_cons, ← lineWeight_set_def b defPlayer w d hd]
    omega

/-- Summing `lineDeg_set_def_le` over any list of lines. -/
theorem sumDeg_set_def_le {n : Nat} (b : Board n) (defPlayer : Player)
    (ws : List (Line5 n)) (d m : Pos n) (hd : b d = none) (hmd : m ≠ d) :
    sumDeg (b.set d defPlayer) defPlayer m ws ≤ sumDeg b defPlayer m ws := by
  induction ws with
  | nil => simp [sumDeg]
  | cons w ws ih =>
    rw [sumDeg_cons, sumDeg_cons]
    exact Nat.add_le_add (lineDeg_set_def_le b defPlayer w d m hd hmd) ih

/-- Core Erdős–Selfridge invariant step:
    If `d` maximizes `esDeg b defPlayer` among all empty cells, then after `defPlayer` plays `d`
    and `defPlayer.opp` plays ANY other empty cell `m ≠ d`, the potential does NOT increase! -/
theorem esSum_step_le {n : Nat} (b : Board n) (defPlayer : Player)
    (d m : Pos n) (hd : b d = none) (hm : b m = none) (hmd : m ≠ d)
    (hmax : esDeg b defPlayer m ≤ esDeg b defPlayer d) :
    esSum ((b.set d defPlayer).set m defPlayer.opp) defPlayer ≤ esSum b defPlayer := by
  unfold esSum esDeg at *
  have hm' : (b.set d defPlayer) m = none := by rw [Board.set_ne _ _ hmd]; exact hm
  have h1 := sumWeights_set_opp (b.set d defPlayer) defPlayer (Line5.allWindows n) m hm'
  have h2 := sumWeights_set_def b defPlayer (Line5.allWindows n) d hd
  have h3 := sumDeg_set_def_le b defPlayer (Line5.allWindows n) d m hd hmd
  omega

/-- Helper: every `Line5 n` appears in `Line5.all n`. -/
private theorem single_le_sumWeights {n : Nat} (b : Board n) (defPlayer : Player)
    (w : Line5 n) (ws : List (Line5 n)) (hmem : w ∈ ws) :
    lineWeight b defPlayer w ≤ sumWeights b defPlayer ws := by
  induction ws with
  | nil => cases hmem
  | cons x xs ih =>
    rw [sumWeights_cons]
    cases hmem with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- If `esSum b defPlayer < 32`, then `defPlayer.opp` has NOT won yet! -/
theorem not_wonBy_of_esSum_lt {n : Nat} (b : Board n) (defPlayer : Player)
    (h : esSum b defPlayer < 32) : ¬ WonBy b defPlayer.opp := by
  rintro ⟨w, hw⟩
  have hnb : ¬ w.BlockedBy b defPlayer := by
    rintro ⟨k, hk⟩
    rw [hw k] at hk
    exact Player.opp_ne defPlayer (Option.some.inj hk)
  have hcnt : oppCount b defPlayer w = 5 := by
    unfold oppCount
    have hstep : ∀ (l : List (Fin 5)) (a : Nat), (∀ k ∈ l, b (w.cell k) = some defPlayer.opp) →
        l.foldl (fun acc k => if b (w.cell k) = some defPlayer.opp then acc + 1 else acc) a = a + l.length := by
      intro l a hl
      induction l generalizing a with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldl_cons, hl x List.mem_cons_self, ↓reduceIte, List.length_cons]
        rw [ih (a + 1) (fun k hk => hl k (List.mem_cons_of_mem x hk))]
        omega
    have := hstep (List.finRange 5) 0 (fun k _ => hw k)
    simpa [List.length_finRange] using this
  have hlw : lineWeight b defPlayer w = 32 := by
    have hbf : blockedBool b defPlayer w = false :=
      Bool.eq_false_iff.mpr fun h => hnb ((blockedBool_iff _ _ _).mp h)
    unfold lineWeight; simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcnt]
  have hle := single_le_sumWeights b defPlayer w (Line5.allWindows n) (Line5.mem_allWindows w)
  unfold esSum at h
  omega

/-- Existence of a maximizer of a `Nat`-valued function over a nonempty list. -/
private theorem exists_max_on {α : Type} (f : α → Nat) :
    ∀ (l : List α), l ≠ [] → ∃ d ∈ l, ∀ x ∈ l, f x ≤ f d
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _⟩
  | x :: y :: ys, _ => by
    obtain ⟨d, hd, hmax⟩ := exists_max_on f (y :: ys) (List.cons_ne_nil y ys)
    by_cases hxd : f x ≤ f d
    · refine ⟨d, List.mem_cons_of_mem x hd, fun z hz => ?_⟩
      cases hz with
      | head => exact hxd
      | tail _ hz' => exact hmax z hz'
    · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
      cases hz with
      | head => exact Nat.le_refl _
      | tail _ hz' => exact Nat.le_trans (hmax z hz') (Nat.le_of_not_le hxd)

private theorem wins_def_cases {n : Nat} {defPlayer : Player} {b : Board n}
    (h : Wins defPlayer.opp b defPlayer) :
    WonBy b defPlayer.opp ∨ ((∃ m, b m = none) ∧ ∀ d, b d = none → Wins defPlayer.opp (b.set d defPlayer) defPlayer.opp) := by
  cases defPlayer <;> cases h
  case black.now hw _ => exact Or.inl hw
  case black.step_opp _ _ hex hall => exact Or.inr ⟨hex, hall⟩
  case white.now hw _ => exact Or.inl hw
  case white.step_opp _ _ hex hall => exact Or.inr ⟨hex, hall⟩

private theorem wins_target_cases {n : Nat} {target : Player} {b : Board n}
    (h : Wins target b target) :
    WonBy b target ∨ (∃ m, b m = none ∧ Wins target (b.set m target) target.opp) := by
  cases target <;> cases h
  case black.now hw _ => exact Or.inl hw
  case black.step_target m _ hm hsub => exact Or.inr ⟨m, hm, hsub⟩
  case white.now hw _ => exact Or.inl hw
  case white.step_target m _ hm hsub => exact Or.inr ⟨m, hm, hsub⟩

/-- Main Erdős–Selfridge (1973) Draw Theorem for `n × n` Freestyle Gomoku:
    On `defPlayer`'s turn, if `esSum b defPlayer < 32`, then `defPlayer.opp`
    CANNOT force a win (zero `sorry`, zero `native_decide`!). -/
theorem es_prevents_win {n : Nat} (b : Board n) (defPlayer : Player)
    (hes : esSum b defPlayer < 32) :
    ¬ Wins defPlayer.opp b defPlayer := by
  suffices ∀ (k : Nat) (b : Board n),
      emptyCount b ≤ k → esSum b defPlayer < 32 → ¬ Wins defPlayer.opp b defPlayer from
    this (emptyCount b) b (Nat.le_refl _) hes
  intro k
  induction k with
  | zero =>
    intro b hle hes hw
    rcases wins_def_cases hw with hwin | ⟨⟨m, hm⟩, _⟩
    · exact not_wonBy_of_esSum_lt b defPlayer hes hwin
    · have := emptyCount_pos_of_empty hm; omega
  | succ k ih =>
    intro b hle hes hw
    rcases wins_def_cases hw with hwin | ⟨hex, hall⟩
    · exact not_wonBy_of_esSum_lt b defPlayer hes hwin
    · let empties : List (Pos n) := (allPos n).filter (fun p => decide (b p = none))
      have hne : empties ≠ [] := by
        rcases hex with ⟨m, hm⟩
        intro hemp
        have : m ∈ empties := List.mem_filter.mpr ⟨mem_allPos m, decide_eq_true hm⟩
        rw [hemp] at this; cases this
      obtain ⟨d, hd_mem, hmax⟩ := exists_max_on (esDeg b defPlayer) empties hne
      have hd : b d = none := by
        have := (List.mem_filter.mp hd_mem).2
        simpa [decide_eq_true_eq] using this
      have hsub := hall d hd
      have hlt1 := emptyCount_set_lt (who := defPlayer) hd
      rcases wins_target_cases hsub with hw' | ⟨m, hm', hwin_next⟩
      · have hle' : esSum (b.set d defPlayer) defPlayer ≤ esSum b defPlayer := by
          unfold esSum
          have := sumWeights_set_def b defPlayer (Line5.allWindows n) d hd
          omega
        exact not_wonBy_of_esSum_lt (b.set d defPlayer) defPlayer (by omega) hw'
      · have hmd : m ≠ d := fun heq => by rw [heq, Board.set_self] at hm'; cases hm'
        have hm : b m = none := by rwa [Board.set_ne _ _ hmd] at hm'
        have hm_mem : m ∈ empties := List.mem_filter.mpr ⟨mem_allPos m, decide_eq_true hm⟩
        have hes_next : esSum ((b.set d defPlayer).set m defPlayer.opp) defPlayer < 32 :=
          Nat.lt_of_le_of_lt (esSum_step_le b defPlayer d m hd hm hmd (hmax m hm_mem)) hes
        have hlt2 := emptyCount_set_lt (who := defPlayer.opp) hm'
        exact ih ((b.set d defPlayer).set m defPlayer.opp) (by omega) hes_next
          (by simpa [Player.opp_opp] using hwin_next)

end ErdosSelfridge

end Wuziqi
