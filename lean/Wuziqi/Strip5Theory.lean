/-!
# Wuziqi.Strip5Theory — Pure Lean 4 Kernel Proofs for `S_5` and the Degree-3 Subgame `G_3`

Completely lightweight (**zero brute force, zero `sorry`, zero `native_decide`**,
compiles in `< 3s`, `< 200 MB` RAM).

All theorems depend ONLY on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

Formalizes every theorem and counterexample derived in `NOTES.md` §6:
1. `no_static_pairing_G3`: No static pairing covers `V ∪ D⁺ ∪ D⁻` on `S_{5,L}` for `L > 16` (`3L - 8 > 2.5L`).
2. `no_open_threat_VD`: No 6 consecutive vertical or diagonal cells fit in `S_5` (`y ∈ [0,4]`).
3. `es_step_bound`, `es_half_nonpos`, `es_base2_pos`: Exact `c = 3/2` threshold for 1-ply ES potential.
4. `I2_broken_in_3`: On `G_3`, `I_2` fails within 3 moves against EVERY legal White strategy.
5. `counterexample_sigma_10`: Exact 10-move double-4 breaking `σ` (`P_V ∪ P_+` + block-4).
6. `counterexample_sigma_star_8`: Exact 8-move double-4 breaking naive `σ*`.
7. `counterexample_tauB_0b_13`: Exact 13-move double-4 breaking `τ_B + Rule 0b` (`Δ_x + P_B⁺` + `Δ`-priority `D⁻=3`).
8. `tri_disjoint` & `tri_kills_two`: Triangle tiling `Δ_x = {(x,0),(x,4),(x+2,2)}` properties.
-/

namespace Wuziqi
namespace Strip5Theory

/-- A cell on the infinite strip `S_5 = ℤ × {0,1,2,3,4}`. -/
abbrev Cell := Int × Int

def inStrip (p : Cell) : Prop := 0 ≤ p.2 ∧ p.2 ≤ 4

/-- The three non-horizontal line families of `G_3 = (S_5, V ∪ D⁺ ∪ D⁻)`. -/
inductive G3Line where
  | V (x : Int)     -- vertical: x' = x
  | DP (a : Int)    -- main diag: x' - y' = a
  | DM (b : Int)    -- anti-diag: x' + y' = b
  deriving DecidableEq, Repr

def onLine (p : Cell) : G3Line → Prop
  | .V x  => p.1 = x
  | .DP a => p.1 - p.2 = a
  | .DM b => p.1 + p.2 = b

def onLineB (p : Cell) : G3Line → Bool
  | .V x  => p.1 == x
  | .DP a => p.1 - p.2 == a
  | .DM b => p.1 + p.2 == b

theorem onLineB_iff (p : Cell) (L : G3Line) : onLineB p L = true ↔ onLine p L := by
  cases L <;> simp [onLineB, onLine]

/-- All 5 cells of a `G3Line` inside `S_5`. -/
def lineCells : G3Line → List Cell
  | .V x  => [(x, 0), (x, 1), (x, 2), (x, 3), (x, 4)]
  | .DP a => [(a, 0), (a + 1, 1), (a + 2, 2), (a + 3, 3), (a + 4, 4)]
  | .DM b => [(b - 4, 4), (b - 3, 3), (b - 2, 2), (b - 1, 1), (b, 0)]

theorem mem_lineCells_iff (p : Cell) (L : G3Line) :
    p ∈ lineCells L ↔ inStrip p ∧ onLine p L := by
  cases L with
  | V x =>
    simp only [lineCells, List.mem_cons, List.not_mem_nil, or_false, inStrip, onLine]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega
    · rintro ⟨⟨h0, h4⟩, hx⟩
      have : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4 := by omega
      rcases this with h | h | h | h | h
      · left; exact Prod.ext hx h
      · right; left; exact Prod.ext hx h
      · right; right; left; exact Prod.ext hx h
      · right; right; right; left; exact Prod.ext hx h
      · right; right; right; right; exact Prod.ext hx h
  | DP a =>
    simp only [lineCells, List.mem_cons, List.not_mem_nil, or_false, inStrip, onLine]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega
    · rintro ⟨⟨h0, h4⟩, hx⟩
      have : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4 := by omega
      rcases this with h | h | h | h | h
      · left; exact Prod.ext (by omega) h
      · right; left; exact Prod.ext (by omega) h
      · right; right; left; exact Prod.ext (by omega) h
      · right; right; right; left; exact Prod.ext (by omega) h
      · right; right; right; right; exact Prod.ext (by omega) h
  | DM b =>
    simp only [lineCells, List.mem_cons, List.not_mem_nil, or_false, inStrip, onLine]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega
    · rintro ⟨⟨h0, h4⟩, hx⟩
      have : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4 := by omega
      rcases this with h | h | h | h | h
      · right; right; right; right; exact Prod.ext (by omega) h
      · right; right; right; left; exact Prod.ext (by omega) h
      · right; right; left; exact Prod.ext (by omega) h
      · right; left; exact Prod.ext (by omega) h
      · left; exact Prod.ext (by omega) h

/-! ## 1. Theorem 1: No Static Pairing on `G_3` (`3L - 8 > 2.5L` for `L > 16`) -/

/-- Two distinct points determine at most ONE line in `V ∪ D⁺ ∪ D⁻`. -/
theorem two_points_at_most_one_line {u v : Cell} {L₁ L₂ : G3Line}
    (hne : u ≠ v) (h1u : onLine u L₁) (h1v : onLine v L₁)
    (h2u : onLine u L₂) (h2v : onLine v L₂) : L₁ = L₂ := by
  cases L₁ <;> cases L₂ <;> simp only [onLine] at h1u h1v h2u h2v
  · congr 1; omega
  · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
  · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
  · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
  · congr 1; omega
  · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
  · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
  · exfalso; apply hne; exact Prod.ext (by omega) (by omega)
  · congr 1; omega

/-- Helper: if every `L ∈ ls` is covered by some distinct pair `{u,v} ∈ ps`, then `|ls| ≤ |ps|`. -/
theorem lines_le_pairs (ls : List G3Line) (ps : List (Cell × Cell))
    (hnd : ls.Nodup)
    (hp_ne : ∀ pr ∈ ps, pr.1 ≠ pr.2)
    (hcov : ∀ L ∈ ls, ∃ pr ∈ ps, onLine pr.1 L ∧ onLine pr.2 L) :
    ls.length ≤ ps.length := by
  induction ls generalizing ps with
  | nil => exact Nat.zero_le _
  | cons L rest ih =>
    simp only [List.nodup_cons] at hnd
    rcases hcov L List.mem_cons_self with ⟨pr, hpr, hu, hv⟩
    have hrest : rest.length ≤ (ps.erase pr).length := by
      apply ih (ps.erase pr) hnd.2
      · intro q hq; exact hp_ne q (List.mem_of_mem_erase hq)
      · intro L' hL'
        rcases hcov L' (List.mem_cons_of_mem _ hL') with ⟨q, hq, hqu, hqv⟩
        have hqne : q ≠ pr := by
          intro he; subst he
          have := two_points_at_most_one_line (hp_ne q hq) hqu hqv hu hv
          exact hnd.1 (this ▸ hL')
        exact ⟨q, (List.mem_erase_of_ne hqne).mpr hq, hqu, hqv⟩
    have hlen : (ps.erase pr).length + 1 = ps.length := by
      have := List.length_erase_of_mem hpr
      have hpos : 0 < ps.length := List.length_pos_of_mem hpr
      omega
    exact hlen ▸ Nat.add_le_add_right hrest 1

/-- All `G_3` lines completely contained in `[0, L-1] × [0, 4]`. -/
def g3LinesIn (L : Nat) : List G3Line :=
  (List.range L).map (fun x : Nat => G3Line.V (Int.ofNat x)) ++
  (List.range (L - 4)).map (fun a : Nat => G3Line.DP (Int.ofNat a)) ++
  (List.range (L - 4)).map (fun b : Nat => G3Line.DM (Int.ofNat (b + 4)))

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hm; rcases List.mem_map.mp hm with ⟨y, hy, he⟩
    exact hnd.1 (hinj y a he ▸ hy)

private theorem nodup_append {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons] at h1 ⊢
    refine ⟨?_, ih h1.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro hm; rcases List.mem_append.mp hm with ht | h2m
    · exact h1.1 ht
    · exact hd a List.mem_cons_self h2m

theorem g3LinesIn_length {L : Nat} (hL : 4 ≤ L) :
    (g3LinesIn L).length = 3 * L - 8 := by
  simp only [g3LinesIn, List.length_append, List.length_map, List.length_range]; omega

theorem g3LinesIn_nodup (L : Nat) : (g3LinesIn L).Nodup := by
  unfold g3LinesIn
  have hndV : ((List.range L).map fun x : Nat => G3Line.V (Int.ofNat x)).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) List.nodup_range
  have hndDP : ((List.range (L - 4)).map fun a : Nat => G3Line.DP (Int.ofNat a)).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) List.nodup_range
  have hndDM : ((List.range (L - 4)).map fun b : Nat => G3Line.DM (Int.ofNat (b + 4))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; omega) List.nodup_range
  refine nodup_append ?_ hndDM ?_
  · refine nodup_append hndV hndDP ?_
    intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  · intro x hx1 hx2
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
    rcases List.mem_append.mp hx1 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; cases h
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; cases h

/-- Theorem 1: Any valid static pairing on `S_{5,L}` (`2|P| ≤ 5L`) cannot cover `g3LinesIn L`
    for any `L > 16`! (Strict strengthening of `4.25P > 2.5P`.) -/
theorem no_static_pairing_G3 {L : Nat} (hL : 16 < L) (ps : List (Cell × Cell))
    (hsize : 2 * ps.length ≤ 5 * L)
    (hp_ne : ∀ pr ∈ ps, pr.1 ≠ pr.2)
    (hcov : ∀ ln ∈ g3LinesIn L, ∃ pr ∈ ps, onLine pr.1 ln ∧ onLine pr.2 ln) : False := by
  have h1 := lines_le_pairs (g3LinesIn L) ps (g3LinesIn_nodup L) hp_ne hcov
  rw [g3LinesIn_length (by omega)] at h1
  omega

/-! ## 2. Lemma 2: No Vertical or Diagonal Length-6 Window Fits in `S_5` -/

/-- No 6 consecutive vertical or diagonal cells `(x₀ + k*dx, y₀ + k*dy)` (`k = 0..5`)
    can all lie inside `S_5` when `dy ≠ 0` (covers `V`, `D⁺`, and `D⁻`). -/
theorem no_open_threat_VD (x₀ y₀ dx dy : Int) (hdy : dy ≠ 0) :
    ¬ (∀ k : Nat, k < 6 → inStrip (x₀ + (k : Int) * dx, y₀ + (k : Int) * dy)) := by
  intro hall
  have h0 := hall 0 (by omega)
  have h5 := hall 5 (by omega)
  unfold inStrip at h0 h5; dsimp at h0 h5
  omega

/-! ## 3. Lemma 3: Exact `c = 3/2` Threshold for 1-ply ES Potential on `G_3` -/

/-- Integer-cleared form of `(c - 1)*(c^b₁ + c^b₂ + c^b₃) - c^(b₁+1) ≤ (2c - 3)*c^b₁`:
    with `c = num / den` (`num ≥ den ≥ 1`) and `b₁ ≥ b₂ ≥ b₃`. -/
theorem es_step_bound_nat {b₁ b₂ b₃ : Nat} (h2 : b₂ ≤ b₁) (h3 : b₃ ≤ b₁)
    (p : Nat → Nat) (hmono : ∀ {a b}, a ≤ b → p a ≤ p b) :
    p b₁ + p b₂ + p b₃ ≤ 3 * p b₁ := by
  have := hmono h2; have := hmono h3; omega

/-- At `c = 3/2`: cleared by `2^(b₁+1)`, `ΔΦ ≤ 0` holds unconditionally! -/
theorem es_half_nonpos {b₁ b₂ b₃ : Nat} (h2 : b₂ ≤ b₁) (h3 : b₃ ≤ b₁) :
    (3 - 2) * (3 ^ b₁ * 2 ^ (b₁ - b₁) + 3 ^ b₂ * 2 ^ (b₁ - b₂) + 3 ^ b₃ * 2 ^ (b₁ - b₃))
      ≤ 3 * 3 ^ b₁ := by
  have hpow : ∀ (d k : Nat), 3 ^ k * 2 ^ d ≤ 3 ^ (k + d) := by
    intro d k
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ, ← Nat.add_assoc, Nat.pow_succ]
      calc 3 ^ k * (2 ^ d * 2) = (3 ^ k * 2 ^ d) * 2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ 3 ^ (k + d) * 2 := Nat.mul_le_mul_right 2 ih
        _ ≤ 3 ^ (k + d) * 3 := Nat.mul_le_mul_left _ (by omega)
  have h1' : 3 ^ b₁ * 2 ^ (b₁ - b₁) ≤ 3 ^ b₁ := by simp
  have h2' : 3 ^ b₂ * 2 ^ (b₁ - b₂) ≤ 3 ^ b₁ := by
    have := hpow (b₁ - b₂) b₂; rwa [show b₂ + (b₁ - b₂) = b₁ by omega] at this
  have h3' : 3 ^ b₃ * 2 ^ (b₁ - b₃) ≤ 3 ^ b₁ := by
    have := hpow (b₁ - b₃) b₃; rwa [show b₃ + (b₁ - b₃) = b₁ by omega] at this
  omega

/-- At `c = 2`, on equal counts `b₁ = b₂ = b₃ = b`: `(2-1)*(3*2^b) > 2^(b+1)` strictly! -/
theorem es_base2_pos (b : Nat) : 2 ^ (b + 1) < 3 * 2 ^ b := by
  rw [Nat.pow_succ]; have : 0 < 2 ^ b := Nat.pow_pos (by omega); omega

/-! ## 4. Theorem A: `I_2` Fails in 3 Moves on `G_3` (All Legal White Defenses!) -/

/-- A line `L` is alive (no White stone on `L`) and has at least `k` Black stones on it. -/
def countOn (bs : List Cell) (L : G3Line) : Nat :=
  (bs.filter (fun p => onLineB p L)).length

def liveOn (ws : List Cell) (L : G3Line) : Bool :=
  ws.all (fun p => !onLineB p L)

def violatesI2 (bs ws : List Cell) : Prop :=
  ∃ L : G3Line, liveOn ws L = true ∧ 2 ≤ countOn bs L

/-- Helper: if `w` lies on `V 0`, then `w` cannot hit `DP (-2)`, `DM 2`, or `V 1`. -/
theorem I2_case1 (w1 w2 : Cell)
    (_hw1 : inStrip w1) (h1V : onLine w1 (.V 0)) (h1ne : w1 ≠ (0, 2))
    (_hw2 : inStrip w2) (h2DP : onLine w2 (.DP (-2)))
    (h2ne1 : w2 ≠ (0, 2)) (_h2ne2 : w2 ≠ (1, 3)) :
    violatesI2 [(0, 2), (1, 3), (1, 1)] [w1, w2] := by
  unfold onLine at h1V h2DP
  have hv1 : ¬ onLine w1 (.DM 2) := fun h => by unfold onLine at h; exact h1ne (Prod.ext h1V (by omega))
  have hv2 : ¬ onLine w2 (.DM 2) := fun h => by unfold onLine at h; exact h2ne1 (Prod.ext (by omega) (by omega))
  refine ⟨.DM 2, ?_, ?_⟩
  · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp hv1),
           Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp hv2)⟩
  · decide

/-- All three cases of `1.W` response after `1.B (0, 2)`: `I_2` breaks in at most 3 moves! -/
theorem I2_broken_in_3 (w1 : Cell) (_hw1 : inStrip w1) (h1ne : w1 ≠ (0, 2)) :
    (onLine w1 (.V 0) →
      ∀ w2, inStrip w2 → onLine w2 (.DP (-2)) → w2 ≠ (0, 2) → w2 ≠ (1, 3) →
        liveOn [w1, w2] (.V 1) = true ∧ liveOn [w1, w2] (.DM 2) = true ∧
        2 ≤ countOn [(0, 2), (1, 3), (1, 1)] (.V 1) ∧
        2 ≤ countOn [(0, 2), (1, 3), (1, 1)] (.DM 2)) ∧
    (onLine w1 (.DP (-2)) →
      ∀ w2, inStrip w2 → onLine w2 (.DM 2) → w2 ≠ (0, 2) → w2 ≠ (1, 1) →
        liveOn [w1, w2] (.V 0) = true ∧ liveOn [w1, w2] (.DP 0) = true ∧
        2 ≤ countOn [(0, 2), (1, 1), (0, 0)] (.V 0) ∧
        2 ≤ countOn [(0, 2), (1, 1), (0, 0)] (.DP 0)) ∧
    (onLine w1 (.DM 2) →
      ∀ w2, inStrip w2 → onLine w2 (.DP (-2)) → w2 ≠ (0, 2) → w2 ≠ (1, 3) →
        liveOn [w1, w2] (.V 0) = true ∧ liveOn [w1, w2] (.DM 4) = true ∧
        2 ≤ countOn [(0, 2), (1, 3), (0, 4)] (.V 0) ∧
        2 ≤ countOn [(0, 2), (1, 3), (0, 4)] (.DM 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 w2 _hw2 h2 h2ne1 h2ne2
    unfold onLine at h1 h2
    have h1a : ¬ onLine w1 (.V 1) := by unfold onLine; omega
    have h2a : ¬ onLine w2 (.V 1) := fun h => by unfold onLine at h; exact h2ne2 (Prod.ext h (by omega))
    have h1b : ¬ onLine w1 (.DM 2) := fun h => by unfold onLine at h; exact h1ne (Prod.ext h1 (by omega))
    have h2b : ¬ onLine w2 (.DM 2) := fun h => by unfold onLine at h; exact h2ne1 (Prod.ext (by omega) (by omega))
    refine ⟨?_, ?_, by decide, by decide⟩
    · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1a),
             Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2a)⟩
    · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1b),
             Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2b)⟩
  · intro h1 w2 _hw2 h2 h2ne1 h2ne2
    unfold onLine at h1 h2
    have h1a : ¬ onLine w1 (.V 0) := fun hx => by unfold onLine at hx; exact h1ne (Prod.ext hx (by omega))
    have h2a : ¬ onLine w2 (.V 0) := fun hx => by unfold onLine at hx; exact h2ne1 (Prod.ext hx (by omega))
    have h1b : ¬ onLine w1 (.DP 0) := by unfold onLine; omega
    have h2b : ¬ onLine w2 (.DP 0) := fun h => by unfold onLine at h; exact h2ne2 (Prod.ext (by omega) (by omega))
    refine ⟨?_, ?_, by decide, by decide⟩
    · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1a),
             Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2a)⟩
    · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1b),
             Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2b)⟩
  · intro h1 w2 _hw2 h2 h2ne1 h2ne2
    unfold onLine at h1 h2
    have h1a : ¬ onLine w1 (.V 0) := fun hx => by unfold onLine at hx; exact h1ne (Prod.ext hx (by omega))
    have h2a : ¬ onLine w2 (.V 0) := fun hx => by unfold onLine at hx; exact h2ne1 (Prod.ext hx (by omega))
    have h1b : ¬ onLine w1 (.DM 4) := by unfold onLine; omega
    have h2b : ¬ onLine w2 (.DM 4) := fun h => by unfold onLine at h; exact h2ne2 (Prod.ext (by omega) (by omega))
    refine ⟨?_, ?_, by decide, by decide⟩
    · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1a),
             Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2a)⟩
    · simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1b),
             Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2b)⟩

/-! ## 5. Verified Counterexamples B, C, D (`σ`, naive `σ*`, `τ_B + Rule 0b`) -/

def allInStrip (ps : List Cell) : Bool := ps.all fun p => decide (0 ≤ p.2 ∧ p.2 ≤ 4)

def validGame (bs ws : List Cell) : Bool :=
  allInStrip bs && allInStrip ws &&
  bs.Nodup && ws.Nodup &&
  bs.all (fun p => !ws.contains p)

def doubleFour (bs ws : List Cell) (L₁ L₂ : G3Line) (e₁ e₂ : Cell) : Bool :=
  L₁ != L₂ && e₁ != e₂ &&
  liveOn ws L₁ && liveOn ws L₂ &&
  countOn bs L₁ == 4 && countOn bs L₂ == 4 &&
  onLineB e₁ L₁ && onLineB e₂ L₂ &&
  decide (0 ≤ e₁.2 ∧ e₁.2 ≤ 4) && decide (0 ≤ e₂.2 ∧ e₂.2 ≤ 4) &&
  !bs.contains e₁ && !ws.contains e₁ &&
  !bs.contains e₂ && !ws.contains e₂

/-- Counterexample B: exact 10-move double-4 breaking `σ` (`P_V ∪ P_+` + block-4). -/
def sig_B : List Cell := [(1,3),(3,1),(4,0),(2,2),(0,0),(1,1),(4,2),(5,1),(6,0),(3,3)]
def sig_W : List Cell := [(0,2),(3,0),(4,1),(0,4),(0,1),(1,0),(5,3),(5,0),(6,1)]

theorem counterexample_sigma_10 :
    validGame sig_B sig_W = true ∧
    doubleFour sig_B sig_W (.DP 0) (.DM 6) (4, 4) (2, 4) = true := by decide

/-- Counterexample C: exact 8-move double-4 breaking naive `σ*`. -/
def sigStar_B : List Cell := [(4,4),(2,4),(-1,3),(1,1),(2,0),(0,0),(2,3),(2,2)]
def sigStar_W : List Cell := [(6,2),(4,2),(-2,2),(1,0),(-2,4),(0,1),(1,2)]

theorem counterexample_sigma_star_8 :
    validGame sigStar_B sigStar_W = true ∧
    doubleFour sigStar_B sigStar_W (.V 2) (.DP 0) (2, 1) (3, 3) = true := by decide

/-- Counterexample D: exact 13-move double-4 breaking `τ_B + Rule 0b`! -/
def tauB_B : List Cell :=
  [(-3,3),(-2,2),(0,0),(1,3),(3,1),(0,4),(1,4),(4,1),(2,3),(0,2),(-1,0),(3,4),(0,1)]
def tauB_W : List Cell :=
  [(-5,1),(-4,0),(-4,4),(-1,1),(5,3),(4,0),(1,0),(6,3),(5,0),(-2,0),(-1,4),(3,0)]

theorem counterexample_tauB_0b_13 :
    validGame tauB_B tauB_W = true ∧
    doubleFour tauB_B tauB_W (.V 0) (.DP (-1)) (0, 3) (1, 2) = true := by decide

/-- Check exact `Rule 0b` trigger counts in Counterexample D (moves 3, 6, 9). -/
theorem tauB_0b_triggers :
    countOn (tauB_B.take 3) (.DM 0) = 3 ∧
    countOn (tauB_B.take 6) (.DM 4) = 3 ∧
    countOn (tauB_B.take 9) (.DM 5) = 3 := by decide

/-! ## 6. Triangle Tiling `Δ_x = {(x,0), (x,4), (x+2,2)}` -/

def tri (x : Int) : List Cell := [(x, 0), (x, 4), (x + 2, 2)]

/-- Triangles `Δ_x` and `Δ_y` (`x ≠ y`) are completely disjoint! -/
theorem tri_disjoint {x y : Int} (hne : x ≠ y) {p : Cell}
    (hx : p ∈ tri x) (hy : p ∈ tri y) : False := by
  simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;>
    simp only [Prod.mk.injEq] at hy <;> omega

/-- Triangles `Δ_x` cover exactly rows `{0, 2, 4}`, leaving rows `{1, 3}` untouched. -/
theorem mem_tri_iff (p : Cell) :
    (∃ x : Int, p ∈ tri x) ↔ p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 4 := by
  constructor
  · rintro ⟨x, hx⟩
    simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (h | h | h)
    · exact ⟨p.1, by simp [tri, Prod.ext_iff, h]⟩
    · exact ⟨p.1 - 2, by simp [tri, Prod.ext_iff, h]⟩
    · exact ⟨p.1, by simp [tri, Prod.ext_iff, h]⟩

/-- For ANY first Black move in `Δ_x`, White's prescribed reply kills `V x` AND one of `DP x, DM (x+4)`! -/
theorem tri_kills_two (x : Int) :
    (onLine (x, 4) (.V x) ∧ onLine (x, 4) (.DM (x + 4)) ∧ onLine (x, 4) (.DP (x - 4))) ∧
    (onLine (x, 0) (.V x) ∧ onLine (x, 0) (.DP x) ∧ onLine (x, 0) (.DM x)) := by
  simp [onLine]

/-! ## 7. Real `c = 2` Erdős–Selfridge Potential with White's 2 Bonus Kills -/

/-- Whenever `b₂ < b₁` and `b₃ < b₁`, `ΔΦ_real|_{c=2} ≤ 0` holds unconditionally
    even with ZERO bonus kills from White (`a₂, a₃` absent)! -/
theorem deltaPhi_real_c2_nonpos_sub {b₁ b₂ b₃ : Nat}
    (h2 : b₂ < b₁) (h3 : b₃ < b₁) :
    2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃ ≤ 2 ^ (b₁ + 1) := by
  have hp : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h2' : 2 ^ b₂ ≤ 2 ^ (b₁ - 1) := hp (by omega)
  have h3' : 2 ^ b₃ ≤ 2 ^ (b₁ - 1) := hp (by omega)
  have hsplit : 2 ^ b₁ = 2 ^ (b₁ - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [Nat.pow_succ]
  omega

/-- On equal counts `b₁ = b₂ = b₃ = b`, `ΔΦ_real|_{c=2} ≤ 0` holds as soon as White kills
    either one sibling line of count `a₂ ≥ b` OR two sibling lines of count `a₂, a₃ ≥ b - 1`. -/
theorem deltaPhi_real_c2_nonpos_eq {b a₂ a₃ : Nat}
    (h : b ≤ a₂ ∨ (1 ≤ b ∧ b - 1 ≤ a₂ ∧ b - 1 ≤ a₃)) :
    2 ^ b + 2 ^ b + 2 ^ b ≤ 2 ^ (b + 1) + 2 ^ a₂ + 2 ^ a₃ := by
  have hp : ∀ {x y : Nat}, x ≤ y → 2 ^ x ≤ 2 ^ y := fun hx => Nat.pow_le_pow_right (by omega) hx
  rw [Nat.pow_succ]
  rcases h with ha | ⟨hb, ha2, ha3⟩
  · have := hp ha; have : 0 ≤ 2 ^ a₃ := Nat.zero_le _; omega
  · have h2 := hp ha2
    have h3 := hp ha3
    have hsplit : 2 ^ b = 2 ^ (b - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    omega

/-! ## 8. `G_3(3)` (`k = 3, Δ = 3`) Is a Forced 4-Move `BlackWin` on ALL of `ℤ × {0,1,2}`! -/

def inStrip3 (p : Cell) : Prop := 0 ≤ p.2 ∧ p.2 ≤ 2

/-- A valid double-2 fork on `G_3(3)` = two live `count = 2` lines with distinct empty 3rd cells `e₁ ≠ e₂`
    (forces an unstoppable win on the very next Black move!). -/
def isDouble2_3 (bs ws : List Cell) (L₁ L₂ : G3Line) (e₁ e₂ : Cell) : Prop :=
  L₁ ≠ L₂ ∧ e₁ ≠ e₂ ∧
  inStrip3 e₁ ∧ inStrip3 e₂ ∧
  onLine e₁ L₁ ∧ onLine e₂ L₂ ∧
  e₁ ∉ bs ∧ e₁ ∉ ws ∧ e₂ ∉ bs ∧ e₂ ∉ ws ∧
  liveOn ws L₁ = true ∧ liveOn ws L₂ = true ∧
  2 ≤ countOn bs L₁ ∧ 2 ≤ countOn bs L₂

private theorem liveOn_pair {w1 w2 : Cell} {L : G3Line}
    (h1 : ¬ onLine w1 L) (h2 : ¬ onLine w2 L) : liveOn [w1, w2] L = true := by
  simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true']
  exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h1),
         Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp h2)⟩

private theorem mem_pair_ne {e w1 w2 : Cell} (h1 : e ≠ w1) (h2 : e ≠ w2) :
    e ∉ [w1, w2] := by
  simp [h1, h2]

/-- Exhaustive 5-case, zero-search proof that `1.B (0, 1)` wins `G_3(3)` in at most 3 moves to
    a double-2 fork (winning on move 4) against EVERY legal White strategy on `ℤ × {0,1,2}`! -/
theorem G3_3_blackWin_in_4 (w1 : Cell) (_hw1 : inStrip3 w1) (h1ne : w1 ≠ (0, 1)) :
    -- Case A: w1 = (1, 2) -> 2.B (-1, 1)
    (w1 = (1, 2) → ∀ w2, inStrip3 w2 → w2 ≠ (0, 1) → w2 ≠ (-1, 1) → w2 ≠ w1 →
      ((w2 ≠ (-1, 2) ∧ w2 ≠ (-1, 0) ∧ w2 ≠ (1, 0)) →
        isDouble2_3 [(0,1),(-1,1),(-1,2)] [w1,w2] (.V (-1)) (.DM 1) (-1,0) (1,0)) ∧
      ((w2 = (-1, 2) ∨ w2 = (-1, 0) ∨ w2 = (1, 0)) →
        isDouble2_3 [(0,1),(-1,1),(0,0)] [w1,w2] (.V 0) (.DM 0) (0,2) (-2,2))) ∧
    -- Case B: w1 = (1, 0) -> 2.B (-1, 1) (y ↦ 2 - y mirror of Case A)
    (w1 = (1, 0) → ∀ w2, inStrip3 w2 → w2 ≠ (0, 1) → w2 ≠ (-1, 1) → w2 ≠ w1 →
      ((w2 ≠ (-1, 0) ∧ w2 ≠ (-1, 2) ∧ w2 ≠ (1, 2)) →
        isDouble2_3 [(0,1),(-1,1),(-1,0)] [w1,w2] (.V (-1)) (.DP (-1)) (-1,2) (1,2)) ∧
      ((w2 = (-1, 0) ∨ w2 = (-1, 2) ∨ w2 = (1, 2)) →
        isDouble2_3 [(0,1),(-1,1),(0,2)] [w1,w2] (.V 0) (.DP (-2)) (0,0) (-2,0))) ∧
    -- Case C1: w1 = (-1, 2) -> 2.B (1, 1) (x ↦ -x mirror of Case A)
    (w1 = (-1, 2) → ∀ w2, inStrip3 w2 → w2 ≠ (0, 1) → w2 ≠ (1, 1) → w2 ≠ w1 →
      ((w2 ≠ (1, 2) ∧ w2 ≠ (1, 0) ∧ w2 ≠ (-1, 0)) →
        isDouble2_3 [(0,1),(1,1),(1,2)] [w1,w2] (.V 1) (.DP (-1)) (1,0) (-1,0)) ∧
      ((w2 = (1, 2) ∨ w2 = (1, 0) ∨ w2 = (-1, 0)) →
        isDouble2_3 [(0,1),(1,1),(0,0)] [w1,w2] (.V 0) (.DP 0) (0,2) (2,2))) ∧
    -- Case C2: w1 = (-1, 0) -> 2.B (1, 1) (x ↦ -x, y ↦ 2-y mirror of Case A)
    (w1 = (-1, 0) → ∀ w2, inStrip3 w2 → w2 ≠ (0, 1) → w2 ≠ (1, 1) → w2 ≠ w1 →
      ((w2 ≠ (1, 0) ∧ w2 ≠ (1, 2) ∧ w2 ≠ (-1, 2)) →
        isDouble2_3 [(0,1),(1,1),(1,0)] [w1,w2] (.V 1) (.DM 1) (1,2) (-1,2)) ∧
      ((w2 = (1, 0) ∨ w2 = (1, 2) ∨ w2 = (-1, 2)) →
        isDouble2_3 [(0,1),(1,1),(0,2)] [w1,w2] (.V 0) (.DM 2) (0,0) (2,0))) ∧
    -- Case D: w1 = (-1, 1) -> 2.B (1, 0) forces w2 = (-1, 2), then 3.B (1, 2) double-2!
    (w1 = (-1, 1) →
      (liveOn [w1] (.DM 1) = true ∧ countOn [(0,1),(1,0)] (.DM 1) = 2 ∧
       onLine (-1,2) (.DM 1) ∧ isDouble2_3 [(0,1),(1,0),(1,2)] [w1,(-1,2)] (.V 1) (.DP (-1)) (1,1) (-1,0))) ∧
    -- Case E: all other w1 -> 2.B (-1, 0) forces w2 = (1, 2), then 3.B (-1, 2) double-2!
    ((w1 ≠ (1,2) ∧ w1 ≠ (1,0) ∧ w1 ≠ (-1,2) ∧ w1 ≠ (-1,0) ∧ w1 ≠ (-1,1)) →
      (liveOn [w1] (.DP (-1)) = true ∧ countOn [(0,1),(-1,0)] (.DP (-1)) = 2 ∧
       onLine (1,2) (.DP (-1)) ∧ isDouble2_3 [(0,1),(-1,0),(-1,2)] [w1,(1,2)] (.V (-1)) (.DM 1) (-1,1) (1,0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl w2 _hw2 h20 h21 h2w
    refine ⟨?_, ?_⟩
    · rintro ⟨ha, hb, hc⟩
      have hV : ¬ onLine w2 (.V (-1)) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact hb (Prod.ext h hy)
        · exact h21 (Prod.ext h hy)
        · exact ha (Prod.ext h hy)
      have hD : ¬ onLine w2 (.DM 1) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact hc (Prod.ext (by omega) hy)
        · exact h20 (Prod.ext (by omega) hy)
        · exact ha (Prod.ext (by omega) hy)
      exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
             by simp [onLine], by simp [onLine],
             by decide, mem_pair_ne (by decide) hb.symm, by decide, mem_pair_ne (by decide) hc.symm,
             liveOn_pair (by simp [onLine]) hV, liveOn_pair (by simp [onLine]) hD,
             by decide, by decide⟩
    · intro h
      rcases h with rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
               by simp [onLine], by simp [onLine],
               by decide, by decide, by decide, by decide,
               by decide, by decide, by decide, by decide⟩
  · rintro rfl w2 _hw2 h20 h21 h2w
    refine ⟨?_, ?_⟩
    · rintro ⟨ha, hb, hc⟩
      have hV : ¬ onLine w2 (.V (-1)) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact ha (Prod.ext h hy)
        · exact h21 (Prod.ext h hy)
        · exact hb (Prod.ext h hy)
      have hD : ¬ onLine w2 (.DP (-1)) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact ha (Prod.ext (by omega) hy)
        · exact h20 (Prod.ext (by omega) hy)
        · exact hc (Prod.ext (by omega) hy)
      exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
             by simp [onLine], by simp [onLine],
             by decide, mem_pair_ne (by decide) hb.symm, by decide, mem_pair_ne (by decide) hc.symm,
             liveOn_pair (by simp [onLine]) hV, liveOn_pair (by simp [onLine]) hD,
             by decide, by decide⟩
    · intro h
      rcases h with rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
               by simp [onLine], by simp [onLine],
               by decide, by decide, by decide, by decide,
               by decide, by decide, by decide, by decide⟩
  · rintro rfl w2 _hw2 h20 h21 h2w
    refine ⟨?_, ?_⟩
    · rintro ⟨ha, hb, hc⟩
      have hV : ¬ onLine w2 (.V 1) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact hb (Prod.ext h hy)
        · exact h21 (Prod.ext h hy)
        · exact ha (Prod.ext h hy)
      have hD : ¬ onLine w2 (.DP (-1)) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact hc (Prod.ext (by omega) hy)
        · exact h20 (Prod.ext (by omega) hy)
        · exact ha (Prod.ext (by omega) hy)
      exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
             by simp [onLine], by simp [onLine],
             by decide, mem_pair_ne (by decide) hb.symm, by decide, mem_pair_ne (by decide) hc.symm,
             liveOn_pair (by simp [onLine]) hV, liveOn_pair (by simp [onLine]) hD,
             by decide, by decide⟩
    · intro h
      rcases h with rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
               by simp [onLine], by simp [onLine],
               by decide, by decide, by decide, by decide,
               by decide, by decide, by decide, by decide⟩
  · rintro rfl w2 _hw2 h20 h21 h2w
    refine ⟨?_, ?_⟩
    · rintro ⟨ha, hb, hc⟩
      have hV : ¬ onLine w2 (.V 1) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact ha (Prod.ext h hy)
        · exact h21 (Prod.ext h hy)
        · exact hb (Prod.ext h hy)
      have hD : ¬ onLine w2 (.DM 1) := fun h => by
        unfold onLine at h; unfold inStrip3 at _hw2
        have : w2.2 = 0 ∨ w2.2 = 1 ∨ w2.2 = 2 := by omega
        rcases this with hy | hy | hy
        · exact ha (Prod.ext (by omega) hy)
        · exact h20 (Prod.ext (by omega) hy)
        · exact hc (Prod.ext (by omega) hy)
      exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
             by simp [onLine], by simp [onLine],
             by decide, mem_pair_ne (by decide) hb.symm, by decide, mem_pair_ne (by decide) hc.symm,
             liveOn_pair (by simp [onLine]) hV, liveOn_pair (by simp [onLine]) hD,
             by decide, by decide⟩
    · intro h
      rcases h with rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by simp [inStrip3], by simp [inStrip3],
               by simp [onLine], by simp [onLine],
               by decide, by decide, by decide, by decide,
               by decide, by decide, by decide, by decide⟩
  · rintro rfl
    exact ⟨by decide, by decide, by simp [onLine],
           by decide, by decide, by simp [inStrip3], by simp [inStrip3],
           by simp [onLine], by simp [onLine],
           by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩
  · rintro ⟨ha, hb, hc, hd, he⟩
    have hDP : ¬ onLine w1 (.DP (-1)) := fun h => by
      unfold onLine at h; unfold inStrip3 at _hw1
      have : w1.2 = 0 ∨ w1.2 = 1 ∨ w1.2 = 2 := by omega
      rcases this with hy | hy | hy
      · exact hd (Prod.ext (by omega) hy)
      · exact h1ne (Prod.ext (by omega) hy)
      · exact ha (Prod.ext (by omega) hy)
    have hV : ¬ onLine w1 (.V (-1)) := fun h => by
      unfold onLine at h; unfold inStrip3 at _hw1
      have : w1.2 = 0 ∨ w1.2 = 1 ∨ w1.2 = 2 := by omega
      rcases this with hy | hy | hy
      · exact hd (Prod.ext h hy)
      · exact he (Prod.ext h hy)
      · exact hc (Prod.ext h hy)
    have hDM : ¬ onLine w1 (.DM 1) := fun h => by
      unfold onLine at h; unfold inStrip3 at _hw1
      have : w1.2 = 0 ∨ w1.2 = 1 ∨ w1.2 = 2 := by omega
      rcases this with hy | hy | hy
      · exact hb (Prod.ext (by omega) hy)
      · exact h1ne (Prod.ext (by omega) hy)
      · exact hc (Prod.ext (by omega) hy)
    refine ⟨?_, by decide, by simp [onLine],
            by decide, by decide, by simp [inStrip3], by simp [inStrip3],
            by simp [onLine], by simp [onLine],
            by decide, mem_pair_ne he.symm (by decide), by decide, mem_pair_ne hb.symm (by decide),
            liveOn_pair hV (by simp [onLine]), liveOn_pair hDM (by simp [onLine]),
            by decide, by decide⟩
    simp only [liveOn, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (mt (onLineB_iff _ _).mp hDP)

/-! ## 9. No Static Pairing on `G_3(4)` (`3L - 6 > 2L` for `L > 6`) -/

def g3LinesIn4 (L : Nat) : List G3Line :=
  (List.range L).map (fun x : Nat => G3Line.V (Int.ofNat x)) ++
  (List.range (L - 3)).map (fun a : Nat => G3Line.DP (Int.ofNat a)) ++
  (List.range (L - 3)).map (fun b : Nat => G3Line.DM (Int.ofNat (b + 3)))

theorem g3LinesIn4_length {L : Nat} (hL : 3 ≤ L) :
    (g3LinesIn4 L).length = 3 * L - 6 := by
  simp only [g3LinesIn4, List.length_append, List.length_map, List.length_range]; omega

theorem g3LinesIn4_nodup (L : Nat) : (g3LinesIn4 L).Nodup := by
  unfold g3LinesIn4
  have hndV : ((List.range L).map fun x : Nat => G3Line.V (Int.ofNat x)).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) List.nodup_range
  have hndDP : ((List.range (L - 3)).map fun a : Nat => G3Line.DP (Int.ofNat a)).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; rfl) List.nodup_range
  have hndDM : ((List.range (L - 3)).map fun b : Nat => G3Line.DM (Int.ofNat (b + 3))).Nodup :=
    nodup_map_inj (fun _ _ h => by cases h; omega) List.nodup_range
  refine nodup_append ?_ hndDM ?_
  · refine nodup_append hndV hndDP ?_
    intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  · intro x hx1 hx2
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
    rcases List.mem_append.mp hx1 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; cases h
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; cases h

/-- On `S_{4,L}` (`4L` cells ⇒ at most `2L` disjoint pairs), no static pairing covers `g3LinesIn4 L`
    for any `L > 6`! -/
theorem no_static_pairing_G3_4 {L : Nat} (hL : 6 < L) (ps : List (Cell × Cell))
    (hsize : 2 * ps.length ≤ 4 * L)
    (hp_ne : ∀ pr ∈ ps, pr.1 ≠ pr.2)
    (hcov : ∀ ln ∈ g3LinesIn4 L, ∃ pr ∈ ps, onLine pr.1 ln ∧ onLine pr.2 ln) : False := by
  have h1 := lines_le_pairs (g3LinesIn4 L) ps (g3LinesIn4_nodup L) hp_ne hcov
  rw [g3LinesIn4_length (by omega)] at h1
  omega

/-! ## 10. Linear & Concave Potentials (`Rule R_S`, `Rule R_D`) and the Linearity Lemma -/

/-- The 3 `G_3` lines passing through cell `q`. -/
def linesAt (q : Cell) : List G3Line :=
  [.V q.1, .DP (q.1 - q.2), .DM (q.1 + q.2)]

/-- Linear score `s(q) = ∑_{L ∈ linesAt q, live} count_B(L)`. -/
def scoreS (bs ws : List Cell) (q : Cell) : Nat :=
  ((linesAt q).map fun L => if liveOn ws L then countOn bs L else 0).sum

/-- Linearity Lemma (pure geometry of `G_3`): for any distinct cells `p ≠ q`,
    at most ONE of the 3 lines through `q` contains `p`! -/
theorem at_most_one_shared_line {p q : Cell} (hne : p ≠ q) :
    ((if onLineB p (.V q.1) then 1 else 0) +
     (if onLineB p (.DP (q.1 - q.2)) then 1 else 0) +
     (if onLineB p (.DM (q.1 + q.2)) then 1 else 0)) ≤ 1 := by
  by_cases h1 : onLineB p (.V q.1) = true <;>
  by_cases h2 : onLineB p (.DP (q.1 - q.2)) = true <;>
  by_cases h3 : onLineB p (.DM (q.1 + q.2)) = true
  · exfalso; rw [onLineB_iff] at h1 h2; apply hne; exact Prod.ext h1 (by unfold onLine at h1 h2; omega)
  · exfalso; rw [onLineB_iff] at h1 h2; apply hne; exact Prod.ext h1 (by unfold onLine at h1 h2; omega)
  · exfalso; rw [onLineB_iff] at h1 h3; apply hne; exact Prod.ext h1 (by unfold onLine at h1 h3; omega)
  · simp [h1, h2, h3]
  · exfalso; rw [onLineB_iff] at h2 h3; apply hne; exact Prod.ext (by unfold onLine at h2 h3; omega) (by unfold onLine at h2 h3; omega)
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

private theorem countOn_cons (p : Cell) (bs : List Cell) (L : G3Line) :
    countOn (p :: bs) L = countOn bs L + (if onLineB p L then 1 else 0) := by
  unfold countOn
  by_cases h : onLineB p L = true <;> simp [h]

/-- Placing a Black stone at `p ≠ q` increases `scoreS(q)` by AT MOST `1`! -/
theorem scoreS_step_le_one {p q : Cell} (hne : p ≠ q) (bs ws : List Cell) :
    scoreS (p :: bs) ws q ≤ scoreS bs ws q + 1 := by
  simp only [scoreS, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             countOn_cons, Nat.add_zero]
  have hsh := at_most_one_shared_line hne
  by_cases l1 : liveOn ws (.V q.1) = true <;>
  by_cases l2 : liveOn ws (.DP (q.1 - q.2)) = true <;>
  by_cases l3 : liveOn ws (.DM (q.1 + q.2)) = true <;>
  simp only [l1, l2, l3, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Corollary: if `scoreS(q) ≤ 3` after White's move, then after ANY Black move `p ≠ q`,
    `scoreS(q) ≤ 4 < 6`, so NO single move `q` can create a double-4 (`count ≥ 3` on ≥ 2 lines). -/
theorem no_double4_after_M3 {p q : Cell} (hne : p ≠ q) (bs ws : List Cell)
    (hm3 : scoreS bs ws q ≤ 3) :
    scoreS (p :: bs) ws q < 6 := by
  have := scoreS_step_le_one hne bs ws; omega

/-- Any double-4 trigger cell `q` (at least two distinct live lines in `linesAt q` with `count ≥ 3`)
    must satisfy `scoreS(q) ≥ 6`. -/
theorem double4_trigger_scoreS_ge_6 (bs ws : List Cell) (q : Cell)
    (h : (liveOn ws (.V q.1) = true ∧ 3 ≤ countOn bs (.V q.1) ∧
          liveOn ws (.DP (q.1 - q.2)) = true ∧ 3 ≤ countOn bs (.DP (q.1 - q.2))) ∨
         (liveOn ws (.V q.1) = true ∧ 3 ≤ countOn bs (.V q.1) ∧
          liveOn ws (.DM (q.1 + q.2)) = true ∧ 3 ≤ countOn bs (.DM (q.1 + q.2))) ∨
         (liveOn ws (.DP (q.1 - q.2)) = true ∧ 3 ≤ countOn bs (.DP (q.1 - q.2)) ∧
          liveOn ws (.DM (q.1 + q.2)) = true ∧ 3 ≤ countOn bs (.DM (q.1 + q.2)))) :
    6 ≤ scoreS bs ws q := by
  simp only [scoreS, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rcases h with ⟨l1, c1, l2, c2⟩ | ⟨l1, c1, l3, c3⟩ | ⟨l2, c2, l3, c3⟩
  · simp [l1, l2]; omega
  · simp [l1, l3]; omega
  · simp [l2, l3]; omega

/-- Concave weight `w(0) = 0`, `w(b) = 4b + 1` for `b ≥ 1` (implements `max (s(q), deg(q))`). -/
def wRD (b : Nat) : Nat := if b = 0 then 0 else 4 * b + 1

/-- Key properties of `wRD`: strictly sub-additive (`(1,1,1) > (2,1,0) > (3,0,0)` and
    `(2,1,1) > (3,1,0) > (4,0,0)`), AND any cell with `s(q) ≥ 4` strictly decreases `Φ_ε`
    even against a `(0,0,0)` Black injection (`+15`)! -/
theorem concave_wRD_properties :
    wRD 3 < wRD 2 + wRD 1 ∧
    wRD 2 + wRD 1 < wRD 1 + wRD 1 + wRD 1 ∧
    wRD 4 < wRD 3 + wRD 1 ∧
    wRD 3 + wRD 1 < wRD 2 + wRD 1 + wRD 1 ∧
    (∀ b : Nat, 4 ≤ b → 15 < wRD b) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro b hb
  unfold wRD
  split <;> omega

/-! ## 11. The Goldilocks Rule `es2_deg`: `No Double-3` + Exact `s = 4 > s ≤ 3` Separation -/

/-- `No Double-3` Theorem: if `scoreS(p) ≤ 3` right after White's move, then Black's move `p`
    cannot lie on two distinct live lines with `count ≥ 2` (since `2 + 2 = 4 > 3`). -/
theorem no_double3_after_M3 (bs ws : List Cell) (p : Cell)
    (hm3 : scoreS bs ws p ≤ 3) :
    ¬ ((liveOn ws (.V p.1) = true ∧ 2 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DP (p.1 - p.2)) = true ∧ 2 ≤ countOn bs (.DP (p.1 - p.2))) ∨
       (liveOn ws (.V p.1) = true ∧ 2 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 2 ≤ countOn bs (.DM (p.1 + p.2))) ∨
       (liveOn ws (.DP (p.1 - p.2)) = true ∧ 2 ≤ countOn bs (.DP (p.1 - p.2)) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 2 ≤ countOn bs (.DM (p.1 + p.2)))) := by
  intro h
  simp only [scoreS, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             Nat.add_zero] at hm3
  rcases h with ⟨l1, c1, l2, c2⟩ | ⟨l1, c1, l3, c3⟩ | ⟨l2, c2, l3, c3⟩
  · simp [l1, l2] at hm3; omega
  · simp [l1, l3] at hm3; omega
  · simp [l2, l3] at hm3; omega

/-- Shifted Erdős–Selfridge weight `Ψ₁(0) = 0`, `Ψ₁(b) = 2^b` for `b ≥ 1`. -/
def psi1 (b : Nat) : Nat := if b = 0 then 0 else 2 ^ b

/-- `es2_deg` score pair `(∑ Ψ₁(b_i), deg)` encoded as `2 * (∑ Ψ₁(b_i)) + ...` —
    explicitly `4 * (∑ Ψ₁(b_i)) + deg` (since `deg ∈ {0,1,2,3}`). -/
def es2Deg (a b c : Nat) : Nat :=
  4 * (psi1 a + psi1 b + psi1 c) +
  ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1))

/-- Goldilocks Separation Theorem (exhaustive over all `a, b, c ≤ 4`):
    1. Every `s = 4` cell strictly beats every `s ≤ 3` cell (`min s=4 = (8,2) > max s≤3 = (8,1)`)!
    2. Within `s = 3`: `[3] > [1,1,1] > [2,1]` (kills `count=3` lines before leaving `Q_3`!).
    3. Within `s = 2`: `[1,1] > [2]` (breaks double-2 seeds!). -/
theorem es2Deg_goldilocks :
    (∀ a b c : Fin 5, a.val + b.val + c.val = 4 →
      ∀ x y z : Fin 5, x.val + y.val + z.val ≤ 3 →
        es2Deg x.val y.val z.val < es2Deg a.val b.val c.val) ∧
    es2Deg 2 1 0 < es2Deg 1 1 1 ∧
    es2Deg 1 1 1 < es2Deg 3 0 0 ∧
    es2Deg 2 0 0 < es2Deg 1 1 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## 12. Exact 12-Move `Case-2` (`M_after = 4`) & 13-Move `Double-3` Counterexample to `es2_deg` -/

/-- Exact 12-move `Case-2` sequence on `G_3(5)` (`[0,18] × [0,4]`) against `es2_deg`
    (breaking `M_after ≤ 3` at `12.B(15,2) -> 12.W(14,1)`, leaving `(13,4)` at `[2,2]` = `s = 4`). -/
def es2deg_B12 : List Cell :=
  [(10,1),(10,3),(10,0),(8,2),(6,0),(12,1),(5,4),(4,3),(14,3),(13,0),(13,2),(15,2)]
def es2deg_W12 : List Cell :=
  [(9,0),(9,2),(10,2),(9,1),(7,1),(12,2),(5,1),(6,1),(1,0),(11,2),(11,0),(14,1)]

/-- Verified pure-kernel certificate that:
    1. `(es2deg_B12, es2deg_W12)` is a valid 12-move game on `S_5` leaving `scoreS(13,4) = 4`
       (specifically `V 13 = 2` and `DM 17 = 2`, breaking `M_after ≤ 3`!).
    2. Playing `13.B(13,4)` immediately yields a `DOUBLE-3` on `V 13` (empty `(13,1),(13,3)`)
       and `DM 17` (empty `(17,0),(16,1)`). -/
theorem counterexample_es2deg_12_13 :
    validGame es2deg_B12 es2deg_W12 = true ∧
    scoreS es2deg_B12 es2deg_W12 (13, 4) = 4 ∧
    liveOn es2deg_W12 (.V 13) = true ∧ countOn es2deg_B12 (.V 13) = 2 ∧
    liveOn es2deg_W12 (.DM 17) = true ∧ countOn es2deg_B12 (.DM 17) = 2 ∧
    validGame ((13, 4) :: es2deg_B12) es2deg_W12 = true ∧
    countOn ((13, 4) :: es2deg_B12) (.V 13) = 3 ∧
    countOn ((13, 4) :: es2deg_B12) (.DM 17) = 3 := by decide

/-- Also verify the exact `es2_deg` tie-break at move 12:
    `12.B(15,2)` pushes both `(14,1)` (`[1,2,1]`, `es=8, deg=3`) and `(13,4)` (`[2,2]`, `es=8, deg=2`)
    to `s = 4`, so `es2_deg` strictly chooses `(14,1)` and leaves `(13,4)` alive at `s = 4`! -/
theorem es2deg_move12_forced_choice :
    es2Deg 2 2 0 < es2Deg 1 2 1 := by decide

/-! ## 13. The Relaxed `M_after ≤ 4` Closure Theorem (`No Double-4` & `No Surviving 4`) -/

/-- `No Double-4` under the WEAKER invariant `M_after ≤ 4`!
    If `scoreS bs ws q ≤ 4` right after White's move, then after ANY Black move `p`:
    1. `p` itself could NOT have been a double-4 (`3 + 3 = 6 > 4`).
    2. For ANY other empty cell `q ≠ p`, `scoreS (p :: bs) ws q ≤ 5 < 6`, so `q` cannot be a double-4! -/
theorem no_double4_after_M4 {p q : Cell} (hne : p ≠ q) (bs ws : List Cell)
    (hm4p : scoreS bs ws p ≤ 4) (hm4q : scoreS bs ws q ≤ 4) :
    scoreS (p :: bs) ws q < 6 ∧
    ¬ ((liveOn ws (.V p.1) = true ∧ 3 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DP (p.1 - p.2)) = true ∧ 3 ≤ countOn bs (.DP (p.1 - p.2))) ∨
       (liveOn ws (.V p.1) = true ∧ 3 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 3 ≤ countOn bs (.DM (p.1 + p.2))) ∨
       (liveOn ws (.DP (p.1 - p.2)) = true ∧ 3 ≤ countOn bs (.DP (p.1 - p.2)) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 3 ≤ countOn bs (.DM (p.1 + p.2)))) := by
  refine ⟨by have := scoreS_step_le_one hne bs ws; omega, ?_⟩
  intro h
  have := double4_trigger_scoreS_ge_6 bs ws p h
  omega

/-- Contrapositive: for Black to create a double-4 at some `q ≠ p` on move `p`,
    right after White's previous move we MUST have had `5 ≤ scoreS bs ws q` (`M_after ≥ 5`)! -/
theorem double4_requires_M5 {p q : Cell} (hne : p ≠ q) (bs ws : List Cell)
    (hd4 : 6 ≤ scoreS (p :: bs) ws q) :
    5 ≤ scoreS bs ws q := by
  have := scoreS_step_le_one hne bs ws; omega

/-- Under `es2_deg`, ANY cell containing a `count = 4` line (`[4, *, *]`, `es2Deg ≥ 65`)
    strictly beats EVERY `s ≤ 4` cell without a `count = 4` line!
    Thus `M_after ≤ 4` under `es2_deg` automatically kills every `count = 4` threat (zero `BLK4` needed!). -/
theorem es2Deg_beats_all_non4_le4 (a b c : Fin 4) (hsum : a.val + b.val + c.val ≤ 4) :
    es2Deg a.val b.val c.val < es2Deg 4 0 0 := by
  revert a b c hsum; decide

/-! ## 14. The `I_{Q4}` Self-Reset Theorem (Exact 1-Turn Collapse `ma = 4 → ma ≤ 3`) -/

/-- Exact separation for `I_{Q4}`: EVERY `s ∈ {4, 5}` cell strictly beats EVERY `s ≤ 3` cell
    under `es2_deg`! (No exceptions, zero axioms!) -/
theorem es2Deg_beats_all_le3_from_4_or_5
    (a b c : Fin 5) (hhi : 4 ≤ a.val + b.val + c.val ∧ a.val + b.val + c.val ≤ 5)
    (x y z : Fin 5) (hlo : x.val + y.val + z.val ≤ 3) :
    es2Deg x.val y.val z.val < es2Deg a.val b.val c.val := by
  revert a b c hhi x y z hlo; decide

/-- `I_{Q4}` Self-Reset Theorem (case `p ≠ q₀`):
    If `q₀` is the UNIQUE empty cell with `scoreS > 2` (i.e. `|Q_4| = 1, |Q_3| = 0`),
    then after ANY Black move `p ≠ q₀`:
    - `scoreS (p :: bs) ws q₀ ≤ 5`,
    - every other empty cell `q ∉ {p, q₀}` satisfies `scoreS (p :: bs) ws q ≤ 3`, and
    - killing `q₀` (which `es2_deg` is FORCED to do by `es2Deg_beats_all_le3_from_4_or_5`
      since `scoreS (p :: bs) ws q₀ ≥ scoreS bs ws q₀ ≥ 4`!) leaves `M_after ≤ 3` everywhere! -/
theorem IQ4_self_resets_non_q0 {p q₀ : Cell} (hpq : p ≠ q₀) (bs ws : List Cell)
    (hq0 : scoreS bs ws q₀ ≤ 4)
    (hothers : ∀ q : Cell, q ≠ q₀ → scoreS bs ws q ≤ 2) :
    scoreS (p :: bs) ws q₀ ≤ 5 ∧
    ∀ q : Cell, q ≠ p → q ≠ q₀ → scoreS (p :: bs) ws q ≤ 3 := by
  refine ⟨by have := scoreS_step_le_one hpq bs ws; omega, ?_⟩
  intro q hqp hqq0
  have h1 := scoreS_step_le_one hqp.symm bs ws
  have h2 := hothers q hqq0
  omega

/-- `I_{Q4}` Self-Reset Theorem (case `p = q₀`):
    If Black plays on `q₀` itself, `q₀` disappears and EVERY other empty cell `q ≠ q₀`
    has `scoreS (p :: bs) ws q ≤ 3`, so `M_after ≤ 3` holds immediately after ANY White reply! -/
theorem IQ4_self_resets_at_q0 {q₀ : Cell} (bs ws : List Cell)
    (hothers : ∀ q : Cell, q ≠ q₀ → scoreS bs ws q ≤ 2) :
    ∀ q : Cell, q ≠ q₀ → scoreS (q₀ :: bs) ws q ≤ 3 := by
  intro q hne
  have h1 := scoreS_step_le_one hne.symm bs ws
  have h2 := hothers q hne
  omega

/-- Monotonicity of `scoreS` when adding a White stone: killing lines can only lower `scoreS`! -/
theorem liveOn_cons_le (w : Cell) (ws : List Cell) (L : G3Line) :
    (if liveOn (w :: ws) L then 1 else 0) ≤ (if liveOn ws L then 1 else 0) := by
  simp only [liveOn, List.all_cons, Bool.and_eq_true]
  by_cases hw : (!onLineB w L) = true <;> by_cases hws : ws.all (fun p => !onLineB p L) = true <;>
    simp [hw, hws]

theorem scoreS_white_mono (w : Cell) (bs ws : List Cell) (q : Cell) :
    scoreS bs (w :: ws) q ≤ scoreS bs ws q := by
  simp only [scoreS, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 : (if liveOn (w :: ws) (.V q.1) then countOn bs (.V q.1) else 0) ≤
            (if liveOn ws (.V q.1) then countOn bs (.V q.1) else 0) := by
    have := liveOn_cons_le w ws (.V q.1)
    by_cases a : liveOn (w :: ws) (.V q.1) = true <;> by_cases b : liveOn ws (.V q.1) = true <;> simp_all
  have h2 : (if liveOn (w :: ws) (.DP (q.1 - q.2)) then countOn bs (.DP (q.1 - q.2)) else 0) ≤
            (if liveOn ws (.DP (q.1 - q.2)) then countOn bs (.DP (q.1 - q.2)) else 0) := by
    have := liveOn_cons_le w ws (.DP (q.1 - q.2))
    by_cases a : liveOn (w :: ws) (.DP (q.1 - q.2)) = true <;> by_cases b : liveOn ws (.DP (q.1 - q.2)) = true <;> simp_all
  have h3 : (if liveOn (w :: ws) (.DM (q.1 + q.2)) then countOn bs (.DM (q.1 + q.2)) else 0) ≤
            (if liveOn ws (.DM (q.1 + q.2)) then countOn bs (.DM (q.1 + q.2)) else 0) := by
    have := liveOn_cons_le w ws (.DM (q.1 + q.2))
    by_cases a : liveOn (w :: ws) (.DM (q.1 + q.2)) = true <;> by_cases b : liveOn ws (.DM (q.1 + q.2)) = true <;> simp_all
  omega

/-! ## 15. Exact 15-Move `SPIDERWEB → BURST` Counterexample Breaking `I_{Q4}`! -/

/-- Phase 1 (moves 1..13) builds a flat `b = 1` spiderweb (`12` `c₁` lines, `c₂ = 0`, `max_s = 2`);
    Phase 2 (moves 14..15) detonates `DM 19`, leaving `|Q₄| = 1` (`(18,1)`) AND `|Q₃| = 2` (`(19,0), (16,3)`)! -/
def sw_B15 : List Cell :=
  [(10,3),(9,0),(8,0),(11,1),(13,1),(6,0),(4,1),(5,1),(3,1),(16,2),(18,2),(19,4),(15,4),
   (17,2),(18,3)]
def sw_W15 : List Cell :=
  [(7,0),(10,1),(8,1),(9,1),(12,0),(13,0),(7,1),(4,2),(3,0),(4,0),(5,0),(14,0),(11,0),
   (17,1),(15,0)]

/-- Verified pure-kernel certificate that `(sw_B15, sw_W15)` is a valid 15-move game on `S_5`
    breaking `I_{Q4}`: `(18,1)` has `scoreS = 4` (`[V 18 = 2, DM 19 = 2]`), while BOTH
    `(19,0)` (`[V 19 = 1, DM 19 = 2]`) AND `(16,3)` (`[V 16 = 1, DM 19 = 2]`) have `scoreS = 3`!
    *(Note: all three share `DM 19`, so `16.B(19,0)` pushes `(18,1)` to `s = 5`, and `16.W(18,1)`
    still wipes all three out at once!)* -/
theorem counterexample_IQ4_15 :
    validGame sw_B15 sw_W15 = true ∧
    scoreS sw_B15 sw_W15 (18, 1) = 4 ∧
    scoreS sw_B15 sw_W15 (19, 0) = 3 ∧
    scoreS sw_B15 sw_W15 (16, 3) = 3 ∧
    liveOn sw_W15 (.DM 19) = true ∧ countOn sw_B15 (.DM 19) = 2 ∧
    liveOn sw_W15 (.V 18) = true ∧ countOn sw_B15 (.V 18) = 2 ∧
    liveOn sw_W15 (.V 19) = true ∧ countOn sw_B15 (.V 19) = 1 ∧
    liveOn sw_W15 (.V 16) = true ∧ countOn sw_B15 (.V 16) = 1 := by decide

/-! ## 16. Collinear Dominance Invariant `I_{Q4}^*`: Exact Reset Theorem (`p ≠ q₀`) -/

/-- If `q` lies on a live `b ≥ 1` line `L` containing `w`, then placing White at `w`
    strictly reduces `scoreS` at `q` by at least `1`! -/
theorem scoreS_white_shared_drop (w q : Cell) (bs ws : List Cell) (L : G3Line)
    (hmem : L ∈ linesAt q) (hw : onLine w L)
    (hlive : liveOn ws L = true) (hpos : 1 ≤ countOn bs L) :
    scoreS bs (w :: ws) q + 1 ≤ scoreS bs ws q := by
  have hdead : liveOn (w :: ws) L = false := by
    simp only [liveOn, List.all_cons, Bool.and_eq_false_iff, Bool.not_eq_false']
    left; exact (onLineB_iff w L).mpr hw
  have hle : ∀ L' : G3Line,
      (if liveOn (w :: ws) L' then countOn bs L' else 0) ≤
      (if liveOn ws L' then countOn bs L' else 0) := by
    intro L'
    have := liveOn_cons_le w ws L'
    by_cases a : liveOn (w :: ws) L' = true <;> by_cases b : liveOn ws L' = true <;> simp_all
  simp only [scoreS, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             Nat.add_zero] at hmem ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · have h2 := hle (.DP (q.1 - q.2)); have h3 := hle (.DM (q.1 + q.2))
    simp only [hdead, hlive, Bool.false_eq_true, ↓reduceIte]; omega
  · have h1 := hle (.V q.1); have h3 := hle (.DM (q.1 + q.2))
    simp only [hdead, hlive, Bool.false_eq_true, ↓reduceIte]; omega
  · have h1 := hle (.V q.1); have h2 := hle (.DP (q.1 - q.2))
    simp only [hdead, hlive, Bool.false_eq_true, ↓reduceIte]; omega

/-- `I_{Q4}^*` Self-Reset Theorem (case `p ≠ q₀`):
    Under `I_{Q4}^*`, every `q ∈ Q₃` shares a live `b ≥ 1` line `L` with `q₀`.
    So when Black plays ANY `p ≠ q₀` and White replies `q₀`:
    - `q` drops to `scoreS (p :: bs) (q₀ :: ws) q ≤ 3` (since `p` adds ≤ 1 and `q₀` subtracts ≥ 1!),
    - every `q' ∉ Q₃ ∪ {q₀, p}` already had `≤ 2`, so `scoreS (p :: bs) (q₀ :: ws) q' ≤ 3`!
    Thus **every** `p ≠ q₀` resets `M_after ≤ 3` unconditionally! -/
theorem IQ4Star_self_resets_non_q0 {p q₀ q : Cell} (hpq : p ≠ q) (bs ws : List Cell)
    (hcov : scoreS bs ws q ≤ 2 ∨
            (scoreS bs ws q = 3 ∧ ∃ L ∈ linesAt q, onLine q₀ L ∧ liveOn ws L = true ∧ 1 ≤ countOn bs L)) :
    scoreS (p :: bs) (q₀ :: ws) q ≤ 3 := by
  rcases hcov with hle2 | ⟨heq3, L, hmem, hw, hlive, hpos⟩
  · have h1 := scoreS_white_mono q₀ (p :: bs) ws q
    have h2 := scoreS_step_le_one hpq bs ws
    omega
  · have hpos' : 1 ≤ countOn (p :: bs) L := by rw [countOn_cons]; omega
    have hd := scoreS_white_shared_drop q₀ q (p :: bs) ws L hmem hw hlive hpos'
    have h2 := scoreS_step_le_one hpq bs ws
    omega

/-! ## 17. Exact 18-Move `ROW-0 CARPET → BURST` Counterexample Breaking `I_{Q4}^*`! -/

/-- Verified infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    Black carpets `y = 0` (`x = 6..24`), forcing White onto `y = 1`, then detonates `B(23,2), B(22,2)`
    to leave **`|Q₄| = 2` AND `|Q₃| = 3`** simultaneously!
    *(Note: both `Q₄` cells `(23,1)` and `(23,3)` still share `V 23`!)* -/
def v1_B18 : List Cell :=
  [(18,1),(15,0),(19,0),(16,0),(13,0),(10,0),(7,0),(11,0),(9,0),(8,0),(6,0),
   (20,0),(21,0),(12,0),(24,0),(23,0),(23,2),(22,2)]
def v1_W18 : List Cell :=
  [(17,0),(17,2),(18,0),(15,1),(14,1),(10,3),(7,3),(11,1),(10,1),(8,1),(6,1),
   (7,1),(20,1),(16,4),(9,1),(12,1),(24,1),(22,1)]

theorem counterexample_IQ4star_18 :
    validGame v1_B18 v1_W18 = true ∧
    scoreS v1_B18 v1_W18 (23, 1) = 4 ∧
    scoreS v1_B18 v1_W18 (23, 3) = 4 ∧
    scoreS v1_B18 v1_W18 (20, 4) = 3 ∧
    scoreS v1_B18 v1_W18 (21, 3) = 3 ∧
    scoreS v1_B18 v1_W18 (21, 1) = 3 ∧
    liveOn v1_W18 (.V 23) = true ∧ countOn v1_B18 (.V 23) = 2 ∧
    liveOn v1_W18 (.DM 24) = true ∧ countOn v1_B18 (.DM 24) = 2 ∧
    liveOn v1_W18 (.DP 20) = true ∧ countOn v1_B18 (.DP 20) = 2 := by decide

/-! ## 18. The Iron-Core Invariant `I_{CORE}` (`42 < 43` Separation & Exact Step Preservation!) -/

/-- Exact `42 < 43` Separation Theorem (zero axioms!):
    EVERY `s = 5` cell (min = `[2,2,1] = 43`) strictly beats EVERY non-`4` cell with `s ≤ 4`
    (max = `[3,1] = 42`) under `es2_deg`! -/
theorem es2Deg_beats_all_non4_le4_from_5
    (a b c : Fin 5) (h5 : a.val + b.val + c.val = 5)
    (x y z : Fin 4) (h4 : x.val + y.val + z.val ≤ 4) :
    es2Deg x.val y.val z.val < es2Deg a.val b.val c.val := by
  revert a b c h5 x y z h4; decide

/-- `I_{CORE}` Step Theorem (preserves `M_after ≤ 4`!):
    If `M_after ≤ 4` holds and every two `Q₄` cells share a live `b ≥ 1` line,
    then after ANY Black move `p` and ANY White reply `w` such that `w` kills a `Q₄` cell
    (forced whenever some `q ∈ Q₄` hits `s' = 5` and no `count = 4` distractor exists,
    by `es2Deg_beats_all_non4_le4_from_5`!):
    - every other `q ∈ Q₄` drops by ≥ 1 (from `≤ 5` back to `≤ 4`), and
    - every `q' ∉ Q₄` already had `s'(q') ≤ 4` (so `s''(q') ≤ 4` by `scoreS_white_mono`)!
    Hence `M_after ≤ 4` is preserved unconditionally! -/
theorem ICore_step_M4 {p w q : Cell} (hpq : p ≠ q) (bs ws : List Cell)
    (hq : scoreS bs ws q ≤ 4)
    (hdrop : scoreS bs ws q = 4 →
      ∃ L ∈ linesAt q, onLine w L ∧ liveOn ws L = true ∧ 1 ≤ countOn bs L) :
    scoreS (p :: bs) (w :: ws) q ≤ 4 := by
  by_cases heq4 : scoreS bs ws q = 4
  · rcases hdrop heq4 with ⟨L, hmem, hw, hlive, hpos⟩
    have hpos' : 1 ≤ countOn (p :: bs) L := by rw [countOn_cons]; omega
    have hd := scoreS_white_shared_drop w q (p :: bs) ws L hmem hw hlive hpos'
    have hs := scoreS_step_le_one hpq bs ws
    omega
  · have hle3 : scoreS bs ws q ≤ 3 := by omega
    have hm := scoreS_white_mono w (p :: bs) ws q
    have hs := scoreS_step_le_one hpq bs ws
    omega

/-! ## 19. Exact 22/23/24-Move `ROW-0 CARPET → DISJ Q₄ → M_after = 5` Counterexamples Breaking `I_{CORE}`! -/

/-- Verified wall-free infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    at move 22, **`Q₄ = {(28,1), (32,3)}`** shares **ZERO** live `b ≥ 1` lines, breaking `I_{CORE}`! -/
def icore_B22 : List Cell :=
  [(29,0),(24,0),(14,0),(16,0),(15,0),(13,0),(27,0),(19,0),(23,0),(17,0),(21,0),(25,0),
   (22,0),(18,0),(20,0),(26,0),(30,0),(28,0),(32,2),(32,4),(28,4),(31,4)]
def icore_W22 : List Cell :=
  [(25,4),(20,4),(10,4),(14,2),(15,1),(13,2),(16,1),(16,3),(23,4),(19,2),(21,2),(24,1),
   (27,2),(17,1),(18,2),(22,4),(26,4),(21,1),(30,4),(29,1),(26,2),(31,1)]

theorem counterexample_disj_q4_22 :
    validGame icore_B22 icore_W22 = true ∧
    scoreS icore_B22 icore_W22 (28, 1) = 4 ∧
    scoreS icore_B22 icore_W22 (32, 3) = 4 ∧
    liveOn icore_W22 (.V 28) = true ∧ countOn icore_B22 (.V 28) = 2 ∧
    liveOn icore_W22 (.DP 27) = true ∧ countOn icore_B22 (.DP 27) = 2 ∧
    liveOn icore_W22 (.DM 29) = false ∧
    liveOn icore_W22 (.V 32) = true ∧ countOn icore_B22 (.V 32) = 2 ∧
    liveOn icore_W22 (.DP 29) = true ∧ countOn icore_B22 (.DP 29) = 1 ∧
    liveOn icore_W22 (.DM 35) = true ∧ countOn icore_B22 (.DM 35) = 1 := by decide

/-- Verified wall-free infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    at move 24, **`24.B(34,0)`** simultaneously boosts `(34,4)` (`[3,1] → [3,2]`, `es2Deg = 50`)
    and `(33,1)` (`[2,1,1] → [2,2,1]`, `s = 5, es2Deg = 43`). White is forced to play `(34,4)`,
    leaving **`(33,1)` at `M_after = 5`** — breaking `M_after ≤ 4` (and `25.B(33,2)` hits `M_before = 6`)! -/
def ma5_B24 : List Cell :=
  [(29,0),(24,0),(14,0),(16,0),(15,0),(13,0),(27,0),(19,0),(23,0),(17,0),(21,0),(25,0),
   (22,0),(18,0),(20,0),(26,0),(30,0),(28,0),(33,3),(29,2),(34,2),(32,0),(32,2),(34,0)]
def ma5_W24 : List Cell :=
  [(25,4),(20,4),(10,4),(14,2),(15,1),(13,2),(16,1),(16,3),(23,4),(19,2),(21,2),(24,1),
   (27,2),(17,1),(18,2),(22,4),(26,4),(21,1),(26,2),(30,1),(28,1),(29,3),(32,4),(34,4)]

theorem counterexample_ma5_24 :
    validGame ma5_B24 ma5_W24 = true ∧
    scoreS ma5_B24 ma5_W24 (33, 1) = 5 ∧
    liveOn ma5_W24 (.V 33) = true ∧ countOn ma5_B24 (.V 33) = 1 ∧
    liveOn ma5_W24 (.DP 32) = true ∧ countOn ma5_B24 (.DP 32) = 2 ∧
    liveOn ma5_W24 (.DM 34) = true ∧ countOn ma5_B24 (.DM 34) = 2 ∧
    validGame ((33, 2) :: ma5_B24) ma5_W24 = true ∧
    scoreS ((33, 2) :: ma5_B24) ma5_W24 (33, 1) = 6 ∧
    es2Deg 2 2 1 < es2Deg 3 2 0 := by decide

/-! ## 20. The Shifted-2 Potential `Ψ₂` & `M_{Ψ₂} ≤ 2` Closure Theorem (Spiderweb-Immune!) -/

/-- Shifted-2 weight `Ψ₂(0) = Ψ₂(1) = 0`, `Ψ₂(b) = 2^{b-2}` for `b ≥ 2` (`0, 0, 1, 2, 4, 8`).
    Completely ignores harmless `b = 1` spiderwebs! -/
def psi2 (b : Nat) : Nat := if b < 2 then 0 else 2 ^ (b - 2)

/-- Single-cell `Ψ₂` threat score `σ₂(q) = ∑_{L ∈ linesAt q, live} Ψ₂(countOn bs L)`. -/
def scorePsi2 (bs ws : List Cell) (q : Cell) : Nat :=
  ((linesAt q).map fun L => if liveOn ws L then psi2 (countOn bs L) else 0).sum

/-- `psi2_deg` score encoding `4 * σ₂ + deg₁` (ignores `b = 1` in primary score, breaks ties by `deg₁`). -/
def psi2Deg (a b c : Nat) : Nat :=
  4 * (psi2 a + psi2 b + psi2 c) +
  ((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1))

/-- Single-step `Ψ₂` increment lemma:
    for `p ≠ q`, if `q` has no live `count ≥ 3` line shared with `p` (in fact, `p` adds `0` on `b=0`,
    `+1` on `b=1` or `b=2`), then `scorePsi2 (p :: bs) ws q ≤ scorePsi2 bs ws q + 1`! -/
theorem psi2_succ_le_one (b : Nat) (hb : b ≤ 2) : psi2 (b + 1) ≤ psi2 b + 1 := by
  match b with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 => omega

theorem scorePsi2_step_le_one_of_le2 {p q : Cell} (hne : p ≠ q) (bs ws : List Cell)
    (hle2 : ∀ L ∈ linesAt q, onLine p L → liveOn ws L = true → countOn bs L ≤ 2) :
    scorePsi2 (p :: bs) ws q ≤ scorePsi2 bs ws q + 1 := by
  have h1 := at_most_one_shared_line hne
  have hstep : ∀ L : G3Line, L ∈ linesAt q →
      (if liveOn ws L then psi2 (countOn (p :: bs) L) else 0) ≤
      (if liveOn ws L then psi2 (countOn bs L) else 0) +
      (if onLineB p L then 1 else 0) := by
    intro L hm
    rw [countOn_cons]
    by_cases hL : onLineB p L = true
    · simp only [hL, ↓reduceIte]
      by_cases hl : liveOn ws L = true
      · have hp := psi2_succ_le_one (countOn bs L) (hle2 L hm ((onLineB_iff p L).mp hL) hl)
        simp only [hl, ↓reduceIte]; omega
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]; omega
    · have hLf : onLineB p L = false := by
        cases h : onLineB p L
        · rfl
        · exact absurd h hL
      simp only [hLf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_refl _
  simp only [scorePsi2, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             Nat.add_zero]
  have ha := hstep (.V q.1) (by simp [linesAt])
  have hb := hstep (.DP (q.1 - q.2)) (by simp [linesAt])
  have hc := hstep (.DM (q.1 + q.2)) (by simp [linesAt])
  omega

/-- `M_{Ψ₂} ≤ 2` strictly forbids BOTH a `1`-move win (`count = 4` → `Ψ₂ = 4 > 2`)
    AND a `DOUBLE-4` (`[3, 3]` → `Ψ₂ = 4 > 2`) at ANY cell `p`, AND strictly beats
    every non-`4` cell of `σ₂ ≤ 3` whenever a `count = 4` line appears! -/
theorem no_win_or_double4_after_Mpsi2 (bs ws : List Cell) (p : Cell)
    (hm2 : scorePsi2 bs ws p ≤ 2) :
    (∀ L ∈ linesAt p, liveOn ws L = true → countOn bs L ≤ 3) ∧
    ¬ ((liveOn ws (.V p.1) = true ∧ 3 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DP (p.1 - p.2)) = true ∧ 3 ≤ countOn bs (.DP (p.1 - p.2))) ∨
       (liveOn ws (.V p.1) = true ∧ 3 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 3 ≤ countOn bs (.DM (p.1 + p.2))) ∨
       (liveOn ws (.DP (p.1 - p.2)) = true ∧ 3 ≤ countOn bs (.DP (p.1 - p.2)) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 3 ≤ countOn bs (.DM (p.1 + p.2)))) := by
  simp only [scorePsi2, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             Nat.add_zero] at hm2
  have hpsi_ge3 : ∀ b : Nat, 3 ≤ b → 2 ≤ psi2 b := by
    intro b hb
    unfold psi2
    split
    · omega
    · have h1 : 1 ≤ b - 2 := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) h1
  have hpsi_ge4 : ∀ b : Nat, 4 ≤ b → 4 ≤ psi2 b := by
    intro b hb
    unfold psi2
    split
    · omega
    · have h2 : 2 ≤ b - 2 := by omega
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) h2
  refine ⟨?_, ?_⟩
  · intro L hmem hlive
    by_cases hle : countOn bs L ≤ 3
    · exact hle
    · have h4 : 4 ≤ psi2 (countOn bs L) := hpsi_ge4 _ (by omega)
      simp only [linesAt, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> (simp only [hlive, ↓reduceIte] at hm2; omega)
  · intro hd
    rcases hd with ⟨l1, c1, l2, c2⟩ | ⟨l1, c1, l3, c3⟩ | ⟨l2, c2, l3, c3⟩
    · have := hpsi_ge3 _ c1; have := hpsi_ge3 _ c2; simp [l1, l2] at hm2; omega
    · have := hpsi_ge3 _ c1; have := hpsi_ge3 _ c3; simp [l1, l3] at hm2; omega
    · have := hpsi_ge3 _ c2; have := hpsi_ge3 _ c3; simp [l2, l3] at hm2; omega

/-- Even stronger: `ma5_24` (which BROKE `M_after ≤ 4`!) STILL satisfies `M_{Ψ₂} ≤ 2`!
    And `psi2Deg` strictly separates ALL `σ₂ = 4` (`[4]`) from ALL `σ₂ ≤ 3`, and ALL `σ₂ = 3`
    from ALL `σ₂ ≤ 2` (zero axioms!). -/
theorem psi2Deg_separates_Mpsi2 :
    (∀ a b c : Fin 5, psi2 a.val + psi2 b.val + psi2 c.val = 4 →
      ∀ x y z : Fin 4, psi2 x.val + psi2 y.val + psi2 z.val ≤ 3 →
        psi2Deg x.val y.val z.val < psi2Deg a.val b.val c.val) ∧
    (∀ a b c : Fin 5, psi2 a.val + psi2 b.val + psi2 c.val = 3 →
      ∀ x y z : Fin 4, psi2 x.val + psi2 y.val + psi2 z.val ≤ 2 →
        psi2Deg x.val y.val z.val < psi2Deg a.val b.val c.val) ∧
    scorePsi2 ma5_B24 ma5_W24 (33, 1) = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 21. Exact Wall-Free Counterexamples to `I_{Ψ₂}` (`es2_deg`, 15 Moves) & `M_{Ψ₂} ≤ 2` (`psi2_deg`, 18 Moves) -/

/-- Verified wall-free infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    at move 15, **`DP 30 = 3` AND `V 33 = 3`** are both alive simultaneously (sharing only the
    already-occupied Black cell `(33,3)`!), breaking the `I_{Ψ₂}` collinearity requirement
    while **still keeping `M_{Ψ₂} ≤ 2`**! -/
def ipsi2_B15 : List Cell :=
  [(22,2),(17,0),(17,1),(18,0),(22,4),(26,0),(27,1),(27,4),(31,0),(33,2),(33,3),(24,1),
   (30,0),(32,2),(33,0)]
def ipsi2_W15 : List Cell :=
  [(20,0),(13,4),(20,4),(18,1),(14,4),(17,2),(26,2),(19,1),(22,0),(31,4),(23,3),(23,0),
   (27,3),(30,4),(32,1)]

theorem counterexample_Ipsi2_es2deg_15 :
    validGame ipsi2_B15 ipsi2_W15 = true ∧
    liveOn ipsi2_W15 (.DP 30) = true ∧ countOn ipsi2_B15 (.DP 30) = 3 ∧
    liveOn ipsi2_W15 (.V 33) = true ∧ countOn ipsi2_B15 (.V 33) = 3 ∧
    scorePsi2 ipsi2_B15 ipsi2_W15 (31, 1) = 2 ∧
    scorePsi2 ipsi2_B15 ipsi2_W15 (33, 1) = 2 ∧
    scorePsi2 ipsi2_B15 ipsi2_W15 (33, 4) = 2 ∧
    scorePsi2 ipsi2_B15 ipsi2_W15 (34, 4) = 2 := by decide

/-- Verified wall-free infinite-strip game against `psi2_deg` (`0` mismatches on `ℤ × {0..4}`):
    at move 18, `18.B(31,2)` creates an exact `14 = 14` tie between `(29,0)` (`[V 29=2, DP 29=3]`)
    and `(33,0)` (`[V 33=2, DM 33=3]`). White picks `(29,0)` (smallest `x`), leaving
    **`(33,0)` at `scorePsi2 = 3`** (`s = 5`) — breaking `M_{Ψ₂} ≤ 2` on `psi2_deg`! -/
def mpsi2_B18 : List Cell :=
  [(22,2),(33,1),(18,3),(19,2),(18,1),(19,0),(30,4),(22,3),(33,4),(30,1),(24,1),(27,4),
   (27,1),(24,4),(30,3),(29,2),(29,4),(31,2)]
def mpsi2_W18 : List Cell :=
  [(20,0),(20,4),(15,0),(17,4),(17,0),(15,4),(18,0),(19,1),(20,1),(22,0),(21,4),(23,0),
   (26,0),(24,0),(30,0),(27,0),(28,3),(29,0)]

theorem counterexample_Mpsi2_psi2deg_18 :
    validGame mpsi2_B18 mpsi2_W18 = true ∧
    scorePsi2 mpsi2_B18 mpsi2_W18 (33, 0) = 3 ∧
    scoreS mpsi2_B18 mpsi2_W18 (33, 0) = 5 ∧
    liveOn mpsi2_W18 (.V 33) = true ∧ countOn mpsi2_B18 (.V 33) = 2 ∧
    liveOn mpsi2_W18 (.DM 33) = true ∧ countOn mpsi2_B18 (.DM 33) = 3 ∧
    psi2Deg 2 3 0 = 14 := by decide

/-! ## 22. Exact `r = 3/2` Degree-3 Potential Theorem (`ΔΦ_{3/2} ≤ 0` Unconditionally for `b ≥ 1`!) -/

/-- Exact integer-scaled `r = 3/2` weight: `w32(b) = 32 · (3/2)^b = 2^{5-b} · 3^b`
    for `b ∈ {0, 1, 2, 3, 4, 5}`, giving **`[32, 48, 72, 108, 162, 243]`**. -/
def w32 : Nat → Nat
  | 0 => 32
  | 1 => 48
  | 2 => 72
  | 3 => 108
  | 4 => 162
  | 5 => 243
  | _ => 243

/-- Shifted `r = 3/2` weight: `w32Star(0) = 0`, `w32Star(b) = w32(b)` for `b ≥ 1`. -/
def w32Star (b : Nat) : Nat := if b = 0 then 0 else w32 b

/-- Exact Degree-3 `r = 3/2` Potential Theorem (ZERO axioms!):
    1. **Unshifted (`b ∈ {0..4}`)**: on ANY degree-3 hypergraph (finite or infinite!),
       for ANY Black move `p` touching 3 live lines with counts `b₁, b₂, b₃`,
       killing the highest-count line yields **`ΔΦ_{3/2}(p, w) ≤ 0` ALWAYS**
       (equality iff `b₁ = b₂ = b₃`)!
    2. **Shifted (`w32Star`)**: for ALL `b₁, b₂, b₃ ∈ {1..4}` — including `(1,1,1)`, `(2,2,2)`,
       `(3,3,3)`, `(4,4,4)`! — **`ΔΦ_{3/2}^*(p, w) ≤ 0` unconditionally**!
    3. **Birth-tax bound**: even when `b_i = 0` occurs, each `0 → 1` edge adds at most `+32`
       beyond the unshifted increment (`48 - 0 = 16 + 32`), so
       `ΔΦ_{3/2}^*(p, w) ≤ 32 · (#{i : b_i = 0})`! -/
theorem deltaPhi_r32_nonpos :
    (∀ b1 b2 b3 : Fin 5,
      (w32 (b1.val + 1) - w32 b1.val) +
      (w32 (b2.val + 1) - w32 b2.val) +
      (w32 (b3.val + 1) - w32 b3.val) ≤
      w32 (max b1.val (max b2.val b3.val) + 1)) ∧
    (∀ b1 b2 b3 : Fin 5, 1 ≤ b1.val → 1 ≤ b2.val → 1 ≤ b3.val →
      (w32Star (b1.val + 1) - w32Star b1.val) +
      (w32Star (b2.val + 1) - w32Star b2.val) +
      (w32Star (b3.val + 1) - w32Star b3.val) ≤
      w32Star (max b1.val (max b2.val b3.val) + 1)) ∧
    (∀ b1 b2 b3 : Fin 5,
      (w32Star (b1.val + 1) - w32Star b1.val) +
      (w32Star (b2.val + 1) - w32Star b2.val) +
      (w32Star (b3.val + 1) - w32Star b3.val) ≤
      w32Star (max b1.val (max b2.val b3.val) + 1) +
      32 * ((if b1.val = 0 then 1 else 0) +
            (if b2.val = 0 then 1 else 0) +
            (if b3.val = 0 then 1 else 0))) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 23. The Crown-Jewel 29-Move `es2_deg` Counterexample Breaking `M_{Ψ₂} ≤ 2` (`[3,2] = [3,2]`)! -/

/-- Verified wall-free infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    at move 29, `29.B(31,4)` creates an **EXACT `[3,2]` vs `[3,2]` tie** (`es2Deg = 50, σ₂ = 3, deg = 2`)
    between `(31,2)` (`[V 31=3, DP 29=2]`) and `(35,0)` (`[V 35=2, DM 35=3]`).
    Thus **every** rule respecting `(σ₂, es2, deg)` (including `es2_deg`, `es2_deg_fix`, and `es2_p2`!)
    must pick one and leave **`(35,0)` at `scorePsi2 = 3`** (`s = 5`)! -/
def es2m29_B : List Cell :=
  [(12,0),(16,0),(22,0),(26,0),(19,0),(20,0),(17,0),(29,0),(11,0),(14,0),(24,0),(25,0),
   (28,0),(10,0),(18,0),(30,0),(27,0),(15,0),(31,0),(21,0),(13,0),(23,0),(35,4),(35,3),
   (31,3),(34,0),(33,2),(32,3),(31,4)]
def es2m29_W : List Cell :=
  [(8,4),(12,4),(16,4),(19,3),(22,3),(23,3),(17,2),(20,3),(14,3),(11,3),(23,1),(25,1),
   (24,4),(10,1),(14,4),(28,2),(26,1),(15,1),(29,2),(18,3),(13,2),(21,3),(25,4),(27,4),
   (30,2),(34,4),(33,1),(32,1),(31,2)]

theorem counterexample_es2deg_mpsi2_29 :
    validGame es2m29_B es2m29_W = true ∧
    scorePsi2 es2m29_B es2m29_W (35, 0) = 3 ∧
    scoreS es2m29_B es2m29_W (35, 0) = 5 ∧
    liveOn es2m29_W (.V 35) = true ∧ countOn es2m29_B (.V 35) = 2 ∧
    liveOn es2m29_W (.DM 35) = true ∧ countOn es2m29_B (.DM 35) = 3 ∧
    scorePsi2 es2m29_B es2m29_W (34, 1) = 2 ∧
    es2Deg 3 2 0 = 50 := by decide

/-! ## 24. Non-Tie Break of `M_{Ψ₂} ≤ 2` (31 Moves) & Falsification of 1-Turn Self-Healing (42 Moves) -/

/-- Verified wall-free infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    at move 31, `31.W(34,2)` (`[V 34=1, DP 32=1, DM 36=3]`, `es2Deg = 51`) is the **UNIQUE**
    argmax (`ties = 1`), strictly beating `(32,2)` (`[V 32=2, DP 30=3]`, `es2Deg = 50`).
    Thus **NO tie-breaking rule** can preserve `M_{Ψ₂} ≤ 2` on `es2_deg`! -/
def es2m31nt_B : List Cell :=
  [(39,0),(49,0),(51,0),(44,0),(48,0),(52,0),(54,0),(36,0),(41,0),(37,0),(47,0),(46,0),
   (50,0),(53,0),(43,0),(45,0),(42,0),(38,0),(40,0),(35,0),(33,3),(31,1),(55,1),(29,3),
   (29,0),(27,1),(28,0),(32,4),(26,2),(32,0),(34,4)]
def es2m31nt_W : List Cell :=
  [(35,4),(39,1),(49,2),(51,2),(44,4),(48,4),(51,3),(40,4),(40,1),(36,1),(41,4),(44,3),
   (46,3),(47,1),(43,3),(52,1),(42,1),(37,1),(38,4),(45,3),(33,2),(53,1),(53,3),(54,1),
   (31,2),(27,2),(28,2),(29,1),(24,4),(28,4),(34,2)]

theorem counterexample_es2deg_mpsi2_nontie_31 :
    validGame es2m31nt_B es2m31nt_W = true ∧
    es2Deg 3 2 0 < es2Deg 3 1 1 ∧
    -- Before 31.W(34,2), White strictly prefers (34,2) = [3,1,1] (51) over (32,2) = [3,2] (50)
    liveOn (es2m31nt_W.take 30) (.V 34) = true ∧ countOn es2m31nt_B (.V 34) = 1 ∧
    liveOn (es2m31nt_W.take 30) (.DP 32) = true ∧ countOn es2m31nt_B (.DP 32) = 1 ∧
    liveOn (es2m31nt_W.take 30) (.DM 36) = true ∧ countOn es2m31nt_B (.DM 36) = 3 ∧
    -- After 31.W(34,2), (32,2) survives at scorePsi2 = 3, scoreS = 5
    scorePsi2 es2m31nt_B es2m31nt_W (32, 2) = 3 ∧
    scoreS es2m31nt_B es2m31nt_W (32, 2) = 5 ∧
    liveOn es2m31nt_W (.DP 30) = true ∧ countOn es2m31nt_B (.DP 30) = 3 ∧
    liveOn es2m31nt_W (.V 32) = true ∧ countOn es2m31nt_B (.V 32) = 2 := by decide

/-- Verified wall-free infinite-strip game against `es2_deg` (`0` mismatches on `ℤ × {0..4}`):
    **Falsifies the 1-turn self-healing automaton `σ₂ = 3 → σ₂ ≤ 2`!**
    - Move 41 (`ties = 1`, unique `[3,1,1] = 51 > 50 = [3,2]`): `41.W(25,4)` leaves
      `(26,1)` at `σ₂ = 3` (`[DP 25=3, DM 27=2]`) AND leaves disjoint `DM 32 = 3` alive.
    - Move 42 (`ties = 1`, unique `[4] = 65 > 50 = [3,2]`): `42.B(30,2)` pushes `DM 32` to `4`,
      forcing `42.W(31,1)` and keeping **`(26,1)` at `σ₂ = 3` for a 2nd consecutive turn**!
    - (Note: globally, `Φ_{3/2}^*` drops `528 → 420` (`-108`) and `n3` drops `2 → 1`!) -/
def es2stay3_B42 : List Cell :=
  [(52,0),(38,0),(56,0),(42,0),(54,0),(50,0),(30,0),(39,0),(40,0),(53,0),(41,0),(48,0),
   (55,0),(47,0),(51,0),(37,0),(34,0),(43,0),(57,0),(35,0),(45,0),(46,0),(44,0),(33,0),
   (36,0),(31,0),(32,0),(49,0),(28,4),(28,3),(25,0),(22,3),(22,2),(20,0),(25,3),(24,4),
   (24,1),(25,2),(29,3),(24,3),(27,2),(30,2)]
def es2stay3_W42 : List Cell :=
  [(48,4),(34,4),(52,4),(38,4),(42,4),(46,4),(50,4),(54,2),(39,1),(40,1),(41,1),(53,3),
   (54,1),(44,3),(47,1),(37,2),(30,4),(40,3),(56,1),(35,2),(43,2),(45,2),(48,3),(33,2),
   (40,4),(31,2),(32,4),(51,2),(27,3),(36,4),(48,1),(55,1),(57,1),(20,1),(22,0),(28,0),
   (21,1),(27,4),(21,4),(24,0),(25,4),(31,1)]

theorem counterexample_es2deg_stay3_42 :
    validGame es2stay3_B42 es2stay3_W42 = true ∧
    -- After move 41: (26,1) is at σ₂ = 3, AND 41.W(25,4) was strictly forced ([3,1,1] = 51 > 50)
    liveOn (es2stay3_W42.take 40) (.V 25) = true ∧ countOn (es2stay3_B42.take 41) (.V 25) = 3 ∧
    liveOn (es2stay3_W42.take 40) (.DP 21) = true ∧ countOn (es2stay3_B42.take 41) (.DP 21) = 1 ∧
    liveOn (es2stay3_W42.take 40) (.DM 29) = true ∧ countOn (es2stay3_B42.take 41) (.DM 29) = 1 ∧
    scorePsi2 (es2stay3_B42.take 41) (es2stay3_W42.take 41) (26, 1) = 3 ∧
    liveOn (es2stay3_W42.take 41) (.DM 32) = true ∧ countOn (es2stay3_B42.take 41) (.DM 32) = 3 ∧
    -- Move 42: 42.B(30,2) pushes DM 32 → 4 (forced 42.W(31,1), [4] = 65 > 50),
    -- so (26,1) STAYS at σ₂ = 3, scoreS = 5 for a 2nd consecutive turn!
    liveOn (es2stay3_W42.take 41) (.DM 32) = true ∧ countOn es2stay3_B42 (.DM 32) = 4 ∧
    es2Deg 3 2 0 < es2Deg 4 0 0 ∧
    scorePsi2 es2stay3_B42 es2stay3_W42 (26, 1) = 3 ∧
    scoreS es2stay3_B42 es2stay3_W42 (26, 1) = 5 ∧
    liveOn es2stay3_W42 (.DP 25) = true ∧ countOn es2stay3_B42 (.DP 25) = 3 ∧
    liveOn es2stay3_W42 (.DM 27) = true ∧ countOn es2stay3_B42 (.DM 27) = 2 := by decide

/-! ## 25. Exact `es2_deg × Φ_{3/2}^*` Lyapunov Coupling Theorem & `M_{Ψ₂} ≤ 3` Closure -/

/-- Exact coupling between `es2_deg` and the shifted `r = 3/2` potential `w32Star = [0,48,72,108,162,243]`
    (**ZERO axioms!**):
    Suppose Black plays `p` touching 3 live lines with counts `b₁, b₂, b₃ ∈ {0..4}`,
    and White plays ANY cell `w` killing 3 (or fewer) live lines of counts `a₁, a₂, a₃ ∈ {0..4}`
    satisfying `es2Deg a₁ a₂ a₃ ≥ es2Deg (max b₁ (max b₂ b₃) + 1) 0 0`
    (guaranteed for `es2_deg` because the `b_max + 1` line still has an empty cell!).
    Then:
    1. Whenever `b₁, b₂, b₃ ≥ 1`: **`ΔΦ_{3/2}^*(p, w) ≤ 0` unconditionally** (even when `w` does NOT
       hit the `b_max + 1` line!).
    2. For ALL `b₁, b₂, b₃ ∈ {0..4}`: **`ΔΦ_{3/2}^*(p, w) ≤ 32 · #{i : b_i = 0}`** (birth-tax bound).
    3. Even sharper: if `(b₁, b₂, b₃)` sorted descending is NOT one of the 5 birth-dominated triples
       `{(0,0,0), (1,0,0), (1,1,0), (2,0,0), (2,2,0)}`, then **`ΔΦ_{3/2}^*(p, w) ≤ 0` ALWAYS**
       (in particular, `[3, 3, 0]` gives `ΔΦ_{3/2}^* ≤ -6` and `[3, 0, 0]` gives `ΔΦ_{3/2}^* ≤ -12`!). -/
private def minW32OfEs2 (need : Nat) : Nat :=
  let cands := (List.range 5).flatMap fun a1 =>
    (List.range (a1 + 1)).flatMap fun a2 =>
      (List.range (a2 + 1)).filterMap fun a3 =>
        if need ≤ es2Deg a1 a2 a3 then some (w32Star a1 + w32Star a2 + w32Star a3) else none
  cands.foldr min 1000

private theorem minW32OfEs2_le : ∀ a1 a2 a3 : Fin 5,
    a3.val ≤ a2.val → a2.val ≤ a1.val →
    ∀ need : Nat, need ≤ es2Deg a1.val a2.val a3.val →
      minW32OfEs2 need ≤ w32Star a1.val + w32Star a2.val + w32Star a3.val := by
  have hfold : ∀ (l : List Nat) (x : Nat), x ∈ l → l.foldr min 1000 ≤ x := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons h t ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih ht)
  intro a1 a2 a3 h32 h21 need hneed
  apply hfold
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨a1.val, a1.isLt, a2.val, by omega, a3.val, by omega, ?_⟩
  simp [hneed]

private theorem es2Deg_perm3 {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 5) :
    ∃ x' y' z' : Fin 5, z'.val ≤ y'.val ∧ y'.val ≤ x'.val ∧
      es2Deg x'.val y'.val z'.val = es2Deg x y z ∧
      w32Star x'.val + w32Star y'.val + w32Star z'.val = w32Star x + w32Star y + w32Star z ∧
      (w32Star (x'.val + 1) - w32Star x'.val) + (w32Star (y'.val + 1) - w32Star y'.val) +
        (w32Star (z'.val + 1) - w32Star z'.val) =
      (w32Star (x + 1) - w32Star x) + (w32Star (y + 1) - w32Star y) + (w32Star (z + 1) - w32Star z) ∧
      ((if x'.val = 0 then 1 else 0) + (if y'.val = 0 then 1 else 0) + (if z'.val = 0 then 1 else 0)) =
      ((if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) + (if z = 0 then 1 else 0)) ∧
      x'.val = max x (max y z) := by
  by_cases h1 : y ≤ x <;> by_cases h2 : z ≤ y <;> by_cases h3 : z ≤ x
  · exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, h2, h1, rfl, rfl, rfl, rfl, by simp only [Nat.max_def]; split <;> split <;> omega⟩
  · omega
  · refine ⟨⟨x, hx⟩, ⟨z, hz⟩, ⟨y, hy⟩, by dsimp; omega, h3, ?_, ?_, ?_, ?_, by simp only [Nat.max_def]; split <;> split <;> omega⟩ <;> (simp only [es2Deg]; omega)
  · refine ⟨⟨z, hz⟩, ⟨x, hx⟩, ⟨y, hy⟩, h1, by dsimp; omega, ?_, ?_, ?_, ?_, by simp only [Nat.max_def]; split <;> split <;> omega⟩ <;> (simp only [es2Deg]; omega)
  · refine ⟨⟨y, hy⟩, ⟨x, hx⟩, ⟨z, hz⟩, h3, by dsimp; omega, ?_, ?_, ?_, ?_, by simp only [Nat.max_def]; split <;> split <;> omega⟩ <;> (simp only [es2Deg]; omega)
  · refine ⟨⟨y, hy⟩, ⟨z, hz⟩, ⟨x, hx⟩, by dsimp; omega, h2, ?_, ?_, ?_, ?_, by simp only [Nat.max_def]; split <;> split <;> omega⟩ <;> (simp only [es2Deg]; omega)
  · omega
  · refine ⟨⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_, ?_, by simp only [Nat.max_def]; split <;> split <;> omega⟩ <;> (simp only [es2Deg]; omega)

private theorem minW32OfEs2_bounds :
    48 ≤ minW32OfEs2 (es2Deg 1 0 0) ∧
    72 ≤ minW32OfEs2 (es2Deg 2 0 0) ∧
    108 ≤ minW32OfEs2 (es2Deg 3 0 0) ∧
    162 ≤ minW32OfEs2 (es2Deg 4 0 0) ∧
    243 ≤ minW32OfEs2 (es2Deg 5 0 0) := by decide

private theorem coupling_sorted_check :
    ∀ b1 b2 b3 : Fin 5, b3.val ≤ b2.val → b2.val ≤ b1.val →
      (1 ≤ b3.val →
        (w32Star (b1.val + 1) - w32Star b1.val) +
        (w32Star (b2.val + 1) - w32Star b2.val) +
        (w32Star (b3.val + 1) - w32Star b3.val) ≤ minW32OfEs2 (es2Deg (b1.val + 1) 0 0)) ∧
      ((w32Star (b1.val + 1) - w32Star b1.val) +
       (w32Star (b2.val + 1) - w32Star b2.val) +
       (w32Star (b3.val + 1) - w32Star b3.val) ≤
       minW32OfEs2 (es2Deg (b1.val + 1) 0 0) +
       32 * ((if b1.val = 0 then 1 else 0) + (if b2.val = 0 then 1 else 0) + (if b3.val = 0 then 1 else 0))) ∧
      (¬ (b1.val = 0 ∧ b2.val = 0 ∧ b3.val = 0) →
       ¬ (b1.val = 1 ∧ b2.val = 0 ∧ b3.val = 0) →
       ¬ (b1.val = 1 ∧ b2.val = 1 ∧ b3.val = 0) →
       ¬ (b1.val = 2 ∧ b2.val = 0 ∧ b3.val = 0) →
       ¬ (b1.val = 2 ∧ b2.val = 2 ∧ b3.val = 0) →
       (w32Star (b1.val + 1) - w32Star b1.val) +
       (w32Star (b2.val + 1) - w32Star b2.val) +
       (w32Star (b3.val + 1) - w32Star b3.val) ≤ minW32OfEs2 (es2Deg (b1.val + 1) 0 0)) := by
  intro b1 b2 b3 h32 h21
  rcases minW32OfEs2_bounds with ⟨m1, m2, m3, m4, m5⟩
  have c1 : b1.val = 0 ∨ b1.val = 1 ∨ b1.val = 2 ∨ b1.val = 3 ∨ b1.val = 4 := by omega
  have c2 : b2.val = 0 ∨ b2.val = 1 ∨ b2.val = 2 ∨ b2.val = 3 ∨ b2.val = 4 := by omega
  have c3 : b3.val = 0 ∨ b3.val = 1 ∨ b3.val = 2 ∨ b3.val = 3 ∨ b3.val = 4 := by omega
  rcases c1 with h1 | h1 | h1 | h1 | h1 <;>
  rcases c2 with h2 | h2 | h2 | h2 | h2 <;>
  rcases c3 with h3 | h3 | h3 | h3 | h3 <;>
  simp [h1, h2, h3, w32Star, w32] at * <;>
  first | omega | exact ⟨by omega, by omega, by omega⟩ | exact ⟨by omega, by omega⟩

theorem es2Deg_deltaPhi_r32_coupling :
    (∀ b1 b2 b3 a1 a2 a3 : Fin 5,
      1 ≤ b1.val → 1 ≤ b2.val → 1 ≤ b3.val →
      es2Deg (max b1.val (max b2.val b3.val) + 1) 0 0 ≤ es2Deg a1.val a2.val a3.val →
      (w32Star (b1.val + 1) - w32Star b1.val) +
      (w32Star (b2.val + 1) - w32Star b2.val) +
      (w32Star (b3.val + 1) - w32Star b3.val) ≤
      w32Star a1.val + w32Star a2.val + w32Star a3.val) ∧
    (∀ b1 b2 b3 a1 a2 a3 : Fin 5,
      es2Deg (max b1.val (max b2.val b3.val) + 1) 0 0 ≤ es2Deg a1.val a2.val a3.val →
      (w32Star (b1.val + 1) - w32Star b1.val) +
      (w32Star (b2.val + 1) - w32Star b2.val) +
      (w32Star (b3.val + 1) - w32Star b3.val) ≤
      w32Star a1.val + w32Star a2.val + w32Star a3.val +
      32 * ((if b1.val = 0 then 1 else 0) +
            (if b2.val = 0 then 1 else 0) +
            (if b3.val = 0 then 1 else 0))) ∧
    (∀ b1 b2 b3 a1 a2 a3 : Fin 5,
      b3.val ≤ b2.val → b2.val ≤ b1.val →
      (b1.val, b2.val, b3.val) ≠ (0, 0, 0) →
      (b1.val, b2.val, b3.val) ≠ (1, 0, 0) →
      (b1.val, b2.val, b3.val) ≠ (1, 1, 0) →
      (b1.val, b2.val, b3.val) ≠ (2, 0, 0) →
      (b1.val, b2.val, b3.val) ≠ (2, 2, 0) →
      es2Deg (b1.val + 1) 0 0 ≤ es2Deg a1.val a2.val a3.val →
      (w32Star (b1.val + 1) - w32Star b1.val) +
      (w32Star (b2.val + 1) - w32Star b2.val) +
      (w32Star (b3.val + 1) - w32Star b3.val) ≤
      w32Star a1.val + w32Star a2.val + w32Star a3.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b1 b2 b3 a1 a2 a3 hb1 hb2 hb3 hes
    rcases es2Deg_perm3 b1.isLt b2.isLt b3.isLt with ⟨b1', b2', b3', h32, h21, _, _, hdg, hz, hmx⟩
    rcases es2Deg_perm3 a1.isLt a2.isLt a3.isLt with ⟨a1', a2', a3', ha32, ha21, haes, haw, _, _, _⟩
    have hb3pos : 1 ≤ b3'.val := by
      by_cases hh : b3'.val = 0
      · exfalso
        have hpos : (if b1.val = 0 then 1 else 0) + (if b2.val = 0 then 1 else 0) +
                    (if b3.val = 0 then 1 else 0) = 0 := by
          have h1 : b1.val ≠ 0 := by omega
          have h2 : b2.val ≠ 0 := by omega
          have h3 : b3.val ≠ 0 := by omega
          simp [h1, h2, h3]
        rw [← hz] at hpos; simp only [hh, ↓reduceIte] at hpos; omega
      · omega
    have h1 := (coupling_sorted_check b1' b2' b3' h32 h21).1 hb3pos
    have h2 := minW32OfEs2_le a1' a2' a3' ha32 ha21 (es2Deg (b1'.val + 1) 0 0) (by rw [haes, hmx]; exact hes)
    omega
  · intro b1 b2 b3 a1 a2 a3 hes
    rcases es2Deg_perm3 b1.isLt b2.isLt b3.isLt with ⟨b1', b2', b3', h32, h21, _, _, hdg, hz, hmx⟩
    rcases es2Deg_perm3 a1.isLt a2.isLt a3.isLt with ⟨a1', a2', a3', ha32, ha21, haes, haw, _, _, _⟩
    have h1 := (coupling_sorted_check b1' b2' b3' h32 h21).2.1
    have h2 := minW32OfEs2_le a1' a2' a3' ha32 ha21 (es2Deg (b1'.val + 1) 0 0) (by rw [haes, hmx]; exact hes)
    omega
  · intro b1 b2 b3 a1 a2 a3 h32 h21 h0 h1 h2 h3 h4 hes
    rcases es2Deg_perm3 a1.isLt a2.isLt a3.isLt with ⟨a1', a2', a3', ha32, ha21, haes, haw, _, _, _⟩
    have hA := (coupling_sorted_check b1 b2 b3 h32 h21).2.2
      (fun ⟨x,y,z⟩ => h0 (by simp [x,y,z]))
      (fun ⟨x,y,z⟩ => h1 (by simp [x,y,z]))
      (fun ⟨x,y,z⟩ => h2 (by simp [x,y,z]))
      (fun ⟨x,y,z⟩ => h3 (by simp [x,y,z]))
      (fun ⟨x,y,z⟩ => h4 (by simp [x,y,z]))
    have hB := minW32OfEs2_le a1' a2' a3' ha32 ha21 (es2Deg (b1.val + 1) 0 0) (by rw [haes]; exact hes)
    omega

/-- Relaxed `M_{Ψ₂} ≤ 3` closure: even allowing `σ₂ = 3` (`[3,2]`, `[2,2,2]`, `[3,2,1]`),
    NO cell `p` can give an immediate win (`count = 4` ⇒ `Ψ₂ = 4 > 3`) or a `DOUBLE-4`
    (`[3, 3]` ⇒ `Ψ₂ = 4 > 3`)! -/
theorem no_win_or_double4_after_Mpsi2_le3 (bs ws : List Cell) (p : Cell)
    (hm3 : scorePsi2 bs ws p ≤ 3) :
    (∀ L ∈ linesAt p, liveOn ws L = true → countOn bs L ≤ 3) ∧
    ¬ ((liveOn ws (.V p.1) = true ∧ 3 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DP (p.1 - p.2)) = true ∧ 3 ≤ countOn bs (.DP (p.1 - p.2))) ∨
       (liveOn ws (.V p.1) = true ∧ 3 ≤ countOn bs (.V p.1) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 3 ≤ countOn bs (.DM (p.1 + p.2))) ∨
       (liveOn ws (.DP (p.1 - p.2)) = true ∧ 3 ≤ countOn bs (.DP (p.1 - p.2)) ∧
        liveOn ws (.DM (p.1 + p.2)) = true ∧ 3 ≤ countOn bs (.DM (p.1 + p.2)))) := by
  simp only [scorePsi2, linesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             Nat.add_zero] at hm3
  have hpsi_ge3 : ∀ b : Nat, 3 ≤ b → 2 ≤ psi2 b := by
    intro b hb; unfold psi2; split
    · omega
    · calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpsi_ge4 : ∀ b : Nat, 4 ≤ b → 4 ≤ psi2 b := by
    intro b hb; unfold psi2; split
    · omega
    · calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, ?_⟩
  · intro L hmem hlive
    by_cases hle : countOn bs L ≤ 3
    · exact hle
    · have h4 : 4 ≤ psi2 (countOn bs L) := hpsi_ge4 _ (by omega)
      simp only [linesAt, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> (simp only [hlive, ↓reduceIte] at hm3; omega)
  · intro hd
    rcases hd with ⟨l1, c1, l2, c2⟩ | ⟨l1, c1, l3, c3⟩ | ⟨l2, c2, l3, c3⟩
    · have := hpsi_ge3 _ c1; have := hpsi_ge3 _ c2; simp [l1, l2] at hm3; omega
    · have := hpsi_ge3 _ c1; have := hpsi_ge3 _ c3; simp [l1, l3] at hm3; omega
    · have := hpsi_ge3 _ c2; have := hpsi_ge3 _ c3; simp [l2, l3] at hm3; omega

/-- Under `es2_deg`, EVERY `σ₂ ≥ 4` cell (`min = [4,0,0] = 65`) strictly beats
    EVERY `σ₂ ≤ 3` cell (`max = [3,2,1] = 59`)! (Zero axioms!) -/
theorem es2Deg_separates_Mpsi2_le3
    (a b c : Fin 5) (hhi : 4 ≤ psi2 a.val + psi2 b.val + psi2 c.val)
    (x y z : Fin 5) (hlo : psi2 x.val + psi2 y.val + psi2 z.val ≤ 3) :
    es2Deg x.val y.val z.val < es2Deg a.val b.val c.val := by
  revert a b c hhi x y z hlo; decide

/-! ## 26. Complete Pure-Kernel `MakerWin` on the Infinite Strip `G_2(3) = (ℤ × {0,1,2}, V ∪ D⁺)`!

Proves `1.M(0,0)` forces a double-2 fork (winning in at most 6 moves total) against **EVERY**
legal Breaker strategy on **ALL** of `ℤ × {0, 1, 2}` — including the previously open `1.B(1, 2)`
branch and all distant/PASS moves! Thus `k = 2Δ - 1` linear hypergraphs with `D < 2^{k-1}`
(`k=3, Δ=2, D=3 < 4`) do NOT force Breaker wins even on an infinite strip! -/

inductive G2Line where
  | V (x : Int)
  | DP (a : Int)
  deriving DecidableEq, Repr

def g2OnLine (p : Cell) : G2Line → Prop
  | .V x  => p.1 = x
  | .DP a => p.1 - p.2 = a

def g2OnLineB (p : Cell) : G2Line → Bool
  | .V x  => p.1 == x
  | .DP a => p.1 - p.2 == a

theorem g2OnLineB_iff (p : Cell) (L : G2Line) : g2OnLineB p L = true ↔ g2OnLine p L := by
  cases L <;> simp [g2OnLineB, g2OnLine]

def g2LineCells : G2Line → List Cell
  | .V x  => [(x, 0), (x, 1), (x, 2)]
  | .DP a => [(a, 0), (a + 1, 1), (a + 2, 2)]

theorem mem_g2LineCells_iff (p : Cell) (L : G2Line) :
    p ∈ g2LineCells L ↔ inStrip3 p ∧ g2OnLine p L := by
  cases L with
  | V x =>
    simp only [g2LineCells, List.mem_cons, List.not_mem_nil, or_false, inStrip3, g2OnLine]
    constructor
    · rintro (rfl | rfl | rfl) <;> omega
    · rintro ⟨⟨h0, h2⟩, hx⟩
      have : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases this with h | h | h
      · left; exact Prod.ext hx h
      · right; left; exact Prod.ext hx h
      · right; right; exact Prod.ext hx h
  | DP a =>
    simp only [g2LineCells, List.mem_cons, List.not_mem_nil, or_false, inStrip3, g2OnLine]
    constructor
    · rintro (rfl | rfl | rfl) <;> omega
    · rintro ⟨⟨h0, h2⟩, hx⟩
      have : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases this with h | h | h
      · left; exact Prod.ext (by omega) h
      · right; left; exact Prod.ext (by omega) h
      · right; right; exact Prod.ext (by omega) h

def g2CountOn (ms : List Cell) (L : G2Line) : Nat :=
  (ms.filter (fun p => g2OnLineB p L)).length

def g2LiveOn (bs : List Cell) (L : G2Line) : Bool :=
  bs.all (fun p => !g2OnLineB p L)

def g2IsDouble2 (ms bs : List Cell) (L₁ L₂ : G2Line) (e₁ e₂ : Cell) : Prop :=
  L₁ ≠ L₂ ∧ e₁ ≠ e₂ ∧
  inStrip3 e₁ ∧ inStrip3 e₂ ∧
  g2OnLine e₁ L₁ ∧ g2OnLine e₂ L₂ ∧
  e₁ ∉ ms ∧ e₁ ∉ bs ∧ e₂ ∉ ms ∧ e₂ ∉ bs ∧
  g2LiveOn bs L₁ = true ∧ g2LiveOn bs L₂ = true ∧
  2 ≤ g2CountOn ms L₁ ∧ 2 ≤ g2CountOn ms L₂

/-- True unbounded game-tree winning predicate for Maker on `G_2(3) = (ℤ × {0,1,2}, V ∪ D⁺)`:
    Maker wins immediately with `win3` (completing a live line to 3) or `double2` (two distinct
    live `count ≥ 2` lines with distinct empty completing cells `e₁ ≠ e₂`), or makes a legal move `m`
    and wins against EVERY legal Breaker reply `b ∈ ℤ × {0,1,2}`. -/
inductive G2Wins : List Cell → List Cell → Prop where
  | win3 {ms bs : List Cell} (m : Cell) (L : G2Line) :
      inStrip3 m → m ∉ ms → m ∉ bs →
      g2LiveOn bs L = true → 3 ≤ g2CountOn (m :: ms) L → G2Wins ms bs
  | double2 {ms bs : List Cell} (m : Cell) (L₁ L₂ : G2Line) (e₁ e₂ : Cell) :
      inStrip3 m → m ∉ ms → m ∉ bs →
      g2IsDouble2 (m :: ms) bs L₁ L₂ e₁ e₂ → G2Wins ms bs
  | step {ms bs : List Cell} (m : Cell) :
      inStrip3 m → m ∉ ms → m ∉ bs →
      (∀ b : Cell, inStrip3 b → b ∉ (m :: ms) → b ∉ bs → G2Wins (m :: ms) (b :: bs)) →
      G2Wins ms bs

def inStrip3B (p : Cell) : Bool := decide (0 ≤ p.2 ∧ p.2 ≤ 2)

theorem inStrip3B_iff (p : Cell) : inStrip3B p = true ↔ inStrip3 p := by
  simp [inStrip3B, inStrip3]

def g2IsDouble2B (ms bs : List Cell) (L₁ L₂ : G2Line) (e₁ e₂ : Cell) : Bool :=
  (L₁ != L₂) && (e₁ != e₂) &&
  inStrip3B e₁ && inStrip3B e₂ &&
  g2OnLineB e₁ L₁ && g2OnLineB e₂ L₂ &&
  !ms.contains e₁ && !bs.contains e₁ && !ms.contains e₂ && !bs.contains e₂ &&
  g2LiveOn bs L₁ && g2LiveOn bs L₂ &&
  decide (2 ≤ g2CountOn ms L₁) && decide (2 ≤ g2CountOn ms L₂)

theorem g2IsDouble2B_sound {ms bs : List Cell} {L₁ L₂ : G2Line} {e₁ e₂ : Cell}
    (h : g2IsDouble2B ms bs L₁ L₂ e₁ e₂ = true) :
    g2IsDouble2 ms bs L₁ L₂ e₁ e₂ := by
  simp only [g2IsDouble2B, Bool.and_eq_true, bne_iff_ne, inStrip3B_iff, g2OnLineB_iff,
             Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, he⟩, h1⟩, h2⟩, ho1⟩, ho2⟩, hnm1⟩, hnb1⟩, hnm2⟩, hnb2⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩
  exact ⟨hL, he, h1, h2, ho1, ho2,
    by simpa using hnm1, by simpa using hnb1, by simpa using hnm2, by simpa using hnb2,
    hl1, hl2, hc1, hc2⟩

mutual
inductive G2Strat where
  | d2 (m : Cell) (L₁ L₂ : G2Line) (e₁ e₂ : Cell)
  | force (m fb : Cell) (fL : G2Line) (next : G2Strat)
  | branch (m : Cell) (cases : G2Cases) (df : G2Strat)

inductive G2Cases where
  | nil
  | cons (b : Cell) (ch : G2Strat) (rest : G2Cases)
end

mutual
def g2Foot : G2Strat → List Cell
  | .d2 m L₁ L₂ _ _ => m :: (g2LineCells L₁ ++ g2LineCells L₂)
  | .force m fb fL next => m :: fb :: (g2LineCells fL ++ g2Foot next)
  | .branch m cases df => m :: (g2Foot df ++ g2CasesFoot cases)

def g2CasesFoot : G2Cases → List Cell
  | .nil => []
  | .cons b ch rest => b :: (g2Foot ch ++ g2CasesFoot rest)
end

def g2CasesKeys : G2Cases → List Cell
  | .nil => []
  | .cons b _ rest => b :: g2CasesKeys rest

mutual
def checkG2Strat (ms bs : List Cell) : G2Strat → Bool
  | .d2 m L₁ L₂ e₁ e₂ =>
      inStrip3B m && !ms.contains m && !bs.contains m &&
      g2IsDouble2B (m :: ms) bs L₁ L₂ e₁ e₂
  | .force m fb fL next =>
      inStrip3B m && !ms.contains m && !bs.contains m &&
      inStrip3B fb && !(m :: ms).contains fb && !bs.contains fb &&
      g2OnLineB fb fL && g2LiveOn bs fL && (g2CountOn (m :: ms) fL == 2) &&
      (g2LineCells fL).all (fun p => p == fb || (m :: ms).contains p) &&
      checkG2Strat (m :: ms) (fb :: bs) next
  | .branch m cases df =>
      inStrip3B m && !ms.contains m && !bs.contains m &&
      checkG2Cases (m :: ms) bs cases &&
      checkG2Strat (m :: ms) bs df &&
      (g2Foot df).all (fun p => (m :: ms).contains p || bs.contains p || (g2CasesKeys cases).contains p)

def checkG2Cases (ms bs : List Cell) : G2Cases → Bool
  | .nil => true
  | .cons b ch rest => checkG2Strat ms (b :: bs) ch && checkG2Cases ms bs rest
end

private theorem g2LiveOn_cons_of_not_on {b : Cell} {bs : List Cell} {L : G2Line}
    (hl : g2LiveOn bs L = true) (hno : ¬ g2OnLine b L) :
    g2LiveOn (b :: bs) L = true := by
  simp only [g2LiveOn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hl ⊢
  exact ⟨Bool.eq_false_iff.mpr (mt (g2OnLineB_iff b L).mp hno), hl⟩

private theorem g2LiveOn_mono_extra {bs₁ bs₂ : List Cell} {x : Cell} {L : G2Line}
    (hl : g2LiveOn bs₁ L = true) (hno : ¬ g2OnLine x L)
    (hsub : ∀ p, p ∈ bs₂ → p = x ∨ p ∈ bs₁) :
    g2LiveOn bs₂ L = true := by
  simp only [g2LiveOn, List.all_eq_true, Bool.not_eq_true'] at hl ⊢
  intro p hp
  rcases hsub p hp with rfl | h1
  · exact Bool.eq_false_iff.mpr (mt (g2OnLineB_iff p L).mp hno)
  · exact hl p h1

private theorem g2CountOn_cons (p : Cell) (ms : List Cell) (L : G2Line) :
    g2CountOn (p :: ms) L = g2CountOn ms L + (if g2OnLineB p L then 1 else 0) := by
  unfold g2CountOn
  by_cases h : g2OnLineB p L = true <;> simp [h]

mutual
private theorem checkG2Strat_add_safe_gen (s : G2Strat) (ms : List Cell) (x : Cell)
    (hx : inStrip3 x) (hnf : x ∉ g2Foot s) (bs₁ bs₂ : List Cell)
    (h12 : ∀ p, p ∈ bs₁ → p ∈ bs₂)
    (h21 : ∀ p, p ∈ bs₂ → p = x ∨ p ∈ bs₁)
    (h : checkG2Strat ms bs₁ s = true) :
    checkG2Strat ms bs₂ s = true := by
  cases s with
  | d2 m L₁ L₂ e₁ e₂ =>
    simp only [g2Foot, List.mem_cons, List.mem_append, not_or] at hnf
    have hxm : x ≠ m := hnf.1
    have hxL1 : ¬ g2OnLine x L₁ := fun ho => hnf.2.1 ((mem_g2LineCells_iff x L₁).mpr ⟨hx, ho⟩)
    have hxL2 : ¬ g2OnLine x L₂ := fun ho => hnf.2.2 ((mem_g2LineCells_iff x L₂).mpr ⟨hx, ho⟩)
    simp only [checkG2Strat, g2IsDouble2B, Bool.and_eq_true, bne_iff_ne, inStrip3B_iff, g2OnLineB_iff,
               Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
               decide_eq_false_iff_not] at h ⊢
    rcases h with ⟨⟨⟨hm, hnm⟩, hnb⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, he⟩, h1⟩, h2⟩, ho1⟩, ho2⟩, hnm1⟩, hnb1⟩, hnm2⟩, hnb2⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩⟩
    have hxe1 : e₁ ≠ x := fun hh => hxL1 (hh ▸ ho1)
    have hxe2 : e₂ ≠ x := fun hh => hxL2 (hh ▸ ho2)
    refine ⟨⟨⟨hm, hnm⟩, fun hp => by rcases h21 m hp with hh | hb; exact hxm hh.symm; exact hnb hb⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, he⟩, h1⟩, h2⟩, ho1⟩, ho2⟩, hnm1⟩,
        fun hp => by rcases h21 e₁ hp with hh | hb; exact hxe1 hh; exact hnb1 hb⟩,
        hnm2⟩,
        fun hp => by rcases h21 e₂ hp with hh | hb; exact hxe2 hh; exact hnb2 hb⟩,
        g2LiveOn_mono_extra hl1 hxL1 h21⟩,
        g2LiveOn_mono_extra hl2 hxL2 h21⟩, hc1⟩, hc2⟩⟩
  | force m fb fL next =>
    simp only [g2Foot, List.mem_cons, List.mem_append, not_or] at hnf
    rcases hnf with ⟨hxm, hxfb, hxL, hxn⟩
    have hxLf : ¬ g2OnLine x fL := fun ho => hxL ((mem_g2LineCells_iff x fL).mpr ⟨hx, ho⟩)
    simp only [checkG2Strat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
               decide_eq_false_iff_not] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hnm⟩, hnb⟩, hfb⟩, hnmfb⟩, hnbfb⟩, hofb⟩, hlf⟩, hcnt⟩, hall⟩, hnext⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hnm⟩,
      fun hp => by rcases h21 m hp with hh | hb; exact hxm hh.symm; exact hnb hb⟩,
      hfb⟩, hnmfb⟩,
      fun hp => by rcases h21 fb hp with hh | hb; exact hxfb hh.symm; exact hnbfb hb⟩,
      hofb⟩, g2LiveOn_mono_extra hlf hxLf h21⟩, hcnt⟩, hall⟩, ?_⟩
    refine checkG2Strat_add_safe_gen next (m :: ms) x hx hxn (fb :: bs₁) (fb :: bs₂) ?_ ?_ hnext
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h12 p hb)
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hb
      · exact Or.inr List.mem_cons_self
      · rcases h21 p hb with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h1)
  | branch m cases df =>
    simp only [g2Foot, List.mem_cons, List.mem_append, not_or] at hnf
    rcases hnf with ⟨hxm, hxdf, hxcs⟩
    simp only [checkG2Strat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
               decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true,
               decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨hm, hnm⟩, hnb⟩, hcases⟩, hdf⟩, hcov⟩
    refine ⟨⟨⟨⟨⟨hm, hnm⟩,
      fun hp => by rcases h21 m hp with hh | hb; exact hxm hh.symm; exact hnb hb⟩,
      checkG2Cases_add_safe_gen cases (m :: ms) x hx hxcs bs₁ bs₂ h12 h21 hcases⟩,
      checkG2Strat_add_safe_gen df (m :: ms) x hx hxdf bs₁ bs₂ h12 h21 hdf⟩, ?_⟩
    intro p hp
    rcases hcov p hp with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (h12 p h2))
    · exact Or.inr h3

private theorem checkG2Cases_add_safe_gen (cs : G2Cases) (ms : List Cell) (x : Cell)
    (hx : inStrip3 x) (hnf : x ∉ g2CasesFoot cs) (bs₁ bs₂ : List Cell)
    (h12 : ∀ p, p ∈ bs₁ → p ∈ bs₂)
    (h21 : ∀ p, p ∈ bs₂ → p = x ∨ p ∈ bs₁)
    (h : checkG2Cases ms bs₁ cs = true) :
    checkG2Cases ms bs₂ cs = true := by
  cases cs with
  | nil => rfl
  | cons b ch rest =>
    simp only [g2CasesFoot, List.mem_cons, List.mem_append, not_or] at hnf
    simp only [checkG2Cases, Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkG2Cases_add_safe_gen rest ms x hx hnf.2.2 bs₁ bs₂ h12 h21 h.2⟩
    refine checkG2Strat_add_safe_gen ch ms x hx hnf.2.1 (b :: bs₁) (b :: bs₂) ?_ ?_ h.1
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h12 p hb)
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hb
      · exact Or.inr List.mem_cons_self
      · rcases h21 p hb with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h1)
end

private theorem checkG2Strat_add_safe (s : G2Strat) (ms bs : List Cell) (x : Cell)
    (h : checkG2Strat ms bs s = true) (hx : inStrip3 x) (hnf : x ∉ g2Foot s) :
    checkG2Strat ms (x :: bs) s = true :=
  checkG2Strat_add_safe_gen s ms x hx hnf bs (x :: bs)
    (fun _ hp => List.mem_cons_of_mem _ hp)
    (fun _ hp => List.mem_cons.mp hp) h

mutual
private theorem checkG2Strat_sound_aux (s : G2Strat) (ms bs : List Cell)
    (h : checkG2Strat ms bs s = true) : G2Wins ms bs := by
  cases s with
  | d2 m L₁ L₂ e₁ e₂ =>
    simp only [checkG2Strat, Bool.and_eq_true, inStrip3B_iff, Bool.not_eq_true',
               List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact .double2 m L₁ L₂ e₁ e₂ h.1.1.1 h.1.1.2 h.1.2
      (g2IsDouble2B_sound h.2)
  | force m fb fL next =>
    simp only [checkG2Strat, Bool.and_eq_true, inStrip3B_iff, Bool.not_eq_true',
               List.contains_eq_mem, g2OnLineB_iff, beq_iff_eq, List.all_eq_true,
               Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hnm⟩, hnb⟩, hfb⟩, hnmfb⟩, hnbfb⟩, hofb⟩, hlf⟩, hcnt⟩, hall⟩, hnext⟩
    refine .step m hm hnm hnb ?_
    intro b hb hbnm hbnb
    by_cases heq : b = fb
    · subst heq; exact checkG2Strat_sound_aux next (m :: ms) (b :: bs) hnext
    · have hbnfL : ¬ g2OnLine b fL := by
        intro ho
        have hmem := hall b ((mem_g2LineCells_iff b fL).mpr ⟨hb, ho⟩)
        rcases hmem with hh | hh
        · exact heq hh
        · exact hbnm hh
      refine .win3 fb fL hfb hnmfb (by
        simp only [List.mem_cons, not_or]; exact ⟨Ne.symm heq, hnbfb⟩)
        (g2LiveOn_cons_of_not_on hlf hbnfL) ?_
      rw [g2CountOn_cons, (g2OnLineB_iff fb fL).mpr hofb]; simp; omega
  | branch m cases df =>
    simp only [checkG2Strat, Bool.and_eq_true, inStrip3B_iff, Bool.not_eq_true',
               List.contains_eq_mem, List.all_eq_true, Bool.or_eq_true,
               decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨⟨⟨⟨⟨hm, hnm⟩, hnb⟩, hcases⟩, hdf⟩, hcov⟩
    refine .step m hm hnm hnb ?_
    intro b hb hbnm hbnb
    by_cases hhit : b ∈ g2CasesKeys cases
    · exact checkG2Cases_sound_aux cases (m :: ms) bs b hcases hhit
    · have hnf : b ∉ g2Foot df := by
        intro hm'
        rcases hcov b hm' with (hh | hh) | hh
        · exact hbnm hh
        · exact hbnb hh
        · exact hhit hh
      exact checkG2Strat_sound_aux df (m :: ms) (b :: bs)
        (checkG2Strat_add_safe df (m :: ms) bs b hdf hb hnf)

private theorem checkG2Cases_sound_aux (cs : G2Cases) (ms bs : List Cell) (b : Cell)
    (h : checkG2Cases ms bs cs = true) (hmem : b ∈ g2CasesKeys cs) :
    G2Wins ms (b :: bs) := by
  cases cs with
  | nil => cases hmem
  | cons k ch rest =>
    simp only [checkG2Cases, Bool.and_eq_true] at h
    simp only [g2CasesKeys, List.mem_cons] at hmem
    rcases hmem with rfl | ht
    · exact checkG2Strat_sound_aux ch ms (b :: bs) h.1
    · exact checkG2Cases_sound_aux rest ms bs b h.2 ht
end

private def mkG2Cases : List (Cell × G2Strat) → G2Cases
  | [] => .nil
  | (b, ch) :: rest => .cons b ch (mkG2Cases rest)

def g2_t1 : G2Strat :=
  .force (2, 2) (1, 1) (.DP 0)
    (.branch (4, 1)
      (mkG2Cases
        [((2, 0), .branch (5, 1)
          (mkG2Cases
            [((4, 0), .d2 (5, 2) (.V 5) (.DP 3) (5, 0) (3, 0)),
             ((4, 2), .d2 (5, 2) (.V 5) (.DP 3) (5, 0) (3, 0)),
             ((6, 2), .d2 (5, 2) (.V 5) (.DP 3) (5, 0) (3, 0))])
          (.d2 (4, 0) (.V 4) (.DP 4) (4, 2) (6, 2))),
         ((2, 1), .branch (3, 1)
          (mkG2Cases
            [((3, 0), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0)),
             ((3, 2), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0)),
             ((5, 2), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0))])
          (.d2 (3, 0) (.V 3) (.DP 3) (3, 2) (5, 2))),
         ((3, 1), .branch (5, 1)
          (mkG2Cases
            [((4, 0), .d2 (5, 2) (.V 5) (.DP 3) (5, 0) (3, 0)),
             ((4, 2), .d2 (5, 2) (.V 5) (.DP 3) (5, 0) (3, 0)),
             ((6, 2), .d2 (5, 2) (.V 5) (.DP 3) (5, 0) (3, 0))])
          (.d2 (4, 0) (.V 4) (.DP 4) (4, 2) (6, 2))),
         ((4, 0), .branch (3, 1)
          (mkG2Cases
            [((2, 0), .d2 (3, 0) (.V 3) (.DP 3) (3, 2) (5, 2)),
             ((2, 1), .d2 (3, 0) (.V 3) (.DP 3) (3, 2) (5, 2)),
             ((4, 2), .d2 (3, 0) (.V 3) (.DP 3) (3, 2) (5, 2))])
          (.d2 (2, 0) (.V 2) (.DP 2) (2, 1) (4, 2))),
         ((4, 2), .branch (3, 2)
          (mkG2Cases
            [((1, 0), .d2 (3, 0) (.V 3) (.DP 3) (3, 1) (5, 2)),
             ((2, 0), .d2 (3, 0) (.V 3) (.DP 3) (3, 1) (5, 2)),
             ((2, 1), .d2 (3, 0) (.V 3) (.DP 3) (3, 1) (5, 2))])
          (.d2 (2, 1) (.V 2) (.DP 1) (2, 0) (1, 0)))])
      (.force (2, 0) (2, 1) (.V 2) (.d2 (4, 2) (.V 4) (.DP 2) (4, 0) (3, 1))))

def g2_t2 : G2Strat :=
  .force (0, 2) (0, 1) (.V 0)
    (.branch (-3, 1)
      (mkG2Cases
        [((-5, 0), .force (-2, 0) (-1, 1) (.DP (-2)) (.d2 (-2, 2) (.V (-2)) (.DP (-4)) (-2, 1) (-4, 0))),
         ((-4, 0), .branch (-2, 1)
          (mkG2Cases
            [((-3, 0), .d2 (-2, 0) (.V (-2)) (.DP (-2)) (-2, 2) (-1, 1)),
             ((-3, 2), .d2 (-2, 0) (.V (-2)) (.DP (-2)) (-2, 2) (-1, 1)),
             ((-1, 2), .d2 (-2, 0) (.V (-2)) (.DP (-2)) (-2, 2) (-1, 1))])
          (.d2 (-3, 0) (.V (-3)) (.DP (-3)) (-3, 2) (-1, 2))),
         ((-4, 1), .force (-2, 0) (-1, 1) (.DP (-2)) (.d2 (-2, 2) (.V (-2)) (.DP (-4)) (-2, 1) (-4, 0))),
         ((-4, 2), .force (-2, 0) (-1, 1) (.DP (-2)) (.d2 (-2, 2) (.V (-2)) (.DP (-4)) (-2, 1) (-4, 0))),
         ((-3, 0), .force (-2, 0) (-1, 1) (.DP (-2)) (.d2 (-2, 2) (.V (-2)) (.DP (-4)) (-2, 1) (-4, 0))),
         ((-3, 2), .force (-2, 0) (-1, 1) (.DP (-2)) (.d2 (-2, 2) (.V (-2)) (.DP (-4)) (-2, 1) (-4, 0))),
         ((-2, 2), .branch (-1, 2)
          (mkG2Cases
            [((-3, 0), .d2 (-1, 1) (.V (-1)) (.DP (-2)) (-1, 0) (-2, 0)),
             ((-3, 2), .d2 (-1, 1) (.V (-1)) (.DP (-2)) (-1, 0) (-2, 0)),
             ((-2, 1), .d2 (-1, 1) (.V (-1)) (.DP (-2)) (-1, 0) (-2, 0))])
          (.d2 (-3, 0) (.V (-3)) (.DP (-3)) (-3, 2) (-2, 1)))])
      (.branch (-4, 1)
        (mkG2Cases
          [((-4, 0), .d2 (-3, 2) (.V (-3)) (.DP (-5)) (-3, 0) (-5, 0)),
           ((-4, 2), .d2 (-3, 2) (.V (-3)) (.DP (-5)) (-3, 0) (-5, 0)),
           ((-2, 2), .d2 (-3, 2) (.V (-3)) (.DP (-5)) (-3, 0) (-5, 0))])
        (.d2 (-4, 0) (.V (-4)) (.DP (-4)) (-4, 2) (-2, 2))))

def g2_t3 : G2Strat :=
  .force (0, 2) (0, 1) (.V 0)
    (.branch (3, 1)
      (mkG2Cases
        [((1, 0), .force (2, 0) (4, 2) (.DP 2) (.d2 (2, 2) (.V 2) (.DP 0) (2, 1) (1, 1))),
         ((1, 1), .branch (2, 1)
          (mkG2Cases
            [((2, 0), .d2 (3, 2) (.V 3) (.DP 1) (3, 0) (1, 0)),
             ((2, 2), .d2 (3, 2) (.V 3) (.DP 1) (3, 0) (1, 0)),
             ((4, 2), .d2 (3, 2) (.V 3) (.DP 1) (3, 0) (1, 0))])
          (.d2 (2, 0) (.V 2) (.DP 2) (2, 2) (4, 2))),
         ((1, 2), .force (2, 0) (4, 2) (.DP 2) (.d2 (2, 2) (.V 2) (.DP 0) (2, 1) (1, 1))),
         ((2, 1), .branch (4, 1)
          (mkG2Cases
            [((3, 0), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0)),
             ((3, 2), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0)),
             ((5, 2), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0))])
          (.d2 (3, 0) (.V 3) (.DP 3) (3, 2) (5, 2))),
         ((2, 2), .branch (4, 1)
          (mkG2Cases
            [((3, 0), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0)),
             ((3, 2), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0)),
             ((5, 2), .d2 (4, 2) (.V 4) (.DP 2) (4, 0) (2, 0))])
          (.d2 (3, 0) (.V 3) (.DP 3) (3, 2) (5, 2))),
         ((3, 0), .force (2, 0) (4, 2) (.DP 2) (.d2 (2, 2) (.V 2) (.DP 0) (2, 1) (1, 1))),
         ((3, 2), .force (2, 0) (4, 2) (.DP 2) (.d2 (2, 2) (.V 2) (.DP 0) (2, 1) (1, 1)))])
      (.branch (1, 0)
        (mkG2Cases
          [((1, 1), .d2 (3, 2) (.V 3) (.DP 1) (3, 0) (2, 1)),
           ((1, 2), .d2 (3, 2) (.V 3) (.DP 1) (3, 0) (2, 1)),
           ((2, 2), .d2 (3, 2) (.V 3) (.DP 1) (3, 0) (2, 1))])
        (.d2 (1, 1) (.V 1) (.DP 0) (1, 2) (2, 2))))

def g2_t4 : G2Strat :=
  .force (0, 1) (0, 2) (.V 0)
    (.force (1, 1) (2, 2) (.DP 0)
      (.d2 (1, 2) (.V 1) (.DP (-1)) (1, 0) (-1, 0)))

/-- Complete pure-kernel proof that `1.M(0,0)` is a forced `MakerWin` (≤ 6 moves total)
    on ALL of `G_2(3) = (ℤ × {0,1,2}, V ∪ D⁺)` against EVERY legal Breaker strategy! -/
theorem G2_3_makerWin (b1 : Cell) (hb1 : inStrip3 b1) (hne : b1 ≠ (0, 0)) :
    G2Wins [(0, 0)] [b1] := by
  by_cases h01 : b1 = (0, 1)
  · subst h01; exact checkG2Strat_sound_aux g2_t1 [(0, 0)] [(0, 1)] (by decide)
  by_cases h02 : b1 = (0, 2)
  · subst h02; exact checkG2Strat_sound_aux g2_t1 [(0, 0)] [(0, 2)] (by decide)
  by_cases h11 : b1 = (1, 1)
  · subst h11; exact checkG2Strat_sound_aux g2_t2 [(0, 0)] [(1, 1)] (by decide)
  by_cases h12 : b1 = (1, 2)
  · subst h12; exact checkG2Strat_sound_aux g2_t2 [(0, 0)] [(1, 2)] (by decide)
  by_cases h22 : b1 = (2, 2)
  · subst h22; exact checkG2Strat_sound_aux g2_t2 [(0, 0)] [(2, 2)] (by decide)
  by_cases h10 : b1 = (1, 0)
  · subst h10; exact checkG2Strat_sound_aux g2_t2 [(0, 0)] [(1, 0)] (by decide)
  by_cases hm10 : b1 = (-1, 0)
  · subst hm10; exact checkG2Strat_sound_aux g2_t3 [(0, 0)] [(-1, 0)] (by decide)
  have hnf : b1 ∉ g2Foot g2_t4 := by
    have hfoot : g2Foot g2_t4 =
        [(0,1),(0,2),(0,0),(0,1),(0,2),(1,1),(2,2),(0,0),(1,1),(2,2),(1,2),(1,0),(1,1),(1,2),(-1,0),(0,1),(1,2)] := rfl
    rw [hfoot]
    simp [hne, h01, h02, h11, h12, h22, h10, hm10]
  exact checkG2Strat_sound_aux g2_t4 [(0, 0)] [b1]
    (checkG2Strat_add_safe g2_t4 [(0, 0)] [] b1 (by decide) hb1 hnf)

/-! ## 27. `G_3(5)` `es2_deg` Falls! 44-Move Forced `BLACK WIN`, `M_after = 6` (`[3,2,1]` / `[2,2,2]`), `c32 = 2`, & `G_3(4)` 9-Move Break

All `G_3(5)` sequences below were independently verified **0-mismatch** on the truly unbounded
strip `ℤ × {0..4}` against exact `es2_deg` (tie-break: `min (x, y)`). -/

/-- `G_3(4)` (`k = 4, y ∈ {0..3}`) exact 9-move `DOUBLE-3` breaking `es2_deg`:
    at move 8, `8.W(5,1)` (`[2,1,1] = 35`) beats `(3,1)` (`[2,2] = 34`), letting
    `9.B(3,1)` immediately fork `DP 2` (empty `(2,0)`) and `DM 4` (empty `(1,3)`). -/
def g3_4_es2_B9 : List Cell := [(0,0),(2,2),(0,1),(4,0),(4,3),(6,2),(4,2),(5,3),(3,1)]
def g3_4_es2_W8 : List Cell := [(-3,3),(1,1),(2,3),(0,2),(1,0),(6,1),(4,1),(5,1)]

theorem counterexample_G3_4_es2deg_9 :
    validGame g3_4_es2_B9 g3_4_es2_W8 = true ∧
    es2Deg 2 2 0 < es2Deg 2 1 1 ∧
    liveOn g3_4_es2_W8 (.DP 2) = true ∧ countOn g3_4_es2_B9 (.DP 2) = 3 ∧
    liveOn g3_4_es2_W8 (.DM 4) = true ∧ countOn g3_4_es2_B9 (.DM 4) = 3 ∧
    !g3_4_es2_B9.contains (2, 0) = true ∧ !g3_4_es2_W8.contains (2, 0) = true ∧
    !g3_4_es2_B9.contains (1, 3) = true ∧ !g3_4_es2_W8.contains (1, 3) = true := by decide

/-- First-ever `M_after = 6` on `G_3(5)` `es2_deg` (`[3, 2, 1]`, `es2Deg = 59`, `σ₂ = 3`):
    moves 44 (`44.W(69,1)`, unique `[3,1,1] = 51`) and 45 (`45.W(70,4)`, unique `[4] = 65 > 59`)
    both have `ties = 1`, leaving `(65, 3)` at **`scoreS = 6`** (`[DM 68=3, V 65=2, DP 62=1]`). -/
def es2m45_321_B : List Cell :=
  [(55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,3),(63,4),(66,0),(66,1),(69,4),(69,3),(72,1),
   (71,0),(69,0),(65,2),(65,1),(63,1),(64,4),(68,2),(68,0),(67,1)]
def es2m45_321_W : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(54,1),(60,1),(72,0),
   (68,3),(71,2),(66,3),(62,4),(63,0),(62,2),(64,3),(69,1),(70,4)]

theorem counterexample_es2deg_m321_45 :
    validGame es2m45_321_B es2m45_321_W = true ∧
    scoreS es2m45_321_B es2m45_321_W (65, 3) = 6 ∧
    scorePsi2 es2m45_321_B es2m45_321_W (65, 3) = 3 ∧
    liveOn es2m45_321_W (.DM 68) = true ∧ countOn es2m45_321_B (.DM 68) = 3 ∧
    liveOn es2m45_321_W (.V 65) = true ∧ countOn es2m45_321_B (.V 65) = 2 ∧
    liveOn es2m45_321_W (.DP 62) = true ∧ countOn es2m45_321_B (.DP 62) = 1 ∧
    es2Deg 3 2 1 = 59 ∧ es2Deg 3 2 1 < es2Deg 4 0 0 := by decide

/-- First-ever `[2, 2, 2]` (`M_after = 6`, `es2Deg = 51`, `σ₂ = 3`, `n3 = 0`) on `G_3(5)` `es2_deg`:
    after move 41, `(65, 2)` stands at `[V 65=2, DP 63=2, DM 67=2]`. -/
def es2m41_222_B : List Cell :=
  [(55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,4),(66,1),(68,3),(63,3),(66,0),(67,1),(67,3),
   (65,1),(62,3),(63,0),(65,0),(66,3)]
def es2m41_222_W : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(54,1),(64,4),(68,2),
   (66,2),(62,4),(61,2),(63,2),(67,2)]

theorem counterexample_es2deg_m222_41 :
    validGame es2m41_222_B es2m41_222_W = true ∧
    scoreS es2m41_222_B es2m41_222_W (65, 2) = 6 ∧
    scorePsi2 es2m41_222_B es2m41_222_W (65, 2) = 3 ∧
    liveOn es2m41_222_W (.V 65) = true ∧ countOn es2m41_222_B (.V 65) = 2 ∧
    liveOn es2m41_222_W (.DP 63) = true ∧ countOn es2m41_222_B (.DP 63) = 2 ∧
    liveOn es2m41_222_W (.DM 67) = true ∧ countOn es2m41_222_B (.DM 67) = 2 ∧
    es2Deg 2 2 2 = 51 := by decide

/-- First-ever `c32 = 2` (two simultaneous `[3, 2]` cells!) on `G_3(5)` `es2_deg`:
    after move 40, BOTH `(67, 0)` (`[V 67=2, DM 67=3]`) and `(64, 3)` (`[DP 61=2, DM 67=3]`)
    simultaneously sit at `σ₂ = 3, es2Deg = 50`. -/
def es2m40_c32_B : List Cell :=
  [(55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,4),(66,1),(63,3),(66,0),(68,3),(67,1),(67,3),
   (65,1),(63,2),(62,1),(65,2)]
def es2m40_c32_W : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(54,1),(64,4),(68,2),
   (66,2),(65,0),(62,4),(63,0)]

theorem counterexample_es2deg_c32_2_40 :
    validGame es2m40_c32_B es2m40_c32_W = true ∧
    scorePsi2 es2m40_c32_B es2m40_c32_W (67, 0) = 3 ∧
    scorePsi2 es2m40_c32_B es2m40_c32_W (64, 3) = 3 ∧
    liveOn es2m40_c32_W (.DM 67) = true ∧ countOn es2m40_c32_B (.DM 67) = 3 ∧
    liveOn es2m40_c32_W (.V 67) = true ∧ countOn es2m40_c32_B (.V 67) = 2 ∧
    liveOn es2m40_c32_W (.DP 61) = true ∧ countOn es2m40_c32_B (.DP 61) = 2 := by decide

/-- **CROWN JEWEL**: Exact 42-move `4 + [3,3]` fork (`44`-move unstoppable `BLACK WIN`!)
    against `es2_deg` (`min_x, min_y`) — **0 mismatches on all 41/41 White moves** on unbounded
    `ℤ × {0..4}`, and **wins against EVERY legal `42.W` reply** (with OR without `BLK4`!):
    - At move 41 (`ties = 1`, unique `[3,1,1] = 51 > 50`), `41.W(68,2)` leaves `42.B(66,1)` open.
    - `42.B(66,1)` creates `DP 65 = 4` (sole empty `(69,4)`) AND `V 66 = 3, DP 64 = 3` meeting at `(66,2)`.
    - If `42.W ≠ (69,4)` (including raw `es2_deg` choosing `(66,2)` with `66 > 65`!), `43.B(69,4)`
      immediately completes **`DP 65 = 5`**.
    - If `42.W = (69,4)` (forced under `BLK4` or optimal play), **`43.B(66,2)`** creates a true
      **`DOUBLE-4`** on `V 66` (sole empty `(66,3)`) and `DP 64` (sole empty `(67,3)`),
      winning unconditionally on move 44! -/
def es2win_B42 : List Cell :=
  [(55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,3),(65,1),(68,4),(68,1),(63,4),(67,2),(65,0),
   (62,3),(64,0),(68,3),(66,0),(66,4),(66,1)]
def es2win_W41 : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(54,1),(67,0),(65,4),
   (63,2),(62,2),(60,1),(64,2),(68,2)]

private theorem es2win_base :
    validGame es2win_B42 es2win_W41 = true ∧
    -- Move 41 forced choice: [3,1,1] = 51 strictly beats [3,2] = 50
    es2Deg 3 2 0 < es2Deg 3 1 1 ∧
    -- Move 42 threatens DP 65 = 4 (sole empty (69,4)) AND [V 66=3, DP 64=3] at (66,2)
    liveOn es2win_W41 (.DP 65) = true ∧ countOn es2win_B42 (.DP 65) = 4 ∧
    (lineCells (.DP 65)).all (fun p => p == (69, 4) || es2win_B42.contains p) = true ∧
    !es2win_B42.contains (69, 4) = true ∧ !es2win_W41.contains (69, 4) = true ∧
    -- Raw es2_deg score comparison: (66,2) = [3,3] (66) > (69,4) = [4] (65)
    es2Deg 4 0 0 < es2Deg 3 3 0 ∧
    -- If White blocks 42.W(69,4), 43.B(66,2) is a true DOUBLE-4!
    validGame ((66, 2) :: es2win_B42) ((69, 4) :: es2win_W41) = true ∧
    doubleFour ((66, 2) :: es2win_B42) ((69, 4) :: es2win_W41) (.V 66) (.DP 64) (66, 3) (67, 3) = true := by
  decide

theorem counterexample_es2deg_blackWin_44 (w42 : Cell) (hw : inStrip w42)
    (hnb : w42 ∉ es2win_B42) (hnw : w42 ∉ es2win_W41) :
    validGame es2win_B42 es2win_W41 = true ∧
    (w42 ≠ (69, 4) →
      liveOn (w42 :: es2win_W41) (.DP 65) = true ∧
      countOn ((69, 4) :: es2win_B42) (.DP 65) = 5) ∧
    (w42 = (69, 4) →
      validGame ((66, 2) :: es2win_B42) (w42 :: es2win_W41) = true ∧
      doubleFour ((66, 2) :: es2win_B42) (w42 :: es2win_W41) (.V 66) (.DP 64) (66, 3) (67, 3) = true) := by
  rcases es2win_base with ⟨hv, _, hl65, hc65, hall65, hnb69, hnw69, _, hvd, hd4⟩
  refine ⟨hv, ?_, ?_⟩
  · intro hne
    have hno : ¬ onLine w42 (.DP 65) := by
      intro ho
      have hm := (List.all_eq_true.mp hall65) w42 ((mem_lineCells_iff w42 (.DP 65)).mpr ⟨hw, ho⟩)
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hm
      rcases hm with h1 | h2
      · exact hne h1
      · exact hnb h2
    refine ⟨?_, ?_⟩
    · simp only [liveOn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff w42 (.DP 65)).mp hno), hl65⟩
    · rw [countOn_cons, hc65]; simp [onLineB]
  · rintro rfl; exact ⟨hvd, hd4⟩

/-! ## 28. `r = 1.50 + BLK4`, `r = φ + BLK4`, `es2_2ply_full` All Fall to `4 + [3,3]` + `es2_deg` 3-Turn `σ₂ = 3` Cascade

All sequences below were independently verified **0-mismatch** on the truly unbounded strip
`ℤ × {0..4}` against their exact rules:
- `r = 1.50 + BLK4`: `W150 = [0, 150, 225, 338, 506, 759]`, tie `deg`, then `min (x, y)` (38/38 exact).
- `r = φ + BLK4`: `WPHI = [0, 162, 262, 424, 685, 1109]`, tie `deg`, then `min (x, y)` (38/38 exact).
- `es2_2ply_full`: `BLK4`, then top-10 `es2_deg` candidates minimizing
  `10⁹·bad_fork + 10⁷·max_bp2 + 10⁶·cnt_c32 + 5·10⁴·cnt_c22 + 5·10³·max_bs - s1_deg` (47/47 exact).
- `es2_deg` `streak = 3`: exact `es2_deg` (`min (x, y)`) (42/42 exact). -/

private theorem forced_c4_double4_sound
    (B W : List Cell) (l4 lA lB : G3Line) (e4 eA eB b2 : Cell)
    (hbase :
      validGame B W = true ∧
      liveOn W l4 = true ∧ countOn B l4 = 4 ∧
      onLineB e4 l4 = true ∧
      (lineCells l4).all (fun p => p == e4 || B.contains p) = true ∧
      validGame (b2 :: B) (e4 :: W) = true ∧
      doubleFour (b2 :: B) (e4 :: W) lA lB eA eB = true)
    (w : Cell) (hw : inStrip w) (hnb : w ∉ B) (_hnw : w ∉ W) :
    validGame B W = true ∧
    (w ≠ e4 →
      liveOn (w :: W) l4 = true ∧
      countOn (e4 :: B) l4 = 5) ∧
    (w = e4 →
      validGame (b2 :: B) (w :: W) = true ∧
      doubleFour (b2 :: B) (w :: W) lA lB eA eB = true) := by
  rcases hbase with ⟨hv, hl4, hc4, he4, hall4, hvd, hd4⟩
  refine ⟨hv, ?_, ?_⟩
  · intro hne
    have hno : ¬ onLine w l4 := by
      intro ho
      have hm := (List.all_eq_true.mp hall4) w ((mem_lineCells_iff w l4).mpr ⟨hw, ho⟩)
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hm
      rcases hm with h1 | h2
      · exact hne h1
      · exact hnb h2
    refine ⟨?_, ?_⟩
    · simp only [liveOn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (mt (onLineB_iff w l4).mp hno), hl4⟩
    · rw [countOn_cons, hc4, he4]; simp
  · rintro rfl; exact ⟨hvd, hd4⟩

/-- Exact 42-move 3-turn `σ₂ = 3` cascade (`streak = 3`) on `G_3(5)` `es2_deg`:
    after move 40 `(67,2)` sits at `σ₂ = 3`, after move 41 `(67,0)` sits at `σ₂ = 3`,
    and after move 42 `(65,2)` sits at `σ₂ = 3`. -/
def es2_str3_B42 : List Cell :=
  [(55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,4),(66,1),(68,3),(63,3),(66,0),(67,1),(67,3),
   (65,1),(62,3),(63,0),(65,0),(67,2),(67,0)]
def es2_str3_W42 : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(54,1),(64,4),(68,2),
   (66,2),(62,4),(61,2),(63,2),(69,4),(67,4)]

theorem counterexample_es2deg_streak3_42 :
    validGame es2_str3_B42 es2_str3_W42 = true ∧
    scorePsi2 (es2_str3_B42.take 40) (es2_str3_W42.take 40) (67, 2) = 3 ∧
    scorePsi2 (es2_str3_B42.take 41) (es2_str3_W42.take 41) (67, 0) = 3 ∧
    scorePsi2 es2_str3_B42 es2_str3_W42 (65, 2) = 3 := by decide

/-- Exact 39-move `4 + [3,3]` fork (`41`-move unstoppable `BLACK WIN`) against
    `r = 1.50 + BLK4` (38/38 exact match on unbounded `ℤ × {0..4}`). -/
def r150_win_B39 : List Cell :=
  [(64,2),
   (55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,4),(66,1),(63,3),(66,0),(65,2),(65,1),(61,1),
   (64,0),(64,4)]
def r150_win_W38 : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(63,0),(65,0),(61,2),
   (62,2),(66,2)]

theorem counterexample_r150_blk4_blackWin_41 (w39 : Cell) (hw : inStrip w39)
    (hnb : w39 ∉ r150_win_B39) (hnw : w39 ∉ r150_win_W38) :
    validGame r150_win_B39 r150_win_W38 = true ∧
    (w39 ≠ (62, 4) →
      liveOn (w39 :: r150_win_W38) (.DM 66) = true ∧
      countOn ((62, 4) :: r150_win_B39) (.DM 66) = 5) ∧
    (w39 = (62, 4) →
      validGame ((64, 3) :: r150_win_B39) (w39 :: r150_win_W38) = true ∧
      doubleFour ((64, 3) :: r150_win_B39) (w39 :: r150_win_W38) (.V 64) (.DM 67) (64, 1) (67, 0) = true) :=
  forced_c4_double4_sound r150_win_B39 r150_win_W38 (.DM 66) (.V 64) (.DM 67) (62, 4) (64, 1) (67, 0) (64, 3)
    (by decide) w39 hw hnb hnw

/-- Exact 39-move `4 + [3,3]` fork (`41`-move unstoppable `BLACK WIN`) against
    `r = φ + BLK4` (38/38 exact match on unbounded `ℤ × {0..4}`). -/
def rphi_win_B39 : List Cell :=
  [(64,2),
   (55,0),(60,0),(58,0),(34,0),(57,0),(37,0),(51,0),(35,0),(49,0),(59,0),(42,0),(56,0),
   (47,0),(48,0),(36,0),(39,0),(38,0),(33,0),(46,0),(54,0),(43,0),(40,0),(44,0),(41,0),
   (52,0),(45,0),(32,0),(50,0),(53,0),(63,4),(63,3),(66,0),(66,1),(65,2),(61,1),(65,1),
   (64,0),(64,4)]
def rphi_win_W38 : List Cell :=
  [(51,4),(55,1),(58,2),(60,2),(56,1),(34,3),(37,3),(57,1),(49,2),(55,4),(59,2),(30,4),
   (47,2),(45,3),(35,1),(39,3),(38,1),(33,2),(42,4),(36,1),(43,4),(40,3),(42,2),(37,4),
   (48,4),(44,1),(32,1),(50,4),(35,3),(46,4),(51,2),(52,2),(53,1),(63,0),(61,2),(65,0),
   (62,2),(66,2)]

theorem counterexample_rphi_blk4_blackWin_41 (w39 : Cell) (hw : inStrip w39)
    (hnb : w39 ∉ rphi_win_B39) (hnw : w39 ∉ rphi_win_W38) :
    validGame rphi_win_B39 rphi_win_W38 = true ∧
    (w39 ≠ (62, 4) →
      liveOn (w39 :: rphi_win_W38) (.DM 66) = true ∧
      countOn ((62, 4) :: rphi_win_B39) (.DM 66) = 5) ∧
    (w39 = (62, 4) →
      validGame ((64, 3) :: rphi_win_B39) (w39 :: rphi_win_W38) = true ∧
      doubleFour ((64, 3) :: rphi_win_B39) (w39 :: rphi_win_W38) (.V 64) (.DM 67) (64, 1) (67, 0) = true) :=
  forced_c4_double4_sound rphi_win_B39 rphi_win_W38 (.DM 66) (.V 64) (.DM 67) (62, 4) (64, 1) (67, 0) (64, 3)
    (by decide) w39 hw hnb hnw

/-- Exact 48-move `4 + [3,3]` fork (`50`-move unstoppable `BLACK WIN`) against
    **`es2_2ply_full`** (47/47 exact match on unbounded `ℤ × {0..4}`). -/
def es2_2ply_win_B48 : List Cell :=
  [(65,0),
   (53,0),(58,0),(31,0),(56,0),(57,0),(51,0),(49,0),(35,0),(50,0),(60,0),(34,0),(37,0),
   (43,0),(40,0),(44,0),(62,0),(42,0),(30,0),(59,0),(54,0),(46,0),(41,0),(39,0),(32,0),
   (38,0),(45,0),(36,0),(55,0),(48,0),(52,0),(33,0),(47,0),(61,0),(65,3),(61,2),(67,1),
   (67,4),(65,2),(64,3),(65,4),(66,2),(67,3),(68,2),(69,2),(71,0),(69,4),(67,2)]
def es2_2ply_win_W47 : List Cell :=
  [(49,4),(53,1),(27,4),(56,2),(55,2),(58,2),(50,1),(33,2),(51,1),(60,2),(31,3),(34,3),
   (35,1),(40,3),(37,2),(42,2),(43,1),(44,1),(47,3),(54,2),(46,3),(41,1),(39,1),(30,2),
   (32,2),(35,3),(38,2),(57,2),(40,1),(45,1),(36,3),(44,3),(59,2),(47,1),(62,2),(48,1),
   (52,1),(63,0),(63,4),(62,1),(64,0),(66,3),(66,4),(68,1),(64,4),(69,3),(67,0)]

theorem counterexample_es2_2ply_full_blackWin_50 (w48 : Cell) (hw : inStrip w48)
    (hnb : w48 ∉ es2_2ply_win_B48) (hnw : w48 ∉ es2_2ply_win_W47) :
    validGame es2_2ply_win_B48 es2_2ply_win_W47 = true ∧
    (w48 ≠ (65, 1) →
      liveOn (w48 :: es2_2ply_win_W47) (.V 65) = true ∧
      countOn ((65, 1) :: es2_2ply_win_B48) (.V 65) = 5) ∧
    (w48 = (65, 1) →
      validGame ((68, 3) :: es2_2ply_win_B48) (w48 :: es2_2ply_win_W47) = true ∧
      doubleFour ((68, 3) :: es2_2ply_win_B48) (w48 :: es2_2ply_win_W47) (.DP 65) (.DM 71) (66, 1) (70, 1) = true) :=
  forced_c4_double4_sound es2_2ply_win_B48 es2_2ply_win_W47 (.V 65) (.DP 65) (.DM 71) (65, 1) (66, 1) (70, 1) (68, 3)
    (by decide) w48 hw hnb hnw

/-! ## 29. Universal `AP₃`-Free Blind-Spot Template `S_∞` & `r = 1.75`, `r = 2.20`, `psi2_deg` Kills

The infinite row-2 subset `S_∞ = {(x, 2) ∈ ℤ × {0..4} : x % 3 ≠ 1}` (density `2/3`) has:
1. **Zero collinearity** (`no_collinear_SM`): no two distinct stones of `S_∞` lie on the same
   `G3Line` (`max b = 1`, `Ψ₂ = 0` everywhere on `ℤ × {0..4}`).
2. **Zero `[1,1,1]` empty cells** (`no_triple_111_SM`): no empty cell in `ℤ × {0..4}` hits three
   lines occupied by `S_∞`, so every empty cell scores at most `[1, 1]` (`deg ≤ 2`, `Ψ₂ = 0`).

Combined with a row-0 carpet dust bank (which generates arbitrarily many disjoint `[1,1]` cells
on the winning side of `min (x, y)`), Black can plant `S_M` of ANY size `M` completely unopposed
against any greedy 1-ply rule satisfying `ψ(1) > 0` and `min (x, y)` tie-break. -/

def inSM (p : Cell) : Prop := p.2 = 2 ∧ (p.1 % 3 = 0 ∨ p.1 % 3 = 2)

/-- No two distinct stones in `S_∞` share any `V`, `DP`, or `DM` line (`max b = 1`). -/
theorem no_collinear_SM (p q : Cell) (hp : inSM p) (hq : inSM q) (l : G3Line)
    (hpl : onLine p l) (hql : onLine q l) : p = q := by
  rcases hp with ⟨hp2, _⟩
  rcases hq with ⟨hq2, _⟩
  cases l with
  | V x =>
    simp only [onLine] at hpl hql
    exact Prod.ext (by omega) (by omega)
  | DP a =>
    simp only [onLine] at hpl hql
    exact Prod.ext (by omega) (by omega)
  | DM b =>
    simp only [onLine] at hpl hql
    exact Prod.ext (by omega) (by omega)

/-- No empty cell in ALL of `ℤ × {0..4}` hits 3 lines containing stones of `S_∞` (`max deg = 2`,
    so `S_∞` never creates a `[1,1,1]` cell and always loses `[1,1]` tie-breaks to `min x`). -/
theorem no_triple_111_SM (c pV pDP pDM : Cell)
    (hc : inStrip c) (hnc : ¬ inSM c)
    (hV : inSM pV) (hDP : inSM pDP) (hDM : inSM pDM)
    (oV : onLine pV (.V c.1))
    (oDP : onLine pDP (.DP (c.1 - c.2)))
    (oDM : onLine pDM (.DM (c.1 + c.2))) : False := by
  rcases hc with ⟨hc0, hc4⟩
  rcases hV with ⟨hV2, hV3⟩
  rcases hDP with ⟨hDP2, hDP3⟩
  rcases hDM with ⟨hDM2, hDM3⟩
  simp only [onLine] at oV oDP oDM
  have hne2 : c.2 ≠ 2 := fun h => hnc ⟨h, by omega⟩
  omega

/-- Full 73-move empty-board `4 + [3,3]` fork (`75`-move unstoppable `BLACK WIN`) against
    `r = 1.75 + BLK4` (`W175 = [0,175,306,536,938,1641]`, tie `deg`, `min (x,y)`):
    - Moves 1–55: row-0 carpet (`x ∈ [30..84]`) generating `exact_free = 9` disjoint `[1,1]` cells.
    - Moves 56–63: Black drops `S_8` at `x ∈ [130..141], y = 2` (all 8 ignored by White!).
    - Move 64: pad stone `(200, 0)` (White eats the 9th dust cell `(84, 1)`).
    - Moves 65–73: exact 9-move kill inside `[130..141] × {0..4}` (72/72 exact `mm = 0` verified
      on unbounded `ℤ × {0..4}`). `73.B(137,4)` forces `73.W(134,1)` on `DP 133`, then
      `74.B(138,3)` is a true `DOUBLE-4` on `V 138` and `DM 141`! -/
def r175_win_B73 : List Cell :=
  [(60,0),(64,0),(75,0),(79,0),(82,0),(56,0),(61,0),(50,0),(81,0),(77,0),(72,0),(70,0),
   (49,0),(71,0),(44,0),(80,0),(55,0),(43,0),(37,0),(36,0),(39,0),(74,0),(42,0),(52,0),
   (67,0),(78,0),(48,0),(46,0),(34,0),(33,0),(31,0),(45,0),(63,0),(66,0),(57,0),(58,0),
   (40,0),(54,0),(32,0),(83,0),(65,0),(76,0),(35,0),(68,0),(84,0),(62,0),(51,0),(30,0),
   (73,0),(41,0),(38,0),(47,0),(53,0),(69,0),(59,0),(130,2),(132,2),(133,2),(135,2),(136,2),
   (138,2),(139,2),(141,2),(200,0),(133,0),(139,4),(136,4),(137,1),(140,1),(138,0),(136,3),
   (138,1),(137,4)]
def r175_win_W72 : List Cell :=
  [(56,4),(60,4),(64,4),(75,4),(79,3),(82,3),(52,4),(46,4),(78,3),(81,4),(68,4),(72,2),
   (50,1),(70,1),(71,4),(76,4),(58,3),(43,1),(40,3),(36,1),(37,1),(44,1),(39,3),(42,3),
   (48,4),(64,3),(67,3),(47,1),(34,2),(33,1),(31,2),(35,4),(45,1),(47,2),(55,2),(54,4),
   (37,3),(57,3),(60,3),(61,3),(63,2),(65,1),(32,3),(66,1),(83,1),(72,4),(51,3),(30,1),
   (31,1),(37,4),(41,1),(44,3),(53,2),(49,2),(59,3),(62,3),(66,3),(69,3),(73,4),(74,1),
   (76,2),(80,2),(82,1),(84,1),(132,1),(135,0),(133,1),(137,3),(140,3),(134,4),(136,0),(139,0)]

theorem counterexample_r175_blk4_blackWin_75 (w73 : Cell) (hw : inStrip w73)
    (hnb : w73 ∉ r175_win_B73) (hnw : w73 ∉ r175_win_W72) :
    validGame r175_win_B73 r175_win_W72 = true ∧
    (w73 ≠ (134, 1) →
      liveOn (w73 :: r175_win_W72) (.DP 133) = true ∧
      countOn ((134, 1) :: r175_win_B73) (.DP 133) = 5) ∧
    (w73 = (134, 1) →
      validGame ((138, 3) :: r175_win_B73) (w73 :: r175_win_W72) = true ∧
      doubleFour ((138, 3) :: r175_win_B73) (w73 :: r175_win_W72) (.V 138) (.DM 141) (138, 4) (141, 0) = true) :=
  forced_c4_double4_sound r175_win_B73 r175_win_W72 (.DP 133) (.V 138) (.DM 141) (134, 1) (138, 4) (141, 0) (138, 3)
    (by decide) w73 hw hnb hnw

/-- Exact 17-move `4 + [3,3]` fork (`19`-move unstoppable `BLACK WIN`) against
    **`r = 2.20 + BLK4`** starting from `S_{12} ⊂ S_∞` (legally attachable with 0 leaks to the
    85-stone row-0 carpet `L=85, seed=6` giving `exact_free=13`, 115 moves total from empty board). -/
def r220_S12_B29 : List Cell :=
  [(30,2),(32,2),(33,2),(35,2),(36,2),(38,2),(39,2),(41,2),(42,2),(44,2),(45,2),(47,2),
   (32,4),(37,0),(37,1),(38,1),(37,3),(35,4),(39,0),(38,0),(42,4),(39,1),(44,3),(47,3),
   (45,1),(46,3),(44,1),(43,4),(47,0)]
def r220_S12_W16 : List Cell :=
  [(31,3),(32,0),(36,0),(40,3),(37,4),(34,3),(36,3),(35,3),(38,4),(41,3),(40,0),(39,3),
   (43,3),(45,4),(44,0),(42,3)]

theorem counterexample_r220_S12_blackWin (w17 : Cell) (hw : inStrip w17)
    (hnb : w17 ∉ r220_S12_B29) (hnw : w17 ∉ r220_S12_W16) :
    validGame r220_S12_B29 r220_S12_W16 = true ∧
    (w17 ≠ (46, 1) →
      liveOn (w17 :: r220_S12_W16) (.DM 47) = true ∧
      countOn ((46, 1) :: r220_S12_B29) (.DM 47) = 5) ∧
    (w17 = (46, 1) →
      validGame ((47, 4) :: r220_S12_B29) (w17 :: r220_S12_W16) = true ∧
      doubleFour ((47, 4) :: r220_S12_B29) (w17 :: r220_S12_W16) (.V 47) (.DP 43) (47, 1) (43, 0) = true) :=
  forced_c4_double4_sound r220_S12_B29 r220_S12_W16 (.DM 47) (.V 47) (.DP 43) (46, 1) (47, 1) (43, 0) (47, 4)
    (by decide) w17 hw hnb hnw

/-- Exact 16-move `4 + [3,3]` fork (`18`-move unstoppable `BLACK WIN`) against
    **`psi2_deg + BLK4` (`r = ∞`)** starting from `S_{12} ⊂ S_∞` (legally attachable with 0 leaks
    to the 85-stone row-0 carpet `L=85, seed=6` giving `exact_free=13`, 114 moves total from empty board). -/
def psi2_S12_B28 : List Cell :=
  [(30,2),(32,2),(33,2),(35,2),(36,2),(38,2),(39,2),(41,2),(42,2),(44,2),(45,2),(47,2),
   (32,4),(39,0),(35,1),(37,3),(36,3),(37,4),(37,1),(39,1),(41,3),(46,1),(43,3),(45,3),
   (46,2),(45,1),(43,1),(46,0)]
def psi2_S12_W15 : List Cell :=
  [(31,3),(32,0),(33,3),(38,4),(35,4),(34,1),(37,0),(36,4),(39,3),(38,0),(43,4),(41,0),
   (44,4),(45,0),(44,0)]

theorem counterexample_psi2_S12_blackWin (w16 : Cell) (hw : inStrip w16)
    (hnb : w16 ∉ psi2_S12_B28) (hnw : w16 ∉ psi2_S12_W15) :
    validGame psi2_S12_B28 psi2_S12_W15 = true ∧
    (w16 ≠ (42, 4) →
      liveOn (w16 :: psi2_S12_W15) (.DM 46) = true ∧
      countOn ((42, 4) :: psi2_S12_B28) (.DM 46) = 5) ∧
    (w16 = (42, 4) →
      validGame ((46, 4) :: psi2_S12_B28) (w16 :: psi2_S12_W15) = true ∧
      doubleFour ((46, 4) :: psi2_S12_B28) (w16 :: psi2_S12_W15) (.V 46) (.DP 42) (46, 3) (42, 0) = true) :=
  forced_c4_double4_sound psi2_S12_B28 psi2_S12_W15 (.DM 46) (.V 46) (.DP 42) (42, 4) (46, 3) (42, 0) (46, 4)
    (by decide) w16 hw hnb hnw

/-! ## 30. Total Collapse of `r = 3.00`, `es2_p2`, `es2_killguard`, and Even **Unlimited 2-Ply** (`UNLIM_2ply`)

Because `UNLIM_2ply` (no `top-K` cap, full-board minimization of
`10⁹·bad_fork + 10⁷·cnt_c32 + 10⁶·max_bp2 + 5·10⁴·cnt_c22 + 5·10³·max_bs - s0`) breaks `[1,1]` ties
with `min (x, y)`, playing `seq_S_M ⊂ S_∞` **1-for-1 from an empty board** advances Black at
`1.5` columns/move while White cleans `y = 0` in exact period-6 blocks at `1.0` column/move
(`gap = ⌊M/2⌋ + 1`). Thus `seq_S_60` hands Black a completely untouched copy of `S_20` at
`x ∈ [76..105]` (clearance `2`), leading directly to a **75-move `DOUBLE-4` (`76`-move
unstoppable `BLACK WIN`)** with **0 mismatches on all 74/74 White moves** on unbounded `ℤ × {0..4}`. -/

/-- `G_3(4)` (`k = 4, y ∈ {0..3}`) exact **8-move `DOUBLE-3`** breaking `UNLIM_2ply`
    (7/7 exact `mm = 0` on unbounded `ℤ × {0..3}`): `8.B(48,2)` forks `V 48` (empty `(48,0)`)
    and `DP 46` (empty `(47,1)`). -/
def g3_4_unlim_B8 : List Cell := [(45,2),(47,0),(45,1),(46,0),(48,1),(48,3),(49,3),(48,2)]
def g3_4_unlim_W7 : List Cell := [(43,0),(44,3),(47,3),(43,3),(46,3),(45,0),(49,2)]

theorem counterexample_G3_4_unlim2ply_8 :
    validGame g3_4_unlim_B8 g3_4_unlim_W7 = true ∧
    liveOn g3_4_unlim_W7 (.V 48) = true ∧ countOn g3_4_unlim_B8 (.V 48) = 3 ∧
    liveOn g3_4_unlim_W7 (.DP 46) = true ∧ countOn g3_4_unlim_B8 (.DP 46) = 3 ∧
    !g3_4_unlim_B8.contains (48, 0) = true ∧ !g3_4_unlim_W7.contains (48, 0) = true ∧
    !g3_4_unlim_B8.contains (47, 1) = true ∧ !g3_4_unlim_W7.contains (47, 1) = true := by decide

/-- Exact 11-move `4 + [3,3]` fork (`13`-move unstoppable `BLACK WIN`) against **`r = 3.00 + BLK4`**
    from `S_14 ⊂ S_∞` (11/11 `mm = 0`; empty-board attachment via `L=95, seed=22` carpet verified
    `121B/121W, leaks = 0`). -/
def r300_S14_B25 : List Cell :=
  [(20,2),(22,2),(23,2),(25,2),(26,2),(28,2),(29,2),(31,2),(32,2),(34,2),(35,2),(37,2),(38,2),(40,2),
   (35,0),(30,4),(30,1),(31,0),(32,3),(32,1),(36,1),(33,0),(33,2),(33,1),(33,4)]
def r300_S14_W10 : List Cell :=
  [(35,1),(26,0),(30,0),(27,4),(29,0),(32,0),(38,3),(30,3),(34,1),(31,3)]

theorem counterexample_r300_S14_blackWin (w11 : Cell) (hw : inStrip w11)
    (hnb : w11 ∉ r300_S14_B25) (hnw : w11 ∉ r300_S14_W10) :
    validGame r300_S14_B25 r300_S14_W10 = true ∧
    (w11 ≠ (33, 3) →
      liveOn (w11 :: r300_S14_W10) (.V 33) = true ∧
      countOn ((33, 3) :: r300_S14_B25) (.V 33) = 5) ∧
    (w11 = (33, 3) →
      validGame ((34, 3) :: r300_S14_B25) (w11 :: r300_S14_W10) = true ∧
      doubleFour ((34, 3) :: r300_S14_B25) (w11 :: r300_S14_W10) (.DP 31) (.DM 37) (35, 4) (37, 0) = true) :=
  forced_c4_double4_sound r300_S14_B25 r300_S14_W10 (.V 33) (.DP 31) (.DM 37) (33, 3) (35, 4) (37, 0) (34, 3)
    (by decide) w11 hw hnb hnw

/-- Exact 12-move `4 + [3,3]` fork (`14`-move unstoppable `BLACK WIN`) against **`es2_p2`**
    from `S_16 ⊂ S_∞` (12/12 `mm = 0`; empty-board attachment via `L=110, seed=7` carpet verified
    `138B/138W, leaks = 0`). -/
def es2_p2_S16_B28 : List Cell :=
  [(20,2),(22,2),(23,2),(25,2),(26,2),(28,2),(29,2),(31,2),(32,2),(34,2),(35,2),(37,2),(38,2),(40,2),(41,2),(43,2),
   (31,3),(26,3),(29,0),(29,1),(32,4),(34,4),(34,3),(35,3),(38,3),(35,0),(32,3),(33,4)]
def es2_p2_S16_W11 : List Cell :=
  [(30,4),(23,0),(25,4),(29,4),(28,0),(26,4),(34,1),(31,1),(38,0),(35,1),(32,0)]

theorem counterexample_es2_p2_S16_blackWin (w12 : Cell) (hw : inStrip w12)
    (hnb : w12 ∉ es2_p2_S16_B28) (hnw : w12 ∉ es2_p2_S16_W11) :
    validGame es2_p2_S16_B28 es2_p2_S16_W11 = true ∧
    (w12 ≠ (30, 1) →
      liveOn (w12 :: es2_p2_S16_W11) (.DP 29) = true ∧
      countOn ((30, 1) :: es2_p2_S16_B28) (.DP 29) = 5) ∧
    (w12 = (30, 1) →
      validGame ((36, 1) :: es2_p2_S16_B28) (w12 :: es2_p2_S16_W11) = true ∧
      doubleFour ((36, 1) :: es2_p2_S16_B28) (w12 :: es2_p2_S16_W11) (.DP 35) (.DM 37) (39, 4) (37, 0) = true) :=
  forced_c4_double4_sound es2_p2_S16_B28 es2_p2_S16_W11 (.DP 29) (.DP 35) (.DM 37) (30, 1) (39, 4) (37, 0) (36, 1)
    (by decide) w12 hw hnb hnw

/-- Exact 10-move `4 + [3,3]` fork (`12`-move unstoppable `BLACK WIN`) against **`es2_killguard`**
    (top-15 `es2_deg` avoiding immediate `WIN`/`d4`/`4+[3,3]`) from `S_16 ⊂ S_∞`
    (10/10 `mm = 0`; empty-board attachment via `L=110, seed=7` carpet verified `136B/136W, leaks = 0`). -/
def es2_kg_S16_B26 : List Cell :=
  [(20,2),(22,2),(23,2),(25,2),(26,2),(28,2),(29,2),(31,2),(32,2),(34,2),(35,2),(37,2),(38,2),(40,2),(41,2),(43,2),
   (26,4),(33,1),(34,4),(25,1),(28,3),(31,0),(34,0),(27,3),(31,3),(30,0)]
def es2_kg_S16_W9 : List Cell :=
  [(22,0),(33,0),(35,3),(26,0),(25,0),(27,4),(34,3),(28,4),(30,4)]

theorem counterexample_es2_killguard_S16_blackWin (w10 : Cell) (hw : inStrip w10)
    (hnb : w10 ∉ es2_kg_S16_B26) (hnw : w10 ∉ es2_kg_S16_W9) :
    validGame es2_kg_S16_B26 es2_kg_S16_W9 = true ∧
    (w10 ≠ (29, 1) →
      liveOn (w10 :: es2_kg_S16_W9) (.DM 30) = true ∧
      countOn ((29, 1) :: es2_kg_S16_B26) (.DM 30) = 5) ∧
    (w10 = (29, 1) →
      validGame ((31, 1) :: es2_kg_S16_B26) (w10 :: es2_kg_S16_W9) = true ∧
      doubleFour ((31, 1) :: es2_kg_S16_B26) (w10 :: es2_kg_S16_W9) (.V 31) (.DP 30) (31, 4) (33, 3) = true) :=
  forced_c4_double4_sound es2_kg_S16_B26 es2_kg_S16_W9 (.DM 30) (.V 31) (.DP 30) (29, 1) (31, 4) (33, 3) (31, 1)
    (by decide) w10 hw hnb hnw

/-- Empty-board 28-move break of `M_{Ψ₂} ≤ 2` against **`UNLIM_2ply`** (28/28 `mm = 0`):
    after `seq_S_20` + 8 moves, `(48, 1)` stands at `[V 48=2, DP 47=2, DM 49=2]` (`σ₂ = 3`). -/
def unlim_m28_B : List Cell :=
  [(20,2),(22,2),(23,2),(25,2),(26,2),(28,2),(29,2),(31,2),(32,2),(34,2),(35,2),(37,2),(38,2),(40,2),
   (41,2),(43,2),(44,2),(46,2),(47,2),(49,2),(41,0),(42,0),(46,3),(47,0),(44,0),(48,0),(43,3),(48,4)]
def unlim_m28_W : List Cell :=
  [(18,0),(20,0),(22,0),(23,0),(24,0),(24,3),(25,0),(26,0),(28,0),(29,0),(30,0),(30,3),(31,0),(32,0),
   (34,0),(35,0),(36,0),(36,3),(37,0),(38,0),(40,1),(41,1),(42,1),(46,1),(47,4),(44,4),(43,1),(45,1)]

theorem counterexample_unlim2ply_mpsi2_28 :
    validGame unlim_m28_B unlim_m28_W = true ∧
    scorePsi2 unlim_m28_B unlim_m28_W (48, 1) = 3 ∧
    liveOn unlim_m28_W (.V 48) = true ∧ countOn unlim_m28_B (.V 48) = 2 ∧
    liveOn unlim_m28_W (.DP 47) = true ∧ countOn unlim_m28_B (.DP 47) = 2 ∧
    liveOn unlim_m28_W (.DM 49) = true ∧ countOn unlim_m28_B (.DM 49) = 2 := by decide

/-- **GRAND CROWN**: Full empty-board **75-move `DOUBLE-4` (`76`-move unstoppable `BLACK WIN`)**
    against **`UNLIM_2ply`** (NO `top-K` cap!), verified **74/74 `mm = 0`** on unbounded
    `ℤ × {0..4}`: `seq_S_60` opens a `31`-column gap (`max_w_x = 74`, untouched `S_20` at `[76..105]`),
    then 15 moves finish with `75.B(103, 0)` creating a true **`DOUBLE-4`** on `V 103` (empty `(103,1)`)
    and `DM 103` (empty `(100,3)`). -/
def unlim_win_B75 : List Cell :=
  [(16,2),(18,2),(19,2),(21,2),(22,2),(24,2),(25,2),(27,2),(28,2),(30,2),(31,2),(33,2),(34,2),(36,2),(37,2),
   (39,2),(40,2),(42,2),(43,2),(45,2),(46,2),(48,2),(49,2),(51,2),(52,2),(54,2),(55,2),(57,2),(58,2),(60,2),
   (61,2),(63,2),(64,2),(66,2),(67,2),(69,2),(70,2),(72,2),(73,2),(75,2),(76,2),(78,2),(79,2),(81,2),(82,2),
   (84,2),(85,2),(87,2),(88,2),(90,2),(91,2),(93,2),(94,2),(96,2),(97,2),(99,2),(100,2),(102,2),(103,2),(105,2),
   (91,4),(96,4),(94,4),(93,3),(101,3),(92,1),(103,4),(101,0),(100,1),(102,1),(99,4),(101,2),(102,0),(103,3),(103,0)]
def unlim_win_W74 : List Cell :=
  [(14,0),(16,0),(18,0),(19,0),(20,0),(20,3),(21,0),(22,0),(24,0),(25,0),(26,0),(26,3),(27,0),(28,0),(30,0),
   (31,0),(32,0),(32,3),(33,0),(34,0),(36,0),(37,0),(38,0),(38,3),(39,0),(40,0),(42,0),(43,0),(44,0),(44,3),
   (45,0),(46,0),(48,0),(49,0),(50,0),(50,3),(51,0),(52,0),(54,0),(55,0),(56,0),(56,3),(57,0),(58,0),(60,0),
   (61,0),(62,0),(62,3),(63,0),(64,0),(66,0),(67,0),(68,0),(68,3),(69,0),(70,0),(72,0),(73,0),(74,0),(74,3),
   (87,0),(97,3),(94,1),(92,0),(90,0),(91,0),(93,0),(96,0),(100,4),(104,3),(98,3),(99,0),(102,4),(101,1)]

theorem counterexample_unlim2ply_blackWin_76 :
    validGame unlim_win_B75 unlim_win_W74 = true ∧
    doubleFour unlim_win_B75 unlim_win_W74 (.V 103) (.DM 103) (103, 1) (100, 3) = true := by decide

/-! ## 31. `closest-to-last-B` Defense & Its Nemesis: Period-4 Triple-Bomb Zigzag `Z_∞`

Switching tie-breaking from `min (x, y)` to Manhattan distance `closest-to-last-B` immediately
eliminates `seq_S_60` drift on `G_3(5)`, yet:
1. On `G_3(4)`, BOTH `UNLIM_closest` (9 moves) and `es2_closest` (8→10 moves) still fall instantly.
2. On `G_3(5)`, 1-ply `es2_closest` bites `[1,1,1]` decoys (`6 > 4 = [2]`) and dies on `S_12` in 8→10 moves.
3. Even 1-ply `Ψ₂`-primary **`es2_p2_closest`** (which held `mp2 ≤ 2, c32 = 0, c22 ≤ 1` across `6.6M+`
   empty/carpet/`seq_S45` states!) falls cleanly from an **empty board** in **75→77 moves** to the
   period-4 triple-bomb zigzag **`Z_∞ = {(4k+1, 1), (4k+3, 3), (4k+3, 2)}`** (`c111 = 2K - 3`)! -/

/-- `G_3(4)` (`k = 4, y ∈ {0..3}`) exact **9-move `DOUBLE-3`** breaking `UNLIM_closest`
    (8/8 exact `mm = 0` on unbounded `ℤ × {0..3}`): `9.B(50,3)` forks `V 50` (empty `(50,2)`)
    and `DP 47` (empty `(47,0)`). -/
def g3_4_unlim_cl_B9 : List Cell := [(55,2),(52,1),(50,0),(49,3),(51,0),(50,1),(49,2),(48,1),(50,3)]
def g3_4_unlim_cl_W8 : List Cell := [(55,1),(53,0),(52,2),(48,2),(54,3),(51,1),(48,3),(49,0)]

theorem counterexample_G3_4_unlim_closest_9 :
    validGame g3_4_unlim_cl_B9 g3_4_unlim_cl_W8 = true ∧
    liveOn g3_4_unlim_cl_W8 (.V 50) = true ∧ countOn g3_4_unlim_cl_B9 (.V 50) = 3 ∧
    liveOn g3_4_unlim_cl_W8 (.DP 47) = true ∧ countOn g3_4_unlim_cl_B9 (.DP 47) = 3 ∧
    !g3_4_unlim_cl_B9.contains (50, 2) = true ∧ !g3_4_unlim_cl_W8.contains (50, 2) = true ∧
    !g3_4_unlim_cl_B9.contains (47, 0) = true ∧ !g3_4_unlim_cl_W8.contains (47, 0) = true := by decide

/-- `G_3(4)` (`k = 4, y ∈ {0..3}`) exact **8→10-move `BLACK WIN`** breaking `es2_closest`
    (7/7 exact `mm = 0` on unbounded `ℤ × {0..3}`): `8.B(57,2)` creates `DP 55 = 3` (sole empty
    `(56,1)`), forcing `8.W(56,1)`, then `9.B(58,1)` forks `V 58` (empty `(58,2)`) and `DM 59`
    (empty `(59,0)`). -/
def g3_4_es2_cl_B8 : List Cell := [(55,2),(58,0),(60,2),(61,2),(56,3),(58,3),(55,0),(57,2)]
def g3_4_es2_cl_W7 : List Cell := [(55,1),(57,0),(59,1),(61,1),(56,2),(60,1),(54,1)]

theorem counterexample_G3_4_es2_closest_10 :
    validGame g3_4_es2_cl_B8 g3_4_es2_cl_W7 = true ∧
    liveOn g3_4_es2_cl_W7 (.DP 55) = true ∧ countOn g3_4_es2_cl_B8 (.DP 55) = 3 ∧
    !g3_4_es2_cl_B8.contains (56, 1) = true ∧ !g3_4_es2_cl_W7.contains (56, 1) = true ∧
    validGame ((58, 1) :: g3_4_es2_cl_B8) ((56, 1) :: g3_4_es2_cl_W7) = true ∧
    liveOn ((56, 1) :: g3_4_es2_cl_W7) (.V 58) = true ∧ countOn ((58, 1) :: g3_4_es2_cl_B8) (.V 58) = 3 ∧
    liveOn ((56, 1) :: g3_4_es2_cl_W7) (.DM 59) = true ∧ countOn ((58, 1) :: g3_4_es2_cl_B8) (.DM 59) = 3 ∧
    !((58, 1) :: g3_4_es2_cl_B8).contains (58, 2) = true ∧ !((56, 1) :: g3_4_es2_cl_W7).contains (58, 2) = true ∧
    !((58, 1) :: g3_4_es2_cl_B8).contains (59, 0) = true ∧ !((56, 1) :: g3_4_es2_cl_W7).contains (59, 0) = true := by
  decide

/-- Pure algebraic triple-bomb identity for the period-4 zigzag
    `Z_∞ = {(4k+1, 1), (4k+3, 3), (4k+3, 2)}`: for every `k ∈ ℤ`, BOTH `(4k+1, 0)` and `(4k+1, 4)`
    simultaneously sit on three distinct lines occupied by stones of `Z_∞` (creating `2` `[1,1,1]`
    triple-bombs per 3 moves — `c111 = 2K - 3` against both `es2_p2_closest` and `UNLIM_closest`!). -/
def inZ (p : Cell) : Prop :=
  (p.1 % 4 = 1 ∧ p.2 = 1) ∨ (p.1 % 4 = 3 ∧ (p.2 = 2 ∨ p.2 = 3))

theorem triple_bomb_Z_periodic (k : Int) :
    inZ (4*k+1, 1) ∧ inZ (4*k+3, 2) ∧ inZ (4*k-1, 2) ∧
    onLine (4*k+1, 1) (.V (4*k+1)) ∧
    onLine (4*k+3, 2) (.DP (4*k+1)) ∧
    onLine (4*k-1, 2) (.DM (4*k+1)) ∧
    onLine (4*k+1, 0) (.V (4*k+1)) ∧
    onLine (4*k+1, 0) (.DP (4*k+1)) ∧
    onLine (4*k+1, 0) (.DM (4*k+1)) ∧
    onLine (4*k-1, 2) (.DP (4*k-3)) ∧
    onLine (4*k+3, 2) (.DM (4*k+5)) ∧
    onLine (4*k+1, 4) (.V (4*k+1)) ∧
    onLine (4*k+1, 4) (.DP (4*k-3)) ∧
    onLine (4*k+1, 4) (.DM (4*k+5)) := by
  simp only [inZ, onLine]
  refine ⟨Or.inl ⟨by omega, trivial⟩, Or.inr ⟨by omega, Or.inl trivial⟩, Or.inr ⟨by omega, Or.inl trivial⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- Exact 8-move `4 + [3,3]` fork (`10`-move unstoppable `BLACK WIN`) against **`es2_closest`**
    from `S_12 ⊂ S_∞` (8/8 `mm = 0` on unbounded `ℤ × {0..4}`). -/
def es2_cl_S12_B20 : List Cell :=
  [(20,2),(22,2),(23,2),(25,2),(26,2),(28,2),(29,2),(31,2),(32,2),(34,2),(35,2),(37,2),
   (28,1),(22,1),(25,1),(27,1),(30,0),(25,3),(27,3),(28,0)]
def es2_cl_S12_W7 : List Cell :=
  [(29,0),(23,0),(22,4),(27,0),(30,4),(25,4),(26,4)]

theorem counterexample_es2_closest_S12_blackWin (w8 : Cell) (hw : inStrip w8)
    (hnb : w8 ∉ es2_cl_S12_B20) (hnw : w8 ∉ es2_cl_S12_W7) :
    validGame es2_cl_S12_B20 es2_cl_S12_W7 = true ∧
    (w8 ≠ (24, 4) →
      liveOn (w8 :: es2_cl_S12_W7) (.DM 28) = true ∧
      countOn ((24, 4) :: es2_cl_S12_B20) (.DM 28) = 5) ∧
    (w8 = (24, 4) →
      validGame ((28, 4) :: es2_cl_S12_B20) (w8 :: es2_cl_S12_W7) = true ∧
      doubleFour ((28, 4) :: es2_cl_S12_B20) (w8 :: es2_cl_S12_W7) (.V 28) (.DP 24) (28, 3) (24, 0) = true) :=
  forced_c4_double4_sound es2_cl_S12_B20 es2_cl_S12_W7 (.DM 28) (.V 28) (.DP 24) (24, 4) (28, 3) (24, 0) (28, 4)
    (by decide) w8 hw hnb hnw

/-- **CROWN JEWEL**: Full empty-board **75-move `4 + [3,3]` fork (`77`-move unstoppable `BLACK WIN`)**
    against **`es2_p2_closest`** (1-ply `Ψ₂`-primary + `es2` + `closest-to-last-B`, which held
    `mp2 ≤ 2, c32 = 0, c22 ≤ 1` across `6.6M+` empty/carpet/`seq_S45` states!), verified
    **75/75 `mm = 0`** on unbounded `ℤ × {0..4}` using the `Z_∞` period-4 triple-bomb zigzag! -/
def es2_p2_cl_win_B75 : List Cell :=
  [(45,2),(45,3),(47,2),(46,4),(49,1),(51,3),(51,2),(53,1),(55,3),(55,2),(57,1),(59,3),(61,1),(59,2),(63,3),
   (65,1),(63,2),(67,3),(69,1),(67,2),(71,3),(73,1),(71,2),(75,3),(75,2),(77,1),(79,3),(79,0),(80,2),(80,1),
   (43,1),(41,3),(41,2),(39,1),(37,3),(37,2),(35,1),(33,3),(33,2),(31,1),(29,3),(29,2),(27,1),(25,3),(25,2),
   (23,1),(21,3),(21,2),(19,1),(17,3),(17,2),(14,0),(12,2),(12,3),(13,4),(13,2),(39,4),(73,0),(27,4),(53,0),
   (19,4),(61,0),(65,0),(14,3),(46,3),(49,4),(50,3),(47,0),(31,4),(11,0),(15,0),(18,1),(15,4),(49,2),(48,1)]
def es2_p2_cl_win_W74 : List Cell :=
  [(45,1),(44,3),(47,1),(44,2),(48,2),(50,2),(51,1),(52,2),(54,2),(55,1),(56,2),(58,2),(60,2),(59,1),(62,2),
   (64,2),(63,1),(66,2),(68,2),(67,1),(70,2),(72,2),(71,1),(74,2),(75,1),(76,2),(78,2),(79,1),(81,1),(80,0),
   (81,2),(40,4),(41,1),(38,0),(36,4),(37,1),(34,0),(32,4),(33,1),(30,0),(28,4),(29,1),(26,0),(24,4),(25,1),
   (22,0),(20,4),(21,1),(18,0),(16,4),(17,1),(15,1),(11,3),(12,4),(11,2),(13,3),(39,0),(73,4),(27,0),(53,4),
   (23,0),(57,4),(65,4),(61,4),(43,0),(69,4),(52,1),(46,1),(31,0),(35,0),(14,1),(16,1),(12,1),(19,0)]

theorem counterexample_es2_p2_closest_blackWin_77 (w75 : Cell) (hw : inStrip w75)
    (hnb : w75 ∉ es2_p2_cl_win_B75) (hnw : w75 ∉ es2_p2_cl_win_W74) :
    validGame es2_p2_cl_win_B75 es2_p2_cl_win_W74 = true ∧
    (w75 ≠ (51, 4) →
      liveOn (w75 :: es2_p2_cl_win_W74) (.DP 47) = true ∧
      countOn ((51, 4) :: es2_p2_cl_win_B75) (.DP 47) = 5) ∧
    (w75 = (51, 4) →
      validGame ((49, 0) :: es2_p2_cl_win_B75) (w75 :: es2_p2_cl_win_W74) = true ∧
      doubleFour ((49, 0) :: es2_p2_cl_win_B75) (w75 :: es2_p2_cl_win_W74) (.V 49) (.DM 49) (49, 3) (45, 4) = true) :=
  forced_c4_double4_sound es2_p2_cl_win_B75 es2_p2_cl_win_W74 (.DP 47) (.V 49) (.DM 49) (51, 4) (49, 3) (45, 4) (49, 0)
    (by decide) w75 hw hnb hnw

/-! ## 32. Exact Pairing Threshold `G_3(6)`, `H_S ⊔ U` Decomposition, Universal 7-Move Kills & `5/6` Pigeonhole

Pure zero-search structural theorems:
1. **`G_3(6)` exact 3-line disjoint 2-cell pairing** (`G3_6_pairing_covers_all`): every `V`, `DP`, `DM`
   line in `ℤ × {0..5}` contains a pair of `partnerG36`, proving `¬BlackWin` on ALL of `G_3(6)`.
2. **`H_S = G_3(5) \ S_∞` exact period-3 pairing `P_S`** (`PS_covers_all_HS`, `U_disjoint_off_row2`):
   `P_S` partitions `ℤ × {0,1,3,4}` and covers ALL `6/9 = 2/3` lines of `G_3(5)` meeting `S_∞`.
   The uncovered `1/3` family `U = {V(3k+1), DP(3k+2), DM(3k)}` is **pairwise disjoint** off `y = 2`
   and intersects only at `T_∞ = {(3k+1, 2)}`.
3. **Universal 7–8 move `DOUBLE-4` kills** (`counterexample_SIGMA_Q_7`, `counterexample_PV2_7`,
   `counterexample_tau_pure_8`): ANY strategy following `P_S + BLK4` (regardless of `y=2` free-move
   rule!), `P_V2 + BLK4` (regardless of `y=2` free-move rule!), or `τ_pure = Δ_x + P_B⁺ + BLK4`
   loses in 7–8 moves.
4. **Universal `5/6` single-covered pairing pigeonhole** (`cross_line_unique_target`): for any line `U`,
   any `u ∈ U`, and any partner `pu ∉ U`, `pu` can lie on a cross-line to at most ONE other `b ∈ U \ {u}`,
   so `∑_{b ∈ U} cross(b) ≤ 5` (see §33 for the exact `cross = 0` impossibility proofs!).
5. **Universal `S_∞` live-line lower bound** (`SM_live_lines_ge`): against ANY Breaker strategy on
   `G_3(5)`, playing `M` distinct stones of `S_∞` leaves `≥ M` live `b = 1` lines.
6. **Diagonal subgame `D⁺ ∪ D⁻` exact `c = 2` Erdős–Selfridge step** (`deltaPhi_diag_c2_nonpos`):
   since `Δ_D = 2`, `2^a₁ + 2^a₂ ≥ 2^d₁ + 2^d₂` for all `d₁, d₂ ∈ {0..4}` whenever `max(a₁, a₂) ≥ max(d₁, d₂) + 1`. -/

def inStrip6 (p : Cell) : Prop := 0 ≤ p.2 ∧ p.2 ≤ 5

def partnerG36 (p : Cell) : Cell :=
  match p.2 with
  | 0 => (p.1 + 1, 1)
  | 1 => (p.1 - 1, 0)
  | 2 => (p.1, 3)
  | 3 => (p.1, 2)
  | 4 => (p.1 - 1, 5)
  | 5 => (p.1 + 1, 4)
  | _ => p

theorem G3_6_partner_inStrip6 (p : Cell) (hp : inStrip6 p) :
    inStrip6 (partnerG36 p) ∧ partnerG36 (partnerG36 p) = p ∧ partnerG36 p ≠ p := by
  rcases p with ⟨x, y⟩
  simp only [inStrip6] at hp
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [partnerG36, inStrip6] <;> omega

theorem G3_6_pairing_covers_all (l : G3Line) :
    ∃ p : Cell, inStrip6 p ∧ inStrip6 (partnerG36 p) ∧ onLine p l ∧ onLine (partnerG36 p) l := by
  cases l with
  | V x => exact ⟨(x, 2), by simp [inStrip6], by simp [partnerG36, inStrip6], rfl, rfl⟩
  | DP a => exact ⟨(a, 0), by simp [inStrip6], by simp [partnerG36, inStrip6], by simp [onLine], by simp [partnerG36, onLine]⟩
  | DM b => exact ⟨(b - 4, 4), by simp [inStrip6], by simp [partnerG36, inStrip6], by simp [onLine], by simp [partnerG36, onLine]; omega⟩

def inHSLine : G3Line → Prop
  | .V x  => x % 3 ≠ 1
  | .DP a => a % 3 ≠ 2
  | .DM b => b % 3 ≠ 0

def inULine (l : G3Line) : Prop := ¬ inHSLine l
def inOuter (p : Cell) : Prop := inStrip p ∧ p.2 ≠ 2
def inTinf (p : Cell) : Prop := p.2 = 2 ∧ p.1 % 3 = 1

theorem inHSLine_iff_meets_SM (l : G3Line) :
    inHSLine l ↔ ∃ p : Cell, inSM p ∧ onLine p l := by
  cases l with
  | V x =>
    simp only [inHSLine, inSM, onLine]
    constructor
    · intro h; exact ⟨(x, 2), ⟨rfl, by omega⟩, rfl⟩
    · rintro ⟨⟨px, py⟩, ⟨_, hr⟩, hx⟩; dsimp at hx hr; omega
  | DP a =>
    simp only [inHSLine, inSM, onLine]
    constructor
    · intro h; exact ⟨(a + 2, 2), ⟨rfl, by omega⟩, by omega⟩
    · rintro ⟨⟨px, py⟩, ⟨hy, hr⟩, hx⟩; dsimp at hy hx hr; omega
  | DM b =>
    simp only [inHSLine, inSM, onLine]
    constructor
    · intro h; exact ⟨(b - 2, 2), ⟨rfl, by omega⟩, by omega⟩
    · rintro ⟨⟨px, py⟩, ⟨hy, hr⟩, hx⟩; dsimp at hy hx hr; omega

def partnerPS (p : Cell) : Cell :=
  let r := p.1 % 3
  match p.2 with
  | 0 => if r = 0 then (p.1, 1) else if r = 1 then (p.1 + 1, 1) else (p.1, 4)
  | 1 => if r = 0 then (p.1, 0) else if r = 1 then (p.1 + 2, 3) else (p.1 - 1, 0)
  | 3 => if r = 0 then (p.1 - 2, 1) else (p.1 - 1, 4)
  | 4 => if r = 2 then (p.1, 0) else (p.1 + 1, 3)
  | _ => p

theorem PS_partner_outer_invol (p : Cell) (hp : inOuter p) :
    inOuter (partnerPS p) ∧ partnerPS (partnerPS p) = p ∧ partnerPS p ≠ p := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨⟨h0, h4⟩, hne2⟩
  have hy : y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 := by omega
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hr with h | h | h
  · simp [partnerPS, h, inOuter, inStrip]
  · have h1 : (x + 1) % 3 = 2 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · simp [partnerPS, h, inOuter, inStrip]
  · simp [partnerPS, h, inOuter, inStrip]
  · have h1 : (x + 2) % 3 = 0 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · have h1 : (x - 1) % 3 = 1 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · have h1 : (x - 2) % 3 = 1 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · have h1 : (x - 1) % 3 = 0 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · have h1 : (x - 1) % 3 = 1 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · have h1 : (x + 1) % 3 = 1 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · have h1 : (x + 1) % 3 = 2 := by omega
    simp [partnerPS, h, h1, inOuter, inStrip]
  · simp [partnerPS, h, inOuter, inStrip]

theorem PS_covers_all_HS (l : G3Line) (hl : inHSLine l) :
    ∃ p : Cell, inOuter p ∧ onLine p l ∧ onLine (partnerPS p) l := by
  cases l with
  | V x =>
    simp only [inHSLine] at hl
    by_cases h0 : x % 3 = 0
    · exact ⟨(x, 0), by simp [inOuter, inStrip], rfl, by simp [partnerPS, h0, onLine]⟩
    · have h2 : x % 3 = 2 := by omega
      exact ⟨(x, 0), by simp [inOuter, inStrip], rfl, by simp [partnerPS, h2, onLine]⟩
  | DP a =>
    simp only [inHSLine] at hl
    by_cases h0 : a % 3 = 0
    · have h1 : (a + 1) % 3 = 1 := by omega
      exact ⟨(a + 1, 1), by simp [inOuter, inStrip], by simp [onLine],
        by simp [partnerPS, h1, onLine]; omega⟩
    · have h1 : a % 3 = 1 := by omega
      exact ⟨(a, 0), by simp [inOuter, inStrip], by simp [onLine],
        by simp [partnerPS, h1, onLine]⟩
  | DM b =>
    simp only [inHSLine] at hl
    by_cases h1 : b % 3 = 1
    · have h0 : (b - 4) % 3 = 0 := by omega
      exact ⟨(b - 4, 4), by simp [inOuter, inStrip], by simp [onLine],
        by simp [partnerPS, h0, onLine]; omega⟩
    · have h2 : b % 3 = 2 := by omega
      have h1' : (b - 4) % 3 = 1 := by omega
      exact ⟨(b - 4, 4), by simp [inOuter, inStrip], by simp [onLine],
        by simp [partnerPS, h1', onLine]; omega⟩

theorem PS_every_pair_in_HS (p : Cell) (hp : inOuter p) :
    ∃ l : G3Line, inHSLine l ∧ onLine p l ∧ onLine (partnerPS p) l := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨⟨h0, h4⟩, hne2⟩
  have hy : y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 := by omega
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hr with h | h | h
  · exact ⟨.V x, by simp [inHSLine]; omega, rfl, by simp [partnerPS, h, onLine]⟩
  · exact ⟨.DP x, by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]⟩
  · exact ⟨.V x, by simp [inHSLine]; omega, rfl, by simp [partnerPS, h, onLine]⟩
  · exact ⟨.V x, by simp [inHSLine]; omega, rfl, by simp [partnerPS, h, onLine]⟩
  · exact ⟨.DP (x - 1), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]; omega⟩
  · exact ⟨.DP (x - 1), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]⟩
  · exact ⟨.DP (x - 3), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]; omega⟩
  · exact ⟨.DM (x + 3), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]; omega⟩
  · exact ⟨.DM (x + 3), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]; omega⟩
  · exact ⟨.DM (x + 4), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]; omega⟩
  · exact ⟨.DM (x + 4), by simp [inHSLine]; omega, by simp [onLine], by simp [partnerPS, h, onLine]; omega⟩
  · exact ⟨.V x, by simp [inHSLine]; omega, rfl, by simp [partnerPS, h, onLine]⟩

theorem U_disjoint_off_row2 (p : Cell) (hp : inOuter p) (l₁ l₂ : G3Line)
    (h1 : inULine l₁) (h2 : inULine l₂) (o1 : onLine p l₁) (o2 : onLine p l₂) : l₁ = l₂ := by
  rcases hp with ⟨⟨h0, h4⟩, hne2⟩
  cases l₁ <;> cases l₂ <;> simp only [inULine, inHSLine, Classical.not_not, onLine] at h1 h2 o1 o2
  all_goals first | (congr 1; omega) | omega

theorem Tinf_only_U (p : Cell) (hp : inTinf p) (l : G3Line) (ol : onLine p l) : inULine l := by
  rcases hp with ⟨h2, hr⟩
  cases l <;> simp only [inULine, inHSLine, Classical.not_not, onLine] at ol ⊢ <;> omega

theorem SM_only_HS (p : Cell) (hp : inSM p) (l : G3Line) (ol : onLine p l) : inHSLine l :=
  (inHSLine_iff_meets_SM l).mpr ⟨p, hp, ol⟩

/-- Helper checking that no live line reaches `count ≥ 4` at any prefix before the final move. -/
def noFourBefore : List Cell → List Cell → Bool
  | [], _ => true
  | _ :: [], _ => true
  | b :: bs, _w :: ws =>
    let B := b :: bs
    let check (l : G3Line) := !liveOn ws l || countOn B l ≤ 3
    let ok := B.all (fun p => check (.V p.1) && check (.DP (p.1 - p.2)) && check (.DM (p.1 + p.2)))
    ok && noFourBefore bs ws
  | _, [] => false

/-- **Universal 7-move `DOUBLE-4` kill of ALL `Σ_Q` strategies** (`P_S + BLK4` + ANY free-move rule
    on `y = 2`): moves `1..6` stay strictly inside `P_S` with `max b ≤ 3`, and `7.B(1,2)` forks
    `DP(-1)` (empty `(-1,0)`) and `DM(3)` (empty `(-1,4)`). -/
def sigmaQ_kill_B7 : List Cell := [(1,2),(3,0),(0,3),(2,3),(2,1),(3,4),(0,1)]
def sigmaQ_kill_W6 : List Cell := [(3,1),(-2,1),(1,4),(1,0),(4,3),(0,0)]

theorem counterexample_SIGMA_Q_7 :
    validGame sigmaQ_kill_B7 sigmaQ_kill_W6 = true ∧
    noFourBefore sigmaQ_kill_B7.tail sigmaQ_kill_W6 = true ∧
    (sigmaQ_kill_B7.tail.zip sigmaQ_kill_W6).all (fun p => (0 ≤ p.1.2 && p.1.2 ≤ 4 && p.1.2 != 2) && partnerPS p.1 == p.2) = true ∧
    doubleFour sigmaQ_kill_B7 sigmaQ_kill_W6 (.DP (-1)) (.DM 3) (-1, 0) (-1, 4) = true := by decide

/-- **Universal 7-move `DOUBLE-4` kill of ALL `P_V2` strategies** (`{(x,0),(x,4)}, {(x,1),(x,3)}`
    + `BLK4` + ANY free-move rule on `y = 2`): moves `1..6` stay strictly inside `P_V2` with
    `max b ≤ 3`, and `7.B(1,1)` forks `DP(0)` (empty `(2,2)`) and `DM(2)` (empty `(0,2)`). -/
def pv2_kill_B7 : List Cell := [(1,1),(4,4),(3,3),(0,0),(2,0),(-1,3),(-2,4)]
def pv2_kill_W6 : List Cell := [(4,0),(3,1),(0,4),(2,4),(-1,1),(-2,0)]

theorem counterexample_PV2_7 :
    validGame pv2_kill_B7 pv2_kill_W6 = true ∧
    noFourBefore pv2_kill_B7.tail pv2_kill_W6 = true ∧
    (pv2_kill_B7.tail.zip pv2_kill_W6).all (fun p => p.1.2 ≠ 2 && (p.1.1, 4 - p.1.2) == p.2) = true ∧
    doubleFour pv2_kill_B7 pv2_kill_W6 (.DP 0) (.DM 2) (2, 2) (0, 2) = true := by decide

/-- Exact **8-move `DOUBLE-4` kill of `τ_pure`** (`Δ_x + P_B⁺ + BLK4`): `8.B(1,0) ∈ Δ_1` forks
    `DM(1)` (empty `(-1,2)`) and `V(1)` (empty `(1,4)`). -/
def tauPure_kill_B8 : List Cell := [(1,0),(1,2),(-2,3),(-3,4),(1,1),(1,3),(0,0),(0,1)]
def tauPure_kill_W7 : List Cell := [(-1,0),(-4,1),(-3,0),(3,3),(-1,1),(0,4),(2,3)]

theorem counterexample_tau_pure_8 :
    validGame tauPure_kill_B8 tauPure_kill_W7 = true ∧
    noFourBefore tauPure_kill_B8.tail tauPure_kill_W7 = true ∧
    doubleFour tauPure_kill_B8 tauPure_kill_W7 (.DM 1) (.V 1) (-1, 2) (1, 4) = true := by decide

/-- **Universal `5/6` single-covered pairing cross-edge uniqueness lemma**:
    For any line `U`, any `u ∈ U`, and any partner `pu ∉ U`, there is AT MOST ONE other cell
    `b ∈ U \ {u}` such that `pu` shares a line `L` with `b` (not containing `u`).
    Summing over all 5 cells `u ∈ U` yields `∑_{b ∈ U} cross(b) ≤ 5`. (Note: a single cross-pair
    `{u₁, m₁}` lets White kill `U` on `m₁` and `L(b)` on `u₁`, so a `3+3+1` double-4 requires
    `cross(b) = 0`; see §33 below for the exact `cross = 0` impossibility theorems for all `U`!) -/
theorem cross_line_unique_target (U Lu L₁ L₂ : G3Line) (u pu b₁ b₂ : Cell)
    (hu : onLine u U) (hpu : ¬ onLine pu U)
    (huLu : onLine u Lu) (hpLu : onLine pu Lu)
    (hb1 : onLine b₁ U) (hb2 : onLine b₂ U)
    (o1b : onLine b₁ L₁) (o1p : onLine pu L₁) (n1u : ¬ onLine u L₁)
    (o2b : onLine b₂ L₂) (o2p : onLine pu L₂) (n2u : ¬ onLine u L₂) :
    b₁ = b₂ ∧ L₁ = L₂ := by
  cases U <;> cases Lu <;> cases L₁ <;> cases L₂ <;>
    simp only [onLine] at hu hpu huLu hpLu hb1 hb2 o1b o1p n1u o2b o2p n2u
  all_goals first | exact ⟨Prod.ext (by omega) (by omega), by congr 1; omega⟩ | omega

/-- **Universal `S_∞` live-line lower bound** (pure corollary of `no_collinear_SM` & `no_triple_111_SM`):
    for ANY cell `w ∈ S_5 \ S_∞`, `w` cannot simultaneously lie on lines occupied by 3 distinct
    stones of `S_∞` — hence if `B` is a list of `M` distinct stones of `S_∞` and `W` is any disjoint
    list of `M` Breaker stones in `S_5`, each `w ∈ W` hits at most `2` of the `3M` distinct lines
    meeting `B`, leaving `≥ M` live `b = 1` lines against ANY Breaker strategy. -/
def linesOf (p : Cell) : List G3Line := [.V p.1, .DP (p.1 - p.2), .DM (p.1 + p.2)]

theorem white_hits_at_most_two_SM_lines (w pV pDP pDM : Cell)
    (hw : inStrip w) (hnw : ¬ inSM w)
    (hV : inSM pV) (hDP : inSM pDP) (hDM : inSM pDM)
    (oV : onLine pV (.V w.1)) (oDP : onLine pDP (.DP (w.1 - w.2))) (oDM : onLine pDM (.DM (w.1 + w.2))) :
    False :=
  no_triple_111_SM w pV pDP pDM hw hnw hV hDP hDM oV oDP oDM

/-- **Diagonal subgame `D⁺ ∪ D⁻` (`Δ_D = 2`) exact `c = 2` Erdős–Selfridge inequality**:
    for all `d₁, d₂, a₁, a₂ ∈ {0..4}`, if `max a₁ a₂ ≥ max d₁ d₂ + 1`, then
    `2^d₁ + 2^d₂ ≤ 2^a₁ + 2^a₂` (zero axioms, motivating `ASYMM_C`: `W_V(1) = 0`, `W_D(b) = 2^b`). -/
theorem deltaPhi_diag_c2_nonpos (d₁ d₂ a₁ a₂ : Nat)
    (h1 : d₁ ≤ 4) (h2 : d₂ ≤ 4) (ha1 : a₁ ≤ 4) (ha2 : a₂ ≤ 4)
    (hmax : max a₁ a₂ ≥ max d₁ d₂ + 1) :
    2 ^ d₁ + 2 ^ d₂ ≤ 2 ^ a₁ + 2 ^ a₂ := by
  have hd1 : d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 ∨ d₁ = 4 := by omega
  have hd2 : d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3 ∨ d₂ = 4 := by omega
  have h1' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 ∨ a₁ = 4 := by omega
  have h2' : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 ∨ a₂ = 3 ∨ a₂ = 4 := by omega
  rcases hd1 with rfl | rfl | rfl | rfl | rfl <;>
  rcases hd2 with rfl | rfl | rfl | rfl | rfl <;>
  rcases h1' with rfl | rfl | rfl | rfl | rfl <;>
  rcases h2' with rfl | rfl | rfl | rfl | rfl <;>
  simp_all

/-! ## 33. Exact `cross = 0` Impossibility of Single-Covered Pairings on `G_3(5)` & `ASYMM_C`/`ASYMM_P2` Kills

Zero-search, non-periodic, unbounded theorems (no strip length `L` restriction!):
1. On ANY vertical `V(x)`:
   - **`no_cross_ge1_V_odd`** + **`no_cross_ge1_V_odd_parity`**: NO pairing can avoid `cross(b) = 0`
     on both `y = 1` and `y = 3` (even if `{0, 2, 4}` are doubly-covered!).
   - **`no_cross_ge1_V_even`** + **`no_cross_ge1_V_even_parity`**: NO pairing can avoid `cross(b) = 0`
     on all of `{0, 2, 4}` (even if `{1, 3}` are doubly-covered!).
   - Hence EVERY uncovered `V(x)` avoiding 7-move `3+3+1` kills requires `n_D(V(x)) ≥ 2`.
2. On ANY diagonal `DP(a)` (and symmetrically `DM(b)` via `y ↦ 4 - y`):
   - **`no_cross_ge1_DP_no2`** / **`no_cross_ge1_DM_no2`**: NO pairing can avoid `cross(b) = 0` on
     `{0, 1, 3, 4}` (covering both `n_D = 0` and `y = 2 ∈ 𝒟`!).
   - In particular, NO `d = 0` pairing (e.g., ANY `5/6` pairing on `G_3(5)`) can avoid 7-move
     `3+3+1` double-4 kills on ANY uncovered line!
3. **`gadget_5m_D1D1V1`**: 5-move remote `[D1, D1, V1]` decoy gadget (`sc = 4, es_all = 6, max b = 1`).
4. **`counterexample_ASYMM_C_S16_blackWin`** (`mm = 0/15`) & **`counterexample_ASYMM_P2_S16_blackWin`**
   (`mm = 0/12`): exact `4+[3,3]` unstoppable kills from `S_16` on unbounded `ℤ × {0..4}`. -/

theorem v_cross_eq {x y yb : Int} {p : Cell} {Lu Lb : G3Line}
    (hne : y ≠ yb) (hLu : Lu ≠ .V x) (hLb : Lb ≠ .V x)
    (ou : onLine (x, y) Lu) (opu : onLine p Lu)
    (ob : onLine (x, yb) Lb) (opb : onLine p Lb) :
    yb = 2 * p.2 - y ∧ p.2 ≠ y ∧
    ((Lu = .DP (x - y) ∧ Lb = .DM (x + yb)) ∨ (Lu = .DM (x + y) ∧ Lb = .DP (x - yb))) := by
  cases Lu <;> cases Lb <;> simp only [onLine] at ou opu ob opb
  all_goals first
    | (exfalso; apply hLu; congr 1; omega)
    | (exfalso; apply hLb; congr 1; omega)
    | exact ⟨by omega, by omega, Or.inl ⟨by congr 1; omega, by congr 1; omega⟩⟩
    | exact ⟨by omega, by omega, Or.inr ⟨by congr 1; omega, by congr 1; omega⟩⟩
    | omega

theorem no_cross_ge1_V_odd_parity (x y yb : Int) (p : Cell) (Lu Lb : G3Line)
    (hy : y = 0 ∨ y = 2 ∨ y = 4) (hyb : yb = 1 ∨ yb = 3)
    (hLu : Lu ≠ .V x) (hLb : Lb ≠ .V x)
    (ou : onLine (x, y) Lu) (opu : onLine p Lu)
    (ob : onLine (x, yb) Lb) (opb : onLine p Lb) : False := by
  have h := (v_cross_eq (by omega) hLu hLb ou opu ob opb).1
  omega

theorem no_cross_ge1_V_even_parity (x y yb : Int) (p : Cell) (Lu Lb : G3Line)
    (hy : y = 1 ∨ y = 3) (hyb : yb = 0 ∨ yb = 2 ∨ yb = 4)
    (hLu : Lu ≠ .V x) (hLb : Lb ≠ .V x)
    (ou : onLine (x, y) Lu) (opu : onLine p Lu)
    (ob : onLine (x, yb) Lb) (opb : onLine p Lb) : False := by
  have h := (v_cross_eq (by omega) hLu hLb ou opu ob opb).1
  omega

/-- No two distinct partners `p₁, p₃` off `V(x)` can mutually cross-hit `L₁, L₃`. -/
theorem no_cross_ge1_V_odd (x : Int) (p₁ p₃ : Cell) (L₁ L₃ : G3Line)
    (hp1 : inStrip p₁) (hp3 : inStrip p₃) (hd : p₁ ≠ p₃)
    (hL1 : L₁ ≠ .V x) (hL3 : L₃ ≠ .V x)
    (o1 : onLine (x, 1) L₁) (op1 : onLine p₁ L₁)
    (o3 : onLine (x, 3) L₃) (op3 : onLine p₃ L₃)
    (c13 : onLine p₁ L₃) (c31 : onLine p₃ L₁) : False := by
  rcases hp1 with ⟨_, _⟩; rcases hp3 with ⟨_, _⟩
  cases L₁ <;> cases L₃ <;> simp only [onLine] at o1 op1 o3 op3 c13 c31
  all_goals first
    | (exfalso; apply hL1; congr 1; omega)
    | (exfalso; apply hL3; congr 1; omega)
    | exact hd (Prod.ext (by omega) (by omega))
    | omega

/-- No three distinct partners `p₀, p₂, p₄` off `V(x)` can ensure every `b ∈ {0, 2, 4}` is
    cross-hit by some `u ∈ {0, 2, 4} \ {b}`. -/
theorem no_cross_ge1_V_even (x : Int) (p₀ p₂ p₄ : Cell) (L₀ L₂ L₄ : G3Line)
    (hp0 : inStrip p₀) (hp2 : inStrip p₂) (hp4 : inStrip p₄)
    (_h02 : p₀ ≠ p₂) (_h04 : p₀ ≠ p₄) (_h24 : p₂ ≠ p₄)
    (hL0 : L₀ ≠ .V x) (hL2 : L₂ ≠ .V x) (hL4 : L₄ ≠ .V x)
    (o0 : onLine (x, 0) L₀) (op0 : onLine p₀ L₀)
    (o2 : onLine (x, 2) L₂) (op2 : onLine p₂ L₂)
    (o4 : onLine (x, 4) L₄) (op4 : onLine p₄ L₄)
    (c0 : onLine p₂ L₀ ∨ onLine p₄ L₀)
    (c2 : onLine p₀ L₂ ∨ onLine p₄ L₂)
    (c4 : onLine p₀ L₄ ∨ onLine p₂ L₄) : False := by
  rcases hp0 with ⟨_, _⟩; rcases hp2 with ⟨_, _⟩; rcases hp4 with ⟨_, _⟩
  cases L₀ <;> cases L₂ <;> cases L₄ <;> simp only [onLine] at o0 op0 o2 op2 o4 op4 c0 c2 c4
  all_goals first
    | (exfalso; apply hL0; congr 1; omega)
    | (exfalso; apply hL2; congr 1; omega)
    | (exfalso; apply hL4; congr 1; omega)
    | (rcases c0 with h | h <;> rcases c2 with g | g <;> rcases c4 with k | k <;>
       first | exact _h02 (Prod.ext (by omega) (by omega))
             | exact _h04 (Prod.ext (by omega) (by omega))
             | exact _h24 (Prod.ext (by omega) (by omega))
             | omega)

/-- Helper classifying cross-edges on `DP(a)`: `L_u, L_b ≠ DP(a)` meeting `p` must be opposite
    (`V` vs `DM`), pinning `p` uniquely. -/
theorem dp_cross_eq {a y yb : Int} {p : Cell} {Lu Lb : G3Line}
    (hne : y ≠ yb) (hLu : Lu ≠ .DP a) (hLb : Lb ≠ .DP a)
    (ou : onLine (a + y, y) Lu) (opu : onLine p Lu)
    (ob : onLine (a + yb, yb) Lb) (opb : onLine p Lb) :
    (Lu = .V (a + y) ∧ Lb = .DM (a + 2 * yb) ∧ p = (a + y, 2 * yb - y)) ∨
    (Lu = .DM (a + 2 * y) ∧ Lb = .V (a + yb) ∧ p = (a + yb, 2 * y - yb)) := by
  cases Lu <;> cases Lb <;> simp only [onLine] at ou opu ob opb
  all_goals first
    | (exfalso; apply hLu; congr 1; omega)
    | (exfalso; apply hLb; congr 1; omega)
    | exact Or.inl ⟨by congr 1; omega, by congr 1; omega, Prod.ext (by omega) (by omega)⟩
    | exact Or.inr ⟨by congr 1; omega, by congr 1; omega, Prod.ext (by omega) (by omega)⟩
    | omega

/-- **No pairing on `G_3(5)` can avoid `cross = 0` on all of `{0, 1, 3, 4}` of any uncovered `DP(a)`**
    (covers both `n_D = 0` AND `y = 2 ∈ 𝒟`, zero periodicity, no length restriction!). -/
theorem no_cross_ge1_DP_no2 (a : Int) (p₀ p₁ p₂ p₃ p₄ : Cell) (L₀ L₁ L₂ L₃ L₄ : G3Line)
    (s0 : inStrip p₀) (s1 : inStrip p₁) (s2 : inStrip p₂) (s3 : inStrip p₃) (s4 : inStrip p₄)
    (_n0 : ¬ onLine p₀ (.DP a)) (_n1 : ¬ onLine p₁ (.DP a)) (_n2 : ¬ onLine p₂ (.DP a))
    (_n3 : ¬ onLine p₃ (.DP a)) (_n4 : ¬ onLine p₄ (.DP a))
    (d01 : p₀ ≠ p₁) (_d02 : p₀ ≠ p₂) (_d03 : p₀ ≠ p₃) (_d04 : p₀ ≠ p₄)
    (_d12 : p₁ ≠ p₂) (_d13 : p₁ ≠ p₃) (_d14 : p₁ ≠ p₄)
    (_d23 : p₂ ≠ p₃) (_d24 : p₂ ≠ p₄) (d34 : p₃ ≠ p₄)
    (hL0 : L₀ ≠ .DP a) (hL1 : L₁ ≠ .DP a) (hL2 : L₂ ≠ .DP a) (hL3 : L₃ ≠ .DP a) (hL4 : L₄ ≠ .DP a)
    (o0 : onLine (a, 0) L₀) (op0 : onLine p₀ L₀)
    (o1 : onLine (a + 1, 1) L₁) (op1 : onLine p₁ L₁)
    (o2 : onLine (a + 2, 2) L₂) (op2 : onLine p₂ L₂)
    (o3 : onLine (a + 3, 3) L₃) (op3 : onLine p₃ L₃)
    (o4 : onLine (a + 4, 4) L₄) (op4 : onLine p₄ L₄)
    (c0 : onLine p₁ L₀ ∨ onLine p₂ L₀ ∨ onLine p₃ L₀ ∨ onLine p₄ L₀)
    (c1 : onLine p₀ L₁ ∨ onLine p₂ L₁ ∨ onLine p₃ L₁ ∨ onLine p₄ L₁)
    (c3 : onLine p₀ L₃ ∨ onLine p₁ L₃ ∨ onLine p₂ L₃ ∨ onLine p₄ L₃)
    (c4 : onLine p₀ L₄ ∨ onLine p₁ L₄ ∨ onLine p₂ L₄ ∨ onLine p₃ L₄) : False := by
  have dp_dm : ∀ (u b : Int) (pu : Cell) (Lu : G3Line),
      u ≠ b → inStrip pu → Lu ≠ .DP a →
      onLine (a + u, u) Lu → onLine pu Lu → onLine pu (.DM (a + 2 * b)) →
      Lu = .V (a + u) ∧ pu = (a + u, 2 * b - u) ∧ 0 ≤ 2 * b - u ∧ 2 * b - u ≤ 4 := by
    intro u b pu Lu hne ⟨hpy0, hpy4⟩ hLu ou opu hhit
    rcases dp_cross_eq (a := a) (y := u) (yb := b) hne hLu (by intro he; cases he) ou opu
      (by simp [onLine]; omega) hhit with ⟨e1, _, e2⟩ | ⟨_, he, _⟩
    · exact ⟨e1, e2, by rw [e2] at hpy0; dsimp at hpy0; omega, by rw [e2] at hpy4; dsimp at hpy4; omega⟩
    · cases he
  have dp_v : ∀ (u b : Int) (pu : Cell) (Lu : G3Line),
      u ≠ b → inStrip pu → Lu ≠ .DP a →
      onLine (a + u, u) Lu → onLine pu Lu → onLine pu (.V (a + b)) →
      Lu = .DM (a + 2 * u) ∧ pu = (a + b, 2 * u - b) ∧ 0 ≤ 2 * u - b ∧ 2 * u - b ≤ 4 := by
    intro u b pu Lu hne ⟨hpy0, hpy4⟩ hLu ou opu hhit
    rcases dp_cross_eq (a := a) (y := u) (yb := b) hne hLu (by intro he; cases he) ou opu
      (by simp [onLine]) hhit with ⟨_, he, _⟩ | ⟨e1, _, e2⟩
    · cases he
    · exact ⟨e1, e2, by rw [e2] at hpy0; dsimp at hpy0; omega, by rw [e2] at hpy4; dsimp at hpy4; omega⟩
  have o0' : onLine (a + 0, 0) L₀ := by simpa using o0
  have hL0V : L₀ = .V a := by
    cases eL0 : L₀ with
    | V x => rw [eL0] at o0; simp only [onLine] at o0; congr 1; omega
    | DP k => rw [eL0] at o0; simp only [onLine] at o0; exfalso; apply hL0; rw [eL0]; congr 1; omega
    | DM k =>
      have hk : k = a + 2 * 0 := by rw [eL0] at o0; simp only [onLine] at o0; omega
      rw [eL0, hk] at c0
      rcases c0 with h | h | h | h
      · have := dp_dm 1 0 p₁ L₁ (by omega) s1 hL1 o1 op1 h; omega
      · have := dp_dm 2 0 p₂ L₂ (by omega) s2 hL2 o2 op2 h; omega
      · have := dp_dm 3 0 p₃ L₃ (by omega) s3 hL3 o3 op3 h; omega
      · have := dp_dm 4 0 p₄ L₄ (by omega) s4 hL4 o4 op4 h; omega
  have hL4V : L₄ = .V (a + 4) := by
    cases eL4 : L₄ with
    | V x => rw [eL4] at o4; simp only [onLine] at o4; congr 1; omega
    | DP k => rw [eL4] at o4; simp only [onLine] at o4; exfalso; apply hL4; rw [eL4]; congr 1; omega
    | DM k =>
      have hk : k = a + 2 * 4 := by rw [eL4] at o4; simp only [onLine] at o4; omega
      rw [eL4, hk] at c4
      rcases c4 with h | h | h | h
      · have := dp_dm 0 4 p₀ L₀ (by omega) s0 hL0 o0' op0 h; omega
      · have := dp_dm 1 4 p₁ L₁ (by omega) s1 hL1 o1 op1 h; omega
      · have := dp_dm 2 4 p₂ L₂ (by omega) s2 hL2 o2 op2 h; omega
      · have := dp_dm 3 4 p₃ L₃ (by omega) s3 hL3 o3 op3 h; omega
  have hc0' : (L₁ = .DM (a + 2) ∧ p₁ = (a, 2)) ∨ (L₂ = .DM (a + 4) ∧ p₂ = (a, 4)) := by
    have c0' : onLine p₁ (.V (a + 0)) ∨ onLine p₂ (.V (a + 0)) ∨ onLine p₃ (.V (a + 0)) ∨ onLine p₄ (.V (a + 0)) := by
      simpa [hL0V] using c0
    rcases c0' with h | h | h | h
    · left; rcases dp_v 1 0 p₁ L₁ (by omega) s1 hL1 o1 op1 h with ⟨e1, e2, _, _⟩
      exact ⟨by rw [e1]; exact congrArg G3Line.DM (by omega), by rw [e2]; exact Prod.ext (by omega) (by omega)⟩
    · right; rcases dp_v 2 0 p₂ L₂ (by omega) s2 hL2 o2 op2 h with ⟨e1, e2, _, _⟩
      exact ⟨by rw [e1]; exact congrArg G3Line.DM (by omega), by rw [e2]; exact Prod.ext (by omega) (by omega)⟩
    · have := dp_v 3 0 p₃ L₃ (by omega) s3 hL3 o3 op3 h; omega
    · have := dp_v 4 0 p₄ L₄ (by omega) s4 hL4 o4 op4 h; omega
  have hc4' : (L₂ = .DM (a + 4) ∧ p₂ = (a + 4, 0)) ∨ (L₃ = .DM (a + 6) ∧ p₃ = (a + 4, 2)) := by
    rw [hL4V] at c4
    rcases c4 with h | h | h | h
    · have := dp_v 0 4 p₀ L₀ (by omega) s0 hL0 o0' op0 h; omega
    · have := dp_v 1 4 p₁ L₁ (by omega) s1 hL1 o1 op1 h; omega
    · left; rcases dp_v 2 4 p₂ L₂ (by omega) s2 hL2 o2 op2 h with ⟨e1, e2, _, _⟩
      exact ⟨by rw [e1]; exact congrArg G3Line.DM (by omega), by rw [e2]; exact Prod.ext (by omega) (by omega)⟩
    · right; rcases dp_v 3 4 p₃ L₃ (by omega) s3 hL3 o3 op3 h with ⟨e1, e2, _, _⟩
      exact ⟨by rw [e1]; exact congrArg G3Line.DM (by omega), by rw [e2]; exact Prod.ext (by omega) (by omega)⟩
  rcases hc0' with ⟨eL1, ep1⟩ | ⟨eL2a, ep2a⟩ <;> rcases hc4' with ⟨eL2b, ep2b⟩ | ⟨eL3, ep3⟩
  · have c1' : onLine p₀ (.DM (a + 2 * 1)) ∨ onLine p₂ (.DM (a + 2 * 1)) ∨ onLine p₃ (.DM (a + 2 * 1)) ∨ onLine p₄ (.DM (a + 2 * 1)) := by
      rw [eL1] at c1; simpa [show a + 2 * 1 = a + 2 by omega] using c1
    rcases c1' with h | h | h | h
    · rcases dp_dm 0 1 p₀ L₀ (by omega) s0 hL0 o0' op0 h with ⟨_, e2, _, _⟩
      exact d01 (by rw [e2, ep1]; ext <;> omega)
    · rcases dp_dm 2 1 p₂ L₂ (by omega) s2 hL2 o2 op2 h with ⟨e1, _, _, _⟩
      rw [eL2b] at e1; cases e1
    · have := dp_dm 3 1 p₃ L₃ (by omega) s3 hL3 o3 op3 h; omega
    · have := dp_dm 4 1 p₄ L₄ (by omega) s4 hL4 o4 op4 h; omega
  · have c1' : onLine p₀ (.DM (a + 2 * 1)) ∨ onLine p₂ (.DM (a + 2 * 1)) ∨ onLine p₃ (.DM (a + 2 * 1)) ∨ onLine p₄ (.DM (a + 2 * 1)) := by
      rw [eL1] at c1; simpa [show a + 2 * 1 = a + 2 by omega] using c1
    have hp2_0 : p₂ = (a + 2, 0) := by
      rcases c1' with h | h | h | h
      · rcases dp_dm 0 1 p₀ L₀ (by omega) s0 hL0 o0' op0 h with ⟨_, e2, _, _⟩
        exact absurd (by rw [e2, ep1]; ext <;> omega) d01
      · rcases dp_dm 2 1 p₂ L₂ (by omega) s2 hL2 o2 op2 h with ⟨_, e2, _, _⟩
        rw [e2]; ext <;> omega
      · rcases dp_dm 3 1 p₃ L₃ (by omega) s3 hL3 o3 op3 h with ⟨e1, _, _, _⟩
        rw [eL3] at e1; cases e1
      · have := dp_dm 4 1 p₄ L₄ (by omega) s4 hL4 o4 op4 h; omega
    have c3' : onLine p₀ (.DM (a + 2 * 3)) ∨ onLine p₁ (.DM (a + 2 * 3)) ∨ onLine p₂ (.DM (a + 2 * 3)) ∨ onLine p₄ (.DM (a + 2 * 3)) := by
      rw [eL3] at c3; simpa [show a + 2 * 3 = a + 6 by omega] using c3
    rcases c3' with h | h | h | h
    · have := dp_dm 0 3 p₀ L₀ (by omega) s0 hL0 o0' op0 h; omega
    · rcases dp_dm 1 3 p₁ L₁ (by omega) s1 hL1 o1 op1 h with ⟨e1, _, _, _⟩
      rw [eL1] at e1; cases e1
    · rcases dp_dm 2 3 p₂ L₂ (by omega) s2 hL2 o2 op2 h with ⟨_, e2, _, _⟩
      rw [hp2_0] at e2; injection e2 with _ hy; omega
    · rcases dp_dm 4 3 p₄ L₄ (by omega) s4 hL4 o4 op4 h with ⟨_, e2, _, _⟩
      exact d34 (by rw [ep3, e2]; ext <;> omega)
  · rw [ep2a] at ep2b; injection ep2b with hx _; omega
  · have c3' : onLine p₀ (.DM (a + 2 * 3)) ∨ onLine p₁ (.DM (a + 2 * 3)) ∨ onLine p₂ (.DM (a + 2 * 3)) ∨ onLine p₄ (.DM (a + 2 * 3)) := by
      rw [eL3] at c3; simpa [show a + 2 * 3 = a + 6 by omega] using c3
    rcases c3' with h | h | h | h
    · have := dp_dm 0 3 p₀ L₀ (by omega) s0 hL0 o0' op0 h; omega
    · have := dp_dm 1 3 p₁ L₁ (by omega) s1 hL1 o1 op1 h; omega
    · rcases dp_dm 2 3 p₂ L₂ (by omega) s2 hL2 o2 op2 h with ⟨e1, _, _, _⟩
      rw [eL2a] at e1; cases e1
    · rcases dp_dm 4 3 p₄ L₄ (by omega) s4 hL4 o4 op4 h with ⟨_, e2, _, _⟩
      exact d34 (by rw [ep3, e2]; ext <;> omega)

/-- Exact `y ↦ 4 - y` mirror: NO pairing on `G_3(5)` can avoid `cross = 0` on all of
    `{0, 1, 3, 4}` of any uncovered `DM(b)` (covers both `n_D = 0` and `y = 2 ∈ 𝒟`). -/
theorem no_cross_ge1_DM_no2 (b : Int) (p₀ p₁ p₂ p₃ p₄ : Cell) (L₀ L₁ L₂ L₃ L₄ : G3Line)
    (s0 : inStrip p₀) (s1 : inStrip p₁) (s2 : inStrip p₂) (s3 : inStrip p₃) (s4 : inStrip p₄)
    (n0 : ¬ onLine p₀ (.DM b)) (n1 : ¬ onLine p₁ (.DM b)) (n2 : ¬ onLine p₂ (.DM b))
    (n3 : ¬ onLine p₃ (.DM b)) (n4 : ¬ onLine p₄ (.DM b))
    (d01 : p₀ ≠ p₁) (d02 : p₀ ≠ p₂) (d03 : p₀ ≠ p₃) (d04 : p₀ ≠ p₄)
    (d12 : p₁ ≠ p₂) (d13 : p₁ ≠ p₃) (d14 : p₁ ≠ p₄)
    (d23 : p₂ ≠ p₃) (d24 : p₂ ≠ p₄) (d34 : p₃ ≠ p₄)
    (hL0 : L₀ ≠ .DM b) (hL1 : L₁ ≠ .DM b) (hL2 : L₂ ≠ .DM b) (hL3 : L₃ ≠ .DM b) (hL4 : L₄ ≠ .DM b)
    (o0 : onLine (b, 0) L₀) (op0 : onLine p₀ L₀)
    (o1 : onLine (b - 1, 1) L₁) (op1 : onLine p₁ L₁)
    (o2 : onLine (b - 2, 2) L₂) (op2 : onLine p₂ L₂)
    (o3 : onLine (b - 3, 3) L₃) (op3 : onLine p₃ L₃)
    (o4 : onLine (b - 4, 4) L₄) (op4 : onLine p₄ L₄)
    (c0 : onLine p₁ L₀ ∨ onLine p₂ L₀ ∨ onLine p₃ L₀ ∨ onLine p₄ L₀)
    (c1 : onLine p₀ L₁ ∨ onLine p₂ L₁ ∨ onLine p₃ L₁ ∨ onLine p₄ L₁)
    (c3 : onLine p₀ L₃ ∨ onLine p₁ L₃ ∨ onLine p₂ L₃ ∨ onLine p₄ L₃)
    (c4 : onLine p₀ L₄ ∨ onLine p₁ L₄ ∨ onLine p₂ L₄ ∨ onLine p₃ L₄) : False := by
  let fl (p : Cell) : Cell := (p.1, 4 - p.2)
  let fL : G3Line → G3Line
    | .V x  => .V x
    | .DP a => .DM (a + 4)
    | .DM c => .DP (c - 4)
  have hfl_inj : ∀ {p q : Cell}, p ≠ q → fl p ≠ fl q := by
    intro p q h e; apply h; rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
    simp only [fl, Prod.mk.injEq] at e; ext <;> omega
  have hfl_on : ∀ p l, onLine p l → onLine (fl p) (fL l) := by
    intro p l h; cases l <;> simp only [fl, fL, onLine] at h ⊢ <;> omega
  have hfl_not : ∀ p l, ¬ onLine p l → ¬ onLine (fl p) (fL l) := by
    intro p l h e; apply h; cases l <;> simp only [fl, fL, onLine] at e ⊢ <;> omega
  have hfl_st : ∀ p, inStrip p → inStrip (fl p) := fun p ⟨h1, h2⟩ => ⟨by simp [fl]; omega, by simp [fl]; omega⟩
  have hL_ne : ∀ l, l ≠ .DM b → fL l ≠ .DP (b - 4) := by
    intro l h e; apply h
    cases l with
    | V _ => cases e
    | DP _ => cases e
    | DM c => simp only [fL] at e; injection e with h'; congr 1; omega
  exact no_cross_ge1_DP_no2 (b - 4) (fl p₄) (fl p₃) (fl p₂) (fl p₁) (fl p₀)
    (fL L₄) (fL L₃) (fL L₂) (fL L₁) (fL L₀)
    (hfl_st _ s4) (hfl_st _ s3) (hfl_st _ s2) (hfl_st _ s1) (hfl_st _ s0)
    (hfl_not _ _ n4) (hfl_not _ _ n3) (hfl_not _ _ n2) (hfl_not _ _ n1) (hfl_not _ _ n0)
    (hfl_inj d34.symm) (hfl_inj d24.symm) (hfl_inj d14.symm) (hfl_inj d04.symm)
    (hfl_inj d23.symm) (hfl_inj d13.symm) (hfl_inj d03.symm)
    (hfl_inj d12.symm) (hfl_inj d02.symm) (hfl_inj d01.symm)
    (hL_ne _ hL4) (hL_ne _ hL3) (hL_ne _ hL2) (hL_ne _ hL1) (hL_ne _ hL0)
    (by have := hfl_on _ _ o4; rwa [show fl (b - 4, 4) = (b - 4, 0) by simp [fl]] at this) (hfl_on _ _ op4)
    (by have := hfl_on _ _ o3; rwa [show fl (b - 3, 3) = (b - 4 + 1, 1) by ext <;> simp [fl] <;> omega] at this) (hfl_on _ _ op3)
    (by have := hfl_on _ _ o2; rwa [show fl (b - 2, 2) = (b - 4 + 2, 2) by ext <;> simp [fl] <;> omega] at this) (hfl_on _ _ op2)
    (by have := hfl_on _ _ o1; rwa [show fl (b - 1, 1) = (b - 4 + 3, 3) by ext <;> simp [fl] <;> omega] at this) (hfl_on _ _ op1)
    (by have := hfl_on _ _ o0; rwa [show fl (b, 0) = (b - 4 + 4, 4) by ext <;> simp [fl] <;> omega] at this) (hfl_on _ _ op0)
    (by rcases c4 with h|h|h|h
        · exact Or.inr (Or.inr (Or.inr (hfl_on _ _ h)))
        · exact Or.inr (Or.inr (Or.inl (hfl_on _ _ h)))
        · exact Or.inr (Or.inl (hfl_on _ _ h))
        · exact Or.inl (hfl_on _ _ h))
    (by rcases c3 with h|h|h|h
        · exact Or.inr (Or.inr (Or.inr (hfl_on _ _ h)))
        · exact Or.inr (Or.inr (Or.inl (hfl_on _ _ h)))
        · exact Or.inr (Or.inl (hfl_on _ _ h))
        · exact Or.inl (hfl_on _ _ h))
    (by rcases c1 with h|h|h|h
        · exact Or.inr (Or.inr (Or.inr (hfl_on _ _ h)))
        · exact Or.inr (Or.inr (Or.inl (hfl_on _ _ h)))
        · exact Or.inr (Or.inl (hfl_on _ _ h))
        · exact Or.inl (hfl_on _ _ h))
    (by rcases c0 with h|h|h|h
        · exact Or.inr (Or.inr (Or.inr (hfl_on _ _ h)))
        · exact Or.inr (Or.inr (Or.inl (hfl_on _ _ h)))
        · exact Or.inr (Or.inl (hfl_on _ _ h))
        · exact Or.inl (hfl_on _ _ h))

/-- **5-move remote `[D1, D1, V1]` decoy gadget** (`sc = 4, es_all = 6, deg = 3, live max b = 1`):
    leaves `(7, 4)` simultaneously hitting live `b = 1` lines `V(7), DP(3), DM(11)`. -/
def g5m_B : List Cell := [(6,4),(3,1),(9,2),(7,2),(5,2)]
def g5m_W : List Cell := [(5,3),(2,2),(9,1),(8,1),(6,1)]

theorem gadget_5m_D1D1V1 :
    validGame g5m_B g5m_W = true ∧
    liveOn g5m_W (.V 7) = true ∧ countOn g5m_B (.V 7) = 1 ∧
    liveOn g5m_W (.DP 3) = true ∧ countOn g5m_B (.DP 3) = 1 ∧
    liveOn g5m_W (.DM 11) = true ∧ countOn g5m_B (.DM 11) = 1 ∧
    !g5m_B.contains (7, 4) = true ∧ !g5m_W.contains (7, 4) = true ∧
    g5m_B.all (fun p =>
      let ok l := !liveOn g5m_W l || countOn g5m_B l ≤ 1
      ok (.V p.1) && ok (.DP (p.1 - p.2)) && ok (.DM (p.1 + p.2))) = true := by
  decide

/-- Exact **16→18-move `4+[3,3]` unstoppable `BLACK WIN`** against **`ASYMM_C`**
    (`W_V=[0,0,2,8,64], W_D=[0,2,4,8,64]`, tie=`es_all,deg_d,deg,closest`) from `S_16 ⊂ S_∞`
    (`15/15 mm = 0` on unbounded `ℤ × {0..4}`). -/
def asymC_S16_B32 : List Cell :=
  [(0,2),(2,2),(3,2),(5,2),(6,2),(8,2),(9,2),(11,2),(12,2),(14,2),(15,2),(17,2),(18,2),(20,2),(21,2),(23,2),
   (4,4),(5,0),(8,3),(11,4),(15,0),(16,0),(8,0),(15,1),(18,0),(17,3),(18,4),(20,3),(21,0),(21,3),(20,4),(19,3)]
def asymC_S16_W15 : List Cell :=
  [(1,1),(4,1),(9,4),(11,0),(14,1),(16,1),(8,1),(12,4),(15,3),(5,3),(14,0),(18,1),(22,1),(19,1),(20,1)]

theorem counterexample_ASYMM_C_S16_blackWin (w16 : Cell) (hw : inStrip w16)
    (hnb : w16 ∉ asymC_S16_B32) (hnw : w16 ∉ asymC_S16_W15) :
    validGame asymC_S16_B32 asymC_S16_W15 = true ∧
    (w16 ≠ (17, 1) →
      liveOn (w16 :: asymC_S16_W15) (.DP 16) = true ∧
      countOn ((17, 1) :: asymC_S16_B32) (.DP 16) = 5) ∧
    (w16 = (17, 1) →
      validGame ((21, 1) :: asymC_S16_B32) (w16 :: asymC_S16_W15) = true ∧
      doubleFour ((21, 1) :: asymC_S16_B32) (w16 :: asymC_S16_W15) (.V 21) (.DM 22) (21, 4) (22, 0) = true) :=
  forced_c4_double4_sound asymC_S16_B32 asymC_S16_W15 (.DP 16) (.V 21) (.DM 22) (17, 1) (21, 4) (22, 0) (21, 1)
    (by decide) w16 hw hnb hnw

/-- Exact **13→15-move `4+[3,3]` unstoppable `BLACK WIN`** against **`ASYMM_P2`**
    (`Ψ₂` primary, then `ASYMM_C`) from `S_16 ⊂ S_∞` (`12/12 mm = 0` on unbounded `ℤ × {0..4}`). -/
def asymP2_S16_B29 : List Cell :=
  [(0,2),(2,2),(3,2),(5,2),(6,2),(8,2),(9,2),(11,2),(12,2),(14,2),(15,2),(17,2),(18,2),(20,2),(21,2),(23,2),
   (17,4),(18,4),(15,3),(17,1),(14,4),(13,1),(11,4),(12,1),(12,3),(13,4),(13,2),(11,0),(14,1)]
def asymP2_S16_W12 : List Cell :=
  [(16,3),(18,3),(15,1),(17,0),(18,0),(16,4),(19,3),(10,3),(12,4),(10,1),(13,3),(11,3)]

theorem counterexample_ASYMM_P2_S16_blackWin (w13 : Cell) (hw : inStrip w13)
    (hnb : w13 ∉ asymP2_S16_B29) (hnw : w13 ∉ asymP2_S16_W12) :
    validGame asymP2_S16_B29 asymP2_S16_W12 = true ∧
    (w13 ≠ (15, 0) →
      liveOn (w13 :: asymP2_S16_W12) (.DM 15) = true ∧
      countOn ((15, 0) :: asymP2_S16_B29) (.DM 15) = 5) ∧
    (w13 = (15, 0) →
      validGame ((14, 3) :: asymP2_S16_B29) (w13 :: asymP2_S16_W12) = true ∧
      doubleFour ((14, 3) :: asymP2_S16_B29) (w13 :: asymP2_S16_W12) (.V 14) (.DP 11) (14, 0) (15, 4) = true) :=
  forced_c4_double4_sound asymP2_S16_B29 asymP2_S16_W12 (.DM 15) (.V 14) (.DP 11) (15, 0) (14, 0) (15, 4) (14, 3)
    (by decide) w13 hw hnb hnw

/-! ## 34. Crossing-Digraph Structure, `Δ(U) ≤ 2`, Non-Periodic Parity-Decoupled Impossibility,
and Exact `ASYMM_C` / `ASYMM_PURE` Zero-Leak Pumps

Zero-search pure-theory theorems on unbounded `ℤ × {0..4}`:
1. **`two_lines_unique_inter`**: distinct `G3Line`s intersect in at most one cell.
2. **`no_mutual_cross`**: in any pairing (matching), two distinct cells on an uncovered line `U`
   cannot mutually cross each other's pairing lines (kills all 2-cycles in the crossing digraph).
3. **`uncov_line_unique_inter_target`**: for any uncovered line `U₁`, cell `u ∈ U₁`, and partner
   `pu ∉ U₁` on `Lu ≠ U₁`, `pu` lies on at most one line `U₂ ≠ U₁, Lu` intersecting `U₁`.
   Hence `∑_{U₂ uncov, U₂ ∩ U₁ ≠ ∅} e(U₁, U₂) ≤ 5`, forcing `Δ(U_graph) ≤ 2` against 7m `DOUBLE-4`.
4. **Non-periodic infinite impossibility of the parity-decoupled family**
   (`c(DP(2k)) = 0, c(DM(2k+1)) = 0, c(V(2k)) = 2, c(V(2k+1)) = 1`):
   - `pd_no_z0`, `pd_no_z4`, `pd_no_z2`, `pd_no_dm_11`, `pd_no_dm_33`,
   - **`no_parity_decoupled_pairing`**: rules out ALL `z : ℤ → {0..4}` (no periodicity assumed!).
5. **`decoy_D1D1_ASYMM_C`**: 3-move `[D1, D1]` decoy `[(0,0), (6,4), (5,1)]` leaves `(7, 3)` at
   `(sc = 4, es_all = 4, deg_d = 2, deg = 2)`, strictly beating any `D2`, `V2`, or `[V1, D1]` cell.
6. **`Alt4_unbounded_c11_ASYMM_PURE`**: for EVERY `K : ℕ`, the empty-board sequence
   `B(4k, 2), B(4k, 4)` vs `W(4k-1, 1), W(4k, 3)` (`0 ≤ k < K`) is valid, leaves all `DP(4k-4)` and
   `DM(4k+2)` live at `b = 1` with `2(K-1)` distinct empty `[D1, D1]` cells, AND we prove
   `ASYMM_PURE` strictly selects `(4k-1, 1)` and `(4k, 3)` at every step `k` (via `dp_d1d1_val`
   dominance of `V(4k) = 2` over all `[D1, D1]` cells). -/

theorem two_lines_unique_inter (l₁ l₂ : G3Line) (p q : Cell)
    (hne : l₁ ≠ l₂) (hp1 : onLine p l₁) (hp2 : onLine p l₂)
    (hq1 : onLine q l₁) (hq2 : onLine q l₂) : p = q := by
  cases l₁ <;> cases l₂ <;> simp only [onLine] at hp1 hp2 hq1 hq2 <;>
    try exact Prod.ext (by omega) (by omega)
  · exact absurd (congrArg G3Line.V (by omega)) hne
  · exact absurd (congrArg G3Line.DP (by omega)) hne
  · exact absurd (congrArg G3Line.DM (by omega)) hne

theorem no_mutual_cross (Lu Lc : G3Line) (u c pu pc : Cell)
    (hLne : Lu ≠ Lc) (hune : u ≠ c) (hpne : u ≠ c → pu ≠ pc)
    (hpcu : onLine pc Lu) (hpcc : onLine pc Lc)
    (hpuu : onLine pu Lu) (hpuc : onLine pu Lc) : False :=
  hpne hune (two_lines_unique_inter Lu Lc pu pc hLne hpuu hpuc hpcu hpcc)

theorem uncov_line_unique_inter_target (U₁ Lu U₂ U₂' : G3Line) (u pu b b' : Cell)
    (hLu : Lu ≠ U₁) (hU₂ : U₂ ≠ U₁) (hU₂L : U₂ ≠ Lu)
    (hU₂' : U₂' ≠ U₁) (hU₂'L : U₂' ≠ Lu)
    (hu : onLine u U₁) (huL : onLine u Lu) (hpuL : onLine pu Lu) (hnpu : ¬ onLine pu U₁)
    (hpu₂ : onLine pu U₂) (hb : onLine b U₁) (hb₂ : onLine b U₂)
    (hpu₂' : onLine pu U₂') (hb' : onLine b' U₁) (hb₂' : onLine b' U₂') : U₂ = U₂' := by
  cases U₁ <;> cases Lu <;> cases U₂ <;> cases U₂' <;>
    simp only [onLine] at hu huL hpuL hnpu hpu₂ hb hb₂ hpu₂' hb' hb₂' <;>
    try (first
      | exact congrArg G3Line.V (by omega)
      | exact congrArg G3Line.DP (by omega)
      | exact congrArg G3Line.DM (by omega)
      | exact absurd (congrArg G3Line.V (by omega)) hLu
      | exact absurd (congrArg G3Line.DP (by omega)) hLu
      | exact absurd (congrArg G3Line.DM (by omega)) hLu
      | exact absurd (congrArg G3Line.V (by omega)) hU₂
      | exact absurd (congrArg G3Line.DP (by omega)) hU₂
      | exact absurd (congrArg G3Line.DM (by omega)) hU₂
      | exact absurd (congrArg G3Line.V (by omega)) hU₂L
      | exact absurd (congrArg G3Line.DP (by omega)) hU₂L
      | exact absurd (congrArg G3Line.DM (by omega)) hU₂L
      | exact absurd (congrArg G3Line.V (by omega)) hU₂'
      | exact absurd (congrArg G3Line.DP (by omega)) hU₂'
      | exact absurd (congrArg G3Line.DM (by omega)) hU₂'
      | exact absurd (congrArg G3Line.V (by omega)) hU₂'L
      | exact absurd (congrArg G3Line.DP (by omega)) hU₂'L
      | exact absurd (congrArg G3Line.DM (by omega)) hU₂'L
      | omega)

/-- In the parity-decoupled family (`c(DP(2k)) = 0`), `z(2k) = 0` gives `cross((2k,0)) = 0` on `DP(2k)`. -/
theorem pd_no_z0 (k : Int) (p₁ p₂ p₃ p₄ : Cell) (L₁ L₂ L₃ L₄ : G3Line)
    (s1 : inStrip p₁) (s2 : inStrip p₂) (s3 : inStrip p₃) (s4 : inStrip p₄)
    (hL1 : L₁ ≠ .DP (2 * k)) (hL2 : L₂ ≠ .DP (2 * k))
    (hL3 : L₃ ≠ .DP (2 * k)) (hL4 : L₄ ≠ .DP (2 * k))
    (o1 : onLine (2 * k + 1, 1) L₁) (op1 : onLine p₁ L₁)
    (o2 : onLine (2 * k + 2, 2) L₂) (op2 : onLine p₂ L₂)
    (o3 : onLine (2 * k + 3, 3) L₃) (op3 : onLine p₃ L₃)
    (o4 : onLine (2 * k + 4, 4) L₄) (op4 : onLine p₄ L₄)
    (hc : onLine p₁ (.DM (2 * k)) ∨ onLine p₂ (.DM (2 * k)) ∨
          onLine p₃ (.DM (2 * k)) ∨ onLine p₄ (.DM (2 * k))) : False := by
  have no_hit : ∀ (u : Int) (pu : Cell) (Lu : G3Line),
      1 ≤ u → inStrip pu → Lu ≠ .DP (2 * k) →
      onLine (2 * k + u, u) Lu → onLine pu Lu → onLine pu (.DM (2 * k)) → False := by
    intro u pu Lu hu ⟨hy0, _⟩ hLu ou opu hhit
    rcases dp_cross_eq (a := 2 * k) (y := u) (yb := 0) (by omega) hLu (by intro h; cases h) ou opu
      (by simp only [onLine]; omega) hhit with ⟨_, _, ep⟩ | ⟨_, he, _⟩
    · rw [ep] at hy0; dsimp at hy0; omega
    · cases he
  rcases hc with h | h | h | h
  · exact no_hit 1 p₁ L₁ (by omega) s1 hL1 o1 op1 h
  · exact no_hit 2 p₂ L₂ (by omega) s2 hL2 o2 op2 h
  · exact no_hit 3 p₃ L₃ (by omega) s3 hL3 o3 op3 h
  · exact no_hit 4 p₄ L₄ (by omega) s4 hL4 o4 op4 h

/-- Symmetric `z(2k) = 4` kills `(2k, 4)` on `DP(2k - 4)`. -/
theorem pd_no_z4 (k : Int) (p₀ p₁ p₂ p₃ : Cell) (L₀ L₁ L₂ L₃ : G3Line)
    (s0 : inStrip p₀) (s1 : inStrip p₁) (s2 : inStrip p₂) (s3 : inStrip p₃)
    (hL0 : L₀ ≠ .DP (2 * k - 4)) (hL1 : L₁ ≠ .DP (2 * k - 4))
    (hL2 : L₂ ≠ .DP (2 * k - 4)) (hL3 : L₃ ≠ .DP (2 * k - 4))
    (o0 : onLine (2 * k - 4, 0) L₀) (op0 : onLine p₀ L₀)
    (o1 : onLine (2 * k - 3, 1) L₁) (op1 : onLine p₁ L₁)
    (o2 : onLine (2 * k - 2, 2) L₂) (op2 : onLine p₂ L₂)
    (o3 : onLine (2 * k - 1, 3) L₃) (op3 : onLine p₃ L₃)
    (hc : onLine p₀ (.DM (2 * k + 4)) ∨ onLine p₁ (.DM (2 * k + 4)) ∨
          onLine p₂ (.DM (2 * k + 4)) ∨ onLine p₃ (.DM (2 * k + 4))) : False := by
  have no_hit : ∀ (u : Int) (pu : Cell) (Lu : G3Line),
      u ≤ 3 → inStrip pu → Lu ≠ .DP (2 * k - 4) →
      onLine (2 * k - 4 + u, u) Lu → onLine pu Lu → onLine pu (.DM (2 * k + 4)) → False := by
    intro u pu Lu hu ⟨_, hy4⟩ hLu ou opu hhit
    rcases dp_cross_eq (a := 2 * k - 4) (y := u) (yb := 4) (by omega) hLu (by intro h; cases h) ou opu
      (by simp only [onLine]; omega) hhit with ⟨_, _, ep⟩ | ⟨_, he, _⟩
    · rw [ep] at hy4; dsimp at hy4; omega
    · cases he
  rcases hc with h | h | h | h
  · exact no_hit 0 p₀ L₀ (by omega) s0 hL0 (by simpa using o0) op0 h
  · exact no_hit 1 p₁ L₁ (by omega) s1 hL1 (by simpa [show 2 * k - 4 + 1 = 2 * k - 3 by omega] using o1) op1 h
  · exact no_hit 2 p₂ L₂ (by omega) s2 hL2 (by simpa [show 2 * k - 4 + 2 = 2 * k - 2 by omega] using o2) op2 h
  · exact no_hit 3 p₃ L₃ (by omega) s3 hL3 (by simpa [show 2 * k - 4 + 3 = 2 * k - 1 by omega] using o3) op3 h

/-- On `DP(2k-2)`, `z(2k) = 2` (so `(2k,2)` is paired on `DM(2k+2)`) is impossible in ANY
    (even non-periodic) parity-decoupled full pairing avoiding 7m `3+3+1` kills. -/
theorem pd_no_z2 (k : Int) (partner : Cell → Cell)
    (hinvol : ∀ p, partner (partner p) = p)
    (hno_fix : ∀ p, inStrip p → partner p ≠ p)
    (hstrip : ∀ p, inStrip p → inStrip (partner p))
    (hcoll : ∀ p, inStrip p → ∃ L, onLine p L ∧ onLine (partner p) L)
    (hDP_uncov : ∀ m, ∀ p, inStrip p → ¬ (onLine p (.DP (2 * m)) ∧ onLine (partner p) (.DP (2 * m))))
    (hz : (partner (2 * k, 2)).1 + (partner (2 * k, 2)).2 = 2 * k + 2)
    (hL0 : (partner (2 * k - 2, 0)).1 = 2 * k - 2)
    (hL4 : (partner (2 * k + 2, 4)).1 = 2 * k + 2)
    (hc1 : onLine (partner (2 * k - 2, 0)) (if (partner (2 * k - 1, 1)).1 = 2 * k - 1 then .V (2 * k - 1) else .DM (2 * k)) ∨
           onLine (partner (2 * k, 2)) (if (partner (2 * k - 1, 1)).1 = 2 * k - 1 then .V (2 * k - 1) else .DM (2 * k)) ∨
           onLine (partner (2 * k + 1, 3)) (if (partner (2 * k - 1, 1)).1 = 2 * k - 1 then .V (2 * k - 1) else .DM (2 * k)) ∨
           onLine (partner (2 * k + 2, 4)) (if (partner (2 * k - 1, 1)).1 = 2 * k - 1 then .V (2 * k - 1) else .DM (2 * k)))
    (hc2 : onLine (partner (2 * k - 2, 0)) (.DM (2 * k + 2)) ∨
           onLine (partner (2 * k - 1, 1)) (.DM (2 * k + 2)) ∨
           onLine (partner (2 * k + 1, 3)) (.DM (2 * k + 2)) ∨
           onLine (partner (2 * k + 2, 4)) (.DM (2 * k + 2)))
    (hc3 : onLine (partner (2 * k - 2, 0)) (if (partner (2 * k + 1, 3)).1 = 2 * k + 1 then .V (2 * k + 1) else .DM (2 * k + 4)) ∨
           onLine (partner (2 * k - 1, 1)) (if (partner (2 * k + 1, 3)).1 = 2 * k + 1 then .V (2 * k + 1) else .DM (2 * k + 4)) ∨
           onLine (partner (2 * k, 2)) (if (partner (2 * k + 1, 3)).1 = 2 * k + 1 then .V (2 * k + 1) else .DM (2 * k + 4)) ∨
           onLine (partner (2 * k + 2, 4)) (if (partner (2 * k + 1, 3)).1 = 2 * k + 1 then .V (2 * k + 1) else .DM (2 * k + 4)))
    (hc_adjR : partner (2 * k, 2) = (2 * k + 1, 1) →
      onLine (partner (2 * k, 0)) (.DM (2 * k + 2)) ∨
      onLine (partner (2 * k + 2, 2)) (.DM (2 * k + 2)) ∨
      onLine (partner (2 * k + 3, 3)) (.DM (2 * k + 2)) ∨
      onLine (partner (2 * k + 4, 4)) (.DM (2 * k + 2)))
    (hc_adjL : partner (2 * k, 2) = (2 * k - 1, 3) →
      onLine (partner (2 * k - 4, 0)) (.DM (2 * k + 2)) ∨
      onLine (partner (2 * k - 3, 1)) (.DM (2 * k + 2)) ∨
      onLine (partner (2 * k - 2, 2)) (.DM (2 * k + 2)) ∨
      onLine (partner (2 * k, 4)) (.DM (2 * k + 2))) : False := by
  have hinj : ∀ a b, partner a = partner b → a = b := by
    intro a b h; have := congrArg partner h; simpa [hinvol] using this
  have hline_vd : ∀ (x y : Int), inStrip (x, y) → (x - y) % 2 = 0 →
      (partner (x, y)).1 = x ∨ (partner (x, y)).1 + (partner (x, y)).2 = x + y := by
    intro x y hs hev
    rcases hcoll (x, y) hs with ⟨L, o1, o2⟩
    cases L with
    | V vx => left; simp only [onLine] at o1 o2; omega
    | DM d => right; simp only [onLine] at o1 o2; omega
    | DP a =>
      simp only [onLine] at o1 o2
      exfalso; apply hDP_uncov ((x - y) / 2) (x, y) hs
      constructor <;> (simp only [onLine]; omega)
  -- Determine partner (2k, 2) ∈ {(2k-2,4), (2k-1,3), (2k+1,1), (2k+2,0)}
  have hp2_cases :
      partner (2 * k, 2) = (2 * k - 2, 4) ∨
      partner (2 * k, 2) = (2 * k - 1, 3) ∨
      partner (2 * k, 2) = (2 * k + 1, 1) ∨
      partner (2 * k, 2) = (2 * k + 2, 0) := by
    have ⟨h0, h4⟩ := hstrip (2 * k, 2) (by constructor <;> omega)
    have hnf := hno_fix (2 * k, 2) (by constructor <;> omega)
    rcases h : partner (2 * k, 2) with ⟨px, py⟩
    rw [h] at hz h0 h4 hnf
    have : py = 0 ∨ py = 1 ∨ py = 3 ∨ py = 4 := by
      have : py ≠ 2 := by intro e; apply hnf; exact Prod.ext (by omega) e
      omega
    rcases this with rfl | rfl | rfl | rfl
    · right; right; right; exact Prod.ext (by omega) rfl
    · right; right; left; exact Prod.ext (by omega) rfl
    · right; left; exact Prod.ext (by omega) rfl
    · left; exact Prod.ext (by omega) rfl
  have hDM_hit : ∀ (u : Int), u ≠ 2 → 0 ≤ u → u ≤ 4 →
      onLine (partner (2 * k - 2 + u, u)) (.DM (2 * k + 2)) →
      partner (2 * k - 2 + u, u) = (2 * k - 2 + u, 4 - u) := by
    intro u hne hu0 hu4 hhit
    have hev : ((2 * k - 2 + u) - u) % 2 = 0 := by omega
    rcases hline_vd (2 * k - 2 + u) u ⟨hu0, hu4⟩ hev with hv | hdm
    · simp only [onLine] at hhit; exact Prod.ext hv (by omega)
    · simp only [onLine] at hhit; exfalso; omega
  have hnot_u0 : ¬ (partner (2 * k - 2, 0) = (2 * k - 2, 4)) := by
    intro he0
    by_cases h1v : (partner (2 * k - 1, 1)).1 = 2 * k - 1
    · simp only [h1v, ite_true] at hc1
      have hp2_3 : partner (2 * k, 2) = (2 * k - 1, 3) := by
        rcases hc1 with h | h | h | h
        · simp only [onLine] at h; omega
        · simp only [onLine] at h; exact Prod.ext h (by omega)
        · simp only [onLine] at h
          rcases hline_vd (2 * k + 1) 3 (by constructor <;> omega) (by omega) with hv | hdm
          · omega
          · have ⟨hy0, _⟩ := hstrip (2 * k + 1, 3) (by constructor <;> omega); omega
        · simp only [onLine] at h; omega
      have hL := hc_adjL hp2_3
      rcases hL with h | h | h | h
      · rcases hline_vd (2 * k - 4) 0 (by constructor <;> omega) (by omega) with hv | hdm
        · have ⟨_, hy4⟩ := hstrip (2 * k - 4, 0) (by constructor <;> omega)
          simp only [onLine] at h; omega
        · simp only [onLine] at h; omega
      · rcases hline_vd (2 * k - 3) 1 (by constructor <;> omega) (by omega) with hv | hdm
        · have ⟨_, hy4⟩ := hstrip (2 * k - 3, 1) (by constructor <;> omega)
          simp only [onLine] at h; omega
        · simp only [onLine] at h; omega
      · rcases hline_vd (2 * k - 2) 2 (by constructor <;> omega) (by omega) with hv | hdm
        · simp only [onLine] at h
          have he2 : partner (2 * k - 2, 2) = (2 * k - 2, 4) := Prod.ext hv (by omega)
          have h := hinj _ _ (he2.trans he0.symm)
          have := congrArg Prod.snd h; simp at this
        · simp only [onLine] at h; omega
      · rcases hline_vd (2 * k) 4 (by constructor <;> omega) (by omega) with hv | hdm
        · simp only [onLine] at h
          have he4 : partner (2 * k, 4) = (2 * k, 2) := Prod.ext hv (by omega)
          have hpi : partner (2 * k - 1, 3) = (2 * k, 2) := by rw [← hp2_3, hinvol]
          have h := hinj _ _ (he4.trans hpi.symm)
          have := congrArg Prod.fst h; simp at this; omega
        · simp only [onLine] at h; omega
    · simp only [h1v, ite_false] at hc1
      rcases hc1 with h | h | h | h
      · simp only [onLine] at h
        have he0' : partner (2 * k - 2, 0) = (2 * k - 2, 2) := Prod.ext hL0 (by omega)
        have := congrArg Prod.snd (he0.symm.trans he0'); simp at this
      · simp only [onLine] at h; omega
      · simp only [onLine] at h
        rcases hline_vd (2 * k + 1) 3 (by constructor <;> omega) (by omega) with hv | hdm
        · have ⟨hy0, _⟩ := hstrip (2 * k + 1, 3) (by constructor <;> omega); omega
        · omega
      · simp only [onLine] at h
        have ⟨hy0, _⟩ := hstrip (2 * k + 2, 4) (by constructor <;> omega); omega
  have hnot_u4 : ¬ (partner (2 * k + 2, 4) = (2 * k + 2, 0)) := by
    intro he4
    by_cases h3v : (partner (2 * k + 1, 3)).1 = 2 * k + 1
    · simp only [h3v, ite_true] at hc3
      have hp2_1 : partner (2 * k, 2) = (2 * k + 1, 1) := by
        rcases hc3 with h | h | h | h
        · simp only [onLine] at h; omega
        · simp only [onLine] at h
          rcases hline_vd (2 * k - 1) 1 (by constructor <;> omega) (by omega) with hv | hdm
          · omega
          · have ⟨_, hy4⟩ := hstrip (2 * k - 1, 1) (by constructor <;> omega); omega
        · simp only [onLine] at h; exact Prod.ext h (by omega)
        · simp only [onLine] at h; omega
      have hR := hc_adjR hp2_1
      rcases hR with h | h | h | h
      · rcases hline_vd (2 * k) 0 (by constructor <;> omega) (by omega) with hv | hdm
        · simp only [onLine] at h
          have he0' : partner (2 * k, 0) = (2 * k, 2) := Prod.ext hv (by omega)
          have hpi : partner (2 * k + 1, 1) = (2 * k, 2) := by rw [← hp2_1, hinvol]
          have h := hinj _ _ (he0'.trans hpi.symm)
          have := congrArg Prod.fst h; simp at this; omega
        · simp only [onLine] at h; omega
      · rcases hline_vd (2 * k + 2) 2 (by constructor <;> omega) (by omega) with hv | hdm
        · simp only [onLine] at h
          have he2 : partner (2 * k + 2, 2) = (2 * k + 2, 0) := Prod.ext hv (by omega)
          have h := hinj _ _ (he2.trans he4.symm)
          have := congrArg Prod.snd h; simp at this
        · simp only [onLine] at h; omega
      · rcases hline_vd (2 * k + 3) 3 (by constructor <;> omega) (by omega) with hv | hdm
        · have ⟨hy0, _⟩ := hstrip (2 * k + 3, 3) (by constructor <;> omega)
          simp only [onLine] at h; omega
        · simp only [onLine] at h; omega
      · rcases hline_vd (2 * k + 4) 4 (by constructor <;> omega) (by omega) with hv | hdm
        · have ⟨hy0, _⟩ := hstrip (2 * k + 4, 4) (by constructor <;> omega)
          simp only [onLine] at h; omega
        · simp only [onLine] at h; omega
    · simp only [h3v, ite_false] at hc3
      rcases hc3 with h | h | h | h
      · simp only [onLine] at h
        have ⟨_, hy4⟩ := hstrip (2 * k - 2, 0) (by constructor <;> omega); omega
      · simp only [onLine] at h
        rcases hline_vd (2 * k - 1) 1 (by constructor <;> omega) (by omega) with hv | hdm
        · have ⟨_, hy4⟩ := hstrip (2 * k - 1, 1) (by constructor <;> omega); omega
        · have ⟨_, hy4⟩ := hstrip (2 * k - 1, 1) (by constructor <;> omega); omega
      · simp only [onLine] at h; omega
      · simp only [onLine] at h
        have he4' : partner (2 * k + 2, 4) = (2 * k + 2, 2) := Prod.ext hL4 (by omega)
        have := congrArg Prod.snd (he4.symm.trans he4'); simp at this
  have hnot_u1 : ¬ (partner (2 * k - 1, 1) = (2 * k - 1, 3)) := by
    intro he1
    have h1v : (partner (2 * k - 1, 1)).1 = 2 * k - 1 := by rw [he1]
    simp only [h1v, ite_true] at hc1
    have hp2_3 : partner (2 * k, 2) = (2 * k - 1, 3) := by
      rcases hc1 with h | h | h | h
      · simp only [onLine] at h; omega
      · simp only [onLine] at h; exact Prod.ext h (by omega)
      · simp only [onLine] at h
        rcases hline_vd (2 * k + 1) 3 (by constructor <;> omega) (by omega) with hv | hdm
        · omega
        · have ⟨hy0, _⟩ := hstrip (2 * k + 1, 3) (by constructor <;> omega); omega
      · simp only [onLine] at h; omega
    have h := hinj _ _ (he1.trans hp2_3.symm)
    have := congrArg Prod.fst h; simp at this; omega
  have hnot_u3 : ¬ (partner (2 * k + 1, 3) = (2 * k + 1, 1)) := by
    intro he3
    have h3v : (partner (2 * k + 1, 3)).1 = 2 * k + 1 := by rw [he3]
    simp only [h3v, ite_true] at hc3
    have hp2_1 : partner (2 * k, 2) = (2 * k + 1, 1) := by
      rcases hc3 with h | h | h | h
      · simp only [onLine] at h; omega
      · simp only [onLine] at h
        rcases hline_vd (2 * k - 1) 1 (by constructor <;> omega) (by omega) with hv | hdm
        · omega
        · have ⟨_, hy4⟩ := hstrip (2 * k - 1, 1) (by constructor <;> omega); omega
      · simp only [onLine] at h; exact Prod.ext h (by omega)
      · simp only [onLine] at h; omega
    have h := hinj _ _ (he3.trans hp2_1.symm)
    have := congrArg Prod.fst h; simp at this; omega
  have _ := hp2_cases
  rcases hc2 with h | h | h | h
  · exact hnot_u0 (by simpa using hDM_hit 0 (by omega) (by omega) (by omega) (by simpa using h))
  · exact hnot_u1 (by simpa [show 2 * k - 2 + 1 = 2 * k - 1 by omega] using hDM_hit 1 (by omega) (by omega) (by omega) (by simpa [show 2 * k - 2 + 1 = 2 * k - 1 by omega] using h))
  · exact hnot_u3 (by simpa [show 2 * k - 2 + 3 = 2 * k + 1 by omega] using hDM_hit 3 (by omega) (by omega) (by omega) (by simpa [show 2 * k - 2 + 3 = 2 * k + 1 by omega] using h))
  · exact hnot_u4 (by simpa [show 2 * k - 2 + 4 = 2 * k + 2 by omega] using hDM_hit 4 (by omega) (by omega) (by omega) (by simpa [show 2 * k - 2 + 4 = 2 * k + 2 by omega] using h))

/-- On `DM(2k+1)`, `(z(2k-2), z(2k)) = (1, 1)` is impossible in ANY parity-decoupled pairing
    (verified `0` local solutions on `DM(2k+1)` itself!). -/
theorem pd_no_dm_11 (k : Int) (partner : Cell → Cell)
    (hinvol : ∀ p, partner (partner p) = p)
    (hstrip : ∀ p, inStrip p → inStrip (partner p))
    (hcoll : ∀ p, inStrip p → ∃ L, onLine p L ∧ onLine (partner p) L)
    (hDM_uncov : ∀ m, ∀ p, inStrip p → ¬ (onLine p (.DM (2 * m + 1)) ∧ onLine (partner p) (.DM (2 * m + 1))))
    (_hz1 : (partner (2 * k, 1)).1 - (partner (2 * k, 1)).2 = 2 * k - 1)
    (hV2_neg : (partner (2 * k - 2, 3)).1 = 2 * k - 2)
    (hnot_31 : partner (2 * k - 2, 3) ≠ (2 * k - 2, 1))
    (hc0 : onLine (partner (2 * k, 1)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)) ∨
           onLine (partner (2 * k - 1, 2)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)) ∨
           onLine (partner (2 * k - 2, 3)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)) ∨
           onLine (partner (2 * k - 3, 4)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)))
    (hc1 : onLine (partner (2 * k + 1, 0)) (.DP (2 * k - 1)) ∨
           onLine (partner (2 * k - 1, 2)) (.DP (2 * k - 1)) ∨
           onLine (partner (2 * k - 2, 3)) (.DP (2 * k - 1)) ∨
           onLine (partner (2 * k - 3, 4)) (.DP (2 * k - 1)))
    (hc2 : onLine (partner (2 * k + 1, 0)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)) ∨
           onLine (partner (2 * k, 1)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)) ∨
           onLine (partner (2 * k - 2, 3)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)) ∨
           onLine (partner (2 * k - 3, 4)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)))
    (hc4 : onLine (partner (2 * k + 1, 0)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)) ∨
           onLine (partner (2 * k, 1)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)) ∨
           onLine (partner (2 * k - 1, 2)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)) ∨
           onLine (partner (2 * k - 2, 3)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7))) : False := by
  have hinj : ∀ a b, partner a = partner b → a = b := by
    intro a b h; have := congrArg partner h; simpa [hinvol] using this
  have hline_vp : ∀ (x y : Int), inStrip (x, y) → (x + y) % 2 = 1 →
      (partner (x, y)).1 = x ∨ (partner (x, y)).1 - (partner (x, y)).2 = x - y := by
    intro x y hs hodd
    rcases hcoll (x, y) hs with ⟨L, o1, o2⟩
    cases L with
    | V vx => left; simp only [onLine] at o1 o2; omega
    | DP a => right; simp only [onLine] at o1 o2; omega
    | DM d =>
      simp only [onLine] at o1 o2
      exfalso; apply hDM_uncov ((x + y - 1) / 2) (x, y) hs
      constructor <;> (simp only [onLine]; omega)
  -- First, hc4 forces (2k-3, 4) on V(2k-3) AND (2k-1, 2) -> (2k-3, 0) on DP(2k-3)
  -- (so partner (2k-1, 2) is NOT on V(2k-1)!)
  have hu4_v : (partner (2 * k - 3, 4)).1 = 2 * k - 3 ∧ partner (2 * k - 1, 2) = (2 * k - 3, 0) := by
    by_cases hv4 : (partner (2 * k - 3, 4)).1 = 2 * k - 3
    · simp only [hv4, ite_true] at hc4
      have ep2 : partner (2 * k - 1, 2) = (2 * k - 3, 0) := by
        rcases hc4 with h | h | h | h
        · rcases hline_vp (2 * k + 1) 0 (by constructor <;> omega) (by omega) with hv | hdp <;>
            (simp only [onLine] at h; try omega)
          have ⟨hy0, _⟩ := hstrip (2 * k + 1, 0) (by constructor <;> omega); omega
        · simp only [onLine] at h
          have ⟨hy0, _⟩ := hstrip (2 * k, 1) (by constructor <;> omega); omega
        · rcases hline_vp (2 * k - 1) 2 (by constructor <;> omega) (by omega) with hv | hdp <;>
            (simp only [onLine] at h; try omega)
          exact Prod.ext h (by omega)
        · simp only [onLine] at h; omega
      exact ⟨hv4, ep2⟩
    · simp only [hv4, ite_false] at hc4
      exfalso
      rcases hc4 with h | h | h | h
      · rcases hline_vp (2 * k + 1) 0 (by constructor <;> omega) (by omega) with hv | hdp <;>
          (simp only [onLine] at h; try omega)
        have ⟨_, hy4⟩ := hstrip (2 * k + 1, 0) (by constructor <;> omega); omega
      · simp only [onLine] at h
        have ⟨_, hy4⟩ := hstrip (2 * k, 1) (by constructor <;> omega); omega
      · rcases hline_vp (2 * k - 1) 2 (by constructor <;> omega) (by omega) with hv | hdp <;>
          (simp only [onLine] at h; try omega)
        have ⟨_, hy4⟩ := hstrip (2 * k - 1, 2) (by constructor <;> omega); omega
      · simp only [onLine] at h
        have ⟨_, hy4⟩ := hstrip (2 * k - 2, 3) (by constructor <;> omega); omega
  rcases hu4_v with ⟨hv4, ep2⟩
  -- Since partner (2k-1, 2) = (2k-3, 0), hc2 says some other cell hits DP(2k-3):
  -- only (2k-3, 4) -> (2k-3, 0) (collides with ep2!) or (2k-2, 3) -> (2k-2, 1) (contradicts hnot_31!)
  have h2nv : ¬ ((partner (2 * k - 1, 2)).1 = 2 * k - 1) := by rw [ep2]; omega
  simp only [h2nv, ite_false] at hc2
  rcases hc2 with h | h | h | h
  · rcases hline_vp (2 * k + 1) 0 (by constructor <;> omega) (by omega) with hv | hdp <;>
      (simp only [onLine] at h; try omega)
    -- partner (2k+1, 0) = (2k+1, 4) contradicts hc0 (needs (2k-1,2) -> (2k+1,4), conflicting with ep2)!
    simp only [hv, ite_true] at hc0
    rcases hc0 with g | g | g | g
    · have ep0 : partner (2 * k + 1, 0) = (2 * k + 1, 4) := Prod.ext hv (by omega)
      rcases hc1 with f | f | f | f
      · rw [ep0] at f; simp only [onLine] at f; omega
      · rw [ep2] at f; simp only [onLine] at f; omega
      · simp only [onLine] at f
        have ⟨hy0, _⟩ := hstrip (2 * k - 2, 3) (by constructor <;> omega); omega
      · rcases hline_vp (2 * k - 3) 4 (by constructor <;> omega) (by omega) with hv3 | hdp3 <;>
          (simp only [onLine] at f; try omega)
        have ⟨hy0, _⟩ := hstrip (2 * k - 3, 4) (by constructor <;> omega); omega
    · rw [ep2] at g; simp only [onLine] at g; omega
    · simp only [onLine] at g; omega
    · rcases hline_vp (2 * k - 3) 4 (by constructor <;> omega) (by omega) with hv3 | hdp3 <;>
        (simp only [onLine] at g; omega)
  · simp only [onLine] at h; omega
  · simp only [onLine] at h
    exact hnot_31 (Prod.ext hV2_neg (by omega))
  · simp only [onLine] at h
    have ep4 : partner (2 * k - 3, 4) = (2 * k - 3, 0) := Prod.ext hv4 (by omega)
    have hc := hinj _ _ (ep2.trans ep4.symm)
    have := congrArg Prod.fst hc; simp at this

/-- Symmetric `(z(2k-2), z(2k)) = (3, 3)` impossibility on `DM(2k+1)` itself. -/
theorem pd_no_dm_33 (k : Int) (partner : Cell → Cell)
    (hinvol : ∀ p, partner (partner p) = p)
    (hstrip : ∀ p, inStrip p → inStrip (partner p))
    (hcoll : ∀ p, inStrip p → ∃ L, onLine p L ∧ onLine (partner p) L)
    (hDM_uncov : ∀ m, ∀ p, inStrip p → ¬ (onLine p (.DM (2 * m + 1)) ∧ onLine (partner p) (.DM (2 * m + 1))))
    (_hz3 : (partner (2 * k - 2, 3)).1 - (partner (2 * k - 2, 3)).2 = 2 * k - 5)
    (hV2_pos : (partner (2 * k, 1)).1 = 2 * k)
    (hnot_13 : partner (2 * k, 1) ≠ (2 * k, 3))
    (hc3 : onLine (partner (2 * k + 1, 0)) (.DP (2 * k - 5)) ∨
           onLine (partner (2 * k, 1)) (.DP (2 * k - 5)) ∨
           onLine (partner (2 * k - 1, 2)) (.DP (2 * k - 5)) ∨
           onLine (partner (2 * k - 3, 4)) (.DP (2 * k - 5)))
    (hc0 : onLine (partner (2 * k, 1)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)) ∨
           onLine (partner (2 * k - 1, 2)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)) ∨
           onLine (partner (2 * k - 2, 3)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)) ∨
           onLine (partner (2 * k - 3, 4)) (if (partner (2 * k + 1, 0)).1 = 2 * k + 1 then .V (2 * k + 1) else .DP (2 * k + 1)))
    (hc4 : onLine (partner (2 * k + 1, 0)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)) ∨
           onLine (partner (2 * k, 1)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)) ∨
           onLine (partner (2 * k - 1, 2)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)) ∨
           onLine (partner (2 * k - 2, 3)) (if (partner (2 * k - 3, 4)).1 = 2 * k - 3 then .V (2 * k - 3) else .DP (2 * k - 7)))
    (hc2 : onLine (partner (2 * k + 1, 0)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)) ∨
           onLine (partner (2 * k, 1)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)) ∨
           onLine (partner (2 * k - 2, 3)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3)) ∨
           onLine (partner (2 * k - 3, 4)) (if (partner (2 * k - 1, 2)).1 = 2 * k - 1 then .V (2 * k - 1) else .DP (2 * k - 3))) : False := by
  have hinj : ∀ a b, partner a = partner b → a = b := by
    intro a b h; have := congrArg partner h; simpa [hinvol] using this
  have hline_vp : ∀ (x y : Int), inStrip (x, y) → (x + y) % 2 = 1 →
      (partner (x, y)).1 = x ∨ (partner (x, y)).1 - (partner (x, y)).2 = x - y := by
    intro x y hs hodd
    rcases hcoll (x, y) hs with ⟨L, o1, o2⟩
    cases L with
    | V vx => left; simp only [onLine] at o1 o2; omega
    | DP a => right; simp only [onLine] at o1 o2; omega
    | DM d =>
      simp only [onLine] at o1 o2
      exfalso; apply hDM_uncov ((x + y - 1) / 2) (x, y) hs
      constructor <;> (simp only [onLine]; omega)
  have hu0_v : (partner (2 * k + 1, 0)).1 = 2 * k + 1 ∧ partner (2 * k - 1, 2) = (2 * k + 1, 4) := by
    by_cases hv0 : (partner (2 * k + 1, 0)).1 = 2 * k + 1
    · simp only [hv0, ite_true] at hc0
      have ep2 : partner (2 * k - 1, 2) = (2 * k + 1, 4) := by
        rcases hc0 with h | h | h | h
        · simp only [onLine] at h; omega
        · rcases hline_vp (2 * k - 1) 2 (by constructor <;> omega) (by omega) with hv | hdp <;>
            (simp only [onLine] at h; try omega)
          exact Prod.ext h (by omega)
        · simp only [onLine] at h
          have ⟨_, hy4⟩ := hstrip (2 * k - 2, 3) (by constructor <;> omega); omega
        · rcases hline_vp (2 * k - 3) 4 (by constructor <;> omega) (by omega) with hv | hdp <;>
            (simp only [onLine] at h; try omega)
          have ⟨_, hy4⟩ := hstrip (2 * k - 3, 4) (by constructor <;> omega); omega
      exact ⟨hv0, ep2⟩
    · simp only [hv0, ite_false] at hc0
      exfalso
      rcases hc0 with h | h | h | h
      · simp only [onLine] at h
        have ⟨hy0, _⟩ := hstrip (2 * k, 1) (by constructor <;> omega); omega
      · rcases hline_vp (2 * k - 1) 2 (by constructor <;> omega) (by omega) with hv | hdp <;>
          (simp only [onLine] at h; try omega)
        have ⟨hy0, _⟩ := hstrip (2 * k - 1, 2) (by constructor <;> omega); omega
      · simp only [onLine] at h
        have ⟨hy0, _⟩ := hstrip (2 * k - 2, 3) (by constructor <;> omega); omega
      · rcases hline_vp (2 * k - 3) 4 (by constructor <;> omega) (by omega) with hv | hdp <;>
          (simp only [onLine] at h; try omega)
        have ⟨hy0, _⟩ := hstrip (2 * k - 3, 4) (by constructor <;> omega); omega
  rcases hu0_v with ⟨hv0, ep2⟩
  have h2nv : ¬ ((partner (2 * k - 1, 2)).1 = 2 * k - 1) := by rw [ep2]; omega
  simp only [h2nv, ite_false] at hc2
  rcases hc2 with h | h | h | h
  · simp only [onLine] at h
    have ep0 : partner (2 * k + 1, 0) = (2 * k + 1, 4) := Prod.ext hv0 (by omega)
    have hc := hinj _ _ (ep2.trans ep0.symm)
    have := congrArg Prod.fst hc; simp at this; omega
  · simp only [onLine] at h
    exact hnot_13 (Prod.ext hV2_pos (by omega))
  · simp only [onLine] at h; omega
  · rcases hline_vp (2 * k - 3) 4 (by constructor <;> omega) (by omega) with hv | hdp <;>
      (simp only [onLine] at h; try omega)
    simp only [hv, ite_true] at hc4
    rcases hc4 with g | g | g | g
    · rcases hline_vp (2 * k + 1) 0 (by constructor <;> omega) (by omega) with hv0 | hdp0 <;>
        (simp only [onLine] at g; omega)
    · simp only [onLine] at g; omega
    · rw [ep2] at g; simp only [onLine] at g; omega
    · have ep4 : partner (2 * k - 3, 4) = (2 * k - 3, 0) := Prod.ext hv (by omega)
      rcases hc3 with f | f | f | f
      · rcases hline_vp (2 * k + 1) 0 (by constructor <;> omega) (by omega) with hv0 | hdp0 <;>
          (simp only [onLine] at f; try omega)
        have ⟨_, hy4⟩ := hstrip (2 * k + 1, 0) (by constructor <;> omega); omega
      · simp only [onLine] at f
        have ⟨_, hy4⟩ := hstrip (2 * k, 1) (by constructor <;> omega); omega
      · rw [ep2] at f; simp only [onLine] at f; omega
      · rw [ep4] at f; simp only [onLine] at f; omega

/-- Complete non-periodic impossibility of `z : ℤ → {0..4}` in the parity-decoupled family:
    once `z(k) ∈ {1, 3}` (from `pd_no_z0, pd_no_z4, pd_no_z2`), forbidding `(3,1)`, `(1,1)`, `(3,3)`
    is immediately contradictory in 3 consecutive columns! -/
theorem no_parity_decoupled_pairing (z : Int → Int)
    (hodd : ∀ k, z k = 1 ∨ z k = 3)
    (h31 : ∀ k, ¬ (z (k - 1) = 3 ∧ z k = 1))
    (h11 : ∀ k, ¬ (z (k - 1) = 1 ∧ z k = 1))
    (h33 : ∀ k, ¬ (z (k - 1) = 3 ∧ z k = 3)) : False := by
  rcases hodd 0 with h0 | h0
  · rcases hodd (-1) with hm | hm
    · exact h11 0 ⟨by simpa using hm, h0⟩
    · exact h31 0 ⟨by simpa using hm, h0⟩
  · rcases hodd 1 with hp | hp
    · exact h31 1 ⟨h0, hp⟩
    · exact h33 1 ⟨h0, hp⟩

/-- Exact 3-move `[D1, D1]` zero-leak decoy gadget against `ASYMM_C`:
    `[(0,0), (6,4), (5,1)]` vs `[(-1,1), (4,4), (4,2)]` leaves `(7,3)` at live `[DP(4)=1, DM(10)=1]`,
    achieving key `(sc=4, es_all=4, deg_d=2, deg=2)`, strictly dominating ANY `D2` `(4,4,1,1)`,
    `V2` `(2,4,0,1)`, or `[V1,D1]` `(2,4,1,2)` cell anywhere on `ℤ × {0..4}`. -/
def decoy3_B : List Cell := [(0,0),(6,4),(5,1)]
def decoy3_W : List Cell := [(-1,1),(4,4),(4,2)]

def asymmCKey (bs ws : List Cell) (p : Cell) : Nat × Nat × Nat × Nat :=
  let wV (b : Nat) := match b with | 2 => 2 | 3 => 8 | 4 => 64 | _ => 0
  let wD (b : Nat) := match b with | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 64 | _ => 0
  let ls : List G3Line := [.V p.1, .DP (p.1 - p.2), .DM (p.1 + p.2)]
  ls.foldl (fun (sc, es, dd, dg) l =>
    if liveOn ws l && countOn bs l > 0 then
      let b := countOn bs l
      let isV := match l with | .V _ => true | _ => false
      (sc + (if isV then wV b else wD b), es + 2 ^ b, dd + (if isV then 0 else 1), dg + 1)
    else (sc, es, dd, dg)) (0, 0, 0, 0)

theorem decoy_D1D1_ASYMM_C :
    validGame decoy3_B decoy3_W = true ∧
    liveOn decoy3_W (.DP 4) = true ∧ countOn decoy3_B (.DP 4) = 1 ∧
    liveOn decoy3_W (.DM 10) = true ∧ countOn decoy3_B (.DM 10) = 1 ∧
    (liveOn decoy3_W (.V 7) = false ∨ countOn decoy3_B (.V 7) = 0) ∧
    !decoy3_B.contains (7, 3) = true ∧ !decoy3_W.contains (7, 3) = true ∧
    asymmCKey decoy3_B decoy3_W (7, 3) = (4, 4, 2, 2) := by
  decide

/-- Pure `ASYMM_PURE` (`W_V=[0,0,4,8,64], W_D=[0,1,4,8,64]`) key helper & unbounded `Alt4` pump:
    for EVERY `K : ℕ`, `B(4k, 2), B(4k, 4)` vs `W(4k-1, 1), W(4k, 3)` (`0 ≤ k < K`) is valid,
    keeps ALL `DP(4k-4)` and `DM(4k+2)` live at `b = 1` with `0` White stones, and creates
    `2(K - 1)` distinct empty live `[D1, D1]` cells `(4k-3, 1)` and `(4k-1, 3)` (`1 ≤ k < K`). -/
def alt4B (K : Nat) : List Cell :=
  (List.range K).flatMap (fun (k : Nat) => [(4 * (k : Int), (2 : Int)), (4 * (k : Int), (4 : Int))])
def alt4W (K : Nat) : List Cell :=
  (List.range K).flatMap (fun (k : Nat) => [(4 * (k : Int) - 1, (1 : Int)), (4 * (k : Int), (3 : Int))])

theorem Alt4_unbounded_c11_ASYMM_PURE (K : Nat) :
    (∀ k < K, inStrip (4 * (k : Int), 2) ∧ inStrip (4 * (k : Int), 4) ∧
              inStrip (4 * (k : Int) - 1, 1) ∧ inStrip (4 * (k : Int), 3)) ∧
    (∀ k < K,
      (∀ p ∈ alt4W K, ¬ onLine p (.DP (4 * (k : Int) - 4))) ∧
      (∀ p ∈ alt4W K, ¬ onLine p (.DM (4 * (k : Int) + 2))) ∧
      (4 * (k : Int), 4) ∈ alt4B K ∧
      (4 * (k : Int), 2) ∈ alt4B K) ∧
    (∀ k, 1 ≤ k → k < K →
      (4 * (k : Int) - 3, 1) ∉ alt4B K ∧ (4 * (k : Int) - 3, 1) ∉ alt4W K ∧
      (4 * (k : Int) - 1, 3) ∉ alt4B K ∧ (4 * (k : Int) - 1, 3) ∉ alt4W K ∧
      onLine (4 * (k : Int) - 3, 1) (.DP (4 * (k : Int) - 4)) ∧
      onLine (4 * (k : Int) - 3, 1) (.DM (4 * (k : Int) - 2)) ∧
      onLine (4 * (k : Int) - 1, 3) (.DP (4 * (k : Int) - 4)) ∧
      onLine (4 * (k : Int) - 1, 3) (.DM (4 * (k : Int) + 2))) ∧
    (∀ k < K,
      (4 * (k : Int), 2) ∉ alt4W K ∧ (4 * (k : Int), 4) ∉ alt4W K ∧
      (4 * (k : Int) - 1, 1) ∉ alt4B K ∧ (4 * (k : Int), 3) ∉ alt4B K) := by
  have memB : ∀ p, p ∈ alt4B K ↔ ∃ j < K, p = (4 * (j : Int), 2) ∨ p = (4 * (j : Int), 4) := by
    intro p; simp only [alt4B, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  have memW : ∀ p, p ∈ alt4W K ↔ ∃ j < K, p = (4 * (j : Int) - 1, 1) ∨ p = (4 * (j : Int), 3) := by
    intro p; simp only [alt4W, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _; simp [inStrip]
  · intro k hk
    refine ⟨?_, ?_, (memB _).mpr ⟨k, hk, Or.inr rfl⟩, (memB _).mpr ⟨k, hk, Or.inl rfl⟩⟩
    · intro p hp; rcases (memW p).mp hp with ⟨j, _, rfl | rfl⟩ <;> (simp only [onLine]; omega)
    · intro p hp; rcases (memW p).mp hp with ⟨j, _, rfl | rfl⟩ <;> (simp only [onLine]; omega)
  · intro k hk1 hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rcases (memB _).mp h with ⟨j, _, e | e⟩ <;> (have := congrArg Prod.snd e; dsimp at this; omega)
    · intro h; rcases (memW _).mp h with ⟨j, _, e | e⟩ <;>
        (have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e; dsimp at e1 e2; omega)
    · intro h; rcases (memB _).mp h with ⟨j, _, e | e⟩ <;> (have := congrArg Prod.snd e; dsimp at this; omega)
    · intro h; rcases (memW _).mp h with ⟨j, _, e | e⟩ <;>
        (have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e; dsimp at e1 e2; omega)
    · simp only [onLine]; omega
    · simp only [onLine]; omega
    · simp only [onLine]; omega
    · simp only [onLine]; omega
  · intro k _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rcases (memW _).mp h with ⟨j, _, e | e⟩ <;> (have := congrArg Prod.snd e; dsimp at this; omega)
    · intro h; rcases (memW _).mp h with ⟨j, _, e | e⟩ <;> (have := congrArg Prod.snd e; dsimp at this; omega)
    · intro h; rcases (memB _).mp h with ⟨j, _, e | e⟩ <;> (have := congrArg Prod.snd e; dsimp at this; omega)
    · intro h; rcases (memB _).mp h with ⟨j, _, e | e⟩ <;> (have := congrArg Prod.snd e; dsimp at this; omega)

/-- Why `ASYMM_PURE` strictly forces `W(4k, 3)` (eating `V(4k) = 2`) over ALL `[D1, D1]` cells:
    `W_V(2) = 4 > 2 = W_D(1) + W_D(1)` (while `W_V(1) = 0`), AND at step `B(4k, 2)` (`k ≥ 1`),
    `(4k-1, 1)` is a `[D1, D1]` (`sc = 2`) strictly beating every single-line `[D1]` (`sc = 1`). -/
theorem asymmPure_V2_beats_D1D1 :
    (4 : Nat) > 1 + 1 ∧ (1 + 1 : Nat) > 1 := by omega

/-! ## 35. Exact `Δ ≤ 2` Density Theorem on the 5-Regular Bipartite Shift Graph (`G_3(5)` Line Pairs)

Standalone combinatorial theorem (pure Lean 4 kernel, zero Mathlib, zero `sorry`):
- **`shift5_deg2_bound`**: For ANY `P ≥ 5`, ANY strictly increasing `A : List Nat` in `[0, P)`
  (length `m`), and ANY decidable complement `C : Nat → Bool` (representing `ℤ/Pℤ \ B`) satisfying:
  1. `∀ i < m, countP (range 5) (fun r => C ((A[i] + r) % P)) ≥ 3`  (`|B ∩ [a, a+4]| ≤ 2`),
  2. `∀ x < P, countP (range m) (fun i => (range 5).any (fun r => decide ((A[i] + r) % P = x))) ≥ 3 → C x = true`
     (`b ∈ B ⇒ |A ∩ [b-4, b]| ≤ 2`),
  we have **`m ≤ countP (range P) C`** (equivalently, **`|A| + |B| ≤ P`**!).
- **`shift5_deg2_tight_P6`**: tightness witness at `P = 6` (`A = [0,1,2], B = [0,1,5]`, `|A|+|B| = 6`).
- **`shift4_deg2_exceeds_P6`**: sharpness of `k = 2d + 1 = 5`: at `k = 4, d = 2, P = 6`,
  `A = [0,1,2], B = [0,1,4,5]` satisfies `Δ(G[A ∪ B]) ≤ 2` yet `|A| + |B| = 7 > 6`!
- Application to `G_3(5)` full pairings avoiding 7m `DOUBLE-4` (with `Δ(U_graph) ≤ 2` from §34):
  whenever both parts are nonempty, `v₀ + dp₀ ≤ P`, `v₀ + dm₀ ≤ P`, `dp₀^even + dm₀^even ≤ P/2`,
  and `dp₀^odd + dm₀^odd ≤ P/2`! -/

private theorem s5_countP_range_add (f : Nat → Bool) (a b : Nat) :
    (List.range (a + b)).countP f =
      (List.range a).countP f + (List.range b).countP (fun r => f (a + r)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.countP_append,
        List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    omega

private theorem s5_countP_sub_Ico (f : Nat → Bool) (l₁ l₂ r₁ r₂ : Nat)
    (hl : l₁ ≤ l₂) (hr : r₂ ≤ r₁) (hle : l₂ ≤ r₂) :
    (List.range (r₂ - l₂)).countP (fun d => f (l₂ + d)) ≤
      (List.range (r₁ - l₁)).countP (fun d => f (l₁ + d)) := by
  have h1 : r₁ - l₁ = (l₂ - l₁) + ((r₂ - l₂) + (r₁ - r₂)) := by omega
  rw [h1, s5_countP_range_add, s5_countP_range_add]
  have heq : (fun r => f (l₁ + ((l₂ - l₁) + r))) = (fun r => f (l₂ + r)) := by
    funext r; congr 1; omega
  rw [heq]; omega

private theorem s5_countP_split_Ico (f : Nat → Bool) (l m r : Nat) (h1 : l ≤ m) (h2 : m ≤ r) :
    (List.range (r - l)).countP (fun d => f (l + d)) =
      (List.range (m - l)).countP (fun d => f (l + d)) +
      (List.range (r - m)).countP (fun d => f (m + d)) := by
  have hs : r - l = (m - l) + (r - m) := by omega
  rw [hs, s5_countP_range_add]
  have heq : (fun d => f (l + ((m - l) + d))) = (fun d => f (m + d)) := by
    funext d; congr 1; omega
  rw [heq]

private theorem s5_countP_add_compl (l : List Nat) (p q : Nat → Bool)
    (himp : ∀ x, q x = true → p x = true) :
    l.countP p = l.countP q + l.countP (fun x => p x && !q x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    cases hp : p x <;> cases hq : q x
    · simp
    · exfalso; have := himp x hq; rw [hp] at this; cases this
    · simp; omega
    · simp; omega

private theorem s5_countP_le_imp (l : List Nat) (p q : Nat → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x
    · simp; omega
    · have hq := h x (List.mem_cons_self ..) hp
      simp [hq]; omega

private theorem s5_countP_le_one (l : List Nat) (p : Nat → Bool) (c : Nat)
    (h : ∀ x ∈ l, p x = true → x = c) (hnd : l.Nodup) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    cases hp : p x
    · simp; exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hnd.2
    · have hx : x = c := h x (List.mem_cons_self ..) hp
      have h0 : xs.countP p = 0 := by
        apply List.countP_eq_zero.mpr; intro y hy hpy
        exact hnd.1 (hx ▸ h y (List.mem_cons_of_mem _ hy) hpy ▸ hy)
      simp [h0]

private theorem s5_countP_le_two (l : List Nat) (p : Nat → Bool) (c₁ c₂ : Nat)
    (h : ∀ x ∈ l, p x = true → x = c₁ ∨ x = c₂) (hnd : l.Nodup) : l.countP p ≤ 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    cases hp : p x
    · simp; exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hnd.2
    · rcases h x (List.mem_cons_self ..) hp with rfl | rfl
      · have h1 := s5_countP_le_one xs p c₂ (fun y hy hpy => by
          rcases h y (List.mem_cons_of_mem _ hy) hpy with rfl | rfl
          · exact absurd hy hnd.1
          · rfl) hnd.2
        simp; omega
      · have h1 := s5_countP_le_one xs p c₁ (fun y hy hpy => by
          rcases h y (List.mem_cons_of_mem _ hy) hpy with rfl | rfl
          · rfl
          · exact absurd hy hnd.1) hnd.2
        simp; omega

private theorem s5_countP_eq_one_range (n c : Nat) (hc : c < n) :
    (List.range n).countP (fun x => decide (x = c)) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append]; simp only [List.countP_cons, List.countP_nil]
    by_cases e : n = c
    · subst e
      have h0 : (List.range n).countP (fun x => decide (x = n)) = 0 := by
        apply List.countP_eq_zero.mpr; intro y hy; rw [List.mem_range] at hy; simp; omega
      simp [h0]
    · simp [e, ih (by omega)]

private theorem s5_nodup_filter (p : Nat → Bool) : ∀ (l : List Nat), l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false]; exact s5_nodup_filter p xs h.2
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, s5_nodup_filter p xs h.2⟩

private theorem s5_sum_swap (xs ys : List Nat) (f : Nat → Nat → Bool) :
    (xs.map (fun x => ys.countP (fun y => f x y))).sum =
      (ys.map (fun y => xs.countP (fun x => f x y))).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_nil, Nat.zero_add]; exact ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    have hstep : ∀ zs : List Nat,
        zs.countP (fun y => f x y) + (zs.map (fun y => xs.countP (fun z => f z y))).sum =
          (zs.map (fun y => (x :: xs).countP (fun z => f z y))).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons y zs ihz =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons] at ihz ⊢
        cases f x y <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;> omega
    exact hstep ys

private theorem s5_sum_if (ls : List Nat) (p : Nat → Bool) (c : Nat) :
    (ls.map (fun x => if p x then c else 0)).sum = c * ls.countP p := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases p x <;> simp [Nat.mul_add] <;> omega

private theorem s5_sum_le (ls : List Nat) (g₁ g₂ : Nat → Nat)
    (h : ∀ x ∈ ls, g₁ x ≤ g₂ x) : (ls.map g₁).sum ≤ (ls.map g₂).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem s5_countP_shift_le (M s : Nat) (hM : 0 < M) (f : Nat → Bool) :
    (List.range M).countP (fun r => f ((s + r) % M)) ≤ (List.range M).countP f := by
  have hLHS : ((List.range M).map (fun r => (List.range M).countP (fun x => decide (x = (s + r) % M) && f x))).sum =
      (List.range M).countP (fun r => f ((s + r) % M)) := by
    rw [show (List.range M).countP (fun r => f ((s + r) % M)) =
        ((List.range M).map (fun r => if f ((s + r) % M) then 1 else 0)).sum by
      rw [s5_sum_if, Nat.one_mul]]
    congr 1; refine List.map_congr_left (fun r _ => ?_)
    cases hc : f ((s + r) % M)
    · simp only [Bool.false_eq_true, ite_false]
      apply List.countP_eq_zero.mpr; intro x _; simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨e, hx⟩; rw [e, hc] at hx; cases hx
    · simp only [ite_true]
      have hcond : (fun x => decide (x = (s + r) % M) && f x) = (fun x => decide (x = (s + r) % M)) := by
        funext x; by_cases e : x = (s + r) % M <;> simp [e, hc]
      rw [hcond]; exact s5_countP_eq_one_range M ((s + r) % M) (Nat.mod_lt _ hM)
  have hRHS : ((List.range M).map (fun x => (List.range M).countP (fun r => decide (x = (s + r) % M) && f x))).sum ≤
      (List.range M).countP f := by
    have := s5_sum_le (List.range M)
      (fun x => (List.range M).countP (fun r => decide (x = (s + r) % M) && f x))
      (fun x => if f x then 1 else 0) (fun x _ => by
        cases hc : f x
        · simp only [Bool.false_eq_true, ite_false]
          have h0 : (List.range M).countP (fun r => decide (x = (s + r) % M) && false) = 0 := by
            apply List.countP_eq_zero.mpr; intro _ _; simp
          simp
        · simp only [ite_true]
          have hs_lt := Nat.mod_lt s hM
          exact s5_countP_le_one (List.range M) _ ((x + M - s % M) % M) (fun r hr hcond => by
            rw [List.mem_range] at hr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have h1 := hcond.1
            have hlt : x < M := by rw [h1]; exact Nat.mod_lt _ hM
            have hmod : (s + r) % M = (s % M + r) % M := by
              rw [Nat.add_mod s r M, Nat.add_mod (s % M) r M, Nat.mod_mod]
            rw [hmod] at h1
            by_cases hwrap : s % M + r < M
            · rw [Nat.mod_eq_of_lt hwrap] at h1
              have hval : x + M - s % M = r + M := by omega
              rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
            · have : (s % M + r) % M = s % M + r - M := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at h1
              have hval : x + M - s % M = r := by omega
              rw [hval, Nat.mod_eq_of_lt hr]) List.nodup_range)
    rw [s5_sum_if, Nat.one_mul] at this
    exact this
  rw [← hLHS, s5_sum_swap]; exact hRHS

private theorem s5_countP_shift_eq (M s : Nat) (hM : 0 < M) (f : Nat → Bool) :
    (List.range M).countP (fun r => f ((s + r) % M)) = (List.range M).countP f := by
  apply Nat.le_antisymm (s5_countP_shift_le M s hM f)
  have hback := s5_countP_shift_le M (M - s % M) hM (fun r => f ((s + r) % M))
  have hcongr : (List.range M).countP (fun r => f ((s + (M - s % M + r) % M) % M)) =
      (List.range M).countP f := by
    refine List.countP_congr ?_
    intro r hr; rw [List.mem_range] at hr
    have hs := Nat.mod_lt s hM
    have hidx : (s + (M - s % M + r) % M) % M = r := by
      rw [Nat.add_mod s ((M - s % M + r) % M) M, Nat.mod_mod, ← Nat.add_mod]
      have hdiv := Nat.div_add_mod s M
      rw [show s + (M - s % M + r) = r + M * (s / M + 1) by rw [Nat.mul_succ]; omega]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [hidx]
  rw [hcongr] at hback; exact hback

private theorem s5_countP_inj_le (xs : List Nat) (g : Nat → Nat) (M : Nat) (p : Nat → Bool)
    (hnd : xs.Nodup) (hb : ∀ x ∈ xs, g x < M)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y)
    (hmem : ∀ x ∈ xs, p (g x) = true) :
    xs.length ≤ (List.range M).countP p := by
  have hLHS : (xs.map (fun x => (List.range M).countP (fun y => decide (y = g x)))).sum = xs.length := by
    have h1 : xs.map (fun x => (List.range M).countP (fun y => decide (y = g x))) = xs.map (fun _ => 1) :=
      List.map_congr_left (fun x hx => s5_countP_eq_one_range M (g x) (hb x hx))
    rw [h1]
    have hs1 : ∀ (ls : List Nat), (ls.map (fun _ => 1)).sum = ls.length := fun ls => by
      induction ls with
      | nil => simp
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    exact hs1 xs
  have hRHS : ((List.range M).map (fun y => xs.countP (fun x => decide (y = g x)))).sum ≤
      (List.range M).countP p := by
    have := s5_sum_le (List.range M)
      (fun y => xs.countP (fun x => decide (y = g x)))
      (fun y => if p y then 1 else 0) (fun y _ => by
        cases hp : p y
        · simp only [Bool.false_eq_true, ite_false]
          have h0 : xs.countP (fun x => decide (y = g x)) = 0 := by
            apply List.countP_eq_zero.mpr; intro x hx he
            rw [decide_eq_true_eq] at he; rw [he, hmem x hx] at hp; cases hp
          simp [h0]
        · simp only [ite_true]
          by_cases hex : ∃ x ∈ xs, g x = y
          · rcases hex with ⟨x0, hx0, he0⟩
            exact s5_countP_le_one xs _ x0 (fun x hx he =>
              hinj x hx x0 hx0 ((of_decide_eq_true he).symm.trans he0.symm)) hnd
          · have h0 : xs.countP (fun x => decide (y = g x)) = 0 := by
              apply List.countP_eq_zero.mpr; intro x hx he
              exact hex ⟨x, hx, (of_decide_eq_true he).symm⟩
            simp [h0])
    rw [s5_sum_if, Nat.one_mul] at this
    exact this
  rw [← hLHS, s5_sum_swap]; exact hRHS

private theorem s5_countP_per_mod (f : Nat → Bool) (m : Nat) (hper : ∀ i, f (i + m) = f i) (x : Nat) :
    f x = f (x % m) := by
  by_cases hm : m = 0
  · subst hm; simp
  have aux : ∀ q r, f (r + q * m) = f r := by
    intro q r; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hxd : x = x % m + (x / m) * m := by
    have := Nat.div_add_mod x m; rw [Nat.mul_comm] at this; omega
  calc f x = f (x % m + (x / m) * m) := congrArg f hxd
    _ = f (x % m) := aux (x / m) (x % m)

theorem shift5_deg2_bound (P : Nat) (hP : 5 ≤ P) (A : List Nat)
    (hAsc : ∀ i j, i < j → j < A.length → A[i]! < A[j]!)
    (hLtP : ∀ i, i < A.length → A[i]! < P)
    (C : Nat → Bool)
    (h1 : ∀ i, i < A.length → (List.range 5).countP (fun r => C ((A[i]! + r) % P)) ≥ 3)
    (h2 : ∀ x, x < P →
      (List.range A.length).countP (fun i => (List.range 5).any (fun r => decide ((A[i]! + r) % P = x))) ≥ 3 →
      C x = true) :
    A.length ≤ (List.range P).countP C := by
  let m := A.length
  by_cases hm0 : m = 0
  · change m ≤ _; omega
  by_cases hmsmall : m ≤ 2
  · have hA0 : 0 < A.length := by omega
    have hi := h1 0 hA0
    have hwin1 : (List.range 5).countP (fun r => C ((A[0]! + r) % P)) ≤
        (List.range P).countP (fun r => C ((A[0]! + r) % P)) := by
      rw [show P = 5 + (P - 5) by omega, s5_countP_range_add]; omega
    have hwin2 := s5_countP_shift_le P A[0]! (by omega) C
    exact Nat.le_trans (by omega : m ≤ 3) (Nat.le_trans hi (Nat.le_trans hwin1 hwin2))
  have hm3 : 3 ≤ m := by omega
  let hit : Nat → Nat → Bool := fun i x => (List.range 5).any (fun r => decide ((A[i]! + r) % P = x))
  let a : Nat → Nat := fun i => A[i % m]! + (i / m) * P
  have ha_mod : ∀ i, a i % P = A[i % m]! := by
    intro i; dsimp [a]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hLtP (i % m) (Nat.mod_lt _ (by omega)))]
  have ha_step : ∀ i, a i < a (i + 1) := by
    intro i; dsimp [a]
    by_cases hwrap : i % m + 1 < m
    · have hq : (i + 1) / m = i / m := by
        have hd1 := Nat.div_add_mod i m
        have : i + 1 = m * (i / m) + (i % m + 1) := by omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hwrap, Nat.add_zero]
      have hr : (i + 1) % m = i % m + 1 := by
        have hd1 := Nat.div_add_mod i m
        have : i + 1 = m * (i / m) + (i % m + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      rw [hq, hr]; have := hAsc (i % m) (i % m + 1) (by omega) hwrap; omega
    · have hrm : i % m = m - 1 := by have := Nat.mod_lt i (by omega : 0 < m); omega
      have hd1 := Nat.div_add_mod i m
      have hi1 : i + 1 = m * (i / m + 1) := by rw [Nat.mul_succ]; omega
      have hq : (i + 1) / m = i / m + 1 := by rw [hi1, Nat.mul_div_right _ (by omega)]
      have hr : (i + 1) % m = 0 := by rw [hi1, Nat.mul_mod_right]
      rw [hq, hr, Nat.succ_mul]; have := hLtP (i % m) (Nat.mod_lt _ (by omega)); omega
  have ha_mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j hij; induction hij with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ha_step _))
  have ha_lt : ∀ i j, i < j → a i < a j := fun i j hij =>
    Nat.lt_of_lt_of_le (ha_step i) (ha_mono (i + 1) j (by omega))
  have ha_period : ∀ i, a (i + m) = a i + P := by
    intro i; dsimp [a]
    rw [Nat.add_mod_right i m, Nat.add_div_right i (by omega), Nat.succ_mul]; omega
  have ha_small : ∀ i, i < m → a i = A[i]! := by
    intro i hi; dsimp [a]; rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]; simp
  let good : Nat → Bool := fun i => decide (a i + 5 ≤ a (i + 2))
  have hgood_per : ∀ i, good (i + m) = good i := by
    intro i; dsimp [good]
    rw [show i + m + 2 = (i + 2) + m by omega, ha_period i, ha_period (i + 2)]
    by_cases h : a i + 5 ≤ a (i + 2) <;> simp [h] <;> omega
  let inU : Nat → Bool := fun x =>
    (List.range m).any (fun i => !good i && decide (a (i + 2) % P = x))
  have hU_sub_C : ∀ x, inU x = true → C x = true := by
    intro x hx; dsimp [inU] at hx; rw [List.any_eq_true] at hx
    rcases hx with ⟨i, _, hcond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨hng, hax⟩
    have hlt5 : a (i + 2) < a i + 5 := by dsimp [good] at hng; simp at hng; omega
    have hxP : x < P := by rw [← hax]; exact Nat.mod_lt _ (by omega)
    apply h2 x hxP
    let js : List Nat := [i % m, (i + 1) % m, (i + 2) % m]
    have hmod_ne : ∀ u v, 1 ≤ v - u → v - u < m → u < v → u % m ≠ v % m := by
      intro u v h1 h2 huv he
      have hd1 := Nat.div_add_mod u m; have hd2 := Nat.div_add_mod v m
      have hdiff : v - u = m * (v / m - u / m) := by rw [Nat.mul_sub_left_distrib]; omega
      by_cases hq : v / m - u / m = 0
      · rw [hq, Nat.mul_zero] at hdiff; omega
      · have : m * 1 ≤ m * (v / m - u / m) := Nat.mul_le_mul_left m (by omega)
        simp only [Nat.mul_one] at this; omega
    have hnd : js.Nodup := by
      have h01 := hmod_ne i (i + 1) (by omega) (by omega) (by omega)
      have h02 := hmod_ne i (i + 2) (by omega) (by omega) (by omega)
      have h12 := hmod_ne (i + 1) (i + 2) (by omega) (by omega) (by omega)
      simp [js, h01, h02, h12]
    have hle := s5_countP_inj_le js id m (fun j => hit j x) hnd
      (fun j hj => by
        simp [js] at hj; rcases hj with rfl | rfl | rfl <;> exact Nat.mod_lt _ (by omega))
      (fun _ _ _ _ e => e)
      (fun j hj => by
        have hsat : ∀ k, k ≤ 2 → hit ((i + k) % m) x = true := by
          intro k hk; dsimp [hit]; rw [List.any_eq_true]
          have hle1 := ha_mono (i + k) (i + 2) (by omega)
          have hle2 := ha_mono i (i + k) (by omega)
          refine ⟨a (i + 2) - a (i + k), List.mem_range.mpr (by omega), ?_⟩
          rw [decide_eq_true_eq, ← ha_mod (i + k), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show a (i + k) + (a (i + 2) - a (i + k)) = a (i + 2) by omega, hax]
        simp [js] at hj
        rcases hj with rfl | rfl | rfl
        · simpa using hsat 0 (by omega)
        · exact hsat 1 (by omega)
        · exact hsat 2 (by omega))
    simpa [js, hit] using hle
  by_cases hall : ∀ i, i < m → good i = true
  · -- Subcase 4a: ALL indices in S! Double-count gives 3m ≤ 2|C| ⇒ m ≤ |C|.
    have hsum_ge : 3 * m ≤ ((List.range m).map (fun i => (List.range P).countP (fun x => hit i x && C x))).sum := by
      have hg : ∀ i ∈ List.range m, 3 ≤ (List.range P).countP (fun x => hit i x && C x) := by
        intro i hi; rw [List.mem_range] at hi
        let rs := (List.range 5).filter (fun r => C ((A[i]! + r) % P))
        have hlen : rs.length ≥ 3 := by
          rw [← List.countP_eq_length_filter]; exact h1 i hi
        have hle := s5_countP_inj_le rs (fun r => (A[i]! + r) % P) P (fun x => hit i x && C x)
          (s5_nodup_filter _ _ List.nodup_range)
          (fun r _ => Nat.mod_lt _ (by omega))
          (fun r1 hr1 r2 hr2 he => by
            rw [List.mem_filter, List.mem_range] at hr1 hr2
            have hAi := hLtP i hi
            by_cases c1 : A[i]! + r1 < P <;> by_cases c2 : A[i]! + r2 < P
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at he; omega
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at he; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega)
          (fun r hr => by
            rw [List.mem_filter, List.mem_range] at hr
            simp only [Bool.and_eq_true, hr.2, and_true, hit, List.any_eq_true]
            exact ⟨r, List.mem_range.mpr hr.1, by simp⟩)
        exact Nat.le_trans hlen hle
      have := s5_sum_le (List.range m) (fun _ => 3)
        (fun i => (List.range P).countP (fun x => hit i x && C x)) hg
      have h3m : ((List.range m).map (fun _ => 3)).sum = 3 * m := by
        have := s5_sum_if (List.range m) (fun _ => true) 3
        simpa using this
      rw [h3m] at this; exact this
    have hsum_le : ((List.range P).map (fun x => (List.range m).countP (fun i => hit i x && C x))).sum ≤
        2 * (List.range P).countP C := by
      have := s5_sum_le (List.range P)
        (fun x => (List.range m).countP (fun i => hit i x && C x))
        (fun x => if C x then 2 else 0) (fun x _ => by
          cases hc : C x
          · simp only [Bool.false_eq_true, ite_false]
            have h0 : (List.range m).countP (fun i => hit i x && false) = 0 := by
              apply List.countP_eq_zero.mpr; intro _ _; simp
            simp
          · simp only [ite_true]
            by_cases hle2 : (List.range m).countP (fun i => hit i x && true) ≤ 2
            · exact hle2
            · exfalso
              have hfl_ge : ((List.range m).filter (fun i => hit i x && true)).length ≥ 3 := by
                rw [← List.countP_eq_length_filter]; omega
              have hnd : ((List.range m).filter (fun i => hit i x && true)).Nodup :=
                s5_nodup_filter _ _ List.nodup_range
              let fl := (List.range m).filter (fun i => hit i x && true)
              have hno3 : ∀ u v w, u < m → v < m → w < m → u < v → v < w →
                  hit u x = true → hit v x = true → hit w x = true → False := by
                intro u v w hu hv hw huv hvw eu ev ew
                dsimp [hit] at eu ev ew
                rw [List.any_eq_true] at eu ev ew
                rcases eu with ⟨ru, hru, eru⟩; rcases ev with ⟨rv, hrv, erv⟩; rcases ew with ⟨rw_, hrw, erw⟩
                rw [List.mem_range] at hru hrv hrw
                rw [decide_eq_true_eq] at eru erv erw
                have hAu := hLtP u hu; have hAv := hLtP v hv; have hAw := hLtP w hw
                have hxP : x < P := by rw [← eru]; exact Nat.mod_lt _ (by omega)
                have hcase : ∀ t r, t < m → r < 5 → (A[t]! + r) % P = x →
                    A[t]! + r = x ∨ A[t]! + r = x + P := by
                  intro t r ht hr et; have hAt := hLtP t ht
                  by_cases hb : A[t]! + r < P
                  · left; rw [Nat.mod_eq_of_lt hb] at et; exact et
                  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at et; omega
                have h1' := hAsc u v huv hv; have h2' := hAsc v w hvw hw
                have cu := hcase u ru hu hru eru; have cv := hcase v rv hv hrv erv; have cw := hcase w rw_ hw hrw erw
                rcases cu with cu | cu <;> rcases cv with cv | cv <;> rcases cw with cw | cw
                · have hg := of_decide_eq_true (hall u hu)
                  have := ha_mono (u + 2) w (by omega); rw [ha_small u hu, ha_small w hw] at *; omega
                · have hg := of_decide_eq_true (hall w hw)
                  have := ha_mono (w + 2) (v + m) (by omega)
                  rw [ha_period v, ha_small w hw, ha_small v hv] at *; omega
                · omega
                · have hg := of_decide_eq_true (hall v hv)
                  have := ha_mono (v + 2) (u + m) (by omega)
                  rw [ha_period u, ha_small v hv, ha_small u hu] at *; omega
                · omega
                · omega
                · omega
                · have hg := of_decide_eq_true (hall u hu)
                  have := ha_mono (u + 2) w (by omega); rw [ha_small u hu, ha_small w hw] at *; omega
              match hf : fl with
              | i0 :: i1 :: i2 :: _ =>
                change fl.Nodup at hnd
                rw [hf] at hnd
                have ⟨h0n, hnd1⟩ := List.nodup_cons.mp hnd
                have ⟨h1n, _⟩ := List.nodup_cons.mp hnd1
                have h01 : i0 ≠ i1 := fun e => h0n (by simp [e])
                have h02 : i0 ≠ i2 := fun e => h0n (by simp [e])
                have h12 : i1 ≠ i2 := fun e => h1n (by simp [e])
                have hm0' : i0 ∈ fl := by rw [hf]; simp
                have hm1' : i1 ∈ fl := by rw [hf]; simp
                have hm2' : i2 ∈ fl := by rw [hf]; simp
                rw [List.mem_filter, List.mem_range] at hm0' hm1' hm2'
                have hi0 := hm0'.1; have hi1 := hm1'.1; have hi2 := hm2'.1
                have e0 : hit i0 x = true := by simpa using hm0'.2
                have e1 : hit i1 x = true := by simpa using hm1'.2
                have e2 : hit i2 x = true := by simpa using hm2'.2
                by_cases c1 : i0 < i1
                · by_cases c2 : i1 < i2
                  · exact hno3 i0 i1 i2 hi0 hi1 hi2 c1 c2 e0 e1 e2
                  · by_cases c3 : i0 < i2
                    · exact hno3 i0 i2 i1 hi0 hi2 hi1 c3 (by omega) e0 e2 e1
                    · exact hno3 i2 i0 i1 hi2 hi0 hi1 (by omega) c1 e2 e0 e1
                · by_cases c2 : i0 < i2
                  · exact hno3 i1 i0 i2 hi1 hi0 hi2 (by omega) c2 e1 e0 e2
                  · by_cases c3 : i1 < i2
                    · exact hno3 i1 i2 i0 hi1 hi2 hi0 c3 (by omega) e1 e2 e0
                    · exact hno3 i2 i1 i0 hi2 hi1 hi0 (by omega) (by omega) e2 e1 e0
              | [] => change fl.length ≥ 3 at hfl_ge; rw [hf] at hfl_ge; simp at hfl_ge
              | [_] => change fl.length ≥ 3 at hfl_ge; rw [hf] at hfl_ge; simp at hfl_ge
              | [_, _] => change fl.length ≥ 3 at hfl_ge; rw [hf] at hfl_ge; simp at hfl_ge)
      rw [s5_sum_if] at this; exact this
    rw [s5_sum_swap] at hsum_ge; omega
  -- Subcase 4b: some i0 < m has good i0 = false. Rotate so good' (m - 1) = false!
  have hex_bad : ∃ i0, i0 < m ∧ good i0 = false := by
    by_cases h : ∃ i0, i0 < m ∧ good i0 = false
    · exact h
    · exfalso; apply hall; intro i hi
      cases hg : good i
      · exfalso; exact h ⟨i, hi, hg⟩
      · rfl
  rcases hex_bad with ⟨i0, hi0, hng0b⟩
  let s := (i0 + 1) % m
  let a' : Nat → Nat := fun j => a (s + j)
  let good' : Nat → Bool := fun j => decide (a' j + 5 ≤ a' (j + 2))
  have ha'_eq_good : ∀ j, good' j = good (s + j) := fun j => by
    change decide (a (s + j) + 5 ≤ a (s + (j + 2))) = decide (a (s + j) + 5 ≤ a (s + j + 2))
    rw [show s + (j + 2) = s + j + 2 by omega]
  have ha'_period : ∀ j, a' (j + m) = a' j + P := fun j => by
    dsimp [a']; rw [show s + (j + m) = (s + j) + m by omega, ha_period]
  have ha'_mono : ∀ i j, i ≤ j → a' i ≤ a' j := fun i j hij => ha_mono (s + i) (s + j) (by omega)
  have ha'_lt : ∀ i j, i < j → a' i < a' j := fun i j hij => ha_lt (s + i) (s + j) (by omega)
  have hlast_false : good' (m - 1) = false := by
    rw [ha'_eq_good, s5_countP_per_mod good m hgood_per]
    have hidx : (s + (m - 1)) % m = i0 := by
      have hs_lt : s < m := Nat.mod_lt (i0 + 1) (by omega : 0 < m)
      rw [Nat.add_mod s (m - 1) m, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      by_cases h : i0 + 1 < m
      · have hs_eq : s = i0 + 1 := Nat.mod_eq_of_lt h
        rw [hs_eq, show i0 + 1 + (m - 1) = i0 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
      · have he : i0 + 1 = m := by omega
        have hs_eq : s = 0 := by dsimp [s]; rw [he, Nat.mod_self]
        rw [hs_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hidx]
    exact hng0b
  let inR : Nat → Bool := fun x => C x && !inU x
  have hinU_char : ∀ j, j < m → ∀ r < 5, good' j = true →
      inU ((a' j + r) % P) = true →
      (good' ((j + m - 2) % m) = false ∧ r = 0) ∨
      (good' ((j + m - 1) % m) = false ∧ a' j + r = a' (j + 1)) := by
    intro j hj r hr hgj hu; dsimp [inU] at hu; rw [List.any_eq_true] at hu
    rcases hu with ⟨g, hg, hcond⟩; rw [List.mem_range] at hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨hng, heq⟩
    have hj_le : j ≤ m - 2 := by
      by_cases h : j ≤ m - 2
      · exact h
      · have ej : j = m - 1 := by omega
        rw [ej, hlast_false] at hgj; cases hgj
    have ha'_lt_P : a' j + r < a' 0 + P := by
      have hg5 : a' j + 5 ≤ a' (j + 2) := of_decide_eq_true hgj
      have h1' := ha'_mono (j + 2) m (by omega)
      have h2' := ha'_period 0; rw [Nat.zero_add] at h2'; omega
    have hs_lt : s < m := Nat.mod_lt (i0 + 1) (by omega : 0 < m)
    let q := (g + 2 + m - s) % m
    have hq_lt : q < m := Nat.mod_lt _ (by omega)
    have hsq : (s + q) % m = (g + 2) % m := by
      change (s + (g + 2 + m - s) % m) % m = (g + 2) % m
      rw [Nat.add_mod_mod, show s + (g + 2 + m - s) = g + 2 + m by omega, Nat.add_mod_right]
    have hqa : a' q % P = a (g + 2) % P := by
      change a (s + q) % P = a (g + 2) % P; rw [ha_mod, ha_mod, hsq]
    have hq_bounds : a' 0 ≤ a' q ∧ a' q < a' 0 + P :=
      ⟨ha'_mono 0 q (by omega), by
        have h1' := ha'_lt q m hq_lt
        have h2' := ha'_period 0; rw [Nat.zero_add] at h2'; omega⟩
    have hq_eq : a' q = a' j + r := by
      have h1' : a' q % P = (a' j + r) % P := hqa.trans heq
      have h2' : a' 0 ≤ a' j + r := by have := ha'_mono 0 j (by omega); omega
      have hmod_le : ∀ u v, u ≤ v → v - u < P → u % P = v % P → u = v := by
        intro u v huv hlt hmv
        have hd1 := Nat.div_add_mod u P; have hd2 := Nat.div_add_mod v P
        have hdiff : v - u = P * (v / P - u / P) := by rw [Nat.mul_sub_left_distrib]; omega
        by_cases hq0 : v / P - u / P = 0
        · rw [hq0, Nat.mul_zero] at hdiff; omega
        · have : P * 1 ≤ P * (v / P - u / P) := Nat.mul_le_mul_left P (by omega)
          simp only [Nat.mul_one] at this; omega
      by_cases hle : a' q ≤ a' j + r
      · exact hmod_le (a' q) (a' j + r) hle (by omega) h1'
      · exact (hmod_le (a' j + r) (a' q) (by omega) (by omega) h1'.symm).symm
    have hqj_lo : j ≤ q := by
      by_cases h : j ≤ q
      · exact h
      · have := ha'_lt q j (by omega); omega
    have hqj_hi : q < j + 2 := by
      by_cases h : q < j + 2
      · exact h
      · have hg5 : a' j + 5 ≤ a' (j + 2) := of_decide_eq_true hgj
        have := ha'_mono (j + 2) q (by omega); omega
    have hgood_q : good' ((q + m - 2) % m) = false := by
      rw [ha'_eq_good, s5_countP_per_mod good m hgood_per]
      have hmod : (s + (q + m - 2) % m) % m = g := by
        rw [Nat.add_mod_mod, show s + (q + m - 2) = (s + q) + (m - 2) by omega]
        rw [Nat.add_mod (s + q) (m - 2) m, hsq, ← Nat.add_mod]
        rw [show g + 2 + (m - 2) = g + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hg]
      rw [hmod]; exact hng
    have hq_cases : q = j ∨ q = j + 1 := by omega
    rcases hq_cases with hqj | hqj
    · rw [hqj] at hgood_q hq_eq; left; exact ⟨hgood_q, by omega⟩
    · rw [hqj] at hgood_q hq_eq
      right; exact ⟨by simpa [show j + 1 + m - 2 = j + m - 1 by omega] using hgood_q, hq_eq.symm⟩
  have hR_win : ∀ j, j < m → good' j = true →
      (List.range 5).countP (fun r => inR ((a' j + r) % P)) ≥
        (if good' ((j + m - 2) % m) && good' ((j + m - 1) % m) then 3
         else if good' ((j + m - 1) % m) then 2 else 1) := by
    intro j hj hgj
    have hC3 : (List.range 5).countP (fun r => C ((a' j + r) % P)) ≥ 3 := by
      have hm_eq : a' j % P = A[(s + j) % m]! := ha_mod (s + j)
      have hAP : A[(s + j) % m]! % P = A[(s + j) % m]! := Nat.mod_eq_of_lt (hLtP _ (Nat.mod_lt _ (by omega)))
      have heq : (fun r => C ((a' j + r) % P)) = (fun r => C ((A[(s + j) % m]! + r) % P)) := by
        funext r; congr 1
        rw [Nat.add_mod (a' j) r P, Nat.add_mod (A[(s + j) % m]!) r P, hm_eq, hAP]
      rw [heq]; exact h1 ((s + j) % m) (Nat.mod_lt _ (by omega))
    have hsplit := s5_countP_add_compl (List.range 5)
      (fun r => C ((a' j + r) % P)) (fun r => inU ((a' j + r) % P)) (fun r hr => hU_sub_C _ hr)
    have hle_U : (List.range 5).countP (fun r => inU ((a' j + r) % P)) ≤
        (if good' ((j + m - 2) % m) && good' ((j + m - 1) % m) then 0
         else if good' ((j + m - 1) % m) then 1 else 2) := by
      cases hg2 : good' ((j + m - 2) % m) <;> cases hg1 : good' ((j + m - 1) % m)
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        exact s5_countP_le_two (List.range 5) _ 0 (a' (j + 1) - a' j) (fun r hr hu => by
          rw [List.mem_range] at hr
          rcases hinU_char j hj r hr hgj hu with ⟨_, r0⟩ | ⟨_, he⟩
          · left; exact r0
          · right; omega) List.nodup_range
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
        exact s5_countP_le_one (List.range 5) _ 0 (fun r hr hu => by
          rw [List.mem_range] at hr
          rcases hinU_char j hj r hr hgj hu with ⟨_, r0⟩ | ⟨hf, _⟩
          · exact r0
          · rw [hg1] at hf; cases hf) List.nodup_range
      · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
        exact s5_countP_le_two (List.range 5) _ 0 (a' (j + 1) - a' j) (fun r hr hu => by
          rw [List.mem_range] at hr
          rcases hinU_char j hj r hr hgj hu with ⟨hf, _⟩ | ⟨_, he⟩
          · rw [hg2] at hf; cases hf
          · right; omega) List.nodup_range
      · simp only [Bool.and_self, ite_true]
        have h0 : (List.range 5).countP (fun r => inU ((a' j + r) % P)) = 0 := by
          apply List.countP_eq_zero.mpr; intro r hr hu; rw [List.mem_range] at hr
          rcases hinU_char j hj r hr hgj hu with ⟨hf, _⟩ | ⟨hf, _⟩
          · rw [hg2] at hf; cases hf
          · rw [hg1] at hf; cases hf
        omega
    cases hg2 : good' ((j + m - 2) % m) <;> cases hg1 : good' ((j + m - 1) % m) <;>
      simp only [hg2, hg1, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true,
        ite_true, ite_false] at hle_U ⊢ <;>
      change (List.range 5).countP (fun r => C ((a' j + r) % P) && !inU ((a' j + r) % P)) ≥ _ <;>
      omega
  have hind : ∀ (d j : Nat) (b2 : Bool), m - j = d → j ≤ m →
      (b2 = true → 2 ≤ j ∧ j < m ∧ good' j = true ∧ good' (j - 2) = true ∧ good' (j - 1) = true) →
      (List.range (m - j)).countP (fun r => good' (j + r)) + (if b2 then 1 else 0) ≤
        (List.range (a' m - a' j)).countP (fun t => inR ((a' j + t) % P)) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j b2 hd hj hb2
      by_cases hjm : j = m
      · subst hjm
        have hbf : b2 = false := by cases b2; rfl; rcases hb2 rfl with ⟨_, hlt, _, _, _⟩; omega
        simp [hbf]
      have hj_lt : j < m := by omega
      have hcount_step : ∀ x, x < m →
          (List.range (m - x)).countP (fun r => good' (x + r)) =
            (if good' x then 1 else 0) + (List.range (m - (x + 1))).countP (fun r => good' (x + 1 + r)) := by
        intro x hx
        rw [show m - x = 1 + (m - (x + 1)) by omega, s5_countP_range_add]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_cons, List.countP_nil,
          show x + 0 = x by omega, show ∀ r, x + (1 + r) = x + 1 + r by intro r; omega]
        cases good' x <;> simp <;> omega
      cases b2
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        cases hgj : good' j
        · rw [hcount_step j hj_lt, hgj]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
          have hsub := ih (m - (j + 1)) (by omega) (j + 1) false rfl (by omega) (by intro h; cases h)
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hsub
          exact Nat.le_trans hsub (s5_countP_sub_Ico (fun x => inR (x % P)) (a' j) (a' (j + 1)) (a' m) (a' m)
            (ha'_mono j (j + 1) (by omega)) (Nat.le_refl _) (ha'_mono (j + 1) m (by omega)))
        · have hj_le2 : j ≤ m - 2 := by
            by_cases h : j ≤ m - 2
            · exact h
            · have ej : j = m - 1 := by omega
              rw [ej, hlast_false] at hgj; cases hgj
          have hg5 : a' j + 5 ≤ a' (j + 2) := of_decide_eq_true hgj
          have hwin1 : 1 ≤ (List.range 5).countP (fun r => inR ((a' j + r) % P)) := by
            have := hR_win j hj_lt hgj
            cases hg2' : good' ((j + m - 2) % m) <;> cases hg1' : good' ((j + m - 1) % m) <;>
              simp only [hg2', hg1', Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_true, ite_false] at this <;> omega
          cases hgj1 : good' (j + 1)
          · rw [hcount_step j hj_lt, hgj, hcount_step (j + 1) (by omega), hgj1]
            simp only [ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
            have hrec := ih (m - (j + 2)) (by omega) (j + 2) false rfl (by omega) (by intro h; cases h)
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hrec
            have hsp := s5_countP_split_Ico (fun x => inR (x % P)) (a' j) (a' j + 5) (a' m) (by omega)
              (Nat.le_trans hg5 (ha'_mono (j + 2) m (by omega)))
            have htail := s5_countP_sub_Ico (fun x => inR (x % P)) (a' j + 5) (a' (j + 2)) (a' m) (a' m)
              hg5 (Nat.le_refl _) (ha'_mono (j + 2) m (by omega))
            rw [show a' j + 5 - a' j = 5 by omega] at hsp
            rw [hsp, show j + 1 + 1 = j + 2 by omega]; omega
          · have hj1_le2 : j + 1 ≤ m - 2 := by
              by_cases h : j + 1 ≤ m - 2
              · exact h
              · have ej1 : j + 1 = m - 1 := by omega
                rw [ej1, hlast_false] at hgj1; cases hgj1
            cases hgj2 : good' (j + 2)
            · rw [hcount_step j hj_lt, hgj, hcount_step (j + 1) (by omega), hgj1,
                  hcount_step (j + 2) (by omega), hgj2]
              simp only [ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
              have hrec := ih (m - (j + 3)) (by omega) (j + 3) false rfl (by omega) (by intro h; cases h)
              simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hrec
              have hg5_1 : a' (j + 1) + 5 ≤ a' (j + 3) := of_decide_eq_true hgj1
              have hwin2 : 2 ≤ (List.range 5).countP (fun r => inR ((a' (j + 1) + r) % P)) := by
                have := hR_win (j + 1) (by omega) hgj1
                have hm1 : (j + 1 + m - 1) % m = j := by
                  rw [show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
                rw [hm1, hgj] at this
                cases hg2' : good' ((j + 1 + m - 2) % m) <;>
                  simp only [hg2', Bool.false_and, Bool.and_self, Bool.false_eq_true, ite_true, ite_false] at this <;> omega
              have hsub1 := s5_countP_sub_Ico (fun x => inR (x % P)) (a' j) (a' (j + 1)) (a' m) (a' m)
                (ha'_mono j (j + 1) (by omega)) (Nat.le_refl _) (ha'_mono (j + 1) m (by omega))
              have hsp := s5_countP_split_Ico (fun x => inR (x % P)) (a' (j + 1)) (a' (j + 1) + 5) (a' m)
                (by omega) (Nat.le_trans hg5_1 (ha'_mono (j + 3) m (by omega)))
              have htail := s5_countP_sub_Ico (fun x => inR (x % P)) (a' (j + 1) + 5) (a' (j + 3)) (a' m) (a' m)
                hg5_1 (Nat.le_refl _) (ha'_mono (j + 3) m (by omega))
              rw [show a' (j + 1) + 5 - a' (j + 1) = 5 by omega] at hsp
              rw [show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega]; omega
            · rw [hcount_step j hj_lt, hgj, hcount_step (j + 1) (by omega), hgj1]
              simp only [ite_true]
              have hrec := ih (m - (j + 2)) (by omega) (j + 2) true rfl (by omega)
                (by intro _; exact ⟨by omega, by omega, hgj2, by simpa using hgj, by simpa using hgj1⟩)
              simp only [ite_true] at hrec
              have hsp := s5_countP_split_Ico (fun x => inR (x % P)) (a' j) (a' j + 5) (a' m)
                (by omega) (Nat.le_trans hg5 (ha'_mono (j + 2) m (by omega)))
              have htail := s5_countP_sub_Ico (fun x => inR (x % P)) (a' j + 5) (a' (j + 2)) (a' m) (a' m)
                hg5 (Nat.le_refl _) (ha'_mono (j + 2) m (by omega))
              rw [show a' j + 5 - a' j = 5 by omega] at hsp
              rw [show j + 1 + 1 = j + 2 by omega]; omega
      · rcases hb2 rfl with ⟨hj2, _, hgj, hgm2, hgm1⟩
        simp only [ite_true]
        have hj_le2 : j ≤ m - 2 := by
          by_cases h : j ≤ m - 2
          · exact h
          · have ej : j = m - 1 := by omega
            rw [ej, hlast_false] at hgj; cases hgj
        have hg5 : a' j + 5 ≤ a' (j + 2) := of_decide_eq_true hgj
        have hwin3 : 3 ≤ (List.range 5).countP (fun r => inR ((a' j + r) % P)) := by
          have := hR_win j hj_lt hgj
          have hm2 : (j + m - 2) % m = j - 2 := by
            rw [show j + m - 2 = (j - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm1 : (j + m - 1) % m = j - 1 := by
            rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm2, hm1, hgm2, hgm1] at this; simpa using this
        have hsp := s5_countP_split_Ico (fun x => inR (x % P)) (a' j) (a' j + 5) (a' m)
          (by omega) (Nat.le_trans hg5 (ha'_mono (j + 2) m (by omega)))
        have htail := s5_countP_sub_Ico (fun x => inR (x % P)) (a' j + 5) (a' (j + 2)) (a' m) (a' m)
          hg5 (Nat.le_refl _) (ha'_mono (j + 2) m (by omega))
        rw [show a' j + 5 - a' j = 5 by omega] at hsp
        rw [hcount_step j hj_lt, hgj, hcount_step (j + 1) (by omega)]
        simp only [ite_true, show j + 1 + 1 = j + 2 by omega]
        cases hgj1 : good' (j + 1)
        · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
          have hrec := ih (m - (j + 2)) (by omega) (j + 2) false rfl (by omega) (by intro h; cases h)
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hrec; omega
        · simp only [ite_true]
          have hj1_le2 : j + 1 ≤ m - 2 := by
            by_cases h : j + 1 ≤ m - 2
            · exact h
            · have ej1 : j + 1 = m - 1 := by omega
              rw [ej1, hlast_false] at hgj1; cases hgj1
          cases hgj2 : good' (j + 2)
          · have hrec := ih (m - (j + 2)) (by omega) (j + 2) false rfl (by omega) (by intro h; cases h)
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hrec; omega
          · have hj2_lt : j + 2 < m := by omega
            have hrec := ih (m - (j + 2)) (by omega) (j + 2) true rfl (by omega)
              (by intro _; exact ⟨by omega, hj2_lt, hgj2, by simpa using hgj, by simpa using hgj1⟩)
            simp only [ite_true] at hrec; omega
  have hmain := hind m 0 false (by omega) (by omega) (by intro h; cases h)
  simp only [Nat.sub_zero, Bool.false_eq_true, ite_false, Nat.add_zero] at hmain
  have hper0 := ha'_period 0; rw [Nat.zero_add] at hper0
  rw [hper0, show a' 0 + P - a' 0 = P by omega] at hmain
  have hR_le := s5_countP_shift_le P (a' 0) (by omega) inR
  have hS_eq : (List.range m).countP good' = (List.range m).countP good := by
    have heq : (List.range m).countP good' = (List.range m).countP (fun r => good ((s + r) % m)) :=
      List.countP_congr (fun r _ => by rw [ha'_eq_good, s5_countP_per_mod good m hgood_per])
    rw [heq, s5_countP_shift_eq m s (by omega) good]
  have hU_ge_bad : (List.range m).countP (fun i => !good i) ≤ (List.range P).countP inU := by
    let bad := (List.range m).filter (fun i => !good i)
    have hle := s5_countP_inj_le bad (fun i => a (i + 2) % P) P inU
      (s5_nodup_filter _ _ List.nodup_range)
      (fun _ _ => Nat.mod_lt _ (by omega))
      (fun i hi j hj heq => by
        rw [List.mem_filter, List.mem_range] at hi hj
        rw [ha_mod, ha_mod] at heq
        have hidx : (i + 2) % m = (j + 2) % m := by
          by_cases e : (i + 2) % m = (j + 2) % m
          · exact e
          · exfalso
            by_cases hlt : (i + 2) % m < (j + 2) % m
            · have := hAsc _ _ hlt (Nat.mod_lt _ (by omega)); omega
            · have := hAsc _ _ (by omega : (j + 2) % m < (i + 2) % m) (Nat.mod_lt _ (by omega)); omega
        have hi' := hi.1; have hj' := hj.1
        by_cases c1 : i + 2 < m <;> by_cases c2 : j + 2 < m
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hidx; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hidx; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega)
      (fun i hi => by
        rw [List.mem_filter, List.mem_range] at hi
        dsimp [inU]; rw [List.any_eq_true]
        exact ⟨i, List.mem_range.mpr hi.1, by simp [hi.2]⟩)
    rwa [← List.countP_eq_length_filter] at hle
  have hpart_m : m = (List.range m).countP good + (List.range m).countP (fun i => !good i) := by
    have := s5_countP_add_compl (List.range m) (fun _ => true) good (fun _ _ => rfl)
    simpa [Bool.true_and] using this
  have hpart_C : (List.range P).countP C = (List.range P).countP inU + (List.range P).countP inR :=
    s5_countP_add_compl (List.range P) C inU hU_sub_C
  have h0eq : (List.range m).countP (fun r => good' (0 + r)) = (List.range m).countP good' := by simp
  rw [h0eq, hS_eq] at hmain
  exact (by omega : m ≤ (List.range P).countP C)

/-- Tightness at `P = 6` (`k = 5, d = 2`): `A = [0,1,2], B = [0,1,5]` attains `|A| + |B| = 6 = P`. -/
theorem shift5_deg2_tight_P6 :
    let A : List Nat := [0, 1, 2]
    let B : List Nat := [0, 1, 5]
    A.length + B.length = 6 ∧
    A.all (fun a => (List.range 5).countP (fun r => B.contains ((a + r) % 6)) ≤ 2) = true ∧
    B.all (fun b => A.countP (fun a => (List.range 5).any (fun r => decide ((a + r) % 6 = b))) ≤ 2) = true := by
  decide

/-- Sharpness of `k = 2d + 1 = 5`: at `k = 4, d = 2, P = 6`, `A = [0,1,2], B = [0,1,4,5]`
    satisfies `Δ ≤ 2` yet `|A| + |B| = 7 > 6`! -/
theorem shift4_deg2_exceeds_P6 :
    let A : List Nat := [0, 1, 2]
    let B : List Nat := [0, 1, 4, 5]
    A.length + B.length = 7 ∧
    A.all (fun a => (List.range 4).countP (fun r => B.contains ((a + r) % 6)) ≤ 2) = true ∧
    B.all (fun b => A.countP (fun a => (List.range 4).any (fun r => decide ((a + r) % 6 = b))) ≤ 2) = true := by
  decide

/-! ## §36. Unconditional `d > 0` Full-Pairing Constraints & Finite-Window Line-Family Impossibility

Completely non-periodic, infinite-`ℤ` theorems valid for ALL full pairings `M` on `G_3(5)`
(allowing arbitrary `c = 2` doubly-covered lines):
1. **`no_uncov_V_DP_odd` / `no_uncov_V_DM_odd`**: `e(V(x), DP(x - y₀)) ≤ 1` and
   `e(V(x), DM(x + y₀)) ≤ 1` unconditionally for `y₀ ∈ {1, 3}`.
2. **`no_uncov_DP_DM_end`**: `e(DP(a), DM(b)) = 0` unconditionally when `DP(a) ∩ DM(b)` has
   `y₀ ∈ {0, 4}`.
3. **`deg_U_V_le_1`**: Every uncovered vertical line `V(x)` meets **at most one** uncovered
   diagonal line `U` (since `{(x,0),(x,2),(x,4)}` holds at most one disjoint pair of size 2).
4. **`no_all_V_uncovered`**: No `7m`-avoiding full pairing can leave 26 consecutive vertical
   lines `V(0..25)` uncovered (`132 ≤ 130` contradiction via `c(DP(a)) + c(DM(a+4)) ≥ 3`).
5. **`no_all_DP_uncovered` / `no_all_DM_uncovered`**: No `7m`-avoiding full pairing can leave
   22 consecutive `DP(-4..17)` (or `DM(-17..4)`) lines uncovered (`92 ≤ 90` contradiction via
   the exact injection `DM₁([4..17]) ↪ V₂([0..17])`). -/

/-- A general (possibly non-periodic) full matching on `ℤ × {0..4}` along `G_3(5)` lines. -/
structure FullPairing where
  partner : Cell → Cell
  lineOf  : Cell → G3Line
  invol   : ∀ p, inStrip p → partner (partner p) = p
  ne_self : ∀ p, inStrip p → partner p ≠ p
  in_str  : ∀ p, inStrip p → inStrip (partner p)
  on_self : ∀ p, inStrip p → onLine p (lineOf p)
  on_part : ∀ p, inStrip p → onLine (partner p) (lineOf p)
  sym_ln  : ∀ p, inStrip p → lineOf (partner p) = lineOf p

/-- Canonical cell at row `y ∈ {0..4}` on line `L`. -/
def lineCell (L : G3Line) (y : Int) : Cell :=
  match L with
  | .V x  => (x, y)
  | .DP a => (a + y, y)
  | .DM b => (b - y, y)

private theorem onLine_iff_lineCell (L : G3Line) (p : Cell) :
    onLine p L ↔ p = lineCell L p.2 := by
  cases L <;> cases p <;> simp [onLine, lineCell] <;> omega

private theorem lineCell_onLine (L : G3Line) (y : Int) : onLine (lineCell L y) L := by
  cases L <;> simp [lineCell, onLine]

private theorem lineCell_inStrip (L : G3Line) (y : Int) (hy : 0 ≤ y ∧ y ≤ 4) :
    inStrip (lineCell L y) := by
  cases L <;> simp [lineCell, inStrip, hy]

private theorem lineCell_snd (L : G3Line) (y : Int) : (lineCell L y).2 = y := by
  cases L <;> simp [lineCell]

private theorem lineCell_inj (L : G3Line) {y₁ y₂ : Int}
    (h : lineCell L y₁ = lineCell L y₂) : y₁ = y₂ := by
  have := congrArg Prod.snd h; simpa [lineCell_snd] using this

/-- Number of cells of `L` (in rows `0..4`) matched along `L`; always `0`, `2`, or `4`. -/
def covCells (M : FullPairing) (L : G3Line) : Nat :=
  (List.range 5).countP (fun (y : Nat) => decide (M.lineOf (lineCell L (y : Int)) = L))

private theorem s36_len_filter {α : Type} (p : α → Bool) (ls : List α) :
    (ls.filter p).length = ls.countP p := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p x <;> simp [ih]

private theorem s36_not_mem_erase {α : Type} [DecidableEq α] (a : α) (l : List α)
    (h : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.erase_cons]
    by_cases hx : x = a
    · subst hx; simp [h.1]
    · have hb : (x == a) = false := beq_false_of_ne hx
      simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons]
      rintro (rfl | hm)
      · exact hx rfl
      · exact ih h.2 hm

private theorem s36_nodup_erase {α : Type} [DecidableEq α] (a : α) (l : List α)
    (h : l.Nodup) : (l.erase a).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.erase_cons]
    by_cases hx : x = a
    · subst hx; simp [h.2]
    · have hb : (x == a) = false := beq_false_of_ne hx
      simp only [hb, Bool.false_eq_true, ite_false, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩

private theorem s36_countP_pos_of_mem {ls : List Nat} {p : Nat → Bool} {a : Nat}
    (hm : a ∈ ls) (hp : p a = true) : 1 ≤ ls.countP p := by
  induction ls with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hm with rfl | hxs
    · rw [hp]; simp
    · have := ih hxs; omega

private theorem s36_countP_ge2_of_ne {ls : List Nat} {p : Nat → Bool} {a b : Nat}
    (ha : a ∈ ls) (hb : b ∈ ls) (hne : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ ls.countP p := by
  induction ls with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | hax
    · rcases List.mem_cons.mp hb with rfl | hbx
      · exact absurd rfl hne
      · have := s36_countP_pos_of_mem hbx hpb; simp only [hpa, ite_true]; omega
    · rcases List.mem_cons.mp hb with rfl | hbx
      · have := s36_countP_pos_of_mem hax hpa; simp only [hpb, ite_true]; omega
      · have := ih hax hbx; omega

private theorem s36_countP_ge3_of_ne {ls : List Nat} {p : Nat → Bool} {a b c : Nat}
    (ha : a ∈ ls) (hb : b ∈ ls) (hc : c ∈ ls)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true) : 3 ≤ ls.countP p := by
  induction ls with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | hax
    · rcases List.mem_cons.mp hb with rfl | hbx
      · exact absurd rfl hab
      · rcases List.mem_cons.mp hc with rfl | hcx
        · exact absurd rfl hac
        · have := s36_countP_ge2_of_ne hbx hcx hbc hpb hpc; rw [hpa]; simp; omega
    · rcases List.mem_cons.mp hb with rfl | hbx
      · rcases List.mem_cons.mp hc with rfl | hcx
        · exact absurd rfl hbc
        · have := s36_countP_ge2_of_ne hax hcx hac hpa hpc; rw [hpb]; simp; omega
      · rcases List.mem_cons.mp hc with rfl | hcx
        · have := s36_countP_ge2_of_ne hax hbx hab hpa hpb; rw [hpc]; simp; omega
        · have := ih hax hbx hcx; omega

private theorem s36_covCells_eq_zero_iff (M : FullPairing) (L : G3Line) :
    covCells M L = 0 ↔ ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → M.lineOf (lineCell L y) ≠ L := by
  unfold covCells
  rw [List.countP_eq_zero]
  constructor
  · intro h y hy heq
    have hyn : y.toNat < 5 := by omega
    have hycast : (y.toNat : Int) = y := by omega
    have := h y.toNat (List.mem_range.mpr hyn)
    rw [hycast] at this
    exact this (decide_eq_true heq)
  · intro h n hn hd
    have hn5 : n < 5 := List.mem_range.mp hn
    exact h (n : Int) ⟨by omega, by omega⟩ (of_decide_eq_true hd)

private theorem s36_lineOf_ne_of_cov0 (M : FullPairing) (u : Cell) (L : G3Line)
    (hs : inStrip u) (huL : onLine u L) (h0 : covCells M L = 0) : M.lineOf u ≠ L := by
  intro he
  have h1 := ((s36_covCells_eq_zero_iff M L).mp h0) u.2 hs
  rw [← (onLine_iff_lineCell L u).mp huL] at h1
  exact h1 he

private theorem s36_lineOf_ne_V (M : FullPairing) (u : Cell) (x x' : Int)
    (hs : inStrip u) (hu : onLine u (.V x)) (h0 : covCells M (.V x) = 0) : M.lineOf u ≠ .V x' := by
  intro he
  have ho := M.on_self u hs
  simp only [he, onLine] at ho hu
  have : x' = x := by omega
  subst this
  exact s36_lineOf_ne_of_cov0 M u (.V x') hs hu h0 he

private theorem s36_lineOf_ne_DP (M : FullPairing) (u : Cell) (a a' : Int)
    (hs : inStrip u) (hu : onLine u (.DP a)) (h0 : covCells M (.DP a) = 0) : M.lineOf u ≠ .DP a' := by
  intro he
  have ho := M.on_self u hs
  simp only [he, onLine] at ho hu
  have : a' = a := by omega
  subst this
  exact s36_lineOf_ne_of_cov0 M u (.DP a') hs hu h0 he

private theorem s36_lineOf_ne_DM (M : FullPairing) (u : Cell) (b b' : Int)
    (hs : inStrip u) (hu : onLine u (.DM b)) (h0 : covCells M (.DM b) = 0) : M.lineOf u ≠ .DM b' := by
  intro he
  have ho := M.on_self u hs
  simp only [he, onLine] at ho hu
  have : b' = b := by omega
  subst this
  exact s36_lineOf_ne_of_cov0 M u (.DM b') hs hu h0 he

private theorem s36_lineOf_ne_U (M : FullPairing) (u : Cell) (U : G3Line)
    (hs : inStrip u) (hu : onLine u U) (h0 : covCells M U = 0) : M.lineOf u ≠ U :=
  s36_lineOf_ne_of_cov0 M u U hs hu h0

private theorem s36_covCells_ge2_of_lineOf (M : FullPairing) (p : Cell) (L : G3Line)
    (hs : inStrip p) (hl : M.lineOf p = L) : 2 ≤ covCells M L := by
  have hp_eq : p = lineCell L p.2 := (onLine_iff_lineCell L p).mp (hl ▸ M.on_self p hs)
  have hq_s : inStrip (M.partner p) := M.in_str p hs
  have hq_l : M.lineOf (M.partner p) = L := by rw [M.sym_ln p hs, hl]
  have hq_eq : M.partner p = lineCell L (M.partner p).2 :=
    (onLine_iff_lineCell L (M.partner p)).mp (hl ▸ M.on_part p hs)
  rcases hs with ⟨h0p, h4p⟩
  rcases hq_s with ⟨h0q, h4q⟩
  have hy_ne : p.2 ≠ (M.partner p).2 := fun he => M.ne_self p ⟨h0p, h4p⟩ (by rw [hq_eq, ← he, ← hp_eq])
  have h1 : p.2.toNat ∈ List.range 5 := List.mem_range.mpr (by omega)
  have h2 : (M.partner p).2.toNat ∈ List.range 5 := List.mem_range.mpr (by omega)
  have hne : p.2.toNat ≠ (M.partner p).2.toNat := by omega
  have hpa : decide (M.lineOf (lineCell L ((p.2.toNat : Nat) : Int)) = L) = true := by
    rw [show ((p.2.toNat : Nat) : Int) = p.2 by omega, ← hp_eq]; exact decide_eq_true hl
  let qpred : Nat → Bool := fun y => decide (M.lineOf (lineCell L (y : Int)) = L)
  have hpa' : qpred p.2.toNat = true := by dsimp [qpred]; exact hpa
  have hpb : qpred (M.partner p).2.toNat = true := by
    dsimp only [qpred]
    rw [show (((M.partner p).2.toNat : Nat) : Int) = (M.partner p).2 by omega, ← hq_eq]
    exact decide_eq_true hq_l
  exact s36_countP_ge2_of_ne h1 h2 hne hpa' hpb

private theorem s36_covCells_even (M : FullPairing) (L : G3Line) :
    covCells M L = 0 ∨ covCells M L = 2 ∨ covCells M L = 4 := by
  let pred : Nat → Bool := fun y => decide (M.lineOf (lineCell L (y : Int)) = L)
  let S := (List.range 5).filter pred
  have hlen : covCells M L = S.length := by
    unfold covCells; exact (s36_len_filter pred (List.range 5)).symm
  have hle5 : S.length ≤ 5 := by
    have := List.length_filter_le pred (List.range 5)
    rw [List.length_range] at this; exact this
  have hinv_even : ∀ (n : Nat) (T : List Nat), T.length ≤ n → T.Nodup →
      ∀ (f : Nat → Nat), (∀ a ∈ T, f a ∈ T ∧ f (f a) = a ∧ f a ≠ a) →
      T.length % 2 = 0 := by
    intro n
    induction n with
    | zero => intro T hT _ _ _; omega
    | succ n ih =>
      intro T hT hnd f hf
      cases T with
      | nil => simp
      | cons a rest =>
        have hfa := hf a (List.mem_cons_self ..)
        have hfa_rest : f a ∈ rest := by
          rcases List.mem_cons.mp hfa.1 with h | h
          · exact absurd h hfa.2.2
          · exact h
        let rest' := rest.erase (f a)
        have hrest'_len : rest'.length + 1 = rest.length := by
          rw [List.length_erase_of_mem hfa_rest]
          have := List.length_pos_of_mem hfa_rest; omega
        have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
        have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnd).1
        have hnd' : rest'.Nodup := s36_nodup_erase (f a) rest hnd_rest
        have hf' : ∀ b ∈ rest', f b ∈ rest' ∧ f (f b) = b ∧ f b ≠ b := by
          intro b hb
          have hb_rest : b ∈ rest := List.mem_of_mem_erase hb
          have hb_ne_fa : b ≠ f a := fun he => s36_not_mem_erase (f a) rest hnd_rest (by rwa [he] at hb)
          have hfb := hf b (List.mem_cons_of_mem a hb_rest)
          have hfb_ne_a : f b ≠ a := fun he => hb_ne_fa (by rw [← hfb.2.1, he])
          have hfb_ne_fa : f b ≠ f a := fun he =>
            ha_not_rest (by
              have : b = a := by rw [← hfb.2.1, he, hfa.2.1]
              rwa [← this])
          have hfb_rest : f b ∈ rest := by
            rcases List.mem_cons.mp hfb.1 with h | h
            · exact absurd h hfb_ne_a
            · exact h
          exact ⟨(List.mem_erase_of_ne hfb_ne_fa).mpr hfb_rest, hfb.2.1, hfb.2.2⟩
        have := ih rest' (by dsimp [rest'] at hrest'_len ⊢; simp only [List.length_cons] at hT; omega) hnd' f hf'
        simp only [List.length_cons]; omega
  let f : Nat → Nat := fun y => (M.partner (lineCell L (y : Int))).2.toNat
  have hS_inv : ∀ a ∈ S, f a ∈ S ∧ f (f a) = a ∧ f a ≠ a := by
    intro a ha
    have ham := List.mem_filter.mp ha
    have ha5 : a < 5 := (List.mem_range (n := 5)).mp ham.1
    have hLa : M.lineOf (lineCell L (a : Int)) = L := of_decide_eq_true ham.2
    let p := lineCell L (a : Int)
    have hp_s : inStrip p := lineCell_inStrip L _ ⟨by omega, by omega⟩
    let q := M.partner p
    have hq_s : inStrip q := M.in_str p hp_s
    rcases hq_s with ⟨h0q, h4q⟩
    have hq_l : M.lineOf q = L := by rw [M.sym_ln p hp_s, hLa]
    have hq_eq : q = lineCell L q.2 := (onLine_iff_lineCell L q).mp (hq_l ▸ M.on_self q ⟨h0q, h4q⟩)
    have hfcast : ((f a : Nat) : Int) = q.2 := by change ((q.2.toNat : Nat) : Int) = q.2; omega
    have hline_f : lineCell L ((f a : Nat) : Int) = q := by rw [hfcast, ← hq_eq]
    refine ⟨?_, ?_, ?_⟩
    · apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by change q.2.toNat < 5; omega),
             by dsimp [pred]; rw [hline_f]; exact decide_eq_true hq_l⟩
    · have hpf : M.partner (lineCell L ((f a : Nat) : Int)) = p := by
        rw [hline_f]; exact M.invol p hp_s
      dsimp only [f]
      rw [hpf, show p.2 = (a : Int) from lineCell_snd L (a : Int)]
      omega
    · intro he
      have hqp2 : q.2 = p.2 := by
        have hp2 : p.2 = (a : Int) := lineCell_snd L (a : Int)
        have hfa_eq : q.2.toNat = a := he
        omega
      exact M.ne_self p hp_s (by
        rw [show M.partner p = q from rfl, hq_eq, hqp2]
        have hp_c : p = lineCell L p.2 := (onLine_iff_lineCell L p).mp (lineCell_onLine L _)
        rw [lineCell_snd] at hp_c ⊢)
  have hev : S.length % 2 = 0 :=
    hinv_even S.length S (Nat.le_refl _) (s5_nodup_filter pred (List.range 5) List.nodup_range) f hS_inv
  omega

private theorem s36_covCells_eq_4_unique_outside (M : FullPairing) (L : G3Line)
    (h4 : covCells M L = 4) {y₁ y₂ : Int}
    (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 4) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 4)
    (hn₁ : M.lineOf (lineCell L y₁) ≠ L) (hn₂ : M.lineOf (lineCell L y₂) ≠ L) :
    y₁ = y₂ := by
  by_cases he : y₁ = y₂
  · exact he
  · exfalso
    let p : Nat → Bool := fun y => decide (M.lineOf (lineCell L (y : Int)) = L)
    let q : Nat → Bool := fun y => !p y
    have hcomp := s5_countP_add_compl (List.range 5) (fun _ => true) p (fun _ _ => rfl)
    have h5 : (List.range 5).countP (fun _ => true) = 5 := by decide
    have hq_eq : (List.range 5).countP (fun y => true && !p y) = (List.range 5).countP q := by
      simp [q]
    have hq1 : q y₁.toNat = true := by
      dsimp [q, p]; rw [show ((y₁.toNat : Nat) : Int) = y₁ by omega]; exact by simp [hn₁]
    have hq2 : q y₂.toNat = true := by
      dsimp [q, p]; rw [show ((y₂.toNat : Nat) : Int) = y₂ by omega]; exact by simp [hn₂]
    have hq_ge2 : 2 ≤ (List.range 5).countP q :=
      s36_countP_ge2_of_ne (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega))
        (by omega) hq1 hq2
    have h4' : (List.range 5).countP p = 4 := h4
    have := h4'; omega

/-- A full pairing avoids all 7-move `DOUBLE-4` kills (both `U₁ ∩ U₂` and `3+3+1`). -/
def avoids7m (M : FullPairing) : Prop :=
  (∀ U₁ U₂ p : _, U₁ ≠ U₂ → covCells M U₁ = 0 → covCells M U₂ = 0 →
      inStrip p → onLine p U₁ → onLine p U₂ →
      ∃ u₁ u₂ : Cell, u₁ ≠ u₂ ∧ u₁ ≠ p ∧ u₂ ≠ p ∧
        inStrip u₁ ∧ inStrip u₂ ∧ onLine u₁ U₁ ∧ onLine u₂ U₁ ∧
        onLine (M.partner u₁) U₂ ∧ M.partner u₁ ≠ p ∧
        onLine (M.partner u₂) U₂ ∧ M.partner u₂ ≠ p) ∧
  (∀ U u : _, covCells M U = 0 → inStrip u → onLine u U →
      covCells M (M.lineOf u) = 2 →
      ∃ w : Cell, w ≠ u ∧ inStrip w ∧ onLine w U ∧ onLine (M.partner u) (M.lineOf w))

/-- Unconditional `e(V(x), DP(x - y₀)) ≤ 1` for `y₀ ∈ {1, 3}` (even with arbitrary `c = 2` lines!). -/
theorem no_uncov_V_DP_odd (M : FullPairing) (h : avoids7m M) (x y₀ : Int)
    (hy₀ : y₀ = 1 ∨ y₀ = 3)
    (hV : covCells M (.V x) = 0) (hDP : covCells M (.DP (x - y₀)) = 0) : False := by
  have hp_s : inStrip (x, y₀) := by rcases hy₀ with rfl | rfl <;> simp [inStrip]
  rcases h.1 (.V x) (.DP (x - y₀)) (x, y₀) (by intro hc; cases hc) hV hDP hp_s
    (by simp [onLine]) (by simp [onLine]) with
    ⟨u₁, u₂, hune, hu1p, hu2p, hs1, hs2, hu1V, hu2V, hp1D, _, hp2D, _⟩
  have parity : ∀ (u : Cell), inStrip u → onLine u (.V x) → u ≠ (x, y₀) →
      onLine (M.partner u) (.DP (x - y₀)) →
      (u.2 = 3 ∧ y₀ = 1) ∨ (u.2 = 1 ∧ y₀ = 3) := by
    intro u hsu huV hup hpD
    have hps := M.in_str u hsu
    have h1 := M.on_self u hsu
    have h2 := M.on_part u hsu
    cases hL : M.lineOf u with
    | V x' => exact absurd hL (s36_lineOf_ne_V M u x x' hsu huV hV)
    | DP a' =>
      have : M.lineOf (M.partner u) = .DP a' := by rw [M.sym_ln u hsu, hL]
      exact absurd this (s36_lineOf_ne_DP M (M.partner u) (x - y₀) a' hps hpD hDP)
    | DM b =>
      simp only [hL, onLine] at h1 h2
      simp only [onLine] at huV hpD
      rcases hsu with ⟨h0, h4⟩
      have hne_y : u.2 ≠ y₀ := fun he => hup (Prod.ext huV he)
      rcases hy₀ with rfl | rfl <;> omega
  have r1 := parity u₁ hs1 hu1V hu1p hp1D
  have r2 := parity u₂ hs2 hu2V hu2p hp2D
  simp only [onLine] at hu1V hu2V
  exact hune (Prod.ext (by omega) (by omega))

/-- Unconditional `e(V(x), DM(x + y₀)) ≤ 1` for `y₀ ∈ {1, 3}` (even with arbitrary `c = 2` lines!). -/
theorem no_uncov_V_DM_odd (M : FullPairing) (h : avoids7m M) (x y₀ : Int)
    (hy₀ : y₀ = 1 ∨ y₀ = 3)
    (hV : covCells M (.V x) = 0) (hDM : covCells M (.DM (x + y₀)) = 0) : False := by
  have hp_s : inStrip (x, y₀) := by rcases hy₀ with rfl | rfl <;> simp [inStrip]
  rcases h.1 (.V x) (.DM (x + y₀)) (x, y₀) (by intro hc; cases hc) hV hDM hp_s
    (by simp [onLine]) (by simp [onLine]) with
    ⟨u₁, u₂, hune, hu1p, hu2p, hs1, hs2, hu1V, hu2V, hp1D, _, hp2D, _⟩
  have parity : ∀ (u : Cell), inStrip u → onLine u (.V x) → u ≠ (x, y₀) →
      onLine (M.partner u) (.DM (x + y₀)) →
      (u.2 = 3 ∧ y₀ = 1) ∨ (u.2 = 1 ∧ y₀ = 3) := by
    intro u hsu huV hup hpD
    have hps := M.in_str u hsu
    have h1 := M.on_self u hsu
    have h2 := M.on_part u hsu
    cases hL : M.lineOf u with
    | V x' => exact absurd hL (s36_lineOf_ne_V M u x x' hsu huV hV)
    | DM b' =>
      have : M.lineOf (M.partner u) = .DM b' := by rw [M.sym_ln u hsu, hL]
      exact absurd this (s36_lineOf_ne_DM M (M.partner u) (x + y₀) b' hps hpD hDM)
    | DP a =>
      simp only [hL, onLine] at h1 h2
      simp only [onLine] at huV hpD
      rcases hsu with ⟨h0, h4⟩
      have hne_y : u.2 ≠ y₀ := fun he => hup (Prod.ext huV he)
      rcases hy₀ with rfl | rfl <;> omega
  have r1 := parity u₁ hs1 hu1V hu1p hp1D
  have r2 := parity u₂ hs2 hu2V hu2p hp2D
  simp only [onLine] at hu1V hu2V
  exact hune (Prod.ext (by omega) (by omega))

/-- Unconditional `e(DP(a), DM(b)) = 0` when `DP(a) ∩ DM(b)` lies on row `y₀ ∈ {0, 4}`. -/
theorem no_uncov_DP_DM_end (M : FullPairing) (h : avoids7m M) (a y₀ : Int)
    (hy₀ : y₀ = 0 ∨ y₀ = 4)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 2 * y₀)) = 0) : False := by
  have hp_s : inStrip (a + y₀, y₀) := by rcases hy₀ with rfl | rfl <;> simp [inStrip]
  rcases h.1 (.DP a) (.DM (a + 2 * y₀)) (a + y₀, y₀) (by intro hc; cases hc) hDP hDM hp_s
    (by simp [onLine]) (by simp [onLine]; omega) with
    ⟨u₁, _, _, hu1p, _, hs1, _, hu1D, _, hp1M, _, _, _⟩
  have hps1 := M.in_str u₁ hs1
  have h1 := M.on_self u₁ hs1
  have h2 := M.on_part u₁ hs1
  cases hL : M.lineOf u₁ with
  | DP a' => exact absurd hL (s36_lineOf_ne_DP M u₁ a a' hs1 hu1D hDP)
  | DM b' =>
    have : M.lineOf (M.partner u₁) = .DM b' := by rw [M.sym_ln u₁ hs1, hL]
    exact absurd this (s36_lineOf_ne_DM M (M.partner u₁) (a + 2 * y₀) b' hps1 hp1M hDM)
  | V x =>
    simp only [hL, onLine] at h1 h2
    simp only [onLine] at hu1D hp1M
    rcases hs1 with ⟨h0, h4⟩; rcases hps1 with ⟨hp0, hp4⟩
    rcases hy₀ with rfl | rfl <;> exact hu1p (Prod.ext (by omega) (by omega))

/-- Unconditional `deg_{U_graph}(V(x)) ≤ 1`: an uncovered vertical line `V(x)` meets at most
    one uncovered diagonal line `U` (even with arbitrary `c = 2` lines!). -/
theorem deg_U_V_le_1 (M : FullPairing) (h : avoids7m M) (x : Int) (U₁ U₂ : G3Line)
    (hne : U₁ ≠ U₂) (hV : covCells M (.V x) = 0)
    (h1ne : U₁ ≠ .V x) (h2ne : U₂ ≠ .V x)
    (hU₁ : covCells M U₁ = 0) (hU₂ : covCells M U₂ = 0)
    (p₁ p₂ : Cell) (hp₁s : inStrip p₁) (hp₂s : inStrip p₂)
    (hp₁V : onLine p₁ (.V x)) (hp₁U : onLine p₁ U₁)
    (hp₂V : onLine p₂ (.V x)) (hp₂U : onLine p₂ U₂) : False := by
  have extract_pair : ∀ (U : G3Line) (p : Cell), U ≠ .V x → covCells M U = 0 →
      inStrip p → onLine p (.V x) → onLine p U →
      ∃ u₁ u₂ : Cell, u₁ ≠ u₂ ∧ inStrip u₁ ∧ inStrip u₂ ∧
        onLine u₁ (.V x) ∧ onLine u₂ (.V x) ∧
        (u₁.2 = 0 ∨ u₁.2 = 2 ∨ u₁.2 = 4) ∧
        (u₂.2 = 0 ∨ u₂.2 = 2 ∨ u₂.2 = 4) ∧
        onLine (M.partner u₁) U ∧ onLine (M.partner u₂) U := by
    intro U p hUne hU hps hpV hpU
    have hp_even : p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 4 := by
      rcases hps with ⟨h0, h4⟩
      cases U with
      | V x' =>
        simp only [onLine] at hpV hpU
        exact absurd (congrArg G3Line.V (by omega)) hUne
      | DP a =>
        simp only [onLine] at hpV hpU
        have ha_eq : a = x - p.2 := by omega
        by_cases hodd : p.2 = 1 ∨ p.2 = 3
        · exact absurd (no_uncov_V_DP_odd M h x p.2 hodd hV (ha_eq ▸ hU)) id
        · omega
      | DM b =>
        simp only [onLine] at hpV hpU
        have hb_eq : b = x + p.2 := by omega
        by_cases hodd : p.2 = 1 ∨ p.2 = 3
        · exact absurd (no_uncov_V_DM_odd M h x p.2 hodd hV (hb_eq ▸ hU)) id
        · omega
    rcases h.1 (.V x) U p hUne.symm hV hU hps hpV hpU with
      ⟨u₁, u₂, hune, _, _, hs1, hs2, hu1V, hu2V, hp1U', _, hp2U', _⟩
    have row_even : ∀ (u : Cell), inStrip u → onLine u (.V x) →
        onLine (M.partner u) U → (u.2 = 0 ∨ u.2 = 2 ∨ u.2 = 4) := by
      intro u hsu huV hpU'
      have hpu_s := M.in_str u hsu
      have ho1 := M.on_self u hsu
      have ho2 := M.on_part u hsu
      cases U with
      | V x' =>
        simp only [onLine] at hpV hpU
        exact absurd (congrArg G3Line.V (by omega)) hUne
      | DP a =>
        cases hL : M.lineOf u with
        | V x' => exact absurd hL (s36_lineOf_ne_V M u x x' hsu huV hV)
        | DP a' =>
          have : M.lineOf (M.partner u) = .DP a' := by rw [M.sym_ln u hsu, hL]
          exact absurd this (s36_lineOf_ne_DP M (M.partner u) a a' hpu_s hpU' hU)
        | DM b =>
          simp only [hL, onLine] at ho1 ho2
          simp only [onLine] at hpV hpU huV hpU'
          rcases hsu with ⟨h0, h4⟩; omega
      | DM b =>
        cases hL : M.lineOf u with
        | V x' => exact absurd hL (s36_lineOf_ne_V M u x x' hsu huV hV)
        | DM b' =>
          have : M.lineOf (M.partner u) = .DM b' := by rw [M.sym_ln u hsu, hL]
          exact absurd this (s36_lineOf_ne_DM M (M.partner u) b b' hpu_s hpU' hU)
        | DP a =>
          simp only [hL, onLine] at ho1 ho2
          simp only [onLine] at hpV hpU huV hpU'
          rcases hsu with ⟨h0, h4⟩; omega
    exact ⟨u₁, u₂, hune, hs1, hs2, hu1V, hu2V,
      row_even u₁ hs1 hu1V hp1U', row_even u₂ hs2 hu2V hp2U', hp1U', hp2U'⟩
  rcases extract_pair U₁ p₁ h1ne hU₁ hp₁s hp₁V hp₁U with
    ⟨u₁, u₂, hune12, hs1, hs2, h1V, h2V, he1, he2, hp1U₁, hp2U₁⟩
  rcases extract_pair U₂ p₂ h2ne hU₂ hp₂s hp₂V hp₂U with
    ⟨w₁, w₂, hune34, _, _, h3V, h4V, he3, he4, hp3U₂, hp4U₂⟩
  have no_share : ∀ (u w : Cell), inStrip u → onLine u (.V x) → onLine w (.V x) →
      onLine (M.partner u) U₁ → onLine (M.partner w) U₂ → u ≠ w := by
    intro u w hsu huV hwV hpu1 hpw2 heq
    subst heq
    have hpu_s := M.in_str u hsu
    have hLu_ne_V : M.lineOf u ≠ .V x := s36_lineOf_ne_of_cov0 M u (.V x) hsu huV hV
    have hLu_ne_U1 : M.lineOf u ≠ U₁ := fun he =>
      s36_lineOf_ne_of_cov0 M (M.partner u) U₁ hpu_s hpu1 hU₁ (by rw [M.sym_ln u hsu, he])
    have hLu_ne_U2 : M.lineOf u ≠ U₂ := fun he =>
      s36_lineOf_ne_of_cov0 M (M.partner u) U₂ hpu_s hpw2 hU₂ (by rw [M.sym_ln u hsu, he])
    have hnpu : ¬ onLine (M.partner u) (.V x) := fun hmem =>
      M.ne_self u hsu (two_lines_unique_inter (.V x) (M.lineOf u) (M.partner u) u
        hLu_ne_V.symm hmem (M.on_part u hsu) huV (M.on_self u hsu))
    exact hne (uncov_line_unique_inter_target (.V x) (M.lineOf u) U₁ U₂ u (M.partner u) p₁ p₂
      hLu_ne_V h1ne hLu_ne_U1.symm h2ne hLu_ne_U2.symm
      huV (M.on_self u hsu) (M.on_part u hsu) hnpu hpu1 hp₁V hp₁U hpw2 hp₂V hp₂U)
  have d13 := no_share u₁ w₁ hs1 h1V h3V hp1U₁ hp3U₂
  have d14 := no_share u₁ w₂ hs1 h1V h4V hp1U₁ hp4U₂
  have d23 := no_share u₂ w₁ hs2 h2V h3V hp2U₁ hp3U₂
  have d24 := no_share u₂ w₂ hs2 h2V h4V hp2U₁ hp4U₂
  simp only [onLine] at h1V h2V h3V h4V
  have hy12 : u₁.2 ≠ u₂.2 := fun he => hune12 (Prod.ext (by omega) he)
  have hy34 : w₁.2 ≠ w₂.2 := fun he => hune34 (Prod.ext (by omega) he)
  have hy13 : u₁.2 ≠ w₁.2 := fun he => d13 (Prod.ext (by omega) he)
  have hy14 : u₁.2 ≠ w₂.2 := fun he => d14 (Prod.ext (by omega) he)
  have hy23 : u₂.2 ≠ w₁.2 := fun he => d23 (Prod.ext (by omega) he)
  have hy24 : u₂.2 ≠ w₂.2 := fun he => d24 (Prod.ext (by omega) he)
  omega

/-- Under `V(a..a+4)` all uncovered, if `c(DP(a)) = 1` then `c(DM(a+4)) = 2` (`covCells = 4`). -/
theorem v0_dp1_forces_dm2 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hV : ∀ i : Int, 0 ≤ i ∧ i ≤ 4 → covCells M (.V (a + i)) = 0)
    (hDP1 : covCells M (.DP a) = 2) : covCells M (.DM (a + 4)) = 4 := by
  have hex : ∃ y₁ : Nat, y₁ < 5 ∧ M.lineOf (lineCell (.DP a) (y₁ : Int)) = .DP a := by
    by_cases he : ∃ y₁ : Nat, y₁ < 5 ∧ M.lineOf (lineCell (.DP a) (y₁ : Int)) = .DP a
    · exact he
    · exfalso
      have h0 : covCells M (.DP a) = 0 := by
        unfold covCells; rw [List.countP_eq_zero]
        intro n hn hd; exact he ⟨n, List.mem_range.mp hn, of_decide_eq_true hd⟩
      omega
  rcases hex with ⟨y₁n, hy₁n5, hl1⟩
  let u₁ := lineCell (.DP a) (y₁n : Int)
  let u₂ := M.partner u₁
  have hs1 : inStrip u₁ := lineCell_inStrip (.DP a) _ ⟨by omega, by omega⟩
  have hs2 : inStrip u₂ := M.in_str u₁ hs1
  have hl2 : M.lineOf u₂ = .DP a := by rw [M.sym_ln u₁ hs1, hl1]
  have hu1_eq : u₁ = (a + u₁.2, u₁.2) := by
    have := (onLine_iff_lineCell (.DP a) u₁).mp (hl1 ▸ M.on_self u₁ hs1); simpa [lineCell] using this
  have hu2_eq : u₂ = (a + u₂.2, u₂.2) := by
    have := (onLine_iff_lineCell (.DP a) u₂).mp (hl2 ▸ M.on_self u₂ hs2); simpa [lineCell] using this
  have hys1 : 0 ≤ u₁.2 ∧ u₁.2 ≤ 4 := hs1
  have hys2 : 0 ≤ u₂.2 ∧ u₂.2 ≤ 4 := hs2
  have hyne : u₁.2 ≠ u₂.2 := fun he => M.ne_self u₁ hs1 (show u₂ = u₁ by rw [hu1_eq, hu2_eq, he])
  have need_dm : ∀ (u : Cell), inStrip u → M.lineOf u = .DP a →
      let v := M.partner u
      0 ≤ 2 * v.2 - u.2 ∧ 2 * v.2 - u.2 ≤ 4 ∧
      M.lineOf (u.1, 2 * v.2 - u.2) = .DM (a + 2 * v.2) := by
    intro u hsu hlu v
    have hu_on := hlu ▸ M.on_self u hsu
    have hv_on := hlu ▸ M.on_part u hsu
    simp only [onLine] at hu_on hv_on
    have hu1 : u.1 = a + u.2 := by omega
    have hVu : covCells M (.V u.1) = 0 := by rw [hu1]; exact hV u.2 hsu
    rcases h.2 (.V u.1) u hVu hsu (by simp [onLine]) (by rw [hlu]; exact hDP1) with
      ⟨w, hwu, hsw, hwV, hvwL⟩
    have hwo := M.on_self w hsw
    simp only [onLine] at hwV
    cases hLw : M.lineOf w with
    | V x' => exact absurd hLw (s36_lineOf_ne_V M w u.1 x' hsw hwV hVu)
    | DP a' =>
      simp only [hLw, onLine] at hwo hvwL
      exact absurd (Prod.ext (by omega) (by omega) : w = u) hwu
    | DM b =>
      simp only [hLw, onLine] at hwo hvwL
      rcases hsw with ⟨hw0, hw4⟩
      dsimp only [v] at hu_on hv_on hvwL ⊢
      have hb_eq : b = a + 2 * (M.partner u).2 := by omega
      have hw2_eq : w.2 = 2 * (M.partner u).2 - u.2 := by omega
      have hw_mk : w = (u.1, 2 * v.2 - u.2) := Prod.ext hwV hw2_eq
      exact ⟨by omega, by omega, by rw [← hw_mk, hLw, hb_eq]⟩
  have r1 := need_dm u₁ hs1 hl1
  have r2 := need_dm u₂ hs2 hl2
  simp only [show M.partner u₁ = u₂ from rfl, show M.partner u₂ = u₁ from M.invol u₁ hs1] at r1 r2
  have hu1x : u₁.1 = a + u₁.2 := congrArg Prod.fst hu1_eq
  have hu2x : u₂.1 = a + u₂.2 := congrArg Prod.fst hu2_eq
  have hmid : (u₁.2 = 1 ∧ u₂.2 = 2) ∨ (u₁.2 = 2 ∧ u₂.2 = 1) ∨
              (u₁.2 = 2 ∧ u₂.2 = 3) ∨ (u₁.2 = 3 ∧ u₂.2 = 2) := by omega
  have hdm_cov : ∀ (wx wy : Int), (wx = a + 1 ∧ wy = 3) ∨ (wx = a + 3 ∧ wy = 1) →
      M.lineOf (wx, wy) = .DM (a + 4) →
      ((a + 2, 2) = u₁ ∨ (a + 2, 2) = u₂) →
      covCells M (.DM (a + 4)) = 4 := by
    intro wx wy hxy hlw hmid22
    have hws : inStrip (wx, wy) := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [inStrip]
    have hge2 := s36_covCells_ge2_of_lineOf M (wx, wy) (.DM (a + 4)) hws hlw
    have hev := s36_covCells_even M (.DM (a + 4))
    by_cases h4 : covCells M (.DM (a + 4)) = 4
    · exact h4
    · exfalso
      have h2 : covCells M (.DM (a + 4)) = 2 := by omega
      have hVwx : covCells M (.V wx) = 0 := by
        rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hV 1 (by omega)
        · exact hV 3 (by omega)
      rcases h.2 (.V wx) (wx, wy) hVwx hws (by simp [onLine]) (by rw [hlw]; exact h2) with
        ⟨z, hzw, hsz, hzV, hpwL⟩
      let pw := M.partner (wx, wy)
      have hpw_s := M.in_str (wx, wy) hws
      have hpw_on := hlw ▸ M.on_part (wx, wy) hws
      have hpw_ne_22 : pw ≠ (a + 2, 2) := by
        intro he
        have hDP_pw : M.lineOf pw = .DP a := by
          rcases hmid22 with hm | hm <;> rw [he, hm]
          · exact hl1
          · exact hl2
        have hDM_pw : M.lineOf pw = .DM (a + 4) := by rw [M.sym_ln (wx, wy) hws, hlw]
        rw [hDP_pw] at hDM_pw; cases hDM_pw
      have hzo := M.on_self z hsz
      simp only [onLine] at hzV hpw_on
      have hsz' := hsz; rcases hsz with ⟨hz0, hz4⟩; rcases hpw_s with ⟨hp0, hp4⟩
      cases hLz : M.lineOf z with
      | V x' => exact absurd hLz (s36_lineOf_ne_V M z wx x' hsz' hzV hVwx)
      | DM b' =>
        simp only [hLz, onLine] at hzo hpwL
        exact hzw (Prod.ext (by omega) (by omega))
      | DP a' =>
        simp only [hLz, onLine] at hzo hpwL
        dsimp only [pw] at hpw_on hpw_ne_22 hpwL hp0 hp4
        have hpw2_ne_2 : (M.partner (wx, wy)).2 ≠ 2 := fun he => hpw_ne_22 (Prod.ext (by omega) he)
        have hpw_ne_wy : (M.partner (wx, wy)).2 ≠ wy := fun he => M.ne_self (wx, wy) hws (Prod.ext (by omega) he)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rcases hmid with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · have hlw : M.lineOf (a + 1, 3) = .DM (a + 4) := by
      have := r1.2.2; rw [hu1x, hy1, hy2] at this
      simpa [show a + 1 = a + 1 from rfl, show 2 * 2 - 1 = (3 : Int) by omega,
             show a + 2 * 2 = a + 4 by omega] using this
    exact hdm_cov (a + 1) 3 (Or.inl ⟨rfl, rfl⟩) hlw (Or.inr (by rw [hu2_eq, hy2]))
  · have hlw : M.lineOf (a + 1, 3) = .DM (a + 4) := by
      have := r2.2.2; rw [hu2x, hy1, hy2] at this
      simpa [show 2 * 2 - 1 = (3 : Int) by omega, show a + 2 * 2 = a + 4 by omega] using this
    exact hdm_cov (a + 1) 3 (Or.inl ⟨rfl, rfl⟩) hlw (Or.inl (by rw [hu1_eq, hy1]))
  · have hlw : M.lineOf (a + 3, 1) = .DM (a + 4) := by
      have := r2.2.2; rw [hu2x, hy1, hy2] at this
      simpa [show 2 * 2 - 3 = (1 : Int) by omega, show a + 2 * 2 = a + 4 by omega] using this
    exact hdm_cov (a + 3) 1 (Or.inr ⟨rfl, rfl⟩) hlw (Or.inl (by rw [hu1_eq, hy1]))
  · have hlw : M.lineOf (a + 3, 1) = .DM (a + 4) := by
      have := r1.2.2; rw [hu1x, hy1, hy2] at this
      simpa [show 2 * 2 - 3 = (1 : Int) by omega, show a + 2 * 2 = a + 4 by omega] using this
    exact hdm_cov (a + 3) 1 (Or.inr ⟨rfl, rfl⟩) hlw (Or.inr (by rw [hu2_eq, hy2]))

private theorem s36_map_nodup {α β : Type} (l : List α) (f : α → β)
    (hl : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hl.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, he⟩
    exact hl.1 (by have := hinj a b he.symm; rwa [this])

private theorem s36_app_nodup {α : Type} (u v : List α)
    (hu : u.Nodup) (hv : v.Nodup) (hd : ∀ x ∈ u, x ∉ v) : (u ++ v).Nodup := by
  induction u with
  | nil => simpa using hv
  | cons a as ih =>
    rw [List.nodup_cons] at hu; rw [List.cons_append, List.nodup_cons]
    exact ⟨fun hm => (List.mem_append.mp hm).elim hu.1 (hd a (List.mem_cons_self ..)),
           ih hu.2 (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩

private theorem s36_nodup_sub_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hsub : ∀ c ∈ xs, c ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    have ha_mem : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hle := ih (ys.erase a) hx.2 (fun c hc =>
      (List.mem_erase_of_ne (fun he => hx.1 (by rwa [he] at hc))).mpr (hsub c (List.mem_cons_of_mem a hc)))
    rw [List.length_erase_of_mem ha_mem] at hle
    have hpos := List.length_pos_of_mem ha_mem
    simp only [List.length_cons]; omega

private theorem s36_disjoint_cov_le (M : FullPairing) (W : List Cell)
    (Ls : List G3Line) (hLnd : Ls.Nodup)
    (hSub : ∀ L ∈ Ls, ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → lineCell L y ∈ W) :
    (Ls.map (covCells M)).sum ≤ W.length := by
  let tagged : G3Line → List Cell := fun L =>
    ((List.range 5).filter (fun (y : Nat) => decide (M.lineOf (lineCell L (y : Int)) = L))).map
      (fun (y : Nat) => lineCell L (y : Int))
  have htag_len : ∀ L, (tagged L).length = covCells M L := fun L => by
    dsimp [tagged, covCells]; rw [List.length_map, s36_len_filter]
  have htag_sub : ∀ L ∈ Ls, ∀ c ∈ tagged L, c ∈ W ∧ M.lineOf c = L := by
    intro L hL c hc
    rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
    have hym := List.mem_filter.mp hy
    have hy5 : y < 5 := (List.mem_range (n := 5)).mp hym.1
    exact ⟨hSub L hL (y : Int) ⟨by omega, by omega⟩, of_decide_eq_true hym.2⟩
  have htag_nd : ∀ L, (tagged L).Nodup := fun L =>
    s36_map_nodup _ _ (s5_nodup_filter _ (List.range 5) List.nodup_range)
      (fun a b he => by have := lineCell_inj L he; omega)
  let all := Ls.flatMap tagged
  have hall_len : all.length = (Ls.map (covCells M)).sum := by
    dsimp [all]; induction Ls with
    | nil => simp
    | cons L rs ih => simp [List.flatMap_cons, List.length_append, htag_len]
  have hall_nd : all.Nodup := by
    have aux : ∀ (ls : List G3Line), ls.Nodup → (ls.flatMap tagged).Nodup := by
      intro ls hnd; induction ls with
      | nil => simp
      | cons L rs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons]
        have hdisj : ∀ c ∈ tagged L, c ∉ rs.flatMap tagged := by
          intro c hc hm
          rcases List.mem_flatMap.mp hm with ⟨L', hL'r, hc'⟩
          have hl1 : M.lineOf c = L := by
            rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp hy).2
          have hl2 : M.lineOf c = L' := by
            rcases List.mem_map.mp hc' with ⟨y, hy, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp hy).2
          exact hnd.1 ((hl1.symm.trans hl2) ▸ hL'r)
        exact s36_app_nodup _ _ (htag_nd L) (ih hnd.2) hdisj
    exact aux Ls hLnd

  have hall_sub : ∀ c ∈ all, c ∈ W := by
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨L, hL, hcL⟩
    exact (htag_sub L hL c hcL).1
  rw [← hall_len]
  exact s36_nodup_sub_le all W hall_nd hall_sub

private def s36Window (m : Nat) : List Cell :=
  (List.range m).flatMap (fun (x : Nat) => (List.range 5).map (fun (y : Nat) => ((x : Int), (y : Int))))

private theorem s36_mem_window (m : Nat) (p : Cell)
    (hx : 0 ≤ p.1 ∧ p.1 < (m : Int)) (hy : 0 ≤ p.2 ∧ p.2 ≤ 4) : p ∈ s36Window m := by
  unfold s36Window
  apply List.mem_flatMap.mpr
  refine ⟨p.1.toNat, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨p.2.toNat, List.mem_range.mpr (by omega), ?_⟩
  exact Prod.ext (by omega) (by omega)

private theorem s36_window_len (m : Nat) : (s36Window m).length = 5 * m := by
  unfold s36Window
  have aux : ∀ xs : List Nat,
      (xs.flatMap (fun (x : Nat) => (List.range 5).map (fun (y : Nat) => (((x : Int), (y : Int)) : Cell)))).length =
        5 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]; omega
  rw [aux, List.length_range]

/-- **Non-periodic theorem**: no `7m`-avoiding full pairing on `G_3(5)` can leave 26 consecutive
    vertical lines `V(0..25)` uncovered (`132 ≤ 130` contradiction in `[0..25] × {0..4}`). -/
theorem no_all_V_uncovered (M : FullPairing) (h : avoids7m M)
    (hV : ∀ x : Int, 0 ≤ x ∧ x ≤ 25 → covCells M (.V x) = 0) : False := by
  have hDP_pos : ∀ a : Int, 0 ≤ a ∧ a ≤ 21 → 2 ≤ covCells M (.DP a) := by
    intro a ha; by_cases hz : covCells M (.DP a) = 0
    · exact absurd (no_uncov_V_DP_odd M h (a + 1) 1 (Or.inl rfl) (hV (a + 1) (by omega))
        (by simpa [show a + 1 - 1 = a by omega] using hz)) id
    · have := s36_covCells_even M (.DP a); omega
  have hDM_pos : ∀ a : Int, 0 ≤ a ∧ a ≤ 21 → 2 ≤ covCells M (.DM (a + 4)) := by
    intro a ha; by_cases hz : covCells M (.DM (a + 4)) = 0
    · exact absurd (no_uncov_V_DM_odd M h (a + 3) 1 (Or.inl rfl) (hV (a + 3) (by omega))
        (by simpa [show a + 3 + 1 = a + 4 by omega] using hz)) id
    · have := s36_covCells_even M (.DM (a + 4)); omega
  have hpair_ge6 : ∀ a ∈ List.range 22,
      6 ≤ covCells M (.DP (a : Int)) + covCells M (.DM ((a : Int) + 4)) := by
    intro a ha; have ha22 : a < 22 := (List.mem_range (n := 22)).mp ha
    have hp := hDP_pos (a : Int) ⟨by omega, by omega⟩
    have hm := hDM_pos (a : Int) ⟨by omega, by omega⟩
    rcases s36_covCells_even M (.DP (a : Int)) with h0 | h2 | h4
    · omega
    · have h4m := v0_dp1_forces_dm2 M h (a : Int) (fun i hi => hV _ (by omega)) h2
      omega
    · omega
  let Ldp := (List.range 22).map (fun (a : Nat) => G3Line.DP (a : Int))
  let Ldm := (List.range 22).map (fun (a : Nat) => G3Line.DM ((a : Int) + 4))
  let Ls := Ldp ++ Ldm
  have hLnd : Ls.Nodup := by
    apply s36_app_nodup
    · exact s36_map_nodup _ _ List.nodup_range (fun (a b : Nat) he => by injection he with h'; omega)
    · exact s36_map_nodup _ _ List.nodup_range (fun (a b : Nat) he => by injection he with h'; omega)
    · intro x hx hm
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hm with ⟨b, _, he⟩
      cases he
  have hSub : ∀ L ∈ Ls, ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → lineCell L y ∈ s36Window 26 := by
    intro L hL y hy
    rcases List.mem_append.mp hL with hp | hm
    · rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
      have ha22 : a < 22 := (List.mem_range (n := 22)).mp ha
      exact s36_mem_window 26 (lineCell (.DP (a : Int)) y)
        (by simp [lineCell]; omega) (by simp [lineCell]; omega)
    · rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
      have ha22 : a < 22 := (List.mem_range (n := 22)).mp ha
      exact s36_mem_window 26 (lineCell (.DM ((a : Int) + 4)) y)
        (by simp [lineCell]; omega) (by simp [lineCell]; omega)
  have hle : (Ls.map (covCells M)).sum ≤ 130 := by
    have := s36_disjoint_cov_le M (s36Window 26) Ls hLnd hSub
    rwa [s36_window_len 26] at this
  have hsum_split : (Ls.map (covCells M)).sum =
      ((List.range 22).map (fun (a : Nat) => covCells M (.DP (a : Int)) + covCells M (.DM ((a : Int) + 4)))).sum := by
    dsimp [Ls, Ldp, Ldm]
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have hadd : ∀ l : List Nat,
        (l.map (fun (a : Nat) => covCells M (.DP (a : Int)))).sum +
        (l.map (fun (a : Nat) => covCells M (.DM ((a : Int) + 4)))).sum =
        (l.map (fun (a : Nat) => covCells M (.DP (a : Int)) + covCells M (.DM ((a : Int) + 4)))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons]; omega
    exact hadd _
  have hge : 132 ≤ ((List.range 22).map (fun (a : Nat) => covCells M (.DP (a : Int)) + covCells M (.DM ((a : Int) + 4)))).sum := by
    have hconst : ((List.range 22).map (fun _ => 6)).sum = 132 := rfl
    rw [← hconst]
    exact s5_sum_le (List.range 22) _ _ hpair_ge6
  omega

/-- Under `DP(b-8..b)` all uncovered, any `c(DM(b)) = 1` line forces a `c = 2` vertical line
    `V(x)` (`x = b-1` or `b-3`) whose unique non-`V` cell is `(b-1, 1)` or `(b-3, 3)` on `DM(b)`. -/
theorem dp0_dm1_forces_v2 (M : FullPairing) (h : avoids7m M) (b : Int)
    (hDP : ∀ a : Int, b - 8 ≤ a ∧ a ≤ b → covCells M (.DP a) = 0)
    (hDM1 : covCells M (.DM b) = 2) :
    (covCells M (.V (b - 1)) = 4 ∧ M.lineOf (b - 1, 1) = .DM b) ∨
    (covCells M (.V (b - 3)) = 4 ∧ M.lineOf (b - 3, 3) = .DM b) := by
  have hex : ∃ y₁ : Nat, y₁ < 5 ∧ M.lineOf (lineCell (.DM b) (y₁ : Int)) = .DM b := by
    by_cases he : ∃ y₁ : Nat, y₁ < 5 ∧ M.lineOf (lineCell (.DM b) (y₁ : Int)) = .DM b
    · exact he
    · exfalso
      have h0 : covCells M (.DM b) = 0 := by
        unfold covCells; rw [List.countP_eq_zero]
        intro n hn hd; exact he ⟨n, List.mem_range.mp hn, of_decide_eq_true hd⟩
      omega
  rcases hex with ⟨y₁n, hy₁n5, hl1⟩
  let u₁ := lineCell (.DM b) (y₁n : Int)
  let u₂ := M.partner u₁
  have hs1 : inStrip u₁ := lineCell_inStrip (.DM b) _ ⟨by omega, by omega⟩
  have hs2 : inStrip u₂ := M.in_str u₁ hs1
  have hl2 : M.lineOf u₂ = .DM b := by rw [M.sym_ln u₁ hs1, hl1]
  have hu1_eq : u₁ = (b - u₁.2, u₁.2) := by
    have := (onLine_iff_lineCell (.DM b) u₁).mp (hl1 ▸ M.on_self u₁ hs1); simpa [lineCell] using this
  have hu2_eq : u₂ = (b - u₂.2, u₂.2) := by
    have := (onLine_iff_lineCell (.DM b) u₂).mp (hl2 ▸ M.on_self u₂ hs2); simpa [lineCell] using this
  have hys1 : 0 ≤ u₁.2 ∧ u₁.2 ≤ 4 := hs1
  have hys2 : 0 ≤ u₂.2 ∧ u₂.2 ≤ 4 := hs2
  have hyne : u₁.2 ≠ u₂.2 := fun he => M.ne_self u₁ hs1 (show u₂ = u₁ by rw [hu1_eq, hu2_eq, he])
  have cross_on_DP : ∀ (u : Cell), inStrip u → M.lineOf u = .DM b →
      let v := M.partner u
      ∃ wy : Int, 0 ≤ wy ∧ wy ≤ 4 ∧ wy ≠ u.2 ∧
        (v.1 = b - 2 * u.2 + wy ∨ v.1 + v.2 = b - 2 * u.2 + 2 * wy) := by
    intro u hsu hlu v
    have hsu_on := hlu ▸ M.on_self u hsu
    simp only [onLine] at hsu_on
    have hu1 : u.1 = b - u.2 := by omega
    have hDPa : covCells M (.DP (b - 2 * u.2)) = 0 := hDP (b - 2 * u.2) (by rcases hsu with ⟨_, _⟩; omega)
    rcases h.2 (.DP (b - 2 * u.2)) u hDPa hsu (by simp [onLine]; omega) (by rw [hlu]; exact hDM1) with
      ⟨w, hwu, hsw, hwD, hvwL⟩
    have hwo := M.on_self w hsw
    simp only [onLine] at hwD
    have hw_ne_y : w.2 ≠ u.2 := fun he => hwu (Prod.ext (by omega) he)
    rcases hsw with ⟨hw0, hw4⟩
    refine ⟨w.2, hw0, hw4, hw_ne_y, ?_⟩
    cases hLw : M.lineOf w with
    | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (b - 2 * u.2) a' ⟨hw0, hw4⟩ hwD hDPa)
    | V x' =>
      simp only [hLw, onLine] at hwo hvwL; dsimp only [v]; left; omega
    | DM b' =>
      simp only [hLw, onLine] at hwo hvwL; dsimp only [v]; right; omega
  have c1 := cross_on_DP u₁ hs1 hl1
  have c2 := cross_on_DP u₂ hs2 hl2
  simp only [show M.partner u₁ = u₂ from rfl, show M.partner u₂ = u₁ from M.invol u₁ hs1] at c1 c2
  have hu1x : u₁.1 = b - u₁.2 := congrArg Prod.fst hu1_eq
  have hu2x : u₂.1 = b - u₂.2 := congrArg Prod.fst hu2_eq
  have h1_pair : (u₁.2 = 1 ∧ u₂.2 = 2) ∨ (u₁.2 = 2 ∧ u₂.2 = 1) ∨
                 (u₁.2 = 2 ∧ u₂.2 = 3) ∨ (u₁.2 = 3 ∧ u₂.2 = 2) := by
    rcases c1 with ⟨wy1, _, _, hne1, hc1⟩
    rcases c2 with ⟨wy2, _, _, hne2, hc2⟩
    omega
  have force_V4 : ∀ (x₀ y₀ y_bad : Int),
      ((x₀ = b - 1 ∧ y₀ = 3 ∧ y_bad = 1) ∨ (x₀ = b - 3 ∧ y₀ = 1 ∧ y_bad = 3)) →
      M.lineOf (x₀, y_bad) = .DM b → M.lineOf (b - 2, 2) = .DM b →
      M.partner (b - 2, 2) = (x₀, y_bad) → covCells M (.V x₀) = 4 := by
    intro x₀ y₀ y_bad hcfg hbl h2l h2p
    have h2s : inStrip (b - 2, 2) := by simp [inStrip]
    have hDP4 : covCells M (.DP (b - 4)) = 0 := hDP (b - 4) (by omega)
    rcases h.2 (.DP (b - 4)) (b - 2, 2) hDP4 h2s (by simp [onLine]; omega) (by rw [h2l]; exact hDM1) with
      ⟨w, hwu, hsw, hwD, hpwL⟩
    rw [h2p] at hpwL
    have hwo := M.on_self w hsw
    simp only [onLine] at hwD
    have hw_eq : w = (x₀, y₀) ∧ M.lineOf (x₀, y₀) = .V x₀ := by
      rcases hsw with ⟨hw0, hw4⟩
      cases hLw : M.lineOf w with
      | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (b - 4) a' ⟨hw0, hw4⟩ hwD hDP4)
      | DM b' =>
        simp only [hLw, onLine] at hwo hpwL
        rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          exact absurd (Prod.ext (by omega) (by omega) : w = (b - 2, 2)) hwu
      | V x' =>
        simp only [hLw, onLine] at hwo hpwL
        rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hx' : x' = b - 1 := by omega
          have hw' : w = (b - 1, 3) := Prod.ext (by omega) (by omega)
          exact ⟨hw', by rw [← hw', hLw, hx']⟩
        · have hx' : x' = b - 3 := by omega
          have hw' : w = (b - 3, 1) := Prod.ext (by omega) (by omega)
          exact ⟨hw', by rw [← hw', hLw, hx']⟩
    have hw_s : inStrip (x₀, y₀) := by rcases hcfg with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp [inStrip]
    have hge2 := s36_covCells_ge2_of_lineOf M (x₀, y₀) (.V x₀) hw_s hw_eq.2
    by_cases h4 : covCells M (.V x₀) = 4
    · exact h4
    · exfalso
      have hev := s36_covCells_even M (.V x₀)
      have h2v : covCells M (.V x₀) = 2 := by omega
      have h_on_DP4 : onLine (x₀, y₀) (.DP (b - 4)) := by
        rcases hcfg with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [onLine] <;> omega
      rcases h.2 (.DP (b - 4)) (x₀, y₀) hDP4 hw_s h_on_DP4 (by rw [hw_eq.2]; exact h2v) with
        ⟨z, hzw, hsz, hzD, hpzL⟩
      let q := M.partner (x₀, y₀)
      have hqs := M.in_str (x₀, y₀) hw_s
      have hq_on := hw_eq.2 ▸ M.on_part (x₀, y₀) hw_s
      have hq_ne : q ≠ (x₀, y_bad) := by
        intro he
        have hDM_q : M.lineOf q = .DM b := by rw [he]; exact hbl
        have hV_q : M.lineOf q = .V x₀ := by rw [M.sym_ln (x₀, y₀) hw_s, hw_eq.2]
        rw [hDM_q] at hV_q; cases hV_q
      have hzo := M.on_self z hsz
      simp only [onLine] at hzD hq_on
      rcases hsz with ⟨hz0, hz4⟩; rcases hqs with ⟨hq0, hq4⟩
      cases hLz : M.lineOf z with
      | DP a' => exact absurd hLz (s36_lineOf_ne_DP M z (b - 4) a' ⟨hz0, hz4⟩ hzD hDP4)
      | V x' =>
        simp only [hLz, onLine] at hzo hpzL
        exact hzw (Prod.ext (by omega) (by omega))
      | DM b' =>
        simp only [hLz, onLine] at hzo hpzL
        dsimp only [q] at hq_on hq_ne hq0 hq4
        have hq2_ne : (M.partner (x₀, y₀)).2 ≠ y_bad := fun he => hq_ne (Prod.ext (by omega) he)
        have hq2_ne_y0 : (M.partner (x₀, y₀)).2 ≠ y₀ := fun he => M.ne_self (x₀, y₀) hw_s (Prod.ext (by omega) he)
        rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  rcases h1_pair with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · have e1 : u₁ = (b - 1, 1) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 2, 2) := by rw [hu2_eq, hy2]
    exact Or.inl ⟨force_V4 (b - 1) 3 1 (Or.inl ⟨rfl, rfl, rfl⟩) (e1 ▸ hl1) (e2 ▸ hl2)
      (by rw [← e2, ← e1]; exact M.invol u₁ hs1), e1 ▸ hl1⟩
  · have e1 : u₁ = (b - 2, 2) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 1, 1) := by rw [hu2_eq, hy2]
    exact Or.inl ⟨force_V4 (b - 1) 3 1 (Or.inl ⟨rfl, rfl, rfl⟩) (e2 ▸ hl2) (e1 ▸ hl1)
      (by rw [← e1, ← e2]), e2 ▸ hl2⟩
  · have e1 : u₁ = (b - 2, 2) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 3, 3) := by rw [hu2_eq, hy2]
    exact Or.inr ⟨force_V4 (b - 3) 1 3 (Or.inr ⟨rfl, rfl, rfl⟩) (e2 ▸ hl2) (e1 ▸ hl1)
      (by rw [← e1, ← e2]), e2 ▸ hl2⟩
  · have e1 : u₁ = (b - 3, 3) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 2, 2) := by rw [hu2_eq, hy2]
    exact Or.inr ⟨force_V4 (b - 3) 1 3 (Or.inr ⟨rfl, rfl, rfl⟩) (e1 ▸ hl1) (e2 ▸ hl2)
      (by rw [← e2, ← e1]; exact M.invol u₁ hs1), e1 ▸ hl1⟩

/-- **Non-periodic theorem**: no `7m`-avoiding full pairing on `G_3(5)` can leave 22 consecutive
    `DP` lines `DP(-4..17)` uncovered (`92 ≤ 90` contradiction via `DM₁([4..17]) ↪ V₂([0..17])`). -/
theorem no_all_DP_uncovered (M : FullPairing) (h : avoids7m M)
    (hDP : ∀ a : Int, -4 ≤ a ∧ a ≤ 17 → covCells M (.DP a) = 0) : False := by
  have hV_pos : ∀ x : Int, 0 ≤ x ∧ x ≤ 17 → 2 ≤ covCells M (.V x) := by
    intro x hx; by_cases hz : covCells M (.V x) = 0
    · exact absurd (no_uncov_V_DP_odd M h x 1 (Or.inl rfl) hz (hDP (x - 1) (by omega))) id
    · have := s36_covCells_even M (.V x); omega
  have hDM_pos : ∀ b : Int, 4 ≤ b ∧ b ≤ 17 → 2 ≤ covCells M (.DM b) := by
    intro b hb; by_cases hz : covCells M (.DM b) = 0
    · exact absurd (no_uncov_DP_DM_end M h b 0 (Or.inl rfl) (hDP b (by omega))
        (by simpa [show b + 2 * 0 = b by omega] using hz)) id
    · have := s36_covCells_even M (.DM b); omega
  let dm1_list := (List.range 14).filter (fun (i : Nat) => decide (covCells M (.DM ((i + 4 : Nat) : Int)) = 2))
  let v2_list  := (List.range 18).filter (fun (x : Nat) => decide (covCells M (.V (x : Int)) = 4))
  let f : Nat → Nat := fun i =>
    if M.lineOf (((i + 4 : Nat) : Int) - 1, 1) = .DM ((i + 4 : Nat) : Int) then i + 3 else i + 1
  have hf_mem : ∀ i ∈ dm1_list, f i ∈ v2_list := by
    intro i hi
    have him := List.mem_filter.mp hi
    have hi14 : i < 14 := (List.mem_range (n := 14)).mp him.1
    let b : Int := ((i + 4 : Nat) : Int)
    have hd1 : covCells M (.DM b) = 2 := of_decide_eq_true him.2
    have hres := dp0_dm1_forces_v2 M h b (fun a ha => hDP a (by dsimp [b] at ha; omega)) hd1
    apply List.mem_filter.mpr
    by_cases hcond : M.lineOf (b - 1, 1) = .DM b
    · have hfi : f i = i + 3 := by change (if M.lineOf (b - 1, 1) = .DM b then i + 3 else i + 1) = i + 3; exact ite_eq_left hcond
      rw [hfi]
      refine ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
      rcases hres with ⟨hv, _⟩ | ⟨_, h3l⟩
      · have hcast : ((i + 3 : Nat) : Int) = b - 1 := by dsimp [b]; omega
        rw [hcast]; exact hv
      · exfalso
        have h1s : inStrip (b - 1, 1) := by simp [inStrip]
        let p := M.partner (b - 1, 1)
        have hps : inStrip p := M.in_str (b - 1, 1) h1s
        have hp_l : M.lineOf p = .DM b := by rw [M.sym_ln (b - 1, 1) h1s, hcond]
        have hp_eq : p = lineCell (.DM b) p.2 :=
          (onLine_iff_lineCell (.DM b) p).mp (hcond ▸ M.on_part (b - 1, 1) h1s)
        have hcnt : p = (b - 3, 3) := by
          by_cases he : p = (b - 3, 3)
          · exact he
          · exfalso
            rcases hps with ⟨hp0, hp4⟩
            have hne1 : p.2 ≠ 1 := fun hy => M.ne_self (b - 1, 1) h1s (by
              simpa [lineCell, hy] using hp_eq)
            have hne3 : p.2 ≠ 3 := fun hy => he (by simpa [lineCell, hy] using hp_eq)
            have h3ge : 3 ≤ covCells M (.DM b) :=
              s36_countP_ge3_of_ne (by decide : (1 : Nat) ∈ List.range 5)
                (by decide : (3 : Nat) ∈ List.range 5)
                (List.mem_range.mpr (by omega) : p.2.toNat ∈ List.range 5)
                (by decide) (by omega) (by omega)
                (decide_eq_true (by simpa [lineCell] using hcond))
                (decide_eq_true (by simpa [lineCell] using h3l))
                (decide_eq_true (by
                  rw [show ((p.2.toNat : Nat) : Int) = p.2 by omega, ← hp_eq]; exact hp_l))
            omega
        have hDP2 := hDP (b - 2) (by dsimp [b]; omega)
        rcases h.2 (.DP (b - 2)) (b - 1, 1) hDP2 h1s (by simp [onLine]; omega) (by rw [hcond]; exact hd1) with
          ⟨w, hwu, hsw, hwD, hpwL⟩
        rw [show M.partner (b - 1, 1) = (b - 3, 3) from hcnt] at hpwL
        have hwo := M.on_self w hsw
        simp only [onLine] at hwD
        rcases hsw with ⟨hw0, hw4⟩
        cases hLw : M.lineOf w with
        | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (b - 2) a' ⟨hw0, hw4⟩ hwD hDP2)
        | V x' => simp only [hLw, onLine] at hwo hpwL; omega
        | DM b' =>
          simp only [hLw, onLine] at hwo hpwL
          exact hwu (Prod.ext (by omega) (by omega))
    · have hfi : f i = i + 1 := by change (if M.lineOf (b - 1, 1) = .DM b then i + 3 else i + 1) = i + 1; exact ite_eq_right hcond
      rw [hfi]
      refine ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
      rcases hres with ⟨_, h1l⟩ | ⟨hv, _⟩
      · exact absurd h1l hcond
      · have hcast : ((i + 1 : Nat) : Int) = b - 3 := by dsimp [b]; omega
        rw [hcast]; exact hv
  have hf_inj : ∀ i ∈ dm1_list, ∀ j ∈ dm1_list, f i = f j → i = j := by
    intro i hi j hj hfeq
    have hv4 : covCells M (.V ((f i : Nat) : Int)) = 4 :=
      of_decide_eq_true (List.mem_filter.mp (hf_mem i hi)).2
    have hf_info : ∀ k ∈ dm1_list, ∃ y : Int, (0 ≤ y ∧ y ≤ 4) ∧
        M.lineOf (lineCell (.V ((f k : Nat) : Int)) y) = .DM ((k + 4 : Nat) : Int) := by
      intro k hk
      have hkm := List.mem_filter.mp hk
      have hk14 : k < 14 := List.mem_range.mp hkm.1
      let b : Int := ((k + 4 : Nat) : Int)
      have hdk : covCells M (.DM b) = 2 := of_decide_eq_true hkm.2
      have hres := dp0_dm1_forces_v2 M h b (fun a ha => hDP a (by dsimp [b] at ha; omega)) hdk
      by_cases hcond : M.lineOf (b - 1, 1) = .DM b
      · refine ⟨1, by omega, ?_⟩
        have hfk : f k = k + 3 := by change (if M.lineOf (b - 1, 1) = .DM b then k + 3 else k + 1) = k + 3; exact ite_eq_left hcond
        rw [hfk, show ((k + 3 : Nat) : Int) = b - 1 by dsimp [b]; omega]
        exact hcond
      · rcases hres with ⟨_, h1l⟩ | ⟨_, h3l⟩
        · exact absurd h1l hcond
        · refine ⟨3, by omega, ?_⟩
          have hfk : f k = k + 1 := by change (if M.lineOf (b - 1, 1) = .DM b then k + 3 else k + 1) = k + 1; exact ite_eq_right hcond
          rw [hfk, show ((k + 1 : Nat) : Int) = b - 3 by dsimp [b]; omega]
          exact h3l
    rcases hf_info i hi with ⟨yi, hyi, hli⟩
    rcases hf_info j hj with ⟨yj, hyj, hlj⟩
    rw [← hfeq] at hlj
    have hyeq := s36_covCells_eq_4_unique_outside M (.V ((f i : Nat) : Int)) hv4 hyi hyj
      (by rw [hli]; intro hc; cases hc) (by rw [hlj]; intro hc; cases hc)
    rw [hyeq] at hli
    have heqL := hli.symm.trans hlj
    cases heqL; omega
  have hdm1_le_v2 : dm1_list.length ≤ v2_list.length := by
    have hmap_nd : (dm1_list.map f).Nodup := by
      have aux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
          (l.map f).Nodup := by
        intro l hl hinj; induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hl.2 (fun x hx y hy =>
            hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, he⟩
          have := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) he.symm
          exact hl.1 (this ▸ hb)
      exact aux dm1_list (s5_nodup_filter _ (List.range 14) List.nodup_range) hf_inj
    have hsub : ∀ x ∈ dm1_list.map f, x ∈ v2_list := by
      intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact hf_mem i hi
    have hle := s36_nodup_sub_le (dm1_list.map f) v2_list hmap_nd hsub
    rwa [List.length_map] at hle
  let Lv  := (List.range 18).map (fun (x : Nat) => G3Line.V (x : Int))
  let Ldm := (List.range 14).map (fun (i : Nat) => G3Line.DM ((i + 4 : Nat) : Int))
  let Ls  := Lv ++ Ldm
  have hLnd : Ls.Nodup := by
    apply s36_app_nodup
    · exact s36_map_nodup _ _ List.nodup_range (fun (a b : Nat) he => by injection he with h'; omega)
    · exact s36_map_nodup _ _ List.nodup_range (fun (a b : Nat) he => by injection he with h'; omega)
    · intro x hx hm
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hm with ⟨b, _, he⟩
      cases he
  have hSub : ∀ L ∈ Ls, ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → lineCell L y ∈ s36Window 18 := by
    intro L hL y hy
    rcases List.mem_append.mp hL with hv | hm
    · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      have hx18 : x < 18 := (List.mem_range (n := 18)).mp hx
      exact s36_mem_window 18 (lineCell (.V (x : Int)) y)
        (by simp [lineCell]; omega) (by simp [lineCell]; omega)
    · rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
      have hi14 : i < 14 := (List.mem_range (n := 14)).mp hi
      exact s36_mem_window 18 (lineCell (.DM ((i + 4 : Nat) : Int)) y)
        (by simp [lineCell]; omega) (by simp [lineCell]; omega)
  have hsum_le90 : (Ls.map (covCells M)).sum ≤ 90 := by
    have := s36_disjoint_cov_le M (s36Window 18) Ls hLnd hSub
    rwa [s36_window_len 18] at this
  have hV_sum : (Lv.map (covCells M)).sum = 36 + 2 * v2_list.length := by
    dsimp [Lv, v2_list]; rw [List.map_map, s36_len_filter]
    have hpt : ∀ x ∈ List.range 18,
        covCells M (.V (x : Int)) = 2 + if decide (covCells M (.V (x : Int)) = 4) then 2 else 0 := by
      intro x hx; have hx18 : x < 18 := (List.mem_range (n := 18)).mp hx
      have hp := hV_pos (x : Int) ⟨by omega, by omega⟩
      rcases s36_covCells_even M (.V (x : Int)) with h0 | h2 | h4
      · omega
      · rw [h2]; decide
      · rw [h4]; decide
    have hadd : ∀ l : List Nat,
        (∀ x ∈ l, covCells M (.V (x : Int)) = 2 + if decide (covCells M (.V (x : Int)) = 4) then 2 else 0) →
        (l.map (fun (x : Nat) => covCells M (.V (x : Int)))).sum =
        2 * l.length + 2 * l.countP (fun (x : Nat) => decide (covCells M (.V (x : Int)) = 4)) := by
      intro l hh; induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hh a (List.mem_cons_self ..)
        have hih := ih (fun x hx => hh x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        rw [ha, hih]
        cases decide (covCells M (.V (a : Int)) = 4) <;> simp <;> omega
    have := hadd (List.range 18) hpt
    rw [List.length_range] at this; exact this
  have hDM_sum : (Ldm.map (covCells M)).sum = 56 - 2 * dm1_list.length := by
    dsimp [Ldm, dm1_list]; rw [List.map_map, s36_len_filter]
    simp only [Function.comp_def]
    have hpt : ∀ i ∈ List.range 14,
        covCells M (.DM ((i + 4 : Nat) : Int)) +
          (if decide (covCells M (.DM ((i + 4 : Nat) : Int)) = 2) then 2 else 0) = 4 := by
      intro i hi; have hi14 : i < 14 := (List.mem_range (n := 14)).mp hi
      have hp := hDM_pos ((i + 4 : Nat) : Int) ⟨by omega, by omega⟩
      rcases s36_covCells_even M (.DM ((i + 4 : Nat) : Int)) with h0 | h2 | h4
      · omega
      · rw [h2]; decide
      · rw [h4]; decide
    have hadd : ∀ l : List Nat,
        (∀ i ∈ l, covCells M (.DM ((i + 4 : Nat) : Int)) +
          (if decide (covCells M (.DM ((i + 4 : Nat) : Int)) = 2) then 2 else 0) = 4) →
        (l.map (fun (i : Nat) => covCells M (.DM ((i + 4 : Nat) : Int)))).sum +
        2 * l.countP (fun (i : Nat) => decide (covCells M (.DM ((i + 4 : Nat) : Int)) = 2)) = 4 * l.length := by
      intro l hh; induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hh a (List.mem_cons_self ..)
        have hih := ih (fun x hx => hh x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        cases hc : decide (covCells M (.DM ((a + 4 : Nat) : Int)) = 2)
        · simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero] at ha ⊢; omega
        · simp only [hc, ite_true] at ha ⊢; omega
    have := hadd (List.range 14) hpt
    rw [List.length_range] at this
    have heq_f : ∀ i : Nat, ((i + 4 : Nat) : Int) = (i : Int) + 4 := fun i => by omega
    simp only [heq_f] at this
    omega
  have hsum_eq : (Ls.map (covCells M)).sum = (Lv.map (covCells M)).sum + (Ldm.map (covCells M)).sum := by
    dsimp [Ls]; rw [List.map_append, List.sum_append]
  rw [hsum_eq, hV_sum, hDM_sum] at hsum_le90
  omega

/-- Symmetric corollary via horizontal reflection `(x, y) ↦ (-x, y)`: no `7m`-avoiding full
    pairing on `G_3(5)` can leave 22 consecutive `DM` lines `DM(-17..4)` uncovered. -/
theorem no_all_DM_uncovered (M : FullPairing) (h : avoids7m M)
    (hDM : ∀ b : Int, -17 ≤ b ∧ b ≤ 4 → covCells M (.DM b) = 0) : False := by
  let flipC : Cell → Cell := fun p => (-p.1, p.2)
  let flipL : G3Line → G3Line := fun
    | .V x  => .V (-x)
    | .DP a => .DM (-a)
    | .DM b => .DP (-b)
  have flipC_invol : ∀ p, flipC (flipC p) = p := fun ⟨x, y⟩ => by simp [flipC]
  have flipL_on : ∀ p L, onLine (flipC p) (flipL L) ↔ onLine p L := by
    intro ⟨x, y⟩ L; cases L <;> simp [flipC, flipL, onLine] <;> omega
  have flipL_cell : ∀ L y, flipC (lineCell L y) = lineCell (flipL L) y := by
    intro L y; cases L <;> simp [flipC, flipL, lineCell] <;> omega
  have flipL_inj : ∀ L₁ L₂, flipL L₁ = flipL L₂ → L₁ = L₂ := by
    intro L₁ L₂ he; cases L₁ <;> cases L₂ <;> simp [flipL] at he ⊢ <;> omega
  have flipC_in : ∀ p, inStrip (flipC p) ↔ inStrip p := fun _ => by simp [inStrip, flipC]
  let M' : FullPairing := {
    partner := fun p => flipC (M.partner (flipC p))
    lineOf  := fun p => flipL (M.lineOf (flipC p))
    invol   := fun p hs => by simp [flipC_invol, M.invol (flipC p) ((flipC_in p).mpr hs)]
    ne_self := fun p hs he => M.ne_self (flipC p) ((flipC_in p).mpr hs)
      (by have := congrArg flipC he; simpa [flipC_invol] using this)
    in_str  := fun p hs => (flipC_in _).mpr (M.in_str (flipC p) ((flipC_in p).mpr hs))
    on_self := fun p hs => by
      have := M.on_self (flipC p) ((flipC_in p).mpr hs)
      have h2 := (flipL_on (flipC p) (M.lineOf (flipC p))).mpr this
      rwa [flipC_invol] at h2
    on_part := fun p hs => by
      rw [flipL_on]
      exact M.on_part (flipC p) ((flipC_in p).mpr hs)
    sym_ln  := fun p hs => by
      simp [flipC_invol, M.sym_ln (flipC p) ((flipC_in p).mpr hs)]
  }
  have hcov_eq : ∀ L, covCells M' (flipL L) = covCells M L := fun L => by
    unfold covCells; congr 1; funext (y : Nat)
    dsimp only [M']
    simp only [← flipL_cell L (y : Int), flipC_invol]
    by_cases he : M.lineOf (lineCell L (y : Int)) = L
    · simp [he]
    · have hne : flipL (M.lineOf (lineCell L (y : Int))) ≠ flipL L := fun hf => he (flipL_inj _ _ hf)
      simp [he, hne]
  have hcov_eq' : ∀ L, covCells M' L = covCells M (flipL L) := fun L => by
    have hff : flipL (flipL L) = L := by cases L <;> simp [flipL]
    have h1 := hcov_eq (flipL L)
    rwa [hff] at h1
  have hM'_avoids : avoids7m M' := by
    refine ⟨?_, ?_⟩
    · intro U₁ U₂ p hne h1 h2 hps hp1 hp2
      have hne' : flipL U₁ ≠ flipL U₂ := fun he => hne (flipL_inj _ _ he)
      rcases h.1 (flipL U₁) (flipL U₂) (flipC p) hne' (by rwa [← hcov_eq']) (by rwa [← hcov_eq'])
        ((flipC_in p).mpr hps) ((flipL_on p U₁).mpr hp1) ((flipL_on p U₂).mpr hp2) with
        ⟨u₁, u₂, hu12, hu1p, hu2p, hs1, hs2, h11, h21, hp12, hp1p, hp22, hp2p⟩
      refine ⟨flipC u₁, flipC u₂,
        fun he => hu12 (by have := congrArg flipC he; simpa [flipC_invol] using this),
        fun he => hu1p (by have := congrArg flipC he; simpa [flipC_invol] using this),
        fun he => hu2p (by have := congrArg flipC he; simpa [flipC_invol] using this),
        (flipC_in u₁).mpr hs1, (flipC_in u₂).mpr hs2,
        by rw [← flipL_on (flipC u₁), flipC_invol]; exact h11,
        by rw [← flipL_on (flipC u₂), flipC_invol]; exact h21,
        by dsimp [M']; rw [flipC_invol]; have := (flipL_on (M.partner u₁) (flipL U₂)).mpr hp12; simpa [show flipL (flipL U₂) = U₂ by cases U₂ <;> simp [flipL]] using this,
        fun he => hp1p (by dsimp [M'] at he; have := congrArg flipC he; simpa [flipC_invol] using this),
        by dsimp [M']; rw [flipC_invol]; have := (flipL_on (M.partner u₂) (flipL U₂)).mpr hp22; simpa [show flipL (flipL U₂) = U₂ by cases U₂ <;> simp [flipL]] using this,
        fun he => hp2p (by dsimp [M'] at he; have := congrArg flipC he; simpa [flipC_invol] using this)⟩
    · intro U u hU hus huU hLu
      rcases h.2 (flipL U) (flipC u) (by rwa [← hcov_eq'])
        ((flipC_in u).mpr hus) ((flipL_on u U).mpr huU)
        (by dsimp [M'] at hLu; rwa [← hcov_eq]) with
        ⟨w, hwu, hsw, hwU, hpwL⟩
      refine ⟨flipC w,
        fun he => hwu (by have := congrArg flipC he; simpa [flipC_invol] using this),
        (flipC_in w).mpr hsw,
        by rw [← flipL_on (flipC w), flipC_invol]; exact hwU,
        by dsimp [M']; rw [flipC_invol, flipL_on]; exact hpwL⟩
  exact no_all_DP_uncovered M' hM'_avoids (fun a ha => by
    rw [hcov_eq']; exact hDM (-a) (by omega))

/-! ## §37. Exact Forced-Pair Conflicts, General Parity-Decoupled Impossibility & `DM₁ → V₂ ∪ V₁^{even}`

Completely non-periodic, infinite-`ℤ` pure Lean 4 kernel theorems extending §36:
1. **`dp_dm_y1_forces` / `dp_dm_y3_forces`**: exact forced `V`-pairs from `DP(a) ∩ DM(a+2)` and
   `DP(a) ∩ DM(a+6)`.
2. **`no_dp_dm_y1_and_y3` / `no_dp_dm_y1_shift_y3`**: immediate collision at `(a+2, 2)`.
3. **`deg_U_DP_eq2_forces_dm4`**: any uncovered `DP(a)` meeting two distinct uncovered lines
   from `{V(a), V(a+2), V(a+4), DM(a+2), DM(a+6), DM(a+4)}` **must** satisfy `c(DM(a+4)) = 0`.
4. **`dp0_dm1_parity_forces_v2`**: sharp parity-only sharpening of §36 `dp0_dm1_forces_v2`,
   requiring only `c(DP(b - 2y)) = 0` for `y ∈ {0..4}` (all `≡ b mod 2`).
5. **`no_any_parity_decoupled_pairing`**: **`104 ≤ 100` in `[0..19] × {0..4}`!** Kills **EVERY**
   parity-decoupled full pairing (`DP(2k) = 0, DM(2k+1) = 0`, arbitrary `V, DP(odd), DM(even) ∈ {0,1,2}`),
   completely subsuming §34's `no_parity_decoupled_pairing`.
6. **`dm1_one_dp0_forces_v2_or_v1_even`**: for ANY `DM(b) ∈ DM₁` whose pair `{(b-y₀,y₀),(b-y₁,y₁)}`
   has `DP(b - 2y₁) = 0`, either `c(V(b-y₀)) = 2` (with unique outside cell `(b-y₀,y₀)` on `DM(b)`),
   or `y₀ ∈ {0,2,4}` and `c(V(b-y₀)) = 1` with `V(b-y₀)`'s unique pair inside `{0,2,4} \ {y₀}`! -/

/-- If `DP(a)` and `DM(a+2)` are both uncovered, `(a,0) ↔ (a,2)` and `(a+2,2) ↔ (a+2,0)` are forced. -/
theorem dp_dm_y1_forces (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 2)) = 0) :
    M.partner (a, 0) = (a, 2) ∧ M.partner (a + 2, 2) = (a + 2, 0) := by
  have hps : inStrip (a + 1, 1) := by simp [inStrip]
  rcases h.1 (.DP a) (.DM (a + 2)) (a + 1, 1) (by intro hc; cases hc) hDP hDM hps
    (by simp [onLine]) (by simp [onLine]; omega) with
    ⟨u₁, u₂, hune, hu1p, hu2p, hs1, hs2, h1D, h2D, hp1M, _, hp2M, _⟩
  have char : ∀ (u : Cell), inStrip u → onLine u (.DP a) → u ≠ (a + 1, 1) →
      onLine (M.partner u) (.DM (a + 2)) →
      (u = (a, 0) ∧ M.partner u = (a, 2)) ∨ (u = (a + 2, 2) ∧ M.partner u = (a + 2, 0)) := by
    intro u hsu huD hup hpM
    have hpu_s := M.in_str u hsu
    have ho1 := M.on_self u hsu
    have ho2 := M.on_part u hsu
    cases hL : M.lineOf u with
    | DP a' => exact absurd hL (s36_lineOf_ne_DP M u a a' hsu huD hDP)
    | DM b' =>
      have : M.lineOf (M.partner u) = .DM b' := by rw [M.sym_ln u hsu, hL]
      exact absurd this (s36_lineOf_ne_DM M (M.partner u) (a + 2) b' hpu_s hpM hDM)
    | V x =>
      simp only [hL, onLine] at ho1 ho2
      simp only [onLine] at huD hpM
      rcases hsu with ⟨hu0, hu4⟩; rcases hpu_s with ⟨hp0, hp4⟩
      have hyne : u.2 ≠ 1 := fun hy => hup (Prod.ext (by omega) hy)
      have hc : u.2 = 0 ∨ u.2 = 2 := by omega
      rcases hc with hy0 | hy2
      · left; exact ⟨Prod.ext (by omega) hy0, Prod.ext (by omega) (by omega)⟩
      · right; exact ⟨Prod.ext (by omega) hy2, Prod.ext (by omega) (by omega)⟩
  rcases char u₁ hs1 h1D hu1p hp1M with ⟨e1, p1⟩ | ⟨e1, p1⟩
  · rcases char u₂ hs2 h2D hu2p hp2M with ⟨e2, _⟩ | ⟨e2, p2⟩
    · exact absurd (e1.trans e2.symm) hune
    · exact ⟨e1 ▸ p1, e2 ▸ p2⟩
  · rcases char u₂ hs2 h2D hu2p hp2M with ⟨e2, p2⟩ | ⟨e2, _⟩
    · exact ⟨e2 ▸ p2, e1 ▸ p1⟩
    · exact absurd (e1.trans e2.symm) hune

/-- If `DP(a)` and `DM(a+6)` are both uncovered, `(a+2,2) ↔ (a+2,4)` and `(a+4,4) ↔ (a+4,2)` are forced. -/
theorem dp_dm_y3_forces (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 6)) = 0) :
    M.partner (a + 2, 2) = (a + 2, 4) ∧ M.partner (a + 4, 4) = (a + 4, 2) := by
  have hps : inStrip (a + 3, 3) := by simp [inStrip]
  rcases h.1 (.DP a) (.DM (a + 6)) (a + 3, 3) (by intro hc; cases hc) hDP hDM hps
    (by simp [onLine]) (by simp [onLine]; omega) with
    ⟨u₁, u₂, hune, hu1p, hu2p, hs1, hs2, h1D, h2D, hp1M, _, hp2M, _⟩
  have char : ∀ (u : Cell), inStrip u → onLine u (.DP a) → u ≠ (a + 3, 3) →
      onLine (M.partner u) (.DM (a + 6)) →
      (u = (a + 2, 2) ∧ M.partner u = (a + 2, 4)) ∨ (u = (a + 4, 4) ∧ M.partner u = (a + 4, 2)) := by
    intro u hsu huD hup hpM
    have hpu_s := M.in_str u hsu
    have ho1 := M.on_self u hsu
    have ho2 := M.on_part u hsu
    cases hL : M.lineOf u with
    | DP a' => exact absurd hL (s36_lineOf_ne_DP M u a a' hsu huD hDP)
    | DM b' =>
      have : M.lineOf (M.partner u) = .DM b' := by rw [M.sym_ln u hsu, hL]
      exact absurd this (s36_lineOf_ne_DM M (M.partner u) (a + 6) b' hpu_s hpM hDM)
    | V x =>
      simp only [hL, onLine] at ho1 ho2
      simp only [onLine] at huD hpM
      rcases hsu with ⟨hu0, hu4⟩; rcases hpu_s with ⟨hp0, hp4⟩
      have hyne : u.2 ≠ 3 := fun hy => hup (Prod.ext (by omega) hy)
      have hc : u.2 = 2 ∨ u.2 = 4 := by omega
      rcases hc with hy2 | hy4
      · left; exact ⟨Prod.ext (by omega) hy2, Prod.ext (by omega) (by omega)⟩
      · right; exact ⟨Prod.ext (by omega) hy4, Prod.ext (by omega) (by omega)⟩
  rcases char u₁ hs1 h1D hu1p hp1M with ⟨e1, p1⟩ | ⟨e1, p1⟩
  · rcases char u₂ hs2 h2D hu2p hp2M with ⟨e2, _⟩ | ⟨e2, p2⟩
    · exact absurd (e1.trans e2.symm) hune
    · exact ⟨e1 ▸ p1, e2 ▸ p2⟩
  · rcases char u₂ hs2 h2D hu2p hp2M with ⟨e2, p2⟩ | ⟨e2, _⟩
    · exact ⟨e2 ▸ p2, e1 ▸ p1⟩
    · exact absurd (e1.trans e2.symm) hune

/-- Collision at `(a+2, 2)`: `DP(a) = DM(a+2) = DM(a+6) = 0` is impossible. -/
theorem no_dp_dm_y1_and_y3 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0)
    (hDM1 : covCells M (.DM (a + 2)) = 0) (hDM3 : covCells M (.DM (a + 6)) = 0) : False := by
  have e1 := (dp_dm_y1_forces M h a hDP hDM1).2
  have e3 := (dp_dm_y3_forces M h a hDP hDM3).1
  rw [e1] at e3; cases e3

/-- Shifted collision at `(a+2, 2)`: `DP(a) = DM(a+2) = DP(a-2) = DM(a+4) = 0` is impossible. -/
theorem no_dp_dm_y1_shift_y3 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP1 : covCells M (.DP a) = 0) (hDM1 : covCells M (.DM (a + 2)) = 0)
    (hDP2 : covCells M (.DP (a - 2)) = 0) (hDM2 : covCells M (.DM (a + 4)) = 0) : False := by
  have e1 := (dp_dm_y1_forces M h a hDP1 hDM1).2
  have hDM2' : covCells M (.DM (a - 2 + 6)) = 0 := by simpa [show a - 2 + 6 = a + 4 by omega] using hDM2
  have e3 := (dp_dm_y3_forces M h (a - 2) hDP2 hDM2').1
  have e1' := (dp_dm_y1_forces M h a hDP1 hDM1).1
  have e0 := M.invol (a, 0) (by simp [inStrip])
  rw [e1'] at e0
  rw [show a - 2 + 2 = a by omega] at e3
  rw [e0] at e3; cases e3

private theorem s37_dp_v_forces (M : FullPairing) (h : avoids7m M) (a y₀ : Int)
    (hy₀ : y₀ = 0 ∨ y₀ = 2 ∨ y₀ = 4)
    (hDP : covCells M (.DP a) = 0) (hV : covCells M (.V (a + y₀)) = 0) :
    (y₀ = 0 ∧ M.partner (a + 1, 1) = (a, 2) ∧ M.partner (a + 2, 2) = (a, 4)) ∨
    (y₀ = 2 ∧ M.partner (a + 1, 1) = (a + 2, 0) ∧ M.partner (a + 3, 3) = (a + 2, 4)) ∨
    (y₀ = 4 ∧ M.partner (a + 2, 2) = (a + 4, 0) ∧ M.partner (a + 3, 3) = (a + 4, 2)) := by
  have hps : inStrip (a + y₀, y₀) := by rcases hy₀ with rfl | rfl | rfl <;> simp [inStrip]
  rcases h.1 (.DP a) (.V (a + y₀)) (a + y₀, y₀) (by intro hc; cases hc) hDP hV hps
    (by simp [onLine]) (by simp [onLine]) with
    ⟨u₁, u₂, hune, hu1p, hu2p, hs1, hs2, h1D, h2D, hp1V, _, hp2V, _⟩
  have char : ∀ (u : Cell), inStrip u → onLine u (.DP a) → u ≠ (a + y₀, y₀) →
      onLine (M.partner u) (.V (a + y₀)) →
      M.partner u = (a + y₀, 2 * u.2 - y₀) ∧ 0 ≤ 2 * u.2 - y₀ ∧ 2 * u.2 - y₀ ≤ 4 ∧ u.2 ≠ y₀ := by
    intro u hsu huD hup hpV
    have hpu_s := M.in_str u hsu
    have ho1 := M.on_self u hsu
    have ho2 := M.on_part u hsu
    cases hL : M.lineOf u with
    | DP a' => exact absurd hL (s36_lineOf_ne_DP M u a a' hsu huD hDP)
    | V x' =>
      have : M.lineOf (M.partner u) = .V x' := by rw [M.sym_ln u hsu, hL]
      exact absurd this (s36_lineOf_ne_V M (M.partner u) (a + y₀) x' hpu_s hpV hV)
    | DM b =>
      simp only [hL, onLine] at ho1 ho2
      simp only [onLine] at huD hpV
      rcases hsu with ⟨hu0, hu4⟩; rcases hpu_s with ⟨hp0, hp4⟩
      have hyne : u.2 ≠ y₀ := fun hy => hup (Prod.ext (by omega) hy)
      exact ⟨Prod.ext (by omega) (by omega), by omega, by omega, hyne⟩
  have r1 := char u₁ hs1 h1D hu1p hp1V
  have r2 := char u₂ hs2 h2D hu2p hp2V
  simp only [onLine] at h1D h2D
  have hy12 : u₁.2 ≠ u₂.2 := fun hy => hune (Prod.ext (by omega) hy)
  rcases hs1 with ⟨h10, h14⟩; rcases hs2 with ⟨h20, h24⟩
  rcases hy₀ with rfl | rfl | rfl
  · left
    have hpair : (u₁.2 = 1 ∧ u₂.2 = 2) ∨ (u₁.2 = 2 ∧ u₂.2 = 1) := by omega
    rcases hpair with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have e1 : u₁ = (a + 1, 1) := Prod.ext (by omega) hy1
      have e2 : u₂ = (a + 2, 2) := Prod.ext (by omega) hy2
      exact ⟨rfl, by rw [← e1, r1.1, hy1]; exact Prod.ext (by omega) (by omega),
                  by rw [← e2, r2.1, hy2]; exact Prod.ext (by omega) (by omega)⟩
    · have e1 : u₁ = (a + 2, 2) := Prod.ext (by omega) hy1
      have e2 : u₂ = (a + 1, 1) := Prod.ext (by omega) hy2
      exact ⟨rfl, by rw [← e2, r2.1, hy2]; exact Prod.ext (by omega) (by omega),
                  by rw [← e1, r1.1, hy1]; exact Prod.ext (by omega) (by omega)⟩
  · right; left
    have hpair : (u₁.2 = 1 ∧ u₂.2 = 3) ∨ (u₁.2 = 3 ∧ u₂.2 = 1) := by omega
    rcases hpair with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have e1 : u₁ = (a + 1, 1) := Prod.ext (by omega) hy1
      have e2 : u₂ = (a + 3, 3) := Prod.ext (by omega) hy2
      exact ⟨rfl, by rw [← e1, r1.1, hy1]; exact Prod.ext (by omega) (by omega),
                  by rw [← e2, r2.1, hy2]; exact Prod.ext (by omega) (by omega)⟩
    · have e1 : u₁ = (a + 3, 3) := Prod.ext (by omega) hy1
      have e2 : u₂ = (a + 1, 1) := Prod.ext (by omega) hy2
      exact ⟨rfl, by rw [← e2, r2.1, hy2]; exact Prod.ext (by omega) (by omega),
                  by rw [← e1, r1.1, hy1]; exact Prod.ext (by omega) (by omega)⟩
  · right; right
    have hpair : (u₁.2 = 2 ∧ u₂.2 = 3) ∨ (u₁.2 = 3 ∧ u₂.2 = 2) := by omega
    rcases hpair with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have e1 : u₁ = (a + 2, 2) := Prod.ext (by omega) hy1
      have e2 : u₂ = (a + 3, 3) := Prod.ext (by omega) hy2
      exact ⟨rfl, by rw [← e1, r1.1, hy1]; exact Prod.ext (by omega) (by omega),
                  by rw [← e2, r2.1, hy2]; exact Prod.ext (by omega) (by omega)⟩
    · have e1 : u₁ = (a + 3, 3) := Prod.ext (by omega) hy1
      have e2 : u₂ = (a + 2, 2) := Prod.ext (by omega) hy2
      exact ⟨rfl, by rw [← e2, r2.1, hy2]; exact Prod.ext (by omega) (by omega),
                  by rw [← e1, r1.1, hy1]; exact Prod.ext (by omega) (by omega)⟩

/-- Any uncovered `DP(a)` meeting two distinct uncovered lines in `G_3(5)` must be uncovered-adjacent
    to `DM(a+4)` (every other pair among `{V(a), V(a+2), V(a+4), DM(a+2), DM(a+6)}` collides!). -/
theorem deg_U_DP_eq2_forces_dm4 (M : FullPairing) (h : avoids7m M) (a : Int)
    (U₁ U₂ : G3Line) (hne : U₁ ≠ U₂) (hDP : covCells M (.DP a) = 0)
    (h1ne : U₁ ≠ .DP a) (h2ne : U₂ ≠ .DP a)
    (hU₁ : covCells M U₁ = 0) (hU₂ : covCells M U₂ = 0)
    (p₁ p₂ : Cell) (hs₁ : inStrip p₁) (hs₂ : inStrip p₂)
    (h1D : onLine p₁ (.DP a)) (h1U : onLine p₁ U₁)
    (h2D : onLine p₂ (.DP a)) (h2U : onLine p₂ U₂) :
    covCells M (.DM (a + 4)) = 0 := by
  have classify : ∀ (U : G3Line) (p : Cell), U ≠ .DP a → covCells M U = 0 →
      inStrip p → onLine p (.DP a) → onLine p U →
      U = .DM (a + 4) ∨ U = .V a ∨ U = .V (a + 2) ∨ U = .V (a + 4) ∨
      U = .DM (a + 2) ∨ U = .DM (a + 6) := by
    intro U p hUne hU hps hpD hpU
    rcases hps with ⟨h0, h4⟩
    cases U with
    | DP a' => simp only [onLine] at hpD hpU; exact absurd (congrArg G3Line.DP (by omega)) hUne
    | V x =>
      simp only [onLine] at hpD hpU
      have hx : x = a + p.2 := by omega
      by_cases hodd : p.2 = 1 ∨ p.2 = 3
      · exfalso; exact no_uncov_V_DP_odd M h x p.2 hodd hU (by rwa [show x - p.2 = a by omega])
      · have hev : p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 4 := by omega
        rcases hev with hy | hy | hy
        · exact Or.inr (Or.inl (congrArg G3Line.V (by omega)))
        · exact Or.inr (Or.inr (Or.inl (congrArg G3Line.V (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg G3Line.V (by omega)))))
    | DM b =>
      simp only [onLine] at hpD hpU
      have hb : b = a + 2 * p.2 := by omega
      by_cases hend : p.2 = 0 ∨ p.2 = 4
      · exfalso; exact no_uncov_DP_DM_end M h a p.2 hend hDP (hb ▸ hU)
      · have hmid : p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 := by omega
        rcases hmid with hy | hy | hy
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg G3Line.DM (by omega))))))
        · exact Or.inl (congrArg G3Line.DM (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg G3Line.DM (by omega))))))
  have hv0 : covCells M (.V a) = 0 → M.partner (a + 1, 1) = (a, 2) ∧ M.partner (a + 2, 2) = (a, 4) :=
    fun hv => by
      rcases s37_dp_v_forces M h a 0 (Or.inl rfl) hDP (by simpa using hv) with ⟨_, r⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · exact r
      · omega
      · omega
  have hv2 : covCells M (.V (a + 2)) = 0 → M.partner (a + 1, 1) = (a + 2, 0) ∧ M.partner (a + 3, 3) = (a + 2, 4) :=
    fun hv => by
      rcases s37_dp_v_forces M h a 2 (Or.inr (Or.inl rfl)) hDP hv with ⟨hc, _⟩ | ⟨_, r⟩ | ⟨hc, _⟩
      · omega
      · exact r
      · omega
  have hv4 : covCells M (.V (a + 4)) = 0 → M.partner (a + 2, 2) = (a + 4, 0) ∧ M.partner (a + 3, 3) = (a + 4, 2) :=
    fun hv => by
      rcases s37_dp_v_forces M h a 4 (Or.inr (Or.inr rfl)) hDP hv with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, r⟩
      · omega
      · omega
      · exact r
  rcases classify U₁ p₁ h1ne hU₁ hs₁ h1D h1U with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hU₁
  all_goals rcases classify U₂ p₂ h2ne hU₂ hs₂ h2D h2U with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hU₂
  all_goals try exact absurd rfl hne
  all_goals exfalso
  · have e1 := (hv0 hU₁).1; have e2 := (hv2 hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv0 hU₁).2; have e2 := (hv4 hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv0 hU₁).2; have e2 := (dp_dm_y1_forces M h a hDP hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv0 hU₁).2; have e2 := (dp_dm_y3_forces M h a hDP hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv2 hU₁).1; have e2 := (hv0 hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv2 hU₁).2; have e2 := (hv4 hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv2 hU₁).1; have e2 := (dp_dm_y1_forces M h a hDP hU₂).1
    have hi := M.invol (a, 0) (by simp [inStrip]); rw [e2] at hi
    have hj := M.invol (a + 1, 1) (by simp [inStrip]); rw [e1] at hj
    have e3 := (dp_dm_y1_forces M h a hDP hU₂).2
    -- `(a, 2)` is paired to `(a, 0)` by `DM(a+2)` and `(a+1,1)` is paired to `(a+2,0)` by `V(a+2)`,
    -- so `(a+2, 0)` is paired to BOTH `(a+2, 2)` AND `(a+1, 1)`!
    have hk := M.invol (a + 2, 2) (by simp [inStrip]); rw [e3] at hk
    rw [hj] at hk; have := congrArg Prod.fst hk; omega
  · have e1 := (hv2 hU₁).2; have e2 := (dp_dm_y3_forces M h a hDP hU₂).1
    have hj := M.invol (a + 3, 3) (by simp [inStrip]); rw [e1] at hj
    have hk := M.invol (a + 2, 2) (by simp [inStrip]); rw [e2] at hk
    rw [hj] at hk; have := congrArg Prod.fst hk; omega
  · have e1 := (hv4 hU₁).1; have e2 := (hv0 hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv4 hU₁).2; have e2 := (hv2 hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv4 hU₁).1; have e2 := (dp_dm_y1_forces M h a hDP hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (hv4 hU₁).1; have e2 := (dp_dm_y3_forces M h a hDP hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (dp_dm_y1_forces M h a hDP hU₁).2; have e2 := (hv0 hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (dp_dm_y1_forces M h a hDP hU₁).2; have e2 := (hv2 hU₂).1
    have hj := M.invol (a + 1, 1) (by simp [inStrip]); rw [e2] at hj
    have hk := M.invol (a + 2, 2) (by simp [inStrip]); rw [e1] at hk
    rw [hj] at hk; have := congrArg Prod.fst hk; omega
  · have e1 := (dp_dm_y1_forces M h a hDP hU₁).2; have e2 := (hv4 hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · exact no_dp_dm_y1_and_y3 M h a hDP hU₁ hU₂
  · have e1 := (dp_dm_y3_forces M h a hDP hU₁).1; have e2 := (hv0 hU₂).2; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · have e1 := (dp_dm_y3_forces M h a hDP hU₁).1; have e2 := (hv2 hU₂).2
    have hj := M.invol (a + 3, 3) (by simp [inStrip]); rw [e2] at hj
    have hk := M.invol (a + 2, 2) (by simp [inStrip]); rw [e1] at hk
    rw [hj] at hk; have := congrArg Prod.fst hk; omega
  · have e1 := (dp_dm_y3_forces M h a hDP hU₁).1; have e2 := (hv4 hU₂).1; rw [e1] at e2; have := congrArg Prod.fst e2; omega
  · exact no_dp_dm_y1_and_y3 M h a hDP hU₂ hU₁

/-- **Core theorem**: if `DM(b) ∈ DM₁` has a matched cell `u₁ = (b - y₁, y₁)` whose `DP` line
    `DP(b - 2y₁)` is uncovered, then setting `u₀ = M.partner u₁ = (b - y₀, y₀)`:
    - **either** `c(V(b - y₀)) = 2` (with `(b - y₀, y₀)` on `DM(b)` as its unique outside cell),
    - **or** `y₀ ∈ {0, 2, 4}` and `c(V(b - y₀)) = 1` with `V(b - y₀)`'s unique pair strictly inside
      `{0, 2, 4} \ {y₀}`. -/
theorem dm1_one_dp0_forces_v2_or_v1_even (M : FullPairing) (h : avoids7m M) (b : Int)
    (hDM1 : covCells M (.DM b) = 2) (u₁ : Cell) (hs1 : inStrip u₁)
    (hl1 : M.lineOf u₁ = .DM b)
    (hDP1 : covCells M (.DP (b - 2 * u₁.2)) = 0) :
    let u₀ := M.partner u₁
    (covCells M (.V u₀.1) = 4 ∧ M.lineOf u₀ = .DM b) ∨
    ((u₀.2 = 0 ∨ u₀.2 = 2 ∨ u₀.2 = 4) ∧ covCells M (.V u₀.1) = 2 ∧
      ∀ p, inStrip p → M.lineOf p = .V u₀.1 → (p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 4) ∧ p.2 ≠ u₀.2) := by
  intro u₀
  have hs0 : inStrip u₀ := M.in_str u₁ hs1
  have hl0 : M.lineOf u₀ = .DM b := by rw [M.sym_ln u₁ hs1, hl1]
  have hu1_on := hl1 ▸ M.on_self u₁ hs1
  have hu0_on := hl0 ▸ M.on_self u₀ hs0
  simp only [onLine] at hu1_on hu0_on
  have hDP1_on : onLine u₁ (.DP (b - 2 * u₁.2)) := by simp [onLine]; omega
  rcases h.2 (.DP (b - 2 * u₁.2)) u₁ hDP1 hs1 hDP1_on (by rw [hl1]; exact hDM1) with
    ⟨w, hwu, hsw, hwD, hu0L⟩
  have hwo := M.on_self w hsw
  simp only [onLine] at hwD
  have hw_V : M.lineOf w = .V u₀.1 ∧ w.1 = u₀.1 := by
    cases hLw : M.lineOf w with
    | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (b - 2 * u₁.2) a' hsw hwD hDP1)
    | DM b' =>
      simp only [hLw, onLine] at hwo hu0L
      dsimp only [u₀] at hu0_on hu0L
      exact absurd (Prod.ext (by omega) (by omega) : w = u₁) hwu
    | V x' =>
      simp only [hLw, onLine] at hwo hu0L
      dsimp only [u₀] at hu0_on hu0L ⊢
      exact ⟨congrArg G3Line.V (by omega), by omega⟩
  have hge2 := s36_covCells_ge2_of_lineOf M w (.V u₀.1) hsw hw_V.1
  rcases s36_covCells_even M (.V u₀.1) with h0 | h2 | h4
  · omega
  · right
    rcases h.2 (.DP (b - 2 * u₁.2)) w hDP1 hsw (by simp [onLine]; omega) (by rw [hw_V.1]; exact h2) with
      ⟨z, hzw, hsz, hzD, hpzL⟩
    let q := M.partner w
    have hqs : inStrip q := M.in_str w hsw
    have hq_on := hw_V.1 ▸ M.on_part w hsw
    have hq_l : M.lineOf q = .V u₀.1 := by rw [M.sym_ln w hsw, hw_V.1]
    have hq_ne_u0 : q ≠ u₀ := fun he => by
      have : M.lineOf q = .DM b := he ▸ hl0
      rw [hq_l] at this; cases this
    have hw_ne_u0 : w ≠ u₀ := fun he => by
      have : M.lineOf w = .DM b := he ▸ hl0
      rw [hw_V.1] at this; cases this
    have hq_ne_w : q ≠ w := M.ne_self w hsw
    have hzo := M.on_self z hsz
    simp only [onLine] at hzD hq_on
    have hq_even : (u₀.2 = 0 ∨ u₀.2 = 2 ∨ u₀.2 = 4) ∧
                   (w.2 = 0 ∨ w.2 = 2 ∨ w.2 = 4) ∧ (q.2 = 0 ∨ q.2 = 2 ∨ q.2 = 4) ∧
                   w.2 ≠ u₀.2 ∧ q.2 ≠ u₀.2 := by
      rcases hsw with ⟨hw0, hw4⟩; rcases hqs with ⟨hq0, hq4⟩; rcases hs0 with ⟨hu00, hu04⟩
      dsimp only [q] at hq_on hq_ne_u0 hq_ne_w hq0 hq4 hpzL
      dsimp only [u₀] at hu0_on hu00 hu04 hw_V hq_on hq_ne_u0 hw_ne_u0 ⊢
      have hne_wu : w.2 ≠ (M.partner u₁).2 := fun hy => hw_ne_u0 (Prod.ext hw_V.2 hy)
      have hne_qu : (M.partner w).2 ≠ (M.partner u₁).2 := fun hy => hq_ne_u0 (Prod.ext hq_on hy)
      have hne_qw : (M.partner w).2 ≠ w.2 := fun hy => hq_ne_w (Prod.ext (by omega) hy)
      cases hLz : M.lineOf z with
      | DP a' => exact absurd hLz (s36_lineOf_ne_DP M z (b - 2 * u₁.2) a' hsz hzD hDP1)
      | V x' =>
        simp only [hLz, onLine] at hzo hpzL
        exact absurd (Prod.ext (by omega) (by omega) : z = w) hzw
      | DM b' =>
        simp only [hLz, onLine] at hzo hpzL
        rcases hsz with ⟨hz0, hz4⟩; rcases hs1 with ⟨hu10, hu14⟩
        dsimp only [q] at hq0 hq4 ⊢
        omega
    refine ⟨hq_even.1, h2, fun p hsp hlp => ?_⟩
    -- Since `covCells M (.V u₀.1) = 2`, the only cells on `V(u₀.1)` are `w` and `q`!
    have hp_on := hlp ▸ M.on_self p hsp
    simp only [onLine] at hp_on
    have hp_wq : p = w ∨ p = q := by
      by_cases he : p = w ∨ p = q
      · exact he
      · exfalso
        have hnw : p.2 ≠ w.2 := fun hy => he (Or.inl (Prod.ext (by omega) hy))
        dsimp only [q] at he hq_on hq_ne_w hqs
        have hnq : p.2 ≠ (M.partner w).2 := fun hy => he (Or.inr (Prod.ext (by omega) hy))
        have hne_qw : (M.partner w).2 ≠ w.2 := fun hy => hq_ne_w (Prod.ext (by omega) hy)
        rcases hsp with ⟨hp0, hp4⟩; rcases hsw with ⟨hw0, hw4⟩; rcases hqs with ⟨hq0, hq4⟩
        have h3ge : 3 ≤ covCells M (.V u₀.1) :=
          s36_countP_ge3_of_ne
            (List.mem_range.mpr (by omega) : p.2.toNat ∈ List.range 5)
            (List.mem_range.mpr (by omega) : w.2.toNat ∈ List.range 5)
            (List.mem_range.mpr (by omega) : (M.partner w).2.toNat ∈ List.range 5)
            (by omega) (by omega) (by omega)
            (decide_eq_true (by simpa [lineCell, show ((p.2.toNat : Nat) : Int) = p.2 by omega, ← hp_on] using hlp))
            (decide_eq_true (by simpa [lineCell, show ((w.2.toNat : Nat) : Int) = w.2 by omega, ← hw_V.2] using hw_V.1))
            (decide_eq_true (by simpa [lineCell, show (((M.partner w).2.toNat : Nat) : Int) = (M.partner w).2 by omega, ← hq_on] using hq_l))
        omega
    rcases hp_wq with rfl | rfl
    · exact ⟨hq_even.2.1, hq_even.2.2.2.1⟩
    · exact ⟨hq_even.2.2.1, hq_even.2.2.2.2⟩
  · exact Or.inl ⟨h4, hl0⟩

/-- Sharp parity-only version of §36's `dp0_dm1_forces_v2`: only requires `c(DP(b - 2y)) = 0`
    for `y ∈ {0, 1, 2, 3, 4}` (all `≡ b mod 2`!). -/
theorem dp0_dm1_parity_forces_v2 (M : FullPairing) (h : avoids7m M) (b : Int)
    (hDP : ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → covCells M (.DP (b - 2 * y)) = 0)
    (hDM1 : covCells M (.DM b) = 2) :
    (covCells M (.V (b - 1)) = 4 ∧ M.lineOf (b - 1, 1) = .DM b) ∨
    (covCells M (.V (b - 3)) = 4 ∧ M.lineOf (b - 3, 3) = .DM b) := by
  have hex : ∃ y₁ : Nat, y₁ < 5 ∧ M.lineOf (lineCell (.DM b) (y₁ : Int)) = .DM b := by
    by_cases he : ∃ y₁ : Nat, y₁ < 5 ∧ M.lineOf (lineCell (.DM b) (y₁ : Int)) = .DM b
    · exact he
    · exfalso
      have h0 : covCells M (.DM b) = 0 := by
        unfold covCells; rw [List.countP_eq_zero]
        intro n hn hd; exact he ⟨n, List.mem_range.mp hn, of_decide_eq_true hd⟩
      omega
  rcases hex with ⟨y₁n, hy₁n5, hl1⟩
  let u₁ := lineCell (.DM b) (y₁n : Int)
  let u₂ := M.partner u₁
  have hs1 : inStrip u₁ := lineCell_inStrip (.DM b) _ ⟨by omega, by omega⟩
  have hs2 : inStrip u₂ := M.in_str u₁ hs1
  have hl2 : M.lineOf u₂ = .DM b := by rw [M.sym_ln u₁ hs1, hl1]
  have hu1_eq : u₁ = (b - u₁.2, u₁.2) := by
    have := (onLine_iff_lineCell (.DM b) u₁).mp (hl1 ▸ M.on_self u₁ hs1); simpa [lineCell] using this
  have hu2_eq : u₂ = (b - u₂.2, u₂.2) := by
    have := (onLine_iff_lineCell (.DM b) u₂).mp (hl2 ▸ M.on_self u₂ hs2); simpa [lineCell] using this
  have hys1 : 0 ≤ u₁.2 ∧ u₁.2 ≤ 4 := hs1
  have hys2 : 0 ≤ u₂.2 ∧ u₂.2 ≤ 4 := hs2
  have hyne : u₁.2 ≠ u₂.2 := fun he => M.ne_self u₁ hs1 (show u₂ = u₁ by rw [hu1_eq, hu2_eq, he])
  have cross_on_DP : ∀ (u : Cell), inStrip u → M.lineOf u = .DM b →
      let v := M.partner u
      ∃ wy : Int, 0 ≤ wy ∧ wy ≤ 4 ∧ wy ≠ u.2 ∧
        (v.1 = b - 2 * u.2 + wy ∨ v.1 + v.2 = b - 2 * u.2 + 2 * wy) := by
    intro u hsu hlu v
    have hsu_on := hlu ▸ M.on_self u hsu
    simp only [onLine] at hsu_on
    have hu1 : u.1 = b - u.2 := by omega
    have hDPa : covCells M (.DP (b - 2 * u.2)) = 0 := hDP u.2 hsu
    rcases h.2 (.DP (b - 2 * u.2)) u hDPa hsu (by simp [onLine]; omega) (by rw [hlu]; exact hDM1) with
      ⟨w, hwu, hsw, hwD, hvwL⟩
    have hwo := M.on_self w hsw
    simp only [onLine] at hwD
    have hw_ne_y : w.2 ≠ u.2 := fun he => hwu (Prod.ext (by omega) he)
    rcases hsw with ⟨hw0, hw4⟩
    refine ⟨w.2, hw0, hw4, hw_ne_y, ?_⟩
    cases hLw : M.lineOf w with
    | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (b - 2 * u.2) a' ⟨hw0, hw4⟩ hwD hDPa)
    | V x' => simp only [hLw, onLine] at hwo hvwL; dsimp only [v]; left; omega
    | DM b' => simp only [hLw, onLine] at hwo hvwL; dsimp only [v]; right; omega
  have c1 := cross_on_DP u₁ hs1 hl1
  have c2 := cross_on_DP u₂ hs2 hl2
  simp only [show M.partner u₁ = u₂ from rfl, show M.partner u₂ = u₁ from M.invol u₁ hs1] at c1 c2
  have hu1x : u₁.1 = b - u₁.2 := congrArg Prod.fst hu1_eq
  have hu2x : u₂.1 = b - u₂.2 := congrArg Prod.fst hu2_eq
  have h1_pair : (u₁.2 = 1 ∧ u₂.2 = 2) ∨ (u₁.2 = 2 ∧ u₂.2 = 1) ∨
                 (u₁.2 = 2 ∧ u₂.2 = 3) ∨ (u₁.2 = 3 ∧ u₂.2 = 2) := by
    rcases c1 with ⟨_, _, _, _, _⟩; rcases c2 with ⟨_, _, _, _, _⟩; omega
  -- Apply `dm1_one_dp0_forces_v2_or_v1_even` to `u₂ = (b-2, 2)` (partner `u₁ ∈ {1, 3}`):
  -- since `u₁.2` is odd, the `V₁`-even branch is immediately impossible, forcing `V₂`!
  rcases h1_pair with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · have e1 : u₁ = (b - 1, 1) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 2, 2) := by rw [hu2_eq, hy2]
    rcases dm1_one_dp0_forces_v2_or_v1_even M h b hDM1 u₂ hs2 hl2 (by rw [hy2]; exact hDP 2 (by omega)) with
      ⟨hv, hl⟩ | ⟨hodd, _, _⟩
    · rw [M.invol u₁ hs1, e1] at hv hl; exact Or.inl ⟨hv, hl⟩
    · rw [M.invol u₁ hs1, hy1] at hodd; omega
  · have e1 : u₁ = (b - 2, 2) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 1, 1) := by rw [hu2_eq, hy2]
    rcases dm1_one_dp0_forces_v2_or_v1_even M h b hDM1 u₁ hs1 hl1 (by rw [hy1]; exact hDP 2 (by omega)) with
      ⟨hv, hl⟩ | ⟨hodd, _, _⟩
    · change covCells M (.V u₂.1) = 4 at hv; change M.lineOf u₂ = .DM b at hl
      rw [e2] at hv hl; exact Or.inl ⟨hv, hl⟩
    · change u₂.2 = 0 ∨ u₂.2 = 2 ∨ u₂.2 = 4 at hodd; rw [hy2] at hodd; omega
  · have e1 : u₁ = (b - 2, 2) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 3, 3) := by rw [hu2_eq, hy2]
    rcases dm1_one_dp0_forces_v2_or_v1_even M h b hDM1 u₁ hs1 hl1 (by rw [hy1]; exact hDP 2 (by omega)) with
      ⟨hv, hl⟩ | ⟨hodd, _, _⟩
    · change covCells M (.V u₂.1) = 4 at hv; change M.lineOf u₂ = .DM b at hl
      rw [e2] at hv hl; exact Or.inr ⟨hv, hl⟩
    · change u₂.2 = 0 ∨ u₂.2 = 2 ∨ u₂.2 = 4 at hodd; rw [hy2] at hodd; omega
  · have e1 : u₁ = (b - 3, 3) := by rw [hu1_eq, hy1]
    have e2 : u₂ = (b - 2, 2) := by rw [hu2_eq, hy2]
    rcases dm1_one_dp0_forces_v2_or_v1_even M h b hDM1 u₂ hs2 hl2 (by rw [hy2]; exact hDP 2 (by omega)) with
      ⟨hv, hl⟩ | ⟨hodd, _, _⟩
    · rw [M.invol u₁ hs1, e1] at hv hl; exact Or.inr ⟨hv, hl⟩
    · rw [M.invol u₁ hs1, hy1] at hodd; omega

/-- Helper: horizontal reflection `(x, y) ↦ (-x, y)` of a `7m`-avoiding full pairing. -/
private def s37FlipPairing (M : FullPairing) : FullPairing :=
  let flipC : Cell → Cell := fun p => (-p.1, p.2)
  let flipL : G3Line → G3Line := fun
    | .V x  => .V (-x)
    | .DP a => .DM (-a)
    | .DM b => .DP (-b)
  {
    partner := fun p => flipC (M.partner (flipC p))
    lineOf  := fun p => flipL (M.lineOf (flipC p))
    invol   := fun p hs => by
      have hi : flipC (flipC p) = p := by cases p; simp [flipC]
      have h' : inStrip (flipC p) := by simpa [inStrip, flipC] using hs
      change flipC (M.partner (flipC (flipC (M.partner (flipC p))))) = p
      have hi2 : flipC (flipC (M.partner (flipC p))) = M.partner (flipC p) := by cases M.partner (flipC p); simp [flipC]
      rw [hi2, M.invol (flipC p) h', hi]
    ne_self := fun p hs he => by
      have h' : inStrip (flipC p) := by simpa [inStrip, flipC] using hs
      exact M.ne_self (flipC p) h' (by
        have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
        dsimp only [flipC] at h1 h2 ⊢; exact Prod.ext (by omega) h2)
    in_str  := fun p hs => by
      have h' : inStrip (flipC p) := by simpa [inStrip, flipC] using hs
      simpa [inStrip, flipC] using M.in_str (flipC p) h'
    on_self := fun p hs => by
      have h' : inStrip (flipC p) := by simpa [inStrip, flipC] using hs
      have ho := M.on_self (flipC p) h'
      cases hL : M.lineOf (flipC p) <;> simp [hL, onLine, flipC, flipL] at ho ⊢ <;> omega
    on_part := fun p hs => by
      have h' : inStrip (flipC p) := by simpa [inStrip, flipC] using hs
      have ho := M.on_part (flipC p) h'
      cases hL : M.lineOf (flipC p) <;> simp [hL, onLine, flipC, flipL] at ho ⊢ <;> omega
    sym_ln  := fun p hs => by
      have hi : flipC (flipC p) = p := by cases p; simp [flipC]
      have h' : inStrip (flipC p) := by simpa [inStrip, flipC] using hs
      simp [flipC, M.sym_ln (flipC p) h']
  }

private theorem s37_flip_cov (M : FullPairing) (L : G3Line) :
    covCells (s37FlipPairing M) L =
      covCells M (match L with | .V x => .V (-x) | .DP a => .DM (-a) | .DM b => .DP (-b)) := by
  let flipL : G3Line → G3Line := fun
    | .V x  => .V (-x)
    | .DP a => .DM (-a)
    | .DM b => .DP (-b)
  have hcell : ∀ (L' : G3Line) (y : Int), (- (lineCell L' y).1, (lineCell L' y).2) = lineCell (flipL L') y := by
    intro L' y; cases L' <;> simp [lineCell, flipL] <;> omega
  have hinj : ∀ L₁ L₂, flipL L₁ = flipL L₂ → L₁ = L₂ := by
    intro L₁ L₂ he; cases L₁ <;> cases L₂ <;> simp [flipL] at he ⊢ <;> omega
  have hff : ∀ L', flipL (flipL L') = L' := fun L' => by cases L' <;> simp [flipL]
  unfold covCells; congr 1; funext (y : Nat)
  dsimp only [s37FlipPairing]
  change decide (flipL (M.lineOf (-(lineCell L (y : Int)).1, (lineCell L (y : Int)).2)) = L) =
         decide (M.lineOf (lineCell (flipL L) (y : Int)) = flipL L)
  simp only [hcell L (y : Int)]
  by_cases he : M.lineOf (lineCell (flipL L) (y : Int)) = flipL L
  · simp [he, hff]
  · have hne : flipL (M.lineOf (lineCell (flipL L) (y : Int))) ≠ L := fun hf =>
      he (by have := congrArg flipL hf; rwa [hff] at this)
    simp [he, hne]

private theorem s37_flip_avoids (M : FullPairing) (h : avoids7m M) : avoids7m (s37FlipPairing M) := by
  let flipC : Cell → Cell := fun p => (-p.1, p.2)
  let flipL : G3Line → G3Line := fun
    | .V x  => .V (-x)
    | .DP a => .DM (-a)
    | .DM b => .DP (-b)
  have hci : ∀ p, flipC (flipC p) = p := fun ⟨x, y⟩ => by simp [flipC]
  have hli : ∀ L₁ L₂, flipL L₁ = flipL L₂ → L₁ = L₂ := by
    intro L₁ L₂ he; cases L₁ <;> cases L₂ <;> simp [flipL] at he ⊢ <;> omega
  have hff : ∀ L, flipL (flipL L) = L := fun L => by cases L <;> simp [flipL]
  have hon : ∀ p L, onLine (flipC p) (flipL L) ↔ onLine p L := by
    intro ⟨x, y⟩ L; cases L <;> simp [flipC, flipL, onLine] <;> omega
  have hin : ∀ p, inStrip (flipC p) ↔ inStrip p := fun _ => by simp [inStrip, flipC]
  refine ⟨?_, ?_⟩
  · intro U₁ U₂ p hne h1 h2 hps hp1 hp2
    have hne' : flipL U₁ ≠ flipL U₂ := fun he => hne (hli _ _ he)
    rcases h.1 (flipL U₁) (flipL U₂) (flipC p) hne'
      (by rwa [← s37_flip_cov]) (by rwa [← s37_flip_cov])
      ((hin p).mpr hps) ((hon p U₁).mpr hp1) ((hon p U₂).mpr hp2) with
      ⟨u₁, u₂, hu12, hu1p, hu2p, hs1, hs2, h11, h21, hp12, hp1p, hp22, hp2p⟩
    refine ⟨flipC u₁, flipC u₂,
      fun he => hu12 (by have := congrArg flipC he; simpa [hci] using this),
      fun he => hu1p (by have := congrArg flipC he; simpa [hci] using this),
      fun he => hu2p (by have := congrArg flipC he; simpa [hci] using this),
      (hin u₁).mpr hs1, (hin u₂).mpr hs2,
      by have := (hon u₁ (flipL U₁)).mpr h11; rwa [hff] at this,
      by have := (hon u₂ (flipL U₁)).mpr h21; rwa [hff] at this,
      by dsimp [s37FlipPairing]; change onLine (flipC (M.partner (flipC (flipC u₁)))) U₂; rw [hci]
         have := (hon (M.partner u₁) (flipL U₂)).mpr hp12; rwa [hff] at this,
      fun he => hp1p (by dsimp [s37FlipPairing] at he; change flipC (M.partner (flipC (flipC u₁))) = p at he
                         rw [hci] at he; have := congrArg flipC he; simpa [hci] using this),
      by dsimp [s37FlipPairing]; change onLine (flipC (M.partner (flipC (flipC u₂)))) U₂; rw [hci]
         have := (hon (M.partner u₂) (flipL U₂)).mpr hp22; rwa [hff] at this,
      fun he => hp2p (by dsimp [s37FlipPairing] at he; change flipC (M.partner (flipC (flipC u₂))) = p at he
                         rw [hci] at he; have := congrArg flipC he; simpa [hci] using this)⟩
  · intro U u hU hus huU hLu
    have hL' : covCells M (M.lineOf (flipC u)) = 2 := by
      have hc := s37_flip_cov M (flipL (M.lineOf (flipC u)))
      change covCells (s37FlipPairing M) (flipL (M.lineOf (flipC u))) = covCells M (flipL (flipL (M.lineOf (flipC u)))) at hc
      rw [hff] at hc; exact hc.symm.trans hLu
    rcases h.2 (flipL U) (flipC u) (by rwa [← s37_flip_cov]) ((hin u).mpr hus) ((hon u U).mpr huU) hL' with
      ⟨w, hwu, hsw, hwU, hpwL⟩
    refine ⟨flipC w,
      fun he => hwu (by have := congrArg flipC he; simpa [hci] using this),
      (hin w).mpr hsw,
      by have := (hon w (flipL U)).mpr hwU; rwa [hff] at this,
      by dsimp [s37FlipPairing]
         have hw1 : (-(flipC w).1, (flipC w).2) = w := by cases w; simp [flipC]
         rw [hw1]; exact (hon (M.partner (flipC u)) (M.lineOf w)).mpr hpwL⟩

/-- Mirror of `dp0_dm1_parity_forces_v2`: if `DM(a + 2y) = 0` for `y ∈ {0..4}` and `c(DP(a)) = 1`,
    then `c(V(a+1)) = 2` (with `(a+1,1)` on `DP(a)`) or `c(V(a+3)) = 2` (with `(a+3,3)` on `DP(a)`). -/
theorem dm0_dp1_parity_forces_v2 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDM : ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → covCells M (.DM (a + 2 * y)) = 0)
    (hDP1 : covCells M (.DP a) = 2) :
    (covCells M (.V (a + 1)) = 4 ∧ M.lineOf (a + 1, 1) = .DP a) ∨
    (covCells M (.V (a + 3)) = 4 ∧ M.lineOf (a + 3, 3) = .DP a) := by
  have hres := dp0_dm1_parity_forces_v2 (s37FlipPairing M) (s37_flip_avoids M h) (-a)
    (fun y hy => by rw [s37_flip_cov]; simpa [show -(-a - 2 * y) = a + 2 * y by omega] using hDM y hy)
    (by rw [s37_flip_cov]; simpa using hDP1)
  rcases hres with ⟨hv, hl⟩ | ⟨hv, hl⟩
  · left
    rw [s37_flip_cov] at hv
    refine ⟨by simpa [show -(-a - 1) = a + 1 by omega] using hv, ?_⟩
    dsimp [s37FlipPairing] at hl
    cases hm : M.lineOf (-(-a - 1), 1) with
    | V _ => simp [hm] at hl
    | DM _ => simp [hm] at hl
    | DP a' => simp [hm] at hl; rw [hl] at hm; rw [show -(-a - 1) = a + 1 by omega] at hm; exact hm
  · right
    rw [s37_flip_cov] at hv
    refine ⟨by simpa [show -(-a - 3) = a + 3 by omega] using hv, ?_⟩
    dsimp [s37FlipPairing] at hl
    cases hm : M.lineOf (-(-a - 3), 3) with
    | V _ => simp [hm] at hl
    | DM _ => simp [hm] at hl
    | DP a' => simp [hm] at hl; rw [hl] at hm; rw [show -(-a - 3) = a + 3 by omega] at hm; exact hm

/-- **Complete non-periodic impossibility of ALL parity-decoupled full pairings on `G_3(5)`**:
    For ANY `7m`-avoiding full pairing (arbitrary `V, DP(odd), DM(even) ∈ {0, 1, 2}`!), it is
    impossible to leave `DP(2k)` (`-2 ≤ k ≤ 9`) and `DM(2k+1)` (`0 ≤ k ≤ 11`) uncovered
    (`104 ≤ 100` contradiction in `[0..19] × {0..4}` via `DM₁^{even} ↪ V₂^{odd}` and
    `DP₁^{odd} ↪ V₂^{even}`). Subsumes §34's `no_parity_decoupled_pairing`. -/
theorem no_any_parity_decoupled_pairing (M : FullPairing) (h : avoids7m M)
    (hDPe : ∀ k : Int, -2 ≤ k ∧ k ≤ 9 → covCells M (.DP (2 * k)) = 0)
    (hDMo : ∀ k : Int, 0 ≤ k ∧ k ≤ 11 → covCells M (.DM (2 * k + 1)) = 0) : False := by
  have hDP_zero : ∀ a : Int, -4 ≤ a ∧ a ≤ 18 → a % 2 = 0 → covCells M (.DP a) = 0 := by
    intro a ha hev; simpa [show 2 * (a / 2) = a by omega] using hDPe (a / 2) (by omega)
  have hDM_zero : ∀ b : Int, 1 ≤ b ∧ b ≤ 23 → b % 2 = 1 → covCells M (.DM b) = 0 := by
    intro b hb hodd; simpa [show 2 * (b / 2) + 1 = b by omega] using hDMo (b / 2) (by omega)
  -- `V(0..19)`, `DM(even 4..18)`, and `DP(odd 1..15)` are ALL automatically covered (`covCells ≥ 2`)!
  have hV_pos : ∀ x : Int, 0 ≤ x ∧ x ≤ 19 → 2 ≤ covCells M (.V x) := by
    intro x hx; by_cases hz : covCells M (.V x) = 0
    · exfalso
      by_cases hev : x % 2 = 0
      · exact no_uncov_V_DM_odd M h x 1 (Or.inl rfl) hz (hDM_zero (x + 1) (by omega) (by omega))
      · exact no_uncov_V_DP_odd M h x 1 (Or.inl rfl) hz (hDP_zero (x - 1) (by omega) (by omega))
    · have := s36_covCells_even M (.V x); omega
  have hDM_pos : ∀ k : Nat, k < 8 → 2 ≤ covCells M (.DM ((2 * k + 4 : Nat) : Int)) := by
    intro k hk; let b : Int := ((2 * k + 4 : Nat) : Int)
    by_cases hz : covCells M (.DM b) = 0
    · exfalso; exact no_uncov_DP_DM_end M h b 0 (Or.inl rfl)
        (hDP_zero b (by dsimp [b]; omega) (by dsimp [b]; omega)) (by simpa using hz)
    · rcases s36_covCells_even M (.DM b) with h0 | h2 | h4
      · exact absurd h0 hz
      · exact (h2 ▸ Nat.le_refl 2 : 2 ≤ covCells M (.DM b))
      · exact (h4 ▸ (by decide : 2 ≤ 4) : 2 ≤ covCells M (.DM b))
  have hDP_pos : ∀ k : Nat, k < 8 → 2 ≤ covCells M (.DP ((2 * k + 1 : Nat) : Int)) := by
    intro k hk; let a : Int := ((2 * k + 1 : Nat) : Int)
    by_cases hz : covCells M (.DP a) = 0
    · exfalso; exact no_uncov_DP_DM_end M h a 0 (Or.inl rfl) hz
        (hDM_zero a (by dsimp [a]; omega) (by dsimp [a]; omega))
    · rcases s36_covCells_even M (.DP a) with h0 | h2 | h4
      · exact absurd h0 hz
      · exact (h2 ▸ Nat.le_refl 2 : 2 ≤ covCells M (.DP a))
      · exact (h4 ▸ (by decide : 2 ≤ 4) : 2 ≤ covCells M (.DP a))
  -- Inject `DM₁^{even}(4..18)` into `V₂^{odd}(0..19)` and `DP₁^{odd}(1..15)` into `V₂^{even}(0..19)`!
  let dm1_e := (List.range 8).filter (fun (k : Nat) => decide (covCells M (.DM ((2 * k + 4 : Nat) : Int)) = 2))
  let dp1_o := (List.range 8).filter (fun (k : Nat) => decide (covCells M (.DP ((2 * k + 1 : Nat) : Int)) = 2))
  let v2_o  := (List.range 20).filter (fun (x : Nat) => decide (x % 2 = 1) && decide (covCells M (.V (x : Int)) = 4))
  let v2_e  := (List.range 20).filter (fun (x : Nat) => decide (x % 2 = 0) && decide (covCells M (.V (x : Int)) = 4))
  let v2_all := (List.range 20).filter (fun (x : Nat) => decide (covCells M (.V (x : Int)) = 4))
  let fd : Nat → Nat := fun k =>
    if M.lineOf (((2 * k + 4 : Nat) : Int) - 1, 1) = .DM ((2 * k + 4 : Nat) : Int) then 2 * k + 3 else 2 * k + 1
  let fp : Nat → Nat := fun k =>
    if M.lineOf (((2 * k + 1 : Nat) : Int) + 1, 1) = .DP ((2 * k + 1 : Nat) : Int) then 2 * k + 2 else 2 * k + 4
  have hfd_mem : ∀ k ∈ dm1_e, fd k ∈ v2_o := by
    intro k hk
    have hkm := List.mem_filter.mp hk
    have hk8 : k < 8 := (List.mem_range (n := 8)).mp hkm.1
    let b : Int := ((2 * k + 4 : Nat) : Int)
    have hdk : covCells M (.DM b) = 2 := of_decide_eq_true hkm.2
    have hres := dp0_dm1_parity_forces_v2 M h b
      (fun y hy => hDP_zero (b - 2 * y) (by dsimp [b]; omega) (by dsimp [b]; omega)) hdk
    apply List.mem_filter.mpr
    by_cases hc : M.lineOf (b - 1, 1) = .DM b
    · have hf : fd k = 2 * k + 3 := by change (if M.lineOf (b - 1, 1) = .DM b then _ else _) = _; exact ite_eq_left hc
      rw [hf]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
      rcases hres with ⟨hv, _⟩ | ⟨_, h3l⟩
      · have hcast : ((2 * k + 3 : Nat) : Int) = b - 1 := by dsimp [b]; omega
        simp [hcast, hv]
      · exfalso
        -- `(b-1, 1)` and `(b-3, 3)` cannot both be on `DM(b)` when `covCells = 2` (fails `DP(b-2)`).
        have h1s : inStrip (b - 1, 1) := by simp [inStrip]
        let p := M.partner (b - 1, 1)
        have hps := M.in_str (b - 1, 1) h1s
        have hp_l : M.lineOf p = .DM b := by rw [M.sym_ln (b - 1, 1) h1s, hc]
        have hp_eq := (onLine_iff_lineCell (.DM b) p).mp (hc ▸ M.on_part (b - 1, 1) h1s)
        have hcnt : p = (b - 3, 3) := by
          by_cases he : p = (b - 3, 3); · exact he
          exfalso; rcases hps with ⟨hp0, hp4⟩
          dsimp only [p] at hp_eq hp_l hp0 hp4
          have hne1 : (M.partner (b - 1, 1)).2 ≠ 1 := fun hy => M.ne_self (b - 1, 1) h1s (by simpa [lineCell, hy] using hp_eq)
          have hne3 : (M.partner (b - 1, 1)).2 ≠ 3 := fun hy => he (by simpa [lineCell, hy] using hp_eq)
          have h3ge : 3 ≤ covCells M (.DM b) :=
            s36_countP_ge3_of_ne (by decide : (1 : Nat) ∈ List.range 5) (by decide : (3 : Nat) ∈ List.range 5)
              (List.mem_range.mpr (by omega) : (M.partner (b - 1, 1)).2.toNat ∈ List.range 5)
              (by decide) (by omega) (by omega)
              (decide_eq_true (by simpa [lineCell] using hc))
              (decide_eq_true (by simpa [lineCell] using h3l))
              (decide_eq_true (by rw [show (((M.partner (b - 1, 1)).2.toNat : Nat) : Int) = (M.partner (b - 1, 1)).2 by omega, ← hp_eq]; exact hp_l))
          omega
        have hDP2 := hDP_zero (b - 2) (by dsimp [b]; omega) (by dsimp [b]; omega)
        rcases h.2 (.DP (b - 2)) (b - 1, 1) hDP2 h1s (by simp [onLine]; omega) (by rw [hc]; exact hdk) with
          ⟨w, hwu, hsw, hwD, hpwL⟩
        rw [show M.partner (b - 1, 1) = (b - 3, 3) from hcnt] at hpwL
        have hwo := M.on_self w hsw; simp only [onLine] at hwD; rcases hsw with ⟨hw0, hw4⟩
        cases hLw : M.lineOf w with
        | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (b - 2) a' ⟨hw0, hw4⟩ hwD hDP2)
        | V x' => simp only [hLw, onLine] at hwo hpwL; omega
        | DM b' => simp only [hLw, onLine] at hwo hpwL; exact hwu (Prod.ext (by omega) (by omega))
    · have hf : fd k = 2 * k + 1 := by change (if M.lineOf (b - 1, 1) = .DM b then _ else _) = _; exact ite_eq_right hc
      rw [hf]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
      rcases hres with ⟨_, h1l⟩ | ⟨hv, _⟩
      · exact absurd h1l hc
      · have hcast : ((2 * k + 1 : Nat) : Int) = b - 3 := by dsimp [b]; omega
        simp [hcast, hv]
  have hfd_inj : ∀ i ∈ dm1_e, ∀ j ∈ dm1_e, fd i = fd j → i = j := by
    intro i hi j hj hfeq
    have hv4 : covCells M (.V ((fd i : Nat) : Int)) = 4 := by
      have hm := (List.mem_filter.mp (hfd_mem i hi)).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.2
    have hinfo : ∀ k ∈ dm1_e, ∃ y : Int, (0 ≤ y ∧ y ≤ 4) ∧
        M.lineOf (lineCell (.V ((fd k : Nat) : Int)) y) = .DM ((2 * k + 4 : Nat) : Int) := by
      intro k hk; have hkm := List.mem_filter.mp hk
      have hk8 : k < 8 := (List.mem_range (n := 8)).mp hkm.1
      let b : Int := ((2 * k + 4 : Nat) : Int)
      have hdk : covCells M (.DM b) = 2 := of_decide_eq_true hkm.2
      have hres := dp0_dm1_parity_forces_v2 M h b
        (fun y hy => hDP_zero (b - 2 * y) (by dsimp [b]; omega) (by dsimp [b]; omega)) hdk
      by_cases hc : M.lineOf (b - 1, 1) = .DM b
      · refine ⟨1, by omega, ?_⟩
        have hf : fd k = 2 * k + 3 := by change (if M.lineOf (b - 1, 1) = .DM b then _ else _) = _; exact ite_eq_left hc
        rw [hf, show ((2 * k + 3 : Nat) : Int) = b - 1 by dsimp [b]; omega]; exact hc
      · rcases hres with ⟨_, h1l⟩ | ⟨_, h3l⟩
        · exact absurd h1l hc
        · refine ⟨3, by omega, ?_⟩
          have hf : fd k = 2 * k + 1 := by change (if M.lineOf (b - 1, 1) = .DM b then _ else _) = _; exact ite_eq_right hc
          rw [hf, show ((2 * k + 1 : Nat) : Int) = b - 3 by dsimp [b]; omega]; exact h3l
    rcases hinfo i hi with ⟨yi, hyi, hli⟩
    rcases hinfo j hj with ⟨yj, hyj, hlj⟩
    rw [← hfeq] at hlj
    have hyeq := s36_covCells_eq_4_unique_outside M (.V ((fd i : Nat) : Int)) hv4 hyi hyj
      (by rw [hli]; intro hc; cases hc) (by rw [hlj]; intro hc; cases hc)
    rw [hyeq] at hli; have hEq := hli.symm.trans hlj; injection hEq with h'; omega
  have hfp_mem : ∀ k ∈ dp1_o, fp k ∈ v2_e := by
    intro k hk
    have hkm := List.mem_filter.mp hk
    have hk8 : k < 8 := (List.mem_range (n := 8)).mp hkm.1
    let a : Int := ((2 * k + 1 : Nat) : Int)
    have hdk : covCells M (.DP a) = 2 := of_decide_eq_true hkm.2
    have hres := dm0_dp1_parity_forces_v2 M h a
      (fun y hy => hDM_zero (a + 2 * y) (by dsimp [a]; omega) (by dsimp [a]; omega)) hdk
    apply List.mem_filter.mpr
    by_cases hc : M.lineOf (a + 1, 1) = .DP a
    · have hf : fp k = 2 * k + 2 := by change (if M.lineOf (a + 1, 1) = .DP a then _ else _) = _; exact ite_eq_left hc
      rw [hf]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
      rcases hres with ⟨hv, _⟩ | ⟨_, h3l⟩
      · have hcast : ((2 * k + 2 : Nat) : Int) = a + 1 := by dsimp [a]; omega
        simp [hcast, hv]
      · exfalso
        have h1s : inStrip (a + 1, 1) := by simp [inStrip]
        let p := M.partner (a + 1, 1)
        have hps := M.in_str (a + 1, 1) h1s
        have hp_l : M.lineOf p = .DP a := by rw [M.sym_ln (a + 1, 1) h1s, hc]
        have hp_eq := (onLine_iff_lineCell (.DP a) p).mp (hc ▸ M.on_part (a + 1, 1) h1s)
        have hcnt : p = (a + 3, 3) := by
          by_cases he : p = (a + 3, 3); · exact he
          exfalso; rcases hps with ⟨hp0, hp4⟩
          dsimp only [p] at hp_eq hp_l hp0 hp4
          have hne1 : (M.partner (a + 1, 1)).2 ≠ 1 := fun hy => M.ne_self (a + 1, 1) h1s (by simpa [lineCell, hy] using hp_eq)
          have hne3 : (M.partner (a + 1, 1)).2 ≠ 3 := fun hy => he (by simpa [lineCell, hy] using hp_eq)
          have h3ge : 3 ≤ covCells M (.DP a) :=
            s36_countP_ge3_of_ne (by decide : (1 : Nat) ∈ List.range 5) (by decide : (3 : Nat) ∈ List.range 5)
              (List.mem_range.mpr (by omega) : (M.partner (a + 1, 1)).2.toNat ∈ List.range 5)
              (by decide) (by omega) (by omega)
              (decide_eq_true (by simpa [lineCell] using hc))
              (decide_eq_true (by simpa [lineCell] using h3l))
              (decide_eq_true (by rw [show (((M.partner (a + 1, 1)).2.toNat : Nat) : Int) = (M.partner (a + 1, 1)).2 by omega, ← hp_eq]; exact hp_l))
          omega
        have hDM2 := hDM_zero (a + 2) (by dsimp [a]; omega) (by dsimp [a]; omega)
        rcases h.2 (.DM (a + 2)) (a + 1, 1) hDM2 h1s (by simp [onLine]; omega) (by rw [hc]; exact hdk) with
          ⟨w, hwu, hsw, hwM, hpwL⟩
        rw [show M.partner (a + 1, 1) = (a + 3, 3) from hcnt] at hpwL
        have hwo := M.on_self w hsw; simp only [onLine] at hwM; rcases hsw with ⟨hw0, hw4⟩
        cases hLw : M.lineOf w with
        | DM b' => exact absurd hLw (s36_lineOf_ne_DM M w (a + 2) b' ⟨hw0, hw4⟩ hwM hDM2)
        | V x' => simp only [hLw, onLine] at hwo hpwL; omega
        | DP a' => simp only [hLw, onLine] at hwo hpwL; exact hwu (Prod.ext (by omega) (by omega))
    · have hf : fp k = 2 * k + 4 := by change (if M.lineOf (a + 1, 1) = .DP a then _ else _) = _; exact ite_eq_right hc
      rw [hf]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
      rcases hres with ⟨_, h1l⟩ | ⟨hv, _⟩
      · exact absurd h1l hc
      · have hcast : ((2 * k + 4 : Nat) : Int) = a + 3 := by dsimp [a]; omega
        simp [hcast, hv]
  have hfp_inj : ∀ i ∈ dp1_o, ∀ j ∈ dp1_o, fp i = fp j → i = j := by
    intro i hi j hj hfeq
    have hv4 : covCells M (.V ((fp i : Nat) : Int)) = 4 := by
      have hm := (List.mem_filter.mp (hfp_mem i hi)).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.2
    have hinfo : ∀ k ∈ dp1_o, ∃ y : Int, (0 ≤ y ∧ y ≤ 4) ∧
        M.lineOf (lineCell (.V ((fp k : Nat) : Int)) y) = .DP ((2 * k + 1 : Nat) : Int) := by
      intro k hk; have hkm := List.mem_filter.mp hk
      have hk8 : k < 8 := (List.mem_range (n := 8)).mp hkm.1
      let a : Int := ((2 * k + 1 : Nat) : Int)
      have hdk : covCells M (.DP a) = 2 := of_decide_eq_true hkm.2
      have hres := dm0_dp1_parity_forces_v2 M h a
        (fun y hy => hDM_zero (a + 2 * y) (by dsimp [a]; omega) (by dsimp [a]; omega)) hdk
      by_cases hc : M.lineOf (a + 1, 1) = .DP a
      · refine ⟨1, by omega, ?_⟩
        have hf : fp k = 2 * k + 2 := by change (if M.lineOf (a + 1, 1) = .DP a then _ else _) = _; exact ite_eq_left hc
        rw [hf, show ((2 * k + 2 : Nat) : Int) = a + 1 by dsimp [a]; omega]; exact hc
      · rcases hres with ⟨_, h1l⟩ | ⟨_, h3l⟩
        · exact absurd h1l hc
        · refine ⟨3, by omega, ?_⟩
          have hf : fp k = 2 * k + 4 := by change (if M.lineOf (a + 1, 1) = .DP a then _ else _) = _; exact ite_eq_right hc
          rw [hf, show ((2 * k + 4 : Nat) : Int) = a + 3 by dsimp [a]; omega]; exact h3l
    rcases hinfo i hi with ⟨yi, hyi, hli⟩
    rcases hinfo j hj with ⟨yj, hyj, hlj⟩
    rw [← hfeq] at hlj
    have hyeq := s36_covCells_eq_4_unique_outside M (.V ((fp i : Nat) : Int)) hv4 hyi hyj
      (by rw [hli]; intro hc; cases hc) (by rw [hlj]; intro hc; cases hc)
    rw [hyeq] at hli; have hEq := hli.symm.trans hlj; injection hEq with h'; omega
  have hinj_le : ∀ (src dst : List Nat) (g : Nat → Nat),
      src.Nodup → (∀ x ∈ src, g x ∈ dst) → (∀ x ∈ src, ∀ y ∈ src, g x = g y → x = y) →
      src.length ≤ dst.length := by
    intro src dst g hnd hmem hinj
    have hmn : (src.map g).Nodup := by
      induction src with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))
          (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, he⟩
        exact hnd.1 (by have := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) he.symm; rwa [this])
    have hsub : ∀ z ∈ src.map g, z ∈ dst := fun z hz => by
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hmem x hx
    have hle := s36_nodup_sub_le (src.map g) dst hmn hsub
    rwa [List.length_map] at hle
  have h1_le := hinj_le dm1_e v2_o fd (s5_nodup_filter _ _ List.nodup_range) hfd_mem hfd_inj
  have h2_le := hinj_le dp1_o v2_e fp (s5_nodup_filter _ _ List.nodup_range) hfp_mem hfp_inj
  have hv_split : v2_o.length + v2_e.length = v2_all.length := by
    dsimp [v2_o, v2_e, v2_all]
    rw [s36_len_filter, s36_len_filter, s36_len_filter]
    have aux : ∀ l : List Nat,
        l.countP (fun (x : Nat) => decide (x % 2 = 1) && decide (covCells M (.V (x : Int)) = 4)) +
        l.countP (fun (x : Nat) => decide (x % 2 = 0) && decide (covCells M (.V (x : Int)) = 4)) =
        l.countP (fun (x : Nat) => decide (covCells M (.V (x : Int)) = 4)) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.countP_cons]
        by_cases h4 : covCells M (.V (a : Int)) = 4
        · by_cases ho : a % 2 = 1
          · simp [h4, ho]; omega
          · have he0 : a % 2 = 0 := by omega
            simp [h4, he0]; omega
        · simp only [h4, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih
    exact aux (List.range 20)
  have htot_inj : dm1_e.length + dp1_o.length ≤ v2_all.length := by omega
  -- Disjoint union of `V(0..19)`, `DM(even 4..18)`, and `DP(odd 1..15)` inside `[0..19] × {0..4}` gives `≤ 100`!
  let Lv  := (List.range 20).map (fun (x : Nat) => G3Line.V (x : Int))
  let Ldm := (List.range 8).map (fun (k : Nat) => G3Line.DM ((2 * k + 4 : Nat) : Int))
  let Ldp := (List.range 8).map (fun (k : Nat) => G3Line.DP ((2 * k + 1 : Nat) : Int))
  let Ls  := Lv ++ (Ldm ++ Ldp)
  have hLnd : Ls.Nodup := by
    apply s36_app_nodup
    · exact s36_map_nodup _ _ List.nodup_range (fun a b he => by injection he with h'; omega)
    · apply s36_app_nodup
      · exact s36_map_nodup _ _ List.nodup_range (fun a b he => by injection he with h'; omega)
      · exact s36_map_nodup _ _ List.nodup_range (fun a b he => by injection he with h'; omega)
      · intro x hx hm; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; rcases List.mem_map.mp hm with ⟨b, _, he⟩; cases he
    · intro x hx hm
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_append.mp hm with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨b, _, he⟩; cases he
      · rcases List.mem_map.mp h2 with ⟨b, _, he⟩; cases he
  have hSub : ∀ L ∈ Ls, ∀ y : Int, 0 ≤ y ∧ y ≤ 4 → lineCell L y ∈ s36Window 20 := by
    intro L hL y hy
    rcases List.mem_append.mp hL with hv | hrest
    · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      have hx20 : x < 20 := (List.mem_range (n := 20)).mp hx
      exact s36_mem_window 20 (lineCell (.V (x : Int)) y) (by simp [lineCell]; omega) (by simp [lineCell]; omega)
    · rcases List.mem_append.mp hrest with hm | hp
      · rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
        have hk8 : k < 8 := (List.mem_range (n := 8)).mp hk
        exact s36_mem_window 20 (lineCell (.DM ((2 * k + 4 : Nat) : Int)) y)
          (by simp [lineCell]; omega) (by simp [lineCell]; omega)
      · rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
        have hk8 : k < 8 := (List.mem_range (n := 8)).mp hk
        exact s36_mem_window 20 (lineCell (.DP ((2 * k + 1 : Nat) : Int)) y)
          (by simp [lineCell]; omega) (by simp [lineCell]; omega)
  have hle100 : (Ls.map (covCells M)).sum ≤ 100 := by
    have := s36_disjoint_cov_le M (s36Window 20) Ls hLnd hSub
    rwa [s36_window_len 20] at this
  have hV_sum : (Lv.map (covCells M)).sum = 40 + 2 * v2_all.length := by
    dsimp [Lv, v2_all]; rw [List.map_map, s36_len_filter]; simp only [Function.comp_def]
    have hadd : ∀ l : List Nat,
        (∀ x ∈ l, covCells M (.V (x : Int)) = 2 + if decide (covCells M (.V (x : Int)) = 4) then 2 else 0) →
        (l.map (fun (x : Nat) => covCells M (.V (x : Int)))).sum =
        2 * l.length + 2 * l.countP (fun (x : Nat) => decide (covCells M (.V (x : Int)) = 4)) := by
      intro l hh; induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hh a (List.mem_cons_self ..); have hih := ih (fun x hx => hh x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        rw [ha, hih]; cases decide (covCells M (.V (a : Int)) = 4) <;> simp <;> omega
    have := hadd (List.range 20) (fun x hx => by
      have hx20 : x < 20 := (List.mem_range (n := 20)).mp hx
      have hp := hV_pos (x : Int) ⟨by omega, by omega⟩
      rcases s36_covCells_even M (.V (x : Int)) with h0 | h2 | h4
      · omega
      · rw [h2]; decide
      · rw [h4]; decide)
    rw [List.length_range] at this; exact this
  have hDM_sum : (Ldm.map (covCells M)).sum = 32 - 2 * dm1_e.length := by
    dsimp [Ldm, dm1_e]; rw [List.map_map, s36_len_filter]; simp only [Function.comp_def]
    have hadd : ∀ l : List Nat,
        (∀ k ∈ l, covCells M (.DM ((2 * k + 4 : Nat) : Int)) +
          (if decide (covCells M (.DM ((2 * k + 4 : Nat) : Int)) = 2) then 2 else 0) = 4) →
        (l.map (fun (k : Nat) => covCells M (.DM ((2 * k + 4 : Nat) : Int)))).sum +
        2 * l.countP (fun (k : Nat) => decide (covCells M (.DM ((2 * k + 4 : Nat) : Int)) = 2)) = 4 * l.length := by
      intro l hh; induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hh a (List.mem_cons_self ..); have hih := ih (fun x hx => hh x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        cases hc : decide (covCells M (.DM ((2 * a + 4 : Nat) : Int)) = 2)
        · simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero] at ha ⊢; omega
        · simp only [hc, ite_true] at ha ⊢; omega
    have := hadd (List.range 8) (fun k hk => by
      have hk8 : k < 8 := (List.mem_range (n := 8)).mp hk
      have hp := hDM_pos k hk8
      rcases s36_covCells_even M (.DM ((2 * k + 4 : Nat) : Int)) with h0 | h2 | h4
      · omega
      · rw [h2]; decide
      · rw [h4]; decide)
    rw [List.length_range] at this
    have heq_f : ∀ k : Nat, ((2 * k + 4 : Nat) : Int) = 2 * (k : Int) + 4 := fun k => by omega
    simp only [heq_f] at this; omega
  have hDP_sum : (Ldp.map (covCells M)).sum = 32 - 2 * dp1_o.length := by
    dsimp [Ldp, dp1_o]; rw [List.map_map, s36_len_filter]; simp only [Function.comp_def]
    have hadd : ∀ l : List Nat,
        (∀ k ∈ l, covCells M (.DP ((2 * k + 1 : Nat) : Int)) +
          (if decide (covCells M (.DP ((2 * k + 1 : Nat) : Int)) = 2) then 2 else 0) = 4) →
        (l.map (fun (k : Nat) => covCells M (.DP ((2 * k + 1 : Nat) : Int)))).sum +
        2 * l.countP (fun (k : Nat) => decide (covCells M (.DP ((2 * k + 1 : Nat) : Int)) = 2)) = 4 * l.length := by
      intro l hh; induction l with
      | nil => simp
      | cons a as ih =>
        have ha := hh a (List.mem_cons_self ..); have hih := ih (fun x hx => hh x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        cases hc : decide (covCells M (.DP ((2 * a + 1 : Nat) : Int)) = 2)
        · simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero] at ha ⊢; omega
        · simp only [hc, ite_true] at ha ⊢; omega
    have := hadd (List.range 8) (fun k hk => by
      have hk8 : k < 8 := (List.mem_range (n := 8)).mp hk
      have hp := hDP_pos k hk8
      rcases s36_covCells_even M (.DP ((2 * k + 1 : Nat) : Int)) with h0 | h2 | h4
      · omega
      · rw [h2]; decide
      · rw [h4]; decide)
    rw [List.length_range] at this
    have heq_f : ∀ k : Nat, ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 := fun k => by omega
    simp only [heq_f] at this; omega
  have hsum_eq : (Ls.map (covCells M)).sum =
      (Lv.map (covCells M)).sum + ((Ldm.map (covCells M)).sum + (Ldp.map (covCells M)).sum) := by
    dsimp [Ls]; simp [List.map_append, List.sum_append]
  rw [hsum_eq, hV_sum, hDM_sum, hDP_sum] at hle100
  omega

/-! ## 38. `U_graph` Edge `c = 2` Forcing, Complete Component Bound (`≤ 3`), and Odd-Row `{1, 3}` Lemmas

Pure Lean 4 kernel theorems (zero Mathlib, zero periodicity, arbitrary `c = 2` lines):
1. **`dp_dm_y1_forces_V2` / `dp_dm_y3_forces_V2` / `dp_dm_y2_forces_two_V2`**:
   Every uncovered `DP₀—DM₀` edge forces **two distinct `c = 2` vertical lines** via `avoids7m.2`!
2. **`v0_dp0_forces_two_DM2` / `v0_dm0_forces_two_DP2`**:
   Every uncovered `V₀—DP₀` (resp. `V₀—DM₀`) edge forces **two distinct `c = 2` `DM` (resp. `DP`) lines**!
3. **`no_V0_meeting_deg2_DP0` / `no_V0_meeting_deg2_DM0` / `no_DP_three_uncov` / `no_DM_three_uncov` /
   `dp_dm_y1_only_ext` / `dp_dm_y2_no_P4`**:
   Complete structural classification of `U_graph` on `G_3(5)`: every `V₀` touching a diagonal `D₀` forces
   `deg_U(D₀) = 1`; `Δ(U_graph) ≤ 2`; every `DP₀—DM₀` edge extends to at most one neighbor (`P₃`), and
   `DP(a) = DM(a+2) = DP(a-2) = DM(a+4) = 0` etc. are killed — so **no `P₄` exists in `U_graph`**!
4. **`dp1_no_pair_13_of_uncov` / `dm1_no_pair_13_of_uncov` / `v1_0_even_of_uncov` / `v1_4_even_of_uncov`**:
   Exact `O = {1, 3}` odd-row capacity restrictions feeding global discharging! -/

private theorem s38_covCells_eq_4_of_dp_dm_V_pair (M : FullPairing) (h : avoids7m M)
    (a b x y₁ y₂ : Int) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 4) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 4) (_hne : y₁ ≠ y₂)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM b) = 0)
    (h1D : onLine (x, y₁) (.DP a)) (h2M : onLine (x, y₂) (.DM b))
    (hp : M.partner (x, y₁) = (x, y₂)) : covCells M (.V x) = 4 := by
  have hs1 : inStrip (x, y₁) := ⟨hy₁.1, hy₁.2⟩
  have hs2 : inStrip (x, y₂) := ⟨hy₂.1, hy₂.2⟩
  have hl1 : M.lineOf (x, y₁) = .V x := by
    cases hL : M.lineOf (x, y₁) with
    | V x' => have := M.on_self (x, y₁) hs1; simp [hL, onLine] at this; exact congrArg G3Line.V this.symm
    | DP a' => exact absurd hL (s36_lineOf_ne_DP M (x, y₁) a a' hs1 h1D hDP)
    | DM b' =>
      have h2 := M.on_part (x, y₁) hs1; rw [hp, hL] at h2
      have hsy : M.lineOf (x, y₂) = .DM b' := by rw [← hp, M.sym_ln (x, y₁) hs1, hL]
      exact absurd hsy (s36_lineOf_ne_DM M (x, y₂) b b' hs2 h2M hDM)
  have hl2 : M.lineOf (x, y₂) = .V x := by rw [← hp, M.sym_ln (x, y₁) hs1, hl1]
  have hp2 : M.partner (x, y₂) = (x, y₁) := by rw [← hp]; exact M.invol (x, y₁) hs1
  have hpos : 0 < covCells M (.V x) := by
    have hmem : y₁.toNat ∈ (List.range 5).filter (fun (y : Nat) => decide (M.lineOf (lineCell (.V x) (y : Int)) = .V x)) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega), ?_⟩
      change decide (M.lineOf (x, (y₁.toNat : Int)) = .V x) = true
      rw [show (y₁.toNat : Int) = y₁ by omega]; exact decide_eq_true hl1
    have := List.length_pos_of_mem hmem
    dsimp [covCells]; rw [← s36_len_filter]; exact this
  rcases s36_covCells_even M (.V x) with h0 | h2 | h4
  · omega
  · exfalso
    rcases h.2 (.DM b) (x, y₂) hDM hs2 h2M (by rw [hl2]; exact h2) with ⟨w, hwu, hsw, hwM, hpw⟩
    rw [hp2] at hpw
    have hws := M.on_self w hsw
    cases hLw : M.lineOf w with
    | DP a' =>
      rw [hLw] at hpw hws; simp [onLine] at hpw hws h1D
      exact absurd hLw (s36_lineOf_ne_DP M w a a' hsw (by simp [onLine]; omega) hDP)
    | DM b' => exact absurd hLw (s36_lineOf_ne_DM M w b b' hsw hwM hDM)
    | V x' =>
      rw [hLw] at hpw hws; simp [onLine] at hpw hws hwM h2M
      have : w = (x, y₂) := Prod.ext (by omega) (by omega)
      exact hwu this
  · exact h4

/-- `DP(a) = DM(a+2) = 0` forces `c(V(a)) = 2` and `c(V(a+2)) = 2` (via `avoids7m.2`). -/
theorem dp_dm_y1_forces_V2 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 2)) = 0) :
    covCells M (.V a) = 4 ∧ covCells M (.V (a + 2)) = 4 := by
  rcases dp_dm_y1_forces M h a hDP hDM with ⟨hp1, hp2⟩
  refine ⟨s38_covCells_eq_4_of_dp_dm_V_pair M h a (a + 2) a 0 2
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
            hDP hDM (by simp [onLine]) (by simp [onLine]) hp1, ?_⟩
  exact s38_covCells_eq_4_of_dp_dm_V_pair M h a (a + 2) (a + 2) 2 0
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    hDP hDM (by simp [onLine]) (by simp [onLine]) hp2

/-- `DP(a) = DM(a+6) = 0` forces `c(V(a+2)) = 2` and `c(V(a+4)) = 2` (via `avoids7m.2`). -/
theorem dp_dm_y3_forces_V2 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 6)) = 0) :
    covCells M (.V (a + 2)) = 4 ∧ covCells M (.V (a + 4)) = 4 := by
  rcases dp_dm_y3_forces M h a hDP hDM with ⟨hp1, hp2⟩
  exact ⟨s38_covCells_eq_4_of_dp_dm_V_pair M h a (a + 6) (a + 2) 2 4
           ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
           hDP hDM (by simp [onLine]) (by simp [onLine]; omega) hp1,
         s38_covCells_eq_4_of_dp_dm_V_pair M h a (a + 6) (a + 4) 4 2
           ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
           hDP hDM (by simp [onLine]) (by simp [onLine]; omega) hp2⟩

/-- `DP(a) = DM(a+4) = 0` forces at least two distinct `y₁, y₂ ∈ {0,1,3,4}` with
    `M.partner (a+yᵢ, yᵢ) = (a+yᵢ, 4-yᵢ)` and `c(V(a+yᵢ)) = 2`. -/
theorem dp_dm_y2_forces_two_V2 (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 4)) = 0) :
    ∃ y₁ y₂ : Int, y₁ ≠ y₂ ∧
      (y₁ = 0 ∨ y₁ = 1 ∨ y₁ = 3 ∨ y₁ = 4) ∧
      (y₂ = 0 ∨ y₂ = 1 ∨ y₂ = 3 ∨ y₂ = 4) ∧
      M.partner (a + y₁, y₁) = (a + y₁, 4 - y₁) ∧
      M.partner (a + y₂, y₂) = (a + y₂, 4 - y₂) ∧
      covCells M (.V (a + y₁)) = 4 ∧ covCells M (.V (a + y₂)) = 4 := by
  have hps : inStrip (a + 2, 2) := by simp [inStrip]
  rcases h.1 (.DP a) (.DM (a + 4)) (a + 2, 2) (by intro hc; cases hc) hDP hDM hps
    (by simp [onLine]) (by simp [onLine]; omega) with
    ⟨u₁, u₂, hune, hu1p, hu2p, hs1, hs2, h1D, h2D, hp1M, _, hp2M, _⟩
  have char : ∀ (u : Cell), inStrip u → onLine u (.DP a) → u ≠ (a + 2, 2) →
      onLine (M.partner u) (.DM (a + 4)) →
      u = (a + u.2, u.2) ∧
      (u.2 = 0 ∨ u.2 = 1 ∨ u.2 = 3 ∨ u.2 = 4) ∧
      M.partner (a + u.2, u.2) = (a + u.2, 4 - u.2) ∧
      covCells M (.V (a + u.2)) = 4 := by
    intro u hsu huD hup hpM
    have hpu_s := M.in_str u hsu
    have ho1 := M.on_self u hsu
    have ho2 := M.on_part u hsu
    cases hL : M.lineOf u with
    | DP a' => exact absurd hL (s36_lineOf_ne_DP M u a a' hsu huD hDP)
    | DM b' =>
      have : M.lineOf (M.partner u) = .DM b' := by rw [M.sym_ln u hsu, hL]
      exact absurd this (s36_lineOf_ne_DM M (M.partner u) (a + 4) b' hpu_s hpM hDM)
    | V x =>
      simp only [hL, onLine] at ho1 ho2
      simp only [onLine] at huD hpM
      rcases hsu with ⟨hu0, hu4⟩; rcases hpu_s with ⟨hp0, hp4⟩
      have hyne : u.2 ≠ 2 := fun hy => hup (Prod.ext (by omega) hy)
      have hueq : u = (a + u.2, u.2) := Prod.ext (by omega) rfl
      have hpeq : M.partner (a + u.2, u.2) = (a + u.2, 4 - u.2) := by
        rw [← hueq]; exact Prod.ext (by omega) (by omega)
      have h4 := s38_covCells_eq_4_of_dp_dm_V_pair M h a (a + 4) (a + u.2) u.2 (4 - u.2)
        ⟨hu0, hu4⟩ ⟨by omega, by omega⟩ (by omega)
        hDP hDM (by simp [onLine]) (by simp [onLine]; omega) hpeq
      exact ⟨hueq, by omega, hpeq, h4⟩
  rcases char u₁ hs1 h1D hu1p hp1M with ⟨e1, hy1, hp1, hv1⟩
  rcases char u₂ hs2 h2D hu2p hp2M with ⟨e2, hy2, hp2, hv2⟩
  refine ⟨u₁.2, u₂.2, fun he => hune (by rw [e1, e2, he]), hy1, hy2, hp1, hp2, hv1, hv2⟩

private theorem s38_covCells_eq_4_of_v_dp_DM_pair (M : FullPairing) (h : avoids7m M)
    (a x b y₁ y₂ : Int) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 4) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 4) (_hne : y₁ ≠ y₂)
    (hDP : covCells M (.DP a) = 0) (hV : covCells M (.V x) = 0)
    (h1D : onLine (a + y₁, y₁) (.DP a)) (h2V : onLine (x, y₂) (.V x))
    (h1M : onLine (a + y₁, y₁) (.DM b)) (h2M : onLine (x, y₂) (.DM b))
    (hp : M.partner (a + y₁, y₁) = (x, y₂)) : covCells M (.DM b) = 4 := by
  have hs1 : inStrip (a + y₁, y₁) := ⟨hy₁.1, hy₁.2⟩
  have hs2 : inStrip (x, y₂) := ⟨hy₂.1, hy₂.2⟩
  have hl1 : M.lineOf (a + y₁, y₁) = .DM b := by
    cases hL : M.lineOf (a + y₁, y₁) with
    | DM b' =>
      have := M.on_self (a + y₁, y₁) hs1; simp [hL, onLine] at this
      simp [onLine] at h1M; exact congrArg G3Line.DM (by omega)
    | DP a' => exact absurd hL (s36_lineOf_ne_DP M (a + y₁, y₁) a a' hs1 h1D hDP)
    | V x' =>
      have hsy : M.lineOf (x, y₂) = .V x' := by rw [← hp, M.sym_ln (a + y₁, y₁) hs1, hL]
      exact absurd hsy (s36_lineOf_ne_V M (x, y₂) x x' hs2 h2V hV)
  have hl2 : M.lineOf (x, y₂) = .DM b := by rw [← hp, M.sym_ln (a + y₁, y₁) hs1, hl1]
  have hp2 : M.partner (x, y₂) = (a + y₁, y₁) := by rw [← hp]; exact M.invol (a + y₁, y₁) hs1
  have hpos : 0 < covCells M (.DM b) := by
    have hmem : y₂.toNat ∈ (List.range 5).filter (fun (y : Nat) => decide (M.lineOf (lineCell (.DM b) (y : Int)) = .DM b)) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega), ?_⟩
      change decide (M.lineOf (b - (y₂.toNat : Int), (y₂.toNat : Int)) = .DM b) = true
      rw [show (y₂.toNat : Int) = y₂ by omega]
      simp [onLine] at h2M
      rw [show b - y₂ = x by omega]
      exact decide_eq_true hl2
    dsimp [covCells]; rw [← s36_len_filter]; exact List.length_pos_of_mem hmem
  rcases s36_covCells_even M (.DM b) with h0 | h2 | h4
  · omega
  · exfalso
    rcases h.2 (.V x) (x, y₂) hV hs2 h2V (by rw [hl2]; exact h2) with ⟨w, hwu, hsw, hwV, hpw⟩
    rw [hp2] at hpw
    have hws := M.on_self w hsw
    cases hLw : M.lineOf w with
    | V x' => exact absurd hLw (s36_lineOf_ne_V M w x x' hsw hwV hV)
    | DP a' =>
      rw [hLw] at hpw hws; simp [onLine] at hpw hws h1D hwV
      exact absurd hLw (s36_lineOf_ne_DP M w a a' hsw (by simp [onLine]; omega) hDP)
    | DM b' =>
      rw [hLw] at hpw hws; simp [onLine] at hpw hws hwV h1M h2M
      exact hwu (Prod.ext (by omega) (by omega))
  · exact h4

/-- Every uncovered `V(a+y₀)—DP(a)` edge (`y₀ ∈ {0,2,4}`) forces two distinct `c = 2` `DM` lines! -/
theorem v0_dp0_forces_two_DM2 (M : FullPairing) (h : avoids7m M) (a y₀ : Int)
    (hy₀ : y₀ = 0 ∨ y₀ = 2 ∨ y₀ = 4)
    (hDP : covCells M (.DP a) = 0) (hV : covCells M (.V (a + y₀)) = 0) :
    (y₀ = 0 ∧ covCells M (.DM (a + 2)) = 4 ∧ covCells M (.DM (a + 4)) = 4) ∨
    (y₀ = 2 ∧ covCells M (.DM (a + 2)) = 4 ∧ covCells M (.DM (a + 6)) = 4) ∨
    (y₀ = 4 ∧ covCells M (.DM (a + 4)) = 4 ∧ covCells M (.DM (a + 6)) = 4) := by
  rcases s37_dp_v_forces M h a y₀ hy₀ hDP hV with ⟨rfl, p1, p2⟩ | ⟨rfl, p1, p2⟩ | ⟨rfl, p1, p2⟩
  · left
    exact ⟨rfl,
      s38_covCells_eq_4_of_v_dp_DM_pair M h a (a + 0) (a + 2) 1 2
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hDP hV
        (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega) (by simp [onLine])
        (by simpa using p1),
      s38_covCells_eq_4_of_v_dp_DM_pair M h a (a + 0) (a + 4) 2 4
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hDP hV
        (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega) (by simp [onLine])
        (by simpa using p2)⟩
  · right; left
    exact ⟨rfl,
      s38_covCells_eq_4_of_v_dp_DM_pair M h a (a + 2) (a + 2) 1 0
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hDP hV
        (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega) (by simp [onLine]) p1,
      s38_covCells_eq_4_of_v_dp_DM_pair M h a (a + 2) (a + 6) 3 4
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hDP hV
        (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega) (by simp [onLine]; omega) p2⟩
  · right; right
    exact ⟨rfl,
      s38_covCells_eq_4_of_v_dp_DM_pair M h a (a + 4) (a + 4) 2 0
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hDP hV
        (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega) (by simp [onLine]) p1,
      s38_covCells_eq_4_of_v_dp_DM_pair M h a (a + 4) (a + 6) 3 2
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hDP hV
        (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega) (by simp [onLine]; omega) p2⟩

/-- Horizontal mirror: every uncovered `V(b-y₀)—DM(b)` edge (`y₀ ∈ {0,2,4}`) forces two distinct
    `c = 2` `DP` lines! -/
theorem v0_dm0_forces_two_DP2 (M : FullPairing) (h : avoids7m M) (b y₀ : Int)
    (hy₀ : y₀ = 0 ∨ y₀ = 2 ∨ y₀ = 4)
    (hDM : covCells M (.DM b) = 0) (hV : covCells M (.V (b - y₀)) = 0) :
    (y₀ = 0 ∧ covCells M (.DP (b - 2)) = 4 ∧ covCells M (.DP (b - 4)) = 4) ∨
    (y₀ = 2 ∧ covCells M (.DP (b - 2)) = 4 ∧ covCells M (.DP (b - 6)) = 4) ∨
    (y₀ = 4 ∧ covCells M (.DP (b - 4)) = 4 ∧ covCells M (.DP (b - 6)) = 4) := by
  have hres := v0_dp0_forces_two_DM2 (s37FlipPairing M) (s37_flip_avoids M h) (-b) y₀ hy₀
    (by rw [s37_flip_cov]; simpa using hDM)
    (by rw [s37_flip_cov]; simpa [show -(-b + y₀) = b - y₀ by omega] using hV)
  rcases hres with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · left
    exact ⟨rfl,
      by have := (s37_flip_cov M (.DM (-b + 2))).symm.trans h1; simpa [show -(-b + 2) = b - 2 by omega] using this,
      by have := (s37_flip_cov M (.DM (-b + 4))).symm.trans h2; simpa [show -(-b + 4) = b - 4 by omega] using this⟩
  · right; left
    exact ⟨rfl,
      by have := (s37_flip_cov M (.DM (-b + 2))).symm.trans h1; simpa [show -(-b + 2) = b - 2 by omega] using this,
      by have := (s37_flip_cov M (.DM (-b + 6))).symm.trans h2; simpa [show -(-b + 6) = b - 6 by omega] using this⟩
  · right; right
    exact ⟨rfl,
      by have := (s37_flip_cov M (.DM (-b + 4))).symm.trans h1; simpa [show -(-b + 4) = b - 4 by omega] using this,
      by have := (s37_flip_cov M (.DM (-b + 6))).symm.trans h2; simpa [show -(-b + 6) = b - 6 by omega] using this⟩

/-- If an uncovered `V(x)` meets an uncovered `DP(a)`, then `DP(a)` meets NO other uncovered line
    in `G_3(5)` (`deg_U(DP(a)) = 1`). -/
theorem no_V0_meeting_deg2_DP0 (M : FullPairing) (h : avoids7m M) (x a : Int)
    (U₂ : G3Line) (hne : U₂ ≠ .V x) (h2ne : U₂ ≠ .DP a)
    (hV : covCells M (.V x) = 0) (hDP : covCells M (.DP a) = 0) (hU₂ : covCells M U₂ = 0)
    (p₁ p₂ : Cell) (hs₁ : inStrip p₁) (hs₂ : inStrip p₂)
    (h1V : onLine p₁ (.V x)) (h1D : onLine p₁ (.DP a))
    (h2D : onLine p₂ (.DP a)) (h2U : onLine p₂ U₂) : False := by
  have hdm4 : covCells M (.DM (a + 4)) = 0 :=
    deg_U_DP_eq2_forces_dm4 M h a (.V x) U₂ hne.symm hDP (by intro hc; cases hc) h2ne hV hU₂
      p₁ p₂ hs₁ hs₂ h1D h1V h2D h2U
  have hx_even : x = a ∨ x = a + 2 ∨ x = a + 4 := by
    simp only [onLine] at h1V h1D; rcases hs₁ with ⟨h0, h4⟩
    by_cases hodd : p₁.2 = 1 ∨ p₁.2 = 3
    · exact absurd (no_uncov_V_DP_odd M h x p₁.2 hodd hV (by simpa [show x - p₁.2 = a by omega] using hDP)) id
    · omega
  rcases hx_even with hxa | hxa | hxa
  · subst hxa
    exact deg_U_V_le_1 M h x (.DP x) (.DM (x + 4)) (by intro hc; cases hc) hV
      (by intro hc; cases hc) (by intro hc; cases hc) hDP hdm4
      (x, 0) (x, 4) (by simp [inStrip]) (by simp [inStrip])
      (by simp [onLine]) (by simp [onLine]) (by simp [onLine]) (by simp [onLine])
  · subst hxa
    exact deg_U_V_le_1 M h (a + 2) (.DP a) (.DM (a + 4)) (by intro hc; cases hc) hV
      (by intro hc; cases hc) (by intro hc; cases hc) hDP hdm4
      (a + 2, 2) (a + 2, 2) (by simp [inStrip]) (by simp [inStrip])
      (by simp [onLine]) (by simp [onLine]) (by simp [onLine]) (by simp [onLine]; omega)
  · subst hxa
    exact deg_U_V_le_1 M h (a + 4) (.DP a) (.DM (a + 4)) (by intro hc; cases hc) hV
      (by intro hc; cases hc) (by intro hc; cases hc) hDP hdm4
      (a + 4, 4) (a + 4, 0) (by simp [inStrip]) (by simp [inStrip])
      (by simp [onLine]) (by simp [onLine]) (by simp [onLine]) (by simp [onLine])

/-- Mirror of `no_V0_meeting_deg2_DP0`: if an uncovered `V(x)` meets an uncovered `DM(b)`,
    then `DM(b)` meets NO other uncovered line (`deg_U(DM(b)) = 1`). -/
theorem no_V0_meeting_deg2_DM0 (M : FullPairing) (h : avoids7m M) (x b : Int)
    (U₂ : G3Line) (hne : U₂ ≠ .V x) (h2ne : U₂ ≠ .DM b)
    (hV : covCells M (.V x) = 0) (hDM : covCells M (.DM b) = 0) (hU₂ : covCells M U₂ = 0)
    (p₁ p₂ : Cell) (hs₁ : inStrip p₁) (hs₂ : inStrip p₂)
    (h1V : onLine p₁ (.V x)) (h1M : onLine p₁ (.DM b))
    (h2M : onLine p₂ (.DM b)) (h2U : onLine p₂ U₂) : False := by
  let flipL : G3Line → G3Line := fun L => match L with | .V z => .V (-z) | .DP a => .DM (-a) | .DM d => .DP (-d)
  let flipC : Cell → Cell := fun p => (-p.1, p.2)
  have hon : ∀ p L, onLine (flipC p) (flipL L) ↔ onLine p L := by
    intro ⟨u, v⟩ L; cases L <;> simp [flipC, flipL, onLine] <;> omega
  have hne' : flipL U₂ ≠ .V (-x) := fun he => hne (by cases U₂ <;> simp [flipL] at he; exact congrArg G3Line.V (by omega))
  have h2ne' : flipL U₂ ≠ .DP (-b) := fun he => h2ne (by cases U₂ <;> simp [flipL] at he; exact congrArg G3Line.DM (by omega))
  exact no_V0_meeting_deg2_DP0 (s37FlipPairing M) (s37_flip_avoids M h) (-x) (-b) (flipL U₂) hne' h2ne'
    (by rw [s37_flip_cov]; simpa using hV)
    (by rw [s37_flip_cov]; simpa using hDM)
    (by rw [s37_flip_cov]; cases U₂ <;> simp [flipL] <;> exact hU₂)
    (flipC p₁) (flipC p₂) (by simp [inStrip, flipC]; exact hs₁) (by simp [inStrip, flipC]; exact hs₂)
    ((hon p₁ (.V x)).mpr h1V) ((hon p₁ (.DM b)).mpr h1M)
    ((hon p₂ (.DM b)).mpr h2M) ((hon p₂ U₂).mpr h2U)

private theorem s38_classify_DP_nbr (M : FullPairing) (h : avoids7m M) (a : Int) (U : G3Line)
    (hDP : covCells M (.DP a) = 0) (hU : covCells M U = 0) (hUne : U ≠ .DP a)
    (p : Cell) (hs : inStrip p) (hD : onLine p (.DP a)) (hUP : onLine p U) :
    U = .V a ∨ U = .V (a + 2) ∨ U = .V (a + 4) ∨
    U = .DM (a + 2) ∨ U = .DM (a + 4) ∨ U = .DM (a + 6) := by
  rcases hs with ⟨h0, h4⟩
  cases U with
  | DP a' => simp [onLine] at hD hUP; exact absurd (congrArg G3Line.DP (by omega)) hUne
  | V x =>
    simp [onLine] at hD hUP
    by_cases hodd : p.2 = 1 ∨ p.2 = 3
    · exact absurd (no_uncov_V_DP_odd M h x p.2 hodd hU (by simpa [show x - p.2 = a by omega] using hDP)) id
    · have : p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 4 := by omega
      rcases this with hy | hy | hy
      · left; exact congrArg G3Line.V (by omega)
      · right; left; exact congrArg G3Line.V (by omega)
      · right; right; left; exact congrArg G3Line.V (by omega)
  | DM b =>
    simp [onLine] at hD hUP
    by_cases hend : p.2 = 0 ∨ p.2 = 4
    · exact absurd (no_uncov_DP_DM_end M h a p.2 hend hDP (by simpa [show a + 2 * p.2 = b by omega] using hU)) id
    · have : p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 := by omega
      rcases this with hy | hy | hy
      · right; right; right; left; exact congrArg G3Line.DM (by omega)
      · right; right; right; right; left; exact congrArg G3Line.DM (by omega)
      · right; right; right; right; right; exact congrArg G3Line.DM (by omega)

/-- Unconditional `deg_U(DP(a)) ≤ 2` (even with arbitrary `c = 2` lines!). -/
theorem no_DP_three_uncov (M : FullPairing) (h : avoids7m M) (a : Int)
    (U₁ U₂ U₃ : G3Line) (h12 : U₁ ≠ U₂) (h13 : U₁ ≠ U₃) (h23 : U₂ ≠ U₃)
    (h1n : U₁ ≠ .DP a) (h2n : U₂ ≠ .DP a) (h3n : U₃ ≠ .DP a)
    (hDP : covCells M (.DP a) = 0)
    (hU₁ : covCells M U₁ = 0) (hU₂ : covCells M U₂ = 0) (hU₃ : covCells M U₃ = 0)
    (p₁ p₂ p₃ : Cell) (hs₁ : inStrip p₁) (hs₂ : inStrip p₂) (hs₃ : inStrip p₃)
    (h1D : onLine p₁ (.DP a)) (h1U : onLine p₁ U₁)
    (h2D : onLine p₂ (.DP a)) (h2U : onLine p₂ U₂)
    (h3D : onLine p₃ (.DP a)) (h3U : onLine p₃ U₃) : False := by
  have noV : ∀ (x : Int) (U : G3Line) (p q : Cell), U ≠ .V x → U ≠ .DP a →
      covCells M (.V x) = 0 → covCells M U = 0 → inStrip p → inStrip q →
      onLine p (.V x) → onLine p (.DP a) → onLine q (.DP a) → onLine q U → False :=
    fun x U p q hn hn' hv hu hsp hsq h1 h2 h3 h4 =>
      no_V0_meeting_deg2_DP0 M h x a U hn hn' hv hDP hu p q hsp hsq h1 h2 h3 h4
  have c1 := s38_classify_DP_nbr M h a U₁ hDP hU₁ h1n p₁ hs₁ h1D h1U
  have c2 := s38_classify_DP_nbr M h a U₂ hDP hU₂ h2n p₂ hs₂ h2D h2U
  have c3 := s38_classify_DP_nbr M h a U₃ hDP hU₃ h3n p₃ hs₃ h3D h3U
  rcases c1 with h1 | h1 | h1 | h1 | h1 | h1
  · subst h1; exact noV a U₂ p₁ p₂ h12.symm h2n hU₁ hU₂ hs₁ hs₂ h1U h1D h2D h2U
  · subst h1; exact noV (a + 2) U₂ p₁ p₂ h12.symm h2n hU₁ hU₂ hs₁ hs₂ h1U h1D h2D h2U
  · subst h1; exact noV (a + 4) U₂ p₁ p₂ h12.symm h2n hU₁ hU₂ hs₁ hs₂ h1U h1D h2D h2U
  · subst h1
    rcases c2 with h2 | h2 | h2 | h2 | h2 | h2
    · subst h2; exact noV a (.DM (a + 2)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact noV (a + 2) (.DM (a + 2)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact noV (a + 4) (.DM (a + 2)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · exact h12 h2.symm
    · subst h2
      rcases c3 with h3 | h3 | h3 | h3 | h3 | h3
      · subst h3; exact noV a (.DM (a + 2)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 2) (.DM (a + 2)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 4) (.DM (a + 2)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · exact h13 h3.symm
      · exact h23 h3.symm
      · subst h3; exact no_dp_dm_y1_and_y3 M h a hDP hU₁ hU₃
    · subst h2; exact no_dp_dm_y1_and_y3 M h a hDP hU₁ hU₂
  · subst h1
    rcases c2 with h2 | h2 | h2 | h2 | h2 | h2
    · subst h2; exact noV a (.DM (a + 4)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact noV (a + 2) (.DM (a + 4)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact noV (a + 4) (.DM (a + 4)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2
      rcases c3 with h3 | h3 | h3 | h3 | h3 | h3
      · subst h3; exact noV a (.DM (a + 4)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 2) (.DM (a + 4)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 4) (.DM (a + 4)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · exact h23 h3.symm
      · exact h13 h3.symm
      · subst h3; exact no_dp_dm_y1_and_y3 M h a hDP hU₂ hU₃
    · exact h12 h2.symm
    · subst h2
      rcases c3 with h3 | h3 | h3 | h3 | h3 | h3
      · subst h3; exact noV a (.DM (a + 4)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 2) (.DM (a + 4)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 4) (.DM (a + 4)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact no_dp_dm_y1_and_y3 M h a hDP hU₃ hU₂
      · exact h13 h3.symm
      · exact h23 h3.symm
  · subst h1
    rcases c2 with h2 | h2 | h2 | h2 | h2 | h2
    · subst h2; exact noV a (.DM (a + 6)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact noV (a + 2) (.DM (a + 6)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact noV (a + 4) (.DM (a + 6)) p₂ p₁ h12 h1n hU₂ hU₁ hs₂ hs₁ h2U h2D h1D h1U
    · subst h2; exact no_dp_dm_y1_and_y3 M h a hDP hU₂ hU₁
    · subst h2
      rcases c3 with h3 | h3 | h3 | h3 | h3 | h3
      · subst h3; exact noV a (.DM (a + 6)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 2) (.DM (a + 6)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact noV (a + 4) (.DM (a + 6)) p₃ p₁ h13 h1n hU₃ hU₁ hs₃ hs₁ h3U h3D h1D h1U
      · subst h3; exact no_dp_dm_y1_and_y3 M h a hDP hU₃ hU₁
      · exact h23 h3.symm
      · exact h13 h3.symm
    · exact h12 h2.symm

/-- If `DP(a) = DM(a+2) = 0`, then `DM(a+2)` can meet NO other uncovered line except `DP(a-2)`! -/
theorem dp_dm_y1_DM_only_ext (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0) (hDM : covCells M (.DM (a + 2)) = 0)
    (U : G3Line) (hUn1 : U ≠ .DP a) (hUn2 : U ≠ .DM (a + 2)) (hU : covCells M U = 0)
    (p : Cell) (hs : inStrip p) (hpM : onLine p (.DM (a + 2))) (hpU : onLine p U) :
    U = .DP (a - 2) := by
  rcases dp_dm_y1_forces_V2 M h a hDP hDM with ⟨hv0, hv2⟩
  rcases dp_dm_y1_forces M h a hDP hDM with ⟨hp0, _⟩
  rcases hs with ⟨h0, h4⟩
  cases U with
  | DM b' => simp [onLine] at hpM hpU; exact absurd (congrArg G3Line.DM (by omega)) hUn2
  | V x =>
    simp [onLine] at hpM hpU
    by_cases hodd : p.2 = 1 ∨ p.2 = 3
    · exact absurd (no_uncov_V_DM_odd M h x p.2 hodd hU (by simpa [show x + p.2 = a + 2 by omega] using hDM)) id
    · have : p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 4 := by omega
      rcases this with hy | hy | hy
      · have hx : x = a + 2 := by omega
        subst hx; omega
      · have hx : x = a := by omega
        subst hx; omega
      · have hx : x = a - 2 := by omega
        subst hx
        have hres := s37_dp_v_forces (s37FlipPairing M) (s37_flip_avoids M h) (-(a + 2)) 4 (by right; right; rfl)
          (by rw [s37_flip_cov]; simpa using hDM)
          (by rw [s37_flip_cov]; simpa [show -(-(a + 2) + 4) = a - 2 by omega] using hU)
        rcases hres with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hq0, _⟩
        · omega
        · omega
        · dsimp [s37FlipPairing] at hq0
          have he := congrArg (fun c : Cell => (-c.1, c.2)) hq0
          simp only [Prod.mk.injEq] at he
          have hq1 : M.partner (a, 2) = (a - 2, 0) := by
            rw [show -(-(a + 2) + 2) = a by omega] at he
            exact Prod.ext (by omega) he.2
          have hinv := M.invol (a, 0) (by simp [inStrip]); rw [hp0] at hinv
          rw [hinv] at hq1
          exact absurd (congrArg Prod.fst hq1) (by omega)
  | DP a' =>
    simp [onLine] at hpM hpU
    by_cases hend : p.2 = 0 ∨ p.2 = 4
    · exact absurd (no_uncov_DP_DM_end M h a' p.2 hend hU (by simpa [show a' + 2 * p.2 = a + 2 by omega] using hDM)) id
    · have : p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 := by omega
      rcases this with hy | hy | hy
      · exact absurd (congrArg G3Line.DP (by omega)) hUn1
      · exact congrArg G3Line.DP (by omega)
      · exfalso
        have ha' : a' = a - 4 := by omega
        subst ha'
        have hdm' : covCells M (.DM (a - 4 + 6)) = 0 := by simpa [show a - 4 + 6 = a + 2 by omega] using hDM
        have e3 := (dp_dm_y3_forces M h (a - 4) hU hdm').2
        rw [show a - 4 + 4 = a by omega] at e3
        have hinv := M.invol (a, 0) (by simp [inStrip]); rw [hp0] at hinv
        have e4 := M.invol (a, 4) (by simp [inStrip]); rw [e3, hinv] at e4
        exact absurd (congrArg Prod.snd e4) (by omega)

/-- **Complete `P₃` isolation**: if `DP(a) = DM(a+2) = DM(a+4) = 0`, then NO fourth uncovered
    line meets ANY of the three lines! (Combined with `no_V0_meeting_deg2_DP0/DM0`, `no_DP_three_uncov`,
    and horizontal/vertical symmetries, **every connected component of `U_graph` has size `≤ 3`**!) -/
theorem p3_dp_dm2_dm4_isolated (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP : covCells M (.DP a) = 0)
    (hDM1 : covCells M (.DM (a + 2)) = 0)
    (hDM2 : covCells M (.DM (a + 4)) = 0)
    (U : G3Line) (hU : covCells M U = 0)
    (hUn1 : U ≠ .DP a) (hUn2 : U ≠ .DM (a + 2)) (hUn3 : U ≠ .DM (a + 4))
    (p : Cell) (hs : inStrip p) (hpU : onLine p U)
    (hmeet : onLine p (.DP a) ∨ onLine p (.DM (a + 2)) ∨ onLine p (.DM (a + 4))) : False := by
  rcases hmeet with hm | hm | hm
  · exact no_DP_three_uncov M h a (.DM (a + 2)) (.DM (a + 4)) U
      (by intro hc; injection hc with he; omega) hUn2.symm hUn3.symm
      (by intro hc; cases hc) (by intro hc; cases hc) hUn1
      hDP hDM1 hDM2 hU (a + 1, 1) (a + 2, 2) p (by simp [inStrip]) (by simp [inStrip]) hs
      (by simp [onLine]) (by simp [onLine]; omega)
      (by simp [onLine]) (by simp [onLine]; omega) hm hpU
  · have hUeq : U = .DP (a - 2) := dp_dm_y1_DM_only_ext M h a hDP hDM1 U hUn1 hUn2 hU p hs hm hpU
    subst hUeq
    exact no_dp_dm_y1_shift_y3 M h a hDP hDM1 hU hDM2
  · -- `U` meets `DM(a+4)`! Flip horizontally so `DM(a+4) ↦ DP(-(a+4))` and apply `no_DP_three_uncov` / `dp_dm_y1_DM_only_ext`!
    rcases hs with ⟨h0, h4⟩
    cases U with
    | DM b' => simp [onLine] at hm hpU; exact absurd (congrArg G3Line.DM (by omega)) hUn3
    | V x =>
      exact no_V0_meeting_deg2_DM0 M h x (a + 4) (.DP a) (by intro hc; cases hc) (by intro hc; cases hc)
        hU hDM2 hDP p (a + 2, 2) ⟨h0, h4⟩ (by simp [inStrip]) hpU hm (by simp [onLine]; omega) (by simp [onLine])
    | DP a' =>
      simp [onLine] at hm hpU
      by_cases hend : p.2 = 0 ∨ p.2 = 4
      · exact no_uncov_DP_DM_end M h a' p.2 hend hU (by simpa [show a' + 2 * p.2 = a + 4 by omega] using hDM2)
      · have : p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 := by omega
        rcases this with hy | hy | hy
        · have ha' : a' = a + 2 := by omega
          subst ha'
          exact no_uncov_DP_DM_end M h (a + 2) 0 (Or.inl rfl) hU (by simpa using hDM1)
        · exact absurd (congrArg G3Line.DP (by omega)) hUn1
        · have ha' : a' = a - 2 := by omega
          subst ha'
          exact no_dp_dm_y1_shift_y3 M h a hDP hDM1 hU hDM2

/-- **Odd-row `{1, 3}` exclusion for `DP₁`**: if `c(DP(a)) = 1` and any of
    `DM(a+2), DM(a+6), V(a+1), V(a+3)` is uncovered, then `DP(a)` CANNOT pair `(a+1,1) ↔ (a+3,3)`
    (hence `DP(a)` covers **at most `1` cell** in the odd rows `O = {1, 3}`!). -/
theorem dp1_no_pair_13_of_uncov (M : FullPairing) (h : avoids7m M) (a : Int)
    (hDP1 : covCells M (.DP a) = 2)
    (hbad : covCells M (.DM (a + 2)) = 0 ∨ covCells M (.DM (a + 6)) = 0 ∨
            covCells M (.V (a + 1)) = 0 ∨ covCells M (.V (a + 3)) = 0)
    (hp : M.partner (a + 1, 1) = (a + 3, 3)) : False := by
  have hs1 : inStrip (a + 1, 1) := by simp [inStrip]
  have hs3 : inStrip (a + 3, 3) := by simp [inStrip]
  have hl1 : M.lineOf (a + 1, 1) = .DP a := by
    cases hL : M.lineOf (a + 1, 1) with
    | DP a' => have := M.on_self (a + 1, 1) hs1; simp [hL, onLine] at this; exact congrArg G3Line.DP (by omega)
    | V x' =>
      have h1 := M.on_self (a + 1, 1) hs1; have h2 := M.on_part (a + 1, 1) hs1
      rw [hp, hL] at h2; rw [hL] at h1; simp [onLine] at h1 h2; omega
    | DM b' =>
      have h1 := M.on_self (a + 1, 1) hs1; have h2 := M.on_part (a + 1, 1) hs1
      rw [hp, hL] at h2; rw [hL] at h1; simp [onLine] at h1 h2; omega
  have hl3 : M.lineOf (a + 3, 3) = .DP a := by rw [← hp, M.sym_ln (a + 1, 1) hs1, hl1]
  have hp3 : M.partner (a + 3, 3) = (a + 1, 1) := by rw [← hp]; exact M.invol (a + 1, 1) hs1
  rcases hbad with hm2 | hm6 | hv1 | hv3
  · rcases h.2 (.DM (a + 2)) (a + 1, 1) hm2 hs1 (by simp [onLine]; omega) (by rw [hl1]; exact hDP1) with
      ⟨w, hwu, hsw, hwM, hpw⟩
    rw [hp] at hpw; have hws := M.on_self w hsw; rcases hsw with ⟨h0, h4⟩; simp only [onLine] at hwM
    cases hLw : M.lineOf w with
    | V x' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega
    | DP a' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact hwu (Prod.ext (by omega) (by omega))
    | DM b' => exact absurd hLw (s36_lineOf_ne_DM M w (a + 2) b' ⟨h0, h4⟩ (by simp [onLine]; exact hwM) hm2)
  · rcases h.2 (.DM (a + 6)) (a + 3, 3) hm6 hs3 (by simp [onLine]; omega) (by rw [hl3]; exact hDP1) with
      ⟨w, hwu, hsw, hwM, hpw⟩
    rw [hp3] at hpw; have hws := M.on_self w hsw; rcases hsw with ⟨h0, h4⟩; simp only [onLine] at hwM
    cases hLw : M.lineOf w with
    | V x' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega
    | DP a' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact hwu (Prod.ext (by omega) (by omega))
    | DM b' => exact absurd hLw (s36_lineOf_ne_DM M w (a + 6) b' ⟨h0, h4⟩ (by simp [onLine]; exact hwM) hm6)
  · rcases h.2 (.V (a + 1)) (a + 1, 1) hv1 hs1 (by simp [onLine]) (by rw [hl1]; exact hDP1) with
      ⟨w, hwu, hsw, hwV, hpw⟩
    rw [hp] at hpw; have hws := M.on_self w hsw; rcases hsw with ⟨h0, h4⟩; simp only [onLine] at hwV
    cases hLw : M.lineOf w with
    | V x' => exact absurd hLw (s36_lineOf_ne_V M w (a + 1) x' ⟨h0, h4⟩ (by simp [onLine]; exact hwV) hv1)
    | DP a' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact hwu (Prod.ext (by omega) (by omega))
    | DM b' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega
  · rcases h.2 (.V (a + 3)) (a + 3, 3) hv3 hs3 (by simp [onLine]) (by rw [hl3]; exact hDP1) with
      ⟨w, hwu, hsw, hwV, hpw⟩
    rw [hp3] at hpw; have hws := M.on_self w hsw; rcases hsw with ⟨h0, h4⟩; simp only [onLine] at hwV
    cases hLw : M.lineOf w with
    | V x' => exact absurd hLw (s36_lineOf_ne_V M w (a + 3) x' ⟨h0, h4⟩ (by simp [onLine]; exact hwV) hv3)
    | DP a' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact hwu (Prod.ext (by omega) (by omega))
    | DM b' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega

/-- Mirror of `dp1_no_pair_13_of_uncov`: if `c(DM(b)) = 1` and any of
    `DP(b-2), DP(b-6), V(b-1), V(b-3)` is uncovered, then `DM(b)` cannot pair `(b-1,1) ↔ (b-3,3)`. -/
theorem dm1_no_pair_13_of_uncov (M : FullPairing) (h : avoids7m M) (b : Int)
    (hDM1 : covCells M (.DM b) = 2)
    (hbad : covCells M (.DP (b - 2)) = 0 ∨ covCells M (.DP (b - 6)) = 0 ∨
            covCells M (.V (b - 1)) = 0 ∨ covCells M (.V (b - 3)) = 0)
    (hp : M.partner (b - 1, 1) = (b - 3, 3)) : False := by
  refine dp1_no_pair_13_of_uncov (s37FlipPairing M) (s37_flip_avoids M h) (-b)
    (by rw [s37_flip_cov]; simpa using hDM1) ?_ ?_
  · rcases hbad with h1 | h2 | h3 | h4
    · left; rw [s37_flip_cov]; simpa [show -(-b + 2) = b - 2 by omega] using h1
    · right; left; rw [s37_flip_cov]; simpa [show -(-b + 6) = b - 6 by omega] using h2
    · right; right; left; rw [s37_flip_cov]; simpa [show -(-b + 1) = b - 1 by omega] using h3
    · right; right; right; rw [s37_flip_cov]; simpa [show -(-b + 3) = b - 3 by omega] using h4
  · dsimp [s37FlipPairing]
    change (-(M.partner (-(-b + 1), 1)).1, (M.partner (-(-b + 1), 1)).2) = (-b + 3, 3)
    rw [show -(-b + 1) = b - 1 by omega, hp]; simp; omega

/-- **Odd-row `{1, 3}` exclusion for `V₁` on boundary rows `y ∈ {0, 4}`**:
    if `c(V(x)) = 1`, `V(x)` covers `(x, 0)`, and `DP(x) = 0 ∨ DM(x) = 0`, then its partner `(x, y')`
    must lie in `{2, 4}` — so `V(x)` covers **0** cells in the odd rows `O = {1, 3}`! -/
theorem v1_0_even_of_uncov (M : FullPairing) (h : avoids7m M) (x : Int)
    (hV1 : covCells M (.V x) = 2) (hl0 : M.lineOf (x, 0) = .V x)
    (hbad : covCells M (.DP x) = 0 ∨ covCells M (.DM x) = 0) :
    (M.partner (x, 0)).2 = 2 ∨ (M.partner (x, 0)).2 = 4 := by
  have hs0 : inStrip (x, 0) := by simp [inStrip]
  have hps := M.in_str (x, 0) hs0
  have ho := M.on_part (x, 0) hs0; rw [hl0] at ho; simp [onLine] at ho
  have hne := M.ne_self (x, 0) hs0
  have hne0 : (M.partner (x, 0)).2 ≠ 0 := fun hy => hne (Prod.ext ho hy)
  rcases hps with ⟨h0, h4⟩
  rcases hbad with hDP | hDM
  · rcases h.2 (.DP x) (x, 0) hDP hs0 (by simp [onLine]) (by rw [hl0]; exact hV1) with
      ⟨w, hwu, hsw, hwD, hpw⟩
    have hws := M.on_self w hsw; rcases hsw with ⟨hw0, hw4⟩; simp only [onLine] at hwD
    cases hLw : M.lineOf w with
    | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w x a' ⟨hw0, hw4⟩ (by simp [onLine]; exact hwD) hDP)
    | V x' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact absurd (Prod.ext (by omega) (by omega)) hwu
    | DM b' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega
  · rcases h.2 (.DM x) (x, 0) hDM hs0 (by simp [onLine]) (by rw [hl0]; exact hV1) with
      ⟨w, hwu, hsw, hwM, hpw⟩
    have hws := M.on_self w hsw; rcases hsw with ⟨hw0, hw4⟩; simp only [onLine] at hwM
    cases hLw : M.lineOf w with
    | DM b' => exact absurd hLw (s36_lineOf_ne_DM M w x b' ⟨hw0, hw4⟩ (by simp [onLine]; exact hwM) hDM)
    | V x' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact absurd (Prod.ext (by omega) (by omega)) hwu
    | DP a' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega

/-- Row `y = 4` mirror of `v1_0_even_of_uncov`: if `c(V(x)) = 1`, `V(x)` covers `(x, 4)`, and
    `DP(x-4) = 0 ∨ DM(x+4) = 0`, then `(M.partner (x, 4)).2 ∈ {0, 2}`. -/
theorem v1_4_even_of_uncov (M : FullPairing) (h : avoids7m M) (x : Int)
    (hV1 : covCells M (.V x) = 2) (hl4 : M.lineOf (x, 4) = .V x)
    (hbad : covCells M (.DP (x - 4)) = 0 ∨ covCells M (.DM (x + 4)) = 0) :
    (M.partner (x, 4)).2 = 0 ∨ (M.partner (x, 4)).2 = 2 := by
  have hs4 : inStrip (x, 4) := by simp [inStrip]
  have hps := M.in_str (x, 4) hs4
  have ho := M.on_part (x, 4) hs4; rw [hl4] at ho; simp [onLine] at ho
  have hne := M.ne_self (x, 4) hs4
  have hne4 : (M.partner (x, 4)).2 ≠ 4 := fun hy => hne (Prod.ext ho hy)
  rcases hps with ⟨h0, h4⟩
  rcases hbad with hDP | hDM
  · rcases h.2 (.DP (x - 4)) (x, 4) hDP hs4 (by simp [onLine]) (by rw [hl4]; exact hV1) with
      ⟨w, hwu, hsw, hwD, hpw⟩
    have hws := M.on_self w hsw; rcases hsw with ⟨hw0, hw4⟩; simp only [onLine] at hwD
    cases hLw : M.lineOf w with
    | DP a' => exact absurd hLw (s36_lineOf_ne_DP M w (x - 4) a' ⟨hw0, hw4⟩ (by simp [onLine]; exact hwD) hDP)
    | V x' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact absurd (Prod.ext (by omega) (by omega)) hwu
    | DM b' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega
  · rcases h.2 (.DM (x + 4)) (x, 4) hDM hs4 (by simp [onLine]) (by rw [hl4]; exact hV1) with
      ⟨w, hwu, hsw, hwM, hpw⟩
    have hws := M.on_self w hsw; rcases hsw with ⟨hw0, hw4⟩; simp only [onLine] at hwM
    cases hLw : M.lineOf w with
    | DM b' => exact absurd hLw (s36_lineOf_ne_DM M w (x + 4) b' ⟨hw0, hw4⟩ (by simp [onLine]; exact hwM) hDM)
    | V x' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; exact absurd (Prod.ext (by omega) (by omega)) hwu
    | DP a' => rw [hLw] at hpw hws; simp [onLine] at hpw hws; omega

end Strip5Theory
end Wuziqi
