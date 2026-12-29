import Wuziqi.Spec

/-!
# Wuziqi.Transplant — Certificate Transplantation Theorem

Formalizes the empirical discovery from `A1 + H8`:
Suppose Player 1 (Black) has a winning strategy from some center cell `p_c`
on an empty `n × n` board. If we place an opponent (Black) stone at a far-away
corner/edge cell `p₀ ≠ p_c` and swap colors, White gets a forced win `WhiteWin n p₀`
as long as the winning strategy:
1. Never tries to place on `p₀`, AND
2. Never allows the opponent to complete any 5-cell window containing `p₀`.

We also prove the sharp geometric fact: on `15 × 15`, ONLY **3** five-cell windows
contain the corner `A1 = (0, 0)`!
-/

namespace Wuziqi

/-- `WinsAvoiding p₀ target b turn` means `target` has a winning strategy from `(b, turn)`
    that never plays on `p₀` and ensures `target.opp` never completes any 5-cell window
    containing `p₀` (even with `p₀` given to `target.opp` for free!). -/
inductive WinsAvoiding {n : Nat} (p₀ : Pos n) (target : Player) : Board n → Player → Prop where
  | now {b turn} :
      WonBy b target →
      ¬ WonBy (b.set p₀ target.opp) target.opp →
      WinsAvoiding p₀ target b turn
  | step_target {b} (m : Pos n) :
      m ≠ p₀ →
      ¬ WonBy (b.set p₀ target.opp) target.opp →
      b m = none →
      WinsAvoiding p₀ target (b.set m target) target.opp →
      WinsAvoiding p₀ target b target
  | step_opp {b} :
      ¬ WonBy b target →
      ¬ WonBy (b.set p₀ target.opp) target.opp →
      (∃ m, m ≠ p₀ ∧ b m = none) →
      (∀ m, m ≠ p₀ → b m = none → WinsAvoiding p₀ target (b.set m target.opp) target) →
      WinsAvoiding p₀ target b target.opp

/-- Core Transplantation Theorem (general form):
    Any winning strategy that avoids `p₀` and keeps `p₀`-windows uncompleted
    remains a valid winning strategy even after granting `p₀` to `target.opp`. -/
theorem wins_of_winsAvoiding {n : Nat} {p₀ : Pos n} {b : Board n} {turn target : Player}
    (hb : b p₀ = none)
    (hw : WinsAvoiding p₀ target b turn) :
    Wins target (b.set p₀ target.opp) turn := by
  induction hw with
  | now hwin hno =>
    refine Wins.now ?_ hno
    exact WonBy.mono (fun q hq => by
      by_cases hqp : q = p₀
      · subst hqp; rw [hb] at hq; cases hq
      · rw [Board.set_ne _ _ hqp, hq]) hwin
  | @step_target b' m hmp hno hm _ ih =>
    have hbm : (b'.set p₀ target.opp) m = none := by
      rw [Board.set_ne _ _ hmp, hm]
    have hsub_none : (b'.set m target) p₀ = none := by
      rw [Board.set_ne _ _ (Ne.symm hmp), hb]
    have hsub := ih hsub_none
    rw [Board.set_comm b' hmp target target.opp] at hsub
    exact Wins.step_target m hno hbm hsub
  | @step_opp b' hnt hno hex _ ih =>
    rcases hex with ⟨m₀, hm₀p, hm₀⟩
    have hnt' : ¬ WonBy (b'.set p₀ target.opp) target := by
      intro hwin
      apply hnt
      exact WonBy.mono (fun q hq => by
        by_cases hqp : q = p₀
        · subst hqp; simp [Player.opp_ne target] at hq
        · rwa [Board.set_ne _ _ hqp] at hq) hwin
    refine Wins.step_opp hnt' hno ⟨m₀, by rw [Board.set_ne _ _ hm₀p, hm₀]⟩ fun m hm => ?_
    have hmp : m ≠ p₀ := fun h => by subst h; simp at hm
    have hmm : b' m = none := by rwa [Board.set_ne _ _ hmp] at hm
    have hsub_none : (b'.set m target.opp) p₀ = none := by
      rw [Board.set_ne _ _ (Ne.symm hmp), hb]
    have hsub := ih m hmp hmm hsub_none
    rw [Board.set_comm b' hmp target.opp target.opp] at hsub
    exact hsub

/-- Corner Transplantation Corollary:
    If Black wins from `(p_c = B, white to move)` while avoiding `p₀` and preventing
    White from completing any window through `p₀`, then White wins from `(p₀ = B, white to move)`
    by playing `p_c` and executing the color-swapped strategy! -/
theorem transplant_white_win {n : Nat} {p₀ p_c : Pos n}
    (hne : p₀ ≠ p_c)
    (hw : WinsAvoiding p₀ .black (Board.empty.set p_c .black) .white) :
    WhiteWin n p₀ := by
  unfold WhiteWin
  have hno_b : ¬ WonBy (Board.empty.set p₀ .black) .black :=
    not_wonBy_single p₀ .black .black
  have hemp_p0 : (Board.empty.set p_c .black) p₀ = none := by
    rw [Board.set_ne _ _ hne, Board.empty]
  have hblack_win : Wins .black ((Board.empty.set p_c .black).set p₀ .white) .white :=
    wins_of_winsAvoiding hemp_p0 hw
  have hwhite_win : Wins .white (((Board.empty.set p_c .black).set p₀ .white).swap) .black := by
    simpa [Player.opp] using wins_swap hblack_win
  rw [Board.swap_set, Board.swap_set, Board.swap_empty] at hwhite_win
  simp only [Player.opp] at hwhite_win
  rw [Board.set_comm _ (Ne.symm hne) .white .black] at hwhite_win
  have hp_c_empty : (Board.empty.set p₀ .black) p_c = none := by
    rw [Board.set_ne _ _ (Ne.symm hne), Board.empty]
  exact Wins.step_target p_c hno_b hp_c_empty hwhite_win

/-- Enumerate all 5-cell windows containing position `p`. -/
def windowsThrough {n : Nat} (p : Pos n) : List (Line5 n) :=
  (Line5.allWindows n).filter fun w =>
    (List.finRange 5).any fun k => w.cell k == p

/-- Exact geometric classification for corner `A1 = (0, 0)` on any board `n ≥ 5`:
    ONLY 3 five-cell windows in the entire board contain `(0, 0)`:
    horizontal `(0,0,.h)`, vertical `(0,0,.v)`, and main diagonal `(0,0,.d1)`. -/
theorem contains_A1_iff {n : Nat} (hn : 4 < n) (w : Line5 n) :
    w.Contains (⟨0, by omega⟩, ⟨0, by omega⟩) ↔
    (w.r = 0 ∧ w.c = 0 ∧ (w.d = .h ∨ w.d = .v ∨ w.d = .d1)) := by
  rcases w with ⟨r, c, d, hv⟩
  constructor
  · rintro ⟨⟨k, hk⟩, heq⟩
    cases d <;> simp only [Line5.cell, Prod.mk.injEq, Fin.mk.injEq] at heq hv ⊢
    · exact ⟨by omega, by omega, Or.inl trivial⟩
    · exact ⟨by omega, by omega, Or.inr (Or.inl trivial)⟩
    · exact ⟨by omega, by omega, Or.inr (Or.inr trivial)⟩
    · omega
  · rintro ⟨rfl, rfl, hd⟩
    refine ⟨⟨0, by omega⟩, ?_⟩
    rcases hd with rfl | rfl | rfl
    · simp [Line5.cell]
    · simp [Line5.cell]
    · simp [Line5.cell]
    -- unreachable: d2 ruled out by hv

/-- Corollary: the 3 explicit windows through corner `A1` on `15 × 15`. -/
def a1Windows : List (Line5 15) :=
  [⟨0, 0, .h, by decide⟩, ⟨0, 0, .v, by decide⟩, ⟨0, 0, .d1, by decide⟩]

theorem a1Windows_length : a1Windows.length = 3 := rfl

theorem mem_a1Windows_iff (w : Line5 15) :
    w ∈ a1Windows ↔ w.Contains (⟨0, by decide⟩, ⟨0, by decide⟩) := by
  rw [contains_A1_iff (by decide)]
  rcases w with ⟨r, c, d, hv⟩
  simp only [a1Windows, List.mem_cons, List.not_mem_nil, or_false, Line5.mk.injEq]
  cases d <;> simp

end Wuziqi
