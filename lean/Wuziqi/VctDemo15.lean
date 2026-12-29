import Wuziqi.Tactics

/-!
# Wuziqi.VctDemo15 — Machine-Verified 20-Ply `15×15` Forced VCT Win

Auto-generated from `gomoku_dfpn` on `1.B H8 2.W I9 3.B H7 4.W G9 5.B J9 6.W F6`
(attacker: Black, first move: H9 = (8, 7), depth up to 20 plies).
Verified directly by the Lean 4 kernel — ZERO `sorry`, ZERO `native_decide`!
-/

set_option maxHeartbeats 800000

namespace Wuziqi

private def boardOf (stones : List (Pos 15 × Player)) : Board 15 :=
  fun q => match stones.find? (fun s => s.1 == q) with
    | some (_, p) => some p
    | none => none

private theorem boardOf_set (stones : List (Pos 15 × Player)) (p : Pos 15) (who : Player) :
    (boardOf stones).set p who = boardOf ((p, who) :: stones) := by
  funext q
  by_cases h : q = p
  · subst h; simp [boardOf, Board.set_self]
  · simp [boardOf, Board.set_ne _ _ h, Ne.symm h]

private theorem boardOf_covers (stones : List (Pos 15 × Player)) (p : Player) :
    ∀ q : Pos 15, boardOf stones q = some p →
      q ∈ (stones.filter (fun s => s.2 == p)).map Prod.fst := by
  intro q hq
  induction stones with
  | nil => simp [boardOf] at hq
  | cons hd tl ih =>
    rcases hd with ⟨a, who⟩
    unfold boardOf at hq
    rw [List.find?_cons] at hq
    by_cases h : a = q
    · subst h
      simp only [beq_self_eq_true] at hq
      injection hq with hp
      subst hp
      simp
    · have hne : (a == q) = false := by simp [h]
      simp only [hne] at hq
      have hih := ih hq
      simp only [List.filter_cons]
      by_cases hp : who = p
      · subst hp; simp [hih]
      · have : (who == p) = false := by simp [hp]
        simp [this, hih]

private def oppList (stones : List (Pos 15 × Player)) (p : Player) : List (Pos 15) :=
  (stones.filter (fun s => s.2 == p)).map Prod.fst

private theorem no_opp_win_of_sparse (stones : List (Pos 15 × Player)) (p : Player)
    (h : noFiveOnStones (boardOf stones) p (oppList stones p) = true) :
    ¬ WonBy (boardOf stones) p :=
  not_wonBy_of_noFive (boardOf_covers stones p) h

private theorem no_opp_next_of_sparse (stones : List (Pos 15 × Player)) (p : Player)
    (h : noFourOnStones (boardOf stones) p (oppList stones p) = true) :
    ∀ d : Pos 15, boardOf stones d = none → ¬ WonBy ((boardOf stones).set d p) p :=
  fun _ hd => not_wonBy_set_of_noFour (boardOf_covers stones p) h hd

private def noCommonEmptyBool (stones : List (Pos 15 × Player)) (w1 w2 : Line5 15) : Bool :=
  (List.finRange 5).all fun i =>
    (List.finRange 5).all fun j =>
      (w1.cell i != w2.cell j) || (boardOf stones (w1.cell i)).isSome

private theorem no_common_empty_of_bool {stones : List (Pos 15 × Player)} {w1 w2 : Line5 15}
    (h : noCommonEmptyBool stones w1 w2 = true) :
    ∀ e : Pos 15, boardOf stones e = none → ¬ (w1.Contains e ∧ w2.Contains e) := by
  intro e he ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [noCommonEmptyBool, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  rcases h i (List.mem_finRange i) j (List.mem_finRange j) with hne | hs
  · exact hne (hi.trans hj.symm)
  · rw [hi, he] at hs; cases hs

private def uniqEmptyBool (stones : List (Pos 15 × Player)) (w : Line5 15) (f : Pos 15) : Bool :=
  (List.finRange 5).all fun i =>
    (boardOf stones (w.cell i)).isSome || (w.cell i == f)

private theorem uniq_empty_of_bool {stones : List (Pos 15 × Player)} {w : Line5 15} {f : Pos 15}
    (h : uniqEmptyBool stones w f = true) :
    ∀ d : Pos 15, boardOf stones d = none → w.Contains d → d = f := by
  intro d hd ⟨i, hi⟩
  simp only [uniqEmptyBool, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h i (List.mem_finRange i) with hs | heq
  · rw [hi, hd] at hs; cases hs
  · exact hi.symm.trans heq

private def emptiesInDefsBool (stones : List (Pos 15 × Player)) (w : Line5 15) (defs : List (Pos 15)) : Bool :=
  (List.finRange 5).all fun i =>
    (boardOf stones (w.cell i)).isSome || defs.contains (w.cell i)

private theorem empties_in_defs_of_bool {stones : List (Pos 15 × Player)} {w : Line5 15} {defs : List (Pos 15)}
    (h : emptiesInDefsBool stones w defs = true) :
    ∀ k : Fin 5, boardOf stones (w.cell k) = none → w.cell k ∈ defs := by
  intro k hk
  simp only [emptiesInDefsBool, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem] at h
  rcases h k (List.mem_finRange k) with hs | hm
  · simp [hk] at hs
  · exact of_decide_eq_true hm

private def initStones15 : List (Pos 15 × Player) :=
  [((7, 7), .black), ((8, 8), .white), ((6, 7), .black), ((8, 6), .white), ((8, 9), .black), ((5, 5), .white)]

/-- Proven 20-ply forced VCT win on `15×15` Freestyle Gomoku starting from
    `1.B H8 2.W I9 3.B H7 4.W G9 5.B J9 6.W F6` (Black plays `H9`). -/
theorem vct_demo_15 : Wins .black (boardOf initStones15) .black := by
  have hs1 := open3OppSafe_sound (target := .black) (boardOf_covers (((8, 7), .black) :: initStones15) .white) (defs := [(4, 7), (5, 7), (9, 7)]) (by decide)
  refine wins_by_open3_auto (8, 7) (5, 7) (4, 7) (9, 7) ⟨4, 7, .v, by decide⟩ ⟨5, 7, .v, by decide⟩ [(4, 7), (5, 7), (9, 7)]
    (no_opp_win_of_sparse _ .white (by decide)) (by decide)
    (by rw [boardOf_set]; decide)
    (by rw [boardOf_set, boardOf_set]; decide)
    (by rw [boardOf_set, boardOf_set]; decide)
    (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
    (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
    (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
    (by decide) (by decide) (by decide)
    (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
    (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
    (by rw [boardOf_set]; exact hs1.2)
    (by rw [boardOf_set]; exact hs1.1)
    (fun d hd hmem => ?_)
  rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hd1_0 | hd1_1 | hd1_2
  · rw [hd1_0]
    exact wins_by_fork4 (9, 7) (5, 7) (10, 7) ⟨5, 7, .v, by decide⟩ ⟨6, 7, .v, by decide⟩
      (no_opp_win_of_sparse _ .white (by decide)) (by decide)
      (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
      (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
  · rw [hd1_1]
    refine wins_by_forced_four (10, 7) (9, 7) ⟨6, 7, .v, by decide⟩
      (no_opp_win_of_sparse _ .white (by decide)) (by decide)
      (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
      (by rw [boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
    rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
    have hs2 := open3OppSafe_sound (target := .black) (boardOf_covers (((9, 8), .black) :: (((9, 7), .white) :: (((10, 7), .black) :: (((5, 7), .white) :: (((8, 7), .black) :: initStones15))))) .white) (defs := [(6, 11), (7, 10), (11, 6)]) (by decide)
    refine wins_by_open3_auto (9, 8) (7, 10) (6, 11) (11, 6) ⟨6, 11, .d2, by decide⟩ ⟨7, 10, .d2, by decide⟩ [(6, 11), (7, 10), (11, 6)]
      (no_opp_win_of_sparse _ .white (by decide)) (by decide)
      (by rw [boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
      (by decide) (by decide) (by decide)
      (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
      (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
      (by rw [boardOf_set]; exact hs2.2)
      (by rw [boardOf_set]; exact hs2.1)
      (fun d hd hmem => ?_)
    rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hd2_0 | hd2_1 | hd2_2
    · rw [hd2_0]
      exact wins_by_fork4 (11, 6) (7, 10) (12, 5) ⟨7, 10, .d2, by decide⟩ ⟨8, 9, .d2, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
    · rw [hd2_1]
      refine wins_by_forced_four (11, 6) (12, 5) ⟨8, 9, .d2, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      have hs3 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 6), .black) :: (((12, 5), .white) :: (((11, 6), .black) :: (((7, 10), .white) :: (((9, 8), .black) :: (((9, 7), .white) :: (((10, 7), .black) :: (((5, 7), .white) :: (((8, 7), .black) :: initStones15))))))))) .white) (defs := [(5, 4), (6, 5), (10, 9)]) (by decide)
      refine wins_by_open3_auto (7, 6) (6, 5) (5, 4) (10, 9) ⟨5, 4, .d1, by decide⟩ ⟨6, 5, .d1, by decide⟩ [(5, 4), (6, 5), (10, 9)]
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
        (by decide) (by decide) (by decide)
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact hs3.2)
        (by rw [boardOf_set]; exact hs3.1)
        (fun d hd hmem => ?_)
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hd3_0 | hd3_1 | hd3_2
      · rw [hd3_0]
        exact wins_by_fork4 (10, 9) (6, 5) (11, 10) ⟨6, 5, .d1, by decide⟩ ⟨7, 6, .d1, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd3_1]
        have hs4 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 8), .black) :: (((6, 5), .white) :: (((7, 6), .black) :: (((12, 5), .white) :: (((11, 6), .black) :: (((7, 10), .white) :: (((9, 8), .black) :: (((9, 7), .white) :: (((10, 7), .black) :: (((5, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))) .white) (defs := [(4, 5), (5, 6), (9, 10)]) (by decide)
        refine wins_by_open3_auto (7, 8) (5, 6) (4, 5) (9, 10) ⟨4, 5, .d1, by decide⟩ ⟨5, 6, .d1, by decide⟩ [(4, 5), (5, 6), (9, 10)]
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
          (by decide) (by decide) (by decide)
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact hs4.2)
          (by rw [boardOf_set]; exact hs4.1)
          (fun d hd hmem => ?_)
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hd4_0 | hd4_1 | hd4_2
        · rw [hd4_0]
          exact wins_by_fork4 (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd4_1]
          exact wins_by_fork4 (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd4_2]
          exact wins_by_fork4 (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd3_2]
        have hs5 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 8), .black) :: (((10, 9), .white) :: (((7, 6), .black) :: (((12, 5), .white) :: (((11, 6), .black) :: (((7, 10), .white) :: (((9, 8), .black) :: (((9, 7), .white) :: (((10, 7), .black) :: (((5, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))) .white) (defs := [(4, 5), (5, 6), (9, 10)]) (by decide)
        refine wins_by_open3_auto (7, 8) (5, 6) (4, 5) (9, 10) ⟨4, 5, .d1, by decide⟩ ⟨5, 6, .d1, by decide⟩ [(4, 5), (5, 6), (9, 10)]
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
          (by decide) (by decide) (by decide)
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact hs5.2)
          (by rw [boardOf_set]; exact hs5.1)
          (fun d hd hmem => ?_)
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hd5_0 | hd5_1 | hd5_2
        · rw [hd5_0]
          exact wins_by_fork4 (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd5_1]
          exact wins_by_fork4 (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd5_2]
          exact wins_by_fork4 (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
    · rw [hd2_2]
      refine wins_by_forced_four (7, 10) (6, 11) ⟨6, 11, .d2, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      have hs6 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 8), .black) :: (((6, 11), .white) :: (((7, 10), .black) :: (((11, 6), .white) :: (((9, 8), .black) :: (((9, 7), .white) :: (((10, 7), .black) :: (((5, 7), .white) :: (((8, 7), .black) :: initStones15))))))))) .white) (defs := [(4, 5), (5, 6), (9, 10)]) (by decide)
      refine wins_by_open3_auto (7, 8) (5, 6) (4, 5) (9, 10) ⟨4, 5, .d1, by decide⟩ ⟨5, 6, .d1, by decide⟩ [(4, 5), (5, 6), (9, 10)]
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
        (by decide) (by decide) (by decide)
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact hs6.2)
        (by rw [boardOf_set]; exact hs6.1)
        (fun d hd hmem => ?_)
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hd6_0 | hd6_1 | hd6_2
      · rw [hd6_0]
        exact wins_by_fork4 (7, 9) (7, 6) (7, 11) ⟨7, 6, .h, by decide⟩ ⟨7, 7, .h, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd6_1]
        exact wins_by_fork4 (7, 9) (7, 6) (7, 11) ⟨7, 6, .h, by decide⟩ ⟨7, 7, .h, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd6_2]
        exact wins_by_fork4 (7, 9) (7, 6) (7, 11) ⟨7, 6, .h, by decide⟩ ⟨7, 7, .h, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
  · rw [hd1_2]
    have hs7 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))) .white) (defs := [(4, 5), (5, 6), (9, 10)]) (by decide)
    refine wins_by_open3_auto (7, 8) (5, 6) (4, 5) (9, 10) ⟨4, 5, .d1, by decide⟩ ⟨5, 6, .d1, by decide⟩ [(4, 5), (5, 6), (9, 10)]
      (no_opp_win_of_sparse _ .white (by decide)) (by decide)
      (by rw [boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set]; decide)
      (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
      (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
      (by decide) (by decide) (by decide)
      (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
      (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
      (by rw [boardOf_set]; exact hs7.2)
      (by rw [boardOf_set]; exact hs7.1)
      (fun d hd hmem => ?_)
    rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hd7_0 | hd7_1 | hd7_2
    · rw [hd7_0]
      exact wins_by_fork4 (9, 10) (5, 6) (10, 11) ⟨5, 6, .d1, by decide⟩ ⟨6, 7, .d1, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
    · rw [hd7_1]
      refine wins_by_forced_four (5, 7) (4, 7) ⟨4, 7, .v, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      refine wins_by_forced_four (9, 10) (10, 11) ⟨6, 7, .d1, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      have hs8 := open3OppSafe_sound (target := .black) (boardOf_covers (((6, 9), .black) :: (((10, 11), .white) :: (((9, 10), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((5, 6), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))) .white) (defs := [(4, 11), (5, 10), (9, 6)]) (by decide)
      refine wins_by_open3_auto (6, 9) (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩ [(4, 11), (5, 10), (9, 6)]
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
        (by decide) (by decide) (by decide)
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact hs8.2)
        (by rw [boardOf_set]; exact hs8.1)
        (fun d hd hmem => ?_)
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hd8_0 | hd8_1 | hd8_2
      · rw [hd8_0]
        exact wins_by_fork4 (9, 6) (5, 10) (10, 5) ⟨5, 10, .d2, by decide⟩ ⟨6, 9, .d2, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd8_1]
        have hs9 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 9), .black) :: (((5, 10), .white) :: (((6, 9), .black) :: (((10, 11), .white) :: (((9, 10), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((5, 6), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))) .white) (defs := [(4, 9), (5, 9), (9, 9)]) (by decide)
        refine wins_by_open3_auto (7, 9) (5, 9) (4, 9) (9, 9) ⟨4, 9, .v, by decide⟩ ⟨5, 9, .v, by decide⟩ [(4, 9), (5, 9), (9, 9)]
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
          (by decide) (by decide) (by decide)
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact hs9.2)
          (by rw [boardOf_set]; exact hs9.1)
          (fun d hd hmem => ?_)
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hd9_0 | hd9_1 | hd9_2
        · rw [hd9_0]
          exact wins_by_fork4 (7, 6) (7, 5) (7, 10) ⟨7, 5, .h, by decide⟩ ⟨7, 6, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd9_1]
          exact wins_by_fork4 (7, 6) (7, 5) (7, 10) ⟨7, 5, .h, by decide⟩ ⟨7, 6, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd9_2]
          exact wins_by_fork4 (7, 6) (7, 5) (7, 10) ⟨7, 5, .h, by decide⟩ ⟨7, 6, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd8_2]
        refine wins_by_forced_four (5, 10) (4, 11) ⟨4, 11, .d2, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        have hs10 := open3OppSafe_sound (target := .black) (boardOf_covers (((6, 10), .black) :: (((4, 11), .white) :: (((5, 10), .black) :: (((9, 6), .white) :: (((6, 9), .black) :: (((10, 11), .white) :: (((9, 10), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((5, 6), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))))) .white) (defs := [(6, 6), (6, 8), (6, 11), (7, 6)]) (by decide)
        refine wins_by_open3_auto (6, 10) (6, 8) (6, 6) (6, 11) ⟨6, 6, .h, by decide⟩ ⟨6, 7, .h, by decide⟩ [(6, 6), (6, 8), (6, 11), (7, 6)]
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
          (by decide) (by decide) (by decide)
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact hs10.2)
          (by rw [boardOf_set]; exact hs10.1)
          (fun d hd hmem => ?_)
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hd10_0 | hd10_1 | hd10_2 | hd10_3
        · rw [hd10_0]
          have hs11 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 6), .black) :: (((6, 6), .white) :: (((6, 10), .black) :: (((4, 11), .white) :: (((5, 10), .black) :: (((9, 6), .white) :: (((6, 9), .black) :: (((10, 11), .white) :: (((9, 10), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((5, 6), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))))))) .white) (defs := [(7, 4), (7, 5), (7, 9)]) (by decide)
          refine wins_by_open3_auto (7, 6) (7, 5) (7, 4) (7, 9) ⟨7, 4, .h, by decide⟩ ⟨7, 5, .h, by decide⟩ [(7, 4), (7, 5), (7, 9)]
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
            (by decide) (by decide) (by decide)
            (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
            (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
            (by rw [boardOf_set]; exact hs11.2)
            (by rw [boardOf_set]; exact hs11.1)
            (fun d hd hmem => ?_)
          rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hd11_0 | hd11_1 | hd11_2
          · rw [hd11_0]
            exact wins_by_fork4 (7, 9) (7, 5) (7, 10) ⟨7, 5, .h, by decide⟩ ⟨7, 6, .h, by decide⟩
              (no_opp_win_of_sparse _ .white (by decide)) (by decide)
              (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
              (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
          · rw [hd11_1]
            exact wins_by_fork4 (7, 10) (7, 9) (8, 10) ⟨7, 6, .h, by decide⟩ ⟨5, 10, .v, by decide⟩
              (no_opp_win_of_sparse _ .white (by decide)) (by decide)
              (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
              (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
          · rw [hd11_2]
            refine wins_by_forced_four (7, 10) (8, 10) ⟨5, 10, .v, by decide⟩
              (no_opp_win_of_sparse _ .white (by decide)) (by decide)
              (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
              (by rw [boardOf_set]; decide)
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
            rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
            refine wins_by_forced_four (6, 11) (6, 8) ⟨6, 7, .h, by decide⟩
              (no_opp_win_of_sparse _ .white (by decide)) (by decide)
              (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
              (by rw [boardOf_set]; decide)
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
            rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
            exact wins_by_fork4 (5, 12) (4, 13) (9, 8) ⟨4, 13, .d2, by decide⟩ ⟨5, 12, .d2, by decide⟩
              (no_opp_win_of_sparse _ .white (by decide)) (by decide)
              (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
              (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
              (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd10_1]
          refine wins_by_forced_four (7, 10) (8, 10) ⟨5, 10, .v, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
          rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
          exact wins_by_fork4 (7, 9) (7, 6) (7, 11) ⟨7, 6, .h, by decide⟩ ⟨7, 7, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd10_2]
          refine wins_by_forced_four (7, 10) (8, 10) ⟨5, 10, .v, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
          rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
          exact wins_by_fork4 (7, 9) (7, 6) (7, 11) ⟨7, 6, .h, by decide⟩ ⟨7, 7, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd10_3]
          refine wins_by_forced_four (6, 6) (6, 8) ⟨6, 6, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
          rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
          refine wins_by_forced_four (7, 10) (8, 10) ⟨5, 10, .v, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
          rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
          refine wins_by_forced_four (7, 9) (7, 11) ⟨7, 7, .h, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
          rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
          exact wins_by_fork4 (5, 9) (4, 9) (9, 9) ⟨4, 9, .v, by decide⟩ ⟨5, 9, .v, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
    · rw [hd7_2]
      refine wins_by_forced_four (5, 6) (4, 5) ⟨4, 5, .d1, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      refine wins_by_forced_four (5, 7) (4, 7) ⟨4, 7, .v, by decide⟩
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (fun d hd _ => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set]; exact uniq_empty_of_bool (by decide)) ?_
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      have hs12 := open3OppSafe_sound (target := .black) (boardOf_covers (((7, 9), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((4, 5), .white) :: (((5, 6), .black) :: (((9, 10), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))) .white) (defs := [(7, 5), (7, 6), (7, 10)]) (by decide)
      refine wins_by_open3_auto (7, 9) (7, 6) (7, 5) (7, 10) ⟨7, 5, .h, by decide⟩ ⟨7, 6, .h, by decide⟩ [(7, 5), (7, 6), (7, 10)]
        (no_opp_win_of_sparse _ .white (by decide)) (by decide)
        (by rw [boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set]; decide)
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
        (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
        (by decide) (by decide) (by decide)
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
        (by rw [boardOf_set]; exact hs12.2)
        (by rw [boardOf_set]; exact hs12.1)
        (fun d hd hmem => ?_)
      rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hd12_0 | hd12_1 | hd12_2
      · rw [hd12_0]
        exact wins_by_fork4 (7, 10) (7, 6) (7, 11) ⟨7, 6, .h, by decide⟩ ⟨7, 7, .h, by decide⟩
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
          (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd12_1]
        have hs13 := open3OppSafe_sound (target := .black) (boardOf_covers (((6, 9), .black) :: (((7, 6), .white) :: (((7, 9), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((4, 5), .white) :: (((5, 6), .black) :: (((9, 10), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))) .white) (defs := [(4, 9), (5, 9), (9, 9)]) (by decide)
        refine wins_by_open3_auto (6, 9) (5, 9) (4, 9) (9, 9) ⟨4, 9, .v, by decide⟩ ⟨5, 9, .v, by decide⟩ [(4, 9), (5, 9), (9, 9)]
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
          (by decide) (by decide) (by decide)
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact hs13.2)
          (by rw [boardOf_set]; exact hs13.1)
          (fun d hd hmem => ?_)
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hd13_0 | hd13_1 | hd13_2
        · rw [hd13_0]
          exact wins_by_fork4 (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd13_1]
          exact wins_by_fork4 (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd13_2]
          exact wins_by_fork4 (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
      · rw [hd12_2]
        have hs14 := open3OppSafe_sound (target := .black) (boardOf_covers (((6, 9), .black) :: (((7, 10), .white) :: (((7, 9), .black) :: (((4, 7), .white) :: (((5, 7), .black) :: (((4, 5), .white) :: (((5, 6), .black) :: (((9, 10), .white) :: (((7, 8), .black) :: (((9, 7), .white) :: (((8, 7), .black) :: initStones15))))))))))) .white) (defs := [(4, 9), (5, 9), (9, 9)]) (by decide)
        refine wins_by_open3_auto (6, 9) (5, 9) (4, 9) (9, 9) ⟨4, 9, .v, by decide⟩ ⟨5, 9, .v, by decide⟩ [(4, 9), (5, 9), (9, 9)]
          (no_opp_win_of_sparse _ .white (by decide)) (by decide)
          (by rw [boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set]; decide)
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
          (by rw [boardOf_set, boardOf_set]; exact no_common_empty_of_bool (by decide))
          (by decide) (by decide) (by decide)
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact empties_in_defs_of_bool (by decide))
          (by rw [boardOf_set]; exact hs14.2)
          (by rw [boardOf_set]; exact hs14.1)
          (fun d hd hmem => ?_)
        rw [boardOf_set, show Player.black.opp = .white from rfl, boardOf_set]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hd14_0 | hd14_1 | hd14_2
        · rw [hd14_0]
          exact wins_by_fork4 (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd14_1]
          exact wins_by_fork4 (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))
        · rw [hd14_2]
          exact wins_by_fork4 (5, 10) (4, 11) (9, 6) ⟨4, 11, .d2, by decide⟩ ⟨5, 10, .d2, by decide⟩
            (no_opp_win_of_sparse _ .white (by decide)) (by decide)
            (fun d hd => by rw [boardOf_set] at hd ⊢; exact no_opp_next_of_sparse _ .white (by decide) d hd)
            (by rw [boardOf_set]; decide) (by rw [boardOf_set]; decide)
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set, boardOf_set]; exact (Line5.filledByBool_iff _ _ _).mp (by decide))
            (by rw [boardOf_set]; exact no_common_empty_of_bool (by decide))

end Wuziqi
