import Wuziqi.BitCert7
import Wuziqi.Symmetry

namespace Wuziqi.SevenBySeven.B22

open Wuziqi.BitCert7



def certs : List (UInt8 × BCert) := [
  (0, .stepPair 25 [(2,3),(14,21),(10,26),(17,24),(19,33),(11,23),(8,9),(12,13),(18,30),(38,46),(20,44),(27,34),(31,32),(15,39),(22,29),(36,37),(40,41),(43,45),(47,48)]),
  (1, .stepPair 25 [(2,3),(15,22),(10,26),(17,24),(19,33),(11,29),(8,9),(12,13),(18,30),(31,32),(23,39),(14,38),(20,44),(27,34),(36,37),(40,41),(21,28),(45,46)]),
  (2, .stepPair 25 [(3,4),(10,26),(17,24),(19,33),(11,23),(8,9),(12,13),(18,30),(31,32),(15,39),(22,29),(14,38),(20,44),(27,34),(36,37),(40,41),(21,28),(45,46)]),
  (3, .stepPair 31 [(2,4),(10,34),(18,32),(20,27),(38,44),(24,30),(14,46),(23,25),(43,45),(47,48),(21,28),(9,33),(8,11),(12,13),(19,26),(17,29),(15,22),(37,39)]),
  (4, .stepPair 25 [(2,3),(10,26),(17,24),(19,33),(11,23),(8,9),(12,13),(18,30),(31,32),(15,39),(22,29),(14,38),(20,44),(27,34),(36,37),(40,41),(21,28),(45,46)]),
  (5, .stepPair 31 [(2,3),(10,34),(19,26),(11,29),(8,9),(12,13),(15,22),(20,27),(38,44),(14,46),(23,24),(18,30),(25,32),(17,33),(43,45),(47,48),(21,28),(37,39)]),
  (6, .stepPair 31 [(2,3),(10,34),(20,27),(18,30),(25,32),(38,44),(14,46),(23,24),(43,45),(47,48),(21,28),(9,33),(8,11),(12,13),(19,26),(17,29),(15,22),(37,39)]),
  (8, .stepPair 25 [(15,22),(9,10),(2,18),(3,4),(17,24),(12,30),(36,42),(14,46),(21,28),(31,32),(23,39),(11,29),(37,38),(20,26),(19,33),(44,45),(27,34)]),
  (9, .stepPair 25 [(10,11),(2,26),(3,4),(17,24),(23,29),(15,22),(31,39),(30,32),(12,18),(36,42),(19,33),(14,46),(21,28),(20,44),(43,45),(47,48),(27,34),(37,38)]),
  (10, .stepPair 25 [(2,26),(3,4),(17,24),(19,33),(11,23),(8,9),(12,13),(18,30),(31,32),(15,39),(22,29),(14,38),(20,44),(27,34),(36,37),(40,41),(21,28),(45,46)]),
  (11, .stepPair 25 [(17,23),(24,31),(15,39),(22,29),(30,32),(12,18),(36,42),(9,10),(2,26),(19,33),(14,46),(21,28),(20,44),(43,45),(47,48),(27,34),(37,38),(3,4)]),
  (12, .stepPair 24 [(19,26),(2,34),(3,4),(18,25),(31,37),(30,32),(20,44),(13,27),(41,48),(9,10),(17,33),(38,39),(15,23),(11,29),(1,8),(22,36),(14,46),(45,47),(42,43),(21,28)]),
  (13, .stepPair 31 [(20,27),(9,10),(17,25),(23,24),(11,29),(18,32),(2,26),(38,44),(12,30),(36,42),(19,33),(15,22),(14,46),(43,45),(47,48),(21,28),(37,39),(3,4)]),
  (17, .stepPair 31 [(9,33),(19,26),(2,34),(3,4),(18,32),(20,38),(13,27),(41,48),(10,11),(23,29),(24,25),(12,30),(36,42),(15,22),(14,46),(21,28),(37,39),(44,45)]),
  (18, .stepPair 25 [(2,26),(3,4),(17,24),(12,30),(36,42),(19,33),(31,32),(20,44),(43,45),(15,22),(23,39),(11,29),(9,10),(14,46),(47,48),(21,28),(27,34),(37,38)]),
  (19, .stepPair 31 [(26,33),(9,17),(2,34),(3,4),(18,32),(20,38),(13,27),(41,48),(10,11),(23,29),(24,25),(12,30),(36,42),(15,22),(14,46),(21,28),(37,39),(44,45)]),
  (20, .stepPair 31 [(27,34),(2,10),(3,4),(18,32),(38,44),(24,30),(14,46),(23,25),(43,45),(47,48),(21,28),(9,33),(8,11),(12,13),(19,26),(17,29),(15,22),(37,39)]),
  (24, .stepPair 25 [(17,31),(11,23),(15,39),(22,29),(30,32),(12,18),(36,42),(9,10),(2,26),(19,33),(14,46),(21,28),(20,44),(43,45),(47,48),(27,34),(37,38),(3,4)]),
  (25, .stepPair 31 [(9,33),(18,32),(2,34),(3,4),(19,26),(20,38),(13,27),(41,48),(23,24),(12,30),(10,11),(36,42),(17,29),(15,22),(14,46),(21,28),(37,39),(44,45)]),
  (26, .stepPair 25 [(2,10),(3,4),(17,24),(19,33),(11,23),(8,9),(12,13),(18,30),(31,32),(15,39),(22,29),(14,38),(20,44),(27,34),(36,37),(40,41),(21,28),(45,46)]),
  (27, .stepPair 25 [(20,34),(2,10),(3,4),(17,24),(11,23),(8,9),(12,13),(18,30),(31,32),(15,39),(22,29),(14,38),(26,44),(19,33),(36,37),(40,41),(21,28),(45,46)]),
  (32, .stepPair 31 [(18,25),(9,33),(2,34),(3,4),(19,26),(20,38),(13,27),(41,48),(23,24),(12,30),(10,11),(36,42),(17,29),(15,22),(14,46),(21,28),(37,39),(44,45)]),
  (33, .stepPair 31 [(9,17),(19,26),(2,34),(3,4),(18,32),(20,38),(13,27),(41,48),(10,11),(23,29),(24,25),(12,30),(36,42),(15,22),(14,46),(21,28),(37,39),(44,45)]),
  (34, .stepPair 31 [(2,10),(3,4),(18,32),(20,27),(38,44),(24,30),(14,46),(23,25),(43,45),(47,48),(21,28),(9,33),(8,11),(12,13),(19,26),(17,29),(15,22),(37,39)]),
  (40, .stepPair 31 [(19,26),(2,10),(3,4),(18,32),(20,38),(37,39),(27,34),(23,24),(12,30),(36,42),(9,11),(17,29),(25,33),(15,22),(14,46),(21,28),(44,45)]),
  (41, .stepPair 25 [(20,27),(26,32),(2,34),(30,31),(3,4),(17,24),(12,18),(36,42),(19,33),(11,23),(15,39),(9,10),(22,29),(14,46),(21,28),(37,38),(44,45)]),
  (48, .stepPair 31 [(20,27),(26,38),(23,24),(2,34),(3,4),(18,32),(12,30),(36,42),(19,33),(14,46),(21,28),(37,39),(44,45),(9,25),(10,11),(17,29),(15,22)])
]

def checkList : List (UInt8 × BCert) → Bool
  | [] => true
  | (wi, c) :: rest =>
    let w := wi.toNat
    (w < 49 && w != 16 && checkBCert 0 (bit7 w) (bit7 16) c) && checkList rest

theorem ok : checkList certs = true := by native_decide

private theorem checkList_sound : ∀ (l : List (UInt8 × BCert)) (wi : UInt8) (c : BCert),
    checkList l = true → (wi, c) ∈ l →
    wi.toNat < 49 ∧ wi.toNat ≠ 16 ∧ checkBCert 0 (bit7 wi.toNat) (bit7 16) c = true := by
  intro l wi c hl hmem
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, ck⟩
    unfold checkList at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hl
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact ⟨hl.1.1.1, hl.1.1.2, hl.1.2⟩
    · exact ih hl.2 htl

private theorem base_board (wi : Nat) (hwi : wi < 49) (_hne : wi ≠ 16) :
    toBoard (bit7 wi) (bit7 16) .black =
      (Board.empty.set (2, 2) .black).set (posOfIdx wi hwi) .white := by
  have he : toBoard 0 0 .black = Board.empty := by
    funext p; simp [toBoard, hasBit_zero _ (Nat.lt_trans (idx7_lt p) (by omega)), Board.empty]
  have hs1 := toBoard_set_def (opp := 0) (defn := 0) (defP := .black) (i := 16) (by omega)
    (hasBit_zero _ (by omega))
  simp only [UInt64.zero_or] at hs1
  have hs2 := toBoard_set_opp (opp := 0) (defn := bit7 16) (defP := .black) (i := wi) hwi
  simp only [UInt64.zero_or, Player.opp] at hs2
  rw [← hs2, ← hs1, he]; rfl

private theorem listed_ok (wi : UInt8) (c : BCert) (hmem : (wi, c) ∈ certs) :
    ∀ hwi : wi.toNat < 49, ¬ Wins .white
      ((Board.empty.set (2, 2) .black).set (posOfIdx wi.toNat hwi) .white) .black := by
  intro hwi
  obtain ⟨_, hne, hchk⟩ := checkList_sound certs wi c ok hmem
  have hdisj : (bit7 wi.toNat &&& bit7 16) = 0 := by
    apply (and_eq_zero_iff _ _).mpr
    intro i hi ⟨h1, h2⟩
    rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at h1 h2
    exact hne (by omega)
  have h := checkBCert_sound 0 (bit7 wi.toNat) (bit7 16) .black c hdisj hchk
  rwa [base_board wi.toNat hwi hne] at h

private theorem all_replies (r c : Nat) (hr : r < 7) (hc : c < 7) (hne : (r, c) ≠ (2, 2)) :
    ¬ Wins .white ((Board.empty.set (2, 2) .black).set (⟨r, hr⟩, ⟨c, hc⟩) .white) .black := by
  have htrans : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set (2, 2) .black).set (w.2, w.1) .white) .black →
      ¬ Wins .white ((Board.empty.set (2, 2) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h1
    have hp1 : (transposeSym 7).f (2, 2) = (2, 2) := by decide
    have hp2 : (transposeSym 7).f w = (w.2, w.1) := by
      rcases w with ⟨wr, wc⟩; rfl
    rw [hp1, hp2] at h1; exact h1
  have hmem_at : ∀ (k : Nat) (hk : k < certs.length) (p : Pos 7),
      posOfIdx (certs[k]'hk).1.toNat (checkList_sound certs _ _ ok (List.getElem_mem hk)).1 = p →
      ¬ Wins .white ((Board.empty.set (2, 2) .black).set p .white) .black := by
    intro k hk p hp; subst hp
    exact listed_ok (certs[k]'hk).1 (certs[k]'hk).2 (List.getElem_mem hk) _
  match r, c, hr, hc, hne with
  | 0, 0, _, _, _ => exact hmem_at 0 (by decide) (0, 0) rfl
  | 0, 1, _, _, _ => exact hmem_at 1 (by decide) (0, 1) rfl
  | 0, 2, _, _, _ => exact hmem_at 2 (by decide) (0, 2) rfl
  | 0, 3, _, _, _ => exact hmem_at 3 (by decide) (0, 3) rfl
  | 0, 4, _, _, _ => exact hmem_at 4 (by decide) (0, 4) rfl
  | 0, 5, _, _, _ => exact hmem_at 5 (by decide) (0, 5) rfl
  | 0, 6, _, _, _ => exact hmem_at 6 (by decide) (0, 6) rfl
  | 1, 0, _, _, _ => exact htrans _ (hmem_at 1 (by decide) (0, 1) rfl)
  | 1, 1, _, _, _ => exact hmem_at 7 (by decide) (1, 1) rfl
  | 1, 2, _, _, _ => exact hmem_at 8 (by decide) (1, 2) rfl
  | 1, 3, _, _, _ => exact hmem_at 9 (by decide) (1, 3) rfl
  | 1, 4, _, _, _ => exact hmem_at 10 (by decide) (1, 4) rfl
  | 1, 5, _, _, _ => exact hmem_at 11 (by decide) (1, 5) rfl
  | 1, 6, _, _, _ => exact hmem_at 12 (by decide) (1, 6) rfl
  | 2, 0, _, _, _ => exact htrans _ (hmem_at 2 (by decide) (0, 2) rfl)
  | 2, 1, _, _, _ => exact htrans _ (hmem_at 8 (by decide) (1, 2) rfl)
  | 2, 2, _, _, hne => exact absurd rfl hne
  | 2, 3, _, _, _ => exact hmem_at 13 (by decide) (2, 3) rfl
  | 2, 4, _, _, _ => exact hmem_at 14 (by decide) (2, 4) rfl
  | 2, 5, _, _, _ => exact hmem_at 15 (by decide) (2, 5) rfl
  | 2, 6, _, _, _ => exact hmem_at 16 (by decide) (2, 6) rfl
  | 3, 0, _, _, _ => exact htrans _ (hmem_at 3 (by decide) (0, 3) rfl)
  | 3, 1, _, _, _ => exact htrans _ (hmem_at 9 (by decide) (1, 3) rfl)
  | 3, 2, _, _, _ => exact htrans _ (hmem_at 13 (by decide) (2, 3) rfl)
  | 3, 3, _, _, _ => exact hmem_at 17 (by decide) (3, 3) rfl
  | 3, 4, _, _, _ => exact hmem_at 18 (by decide) (3, 4) rfl
  | 3, 5, _, _, _ => exact hmem_at 19 (by decide) (3, 5) rfl
  | 3, 6, _, _, _ => exact hmem_at 20 (by decide) (3, 6) rfl
  | 4, 0, _, _, _ => exact htrans _ (hmem_at 4 (by decide) (0, 4) rfl)
  | 4, 1, _, _, _ => exact htrans _ (hmem_at 10 (by decide) (1, 4) rfl)
  | 4, 2, _, _, _ => exact htrans _ (hmem_at 14 (by decide) (2, 4) rfl)
  | 4, 3, _, _, _ => exact htrans _ (hmem_at 18 (by decide) (3, 4) rfl)
  | 4, 4, _, _, _ => exact hmem_at 21 (by decide) (4, 4) rfl
  | 4, 5, _, _, _ => exact hmem_at 22 (by decide) (4, 5) rfl
  | 4, 6, _, _, _ => exact hmem_at 23 (by decide) (4, 6) rfl
  | 5, 0, _, _, _ => exact htrans _ (hmem_at 5 (by decide) (0, 5) rfl)
  | 5, 1, _, _, _ => exact htrans _ (hmem_at 11 (by decide) (1, 5) rfl)
  | 5, 2, _, _, _ => exact htrans _ (hmem_at 15 (by decide) (2, 5) rfl)
  | 5, 3, _, _, _ => exact htrans _ (hmem_at 19 (by decide) (3, 5) rfl)
  | 5, 4, _, _, _ => exact htrans _ (hmem_at 22 (by decide) (4, 5) rfl)
  | 5, 5, _, _, _ => exact hmem_at 24 (by decide) (5, 5) rfl
  | 5, 6, _, _, _ => exact hmem_at 25 (by decide) (5, 6) rfl
  | 6, 0, _, _, _ => exact htrans _ (hmem_at 6 (by decide) (0, 6) rfl)
  | 6, 1, _, _, _ => exact htrans _ (hmem_at 12 (by decide) (1, 6) rfl)
  | 6, 2, _, _, _ => exact htrans _ (hmem_at 16 (by decide) (2, 6) rfl)
  | 6, 3, _, _, _ => exact htrans _ (hmem_at 20 (by decide) (3, 6) rfl)
  | 6, 4, _, _, _ => exact htrans _ (hmem_at 23 (by decide) (4, 6) rfl)
  | 6, 5, _, _, _ => exact htrans _ (hmem_at 25 (by decide) (5, 6) rfl)
  | 6, 6, _, _, _ => exact hmem_at 26 (by decide) (6, 6) rfl
  | r + 7, _, hr, _, _ => omega
  | _, c + 7, _, hc, _ => omega

theorem not_whiteWin : ¬ WhiteWin 7 (2, 2) := by
  intro hw
  cases hw with
  | now hwin _ => exact not_wonBy_single (2, 2) .black .white hwin
  | step_target m _ hm hnext =>
    have hne : (m.1.val, m.2.val) ≠ (2, 2) := by
      intro he
      have hm_eq : m = (2, 2) := Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
      subst hm_eq
      rw [Board.set_self] at hm; cases hm
    exact all_replies m.1.val m.2.val m.1.isLt m.2.isLt hne hnext

end Wuziqi.SevenBySeven.B22
