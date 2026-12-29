import Wuziqi.BitCert7
import Wuziqi.Symmetry

namespace Wuziqi.SevenBySeven.B32

open Wuziqi.BitCert7



def certs : List (UInt8 × BCert) := [
  (0, .stepPair 32 [(2,3),(14,21),(10,34),(17,24),(16,18),(4,28),(12,30),(36,42),(9,11),(25,33),(19,26),(31,37),(22,46),(15,29),(38,39),(44,45),(20,27)]),
  (1, .stepPair 32 [(2,3),(15,22),(9,17),(24,31),(16,18),(26,34),(4,28),(12,30),(36,42),(19,33),(10,11),(25,37),(21,35),(38,39),(14,46),(0,7),(44,45),(20,27)]),
  (2, .stepPair 18 [(3,4),(17,24),(16,32),(10,22),(15,29),(30,31),(14,38),(20,44),(21,28),(9,25),(8,11),(12,13),(19,37),(26,33),(27,34),(36,39),(40,41),(45,46)]),
  (3, .stepPair 32 [(2,4),(10,34),(17,24),(22,28),(7,21),(9,11),(25,33),(35,42),(18,30),(15,16),(19,20),(8,29),(36,43),(31,37),(38,39),(14,46),(44,45),(12,26),(40,47),(13,27),(41,48)]),
  (4, .stepPair 32 [(2,3),(10,34),(17,24),(22,28),(7,21),(9,11),(25,33),(35,42),(18,30),(15,16),(19,20),(8,29),(36,43),(31,37),(38,39),(14,46),(44,45),(12,26),(40,47),(13,27),(41,48)]),
  (5, .stepPair 32 [(2,3),(10,34),(17,24),(9,25),(8,11),(12,13),(26,33),(20,27),(18,30),(16,19),(31,37),(14,15),(22,29),(4,28),(38,46),(7,21),(35,42),(36,39),(40,41),(44,45)]),
  (6, .stepPair 18 [(2,3),(17,24),(16,32),(9,25),(4,10),(8,11),(12,13),(20,27),(19,37),(26,33),(38,44),(30,31),(14,22),(15,29),(36,39),(40,41),(21,28),(45,46)]),
  (7, .stepPair 18 [(14,21),(9,10),(17,25),(24,31),(19,37),(16,32),(4,28),(29,30),(33,34),(5,12),(26,40),(2,3),(22,46),(1,8),(15,36),(38,39),(20,44),(13,27),(41,48),(45,47),(42,43)]),
  (8, .stepPair 32 [(15,22),(4,10),(9,11),(1,3),(17,25),(24,31),(5,6),(12,30),(26,33),(2,34),(20,27),(19,37),(16,18),(36,42),(14,46),(21,28),(38,39),(44,45)]),
  (9, .stepPair 18 [(17,25),(24,31),(19,37),(16,32),(29,30),(33,34),(12,26),(40,47),(10,11),(4,28),(20,44),(13,27),(41,48),(38,39),(45,46),(14,22),(7,21),(35,42),(8,15),(36,43),(2,3)]),
  (10, .stepPair 18 [(17,24),(16,32),(4,22),(2,3),(15,29),(30,31),(14,38),(20,44),(21,28),(9,25),(8,11),(12,13),(19,37),(26,33),(27,34),(36,39),(40,41),(45,46)]),
  (11, .stepPair 32 [(9,10),(17,25),(24,31),(19,37),(16,18),(2,34),(4,22),(1,3),(5,6),(12,30),(26,33),(36,42),(15,29),(20,27),(14,46),(21,28),(38,39),(44,45)]),
  (12, .stepPair 18 [(19,26),(9,10),(17,33),(24,31),(25,37),(30,32),(8,16),(40,48),(4,22),(15,29),(14,46),(20,44),(45,47),(42,43),(21,28),(27,34),(38,39),(2,3)]),
  (13, .stepPair 32 [(20,27),(9,10),(17,25),(24,31),(19,37),(16,18),(2,34),(4,22),(1,3),(5,6),(12,30),(26,33),(36,42),(15,29),(14,46),(21,28),(38,39),(44,45)]),
  (14, .stepPair 18 [(21,28),(4,10),(2,3),(17,24),(16,32),(30,31),(22,38),(20,44),(15,29),(9,25),(8,11),(12,13),(19,37),(26,33),(27,34),(36,39),(40,41),(45,46)]),
  (15, .stepPair 18 [(22,29),(4,10),(2,3),(17,24),(16,32),(30,31),(14,38),(20,44),(21,28),(9,25),(8,11),(12,13),(19,37),(26,33),(27,34),(36,39),(40,41),(45,46)]),
  (16, .stepPair 32 [(4,22),(1,3),(15,29),(5,6),(17,18),(9,25),(24,31),(12,30),(36,42),(26,33),(2,34),(20,27),(10,11),(19,37),(14,46),(21,28),(38,39),(44,45)]),
  (17, .stepPair 18 [(9,25),(24,31),(19,37),(16,32),(29,30),(33,34),(12,26),(40,47),(10,11),(4,28),(20,44),(13,27),(41,48),(38,39),(45,46),(14,22),(7,21),(35,42),(8,15),(36,43),(2,3)]),
  (18, .stepPair 32 [(2,34),(3,4),(17,31),(15,16),(19,20),(22,28),(8,29),(36,43),(25,37),(9,33),(12,26),(10,11),(24,30),(40,47),(38,39),(14,46),(44,45),(7,21),(35,42),(13,27),(41,48)]),
  (19, .stepPair 18 [(26,33),(9,17),(24,31),(25,37),(30,32),(8,16),(40,48),(10,11),(4,22),(15,29),(14,46),(20,44),(45,47),(42,43),(21,28),(27,34),(38,39),(2,3)]),
  (20, .stepPair 32 [(27,34),(2,10),(3,4),(17,24),(22,28),(16,18),(12,30),(36,42),(9,11),(25,33),(19,26),(15,29),(31,37),(21,35),(38,39),(14,46),(0,7),(44,45)]),
  (21, .stepPair 32 [(14,28),(4,10),(1,3),(5,6),(17,24),(9,25),(18,30),(15,16),(19,20),(22,29),(38,46),(2,34),(13,27),(11,12),(26,33),(7,8),(31,37),(41,48),(39,40),(35,36),(44,45)]),
  (22, .stepPair 18 [(15,29),(4,10),(2,3),(17,24),(16,32),(30,31),(14,38),(20,44),(21,28),(9,25),(8,11),(12,13),(19,37),(26,33),(27,34),(36,39),(40,41),(45,46)]),
  (24, .stepPair 18 [(16,32),(17,31),(29,30),(33,34),(9,25),(19,37),(12,26),(40,47),(10,11),(4,28),(20,44),(13,27),(41,48),(38,39),(45,46),(14,22),(7,21),(35,42),(8,15),(36,43),(2,3)]),
  (25, .stepPair 32 [(9,17),(24,31),(19,37),(16,18),(12,30),(36,42),(26,33),(2,34),(10,11),(4,22),(1,3),(5,6),(15,29),(20,27),(14,46),(21,28),(38,39),(44,45)]),
  (26, .stepPair 18 [(19,33),(9,17),(24,31),(25,37),(30,32),(8,16),(40,48),(10,11),(4,22),(15,29),(14,46),(20,44),(45,47),(42,43),(21,28),(27,34),(38,39),(2,3)]),
  (27, .stepPair 32 [(20,34),(2,10),(3,4),(17,24),(22,28),(16,18),(12,30),(36,42),(9,11),(25,33),(19,26),(15,29),(31,37),(21,35),(38,39),(14,46),(0,7),(44,45)])
]

def checkList : List (UInt8 × BCert) → Bool
  | [] => true
  | (wi, c) :: rest =>
    let w := wi.toNat
    (w < 49 && w != 23 && checkBCert 0 (bit7 w) (bit7 23) c) && checkList rest

theorem ok : checkList certs = true := by native_decide

private theorem checkList_sound : ∀ (l : List (UInt8 × BCert)) (wi : UInt8) (c : BCert),
    checkList l = true → (wi, c) ∈ l →
    wi.toNat < 49 ∧ wi.toNat ≠ 23 ∧ checkBCert 0 (bit7 wi.toNat) (bit7 23) c = true := by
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

private theorem base_board (wi : Nat) (hwi : wi < 49) (_hne : wi ≠ 23) :
    toBoard (bit7 wi) (bit7 23) .black =
      (Board.empty.set (3, 2) .black).set (posOfIdx wi hwi) .white := by
  have he : toBoard 0 0 .black = Board.empty := by
    funext p; simp [toBoard, hasBit_zero _ (Nat.lt_trans (idx7_lt p) (by omega)), Board.empty]
  have hs1 := toBoard_set_def (opp := 0) (defn := 0) (defP := .black) (i := 23) (by omega)
    (hasBit_zero _ (by omega))
  simp only [UInt64.zero_or] at hs1
  have hs2 := toBoard_set_opp (opp := 0) (defn := bit7 23) (defP := .black) (i := wi) hwi
  simp only [UInt64.zero_or, Player.opp] at hs2
  rw [← hs2, ← hs1, he]; rfl

private theorem listed_ok (wi : UInt8) (c : BCert) (hmem : (wi, c) ∈ certs) :
    ∀ hwi : wi.toNat < 49, ¬ Wins .white
      ((Board.empty.set (3, 2) .black).set (posOfIdx wi.toNat hwi) .white) .black := by
  intro hwi
  obtain ⟨_, hne, hchk⟩ := checkList_sound certs wi c ok hmem
  have hdisj : (bit7 wi.toNat &&& bit7 23) = 0 := by
    apply (and_eq_zero_iff _ _).mpr
    intro i hi ⟨h1, h2⟩
    rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at h1 h2
    exact hne (by omega)
  have h := checkBCert_sound 0 (bit7 wi.toNat) (bit7 23) .black c hdisj hchk
  rwa [base_board wi.toNat hwi hne] at h

private theorem all_replies (r c : Nat) (hr : r < 7) (hc : c < 7) (hne : (r, c) ≠ (3, 2)) :
    ¬ Wins .white ((Board.empty.set (3, 2) .black).set (⟨r, hr⟩, ⟨c, hc⟩) .white) .black := by
  have hflipV : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set (3, 2) .black).set (⟨6 - w.1.val, by omega⟩, w.2) .white) .black →
      ¬ Wins .white ((Board.empty.set (3, 2) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    have h2 := ((flipHSym 7).wins_applyBoard_iff .white _ .black).mpr h1
    have h3 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr h2
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h3
    have hp1 : (transposeSym 7).f ((flipHSym 7).f ((transposeSym 7).f (3, 2))) = (3, 2) := by decide
    have hp2 : (transposeSym 7).f ((flipHSym 7).f ((transposeSym 7).f w)) = (⟨6 - w.1.val, by omega⟩, w.2) := by
      rcases w with ⟨wr, wc⟩; exact Prod.ext (Fin.ext (by dsimp [transposeSym, flipHSym])) rfl
    rw [hp1, hp2] at h3; exact h3
  have hmem_at : ∀ (k : Nat) (hk : k < certs.length) (p : Pos 7),
      posOfIdx (certs[k]'hk).1.toNat (checkList_sound certs _ _ ok (List.getElem_mem hk)).1 = p →
      ¬ Wins .white ((Board.empty.set (3, 2) .black).set p .white) .black := by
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
  | 1, 0, _, _, _ => exact hmem_at 7 (by decide) (1, 0) rfl
  | 1, 1, _, _, _ => exact hmem_at 8 (by decide) (1, 1) rfl
  | 1, 2, _, _, _ => exact hmem_at 9 (by decide) (1, 2) rfl
  | 1, 3, _, _, _ => exact hmem_at 10 (by decide) (1, 3) rfl
  | 1, 4, _, _, _ => exact hmem_at 11 (by decide) (1, 4) rfl
  | 1, 5, _, _, _ => exact hmem_at 12 (by decide) (1, 5) rfl
  | 1, 6, _, _, _ => exact hmem_at 13 (by decide) (1, 6) rfl
  | 2, 0, _, _, _ => exact hmem_at 14 (by decide) (2, 0) rfl
  | 2, 1, _, _, _ => exact hmem_at 15 (by decide) (2, 1) rfl
  | 2, 2, _, _, _ => exact hmem_at 16 (by decide) (2, 2) rfl
  | 2, 3, _, _, _ => exact hmem_at 17 (by decide) (2, 3) rfl
  | 2, 4, _, _, _ => exact hmem_at 18 (by decide) (2, 4) rfl
  | 2, 5, _, _, _ => exact hmem_at 19 (by decide) (2, 5) rfl
  | 2, 6, _, _, _ => exact hmem_at 20 (by decide) (2, 6) rfl
  | 3, 0, _, _, _ => exact hmem_at 21 (by decide) (3, 0) rfl
  | 3, 1, _, _, _ => exact hmem_at 22 (by decide) (3, 1) rfl
  | 3, 2, _, _, hne => exact absurd rfl hne
  | 3, 3, _, _, _ => exact hmem_at 23 (by decide) (3, 3) rfl
  | 3, 4, _, _, _ => exact hmem_at 24 (by decide) (3, 4) rfl
  | 3, 5, _, _, _ => exact hmem_at 25 (by decide) (3, 5) rfl
  | 3, 6, _, _, _ => exact hmem_at 26 (by decide) (3, 6) rfl
  | 4, 0, _, _, _ => exact hflipV _ (hmem_at 14 (by decide) (2, 0) rfl)
  | 4, 1, _, _, _ => exact hflipV _ (hmem_at 15 (by decide) (2, 1) rfl)
  | 4, 2, _, _, _ => exact hflipV _ (hmem_at 16 (by decide) (2, 2) rfl)
  | 4, 3, _, _, _ => exact hflipV _ (hmem_at 17 (by decide) (2, 3) rfl)
  | 4, 4, _, _, _ => exact hflipV _ (hmem_at 18 (by decide) (2, 4) rfl)
  | 4, 5, _, _, _ => exact hflipV _ (hmem_at 19 (by decide) (2, 5) rfl)
  | 4, 6, _, _, _ => exact hflipV _ (hmem_at 20 (by decide) (2, 6) rfl)
  | 5, 0, _, _, _ => exact hflipV _ (hmem_at 7 (by decide) (1, 0) rfl)
  | 5, 1, _, _, _ => exact hflipV _ (hmem_at 8 (by decide) (1, 1) rfl)
  | 5, 2, _, _, _ => exact hflipV _ (hmem_at 9 (by decide) (1, 2) rfl)
  | 5, 3, _, _, _ => exact hflipV _ (hmem_at 10 (by decide) (1, 3) rfl)
  | 5, 4, _, _, _ => exact hflipV _ (hmem_at 11 (by decide) (1, 4) rfl)
  | 5, 5, _, _, _ => exact hflipV _ (hmem_at 12 (by decide) (1, 5) rfl)
  | 5, 6, _, _, _ => exact hflipV _ (hmem_at 13 (by decide) (1, 6) rfl)
  | 6, 0, _, _, _ => exact hflipV _ (hmem_at 0 (by decide) (0, 0) rfl)
  | 6, 1, _, _, _ => exact hflipV _ (hmem_at 1 (by decide) (0, 1) rfl)
  | 6, 2, _, _, _ => exact hflipV _ (hmem_at 2 (by decide) (0, 2) rfl)
  | 6, 3, _, _, _ => exact hflipV _ (hmem_at 3 (by decide) (0, 3) rfl)
  | 6, 4, _, _, _ => exact hflipV _ (hmem_at 4 (by decide) (0, 4) rfl)
  | 6, 5, _, _, _ => exact hflipV _ (hmem_at 5 (by decide) (0, 5) rfl)
  | 6, 6, _, _, _ => exact hflipV _ (hmem_at 6 (by decide) (0, 6) rfl)
  | r + 7, _, hr, _, _ => omega
  | _, c + 7, _, hc, _ => omega

theorem not_whiteWin : ¬ WhiteWin 7 (3, 2) := by
  intro hw
  cases hw with
  | now hwin _ => exact not_wonBy_single (3, 2) .black .white hwin
  | step_target m _ hm hnext =>
    have hne : (m.1.val, m.2.val) ≠ (3, 2) := by
      intro he
      have hm_eq : m = (3, 2) := Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
      subst hm_eq
      rw [Board.set_self] at hm; cases hm
    exact all_replies m.1.val m.2.val m.1.isLt m.2.isLt hne hnext

end Wuziqi.SevenBySeven.B32
