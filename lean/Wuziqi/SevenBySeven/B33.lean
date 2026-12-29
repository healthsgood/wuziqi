import Wuziqi.BitCert7
import Wuziqi.Symmetry

namespace Wuziqi.SevenBySeven.B33

open Wuziqi.BitCert7



def certs : List (UInt8 × BCert) := [
  (0, .stepPair 23 [(2,3),(14,21),(10,34),(4,22),(38,46),(15,29),(16,17),(9,25),(18,32),(7,8),(11,12),(20,44),(13,27),(41,48),(45,47),(42,43),(19,37),(39,40),(26,33),(30,31),(35,36)]),
  (1, .stepPair 25 [(2,3),(15,22),(16,23),(4,10),(26,34),(31,39),(17,18),(11,29),(8,9),(12,13),(19,33),(30,32),(20,27),(38,44),(14,46),(36,37),(40,41),(43,45),(47,48),(21,28)]),
  (2, .stepPair 23 [(3,4),(10,34),(22,28),(14,21),(38,46),(15,29),(16,17),(30,31),(9,25),(18,32),(7,8),(11,12),(19,37),(26,33),(20,44),(13,27),(41,48),(39,40),(35,36),(45,47),(42,43)]),
  (3, .stepPair 18 [(2,4),(16,23),(10,28),(7,21),(9,11),(17,29),(25,33),(15,31),(30,32),(1,8),(22,36),(19,37),(5,12),(26,40),(38,39),(14,46),(35,42),(20,44),(43,45),(47,48),(27,34)]),
  (8, .stepPair 31 [(15,22),(4,28),(2,3),(14,21),(16,17),(23,30),(38,46),(11,29),(18,32),(26,34),(20,44),(13,27),(41,48),(45,47),(42,43),(9,10),(25,33),(19,40),(5,12),(37,39)]),
  (9, .stepPair 23 [(17,33),(12,26),(10,11),(2,34),(40,47),(30,31),(1,3),(5,6),(13,27),(19,37),(16,18),(25,32),(4,28),(41,48),(38,39),(20,44),(45,46),(14,22),(7,21),(35,42),(15,29)]),
  (10, .stepPair 25 [(2,26),(1,3),(5,6),(19,33),(15,22),(4,28),(17,18),(11,29),(8,9),(12,13),(16,23),(20,27),(31,39),(30,32),(38,44),(14,46),(7,21),(35,42),(36,37),(40,41),(43,45),(47,48)]),
  (16, .stepPair 18 [(23,30),(4,28),(31,32),(15,39),(2,3),(7,21),(35,42),(11,17),(8,10),(22,29),(12,13),(19,37),(36,38),(14,46),(40,41),(26,33),(9,25),(20,44),(27,34),(43,45),(47,48)]),
  (17, .stepPair 18 [(9,25),(16,23),(11,29),(8,10),(12,13),(15,22),(4,28),(31,39),(19,37),(30,32),(26,33),(14,46),(7,21),(35,42),(36,38),(20,44),(40,41),(27,34),(43,45),(47,48),(2,3)])
]

def checkList : List (UInt8 × BCert) → Bool
  | [] => true
  | (wi, c) :: rest =>
    let w := wi.toNat
    (w < 49 && w != 24 && checkBCert 0 (bit7 w) (bit7 24) c) && checkList rest

theorem ok : checkList certs = true := by native_decide

private theorem checkList_sound : ∀ (l : List (UInt8 × BCert)) (wi : UInt8) (c : BCert),
    checkList l = true → (wi, c) ∈ l →
    wi.toNat < 49 ∧ wi.toNat ≠ 24 ∧ checkBCert 0 (bit7 wi.toNat) (bit7 24) c = true := by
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

private theorem base_board (wi : Nat) (hwi : wi < 49) (_hne : wi ≠ 24) :
    toBoard (bit7 wi) (bit7 24) .black =
      (Board.empty.set (3, 3) .black).set (posOfIdx wi hwi) .white := by
  have he : toBoard 0 0 .black = Board.empty := by
    funext p; simp [toBoard, hasBit_zero _ (Nat.lt_trans (idx7_lt p) (by omega)), Board.empty]
  have hs1 := toBoard_set_def (opp := 0) (defn := 0) (defP := .black) (i := 24) (by omega)
    (hasBit_zero _ (by omega))
  simp only [UInt64.zero_or] at hs1
  have hs2 := toBoard_set_opp (opp := 0) (defn := bit7 24) (defP := .black) (i := wi) hwi
  simp only [UInt64.zero_or, Player.opp] at hs2
  rw [← hs2, ← hs1, he]; rfl

private theorem listed_ok (wi : UInt8) (c : BCert) (hmem : (wi, c) ∈ certs) :
    ∀ hwi : wi.toNat < 49, ¬ Wins .white
      ((Board.empty.set (3, 3) .black).set (posOfIdx wi.toNat hwi) .white) .black := by
  intro hwi
  obtain ⟨_, hne, hchk⟩ := checkList_sound certs wi c ok hmem
  have hdisj : (bit7 wi.toNat &&& bit7 24) = 0 := by
    apply (and_eq_zero_iff _ _).mpr
    intro i hi ⟨h1, h2⟩
    rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at h1 h2
    exact hne (by omega)
  have h := checkBCert_sound 0 (bit7 wi.toNat) (bit7 24) .black c hdisj hchk
  rwa [base_board wi.toNat hwi hne] at h

private theorem all_replies (r c : Nat) (hr : r < 7) (hc : c < 7) (hne : (r, c) ≠ (3, 3)) :
    ¬ Wins .white ((Board.empty.set (3, 3) .black).set (⟨r, hr⟩, ⟨c, hc⟩) .white) .black := by
  have hflipV : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set (⟨6 - w.1.val, by omega⟩, w.2) .white) .black →
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    have h2 := ((flipHSym 7).wins_applyBoard_iff .white _ .black).mpr h1
    have h3 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr h2
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h3
    have hp1 : (transposeSym 7).f ((flipHSym 7).f ((transposeSym 7).f (3, 3))) = (3, 3) := by decide
    have hp2 : (transposeSym 7).f ((flipHSym 7).f ((transposeSym 7).f w)) = (⟨6 - w.1.val, by omega⟩, w.2) := by
      rcases w with ⟨wr, wc⟩; exact Prod.ext (Fin.ext (by dsimp [transposeSym, flipHSym])) rfl
    rw [hp1, hp2] at h3; exact h3
  have hflipH : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set (w.1, ⟨6 - w.2.val, by omega⟩) .white) .black →
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((flipHSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h1
    have hp1 : (flipHSym 7).f (3, 3) = (3, 3) := by decide
    have hp2 : (flipHSym 7).f w = (w.1, ⟨6 - w.2.val, by omega⟩) := by
      rcases w with ⟨wr, wc⟩; exact Prod.ext rfl (Fin.ext (by dsimp [flipHSym]))
    rw [hp1, hp2] at h1; exact h1
  have htrans : ∀ (w : Pos 7),
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set (w.2, w.1) .white) .black →
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set w .white) .black := by
    intro w hw hw'
    apply hw
    have h1 := ((transposeSym 7).wins_applyBoard_iff .white _ .black).mpr hw'
    simp only [InvSym.applyBoard_set, InvSym.applyBoard_empty] at h1
    have hp1 : (transposeSym 7).f (3, 3) = (3, 3) := by decide
    have hp2 : (transposeSym 7).f w = (w.2, w.1) := by
      rcases w with ⟨wr, wc⟩; rfl
    rw [hp1, hp2] at h1; exact h1
  have hmem_at : ∀ (k : Nat) (hk : k < certs.length) (p : Pos 7),
      posOfIdx (certs[k]'hk).1.toNat (checkList_sound certs _ _ ok (List.getElem_mem hk)).1 = p →
      ¬ Wins .white ((Board.empty.set (3, 3) .black).set p .white) .black := by
    intro k hk p hp; subst hp
    exact listed_ok (certs[k]'hk).1 (certs[k]'hk).2 (List.getElem_mem hk) _
  match r, c, hr, hc, hne with
  | 0, 0, _, _, _ => exact hmem_at 0 (by decide) (0, 0) rfl
  | 0, 1, _, _, _ => exact hmem_at 1 (by decide) (0, 1) rfl
  | 0, 2, _, _, _ => exact hmem_at 2 (by decide) (0, 2) rfl
  | 0, 3, _, _, _ => exact hmem_at 3 (by decide) (0, 3) rfl
  | 0, 4, _, _, _ => exact hflipH _ (hmem_at 2 (by decide) (0, 2) rfl)
  | 0, 5, _, _, _ => exact hflipH _ (hmem_at 1 (by decide) (0, 1) rfl)
  | 0, 6, _, _, _ => exact hflipH _ (hmem_at 0 (by decide) (0, 0) rfl)
  | 1, 0, _, _, _ => exact htrans _ (hmem_at 1 (by decide) (0, 1) rfl)
  | 1, 1, _, _, _ => exact hmem_at 4 (by decide) (1, 1) rfl
  | 1, 2, _, _, _ => exact hmem_at 5 (by decide) (1, 2) rfl
  | 1, 3, _, _, _ => exact hmem_at 6 (by decide) (1, 3) rfl
  | 1, 4, _, _, _ => exact hflipH _ (hmem_at 5 (by decide) (1, 2) rfl)
  | 1, 5, _, _, _ => exact hflipH _ (hmem_at 4 (by decide) (1, 1) rfl)
  | 1, 6, _, _, _ => exact hflipH _ (htrans _ (hmem_at 1 (by decide) (0, 1) rfl))
  | 2, 0, _, _, _ => exact htrans _ (hmem_at 2 (by decide) (0, 2) rfl)
  | 2, 1, _, _, _ => exact htrans _ (hmem_at 5 (by decide) (1, 2) rfl)
  | 2, 2, _, _, _ => exact hmem_at 7 (by decide) (2, 2) rfl
  | 2, 3, _, _, _ => exact hmem_at 8 (by decide) (2, 3) rfl
  | 2, 4, _, _, _ => exact hflipH _ (hmem_at 7 (by decide) (2, 2) rfl)
  | 2, 5, _, _, _ => exact hflipH _ (htrans _ (hmem_at 5 (by decide) (1, 2) rfl))
  | 2, 6, _, _, _ => exact hflipH _ (htrans _ (hmem_at 2 (by decide) (0, 2) rfl))
  | 3, 0, _, _, _ => exact htrans _ (hmem_at 3 (by decide) (0, 3) rfl)
  | 3, 1, _, _, _ => exact htrans _ (hmem_at 6 (by decide) (1, 3) rfl)
  | 3, 2, _, _, _ => exact htrans _ (hmem_at 8 (by decide) (2, 3) rfl)
  | 3, 3, _, _, hne => exact absurd rfl hne
  | 3, 4, _, _, _ => exact hflipH _ (htrans _ (hmem_at 8 (by decide) (2, 3) rfl))
  | 3, 5, _, _, _ => exact hflipH _ (htrans _ (hmem_at 6 (by decide) (1, 3) rfl))
  | 3, 6, _, _, _ => exact hflipH _ (htrans _ (hmem_at 3 (by decide) (0, 3) rfl))
  | 4, 0, _, _, _ => exact htrans _ (hflipH _ (hmem_at 2 (by decide) (0, 2) rfl))
  | 4, 1, _, _, _ => exact htrans _ (hflipH _ (hmem_at 5 (by decide) (1, 2) rfl))
  | 4, 2, _, _, _ => exact hflipV _ (hmem_at 7 (by decide) (2, 2) rfl)
  | 4, 3, _, _, _ => exact hflipV _ (hmem_at 8 (by decide) (2, 3) rfl)
  | 4, 4, _, _, _ => exact hflipH _ (hflipV _ (hmem_at 7 (by decide) (2, 2) rfl))
  | 4, 5, _, _, _ => exact htrans _ (hflipH _ (hflipV _ (hmem_at 5 (by decide) (1, 2) rfl)))
  | 4, 6, _, _, _ => exact htrans _ (hflipH _ (hflipV _ (hmem_at 2 (by decide) (0, 2) rfl)))
  | 5, 0, _, _, _ => exact htrans _ (hflipH _ (hmem_at 1 (by decide) (0, 1) rfl))
  | 5, 1, _, _, _ => exact hflipV _ (hmem_at 4 (by decide) (1, 1) rfl)
  | 5, 2, _, _, _ => exact hflipV _ (hmem_at 5 (by decide) (1, 2) rfl)
  | 5, 3, _, _, _ => exact hflipV _ (hmem_at 6 (by decide) (1, 3) rfl)
  | 5, 4, _, _, _ => exact hflipH _ (hflipV _ (hmem_at 5 (by decide) (1, 2) rfl))
  | 5, 5, _, _, _ => exact hflipH _ (hflipV _ (hmem_at 4 (by decide) (1, 1) rfl))
  | 5, 6, _, _, _ => exact htrans _ (hflipH _ (hflipV _ (hmem_at 1 (by decide) (0, 1) rfl)))
  | 6, 0, _, _, _ => exact hflipV _ (hmem_at 0 (by decide) (0, 0) rfl)
  | 6, 1, _, _, _ => exact hflipV _ (hmem_at 1 (by decide) (0, 1) rfl)
  | 6, 2, _, _, _ => exact hflipV _ (hmem_at 2 (by decide) (0, 2) rfl)
  | 6, 3, _, _, _ => exact hflipV _ (hmem_at 3 (by decide) (0, 3) rfl)
  | 6, 4, _, _, _ => exact hflipH _ (hflipV _ (hmem_at 2 (by decide) (0, 2) rfl))
  | 6, 5, _, _, _ => exact hflipH _ (hflipV _ (hmem_at 1 (by decide) (0, 1) rfl))
  | 6, 6, _, _, _ => exact hflipH _ (hflipV _ (hmem_at 0 (by decide) (0, 0) rfl))
  | r + 7, _, hr, _, _ => omega
  | _, c + 7, _, hc, _ => omega

theorem not_whiteWin : ¬ WhiteWin 7 (3, 3) := by
  intro hw
  cases hw with
  | now hwin _ => exact not_wonBy_single (3, 3) .black .white hwin
  | step_target m _ hm hnext =>
    have hne : (m.1.val, m.2.val) ≠ (3, 3) := by
      intro he
      have hm_eq : m = (3, 3) := Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
      subst hm_eq
      rw [Board.set_self] at hm; cases hm
    exact all_replies m.1.val m.2.val m.1.isLt m.2.isLt hne hnext

end Wuziqi.SevenBySeven.B33
