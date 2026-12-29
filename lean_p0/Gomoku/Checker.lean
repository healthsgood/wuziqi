import Gomoku.Traverse
import Gomoku.Parse

namespace Gomoku.GKPC

def runCheck (C : Certificate) (fuel cacheSize : Nat) : Bool :=
  rootTest C &&
  match dfs C fuel [⟨C.root, pack C.board, 225⟩]
      (Array.replicate C.nodes.size none) (newCache cacheSize) with
  | none => false
  | some z => z.all Option.isSome

theorem runCheck_sound {C : Certificate} {fuel cacheSize : Nat} (syntaxOK : C.WF)
    (pass : runCheck C fuel cacheSize = true) : ∃ Z, Accepted C Z := by
  unfold runCheck at pass
  obtain ⟨root,full⟩ := Bool.and_eq_true_iff.mp pass
  split at full
  · contradiction
  · rename_i z traversed
    obtain ⟨size,visit⟩ := dfs_sound Array.size_replicate (init_ok cacheSize)
      (.push (pack_ok C.board) .nil) traversed
    rw [replicate_ok] at visit
    exact ⟨interpret z, syntaxOK, (rootTest_ok _).mp root, visit,
      fun i hi => all_ok full i (by rwa [size])⟩

-- 每个显式引用至少两字节。另留根任务及最终空栈两步，耗尽步数只会拒绝。
def check (b : ByteArray) (cacheSize := 524288) : Bool :=
  match parse b with
  | none => false
  | some c => runCheck c (b.size + 2) cacheSize

theorem check_sound {b : ByteArray} {n : Nat} (pass : check b n = true) :
    ∃ C Z, parse b = some C ∧ Accepted C Z := by
  unfold check at pass
  split at pass
  · contradiction
  · rename_i c decoded
    obtain ⟨Z,h⟩ := runCheck_sound (parse_wf decoded) pass
    exact ⟨c,Z,decoded,h⟩

def checkClassP0 (w p0 : Cell) (b : ByteArray) : Bool :=
  match parse b with
  | none => false
  | some c => classP0Test c w p0 && runCheck c (b.size + 2) 524288

theorem checkClassP0_sound {w p0 : Cell} {b : ByteArray} (pass : checkClassP0 w p0 b = true) :
    ∃ C Z, parse b = some C ∧ Accepted C Z ∧ MatchesClassP0 C w p0 := by
  unfold checkClassP0 at pass
  split at pass
  · contradiction
  · rename_i c decoded
    obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨Z, h⟩ := runCheck_sound (parse_wf decoded) hr
    exact ⟨c, Z, decoded, h, classP0Test_ok hc⟩

def verifiedCheckP0 (w p0 : Cell) (b : ByteArray) : Bool := decide (checkClassP0 w p0 b = true)

theorem verifiedCheckP0_sound {w p0 : Cell} {b : ByteArray} (pass : verifiedCheckP0 w p0 b = true) :
    ∃ C Z, parse b = some C ∧ Accepted C Z ∧ MatchesClassP0 C w p0 :=
  checkClassP0_sound (of_decide_eq_true pass)

theorem verifiedClassP0_bound {w p0 : Cell} {b : ByteArray} (pass : verifiedCheckP0 w p0 b = true) :
    ∃ d, d ≤ 225 ∧ BW (classRootP0 w p0) d := by
  obtain ⟨_, _, _, ok, root⟩ := verifiedCheckP0_sound pass
  exact classP0_bound ok root

end Gomoku.GKPC
