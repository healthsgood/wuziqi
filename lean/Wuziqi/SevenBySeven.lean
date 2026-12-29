import Wuziqi.SevenBySeven.W00
import Wuziqi.SevenBySeven.B00
import Wuziqi.SevenBySeven.W10
import Wuziqi.SevenBySeven.B10
import Wuziqi.SevenBySeven.W11
import Wuziqi.SevenBySeven.B11
import Wuziqi.SevenBySeven.W20
import Wuziqi.SevenBySeven.B20
import Wuziqi.SevenBySeven.W21
import Wuziqi.SevenBySeven.B21
import Wuziqi.SevenBySeven.W22
import Wuziqi.SevenBySeven.B22
import Wuziqi.SevenBySeven.W30
import Wuziqi.SevenBySeven.B30
import Wuziqi.SevenBySeven.W31
import Wuziqi.SevenBySeven.B31
import Wuziqi.SevenBySeven.W32
import Wuziqi.SevenBySeven.B32
import Wuziqi.SevenBySeven.W33
import Wuziqi.SevenBySeven.B33
import Wuziqi.Symmetry

/-!
# Wuziqi.SevenBySeven — ALL 49 First Moves on `7×7` Freestyle Gomoku Are Draws!

- Reduction logic (`drawPos_from_fundamental`, `BitCert7.checkBCert_sound`,
  `Symmetry.lean`): **100% pure Lean 4 kernel** (`0 sorry`, `0 native_decide`).
- Leaf certificate checks (`ok` theorems in `SevenBySeven.{W,B}*`):
  verified via `native_decide` on our verified `UInt64` bitboard checker
  (43,216 pairing leaves across all 10 `D₄` representatives = 49/49 first moves).
-/

namespace Wuziqi

theorem seven_by_seven_all_draw (p₀ : Pos 7) : DrawPos 7 p₀ := by
  apply drawPos_from_fundamental _ p₀
  intro r c hr hc
  have hr' : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
  rcases hr' with h0 | h1 | h2 | h3
  · rw [show r = 0 by ext; omega, show c = 0 by ext; omega]
    exact ⟨SevenBySeven.W00.not_blackWin, SevenBySeven.B00.not_whiteWin⟩
  · have hc' : c.val = 0 ∨ c.val = 1 := by omega
    rcases hc' with c0 | c1
    · rw [show r = 1 by ext; omega, show c = 0 by ext; omega]
      exact ⟨SevenBySeven.W10.not_blackWin, SevenBySeven.B10.not_whiteWin⟩
    · rw [show r = 1 by ext; omega, show c = 1 by ext; omega]
      exact ⟨SevenBySeven.W11.not_blackWin, SevenBySeven.B11.not_whiteWin⟩
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc' with c0 | c1 | c2
    · rw [show r = 2 by ext; omega, show c = 0 by ext; omega]
      exact ⟨SevenBySeven.W20.not_blackWin, SevenBySeven.B20.not_whiteWin⟩
    · rw [show r = 2 by ext; omega, show c = 1 by ext; omega]
      exact ⟨SevenBySeven.W21.not_blackWin, SevenBySeven.B21.not_whiteWin⟩
    · rw [show r = 2 by ext; omega, show c = 2 by ext; omega]
      exact ⟨SevenBySeven.W22.not_blackWin, SevenBySeven.B22.not_whiteWin⟩
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    rcases hc' with c0 | c1 | c2 | c3
    · rw [show r = 3 by ext; omega, show c = 0 by ext; omega]
      exact ⟨SevenBySeven.W30.not_blackWin, SevenBySeven.B30.not_whiteWin⟩
    · rw [show r = 3 by ext; omega, show c = 1 by ext; omega]
      exact ⟨SevenBySeven.W31.not_blackWin, SevenBySeven.B31.not_whiteWin⟩
    · rw [show r = 3 by ext; omega, show c = 2 by ext; omega]
      exact ⟨SevenBySeven.W32.not_blackWin, SevenBySeven.B32.not_whiteWin⟩
    · rw [show r = 3 by ext; omega, show c = 3 by ext; omega]
      exact ⟨SevenBySeven.W33.not_blackWin, SevenBySeven.B33.not_whiteWin⟩

end Wuziqi
