import Wuziqi.EightByEightPure.W00
import Wuziqi.EightByEightPure.W10
import Wuziqi.EightByEightPure.W11
import Wuziqi.EightByEightPure.W20
import Wuziqi.EightByEightPure.W21
import Wuziqi.EightByEightPure.W22
import Wuziqi.EightByEightPure.W30
import Wuziqi.EightByEightPure.W31
import Wuziqi.EightByEightPure.W32
import Wuziqi.EightByEightPure.W33
import Wuziqi.StrategySteal

/-!
# Wuziqi.EightByEightPure — PURE LEAN 4 KERNEL Proof of `∃ p₀ : Pos 8, DrawPos 8 p₀`!

Combines **pure-kernel** `BitCert8Nat` (`W00`) and `BitCert8Cover` (`W10..W33`, `ValidCover`
set-cover compression) across all 10 `D₄` lower-triangular White-defends representatives
with `StrategySteal.exists_drawPos_of_fund_not_blackWin`.

**0 `sorry`, 0 `native_decide`!** Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

namespace Wuziqi

theorem exists_drawPos_8x8_pure : ∃ p₀ : Pos 8, DrawPos 8 p₀ := by
  apply exists_drawPos_of_fund_not_blackWin (by decide)
  intro r c hr hc
  have hr' : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
  rcases hr' with h0 | h1 | h2 | h3
  · rw [show r = 0 by ext; omega, show c = 0 by ext; omega]; exact EightByEightPure.W00.not_blackWin
  · have hc' : c.val = 0 ∨ c.val = 1 := by omega
    rcases hc' with c0 | c1
    · rw [show r = 1 by ext; omega, show c = 0 by ext; omega]; exact EightByEightPure.W10.not_blackWin
    · rw [show r = 1 by ext; omega, show c = 1 by ext; omega]; exact EightByEightPure.W11.not_blackWin
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc' with c0 | c1 | c2
    · rw [show r = 2 by ext; omega, show c = 0 by ext; omega]; exact EightByEightPure.W20.not_blackWin
    · rw [show r = 2 by ext; omega, show c = 1 by ext; omega]; exact EightByEightPure.W21.not_blackWin
    · rw [show r = 2 by ext; omega, show c = 2 by ext; omega]; exact EightByEightPure.W22.not_blackWin
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    rcases hc' with c0 | c1 | c2 | c3
    · rw [show r = 3 by ext; omega, show c = 0 by ext; omega]; exact EightByEightPure.W30.not_blackWin
    · rw [show r = 3 by ext; omega, show c = 1 by ext; omega]; exact EightByEightPure.W31.not_blackWin
    · rw [show r = 3 by ext; omega, show c = 2 by ext; omega]; exact EightByEightPure.W32.not_blackWin
    · rw [show r = 3 by ext; omega, show c = 3 by ext; omega]; exact EightByEightPure.W33.not_blackWin

end Wuziqi
