import Wuziqi.SevenBySevenPure.W00
import Wuziqi.SevenBySevenPure.W10
import Wuziqi.SevenBySevenPure.W11
import Wuziqi.SevenBySevenPure.W20
import Wuziqi.SevenBySevenPure.W21
import Wuziqi.SevenBySevenPure.W22
import Wuziqi.SevenBySevenPure.W30
import Wuziqi.SevenBySevenPure.W31
import Wuziqi.SevenBySevenPure.W32
import Wuziqi.SevenBySevenPure.W33
import Wuziqi.StrategySteal

/-!
# Wuziqi.SevenBySevenPure — PURE LEAN 4 KERNEL Proof of `∃ p₀ : Pos 7, DrawPos 7 p₀`!

Combines **pure-kernel** `BitCert7Pure` (10 `D₄` White-defends reps, checked with `by rfl`!)
with `StrategySteal.exists_drawPos_of_fund_not_blackWin`.
**0 `sorry`, 0 `native_decide`!** Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

namespace Wuziqi

theorem exists_drawPos_7x7_pure : ∃ p₀ : Pos 7, DrawPos 7 p₀ := by
  apply exists_drawPos_of_fund_not_blackWin (by decide)
  intro r c hr hc
  have hr' : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
  rcases hr' with h0 | h1 | h2 | h3
  · rw [show r = 0 by ext; omega, show c = 0 by ext; omega]; exact SevenBySevenPure.W00.not_blackWin
  · have hc' : c.val = 0 ∨ c.val = 1 := by omega
    rcases hc' with c0 | c1
    · rw [show r = 1 by ext; omega, show c = 0 by ext; omega]; exact SevenBySevenPure.W10.not_blackWin
    · rw [show r = 1 by ext; omega, show c = 1 by ext; omega]; exact SevenBySevenPure.W11.not_blackWin
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc' with c0 | c1 | c2
    · rw [show r = 2 by ext; omega, show c = 0 by ext; omega]; exact SevenBySevenPure.W20.not_blackWin
    · rw [show r = 2 by ext; omega, show c = 1 by ext; omega]; exact SevenBySevenPure.W21.not_blackWin
    · rw [show r = 2 by ext; omega, show c = 2 by ext; omega]; exact SevenBySevenPure.W22.not_blackWin
  · have hc' : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    rcases hc' with c0 | c1 | c2 | c3
    · rw [show r = 3 by ext; omega, show c = 0 by ext; omega]; exact SevenBySevenPure.W30.not_blackWin
    · rw [show r = 3 by ext; omega, show c = 1 by ext; omega]; exact SevenBySevenPure.W31.not_blackWin
    · rw [show r = 3 by ext; omega, show c = 2 by ext; omega]; exact SevenBySevenPure.W32.not_blackWin
    · rw [show r = 3 by ext; omega, show c = 3 by ext; omega]; exact SevenBySevenPure.W33.not_blackWin

end Wuziqi
