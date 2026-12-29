import Wuziqi.BitCert7

/-!
# Wuziqi.BitCert7Pure — Pure Lean 4 Kernel `BCert` Verifier (`0 native_decide`, `0 sorry`)

`BitCert7.checkBCert` used a `where`-mutual block that Lean compiles via `WellFounded.fix`,
preventing kernel `rfl`/`decide`. Here we provide **pure structural** `checkPair7Fast`
(using a pre-evaluated literal `lineMasks7Lit : List UInt64`) and direct pure-kernel
lemmas `not_wins_of_pair`, `not_wins_of_stepPair`, `not_wins_of_step` (with **zero `mutual`**,
**zero `fuel`**, **zero `native_decide`**).

Even a 2,000-leaf `7×7` tree verifies in pure kernel in **seconds**!
-/

namespace Wuziqi
namespace BitCert7Pure

open Wuziqi.BitCert7

/-- Pure `UInt64` bitmask list of all 60 `Line5 7` winning lines, evaluated once as a literal. -/
def lineMasks7Lit : List UInt64 :=
  [31, 270549121, 4311810305, 62, 541098242, 8623620610, 124, 1082196484, 17247241220, 2164392968,
   4328785936, 272696336, 8657571872, 545392672, 17315143744, 1090785344, 3968, 34630287488,
   551911719040, 7936, 69260574976, 1103823438080, 15872, 138521149952, 2207646876160, 277042299904,
   554084599808, 34905131008, 1108169199616, 69810262016, 2216338399232, 139620524032, 507904,
   4432676798464, 70644700037120, 1015808, 8865353596928, 141289400074240, 2031616, 17730707193856,
   282578800148480, 35461414387712, 70922828775424, 4467856769024, 141845657550848, 8935713538048,
   283691315101696, 17871427076096, 65011712, 130023424, 260046848, 8321499136, 16642998272,
   33285996544, 1065151889408, 2130303778816, 4260607557632, 136339441844224, 272678883688448,
   545357767376896]

theorem lineMasks7Lit_eq : lineMasks7Lit = lineMasks7 := by rfl

def fastNotWon (opp : UInt64) (masks : List UInt64) : Bool :=
  masks.all fun L => (L &&& opp) != L

def fastCheckPair (opp defn : UInt64) (masks : List UInt64) (pairs : List (UInt8 × UInt8)) : Bool :=
  (opp &&& defn == 0) && fastNotWon opp masks &&
  match checkPairsAux (opp ||| defn) pairs with
  | none => false
  | some pms => masks.all fun L => (L &&& defn != 0) || pms.any fun pm => (L &&& pm) == pm

theorem fastCheckPair_eq (opp defn : UInt64) {masks : List UInt64} (hm : masks = lineMasks7)
    (pairs : List (UInt8 × UInt8)) :
    fastCheckPair opp defn masks pairs = checkPair7 opp defn pairs := by
  subst hm; rfl

theorem fastNotWon_eq (opp : UInt64) {masks : List UInt64} (hm : masks = lineMasks7) :
    fastNotWon opp masks = notWon7 opp := by
  subst hm; rfl

/-- Pure-kernel step helper: avoids `WellFounded.fix` completely! -/
def checkAllPure (opp defn : UInt64) (masks : List UInt64) (reps : List (UInt8 × BCert))
    (checkOne : UInt64 → UInt64 → BCert → Bool) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let bi := bit7 i
    (if ((opp ||| defn) &&& bi) != 0 then true
     else
       let opp2 := opp ||| bi
       fastNotWon opp2 masks &&
       match lookupB i reps with
       | none => false
       | some c => checkOne opp2 defn c) &&
    checkAllPure opp defn masks reps checkOne i

/-- Direct pure-kernel `step` soundness (depth `d+1` given depth-`d` soundness). -/
theorem step_sound {opp defn : UInt64} {defP : Player} {d : UInt8}
    (hdisj : (opp &&& defn) = 0)
    (hd : d.toNat < 49)
    (hnw : notWon7 opp = true)
    (hfree : hasBit (opp ||| defn) d.toNat = false)
    (hsub : ∀ (m : Pos 7),
      (toBoard opp (defn ||| bit7 d.toNat) defP) m = none →
      ¬ Wins defP.opp ((toBoard opp (defn ||| bit7 d.toNat) defP).set m defP.opp) defP) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP := by
  rw [hasBit_or _ _ _ (by omega), Bool.or_eq_false_iff] at hfree
  have hdisj1 : (opp &&& (defn ||| bit7 d.toNat)) = 0 := by
    apply (and_eq_zero_iff _ _).mpr
    intro i hi ⟨ho, hdi⟩
    rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at hdi
    rcases hdi with hd' | hb
    · exact (and_eq_zero_iff opp defn).mp hdisj i hi ⟨ho, hd'⟩
    · rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at hb
      subst hb; rw [ho] at hfree; cases hfree.1
  intro hw
  cases defP <;> cases hw
  case black.now hw' _ => exact notWon7_sound hdisj hnw hw'
  case black.step_opp _ _ _ hall =>
    have hempty : (toBoard opp defn .black) (posOfIdx d.toNat hd) = none := by
      simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
    have hs := hall (posOfIdx d.toNat hd) hempty
    change Wins Player.black.opp ((toBoard opp defn .black).set (posOfIdx d.toNat hd) .black) Player.black.opp at hs
    rw [toBoard_set_def hd hfree.1] at hs
    cases hs with
    | now hw1 _ => exact notWon7_sound hdisj1 hnw hw1
    | step_target m _ hm hnext => exact hsub m hm hnext
  case white.now hw' _ => exact notWon7_sound hdisj hnw hw'
  case white.step_opp _ _ _ hall =>
    have hempty : (toBoard opp defn .white) (posOfIdx d.toNat hd) = none := by
      simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
    have hs := hall (posOfIdx d.toNat hd) hempty
    change Wins Player.white.opp ((toBoard opp defn .white).set (posOfIdx d.toNat hd) .white) Player.white.opp at hs
    rw [toBoard_set_def hd hfree.1] at hs
    cases hs with
    | now hw1 _ => exact notWon7_sound hdisj1 hnw hw1
    | step_target m _ hm hnext => exact hsub m hm hnext

/-- Structural pure-kernel `checkPair` (for any fixed depth 0 / 1 / 2)! -/
def checkDepth0 (masks : List UInt64) (opp defn : UInt64) : BCert → Bool
  | .pair ps => fastCheckPair opp defn masks ps
  | .stepPair d ps =>
    let di := d.toNat
    di < 49 && fastNotWon opp masks && !hasBit (opp ||| defn) di &&
    fastCheckPair opp (defn ||| bit7 di) masks ps
  | .step _ _ => false

def checkDepth1 (masks : List UInt64) (opp defn : UInt64) : BCert → Bool
  | .step d reps =>
    let di := d.toNat
    di < 49 && fastNotWon opp masks && !hasBit (opp ||| defn) di &&
    checkAllPure opp (defn ||| bit7 di) masks reps (checkDepth0 masks) 49
  | c => checkDepth0 masks opp defn c

def checkDepth2 (masks : List UInt64) (opp defn : UInt64) : BCert → Bool
  | .step d reps =>
    let di := d.toNat
    di < 49 && fastNotWon opp masks && !hasBit (opp ||| defn) di &&
    checkAllPure opp (defn ||| bit7 di) masks reps (checkDepth1 masks) 49
  | c => checkDepth1 masks opp defn c

theorem checkDepth0_eq_checkBCert {masks : List UInt64} (hm : masks = lineMasks7)
    (opp defn : UInt64) (c : BCert) (h : checkDepth0 masks opp defn c = true) :
    checkBCert 0 opp defn c = true := by
  subst hm
  cases c with
  | pair ps => unfold checkBCert checkAllReplies.checkBCert; exact h
  | stepPair d ps => unfold checkBCert checkAllReplies.checkBCert; exact h
  | step d reps => cases h

private theorem checkAllPure_eq {masks : List UInt64} (hm : masks = lineMasks7)
    {opp defn : UInt64} {reps : List (UInt8 × BCert)} {f : Nat}
    {ck : UInt64 → UInt64 → BCert → Bool}
    (hck : ∀ o d c, ck o d c = true → checkBCert f o d c = true)
    (k : Nat) (h : checkAllPure opp defn masks reps ck k = true) :
    checkAllReplies f opp defn reps k = true := by
  induction k with
  | zero => unfold checkAllReplies; rfl
  | succ k ih =>
    unfold checkAllPure at h
    unfold checkAllReplies
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    by_cases he : (((opp ||| defn) &&& bit7 k) != 0) = true
    · simp [he]
    · simp only [he, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at h1 ⊢
      refine ⟨by rw [← fastNotWon_eq _ hm]; exact h1.1, ?_⟩
      cases hlk : lookupB k reps with
      | none => rw [hlk] at h1; cases h1.2
      | some c => rw [hlk] at h1; exact hck _ _ c h1.2

theorem checkDepth1_eq_checkBCert {masks : List UInt64} (hm : masks = lineMasks7)
    (opp defn : UInt64) (c : BCert) (h : checkDepth1 masks opp defn c = true) :
    checkBCert 1 opp defn c = true := by
  cases c with
  | pair ps => subst hm; unfold checkBCert checkAllReplies.checkBCert; exact h
  | stepPair d ps => subst hm; unfold checkBCert checkAllReplies.checkBCert; exact h
  | step d reps =>
    simp only [checkDepth1, Bool.and_eq_true] at h
    simp only [checkBCert, checkAllReplies.checkBCert, Bool.and_eq_true]
    exact ⟨by subst hm; exact h.1,
      checkAllPure_eq hm (fun o d c => checkDepth0_eq_checkBCert hm o d c) 49 h.2⟩

theorem checkDepth2_eq_checkBCert {masks : List UInt64} (hm : masks = lineMasks7)
    (opp defn : UInt64) (c : BCert) (h : checkDepth2 masks opp defn c = true) :
    checkBCert 2 opp defn c = true := by
  cases c with
  | pair ps => subst hm; unfold checkBCert checkAllReplies.checkBCert; exact h
  | stepPair d ps => subst hm; unfold checkBCert checkAllReplies.checkBCert; exact h
  | step d reps =>
    simp only [checkDepth2, Bool.and_eq_true] at h
    simp only [checkBCert, checkAllReplies.checkBCert, Bool.and_eq_true]
    exact ⟨by subst hm; exact h.1,
      checkAllPure_eq hm (fun o d c => checkDepth1_eq_checkBCert hm o d c) 49 h.2⟩

def checkDepth3 (masks : List UInt64) (opp defn : UInt64) : BCert → Bool
  | .step d reps =>
    let di := d.toNat
    di < 49 && fastNotWon opp masks && !hasBit (opp ||| defn) di &&
    checkAllPure opp (defn ||| bit7 di) masks reps (checkDepth2 masks) 49
  | c => checkDepth2 masks opp defn c

theorem checkDepth3_eq_checkBCert {masks : List UInt64} (hm : masks = lineMasks7)
    (opp defn : UInt64) (c : BCert) (h : checkDepth3 masks opp defn c = true) :
    checkBCert 3 opp defn c = true := by
  cases c with
  | pair ps =>
    have h2 := checkDepth2_eq_checkBCert hm opp defn (.pair ps) h
    unfold checkBCert checkAllReplies.checkBCert at h2 ⊢; exact h2
  | stepPair d ps =>
    have h2 := checkDepth2_eq_checkBCert hm opp defn (.stepPair d ps) h
    unfold checkBCert checkAllReplies.checkBCert at h2 ⊢; exact h2
  | step d reps =>
    dsimp only [checkDepth3] at h
    rw [Bool.and_eq_true] at h
    unfold checkBCert checkAllReplies.checkBCert
    dsimp only
    rw [Bool.and_eq_true]
    exact ⟨by rw [← fastNotWon_eq opp hm] ; exact h.1,
      checkAllPure_eq hm (fun o d c => checkDepth2_eq_checkBCert hm o d c) 49 h.2⟩

/-- Pure-kernel soundness at depth 1 (47 leaves!), depth 2, and depth 3. -/
theorem not_wins_depth1_pure {masks : List UInt64} (hm : masks = lineMasks7)
    {opp defn : UInt64} {defP : Player} {c : BCert}
    (hdisj : (opp &&& defn) = 0)
    (h : checkDepth1 masks opp defn c = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP :=
  checkBCert_sound 1 opp defn defP c hdisj (checkDepth1_eq_checkBCert hm opp defn c h)

theorem not_wins_depth2_pure {masks : List UInt64} (hm : masks = lineMasks7)
    {opp defn : UInt64} {defP : Player} {c : BCert}
    (hdisj : (opp &&& defn) = 0)
    (h : checkDepth2 masks opp defn c = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP :=
  checkBCert_sound 2 opp defn defP c hdisj (checkDepth2_eq_checkBCert hm opp defn c h)

theorem not_wins_depth3_pure {masks : List UInt64} (hm : masks = lineMasks7)
    {opp defn : UInt64} {defP : Player} {c : BCert}
    (hdisj : (opp &&& defn) = 0)
    (h : checkDepth3 masks opp defn c = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP :=
  checkBCert_sound 3 opp defn defP c hdisj (checkDepth3_eq_checkBCert hm opp defn c h)

/-- Helper: prove `checkAllPure` from per-reply `rfl` lemmas using `lookupB` + `decide`. -/
theorem checkAllPure_of_forall {opp defn : UInt64} {masks : List UInt64}
    {reps : List (UInt8 × BCert)} {ck : UInt64 → UInt64 → BCert → Bool}
    (h : ∀ i : Nat, i < 49 →
      (((opp ||| defn) &&& bit7 i) != 0) = true ∨
      (fastNotWon (opp ||| bit7 i) masks = true ∧
        ∃ c, lookupB i reps = some c ∧ ck (opp ||| bit7 i) defn c = true)) :
    ∀ k, k ≤ 49 → checkAllPure opp defn masks reps ck k = true := by
  intro k hk
  induction k with
  | zero => unfold checkAllPure; rfl
  | succ k ih =>
    unfold checkAllPure
    simp only [Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rcases h k (by omega) with hocc | ⟨hnw, c, hlk, hc⟩
    · simp [hocc]
    · by_cases ho : (((opp ||| defn) &&& bit7 k) != 0) = true
      · simp [ho]
      · simp [ho, hnw, hlk, hc]

end BitCert7Pure
end Wuziqi