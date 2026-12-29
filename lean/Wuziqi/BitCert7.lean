import Wuziqi.Spec
import Wuziqi.Pairing

/-!
# Wuziqi.BitCert7 — Verified `UInt64` Bitboard Checker for `7×7` Freestyle Gomoku

Since `7 × 7 = 49 ≤ 64`, every `7×7` board fits in two `UInt64` bitmasks `(opp, defn)`.
- `checkBCert`: fast `UInt64` checker (verifies all `43,216` `7×7` leaves in `< 0.5s` via `native_decide`).
- `checkBCert_sound`: **pure Lean 4 kernel** soundness proof (**0 `sorry`, 0 `native_decide`**)
  directly establishing `¬ Wins defP.opp (toBoard opp defn defP) defP`.
-/

namespace Wuziqi
namespace BitCert7

/-- Cell index `0..48` for `7×7`. -/
def idx7 (p : Pos 7) : Nat := p.1.val * 7 + p.2.val

theorem idx7_lt (p : Pos 7) : idx7 p < 49 := by
  unfold idx7; have := p.1.isLt; have := p.2.isLt; omega

theorem idx7_inj {p q : Pos 7} (h : idx7 p = idx7 q) : p = q := by
  unfold idx7 at h
  have hp2 := p.2.isLt; have hq2 := q.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def posOfIdx (i : Nat) (hi : i < 49) : Pos 7 :=
  (⟨i / 7, by omega⟩, ⟨i % 7, by omega⟩)

theorem idx7_posOfIdx (i : Nat) (hi : i < 49) : idx7 (posOfIdx i hi) = i := by
  unfold idx7 posOfIdx; dsimp; omega

def bit7 (i : Nat) : UInt64 := (1 : UInt64) <<< i.toUInt64

def hasBit (m : UInt64) (i : Nat) : Bool := (m &&& bit7 i) != 0

theorem toNat_bit7 (i : Nat) (hi : i < 64) : (bit7 i).toNat = 2 ^ i := by
  unfold bit7
  rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
      show i.toUInt64.toNat = i % 2 ^ 64 from UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi,
      Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) hi)]

theorem hasBit_iff (m : UInt64) (i : Nat) (hi : i < 64) :
    hasBit m i = true ↔ m.toNat.testBit i = true := by
  unfold hasBit
  rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, toNat_bit7 i hi,
      show (0 : UInt64).toNat = 0 from rfl]
  have hiff : (m.toNat &&& 2 ^ i = 0) ↔ m.toNat.testBit i = false := by
    constructor
    · intro hz
      have := congrArg (fun n : Nat => n.testBit i) hz
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
    · intro hf
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hji : i = j
      · subst hji; simp [hf]
      · simp [hji]
  rw [hiff]
  cases m.toNat.testBit i <;> simp

theorem hasBit_or (a b : UInt64) (i : Nat) (hi : i < 64) :
    hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, hasBit_iff _ _ hi, hasBit_iff _ _ hi, hasBit_iff _ _ hi,
      UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]

theorem hasBit_bit7 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    hasBit (bit7 i) j = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_iff _ _ hj, toNat_bit7 i hi, Nat.testBit_two_pow, decide_eq_true_eq]

theorem hasBit_zero (i : Nat) (hi : i < 64) : hasBit 0 i = false := by
  apply Bool.eq_false_iff.mpr
  intro h; rw [hasBit_iff _ _ hi] at h
  simp at h

private theorem uint64_testBit_ge_64 (a : UInt64) (i : Nat) (hi : ¬ i < 64) :
    a.toNat.testBit i = false := by
  have hle : 64 ≤ i := Nat.le_of_not_lt hi
  have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have hsz : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsz hpow)

theorem and_eq_zero_iff (a b : UInt64) :
    (a &&& b) = 0 ↔ ∀ i, i < 64 → ¬ (hasBit a i = true ∧ hasBit b i = true) := by
  constructor
  · intro h i hi ⟨ha, hb⟩
    rw [hasBit_iff _ _ hi] at ha hb
    have := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    rw [UInt64.toNat_and, Nat.testBit_and, ha, hb] at this
    simp at this
  · intro h
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt64.toNat_and, Nat.testBit_and, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit]
    by_cases hi : i < 64
    · have hni := h i hi
      cases ha : a.toNat.testBit i
      · simp
      · cases hb : b.toNat.testBit i
        · simp
        · exact absurd ⟨(hasBit_iff a i hi).mpr ha, (hasBit_iff b i hi).mpr hb⟩ hni
    · simp [uint64_testBit_ge_64 a i hi]

theorem and_ne_zero_iff (a b : UInt64) :
    (a &&& b != 0) = true ↔ ∃ i, i < 64 ∧ hasBit a i = true ∧ hasBit b i = true := by
  rw [bne_iff_ne, ne_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    apply h
    apply (and_eq_zero_iff a b).mpr
    intro i hi hp; exact hc ⟨i, hi, hp⟩
  · rintro ⟨i, hi, ha, hb⟩ hz
    exact (and_eq_zero_iff a b).mp hz i hi ⟨ha, hb⟩

/-- Convert disjoint bitmasks `(opp, defn)` into a `Board 7`. -/
def toBoard (opp defn : UInt64) (defP : Player) : Board 7 :=
  fun p =>
    if hasBit opp (idx7 p) then some defP.opp
    else if hasBit defn (idx7 p) then some defP
    else none

theorem toBoard_set_def {opp defn : UInt64} {defP : Player} {i : Nat} (hi : i < 49)
    (ho : hasBit opp i = false) :
    (toBoard opp defn defP).set (posOfIdx i hi) defP = toBoard opp (defn ||| bit7 i) defP := by
  funext p
  by_cases hp : p = posOfIdx i hi
  · subst hp
    rw [Board.set_self]
    unfold toBoard
    rw [idx7_posOfIdx i hi, ho, hasBit_or _ _ _ (by omega), hasBit_bit7 _ _ (by omega) (by omega)]
    simp
  · rw [Board.set_ne _ _ hp]
    have hne : i ≠ idx7 p := fun he => hp (idx7_inj (by rw [idx7_posOfIdx i hi, he]))
    unfold toBoard
    rw [hasBit_or _ _ _ (by have := idx7_lt p; omega),
        hasBit_bit7 i (idx7 p) (by omega) (by have := idx7_lt p; omega)]
    simp [hne]

theorem toBoard_set_opp {opp defn : UInt64} {defP : Player} {i : Nat} (hi : i < 49) :
    (toBoard opp defn defP).set (posOfIdx i hi) defP.opp = toBoard (opp ||| bit7 i) defn defP := by
  funext p
  by_cases hp : p = posOfIdx i hi
  · subst hp
    rw [Board.set_self]
    unfold toBoard
    rw [idx7_posOfIdx i hi, hasBit_or _ _ _ (by omega), hasBit_bit7 _ _ (by omega) (by omega)]
    simp
  · rw [Board.set_ne _ _ hp]
    have hne : i ≠ idx7 p := fun he => hp (idx7_inj (by rw [idx7_posOfIdx i hi, he]))
    unfold toBoard
    rw [hasBit_or _ _ _ (by have := idx7_lt p; omega),
        hasBit_bit7 i (idx7 p) (by omega) (by have := idx7_lt p; omega)]
    simp [hne]

/-- Bitmask of a `Line5 7` window. -/
def lineMask (w : Line5 7) : UInt64 :=
  bit7 (idx7 (w.cell 0)) ||| bit7 (idx7 (w.cell 1)) ||| bit7 (idx7 (w.cell 2)) |||
  bit7 (idx7 (w.cell 3)) ||| bit7 (idx7 (w.cell 4))

theorem hasBit_lineMask (w : Line5 7) (i : Nat) (hi : i < 64) :
    hasBit (lineMask w) i = true ↔ ∃ k : Fin 5, idx7 (w.cell k) = i := by
  unfold lineMask
  have h0 : idx7 (w.cell 0) < 64 := Nat.lt_trans (idx7_lt _) (by omega)
  have h1 : idx7 (w.cell 1) < 64 := Nat.lt_trans (idx7_lt _) (by omega)
  have h2 : idx7 (w.cell 2) < 64 := Nat.lt_trans (idx7_lt _) (by omega)
  have h3 : idx7 (w.cell 3) < 64 := Nat.lt_trans (idx7_lt _) (by omega)
  have h4 : idx7 (w.cell 4) < 64 := Nat.lt_trans (idx7_lt _) (by omega)
  simp only [hasBit_or _ _ _ hi, hasBit_bit7 _ _ h0 hi, hasBit_bit7 _ _ h1 hi,
    hasBit_bit7 _ _ h2 hi, hasBit_bit7 _ _ h3 hi, hasBit_bit7 _ _ h4 hi,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((((e | e) | e) | e) | e)
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
    · exact ⟨3, e⟩
    · exact ⟨4, e⟩
  · rintro ⟨⟨k, hk⟩, he⟩
    match k, hk with
    | 0, _ => exact Or.inl (Or.inl (Or.inl (Or.inl he)))
    | 1, _ => exact Or.inl (Or.inl (Or.inl (Or.inr he)))
    | 2, _ => exact Or.inl (Or.inl (Or.inr he))
    | 3, _ => exact Or.inl (Or.inr he)
    | 4, _ => exact Or.inr he
    | k + 5, hk => omega

/-- All 60 `Line5 7` bitmasks. -/
def lineMasks7 : List UInt64 := (Line5.allWindows 7).map lineMask

/-- Executable check that `opp` does NOT have 5 in a row. -/
def notWon7 (opp : UInt64) : Bool :=
  lineMasks7.all fun L => (L &&& opp) != L

theorem notWon7_sound {opp defn : UInt64} {defP : Player}
    (_hd : (opp &&& defn) = 0) (h : notWon7 opp = true) :
    ¬ WonBy (toBoard opp defn defP) defP.opp := by
  rintro ⟨w, hw⟩
  have hmem : lineMask w ∈ lineMasks7 := List.mem_map_of_mem (Line5.mem_allWindows w)
  have hne : ((lineMask w &&& opp) != lineMask w) = true := (List.all_eq_true.mp h) _ hmem
  apply (bne_iff_ne.mp hne)
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_and, Nat.testBit_and]
  by_cases hi : i < 64
  · cases hl : (lineMask w).toNat.testBit i
    · simp
    · rcases (hasBit_lineMask w i hi).mp ((hasBit_iff _ _ hi).mpr hl) with ⟨k, hk⟩
      have hcell := hw k
      unfold toBoard at hcell
      have ho : hasBit opp (idx7 (w.cell k)) = true := by
        cases hbo : hasBit opp (idx7 (w.cell k))
        · rw [hbo] at hcell
          cases hbd : hasBit defn (idx7 (w.cell k))
          · rw [hbd] at hcell; cases hcell
          · rw [hbd] at hcell
            exact absurd (Option.some.inj hcell) (Player.ne_opp defP)
        · rfl
      rw [hk] at ho
      rw [(hasBit_iff opp i hi).mp ho]; simp
  · simp [uint64_testBit_ge_64 (lineMask w) i hi]

/-- Fast `UInt64` check for a valid pairing on `7×7`. -/
def checkPairsAux (used : UInt64) : List (UInt8 × UInt8) → Option (List UInt64)
  | [] => some []
  | (u, v) :: rest =>
    let ui := u.toNat; let vi := v.toNat
    if ui < 49 && vi < 49 && ui != vi && !hasBit used ui && !hasBit used vi then
      let pm := bit7 ui ||| bit7 vi
      match checkPairsAux (used ||| pm) rest with
      | some ms => some (pm :: ms)
      | none => none
    else none

def checkPair7 (opp defn : UInt64) (pairs : List (UInt8 × UInt8)) : Bool :=
  (opp &&& defn == 0) && notWon7 opp &&
  match checkPairsAux (opp ||| defn) pairs with
  | none => false
  | some pms => lineMasks7.all fun L => (L &&& defn != 0) || pms.any fun pm => (L &&& pm) == pm

private def pairsToPairing : List (UInt8 × UInt8) → Pairing 7
  | [] => []
  | (u, v) :: rest =>
    if h : u.toNat < 49 ∧ v.toNat < 49 then
      (posOfIdx u.toNat h.1, posOfIdx v.toNat h.2) :: pairsToPairing rest
    else pairsToPairing rest

private theorem checkPairsAux_props (used : UInt64) (ps : List (UInt8 × UInt8)) (pms : List UInt64)
    (h : checkPairsAux used ps = some pms) :
    (Pairing.endpoints (pairsToPairing ps)).Nodup ∧
    (∀ p ∈ Pairing.endpoints (pairsToPairing ps), hasBit used (idx7 p) = false) ∧
    (∀ pm ∈ pms, ∃ pair ∈ pairsToPairing ps, pm = bit7 (idx7 pair.1) ||| bit7 (idx7 pair.2)) := by
  induction ps generalizing used pms with
  | nil =>
    simp only [checkPairsAux, Option.some.injEq] at h
    subst h
    simp [pairsToPairing, Pairing.endpoints]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    unfold checkPairsAux at h
    by_cases hc : (u.toNat < 49 && v.toNat < 49 && u.toNat != v.toNat &&
        !hasBit used u.toNat && !hasBit used v.toNat) = true
    · rw [ite_eq_left hc] at h
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨⟨hu49, hv49⟩, huv⟩, hnu⟩, hnv⟩
      cases hrest : checkPairsAux (used ||| (bit7 u.toNat ||| bit7 v.toNat)) tl with
      | none => rw [hrest] at h; cases h
      | some ms =>
        rw [hrest] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hnd, hfree, hpm⟩ := ih _ ms hrest
        have hpeq : pairsToPairing ((u, v) :: tl) =
            (posOfIdx u.toNat hu49, posOfIdx v.toNat hv49) :: pairsToPairing tl := by
          simp [pairsToPairing, hu49, hv49]
        rw [hpeq]
        have hnot_u : posOfIdx u.toNat hu49 ∉ Pairing.endpoints (pairsToPairing tl) := by
          intro hm
          have := hfree _ hm
          rw [idx7_posOfIdx u.toNat hu49, hasBit_or _ _ _ (by omega), hasBit_or _ _ _ (by omega),
              hasBit_bit7 _ _ (by omega) (by omega)] at this
          simp at this
        have hnot_v : posOfIdx v.toNat hv49 ∉ Pairing.endpoints (pairsToPairing tl) := by
          intro hm
          have := hfree _ hm
          rw [idx7_posOfIdx v.toNat hv49, hasBit_or _ _ _ (by omega), hasBit_or _ _ _ (by omega),
              hasBit_bit7 v.toNat v.toNat (by omega) (by omega)] at this
          simp at this
        have hpu_ne_pv : posOfIdx u.toNat hu49 ≠ posOfIdx v.toNat hv49 := fun he =>
          huv (by have := congrArg idx7 he; rwa [idx7_posOfIdx, idx7_posOfIdx] at this)
        refine ⟨?_, ?_, ?_⟩
        · simp only [Pairing.endpoints, List.nodup_cons, List.mem_cons]
          exact ⟨fun he => he.elim hpu_ne_pv hnot_u, hnot_v, hnd⟩
        · intro p hp
          simp only [Pairing.endpoints, List.mem_cons] at hp
          rcases hp with rfl | rfl | ht
          · rwa [idx7_posOfIdx]
          · rwa [idx7_posOfIdx]
          · have hf := hfree p ht
            have hi := idx7_lt p
            rw [hasBit_or _ _ _ (by omega)] at hf
            cases hbu : hasBit used (idx7 p) <;> simp_all
        · intro pm hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hm'
          · exact ⟨(posOfIdx u.toNat hu49, posOfIdx v.toNat hv49), List.mem_cons_self,
              by rw [idx7_posOfIdx, idx7_posOfIdx]⟩
          · rcases hpm pm hm' with ⟨pr, hpr, heq⟩
            exact ⟨pr, List.mem_cons_of_mem _ hpr, heq⟩
    · rw [ite_eq_right hc] at h; cases h

theorem checkPair7_sound {opp defn : UInt64} {defP : Player} {pairs : List (UInt8 × UInt8)}
    (h : checkPair7 opp defn pairs = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP ∧
    ¬ Wins defP.opp (toBoard opp defn defP) defP.opp := by
  simp only [checkPair7, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hdisj, hnw⟩, hp⟩ := h
  cases haux : checkPairsAux (opp ||| defn) pairs with
  | none => rw [haux] at hp; cases hp
  | some pms =>
    rw [haux] at hp
    obtain ⟨hnd, hfree, hpm⟩ := checkPairsAux_props (opp ||| defn) pairs pms haux
    have hv : Pairing.Valid (toBoard opp defn defP) defP (pairsToPairing pairs) := by
      refine ⟨hnd, ?_, ?_⟩
      · intro p hp_in
        have hf := hfree p hp_in
        rw [hasBit_or _ _ _ (by have := idx7_lt p; omega)] at hf
        simp only [Bool.or_eq_false_iff] at hf
        simp [toBoard, hf.1, hf.2]
      · intro w hnb
        have hmem : lineMask w ∈ lineMasks7 := List.mem_map_of_mem (Line5.mem_allWindows w)
        have hline := (List.all_eq_true.mp hp) _ hmem
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hline
        rcases hline with hblk | ⟨pm, hpm_in, hsub⟩
        · exfalso
          rcases (and_ne_zero_iff (lineMask w) defn).mp hblk with ⟨i, hi, hl, hd⟩
          rcases (hasBit_lineMask w i hi).mp hl with ⟨k, hk⟩
          have ho_f : hasBit opp i = false := by
            cases hbo : hasBit opp i
            · rfl
            · exact absurd ⟨hbo, hd⟩ ((and_eq_zero_iff opp defn).mp hdisj i hi)
          exact hnb ⟨k, by simp [toBoard, hk, ho_f, hd]⟩
        · rcases hpm pm hpm_in with ⟨⟨pu, pv⟩, hpr_in, hpeq⟩
          rw [hpeq] at hsub
          have hu_in : hasBit (lineMask w) (idx7 pu) = true := by
            have hiu : idx7 pu < 64 := Nat.lt_trans (idx7_lt pu) (by omega)
            have ht := congrArg (fun x : UInt64 => x.toNat.testBit (idx7 pu)) hsub
            rw [UInt64.toNat_and, Nat.testBit_and,
                UInt64.toNat_or, Nat.testBit_or,
                toNat_bit7 (idx7 pu) hiu, Nat.testBit_two_pow_self] at ht
            rw [hasBit_iff _ _ hiu]; simpa using ht
          have hv_in : hasBit (lineMask w) (idx7 pv) = true := by
            have hiv : idx7 pv < 64 := Nat.lt_trans (idx7_lt pv) (by omega)
            have ht := congrArg (fun x : UInt64 => x.toNat.testBit (idx7 pv)) hsub
            rw [UInt64.toNat_and, Nat.testBit_and,
                UInt64.toNat_or, Nat.testBit_or,
                toNat_bit7 (idx7 pv) hiv, Nat.testBit_two_pow_self] at ht
            rw [hasBit_iff _ _ hiv]; simpa using ht
          rcases (hasBit_lineMask w (idx7 pu) (Nat.lt_trans (idx7_lt pu) (by omega))).mp hu_in with ⟨ku, hku⟩
          rcases (hasBit_lineMask w (idx7 pv) (Nat.lt_trans (idx7_lt pv) (by omega))).mp hv_in with ⟨kv, hkv⟩
          exact ⟨(pu, pv), hpr_in, ⟨ku, idx7_inj hku⟩, ⟨kv, idx7_inj hkv⟩⟩
    exact ⟨Pairing.pairing_prevents_win hv, Pairing.pairing_prevents_win hv⟩

/-- Compact `7×7` proof certificate (pairing leaves only!). -/
inductive BCert where
  | pair (ps : List (UInt8 × UInt8))
  | stepPair (d : UInt8) (ps : List (UInt8 × UInt8))
  | step (d : UInt8) (replies : List (UInt8 × BCert))

def lookupB (m : Nat) : List (UInt8 × BCert) → Option BCert
  | [] => none
  | (k, c) :: rest => if k.toNat == m then some c else lookupB m rest

def checkAllReplies (fuel : Nat) (opp defn : UInt64) (reps : List (UInt8 × BCert)) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let bi := bit7 i
    (if ((opp ||| defn) &&& bi) != 0 then true
     else
       let opp2 := opp ||| bi
       notWon7 opp2 &&
       match lookupB i reps with
       | none => false
       | some c => checkBCert fuel opp2 defn c) &&
    checkAllReplies fuel opp defn reps i
where
  checkBCert (fuel : Nat) (opp defn : UInt64) : BCert → Bool
    | .pair ps => checkPair7 opp defn ps
    | .stepPair d ps =>
      let di := d.toNat
      di < 49 && notWon7 opp && !hasBit (opp ||| defn) di && checkPair7 opp (defn ||| bit7 di) ps
    | .step d reps =>
      match fuel with
      | 0 => false
      | f + 1 =>
        let di := d.toNat
        di < 49 && notWon7 opp && !hasBit (opp ||| defn) di &&
        checkAllReplies f opp (defn ||| bit7 di) reps 49

abbrev checkBCert := checkAllReplies.checkBCert

private theorem checkAllReplies_get (fuel : Nat) (opp defn : UInt64) (reps : List (UInt8 × BCert))
    (k m : Nat) (hm : m < k)
    (h : checkAllReplies fuel opp defn reps k = true)
    (he : ((opp ||| defn) &&& bit7 m) = 0) :
    notWon7 (opp ||| bit7 m) = true ∧
    ∃ c, lookupB m reps = some c ∧ checkBCert fuel (opp ||| bit7 m) defn c = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold checkAllReplies at h
    simp only [Bool.and_eq_true] at h
    by_cases hmk : m = k
    · subst hmk
      have h1 := h.1
      rw [ite_eq_right (by simp [he])] at h1
      simp only [Bool.and_eq_true] at h1
      refine ⟨h1.1, ?_⟩
      cases hlk : lookupB m reps with
      | none => rw [hlk] at h1; cases h1.2
      | some c => exact ⟨c, rfl, by rw [hlk] at h1; exact h1.2⟩
    · exact ih (by omega) h.2

/-- Main soundness theorem for `BitCert7` (0 `sorry`, 0 `native_decide`!). -/
theorem checkBCert_sound (fuel : Nat) (opp defn : UInt64) (defP : Player) (cert : BCert)
    (hdisj : (opp &&& defn) = 0)
    (h : checkBCert fuel opp defn cert = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP := by
  induction fuel generalizing opp defn cert with
  | zero =>
    cases cert with
    | pair ps => exact (checkPair7_sound (by simpa [checkBCert, checkAllReplies.checkBCert] using h)).1
    | stepPair d ps =>
      simp only [checkBCert, checkAllReplies.checkBCert, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hdi, hnw⟩, hfree⟩, hcp⟩ := h
      rw [hasBit_or _ _ _ (by omega), Bool.or_eq_false_iff] at hfree
      have hdisj2 : (opp &&& (defn ||| bit7 d.toNat)) = 0 := by
        apply (and_eq_zero_iff _ _).mpr
        intro i hi ⟨ho, hd⟩
        rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at hd
        rcases hd with hd' | hb
        · exact (and_eq_zero_iff opp defn).mp hdisj i hi ⟨ho, hd'⟩
        · rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at hb
          subst hb; rw [ho] at hfree; cases hfree.1
      intro hw
      cases defP <;> cases hw
      case black.now hw' _ => exact notWon7_sound hdisj hnw hw'
      case black.step_opp _ _ _ hall =>
        have hempty : (toBoard opp defn .black) (posOfIdx d.toNat hdi) = none := by
          simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
        have := hall (posOfIdx d.toNat hdi) hempty
        change Wins Player.black.opp ((toBoard opp defn .black).set (posOfIdx d.toNat hdi) .black) Player.black.opp at this
        rw [toBoard_set_def hdi hfree.1] at this
        exact (checkPair7_sound hcp).2 this
      case white.now hw' _ => exact notWon7_sound hdisj hnw hw'
      case white.step_opp _ _ _ hall =>
        have hempty : (toBoard opp defn .white) (posOfIdx d.toNat hdi) = none := by
          simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
        have := hall (posOfIdx d.toNat hdi) hempty
        change Wins Player.white.opp ((toBoard opp defn .white).set (posOfIdx d.toNat hdi) .white) Player.white.opp at this
        rw [toBoard_set_def hdi hfree.1] at this
        exact (checkPair7_sound hcp).2 this
    | step d reps => simp [checkBCert, checkAllReplies.checkBCert] at h
  | succ f ih =>
    cases cert with
    | pair ps => exact (checkPair7_sound (by simpa [checkBCert, checkAllReplies.checkBCert] using h)).1
    | stepPair d ps =>
      simp only [checkBCert, checkAllReplies.checkBCert, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hdi, hnw⟩, hfree⟩, hcp⟩ := h
      rw [hasBit_or _ _ _ (by omega), Bool.or_eq_false_iff] at hfree
      intro hw
      cases defP <;> cases hw
      case black.now hw' _ => exact notWon7_sound hdisj hnw hw'
      case black.step_opp _ _ _ hall =>
        have hempty : (toBoard opp defn .black) (posOfIdx d.toNat hdi) = none := by
          simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
        have := hall (posOfIdx d.toNat hdi) hempty
        change Wins Player.black.opp ((toBoard opp defn .black).set (posOfIdx d.toNat hdi) .black) Player.black.opp at this
        rw [toBoard_set_def hdi hfree.1] at this
        exact (checkPair7_sound hcp).2 this
      case white.now hw' _ => exact notWon7_sound hdisj hnw hw'
      case white.step_opp _ _ _ hall =>
        have hempty : (toBoard opp defn .white) (posOfIdx d.toNat hdi) = none := by
          simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
        have := hall (posOfIdx d.toNat hdi) hempty
        change Wins Player.white.opp ((toBoard opp defn .white).set (posOfIdx d.toNat hdi) .white) Player.white.opp at this
        rw [toBoard_set_def hdi hfree.1] at this
        exact (checkPair7_sound hcp).2 this
    | step d reps =>
      simp only [checkBCert, checkAllReplies.checkBCert, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hdi, hnw⟩, hfree⟩, hall_r⟩ := h
      rw [hasBit_or _ _ _ (by omega), Bool.or_eq_false_iff] at hfree
      have hdisj1 : (opp &&& (defn ||| bit7 d.toNat)) = 0 := by
        apply (and_eq_zero_iff _ _).mpr
        intro i hi ⟨ho, hd⟩
        rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at hd
        rcases hd with hd' | hb
        · exact (and_eq_zero_iff opp defn).mp hdisj i hi ⟨ho, hd'⟩
        · rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at hb
          subst hb; rw [ho] at hfree; cases hfree.1
      intro hw
      have hsub_ok : ∀ (m : Pos 7), (toBoard opp (defn ||| bit7 d.toNat) defP) m = none →
          ¬ Wins defP.opp ((toBoard opp (defn ||| bit7 d.toNat) defP).set m defP.opp) defP := by
        intro m hm
        have hmi : idx7 m < 49 := idx7_lt m
        have hm_eq : posOfIdx (idx7 m) hmi = m := by
          apply idx7_inj; exact idx7_posOfIdx _ _
        have hfree_m : ((opp ||| (defn ||| bit7 d.toNat)) &&& bit7 (idx7 m)) = 0 := by
          apply (and_eq_zero_iff _ _).mpr
          intro i hi ⟨h1, h2⟩
          rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at h2
          subst h2
          rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at h1
          unfold toBoard at hm
          rcases h1 with ho | hd
          · simp [ho] at hm
          · cases hbo : hasBit opp (idx7 m) <;> simp [hbo, hd] at hm
        obtain ⟨_, c, _, hc⟩ := checkAllReplies_get f opp (defn ||| bit7 d.toNat) reps 49 (idx7 m) hmi hall_r hfree_m
        have hdisj2 : ((opp ||| bit7 (idx7 m)) &&& (defn ||| bit7 d.toNat)) = 0 := by
          apply (and_eq_zero_iff _ _).mpr
          intro i hi ⟨ho, hd⟩
          rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at ho
          rcases ho with ho' | hb
          · exact (and_eq_zero_iff opp _).mp hdisj1 i hi ⟨ho', hd⟩
          · rw [hasBit_bit7 _ _ (by omega) hi, decide_eq_true_eq] at hb
            subst hb
            have := (and_eq_zero_iff _ _).mp hfree_m (idx7 m) (by omega)
            apply this; exact ⟨by rw [hasBit_or opp _ _ (by omega), hd]; simp, by rw [hasBit_bit7 _ _ (by omega) (by omega)]; simp⟩
        rw [← hm_eq, toBoard_set_opp hmi]
        exact ih _ _ c hdisj2 hc
      cases defP <;> cases hw
      case black.now hw' _ => exact notWon7_sound hdisj hnw hw'
      case black.step_opp _ _ _ hall =>
        have hempty : (toBoard opp defn .black) (posOfIdx d.toNat hdi) = none := by
          simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
        have hs := hall (posOfIdx d.toNat hdi) hempty
        change Wins Player.black.opp ((toBoard opp defn .black).set (posOfIdx d.toNat hdi) .black) Player.black.opp at hs
        rw [toBoard_set_def hdi hfree.1] at hs
        cases hs with
        | now hw1 _ => exact notWon7_sound hdisj1 hnw hw1
        | step_target m _ hm hnext => exact hsub_ok m hm hnext
      case white.now hw' _ => exact notWon7_sound hdisj hnw hw'
      case white.step_opp _ _ _ hall =>
        have hempty : (toBoard opp defn .white) (posOfIdx d.toNat hdi) = none := by
          simp [toBoard, idx7_posOfIdx, hfree.1, hfree.2]
        have hs := hall (posOfIdx d.toNat hdi) hempty
        change Wins Player.white.opp ((toBoard opp defn .white).set (posOfIdx d.toNat hdi) .white) Player.white.opp at hs
        rw [toBoard_set_def hdi hfree.1] at hs
        cases hs with
        | now hw1 _ => exact notWon7_sound hdisj1 hnw hw1
        | step_target m _ hm hnext => exact hsub_ok m hm hnext

end BitCert7
end Wuziqi
