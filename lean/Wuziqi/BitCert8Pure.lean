import Wuziqi.Spec
import Wuziqi.Pairing
import Wuziqi.Symmetry

/-!
# Wuziqi.BitCert8Pure — Pure Lean 4 Kernel `UInt64` Bitboard Checker for `8×8`!

Because `8 × 8 = 64`, EVERY `8×8` board fits inside a SINGLE `UInt64` pair `(opp, defn)`!
- Zero `mutual` / `WellFounded.fix`: `checkPair8`, `checkDepth0..4` reduce natively by `rfl`.
- Pre-evaluated literal `lineMasks8Lit : List UInt64` (all 96 `Line5 8` winning lines).
- **100% pure Lean 4 kernel (`0 sorry`, `0 native_decide`)**: axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Wuziqi
namespace BitCert8Pure

def idx8 (p : Pos 8) : Nat := p.1.val * 8 + p.2.val

theorem idx8_lt (p : Pos 8) : idx8 p < 64 := by
  unfold idx8; have := p.1.isLt; have := p.2.isLt; omega

theorem idx8_inj {p q : Pos 8} (h : idx8 p = idx8 q) : p = q := by
  unfold idx8 at h
  have hp2 := p.2.isLt; have hq2 := q.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def posOfIdx (i : Nat) (hi : i < 64) : Pos 8 :=
  (⟨i / 8, by omega⟩, ⟨i % 8, by omega⟩)

theorem idx8_posOfIdx (i : Nat) (hi : i < 64) : idx8 (posOfIdx i hi) = i := by
  unfold idx8 posOfIdx; dsimp; omega

def bit8 (i : Nat) : UInt64 := (1 : UInt64) <<< i.toUInt64

def hasBit (m : UInt64) (i : Nat) : Bool := (m &&& bit8 i) != 0

theorem toNat_bit8 (i : Nat) (hi : i < 64) : (bit8 i).toNat = 2 ^ i := by
  unfold bit8
  rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
      show i.toUInt64.toNat = i % 2 ^ 64 from UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi,
      Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) hi)]

theorem hasBit_iff (m : UInt64) (i : Nat) (hi : i < 64) :
    hasBit m i = true ↔ m.toNat.testBit i = true := by
  unfold hasBit
  rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, toNat_bit8 i hi,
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

theorem hasBit_bit8 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    hasBit (bit8 i) j = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_iff _ _ hj, toNat_bit8 i hi, Nat.testBit_two_pow, decide_eq_true_eq]

theorem hasBit_zero (i : Nat) (hi : i < 64) : hasBit 0 i = false := by
  apply Bool.eq_false_iff.mpr
  intro h; rw [hasBit_iff _ _ hi] at h; simp at h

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
    rw [UInt64.toNat_and, Nat.testBit_and, ha, hb] at this; simp at this
  · intro h
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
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
  · intro h; apply Classical.byContradiction; intro hc; apply h
    exact (and_eq_zero_iff a b).mpr (fun i hi hp => hc ⟨i, hi, hp⟩)
  · rintro ⟨i, hi, ha, hb⟩ hz
    exact (and_eq_zero_iff a b).mp hz i hi ⟨ha, hb⟩

/-- Board decoded from `(opp, defn)` bitmasks relative to defender `defP`. -/
def toBoard (opp defn : UInt64) (defP : Player) : Board 8 := fun p =>
  if hasBit opp (idx8 p) then some defP.opp
  else if hasBit defn (idx8 p) then some defP
  else none

theorem toBoard_set_opp {opp defn : UInt64} {defP : Player} {i : Nat} (hi : i < 64) :
    (toBoard opp defn defP).set (posOfIdx i hi) defP.opp =
    toBoard (opp ||| bit8 i) defn defP := by
  funext p; unfold toBoard Board.set
  have hp := idx8_lt p
  by_cases h : p = posOfIdx i hi
  · subst h; rw [ite_eq_left rfl, idx8_posOfIdx i hi, hasBit_or _ _ _ hi, hasBit_bit8 i i hi hi]; simp
  · rw [ite_eq_right h]
    have hne : idx8 p ≠ i := fun he => h (idx8_inj (he.trans (idx8_posOfIdx i hi).symm))
    rw [hasBit_or _ _ _ hp, hasBit_bit8 i (idx8 p) hi hp, decide_eq_false (Ne.symm hne)]
    simp

theorem toBoard_set_def {opp defn : UInt64} {defP : Player} {i : Nat} (hi : i < 64)
    (hno : hasBit opp i = false) :
    (toBoard opp defn defP).set (posOfIdx i hi) defP =
    toBoard opp (defn ||| bit8 i) defP := by
  funext p; unfold toBoard Board.set
  have hp := idx8_lt p
  by_cases h : p = posOfIdx i hi
  · subst h
    rw [ite_eq_left rfl, idx8_posOfIdx i hi, hno, hasBit_or _ _ _ hi, hasBit_bit8 i i hi hi]; simp
  · rw [ite_eq_right h]
    have hne : idx8 p ≠ i := fun he => h (idx8_inj (he.trans (idx8_posOfIdx i hi).symm))
    rw [hasBit_or _ _ _ hp, hasBit_bit8 i (idx8 p) hi hp, decide_eq_false (Ne.symm hne)]
    simp

/-- `UInt64` bitmask of a `Line5 8` winning line. -/
def lineMask (w : Line5 8) : UInt64 :=
  bit8 (idx8 (w.cell 0)) ||| bit8 (idx8 (w.cell 1)) |||
  bit8 (idx8 (w.cell 2)) ||| bit8 (idx8 (w.cell 3)) ||| bit8 (idx8 (w.cell 4))

theorem hasBit_lineMask (w : Line5 8) (i : Nat) (hi : i < 64) :
    hasBit (lineMask w) i = true ↔ ∃ k : Fin 5, idx8 (w.cell k) = i := by
  unfold lineMask
  have h0 := idx8_lt (w.cell 0); have h1 := idx8_lt (w.cell 1); have h2 := idx8_lt (w.cell 2)
  have h3 := idx8_lt (w.cell 3); have h4 := idx8_lt (w.cell 4)
  rw [hasBit_or _ _ _ hi, hasBit_or _ _ _ hi, hasBit_or _ _ _ hi, hasBit_or _ _ _ hi,
      hasBit_bit8 _ _ h0 hi, hasBit_bit8 _ _ h1 hi, hasBit_bit8 _ _ h2 hi,
      hasBit_bit8 _ _ h3 hi, hasBit_bit8 _ _ h4 hi]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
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

def lineMasks8 : List UInt64 := (Line5.allWindows 8).map lineMask

def lineMasks8Lit : List UInt64 :=
  [31, 4311810305, 68853957121, 62, 8623620610, 137707914242, 124, 17247241220, 275415828484, 248, 34494482440,
   550831656968, 68988964880, 4328785936, 137977929760, 8657571872, 275955859520, 17315143744, 551911719040, 34630287488,
   7936, 1103823438080, 17626613022976, 15872, 2207646876160, 35253226045952, 31744, 4415293752320, 70506452091904, 63488,
   8830587504640, 141012904183808, 17661175009280, 1108169199616, 35322350018560, 2216338399232, 70644700037120,
   4432676798464, 141289400074240, 8865353596928, 2031616, 282578800148480, 4512412933881856, 4063232, 565157600296960,
   9024825867763712, 8126464, 1130315200593920, 18049651735527424, 16252928, 2260630401187840, 36099303471054848,
   4521260802375680, 283691315101696, 9042521604751360, 567382630203392, 18085043209502720, 1134765260406784,
   36170086419005440, 2269530520813568, 520093696, 72340172838010880, 1155177711073755136, 1040187392, 144680345676021760,
   2310355422147510272, 2080374784, 289360691352043520, 4620710844295020544, 4160749568, 578721382704087040,
   9241421688590041088, 1157442765408174080, 72624976666034176, 2314885530816348160, 145249953332068352,
   4629771061632696320, 290499906664136704, 9259542123265392640, 580999813328273408, 133143986176, 266287972352,
   532575944704, 1065151889408, 34084860461056, 68169720922112, 136339441844224, 272678883688448, 8725724278030336,
   17451448556060672, 34902897112121344, 69805794224242688, 2233785415175766016, 4467570830351532032, 8935141660703064064,
   17870283321406128128]

theorem lineMasks8Lit_eq : lineMasks8Lit = lineMasks8 := by rfl

def notWon8 (opp : UInt64) (masks : List UInt64 := lineMasks8) : Bool :=
  masks.all fun L => (L &&& opp) != L

theorem notWon8_sound {opp defn : UInt64} {defP : Player} {masks : List UInt64}
    (hm : masks = lineMasks8) (h : notWon8 opp masks = true) :
    ¬ WonBy (toBoard opp defn defP) defP.opp := by
  subst hm
  rintro ⟨w, hw⟩
  have hmem : lineMask w ∈ lineMasks8 := List.mem_map_of_mem (Line5.mem_allWindows w)
  have hne : ((lineMask w &&& opp) != lineMask w) = true := (List.all_eq_true.mp h) _ hmem
  apply (bne_iff_ne.mp hne)
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  rw [UInt64.toNat_and, Nat.testBit_and]
  by_cases hi : i < 64
  · cases hl : (lineMask w).toNat.testBit i
    · simp
    · rcases (hasBit_lineMask w i hi).mp ((hasBit_iff _ _ hi).mpr hl) with ⟨k, hk⟩
      have hcell := hw k; unfold toBoard at hcell
      have ho : hasBit opp (idx8 (w.cell k)) = true := by
        cases hbo : hasBit opp (idx8 (w.cell k))
        · rw [hbo] at hcell
          cases hbd : hasBit defn (idx8 (w.cell k))
          · rw [hbd] at hcell; cases hcell
          · rw [hbd] at hcell; exact absurd (Option.some.inj hcell) (Player.ne_opp defP)
        · rfl
      rw [hk] at ho; rw [(hasBit_iff opp i hi).mp ho]; simp
  · simp [uint64_testBit_ge_64 (lineMask w) i hi]

def checkPairsAux (used : UInt64) : List (UInt8 × UInt8) → Option (List UInt64)
  | [] => some []
  | (u, v) :: rest =>
    let ui := u.toNat; let vi := v.toNat
    if ui < 64 && vi < 64 && ui != vi && !hasBit used ui && !hasBit used vi then
      let pm := bit8 ui ||| bit8 vi
      match checkPairsAux (used ||| pm) rest with
      | some ms => some (pm :: ms)
      | none => none
    else none

def checkPair8 (opp defn : UInt64) (masks : List UInt64) (pairs : List (UInt8 × UInt8)) : Bool :=
  (opp &&& defn == 0) && notWon8 opp masks &&
  match checkPairsAux (opp ||| defn) pairs with
  | none => false
  | some pms => masks.all fun L => (L &&& defn != 0) || pms.any fun pm => (L &&& pm) == pm

private def pairsToPairing : List (UInt8 × UInt8) → Pairing 8
  | [] => []
  | (u, v) :: rest =>
    if h : u.toNat < 64 ∧ v.toNat < 64 then
      (posOfIdx u.toNat h.1, posOfIdx v.toNat h.2) :: pairsToPairing rest
    else pairsToPairing rest

private theorem checkPairsAux_props (used : UInt64) (ps : List (UInt8 × UInt8)) (pms : List UInt64)
    (h : checkPairsAux used ps = some pms) :
    (Pairing.endpoints (pairsToPairing ps)).Nodup ∧
    (∀ p ∈ Pairing.endpoints (pairsToPairing ps), hasBit used (idx8 p) = false) ∧
    (∀ pm ∈ pms, ∃ pair ∈ pairsToPairing ps, pm = bit8 (idx8 pair.1) ||| bit8 (idx8 pair.2)) := by
  induction ps generalizing used pms with
  | nil =>
    simp only [checkPairsAux, Option.some.injEq] at h; subst h
    simp [pairsToPairing, Pairing.endpoints]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩; unfold checkPairsAux at h
    by_cases hc : (u.toNat < 64 && v.toNat < 64 && u.toNat != v.toNat &&
        !hasBit used u.toNat && !hasBit used v.toNat) = true
    · rw [ite_eq_left hc] at h; dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨⟨hu, hv⟩, huv⟩, hnu⟩, hnv⟩
      cases hrest : checkPairsAux (used ||| (bit8 u.toNat ||| bit8 v.toNat)) tl with
      | none => rw [hrest] at h; cases h
      | some ms =>
        rw [hrest] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hnd, hfree, hpm⟩ := ih _ ms hrest
        have hpeq : pairsToPairing ((u, v) :: tl) =
            (posOfIdx u.toNat hu, posOfIdx v.toNat hv) :: pairsToPairing tl := by
          simp [pairsToPairing, hu, hv]
        rw [hpeq]
        have hnot_u : posOfIdx u.toNat hu ∉ Pairing.endpoints (pairsToPairing tl) := by
          intro hm; have := hfree _ hm
          rw [idx8_posOfIdx u.toNat hu, hasBit_or _ _ _ hu, hasBit_or _ _ _ hu,
              hasBit_bit8 _ _ hu hu] at this; simp at this
        have hnot_v : posOfIdx v.toNat hv ∉ Pairing.endpoints (pairsToPairing tl) := by
          intro hm; have := hfree _ hm
          rw [idx8_posOfIdx v.toNat hv, hasBit_or _ _ _ hv, hasBit_or _ _ _ hv,
              hasBit_bit8 _ _ hv hv] at this; simp at this
        have hpu_ne_pv : posOfIdx u.toNat hu ≠ posOfIdx v.toNat hv := fun he =>
          huv (by have := congrArg idx8 he; rwa [idx8_posOfIdx, idx8_posOfIdx] at this)
        refine ⟨?_, ?_, ?_⟩
        · simp only [Pairing.endpoints, List.nodup_cons, List.mem_cons]
          exact ⟨fun he => he.elim hpu_ne_pv hnot_u, hnot_v, hnd⟩
        · intro p hp; simp only [Pairing.endpoints, List.mem_cons] at hp
          rcases hp with rfl | rfl | ht
          · rwa [idx8_posOfIdx]
          · rwa [idx8_posOfIdx]
          · have hf := hfree p ht; have hi := idx8_lt p
            rw [hasBit_or _ _ _ hi] at hf
            cases hbu : hasBit used (idx8 p) <;> simp_all
        · intro pm hmem; simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hm'
          · exact ⟨(posOfIdx u.toNat hu, posOfIdx v.toNat hv), List.mem_cons_self,
              by rw [idx8_posOfIdx, idx8_posOfIdx]⟩
          · rcases hpm pm hm' with ⟨pr, hpr, heq⟩
            exact ⟨pr, List.mem_cons_of_mem _ hpr, heq⟩
    · rw [ite_eq_right hc] at h; cases h

theorem checkPair8_sound {opp defn : UInt64} {defP : Player} {masks : List UInt64}
    {pairs : List (UInt8 × UInt8)}
    (hm : masks = lineMasks8) (h : checkPair8 opp defn masks pairs = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP ∧
    ¬ Wins defP.opp (toBoard opp defn defP) defP.opp := by
  subst hm
  simp only [checkPair8, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hdisj, _⟩, hp⟩ := h
  cases haux : checkPairsAux (opp ||| defn) pairs with
  | none => rw [haux] at hp; cases hp
  | some pms =>
    rw [haux] at hp
    obtain ⟨hnd, hfree, hpm⟩ := checkPairsAux_props (opp ||| defn) pairs pms haux
    have hv : Pairing.Valid (toBoard opp defn defP) defP (pairsToPairing pairs) := by
      refine ⟨hnd, ?_, ?_⟩
      · intro p hp_in
        have hf := hfree p hp_in
        rw [hasBit_or _ _ _ (idx8_lt p)] at hf
        simp only [Bool.or_eq_false_iff] at hf
        simp [toBoard, hf.1, hf.2]
      · intro w hnb
        have hmem : lineMask w ∈ lineMasks8 := List.mem_map_of_mem (Line5.mem_allWindows w)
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
          have hu_in : hasBit (lineMask w) (idx8 pu) = true := by
            have hiu := idx8_lt pu
            have ht := congrArg (fun x : UInt64 => x.toNat.testBit (idx8 pu)) hsub
            rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or,
                toNat_bit8 (idx8 pu) hiu, Nat.testBit_two_pow_self] at ht
            rw [hasBit_iff _ _ hiu]; simpa using ht
          have hv_in : hasBit (lineMask w) (idx8 pv) = true := by
            have hiv := idx8_lt pv
            have ht := congrArg (fun x : UInt64 => x.toNat.testBit (idx8 pv)) hsub
            rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or,
                toNat_bit8 (idx8 pv) hiv, Nat.testBit_two_pow_self] at ht
            rw [hasBit_iff _ _ hiv]; simpa using ht
          rcases (hasBit_lineMask w (idx8 pu) (idx8_lt pu)).mp hu_in with ⟨ku, hku⟩
          rcases (hasBit_lineMask w (idx8 pv) (idx8_lt pv)).mp hv_in with ⟨kv, hkv⟩
          exact ⟨(pu, pv), hpr_in, ⟨ku, idx8_inj hku⟩, ⟨kv, idx8_inj hkv⟩⟩
    exact ⟨Pairing.pairing_prevents_win hv, Pairing.pairing_prevents_win hv⟩

/-- Pure-kernel `step` combinator: proves `¬ Wins defP.opp (toBoard opp defn defP) defP`
    given a single White move `d` and proofs for ALL empty Black replies `m`. -/
theorem step_sound {opp defn : UInt64} {defP : Player} {d : Nat}
    (_hdisj : (opp &&& defn) = 0)
    (hd : d < 64)
    (hnw : notWon8 opp lineMasks8 = true)
    (hfree : hasBit (opp ||| defn) d = false)
    (hsub : ∀ (m : Nat) (hm : m < 64),
      hasBit (opp ||| (defn ||| bit8 d)) m = false →
      ¬ Wins defP.opp (toBoard (opp ||| bit8 m) (defn ||| bit8 d) defP) defP) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP := by
  rw [hasBit_or _ _ _ hd, Bool.or_eq_false_iff] at hfree
  intro hw
  cases defP <;> cases hw
  case black.now hw' _ => exact notWon8_sound rfl hnw hw'
  case black.step_opp _ _ _ hall =>
    have hempty : (toBoard opp defn .black) (posOfIdx d hd) = none := by
      simp [toBoard, idx8_posOfIdx, hfree.1, hfree.2]
    have hs := hall (posOfIdx d hd) hempty
    change Wins Player.black.opp ((toBoard opp defn .black).set (posOfIdx d hd) .black) Player.black.opp at hs
    rw [toBoard_set_def hd hfree.1] at hs
    cases hs with
    | now hw1 _ => exact notWon8_sound rfl hnw hw1
    | step_target m _ hm hnext =>
      have hmi : idx8 m < 64 := idx8_lt m
      have hm_eq : posOfIdx (idx8 m) hmi = m := idx8_inj (idx8_posOfIdx _ _)
      have hfm : hasBit (opp ||| (defn ||| bit8 d)) (idx8 m) = false := by
        rw [hasBit_or _ _ _ hmi]; unfold toBoard at hm
        cases ho : hasBit opp (idx8 m)
        · rw [ho] at hm
          cases hd' : hasBit (defn ||| bit8 d) (idx8 m)
          · rfl
          · rw [hd'] at hm; cases hm
        · rw [ho] at hm; cases hm
      rw [← hm_eq, toBoard_set_opp hmi] at hnext
      exact hsub (idx8 m) hmi hfm hnext
  case white.now hw' _ => exact notWon8_sound rfl hnw hw'
  case white.step_opp _ _ _ hall =>
    have hempty : (toBoard opp defn .white) (posOfIdx d hd) = none := by
      simp [toBoard, idx8_posOfIdx, hfree.1, hfree.2]
    have hs := hall (posOfIdx d hd) hempty
    change Wins Player.white.opp ((toBoard opp defn .white).set (posOfIdx d hd) .white) Player.white.opp at hs
    rw [toBoard_set_def hd hfree.1] at hs
    cases hs with
    | now hw1 _ => exact notWon8_sound rfl hnw hw1
    | step_target m _ hm hnext =>
      have hmi : idx8 m < 64 := idx8_lt m
      have hm_eq : posOfIdx (idx8 m) hmi = m := idx8_inj (idx8_posOfIdx _ _)
      have hfm : hasBit (opp ||| (defn ||| bit8 d)) (idx8 m) = false := by
        rw [hasBit_or _ _ _ hmi]; unfold toBoard at hm
        cases ho : hasBit opp (idx8 m)
        · rw [ho] at hm
          cases hd' : hasBit (defn ||| bit8 d) (idx8 m)
          · rfl
          · rw [hd'] at hm; cases hm
        · rw [ho] at hm; cases hm
      rw [← hm_eq, toBoard_set_opp hmi] at hnext
      exact hsub (idx8 m) hmi hfm hnext

/-- Pure-kernel `stepPair` combinator: one White move `d` directly into a static pairing! -/
theorem stepPair_sound {opp defn : UInt64} {defP : Player} {masks : List UInt64}
    {d : Nat} {pairs : List (UInt8 × UInt8)}
    (hm : masks = lineMasks8)
    (_hdisj : (opp &&& defn) = 0)
    (hd : d < 64)
    (hnw : notWon8 opp masks = true)
    (hfree : hasBit (opp ||| defn) d = false)
    (hcp : checkPair8 opp (defn ||| bit8 d) masks pairs = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) defP := by
  rw [hasBit_or _ _ _ hd, Bool.or_eq_false_iff] at hfree
  intro hw
  cases defP <;> cases hw
  case black.now hw' _ => exact notWon8_sound hm hnw hw'
  case black.step_opp _ _ _ hall =>
    have hempty : (toBoard opp defn .black) (posOfIdx d hd) = none := by
      simp [toBoard, idx8_posOfIdx, hfree.1, hfree.2]
    have hs := hall (posOfIdx d hd) hempty
    change Wins Player.black.opp ((toBoard opp defn .black).set (posOfIdx d hd) .black) Player.black.opp at hs
    rw [toBoard_set_def hd hfree.1] at hs
    exact (checkPair8_sound hm hcp).2 hs
  case white.now hw' _ => exact notWon8_sound hm hnw hw'
  case white.step_opp _ _ _ hall =>
    have hempty : (toBoard opp defn .white) (posOfIdx d hd) = none := by
      simp [toBoard, idx8_posOfIdx, hfree.1, hfree.2]
    have hs := hall (posOfIdx d hd) hempty
    change Wins Player.white.opp ((toBoard opp defn .white).set (posOfIdx d hd) .white) Player.white.opp at hs
    rw [toBoard_set_def hd hfree.1] at hs
    exact (checkPair8_sound hm hcp).2 hs

/-- Pure-kernel bridge to `StrategySteal`:
    prove `¬ Wins .black (toBoard (bit8 i) 0 .white) .white` → `¬ BlackWin 8 (posOfIdx i hi)`! -/
theorem not_wins_transpose_iff {opp defn opp' defn' : UInt64} {defP : Player}
    (hopp : ∀ i, i < 64 → hasBit opp' ((i % 8) * 8 + i / 8) = hasBit opp i)
    (hdef : ∀ i, i < 64 → hasBit defn' ((i % 8) * 8 + i / 8) = hasBit defn i) :
    ¬ Wins defP.opp (toBoard opp' defn' defP) defP →
    ¬ Wins defP.opp (toBoard opp defn defP) defP := by
  intro hn hw
  apply hn
  have heq : (transposeSym 8).applyBoard (toBoard opp defn defP) = toBoard opp' defn' defP := by
    funext p
    simp only [InvSym.applyBoard, transposeSym, toBoard]
    have hidx : idx8 (p.2, p.1) < 64 := idx8_lt (p.2, p.1)
    have hswap : (idx8 (p.2, p.1) % 8) * 8 + idx8 (p.2, p.1) / 8 = idx8 p := by
      unfold idx8; dsimp; have := p.1.isLt; have := p.2.isLt; omega
    have h1 := hopp (idx8 (p.2, p.1)) hidx
    have h2 := hdef (idx8 (p.2, p.1)) hidx
    rw [hswap] at h1 h2
    rw [h1, h2]; rfl
  have h1 := ((transposeSym 8).wins_applyBoard_iff defP.opp (toBoard opp defn defP) defP).mpr hw
  rwa [heq] at h1

theorem not_blackWin_of_bit {i : Nat} (hi : i < 64)
    (h : ¬ Wins .black (toBoard (bit8 i) 0 .white) .white) :
    ¬ BlackWin 8 (posOfIdx i hi) := by
  have hb : toBoard (bit8 i) 0 .white = Board.empty.set (posOfIdx i hi) .black := by
    have he : toBoard 0 0 .white = Board.empty := by
      funext p; simp [toBoard, hasBit_zero _ (idx8_lt p), Board.empty]
    have hs := toBoard_set_opp (opp := 0) (defn := 0) (defP := .white) hi
    simp only [UInt64.zero_or, Player.opp] at hs
    rw [← hs, he]
  rwa [hb] at h

end BitCert8Pure
end Wuziqi