import Wuziqi.BitCert8Pure

/-!
# Wuziqi.ResHyper8 — Pure-Kernel `UInt64` Residual-Hypergraph + `MBStrat8` for `8×8`!

Self-contained **100% pure Lean 4 kernel** checker (`0 sorry`, `0 native_decide`) operating
directly on `UInt64` bitmasks (`8×8 = 64`), avoiding all `Pos 8` / `List.contains` overhead:
- Outer pairs `P : List (UInt8 × UInt8)` (zero branching!).
- Residual set `R : List UInt8` (`|R| ≤ 18`) + edges `edges : List UInt64`.
- Explicit proof-carrying Breaker tree `MBStrat8` checked purely via `UInt64` bitwise ops!
-/

namespace Wuziqi
namespace ResHyper8

open Wuziqi.BitCert8Pure

inductive MBStrat8 where
  | done
  | bMove (d : UInt8) (sub : MBStrat8)
  | mBranch (passSub : MBStrat8) (replies : List (UInt8 × MBStrat8))

def lookup8 (r : Nat) : List (UInt8 × MBStrat8) → Option MBStrat8
  | [] => none
  | (k, s) :: rest => if k.toNat == r then some s else lookup8 r rest

def checkMB8 : Nat → List UInt8 → List UInt64 → Bool → MBStrat8 → Bool
  | _, _, edges, _, .done => edges.isEmpty
  | 0, _, edges, _, _ => edges.isEmpty
  | f + 1, R, edges, bTurn, .bMove d sub =>
    if edges.isEmpty then true
    else if !bTurn || edges.any (· == 0) || !R.contains d then false
    else checkMB8 f (R.erase d)
      (edges.filter (fun e => (e &&& bit8 d.toNat) == 0)) false sub
  | f + 1, R, edges, bTurn, .mBranch ps rs =>
    if edges.isEmpty then true
    else if bTurn || edges.any (· == 0) then false
    else
      checkMB8 f R edges true ps &&
      R.all fun r =>
        match lookup8 r.toNat rs with
        | none => false
        | some s => checkMB8 f (R.erase r)
            (edges.map (fun e => e &&& ~~~(bit8 r.toNat))) true s

private theorem testBit_uint64_ge_64 (a : UInt64) (i : Nat) (hi : ¬ i < 64) :
    a.toNat.testBit i = false := by
  have hle : 64 ≤ i := Nat.le_of_not_lt hi
  have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt hpow)

def listMask : List UInt8 → UInt64
  | [] => 0
  | r :: rs => bit8 r.toNat ||| listMask rs

private def toP : List (UInt8 × UInt8) → Pairing 8
  | [] => []
  | pr :: rest =>
    if h : pr.1.toNat < 64 ∧ pr.2.toNat < 64 then
      (posOfIdx pr.1.toNat h.1, posOfIdx pr.2.toNat h.2) :: toP rest
    else toP rest

private theorem hasBit_not (a : UInt64) (j : Nat) (hj : j < 64) :
    hasBit (~~~a) j = !hasBit a j := by
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_iff _ _ hj, Bool.not_eq_true']
  have h1 : (~~~a).toNat.testBit j = (~~~a).toBitVec.getLsbD j := rfl
  have h2 : a.toNat.testBit j = a.toBitVec.getLsbD j := rfl
  rw [h1, UInt64.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and, ← h2]
  cases ht : a.toNat.testBit j
  · simp [Bool.eq_false_iff.mpr (fun hb => by have := (hasBit_iff a j hj).mp hb; rw [ht] at this; cases this)]
  · simp [(hasBit_iff a j hj).mpr ht]

private theorem hasBit_and_not (a : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    hasBit (a &&& ~~~(bit8 i)) j = (hasBit a j && decide (i ≠ j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, hasBit_iff _ _ hj, UInt64.toNat_and, Nat.testBit_and,
      Bool.and_eq_true, ← hasBit_iff a j hj, ← hasBit_iff (~~~(bit8 i)) j hj,
      hasBit_not (bit8 i) j hj, hasBit_bit8 i j hi hj]
  cases hij : decide (i = j) <;> simp_all

private theorem mem_erase_of_ne {α : Type _} [BEq α] [LawfulBEq α] {x y : α} {l : List α}
    (h : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases ha : (a == y) = true
    · rw [ite_eq_left ha]
      have := eq_of_beq ha; subst this
      rcases List.mem_cons.mp h with rfl | ht
      · exact absurd rfl hne
      · exact ht
    · rw [ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht)

private theorem not_mem_of_nodup_erase {α : Type _} [BEq α] [LawfulBEq α] {x : α} {l : List α}
    (hnd : l.Nodup) : x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd; simp only [List.erase_cons]
    by_cases ha : (a == x) = true
    · rw [ite_eq_left ha]; have := eq_of_beq ha; subst this; exact hnd.1
    · rw [ite_eq_right ha]; simp only [List.mem_cons, not_or]
      exact ⟨fun h => ha (beq_iff_eq.mpr h.symm), ih hnd.2⟩

/-- Pure-kernel state invariant on `8×8` `UInt64` bitboards. -/
def ResInv (opp defn : UInt64) (P : List (UInt8 × UInt8)) (R : List UInt8)
    (edges : List UInt64) (pending : Option Nat) : Prop :=
  (opp &&& defn) = 0 ∧
  (∀ pr ∈ P, pr.1.toNat < 64 ∧ pr.2.toNat < 64 ∧ pr.1.toNat ≠ pr.2.toNat ∧
    hasBit (opp ||| defn) pr.1.toNat = false ∧ hasBit (opp ||| defn) pr.2.toNat = false) ∧
  (P.flatMap (fun pr => [pr.1.toNat, pr.2.toNat])).Nodup ∧
  R.Nodup ∧
  (∀ r ∈ R, r.toNat < 64 ∧ hasBit (opp ||| defn) r.toNat = false) ∧
  (∀ r ∈ R, ∀ pr ∈ P, r.toNat ≠ pr.1.toNat ∧ r.toNat ≠ pr.2.toNat) ∧
  (∀ e ∈ edges, ∀ i, i < 64 → hasBit e i = true → ∃ r ∈ R, r.toNat = i) ∧
  (match pending with
   | none => True
   | some v => v < 64 ∧ hasBit (opp ||| defn) v = false ∧
     (∀ pr ∈ P, v ≠ pr.1.toNat ∧ v ≠ pr.2.toNat) ∧ (∀ r ∈ R, v ≠ r.toNat)) ∧
  (∀ w : Line5 8,
    (lineMask w &&& defn != 0) = true ∨
    (∃ pr ∈ P, hasBit (lineMask w) pr.1.toNat = true ∧ hasBit (lineMask w) pr.2.toNat = true) ∨
    (match pending with
     | none => False
     | some v => hasBit (lineMask w) v = true) ∨
    (∃ e ∈ edges, (lineMask w &&& e) = e))

private theorem not_wonBy_of_resInv {opp defn : UInt64} {defP : Player}
    {P : List (UInt8 × UInt8)} {R : List UInt8} {edges : List UInt64} {pending : Option Nat}
    (hv : ResInv opp defn P R edges pending) (hne : edges.any (· == 0) = false) :
    ¬ WonBy (toBoard opp defn defP) defP.opp := by
  rintro ⟨w, hw⟩
  obtain ⟨hdisj, hP, _, _, hR, _, hE, hpend, hcov⟩ := hv
  have bit_opp : ∀ i, i < 64 → hasBit (lineMask w) i = true → hasBit opp i = true := by
    intro i hi hl
    rcases (hasBit_lineMask w i hi).mp hl with ⟨k, hk⟩
    have hc := hw k; unfold toBoard at hc; rw [hk] at hc
    cases ho : hasBit opp i
    · rw [ho] at hc
      cases hd : hasBit defn i
      · rw [hd] at hc; cases hc
      · rw [hd] at hc; exact absurd (Option.some.inj hc) (Player.ne_opp defP)
    · rfl
  rcases hcov w with hblk | ⟨pr, hpr, h1, _⟩ | hpv | ⟨e, he, hsub⟩
  · rcases (and_ne_zero_iff (lineMask w) defn).mp hblk with ⟨i, hi, hl, hd⟩
    exact (and_eq_zero_iff opp defn).mp hdisj i hi ⟨bit_opp i hi hl, hd⟩
  · obtain ⟨hu, _, _, hfu, _⟩ := hP pr hpr
    rw [hasBit_or _ _ _ hu, Bool.or_eq_false_iff] at hfu
    have := bit_opp pr.1.toNat hu h1; rw [hfu.1] at this; cases this
  · cases pending with
    | none => exact hpv
    | some v =>
      obtain ⟨hv64, hfv, _, _⟩ := hpend
      rw [hasBit_or _ _ _ hv64, Bool.or_eq_false_iff] at hfv
      have := bit_opp v hv64 hpv; rw [hfv.1] at this; cases this
  · have he0 : e ≠ 0 := fun hz => by
      have : edges.any (· == 0) = true := List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hz⟩
      rw [this] at hne; cases hne
    have ⟨i, hi, hbi⟩ : ∃ i, i < 64 ∧ hasBit e i = true := by
      apply Classical.byContradiction; intro hc; apply he0
      apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit]
      by_cases hi : i < 64
      · cases hb : e.toNat.testBit i
        · rfl
        · exact absurd ⟨i, hi, (hasBit_iff e i hi).mpr hb⟩ hc
      · exact testBit_uint64_ge_64 e i hi
    have hwl : hasBit (lineMask w) i = true := by
      have := congrArg (fun x : UInt64 => x.toNat.testBit i) hsub
      rw [UInt64.toNat_and, Nat.testBit_and] at this
      have hei := (hasBit_iff e i hi).mp hbi
      rw [hei, Bool.and_true] at this
      exact (hasBit_iff _ _ hi).mpr this
    obtain ⟨r, hr, hri⟩ := hE e he i hi hbi
    have hfr := (hR r hr).2; rw [hri, hasBit_or _ _ _ hi, Bool.or_eq_false_iff] at hfr
    have := bit_opp i hi hwl; rw [hfr.1] at this; cases this

private theorem checkMB8_not_empty {f : Nat} {R : List UInt8} {edges : List UInt64}
    {bTurn : Bool} {st : MBStrat8} (h : checkMB8 f R edges bTurn st = true) :
    edges.any (· == 0) = false := by
  cases f with
  | zero =>
    cases st <;> (simp only [checkMB8] at h; have := List.isEmpty_iff.mp h; subst this; rfl)
  | succ f' =>
    cases st with
    | done =>
      simp only [checkMB8] at h; have := List.isEmpty_iff.mp h; subst this; rfl
    | bMove d sub =>
      simp only [checkMB8] at h
      by_cases he : edges.isEmpty = true
      · have := List.isEmpty_iff.mp he; subst this; rfl
      · rw [ite_eq_right he] at h
        by_cases ha : edges.any (· == 0) = true
        · have : (!bTurn || edges.any (· == 0) || !R.contains d) = true := by simp [ha]
          rw [ite_eq_left this] at h; cases h
        · exact Bool.eq_false_iff.mpr ha
    | mBranch ps rs =>
      simp only [checkMB8] at h
      by_cases he : edges.isEmpty = true
      · have := List.isEmpty_iff.mp he; subst this; rfl
      · rw [ite_eq_right he] at h
        by_cases ha : edges.any (· == 0) = true
        · have : (bTurn || edges.any (· == 0)) = true := by simp [ha]
          rw [ite_eq_left this] at h; cases h
        · exact Bool.eq_false_iff.mpr ha

private theorem mem_pair_find {P : List (UInt8 × UInt8)} {m : Nat}
    (h : m ∈ P.flatMap (fun pr => [pr.1.toNat, pr.2.toNat])) :
    ∃ pr ∈ P, pr.1.toNat = m ∨ pr.2.toNat = m := by
  induction P with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | ht
    · exact ⟨hd, List.mem_cons_self, Or.inl rfl⟩
    · exact ⟨hd, List.mem_cons_self, Or.inr rfl⟩
    · rcases ih ht with ⟨pr, hpr, hp⟩
      exact ⟨pr, List.mem_cons_of_mem _ hpr, hp⟩

private theorem erase_pair_P {P : List (UInt8 × UInt8)} {pr : UInt8 × UInt8}
    (hnd : (P.flatMap (fun p => [p.1.toNat, p.2.toNat])).Nodup) (hmem : pr ∈ P) :
    ∃ P' : List (UInt8 × UInt8),
      (P'.flatMap (fun p => [p.1.toNat, p.2.toNat])).Nodup ∧
      (∀ q ∈ P', q ∈ P ∧ q.1.toNat ≠ pr.1.toNat ∧ q.1.toNat ≠ pr.2.toNat ∧
        q.2.toNat ≠ pr.1.toNat ∧ q.2.toNat ≠ pr.2.toNat) ∧
      (∀ q ∈ P, q = pr ∨ q ∈ P') := by
  induction P with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨h12, h1t⟩, h2t, hndt⟩
    rcases List.mem_cons.mp hmem with rfl | ht
    · refine ⟨tl, hndt, ?_, ?_⟩
      · intro q hq
        have hq1 : q.1.toNat ∈ tl.flatMap (fun p => [p.1.toNat, p.2.toNat]) :=
          List.mem_flatMap.mpr ⟨q, hq, by simp⟩
        have hq2 : q.2.toNat ∈ tl.flatMap (fun p => [p.1.toNat, p.2.toNat]) :=
          List.mem_flatMap.mpr ⟨q, hq, by simp⟩
        exact ⟨List.mem_cons_of_mem _ hq,
          fun e => h1t (by rwa [← e]), fun e => h2t (by rwa [← e]),
          fun e => h1t (by rwa [← e]), fun e => h2t (by rwa [← e])⟩
      · intro q hq; exact List.mem_cons.mp hq
    · obtain ⟨P', hnd', hsub', hcov'⟩ := ih hndt ht
      have hpr1 : pr.1.toNat ∈ tl.flatMap (fun p => [p.1.toNat, p.2.toNat]) :=
        List.mem_flatMap.mpr ⟨pr, ht, by simp⟩
      have hpr2 : pr.2.toNat ∈ tl.flatMap (fun p => [p.1.toNat, p.2.toNat]) :=
        List.mem_flatMap.mpr ⟨pr, ht, by simp⟩
      refine ⟨hd :: P', ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, not_or]
        have sub_f : ∀ x, x ∈ P'.flatMap (fun p => [p.1.toNat, p.2.toNat]) →
            x ∈ tl.flatMap (fun p => [p.1.toNat, p.2.toNat]) := by
          intro x hx
          rcases List.mem_flatMap.mp hx with ⟨q, hq, hxq⟩
          exact List.mem_flatMap.mpr ⟨q, (hsub' q hq).1, hxq⟩
        exact ⟨⟨h12, fun h => h1t (sub_f _ h)⟩, fun h => h2t (sub_f _ h), hnd'⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact ⟨List.mem_cons_self,
            fun e => h1t (by rwa [e]), fun e => h1t (by rwa [e]),
            fun e => h2t (by rwa [e]), fun e => h2t (by rwa [e])⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub' q hqt
          exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4, h5⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact Or.inr List.mem_cons_self
        · rcases hcov' q hqt with rfl | hm'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hm')

private theorem and_sub_not_eq {L e : UInt64} {m : Nat} (hm : m < 64)
    (h : (L &&& e) = e) : (L &&& (e &&& ~~~(bit8 m))) = (e &&& ~~~(bit8 m)) := by
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun x : UInt64 => x.toNat.testBit i) h
  simp only [UInt64.toNat_and, Nat.testBit_and] at ht ⊢
  rw [← Bool.and_assoc, ht]

private theorem blk_or_bit {L defn : UInt64} {d : Nat} (hd : d < 64)
    (h : (L &&& defn != 0) = true) : (L &&& (defn ||| bit8 d) != 0) = true := by
  rcases (and_ne_zero_iff L defn).mp h with ⟨i, hi, hl, hdi⟩
  exact (and_ne_zero_iff L _).mpr ⟨i, hi, hl, by rw [hasBit_or _ _ _ hi, hdi]; simp⟩

private theorem disj_add_opp {opp defn : UInt64} {m : Nat} (hm : m < 64)
    (hdisj : (opp &&& defn) = 0) (hf : hasBit (opp ||| defn) m = false) :
    ((opp ||| bit8 m) &&& defn) = 0 := by
  rw [hasBit_or _ _ _ hm, Bool.or_eq_false_iff] at hf
  apply (and_eq_zero_iff _ _).mpr
  intro i hi ⟨ho, hd⟩
  rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at ho
  rcases ho with ho' | hb
  · exact (and_eq_zero_iff opp defn).mp hdisj i hi ⟨ho', hd⟩
  · rw [hasBit_bit8 m i hm hi, decide_eq_true_eq] at hb; subst hb; rw [hd] at hf; cases hf.2

private theorem disj_add_def {opp defn : UInt64} {d : Nat} (hd : d < 64)
    (hdisj : (opp &&& defn) = 0) (hf : hasBit (opp ||| defn) d = false) :
    (opp &&& (defn ||| bit8 d)) = 0 := by
  rw [hasBit_or _ _ _ hd, Bool.or_eq_false_iff] at hf
  apply (and_eq_zero_iff _ _).mpr
  intro i hi ⟨ho, hd'⟩
  rw [hasBit_or _ _ _ hi, Bool.or_eq_true] at hd'
  rcases hd' with h | hb
  · exact (and_eq_zero_iff opp defn).mp hdisj i hi ⟨ho, h⟩
  · rw [hasBit_bit8 d i hd hi, decide_eq_true_eq] at hb; subst hb; rw [ho] at hf; cases hf.1

private theorem free_after_opp {opp defn : UInt64} {m k : Nat} (hm : m < 64) (hk : k < 64)
    (hne : k ≠ m) (hf : hasBit (opp ||| defn) k = false) :
    hasBit ((opp ||| bit8 m) ||| defn) k = false := by
  rw [hasBit_or _ _ _ hk, hasBit_or _ _ _ hk, hasBit_bit8 m k hm hk,
      decide_eq_false (Ne.symm hne)]
  rw [hasBit_or _ _ _ hk, Bool.or_eq_false_iff] at hf
  simp [hf.1, hf.2]

private theorem free_after_def {opp defn : UInt64} {d k : Nat} (hd : d < 64) (hk : k < 64)
    (hne : k ≠ d) (hf : hasBit (opp ||| defn) k = false) :
    hasBit (opp ||| (defn ||| bit8 d)) k = false := by
  rw [hasBit_or _ _ _ hk, hasBit_or _ _ _ hk, hasBit_bit8 d k hd hk,
      decide_eq_false (Ne.symm hne)]
  rw [hasBit_or _ _ _ hk, Bool.or_eq_false_iff] at hf
  simp [hf.1, hf.2]

/-- Main pure-kernel soundness theorem for `ResHyper8` (`0 sorry`, `0 native_decide`!). -/
private theorem mb8_sound_aux {defP : Player} {b : Board 8} {turn : Player}
    (hw : Wins defP.opp b turn) :
    ∀ (fuel : Nat) (opp defn : UInt64) (P : List (UInt8 × UInt8)) (R : List UInt8)
      (edges : List UInt64) (pending : Option Nat) (st : MBStrat8),
      toBoard opp defn defP = b →
      ResInv opp defn P R edges pending →
      checkMB8 fuel R edges (match pending with | some _ => false | none => decide (turn = defP)) st = true →
      (turn = defP.opp → pending = none) →
      False := by
  induction hw with
  | now hwin _ =>
    intro fuel opp defn P R edges pending st hb hv hmb _
    subst hb; exact not_wonBy_of_resInv hv (checkMB8_not_empty hmb) hwin
  | @step_target b' m _ hm hsub ih =>
    intro fuel opp defn P R edges pending st hb hv hmb hp
    have hpend : pending = none := hp rfl; subst hpend
    dsimp only at hmb; rw [decide_eq_false (Player.opp_ne defP)] at hmb
    subst hb
    obtain ⟨hdisj, hP, hndP, hndR, hR, hRP, hE, _, hcov⟩ := hv
    have hmi : idx8 m < 64 := idx8_lt m
    have hm_free : hasBit (opp ||| defn) (idx8 m) = false := by
      rw [hasBit_or _ _ _ hmi]; unfold toBoard at hm
      cases ho : hasBit opp (idx8 m)
      · rw [ho] at hm; cases hd : hasBit defn (idx8 m)
        · rfl
        · rw [hd] at hm; cases hm
      · rw [ho] at hm; cases hm
    have hset_opp : (toBoard opp defn defP).set m defP.opp = toBoard (opp ||| bit8 (idx8 m)) defn defP := by
      have hm_eq : posOfIdx (idx8 m) hmi = m := idx8_inj (idx8_posOfIdx _ _)
      rw [← hm_eq, toBoard_set_opp hmi, idx8_posOfIdx]
    have hdisj' := disj_add_opp hmi hdisj hm_free
    -- Case 1: `m` is in an outer pair `P`! Answer with its partner `v` next ply!
    by_cases hmP : idx8 m ∈ P.flatMap (fun p => [p.1.toNat, p.2.toNat])
    · obtain ⟨pr, hpr, hside⟩ := mem_pair_find hmP
      obtain ⟨P', hndP', hsubP', hcovP'⟩ := erase_pair_P hndP hpr
      obtain ⟨hu, hv64, huv, hfu, hfv⟩ := hP pr hpr
      let v := if pr.1.toNat = idx8 m then pr.2.toNat else pr.1.toNat
      have hv_lt : v < 64 := by dsimp [v]; split <;> assumption
      have hv_f : hasBit (opp ||| defn) v = false := by dsimp [v]; split <;> assumption
      have hv_ne_m : v ≠ idx8 m := by
        dsimp [v]; by_cases h1 : pr.1.toNat = idx8 m
        · rw [ite_eq_left h1]; intro h2; exact huv (h1.trans h2.symm)
        · rw [ite_eq_right h1]; exact h1
      have hinv' : ResInv (opp ||| bit8 (idx8 m)) defn P' R edges (some v) := by
        refine ⟨hdisj', ?_, hndP', hndR, ?_, ?_, hE, ?_, ?_⟩
        · intro q hq; obtain ⟨hqP, h1, h2, h3, h4⟩ := hsubP' q hq
          obtain ⟨qu, qv, quv, qfu, qfv⟩ := hP q hqP
          refine ⟨qu, qv, quv, ?_, ?_⟩
          · exact free_after_opp hmi qu (by rcases hside with hs | hs <;> rw [← hs] <;> assumption) qfu
          · exact free_after_opp hmi qv (by rcases hside with hs | hs <;> rw [← hs] <;> assumption) qfv
        · intro r hr; obtain ⟨hr64, hfr⟩ := hR r hr
          have hrne : r.toNat ≠ idx8 m := by
            rcases hside with h1 | h2
            · rw [← h1]; exact (hRP r hr pr hpr).1
            · rw [← h2]; exact (hRP r hr pr hpr).2
          exact ⟨hr64, free_after_opp hmi hr64 hrne hfr⟩
        · intro r hr q hq; exact hRP r hr q (hsubP' q hq).1
        · refine ⟨hv_lt, free_after_opp hmi hv_lt hv_ne_m hv_f, ?_, ?_⟩
          · intro q hq; obtain ⟨_, h1, h2, h3, h4⟩ := hsubP' q hq
            dsimp [v]; by_cases hp1 : pr.1.toNat = idx8 m
            · rw [ite_eq_left hp1]; exact ⟨h2.symm, h4.symm⟩
            · rw [ite_eq_right hp1]; exact ⟨h1.symm, h3.symm⟩
          · intro r hr; dsimp [v]; by_cases hp1 : pr.1.toNat = idx8 m
            · rw [ite_eq_left hp1]; exact (hRP r hr pr hpr).2.symm
            · rw [ite_eq_right hp1]; exact (hRP r hr pr hpr).1.symm
        · intro w
          rcases hcov w with hb' | ⟨q, hq, hc1, hc2⟩ | hf | he
          · exact Or.inl hb'
          · rcases hcovP' q hq with rfl | hq'
            · right; right; left; dsimp [v]
              by_cases hp1 : q.1.toNat = idx8 m
              · rw [ite_eq_left hp1]; exact hc2
              · rw [ite_eq_right hp1]; exact hc1
            · exact Or.inr (Or.inl ⟨q, hq', hc1, hc2⟩)
          · exact False.elim hf
          · exact Or.inr (Or.inr (Or.inr he))
      exact ih fuel (opp ||| bit8 (idx8 m)) defn P' R edges (some v) st hset_opp.symm hinv' hmb
        (fun h => absurd (by simpa [Player.opp_opp] using h) (Player.ne_opp defP))
    · -- Case 2: `m ∉ P`!
      have hm_not_pr : ∀ pr ∈ P, idx8 m ≠ pr.1.toNat ∧ idx8 m ≠ pr.2.toNat := by
        intro pr hpr; constructor
        · intro e; exact hmP (List.mem_flatMap.mpr ⟨pr, hpr, by simp [e]⟩)
        · intro e; exact hmP (List.mem_flatMap.mpr ⟨pr, hpr, by simp [e]⟩)
      by_cases hempty : edges.isEmpty = true
      · have henil : edges = [] := List.isEmpty_iff.mp hempty; subst henil
        let mu : UInt8 := (idx8 m).toUInt8
        have hmu_nat : mu.toNat = idx8 m := by
          change (idx8 m) % 256 = idx8 m; exact Nat.mod_eq_of_lt (by omega)
        let R' := if mu ∈ R then R.erase mu else R
        have hinv' : ResInv (opp ||| bit8 (idx8 m)) defn P R' [] none := by
          refine ⟨hdisj', ?_, hndP, ?_, ?_, ?_, (fun _ h => by cases h), trivial, ?_⟩
          · intro q hq; obtain ⟨qu, qv, quv, qfu, qfv⟩ := hP q hq
            exact ⟨qu, qv, quv,
              free_after_opp hmi qu (hm_not_pr q hq).1.symm qfu,
              free_after_opp hmi qv (hm_not_pr q hq).2.symm qfv⟩
          · dsimp [R']; split
            · exact hndR.erase mu
            · exact hndR
          · intro r hr; dsimp [R'] at hr; by_cases hmr : mu ∈ R
            · rw [ite_eq_left hmr] at hr
              have hne : r.toNat ≠ idx8 m := fun e => by
                have hrm : r = mu := UInt8.toNat_inj.mp (e.trans hmu_nat.symm)
                subst hrm; exact not_mem_of_nodup_erase hndR hr
              obtain ⟨hr64, hfr⟩ := hR r (List.mem_of_mem_erase hr)
              exact ⟨hr64, free_after_opp hmi hr64 hne hfr⟩
            · rw [ite_eq_right hmr] at hr
              have hne : r.toNat ≠ idx8 m := fun e =>
                hmr (by rwa [show mu = r from UInt8.toNat_inj.mp (hmu_nat.trans e.symm)])
              obtain ⟨hr64, hfr⟩ := hR r hr
              exact ⟨hr64, free_after_opp hmi hr64 hne hfr⟩
          · intro r hr q hq; dsimp [R'] at hr; split at hr
            · exact hRP r (List.mem_of_mem_erase hr) q hq
            · exact hRP r hr q hq
          · intro w
            rcases hcov w with hb' | hp' | hf | ⟨e, he, _⟩
            · exact Or.inl hb'
            · exact Or.inr (Or.inl hp')
            · exact False.elim hf
            · cases he
        exact ih 0 (opp ||| bit8 (idx8 m)) defn P R' [] none .done hset_opp.symm hinv' rfl (fun _ => rfl)
      · cases fuel with
        | zero =>
          cases st <;> (simp only [checkMB8] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb)
        | succ f =>
          cases st with
          | done => simp only [checkMB8] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb
          | bMove d sub =>
            simp only [checkMB8] at hmb; rw [ite_eq_right hempty] at hmb
            have : (!false || edges.any (· == 0) || !R.contains d) = true := by simp
            rw [ite_eq_left this] at hmb; cases hmb
          | mBranch passSub reps =>
            simp only [checkMB8] at hmb; rw [ite_eq_right hempty] at hmb
            by_cases ha : edges.any (· == 0) = true
            · have : (false || edges.any (· == 0)) = true := by simp [ha]
              rw [ite_eq_left this] at hmb; cases hmb
            · have hg : (false || edges.any (· == 0)) = false := by simp [Bool.eq_false_iff.mpr ha]
              rw [ite_eq_right (by simp [hg])] at hmb
              simp only [Bool.and_eq_true, List.all_eq_true] at hmb
              obtain ⟨hpass, hRall⟩ := hmb
              let mu : UInt8 := (idx8 m).toUInt8
              have hmu_nat : mu.toNat = idx8 m := by
                change (idx8 m) % 256 = idx8 m; exact Nat.mod_eq_of_lt (by omega)
              by_cases hmr : mu ∈ R
              · have hm_ok := hRall mu hmr
                rw [hmu_nat] at hm_ok
                cases hlk : lookup8 (idx8 m) reps with
                | none => rw [hlk] at hm_ok; cases hm_ok
                | some sub =>
                  rw [hlk] at hm_ok
                  let edges' := edges.map (fun e => e &&& ~~~(bit8 (idx8 m)))
                  have hinv' : ResInv (opp ||| bit8 (idx8 m)) defn P (R.erase mu) edges' none := by
                    refine ⟨hdisj', ?_, hndP, hndR.erase mu, ?_, ?_, ?_, trivial, ?_⟩
                    · intro q hq; obtain ⟨qu, qv, quv, qfu, qfv⟩ := hP q hq
                      exact ⟨qu, qv, quv,
                        free_after_opp hmi qu (hm_not_pr q hq).1.symm qfu,
                        free_after_opp hmi qv (hm_not_pr q hq).2.symm qfv⟩
                    · intro r hr
                      have hne : r.toNat ≠ idx8 m := fun e => by
                        have hrm : r = mu := UInt8.toNat_inj.mp (e.trans hmu_nat.symm)
                        subst hrm; exact not_mem_of_nodup_erase hndR hr
                      obtain ⟨hr64, hfr⟩ := hR r (List.mem_of_mem_erase hr)
                      exact ⟨hr64, free_after_opp hmi hr64 hne hfr⟩
                    · intro r hr q hq; exact hRP r (List.mem_of_mem_erase hr) q hq
                    · intro e' he' i hi hbi
                      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
                      rw [hasBit_and_not e (idx8 m) i hmi hi, Bool.and_eq_true, decide_eq_true_eq] at hbi
                      obtain ⟨r, hr, hri⟩ := hE e he i hi hbi.1
                      have hne : r ≠ mu := fun eq => hbi.2 (by rw [← hri, eq, hmu_nat])
                      exact ⟨r, mem_erase_of_ne hr hne, hri⟩
                    · intro w
                      rcases hcov w with hb' | hp' | hf | ⟨e, he, hsube⟩
                      · exact Or.inl hb'
                      · exact Or.inr (Or.inl hp')
                      · exact False.elim hf
                      · right; right; right
                        exact ⟨e &&& ~~~(bit8 (idx8 m)), List.mem_map_of_mem he,
                          and_sub_not_eq hmi hsube⟩
                  exact ih f (opp ||| bit8 (idx8 m)) defn P (R.erase mu) edges' none sub hset_opp.symm hinv'
                    (by dsimp only; rw [Player.opp_opp, decide_eq_true rfl]; exact hm_ok) (fun _ => rfl)
              · have hinv' : ResInv (opp ||| bit8 (idx8 m)) defn P R edges none := by
                  refine ⟨hdisj', ?_, hndP, hndR, ?_, hRP, hE, trivial, hcov⟩
                  · intro q hq; obtain ⟨qu, qv, quv, qfu, qfv⟩ := hP q hq
                    exact ⟨qu, qv, quv,
                      free_after_opp hmi qu (hm_not_pr q hq).1.symm qfu,
                      free_after_opp hmi qv (hm_not_pr q hq).2.symm qfv⟩
                  · intro r hr
                    have hne : r.toNat ≠ idx8 m := fun e =>
                      hmr (by rwa [show mu = r from UInt8.toNat_inj.mp (hmu_nat.trans e.symm)])
                    obtain ⟨hr64, hfr⟩ := hR r hr
                    exact ⟨hr64, free_after_opp hmi hr64 hne hfr⟩
                exact ih f (opp ||| bit8 (idx8 m)) defn P R edges none passSub hset_opp.symm hinv'
                  (by dsimp only; rw [Player.opp_opp, decide_eq_true rfl]; exact hpass) (fun _ => rfl)
  | @step_opp b' hnt hno hex hall ih =>
    intro fuel opp defn P R edges pending st hb hv hmb _
    subst hb
    obtain ⟨hdisj, hP, hndP, hndR, hR, hRP, hE, hpend, hcov⟩ := hv
    cases pending with
    | some v =>
      obtain ⟨hv64, hfv, hvP, hvR⟩ := hpend
      have hv_emp : (toBoard opp defn defP) (posOfIdx v hv64) = none := by
        rw [hasBit_or _ _ _ hv64, Bool.or_eq_false_iff] at hfv
        simp [toBoard, idx8_posOfIdx, hfv.1, hfv.2]
      have hset_def : (toBoard opp defn defP).set (posOfIdx v hv64) defP =
          toBoard opp (defn ||| bit8 v) defP := by
        rw [hasBit_or _ _ _ hv64, Bool.or_eq_false_iff] at hfv
        exact toBoard_set_def hv64 hfv.1
      have hinv' : ResInv opp (defn ||| bit8 v) P R edges none := by
        refine ⟨disj_add_def hv64 hdisj hfv, ?_, hndP, hndR, ?_, hRP, hE, trivial, ?_⟩
        · intro q hq; obtain ⟨qu, qv, quv, qfu, qfv⟩ := hP q hq
          exact ⟨qu, qv, quv,
            free_after_def hv64 qu (hvP q hq).1.symm qfu,
            free_after_def hv64 qv (hvP q hq).2.symm qfv⟩
        · intro r hr; obtain ⟨hr64, hfr⟩ := hR r hr
          exact ⟨hr64, free_after_def hv64 hr64 (hvR r hr).symm hfr⟩
        · intro w
          rcases hcov w with hblk | hp' | hlv | he
          · exact Or.inl (blk_or_bit hv64 hblk)
          · exact Or.inr (Or.inl hp')
          · left; exact (and_ne_zero_iff (lineMask w) _).mpr ⟨v, hv64, hlv,
              by rw [hasBit_or _ _ _ hv64, hasBit_bit8 v v hv64 hv64]; simp⟩
          · exact Or.inr (Or.inr (Or.inr he))
      exact ih (posOfIdx v hv64) hv_emp fuel opp (defn ||| bit8 v) P R edges none st
        (by rw [Player.opp_opp]; exact hset_def.symm) (by simpa [Player.opp_opp] using hinv')
        (by dsimp only at hmb ⊢; rw [decide_eq_false (Player.opp_ne defP)]; exact hmb)
        (fun _ => rfl)
    | none =>
      dsimp only at hmb; rw [Player.opp_opp, decide_eq_true rfl] at hmb
      by_cases hempty : edges.isEmpty = true
      · have henil : edges = [] := List.isEmpty_iff.mp hempty; subst henil
        have hP_sub : ∀ (L : List (UInt8 × UInt8)) (p : Pos 8),
            p ∈ Pairing.endpoints (toP L) →
            idx8 p ∈ L.flatMap (fun q => [q.1.toNat, q.2.toNat]) := by
          intro L; induction L with
          | nil => intro p hp; simp [toP, Pairing.endpoints] at hp
          | cons q qt ihq =>
            intro p hp
            dsimp only [toP] at hp
            split at hp
            · next hq =>
              simp only [Pairing.endpoints, List.mem_cons] at hp
              rcases hp with rfl | rfl | ht'
              · rw [idx8_posOfIdx]; exact List.mem_flatMap.mpr ⟨q, List.mem_cons_self, by simp⟩
              · rw [idx8_posOfIdx]; exact List.mem_flatMap.mpr ⟨q, List.mem_cons_self, by simp⟩
              · exact List.mem_append_right _ (ihq p ht')
            · exact List.mem_append_right _ (ihq p hp)
        have hP_val : ∀ (L : List (UInt8 × UInt8)),
            (∀ pr ∈ L, pr.1.toNat < 64 ∧ pr.2.toNat < 64 ∧ pr.1.toNat ≠ pr.2.toNat ∧
              hasBit (opp ||| defn) pr.1.toNat = false ∧ hasBit (opp ||| defn) pr.2.toNat = false) →
            (L.flatMap (fun pr => [pr.1.toNat, pr.2.toNat])).Nodup →
            (Pairing.endpoints (toP L)).Nodup ∧
            (∀ p ∈ Pairing.endpoints (toP L), toBoard opp defn defP p = none) ∧
            (∀ pr ∈ L, ∃ hp : pr.1.toNat < 64 ∧ pr.2.toNat < 64,
              (posOfIdx pr.1.toNat hp.1, posOfIdx pr.2.toNat hp.2) ∈ toP L) := by
          intro L; induction L with
          | nil => intro _ _; simp [toP, Pairing.endpoints]
          | cons pr tl ihL =>
            intro hpL hndL
            obtain ⟨hu, hv64, huv, hfu, hfv⟩ := hpL pr List.mem_cons_self
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.nodup_cons, List.mem_cons, not_or] at hndL
            obtain ⟨hndt, hft, hmemt⟩ := ihL (fun q hq => hpL q (List.mem_cons_of_mem _ hq)) hndL.2.2
            have heq : toP (pr :: tl) = (posOfIdx pr.1.toNat hu, posOfIdx pr.2.toNat hv64) :: toP tl := by
              simp [toP, hu, hv64]
            rw [heq]
            have hpu_ne : posOfIdx pr.1.toNat hu ≠ posOfIdx pr.2.toNat hv64 := fun e =>
              huv (by have := congrArg idx8 e; rwa [idx8_posOfIdx, idx8_posOfIdx] at this)
            refine ⟨?_, ?_, ?_⟩
            · simp only [Pairing.endpoints, List.nodup_cons, List.mem_cons, not_or]
              refine ⟨⟨hpu_ne, fun hm => hndL.1.2 (by have := hP_sub tl _ hm; rwa [idx8_posOfIdx] at this)⟩,
                fun hm => hndL.2.1 (by have := hP_sub tl _ hm; rwa [idx8_posOfIdx] at this), hndt⟩
            · intro p hp
              simp only [Pairing.endpoints, List.mem_cons] at hp
              rcases hp with rfl | rfl | ht'
              · rw [hasBit_or _ _ _ hu, Bool.or_eq_false_iff] at hfu
                simp [toBoard, idx8_posOfIdx, hfu.1, hfu.2]
              · rw [hasBit_or _ _ _ hv64, Bool.or_eq_false_iff] at hfv
                simp [toBoard, idx8_posOfIdx, hfv.1, hfv.2]
              · exact hft p ht'
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hqt
              · exact ⟨⟨hu, hv64⟩, List.mem_cons_self⟩
              · obtain ⟨hqp, hqm⟩ := hmemt q hqt
                exact ⟨hqp, List.mem_cons_of_mem _ hqm⟩
        obtain ⟨hndE, hfE, hmemE⟩ := hP_val P hP hndP
        have hvP : Pairing.Valid (toBoard opp defn defP) defP (toP P) := by
          refine ⟨hndE, hfE, ?_⟩
          intro w hnb
          rcases hcov w with hblk | ⟨pr, hpr, h1, h2⟩ | hf | ⟨e, he, _⟩
          · exfalso
            rcases (and_ne_zero_iff (lineMask w) defn).mp hblk with ⟨i, hi, hl, hdi⟩
            rcases (hasBit_lineMask w i hi).mp hl with ⟨k, hk⟩
            have ho_f : hasBit opp i = false := by
              cases hbo : hasBit opp i
              · rfl
              · exact absurd ⟨hbo, hdi⟩ ((and_eq_zero_iff opp defn).mp hdisj i hi)
            exact hnb ⟨k, by simp [toBoard, hk, ho_f, hdi]⟩
          · obtain ⟨⟨hu, hv64⟩, hqm⟩ := hmemE pr hpr
            rcases (hasBit_lineMask w pr.1.toNat hu).mp h1 with ⟨k1, hk1⟩
            rcases (hasBit_lineMask w pr.2.toNat hv64).mp h2 with ⟨k2, hk2⟩
            exact ⟨(posOfIdx pr.1.toNat hu, posOfIdx pr.2.toNat hv64), hqm,
              ⟨k1, idx8_inj (hk1.trans (idx8_posOfIdx _ hu).symm)⟩,
              ⟨k2, idx8_inj (hk2.trans (idx8_posOfIdx _ hv64).symm)⟩⟩
          · exact False.elim hf
          · cases he
        exact Pairing.pairing_prevents_win hvP (Wins.step_opp hnt hno hex hall)
      · cases fuel with
        | zero =>
          cases st <;> (simp only [checkMB8] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb)
        | succ f =>
          cases st with
          | done => simp only [checkMB8] at hmb; rw [Bool.eq_false_iff.mpr hempty] at hmb; cases hmb
          | mBranch ps rs =>
            simp only [checkMB8] at hmb; rw [ite_eq_right hempty] at hmb
            have : (true || edges.any (· == 0)) = true := by simp
            rw [ite_eq_left this] at hmb; cases hmb
          | bMove d sub =>
            simp only [checkMB8] at hmb; rw [ite_eq_right hempty] at hmb
            by_cases hbad : (!true || edges.any (· == 0) || !R.contains d) = true
            · rw [ite_eq_left hbad] at hmb; cases hmb
            · rw [ite_eq_right hbad] at hmb
              have hdR : d ∈ R := by
                apply List.mem_of_elem_eq_true
                by_cases hc : R.contains d = true
                · exact hc
                · exfalso; apply hbad; rw [Bool.eq_false_iff.mpr hc]; simp
              obtain ⟨hd64, hfd⟩ := hR d hdR
              have hd_emp : (toBoard opp defn defP) (posOfIdx d.toNat hd64) = none := by
                rw [hasBit_or _ _ _ hd64, Bool.or_eq_false_iff] at hfd
                simp [toBoard, idx8_posOfIdx, hfd.1, hfd.2]
              have hset_def : (toBoard opp defn defP).set (posOfIdx d.toNat hd64) defP =
                  toBoard opp (defn ||| bit8 d.toNat) defP := by
                rw [hasBit_or _ _ _ hd64, Bool.or_eq_false_iff] at hfd
                exact toBoard_set_def hd64 hfd.1
              let edges' := edges.filter (fun e => (e &&& bit8 d.toNat) == 0)
              have hinv' : ResInv opp (defn ||| bit8 d.toNat) P (R.erase d) edges' none := by
                refine ⟨disj_add_def hd64 hdisj hfd, ?_, hndP, hndR.erase d, ?_, ?_, ?_, trivial, ?_⟩
                · intro q hq; obtain ⟨qu, qv, quv, qfu, qfv⟩ := hP q hq
                  exact ⟨qu, qv, quv,
                    free_after_def hd64 qu (hRP d hdR q hq).1.symm qfu,
                    free_after_def hd64 qv (hRP d hdR q hq).2.symm qfv⟩
                · intro r hr
                  have hne : r.toNat ≠ d.toNat := fun e => by
                    have hrd : r = d := UInt8.toNat_inj.mp e
                    subst hrd; exact not_mem_of_nodup_erase hndR hr
                  obtain ⟨hr64, hfr⟩ := hR r (List.mem_of_mem_erase hr)
                  exact ⟨hr64, free_after_def hd64 hr64 hne hfr⟩
                · intro r hr q hq; exact hRP r (List.mem_of_mem_erase hr) q hq
                · intro e he i hi hbi
                  have hef := List.mem_filter.mp he
                  obtain ⟨r, hr, hri⟩ := hE e hef.1 i hi hbi
                  have hne : r ≠ d := fun eq => by
                    have hz : (e &&& bit8 d.toNat) = 0 := beq_iff_eq.mp hef.2
                    exact (and_eq_zero_iff e (bit8 d.toNat)).mp hz d.toNat hd64
                      ⟨by rwa [← eq, hri], by rw [hasBit_bit8 d.toNat d.toNat hd64 hd64]; simp⟩
                  exact ⟨r, mem_erase_of_ne hr hne, hri⟩
                · intro w
                  rcases hcov w with hblk | hp' | hf | ⟨e, he, hsube⟩
                  · exact Or.inl (blk_or_bit hd64 hblk)
                  · exact Or.inr (Or.inl hp')
                  · exact False.elim hf
                  · by_cases hde : (e &&& bit8 d.toNat) == 0
                    · right; right; right
                      exact ⟨e, List.mem_filter.mpr ⟨he, hde⟩, hsube⟩
                    · left
                      have hne : (e &&& bit8 d.toNat != 0) = true := by
                        rw [bne_iff_ne]; exact fun hz => hde (beq_iff_eq.mpr hz)
                      rcases (and_ne_zero_iff e (bit8 d.toNat)).mp hne with ⟨i, hi, hei, hbi⟩
                      rw [hasBit_bit8 d.toNat i hd64 hi, decide_eq_true_eq] at hbi; subst hbi
                      have hwd : hasBit (lineMask w) d.toNat = true := by
                        have := congrArg (fun x : UInt64 => x.toNat.testBit d.toNat) hsube
                        rw [UInt64.toNat_and, Nat.testBit_and, (hasBit_iff e _ hd64).mp hei, Bool.and_true] at this
                        exact (hasBit_iff _ _ hd64).mpr this
                      exact (and_ne_zero_iff (lineMask w) _).mpr ⟨d.toNat, hd64, hwd,
                        by rw [hasBit_or _ _ _ hd64, hasBit_bit8 _ _ hd64 hd64]; simp⟩
              exact ih (posOfIdx d.toNat hd64) hd_emp f opp (defn ||| bit8 d.toNat) P (R.erase d) edges' none sub
                (by rw [Player.opp_opp]; exact hset_def.symm) (by simpa [Player.opp_opp] using hinv')
                (by dsimp only; rw [decide_eq_false (Player.opp_ne defP)]; exact hmb)
                (fun _ => rfl)

/-- Executable pure-kernel validator for `ResInv opp defn P R edges none` on `8×8`. -/
def validRes8 (opp defn : UInt64) (masks : List UInt64)
    (P : List (UInt8 × UInt8)) (R : List UInt8) (edges : List UInt64) : Bool :=
  let occ := opp ||| defn
  (opp &&& defn == 0) &&
  P.all (fun pr => pr.1.toNat < 64 && pr.2.toNat < 64 && pr.1.toNat != pr.2.toNat &&
    !hasBit occ pr.1.toNat && !hasBit occ pr.2.toNat) &&
  (P.flatMap (fun pr => [pr.1.toNat, pr.2.toNat])).Nodup &&
  R.Nodup &&
  R.all (fun r => r.toNat < 64 && !hasBit occ r.toNat) &&
  R.all (fun r => P.all (fun pr => r.toNat != pr.1.toNat && r.toNat != pr.2.toNat)) &&
  edges.all (fun e => (e &&& ~~~(listMask R)) == 0) &&
  masks.all fun L =>
    (L &&& defn != 0) ||
    P.any (fun pr => hasBit L pr.1.toNat && hasBit L pr.2.toNat) ||
    edges.any (fun e => (L &&& e) == e)

private theorem hasBit_listMask_valid {R : List UInt8} (hv : ∀ r ∈ R, r.toNat < 64)
    (i : Nat) (hi : i < 64) :
    hasBit (listMask R) i = true ↔ ∃ r ∈ R, r.toNat = i := by
  induction R with
  | nil => simp [listMask, hasBit_zero i hi]
  | cons a t ih =>
    have ha := hv a List.mem_cons_self
    have ht : ∀ r ∈ t, r.toNat < 64 := fun r hr => hv r (List.mem_cons_of_mem _ hr)
    simp only [listMask, hasBit_or _ _ _ hi, Bool.or_eq_true,
      hasBit_bit8 a.toNat i ha hi, decide_eq_true_eq, ih ht]
    constructor
    · rintro (h | ⟨r, hr, hri⟩)
      · exact ⟨a, List.mem_cons_self, h⟩
      · exact ⟨r, List.mem_cons_of_mem _ hr, hri⟩
    · rintro ⟨r, hr, hri⟩
      rcases List.mem_cons.mp hr with rfl | hm
      · exact Or.inl hri
      · exact Or.inr ⟨r, hm, hri⟩

theorem validRes8_sound {opp defn : UInt64} {masks : List UInt64}
    {P : List (UInt8 × UInt8)} {R : List UInt8} {edges : List UInt64}
    (hm : masks = lineMasks8) (h : validRes8 opp defn masks P R edges = true) :
    ResInv opp defn P R edges none := by
  subst hm
  simp only [validRes8, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hdisj, hP⟩, hndP⟩, hndR⟩, hR⟩, hRP⟩, hE⟩, hcov⟩ := h
  refine ⟨hdisj, ?_, hndP, hndR, hR, hRP, ?_, trivial, ?_⟩
  · intro pr hpr; obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hP pr hpr; exact ⟨h1, h2, h3, h4, h5⟩
  · intro e he i hi hbi
    have hz := hE e he
    have hn : hasBit (~~~(listMask R)) i = false := by
      cases hc : hasBit (~~~(listMask R)) i
      · rfl
      · exfalso; exact (and_eq_zero_iff e (~~~(listMask R))).mp hz i hi ⟨hbi, hc⟩
    have hm_t : hasBit (listMask R) i = true := by
      rw [hasBit_not (listMask R) i hi] at hn
      cases ht : hasBit (listMask R) i <;> simp_all
    exact (hasBit_listMask_valid (fun r hr => (hR r hr).1) i hi).mp hm_t
  · intro w
    have hw := hcov (lineMask w) (List.mem_map_of_mem (Line5.mem_allWindows w))
    rcases hw with (hblk | ⟨pr, hpr, h1, h2⟩) | ⟨e, he, hsub⟩
    · exact Or.inl (bne_iff_ne.mpr hblk)
    · exact Or.inr (Or.inl ⟨pr, hpr, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨e, he, hsub⟩))

/-- Top-level pure-kernel corollary for `8×8` `ResHyper8` certificates (`0 sorry`, `0 native_decide`!). -/
theorem not_wins_of_res8 {fuel : Nat} {defP : Player} {opp defn : UInt64} {turn : Player}
    {masks : List UInt64} {P : List (UInt8 × UInt8)} {R : List UInt8}
    {edges : List UInt64} {st : MBStrat8}
    (hm : masks = lineMasks8)
    (hv : validRes8 opp defn masks P R edges = true)
    (hmb : checkMB8 fuel R edges (decide (turn = defP)) st = true) :
    ¬ Wins defP.opp (toBoard opp defn defP) turn :=
  fun hw => mb8_sound_aux hw fuel opp defn P R edges none st rfl (validRes8_sound hm hv) hmb (fun _ => rfl)

end ResHyper8
end Wuziqi