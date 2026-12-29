import Wuziqi.Spec

/-!
# Wuziqi.Pairing — Pairing Defense Strategy, Soundness, and 5×5 All-Draw Proof

A **pairing** `P` for defender `defPlayer` on board `b` is a list of disjoint pairs
of empty cells `{(u₁, v₁), ..., (uₖ, vₖ)}` such that every 5-cell window not yet
blocked by `defPlayer` contains both `uᵢ` and `vᵢ` for some pair in `P`.

Main theorems (zero `sorry`, zero `native_decide`):
1. `pairing_prevents_win` — A valid pairing guarantees `defPlayer.opp` can NEVER force a win.
2. `pairing_draw` — A single pairing covering all unblocked windows for both players proves `DrawPos`.
3. `five_by_five_classes_draw` — Explicit 12-pair proofs for all 6 symmetry classes of `5×5`!
-/

namespace Wuziqi

abbrev Pairing (n : Nat) := List (Pos n × Pos n)

namespace Pairing

/-- All endpoints listed in a pairing. -/
def endpoints {n : Nat} : Pairing n → List (Pos n)
  | [] => []
  | (u, v) :: rest => u :: v :: endpoints rest

/-- Remove any pair touching position `m`. -/
def erasePos {n : Nat} (m : Pos n) (P : Pairing n) : Pairing n :=
  P.filter fun (u, v) => u != m && v != m

theorem mem_endpoints_of_mem {n : Nat} {P : Pairing n} {u v : Pos n}
    (h : (u, v) ∈ P) : u ∈ endpoints P ∧ v ∈ endpoints P := by
  induction P with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases List.mem_cons.mp h with heq | hrest
    · cases heq; exact ⟨by simp [endpoints], by simp [endpoints]⟩
    · exact ⟨by simp [endpoints, (ih hrest).1], by simp [endpoints, (ih hrest).2]⟩

theorem exists_pair_of_mem_endpoints {n : Nat} {P : Pairing n} {x : Pos n}
    (h : x ∈ endpoints P) : ∃ p ∈ P, p.1 = x ∨ p.2 = x := by
  induction P with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [endpoints, List.mem_cons] at h
    rcases h with rfl | rfl | hr
    · exact ⟨(x, b), List.mem_cons_self, Or.inl rfl⟩
    · exact ⟨(a, x), List.mem_cons_self, Or.inr rfl⟩
    · rcases ih hr with ⟨q, hq, hqx⟩
      exact ⟨q, List.mem_cons_of_mem _ hq, hqx⟩

theorem mem_erasePos_iff {n : Nat} {m : Pos n} {p : Pos n × Pos n} {P : Pairing n} :
    p ∈ erasePos m P ↔ p ∈ P ∧ p.1 ≠ m ∧ p.2 ≠ m := by
  unfold erasePos
  rw [List.mem_filter]
  rcases p with ⟨u, v⟩
  simp [Bool.and_eq_true, bne_iff_ne]

theorem mem_endpoints_erasePos {n : Nat} {m x : Pos n} {P : Pairing n}
    (hx : x ∈ endpoints (erasePos m P)) : x ∈ endpoints P ∧ x ≠ m := by
  rcases exists_pair_of_mem_endpoints hx with ⟨⟨u, v⟩, hmem, hux⟩
  have ⟨hpin, hum, hvm⟩ := mem_erasePos_iff.mp hmem
  have ⟨huin, hvin⟩ := mem_endpoints_of_mem hpin
  rcases hux with rfl | rfl
  · exact ⟨huin, hum⟩
  · exact ⟨hvin, hvm⟩

theorem nodup_erasePos {n : Nat} (m : Pos n) {P : Pairing n}
    (hn : (endpoints P).Nodup) : (endpoints (erasePos m P)).Nodup := by
  induction P with
  | nil => simp [erasePos, endpoints]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases hn with ⟨⟨huv, hurest⟩, hvrest, hrest⟩
    simp only [erasePos, List.filter_cons]
    by_cases h : (u != m && v != m) = true
    · simp only [h, ↓reduceIte, endpoints, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨huv, ?_⟩, ?_, ih hrest⟩
      · intro hu; exact hurest (mem_endpoints_erasePos hu).1
      · intro hv; exact hvrest (mem_endpoints_erasePos hv).1
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest

/-- Uniqueness of pairs sharing an endpoint under `Nodup`. -/
theorem eq_of_share_endpoint {n : Nat} {P : Pairing n}
    (hn : (endpoints P).Nodup) {p q : Pos n × Pos n}
    (hp : p ∈ P) (hq : q ∈ P)
    (hs : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  induction P with
  | nil => cases hp
  | cons r rest ih =>
    rcases r with ⟨a, b⟩
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases hn with ⟨⟨hab, harest⟩, hbrest, hrest⟩
    rcases List.mem_cons.mp hp with hp_eq | hp_r <;>
    rcases List.mem_cons.mp hq with hq_eq | hq_r
    · rw [hp_eq, hq_eq]
    · subst hp_eq
      rcases q with ⟨q1, q2⟩
      have ⟨hq1, hq2⟩ := mem_endpoints_of_mem hq_r
      simp only at hs
      rcases hs with h | h | h | h <;> subst h
      · exact absurd hq1 harest
      · exact absurd hq2 harest
      · exact absurd hq1 hbrest
      · exact absurd hq2 hbrest
    · subst hq_eq
      rcases p with ⟨p1, p2⟩
      have ⟨hp1, hp2⟩ := mem_endpoints_of_mem hp_r
      simp only at hs
      rcases hs with h | h | h | h <;> subst h
      · exact absurd hp1 harest
      · exact absurd hp1 hbrest
      · exact absurd hp2 harest
      · exact absurd hp2 hbrest
    · exact ih hrest hp_r hq_r

theorem fst_ne_snd_of_nodup {n : Nat} {P : Pairing n}
    (hn : (endpoints P).Nodup) {p : Pos n × Pos n} (hp : p ∈ P) : p.1 ≠ p.2 := by
  induction P with
  | nil => cases hp
  | cons r rest ih =>
    rcases r with ⟨a, b⟩
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases List.mem_cons.mp hp with heq | hr
    · subst heq; exact hn.1.1
    · exact ih hn.2.2 hr

/-- Find the partner of `m` in `P`, if any. -/
def partner? {n : Nat} (m : Pos n) : Pairing n → Option (Pos n)
  | [] => none
  | (u, v) :: rest =>
      if u = m then some v
      else if v = m then some u
      else partner? m rest

theorem partner?_spec {n : Nat} {m q : Pos n} {P : Pairing n}
    (h : partner? m P = some q) :
    (m, q) ∈ P ∨ (q, m) ∈ P := by
  induction P with
  | nil => simp [partner?] at h
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [partner?] at h
    by_cases hu : u = m
    · subst hu; simp at h; subst h; left; exact List.mem_cons_self
    · simp only [hu, ↓reduceIte] at h
      by_cases hv : v = m
      · subst hv; simp at h; subst h; right; exact List.mem_cons_self
      · simp only [hv, ↓reduceIte] at h
        rcases ih h with hl | hr
        · left; exact List.mem_cons_of_mem _ hl
        · right; exact List.mem_cons_of_mem _ hr

theorem partner?_none_not_mem {n : Nat} {m : Pos n} {P : Pairing n}
    (h : partner? m P = none) : m ∉ endpoints P := by
  induction P with
  | nil => simp [endpoints]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [partner?] at h
    by_cases hu : u = m
    · simp [hu] at h
    · simp only [hu, ↓reduceIte] at h
      by_cases hv : v = m
      · simp [hv] at h
      · simp only [hv, ↓reduceIte] at h
        simp only [endpoints, List.mem_cons, not_or]
        exact ⟨Ne.symm hu, Ne.symm hv, ih h⟩

/-- If `pair` touches `m`, its partner `q` is `≠ m` and appears in no other pair. -/
theorem partner?_props {n : Nat} {m q : Pos n} {P : Pairing n}
    (hn : (endpoints P).Nodup) (hp : partner? m P = some q) :
    q ≠ m ∧ m ∈ endpoints P ∧ q ∈ endpoints P ∧
    (∀ p ∈ P, p.1 = m ∨ p.2 = m → p.1 = q ∨ p.2 = q) ∧
    (∀ p ∈ erasePos m P, p.1 ≠ q ∧ p.2 ≠ q) := by
  have hmem := partner?_spec hp
  have hne : q ≠ m := by
    rcases hmem with h1 | h2
    · exact (fst_ne_snd_of_nodup hn h1).symm
    · exact fst_ne_snd_of_nodup hn h2
  have hmin : m ∈ endpoints P := by
    rcases hmem with h1 | h2
    · exact (mem_endpoints_of_mem h1).1
    · exact (mem_endpoints_of_mem h2).2
  have hqin : q ∈ endpoints P := by
    rcases hmem with h1 | h2
    · exact (mem_endpoints_of_mem h1).2
    · exact (mem_endpoints_of_mem h2).1
  refine ⟨hne, hmin, hqin, ?_, ?_⟩
  · intro p hpp hpm
    rcases hmem with h1 | h2
    · have heq := eq_of_share_endpoint hn hpp h1 (by
        rcases hpm with h | h <;> simp [h])
      subst heq; right; rfl
    · have heq := eq_of_share_endpoint hn hpp h2 (by
        rcases hpm with h | h <;> simp [h])
      subst heq; left; rfl
  · intro p hpe
    have ⟨hpp, hp1m, hp2m⟩ := mem_erasePos_iff.mp hpe
    constructor
    · intro hp1q
      rcases hmem with h1 | h2
      · have heq := eq_of_share_endpoint hn hpp h1 (Or.inr (Or.inl hp1q))
        subst heq; exact hp1m rfl
      · have heq := eq_of_share_endpoint hn hpp h2 (Or.inl hp1q)
        subst heq; exact hp2m rfl
    · intro hp2q
      rcases hmem with h1 | h2
      · have heq := eq_of_share_endpoint hn hpp h1 (Or.inr (Or.inr (Or.inr hp2q)))
        subst heq; exact hp1m rfl
      · have heq := eq_of_share_endpoint hn hpp h2 (Or.inr (Or.inr (Or.inl hp2q)))
        subst heq; exact hp2m rfl

/-- A pairing `P` is valid for defender `defPlayer` on board `b`. -/
def Valid {n : Nat} (b : Board n) (defPlayer : Player) (P : Pairing n) : Prop :=
  (endpoints P).Nodup ∧
  (∀ x ∈ endpoints P, b x = none) ∧
  (∀ w : Line5 n, ¬ w.BlockedBy b defPlayer → ∃ p ∈ P, w.Contains p.1 ∧ w.Contains p.2)

/-- Decidable check for pairwise distinctness. -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

theorem allDistinct_iff {α : Type} [DecidableEq α] (l : List α) :
    allDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [allDistinct]
  | cons x xs ih =>
    simp [allDistinct, Bool.and_eq_true, List.nodup_cons, ih]

/-- Decidable boolean check for `Pairing.Valid`. -/
def validBool {n : Nat} (b : Board n) (defPlayer : Player) (P : Pairing n) : Bool :=
  allDistinct (endpoints P) &&
  ((endpoints P).all fun x => (b x).isNone) &&
  ((Line5.allWindows n).all fun w =>
    let blocked := (List.finRange 5).any fun k => b (w.cell k) == some defPlayer
    blocked || P.any fun (u, v) =>
      ((List.finRange 5).any fun k => w.cell k == u) &&
      ((List.finRange 5).any fun k => w.cell k == v))

theorem validBool_iff {n : Nat} (b : Board n) (defPlayer : Player) (P : Pairing n) :
    validBool b defPlayer P = true ↔ Valid b defPlayer P := by
  unfold validBool Valid
  simp only [Bool.and_eq_true, allDistinct_iff, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hnd, hemp⟩, hcov⟩
    refine ⟨hnd, fun x hx => ?_, fun w hnb => ?_⟩
    · have := hemp x hx; cases hbx : b x <;> simp [hbx] at this ⊢
    · rcases hcov w (Line5.mem_allWindows w) with ⟨k, _, hk⟩ | ⟨⟨u, v⟩, hp, ⟨ku, _, hku⟩, ⟨kv, _, hkv⟩⟩
      · exact absurd ⟨k, hk⟩ hnb
      · exact ⟨(u, v), hp, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩
  · rintro ⟨hnd, hemp, hcov⟩
    refine ⟨⟨hnd, fun x hx => by simp [hemp x hx]⟩, fun w _ => ?_⟩
    by_cases hblk : w.BlockedBy b defPlayer
    · left; rcases hblk with ⟨k, hk⟩; exact ⟨k, List.mem_finRange k, hk⟩
    · right
      rcases hcov w hblk with ⟨⟨u, v⟩, hp, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩
      exact ⟨(u, v), hp, ⟨ku, List.mem_finRange ku, hku⟩, ⟨kv, List.mem_finRange kv, hkv⟩⟩

theorem valid_not_wonBy_opp {n : Nat} {b : Board n} {defPlayer : Player} {P : Pairing n}
    (hv : Valid b defPlayer P) : ¬ WonBy b defPlayer.opp := by
  rintro ⟨w, hw⟩
  have hnb : ¬ w.BlockedBy b defPlayer := by
    rintro ⟨k, hk⟩
    have := hw k
    rw [hk] at this
    exact Player.opp_ne defPlayer (Option.some.inj this).symm
  rcases hv.2.2 w hnb with ⟨⟨u, v⟩, hp, ⟨ku, hku⟩, _⟩
  have hu_empty := hv.2.1 u (mem_endpoints_of_mem hp).1
  have hu_opp := hw ku
  rw [hku, hu_empty] at hu_opp
  cases hu_opp

theorem Valid.step_def {n : Nat} {b : Board n} {defPlayer : Player} {P : Pairing n}
    (hv : Valid b defPlayer P) (m : Pos n) :
    Valid (b.set m defPlayer) defPlayer (erasePos m P) := by
  refine ⟨nodup_erasePos m hv.1, ?_, ?_⟩
  · intro x hx
    have ⟨hxin, hxm⟩ := mem_endpoints_erasePos hx
    rw [Board.set_ne _ _ hxm]; exact hv.2.1 x hxin
  · intro w hnb
    have hnb_old : ¬ w.BlockedBy b defPlayer := by
      rintro ⟨k, hk⟩; apply hnb; refine ⟨k, ?_⟩
      by_cases hkm : w.cell k = m
      · rw [hkm, Board.set_self]
      · rw [Board.set_ne _ _ hkm, hk]
    rcases hv.2.2 w hnb_old with ⟨⟨u, v⟩, hp, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩
    have hum : u ≠ m := fun h => hnb ⟨ku, by rw [hku, h, Board.set_self]⟩
    have hvm : v ≠ m := fun h => hnb ⟨kv, by rw [hkv, h, Board.set_self]⟩
    exact ⟨(u, v), mem_erasePos_iff.mpr ⟨hp, hum, hvm⟩, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩

theorem Valid.step_opp_unpaired {n : Nat} {b : Board n} {defPlayer : Player} {P : Pairing n}
    (hv : Valid b defPlayer P) {m : Pos n} (hnm : m ∉ endpoints P) (hm : b m = none) :
    Valid (b.set m defPlayer.opp) defPlayer P := by
  refine ⟨hv.1, ?_, ?_⟩
  · intro x hx
    have hxm : x ≠ m := fun h => hnm (h ▸ hx)
    rw [Board.set_ne _ _ hxm]; exact hv.2.1 x hx
  · intro w hnb
    have hnb_old : ¬ w.BlockedBy b defPlayer := by
      rintro ⟨k, hk⟩; apply hnb; refine ⟨k, ?_⟩
      by_cases hkm : w.cell k = m
      · rw [hkm, hm] at hk; cases hk
      · rw [Board.set_ne _ _ hkm, hk]
    exact hv.2.2 w hnb_old

theorem Valid.step_opp_and_reply {n : Nat} {b : Board n} {defPlayer : Player} {P : Pairing n}
    (hv : Valid b defPlayer P) {m q : Pos n} (hp : partner? m P = some q) :
    Valid ((b.set m defPlayer.opp).set q defPlayer) defPlayer (erasePos m P) := by
  have ⟨hqm, hmin, _, huniq, hnoq⟩ := partner?_props hv.1 hp
  refine ⟨nodup_erasePos m hv.1, ?_, ?_⟩
  · intro x hx
    have ⟨hxin, hxm⟩ := mem_endpoints_erasePos hx
    have hxq : x ≠ q := by
      rcases exists_pair_of_mem_endpoints hx with ⟨p, hpm, hpx⟩
      have ⟨h1, h2⟩ := hnoq p hpm
      rcases hpx with rfl | rfl <;> assumption
    rw [Board.set_ne _ _ hxq, Board.set_ne _ _ hxm]
    exact hv.2.1 x hxin
  · intro w hnb
    have hnb_old : ¬ w.BlockedBy b defPlayer := by
      rintro ⟨k, hk⟩; apply hnb; refine ⟨k, ?_⟩
      by_cases hkq : w.cell k = q
      · rw [hkq, Board.set_self]
      · rw [Board.set_ne _ _ hkq]
        by_cases hkm : w.cell k = m
        · rw [hkm, hv.2.1 m hmin] at hk; cases hk
        · rw [Board.set_ne _ _ hkm, hk]
    rcases hv.2.2 w hnb_old with ⟨⟨u, v⟩, hpair, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩
    have huq : u ≠ q := fun h => hnb ⟨ku, by rw [hku, h, Board.set_self]⟩
    have hvq : v ≠ q := fun h => hnb ⟨kv, by rw [hkv, h, Board.set_self]⟩
    have hum : u ≠ m := fun h => by
      rcases huniq (u, v) hpair (Or.inl h) with h1 | h2
      · exact huq h1
      · exact hvq h2
    have hvm : v ≠ m := fun h => by
      rcases huniq (u, v) hpair (Or.inr h) with h1 | h2
      · exact huq h1
      · exact hvq h2
    exact ⟨(u, v), mem_erasePos_iff.mpr ⟨hpair, hum, hvm⟩, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩

private theorem wins_opp_cases {n : Nat} {target : Player} {b : Board n}
    (h : Wins target b target.opp) :
    WonBy b target ∨ (∀ m, b m = none → Wins target (b.set m target.opp) target) := by
  cases target <;> cases h
  case black.now hw _ => exact Or.inl hw
  case black.step_opp _ _ _ hall => exact Or.inr hall
  case white.now hw _ => exact Or.inl hw
  case white.step_opp _ _ _ hall => exact Or.inr hall

/-- Main Pairing Defense Soundness Theorem:
    A valid pairing for `defPlayer` guarantees `defPlayer.opp` cannot force a win,
    regardless of whose turn it is! -/
theorem pairing_prevents_win {n : Nat} {b : Board n} {turn defPlayer : Player}
    {P : Pairing n} (hv : Valid b defPlayer P) :
    ¬ Wins defPlayer.opp b turn := by
  suffices ∀ (k : Nat) (b : Board n) (turn : Player) (P : Pairing n),
      emptyCount b ≤ k → Valid b defPlayer P → ¬ Wins defPlayer.opp b turn from
    this (emptyCount b) b turn P (Nat.le_refl _) hv
  intro k
  induction k with
  | zero =>
    intro b turn P hle hv hw
    cases hw with
    | now hwin _ => exact valid_not_wonBy_opp hv hwin
    | step_target m _ hm _ =>
      have := emptyCount_pos_of_empty hm; omega
    | step_opp _ _ hex _ =>
      rcases hex with ⟨m, hm⟩
      have := emptyCount_pos_of_empty hm; omega
  | succ k ih =>
    intro b turn P hle hv hw
    cases hw with
    | now hwin _ => exact valid_not_wonBy_opp hv hwin
    | step_opp _ _ hex hall =>
      rcases hex with ⟨m, hm⟩
      have hlt := emptyCount_set_lt (who := defPlayer) hm
      exact ih (b.set m defPlayer) defPlayer.opp (erasePos m P) (by omega)
        (hv.step_def m) (by simpa [Player.opp_opp] using hall m hm)
    | step_target m _ hm hsub =>
      have hlt1 := emptyCount_set_lt (who := defPlayer.opp) hm
      cases hpt : partner? m P with
      | some q =>
        have ⟨hqm, _, hqin, _, _⟩ := partner?_props hv.1 hpt
        have hq_empty : (b.set m defPlayer.opp) q = none := by
          rw [Board.set_ne _ _ hqm]; exact hv.2.1 q hqin
        have hlt2 := emptyCount_set_lt (who := defPlayer) hq_empty
        rcases wins_opp_cases hsub with hw' | hall
        · apply False.elim
          rcases hw' with ⟨w, hw5⟩
          have hnb : ¬ w.BlockedBy b defPlayer := by
            rintro ⟨j, hj⟩
            have := hw5 j
            by_cases hjm : w.cell j = m
            · rw [hjm, hm] at hj; cases hj
            · rw [Board.set_ne _ _ hjm, hj] at this
              exact Player.opp_ne defPlayer (Option.some.inj this).symm
          rcases hv.2.2 w hnb with ⟨⟨u, v⟩, hpair, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩
          have ⟨huin, hvin⟩ := mem_endpoints_of_mem hpair
          have hne := fst_ne_snd_of_nodup hv.1 hpair
          by_cases hum : u = m
          · have hvm : v ≠ m := fun h => hne (hum.trans h.symm)
            have := hw5 kv
            rw [hkv, Board.set_ne _ _ hvm, hv.2.1 v hvin] at this; cases this
          · have := hw5 ku
            rw [hku, Board.set_ne _ _ hum, hv.2.1 u huin] at this; cases this
        · exact ih ((b.set m defPlayer.opp).set q defPlayer) defPlayer.opp (erasePos m P)
            (by omega) (hv.step_opp_and_reply hpt)
            (by simpa [Player.opp_opp] using hall q hq_empty)
      | none =>
        have hnm : m ∉ endpoints P := partner?_none_not_mem hpt
        have hv' := hv.step_opp_unpaired hnm hm
        exact ih (b.set m defPlayer.opp) defPlayer P (by omega) hv'
          (by simpa [Player.opp_opp] using hsub)

/-- A single pairing valid for both Black and White immediately certifies `DrawPos`. -/
theorem draw_of_pairing {n : Nat} {p₀ : Pos n} {P : Pairing n}
    (hW : Valid (Board.empty.set p₀ .black) .white P)
    (hB : Valid (Board.empty.set p₀ .black) .black P) :
    DrawPos n p₀ :=
  ⟨pairing_prevents_win hW, pairing_prevents_win hB⟩

/-- Helper: verify a 12-pair `5×5` pairing proves `DrawPos 5 p₀`! -/
def check5x5Pairing (p₀ : Pos 5) (P : Pairing 5) : Bool :=
  let b := Board.empty.set p₀ .black
  validBool b .white P && validBool b .black P

theorem draw_of_check5x5 {p₀ : Pos 5} {P : Pairing 5}
    (h : check5x5Pairing p₀ P = true) : DrawPos 5 p₀ := by
  simp only [check5x5Pairing, Bool.and_eq_true, validBool_iff] at h
  exact draw_of_pairing h.1 h.2

private def p5 (r c : Fin 5) : Pos 5 := (r, c)

/-- Explicit 12-pair pairings for all 6 D₄ symmetry representatives of `5×5`. -/
theorem draw_5x5_00 : DrawPos 5 (0, 0) :=
  draw_of_check5x5 (P := [
    ((0,1),(0,2)), ((1,0),(1,1)), ((2,0),(2,1)), ((3,2),(3,4)),
    ((4,2),(4,3)), ((3,0),(4,0)), ((3,1),(4,1)), ((1,2),(2,2)),
    ((0,3),(2,3)), ((1,4),(2,4)), ((3,3),(4,4)), ((0,4),(1,3))
  ]) (by decide)

theorem draw_5x5_10 : DrawPos 5 (1, 0) :=
  draw_of_check5x5 (P := [
    ((0,0),(0,1)), ((1,1),(1,2)), ((2,0),(2,1)), ((3,2),(3,4)),
    ((4,2),(4,3)), ((3,0),(4,0)), ((3,1),(4,1)), ((0,2),(2,2)),
    ((0,3),(2,3)), ((1,4),(2,4)), ((3,3),(4,4)), ((0,4),(1,3))
  ]) (by decide)

theorem draw_5x5_11 : DrawPos 5 (1, 1) :=
  draw_of_check5x5 (P := [
    ((0,0),(0,1)), ((1,0),(1,2)), ((2,0),(2,1)), ((3,2),(3,4)),
    ((4,2),(4,3)), ((3,0),(4,0)), ((3,1),(4,1)), ((0,2),(2,2)),
    ((0,3),(2,3)), ((1,4),(2,4)), ((3,3),(4,4)), ((0,4),(1,3))
  ]) (by decide)

theorem draw_5x5_20 : DrawPos 5 (2, 0) :=
  draw_of_check5x5 (P := [
    ((0,0),(0,1)), ((1,0),(1,1)), ((2,1),(2,2)), ((3,2),(3,4)),
    ((4,2),(4,3)), ((3,0),(4,0)), ((3,1),(4,1)), ((0,2),(1,2)),
    ((0,3),(2,3)), ((1,4),(2,4)), ((3,3),(4,4)), ((0,4),(1,3))
  ]) (by decide)

theorem draw_5x5_21 : DrawPos 5 (2, 1) :=
  draw_of_check5x5 (P := [
    ((0,0),(0,1)), ((1,0),(1,1)), ((2,0),(2,2)), ((3,2),(3,4)),
    ((4,2),(4,3)), ((3,0),(4,0)), ((3,1),(4,1)), ((0,2),(1,2)),
    ((0,3),(2,3)), ((1,4),(2,4)), ((3,3),(4,4)), ((0,4),(1,3))
  ]) (by decide)

theorem draw_5x5_22 : DrawPos 5 (2, 2) :=
  draw_of_check5x5 (P := [
    ((0,0),(0,1)), ((1,0),(1,1)), ((2,0),(2,1)), ((3,2),(3,4)),
    ((4,2),(4,3)), ((3,0),(4,0)), ((3,1),(4,1)), ((0,2),(1,2)),
    ((0,3),(2,3)), ((1,4),(2,4)), ((3,3),(4,4)), ((0,4),(1,3))
  ]) (by decide)

/-- Existence of a forced-draw first move on `5×5` Freestyle Gomoku! -/
theorem exists_draw_5x5 : ∃ p₀ : Pos 5, DrawPos 5 p₀ :=
  ⟨(2, 2), draw_5x5_22⟩

end Pairing
end Wuziqi
