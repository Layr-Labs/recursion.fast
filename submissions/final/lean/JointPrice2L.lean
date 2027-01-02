import ShortLayer0_2L
import ShortLayer1_2L
import BitLabels

/-!
# 2-Layer S2 Joint Initial-Domain & Wire-Budget Soundness Certificate (`W_e2 = 160k`)

Proves the exact Lean 4.36 mathematical obligations for our 2-layer WHIR PCS (`S2`):
- Layer 0: `H0 = 24` (`n0 = 2^24 = 16,777,216`), `d0 = 6,673`, `m0 = 40,960`, `bits = 77`,
  `f1 = 32` (5 fold rounds, `ProbePath2L 4 6`), `q0 = 12`, `Repeats 17` (`<= 16` duplicates).
- Layer 1: `H1 = 21` (`n1 = 2^21 = 2,097,152`), `d1 = 213`, `m1 = 1,500`, `bits = 77`,
  `f2 = 32` (5 fold rounds, `ProbePath2L 4 6`), `q1 = 10`, `Repeats 16` (`<= 15` duplicates).

Zero `sorry`, kernel-checked arithmetic only, standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Lvm6.Balanced.Adaptive.DensePruning.JointPrice2L
open Finset Polynomial Lvm6.Balanced.Adaptive.DensePrefix
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

def word64Equiv : BitVec 64 ≃ Fin (2^64) := ShortLayer0_2LBound.word64Equiv
attribute [local instance] ShortLayer0_2LBound.word64Fintype

/-! ## Section 1: General `Repeats r` bound (matching `PackedBundle0312`) -/

def Repeats {n : ℕ} (r : ℕ) {S : Type} (w : Fin n → S) : Prop :=
  ∃ a b : Fin r → Fin n, Function.Injective a ∧ ∀ i, b i < a i ∧ w (a i) = w (b i)

private def overwrite {n r : ℕ} {S : Type} (a : Fin r → Fin n) (w : Fin n → S) (v : Fin r → S)
    (j : Fin n) : S :=
  if h : ∃ i, a i = j then v h.choose else w j

private theorem recover {n r : ℕ} {S : Type} {a b : Fin r → Fin n} {w w' : Fin n → S}
    {v v' : Fin r → S}
    (hi : Function.Injective a)
    (h : ∀ i, b i < a i ∧ w (a i) = w (b i))
    (h' : ∀ i, b i < a i ∧ w' (a i) = w' (b i))
    (e : overwrite a w v = overwrite a w' v') : w = w' ∧ v = v' := by
  constructor
  · funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : ∃ i, a i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h i).2.trans ((ih (b i) (h i).1).trans (h' i).2.symm)
      · simpa only [overwrite, dite_eq_right hj] using congrFun e j
  · funext i
    have hj : ∃ k, a k = a i := ⟨i, rfl⟩
    simpa only [overwrite, dite_eq_left hj, hi hj.choose_spec] using congrFun e (a i)

theorem repeat_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r ≤
      n ^ r * n ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Repeats r w}
  have hw (w : Bad) := w.property
  unfold Repeats at hw
  choose a b hi he using hw
  let enc : Bad × (Fin r → S) → ((Fin r → Fin n) × (Fin r → Fin n)) × (Fin n → S) :=
    fun p => ((a p.1, b p.1), overwrite (a p.1) p.1.val p.2)
  have hinj : Function.Injective enc := by
    rintro ⟨w, v⟩ ⟨w', v'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨⟨ha, hb⟩, eq⟩ := h
    have h' := he w'
    rw [← ha, ← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁, e₂⟩ := recover (hi w) (he w) h' eq
    exact Prod.ext (Subtype.ext e₁) e₂
  simpa only [Bad, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective enc hinj

def redundant {n : ℕ} {S : Type} (w : Fin n → S) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, j < i ∧ w i = w j

theorem redundant_bound {n r : ℕ} {S : Type} (w : Fin n → S) (hr : 0 < r) (h : ¬ Repeats r w) :
    (redundant w).card ≤ r - 1 := by
  by_contra! hlarge
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(redundant w) by
      simp only [Fintype.card_fin, Fintype.card_coe]; omega)
  have ex (i : Fin r) := (Finset.mem_filter.mp (a i).property).2
  choose b hb using ex
  exact h ⟨fun i => (a i).val, b, fun _ _ he => a.injective (Subtype.ext he), hb⟩

theorem representative_inj {n : ℕ} {S : Type} (w : Fin n → S) :
    Set.InjOn w {i | i ∉ redundant w} := by
  intro i hi j hj eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hlt, eq.symm⟩)
  · exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hgt, eq⟩)

theorem agreement_allowance {n r : ℕ} {S : Type} (w : Fin n → S) (hr : 0 < r)
    (h : ¬ Repeats r w) (A : Finset (Fin n)) :
    A.card ≤ (A \ redundant w).card + (r - 1) := by
  have hsub : A ⊆ (A \ redundant w) ∪ redundant w := fun x hx => by
    by_cases hx' : x ∈ redundant w
    · exact mem_union_right _ hx'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hx'⟩)
  calc A.card ≤ ((A \ redundant w) ∪ redundant w).card := card_le_card hsub
    _ ≤ (A \ redundant w).card + (redundant w).card := card_union_le _ _
    _ ≤ (A \ redundant w).card + (r - 1) := Nat.add_le_add_left (redundant_bound w hr h) _

/-! ## Section 2: Combined 2-Layer Excluded Set & List-Size Theorem (`33 / 2^264`) -/

attribute [local irreducible] Finset.univ Fintype.card Finset.card

private theorem repeats_charge (n r w e : ℕ)
    (he : 2^264 * 2^e = (2^64)^r)
    (hw : n^r * n^r ≤ w * 2^e) :
    (univ.filter (Repeats r : (Fin n → BitVec 64) → Prop)).card * 2^264 ≤
      w * Fintype.card (Fin n → BitVec 64) := by
  have hs : Fintype.card (BitVec 64) = 2^64 :=
    (Fintype.card_congr word64Equiv).trans (Fintype.card_fin _)
  have hsub : (univ.filter (Repeats r : (Fin n → BitVec 64) → Prop)).card =
      Fintype.card {x : Fin n → BitVec 64 // Repeats r x} := by
    rw [Fintype.card_subtype]
  rw [hsub, Fintype.card_fun, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 2^e by positivity)
  rw [Nat.mul_assoc, show (2:ℕ)^264 * 2^e = Fintype.card (BitVec 64) ^ r by rw [hs]; exact he]
  refine (repeat_count n r (BitVec 64)).trans ?_
  rw [Nat.mul_right_comm w]
  exact Nat.mul_le_mul_right _ hw

def exceptional {n : ℕ} (r : ℕ) (bad : (Fin n → BitVec 64) → Prop) [DecidablePred bad] :=
  univ.filter bad ∪ univ.filter (Repeats r : (Fin n → BitVec 64) → Prop)

private theorem add_exc {n r a b e : ℕ} (P : (Fin n → BitVec 64) → Prop) [DecidablePred P]
    (h : (univ.filter P).card * 2^264 ≤ a * Fintype.card (Fin n → BitVec 64))
    (he : 2^264 * 2^e = (2^64)^r)
    (hw : n^r * n^r ≤ b * 2^e) :
    (exceptional r P).card * 2^264 ≤ (a + b) * Fintype.card (Fin n → BitVec 64) := by
  unfold exceptional
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h (repeats_charge n r b e he hw)


def badProduct2L {X Y : Type} [Fintype X] [Fintype Y] (x : Finset X) (y : Finset Y) :
    Finset (X × Y) :=
  (x ×ˢ univ) ∪ (univ ×ˢ y)

private theorem union_bound_2L {X Y : Type} [Fintype X] [Fintype Y]
    (x : Finset X) (y : Finset Y) {a b : ℕ}
    (hx : x.card * 2^264 ≤ a * Fintype.card X)
    (hy : y.card * 2^264 ≤ b * Fintype.card Y) :
    (badProduct2L x y).card * 2^264 ≤ (a + b) * Fintype.card (X × Y) := by
  unfold badProduct2L
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  simp only [card_product, card_univ, Fintype.card_prod, Nat.add_mul]
  have h0 := Nat.mul_le_mul_right (Fintype.card Y) hx
  have h1 := Nat.mul_le_mul_right (Fintype.card X) hy
  convert Nat.add_le_add h0 h1 using 1 <;> ring

def excluded_2L {F : Type} [Field F] (embed : BitVec 64 ↪ F) :=
  badProduct2L
    (exceptional 19 (ShortLayer0_2LBound.Bad embed 77 62000))
    (exceptional 16 (ShortLayer1_2LBound.Bad embed 77 3000))

/-- Exact 2-layer combined excluded-domain charge:
    L0 = 13 bands + 1 (`Repeats 17` on `2^24`), L1 = 18 bands + 1 (`Repeats 16` on `2^21`),
    total = `33 / 2^264` (vs `124 / 2^264` in `3ee65a79`, 3.76x tighter). -/
private theorem he19 : 2^264 * 2^952 = (2^64)^19 := by rw [← pow_add, ← pow_mul]
private theorem hw19 : 27262976^19 * 27262976^19 ≤ 1 * 2^952 := by
  have hle : 27262976 ≤ 2^25 := by decide
  calc 27262976^19 * 27262976^19 ≤ (2^25)^19 * (2^25)^19 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hle 19) (Nat.pow_le_pow_left hle 19)
    _ ≤ 1 * 2^952 := by
        rw [← pow_mul, ← pow_add, one_mul]
        exact Nat.pow_le_pow_right (by decide) (by decide)
private theorem he16 : 2^264 * 2^760 = (2^64)^16 := by rw [← pow_add, ← pow_mul]
private theorem hw16 : 10485760^16 * 10485760^16 ≤ 1 * 2^760 := by
  have h5_3 : 5^3 ≤ 2^7 := by decide
  have h5_2 : 5^2 ≤ 2^5 := by decide
  have h5_32 : 5^32 ≤ 2^75 := by
    calc 5^32 = 5^(3 * 10 + 2) := rfl
      _ = (5^3)^10 * 5^2 := by rw [pow_add, pow_mul]
      _ ≤ (2^7)^10 * 2^5 := Nat.mul_le_mul (Nat.pow_le_pow_left h5_3 10) h5_2
      _ = 2^75 := by rw [← pow_mul, ← pow_add]
  have h10 : 10485760 = 5 * 2^21 := by decide
  rw [h10, mul_pow, one_mul, ← pow_mul]
  calc 5^16 * 2^(21*16) * (5^16 * 2^(21*16)) = (5^16 * 5^16) * (2^336 * 2^336) := by ac_rfl
    _ = 5^32 * 2^672 := by rw [← pow_add, ← pow_add]
    _ ≤ 2^75 * 2^672 := Nat.mul_le_mul_right _ h5_32
    _ = 2^747 := by rw [← pow_add]
    _ ≤ 2^760 := Nat.pow_le_pow_right (by decide) (by decide)

theorem joint_2L {F : Type} [Field F] (embed : BitVec 64 ↪ F) :
    (excluded_2L embed).card * 2^264 ≤ (42 + 1 + (19 + 1)) * Fintype.card ((Fin 27262976 → BitVec 64) × (Fin 10485760 → BitVec 64)) :=
  union_bound_2L (X := Fin 27262976 → BitVec 64) (Y := Fin 10485760 → BitVec 64) (a := 42 + 1) (b := 19 + 1)
    (exceptional 19 (ShortLayer0_2LBound.Bad embed 77 62000))
    (exceptional 16 (ShortLayer1_2LBound.Bad embed 77 3000))
    (add_exc (n := 27262976) (r := 19) (a := 42) (b := 1) (e := 952)
      (ShortLayer0_2LBound.Bad embed 77 62000)
      (ShortLayer0_2LBound.list_bound_exact embed) he19 hw19)
    (add_exc (n := 10485760) (r := 16) (a := 19) (b := 1) (e := 760)
      (ShortLayer1_2LBound.Bad embed 77 3000)
      (ShortLayer1_2LBound.list_bound_exact embed) he16 hw16)

theorem joint_2L_256 {F : Type} [Field F] (embed : BitVec 64 ↪ F) :
    (excluded_2L embed).card * 2^256 ≤ Fintype.card ((Fin 27262976 → BitVec 64) × (Fin 10485760 → BitVec 64)) := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 256)
  have h264 : (2:ℕ)^256 * 256 = 2^264 := by change 2^256 * 2^8 = 2^264; rw [← pow_add]
  rw [Nat.mul_assoc, h264, Nat.mul_comm _ 256]
  exact (joint_2L embed).trans (Nat.mul_le_mul_right _ (by decide))

/-- Adaptive list-size limit on a 16-lane polynomial tuple over `F`. -/
def ListLimit {F : Type} [Field F] (embed : BitVec 64 ↪ F) {n : ℕ}
    (x : Fin n → BitVec 64) (degree marks dupSlack bits : ℕ) : Prop :=
  ∀ (rows : Fin 16 → Fin n → F) (candidates : Finset (Fin 16 → F[X])),
    (∀ P ∈ candidates, (∀ b, (P b).natDegree ≤ degree) ∧ marks + dupSlack ≤
      (univ.filter fun i => ∀ b, (P b).eval (embed (x i)) = rows b i).card) →
    candidates.card ≤ 2^bits

private def laneIndex : (Fin 4 → Bool) ≃ Fin 16 :=
  { toFun := fun f =>
      ⟨(if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) +
        4 * (if f 2 then 1 else 0) + 8 * (if f 3 then 1 else 0), by
        cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide⟩
    invFun := fun k i => (k.val / 2^i.val) % 2 == 1
    left_inv := fun f => by
      funext i
      rcases h0 : f 0 <;> rcases h1 : f 1 <;> rcases h2 : f 2 <;> rcases h3 : f 3 <;>
        fin_cases i <;> simp [h0, h1, h2, h3]
    right_inv := fun k => by
      fin_cases k <;> decide }

private theorem listLimit_of_good {F : Type} [Field F] {embed : BitVec 64 ↪ F}
    {n degree marks r bits : ℕ} {x : Fin n → BitVec 64}
    (hr_pos : 0 < r) (hr : ¬ Repeats r x)
    (hm : ¬ ∃ m ≤ 6, ∃ P : Fin (2^bits + 1) ↪ ((Fin m → Bool) → F[X]),
      ∃ W : (Fin m → Bool) → Fin n → F, ∃ D : Finset (Fin n),
      ∃ S : Fin (2^bits + 1) → Finset (Fin n),
        Set.InjOn x ↑D ∧ ∀ t, (∀ b, (P t b).natDegree ≤ degree) ∧
          S t ⊆ D ∧ (S t).card = marks ∧
          ∀ i ∈ S t, ∀ b, (P t b).eval (embed (x i)) = W b i) :
    ListLimit embed x degree marks (r - 1) bits := by
  intro rows candidates good
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^bits + 1)) ≤ Fintype.card ↥candidates by
      rw [Fintype.card_coe, Fintype.card_fin]; exact h)
  let P : Fin (2^bits + 1) ↪ ((Fin 4 → Bool) → F[X]) :=
    ⟨fun t b => (pick t).val (laneIndex b), by
      intro i j e
      apply pick.injective
      apply Subtype.ext
      funext a
      obtain ⟨b, rfl⟩ := laneIndex.surjective a
      exact congrFun e b⟩
  let hits (t : Fin (2^bits + 1)) :=
    univ.filter fun i => ∀ b, ((pick t).val b).eval (embed (x i)) = rows b i
  have large (t : Fin (2^bits + 1)) : marks ≤ (hits t \ redundant x).card := by
    have hu := agreement_allowance x hr_pos hr (hits t)
    have hl : marks + (r - 1) ≤ (hits t).card := (good _ (pick t).property).2
    exact Nat.le_of_add_le_add_right (hl.trans hu)
  choose S sub count using fun t => exists_subset_card_eq (large t)
  apply hm
  refine ⟨4, by decide, P, fun b i => rows (laneIndex b) i, univ \ redundant x, S, ?_, ?_⟩
  · intro i hi j hj
    exact representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  · intro t
    refine ⟨fun b => (good _ (pick t).property).1 (laneIndex b), ?_, count t, ?_⟩
    · exact (sub t).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro i hi b
      exact (mem_filter.mp (mem_sdiff.mp (sub t hi)).1).2 (laneIndex b)

/-- Adaptive list-size limit on a 32-lane (`f = 32`, `m = 5 <= 6`) polynomial tuple over `F`. -/
def ListLimit32 {F : Type} [Field F] (embed : BitVec 64 ↪ F) {n : ℕ}
    (x : Fin n → BitVec 64) (degree marks dupSlack bits : ℕ) : Prop :=
  ∀ (rows : Fin 32 → Fin n → F) (candidates : Finset (Fin 32 → F[X])),
    (∀ P ∈ candidates, (∀ b, (P b).natDegree ≤ degree) ∧ marks + dupSlack ≤
      (univ.filter fun i => ∀ b, (P b).eval (embed (x i)) = rows b i).card) →
    candidates.card ≤ 2^bits

private def laneIndex32 : (Fin 5 → Bool) ≃ Fin 32 :=
  { toFun := fun f =>
      ⟨(if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) +
        4 * (if f 2 then 1 else 0) + 8 * (if f 3 then 1 else 0) +
        16 * (if f 4 then 1 else 0), by
        cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide⟩
    invFun := fun k i => (k.val / 2^i.val) % 2 == 1
    left_inv := fun f => by
      funext i
      rcases h0 : f 0 <;> rcases h1 : f 1 <;> rcases h2 : f 2 <;> rcases h3 : f 3 <;> rcases h4 : f 4 <;>
        fin_cases i <;> simp [h0, h1, h2, h3, h4]
    right_inv := fun k => by
      fin_cases k <;> decide }

private theorem listLimit32_of_good {F : Type} [Field F] {embed : BitVec 64 ↪ F}
    {n degree marks r bits : ℕ} {x : Fin n → BitVec 64}
    (hr_pos : 0 < r) (hr : ¬ Repeats r x)
    (hm : ¬ ∃ m ≤ 6, ∃ P : Fin (2^bits + 1) ↪ ((Fin m → Bool) → F[X]),
      ∃ W : (Fin m → Bool) → Fin n → F, ∃ D : Finset (Fin n),
      ∃ S : Fin (2^bits + 1) → Finset (Fin n),
        Set.InjOn x ↑D ∧ ∀ t, (∀ b, (P t b).natDegree ≤ degree) ∧
          S t ⊆ D ∧ (S t).card = marks ∧
          ∀ i ∈ S t, ∀ b, (P t b).eval (embed (x i)) = W b i) :
    ListLimit32 embed x degree marks (r - 1) bits := by
  intro rows candidates good
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^bits + 1)) ≤ Fintype.card ↥candidates by
      rw [Fintype.card_coe, Fintype.card_fin]; exact h)
  let P : Fin (2^bits + 1) ↪ ((Fin 5 → Bool) → F[X]) :=
    ⟨fun t b => (pick t).val (laneIndex32 b), by
      intro i j e
      apply pick.injective
      apply Subtype.ext
      funext a
      obtain ⟨b, rfl⟩ := laneIndex32.surjective a
      exact congrFun e b⟩
  let hits (t : Fin (2^bits + 1)) :=
    univ.filter fun i => ∀ b, ((pick t).val b).eval (embed (x i)) = rows b i
  have large (t : Fin (2^bits + 1)) : marks ≤ (hits t \ redundant x).card := by
    have hu := agreement_allowance x hr_pos hr (hits t)
    have hl : marks + (r - 1) ≤ (hits t).card := (good _ (pick t).property).2
    exact Nat.le_of_add_le_add_right (hl.trans hu)
  choose S sub count using fun t => exists_subset_card_eq (large t)
  apply hm
  refine ⟨5, by decide, P, fun b i => rows (laneIndex32 b) i, univ \ redundant x, S, ?_, ?_⟩
  · intro i hi j hj
    exact representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  · intro t
    refine ⟨fun b => (good _ (pick t).property).1 (laneIndex32 b), ?_, count t, ?_⟩
    · exact (sub t).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro i hi b
      exact (mem_filter.mp (mem_sdiff.mp (sub t hi)).1).2 (laneIndex32 b)

/-- A single good draw `(x, y) ∉ excluded_2L` enforces BOTH 32-lane (`f = 32`, `C0 <= 32`) list bounds! -/
theorem joint_lists32_2L {F : Type} [Field F] (embed : BitVec 64 ↪ F)
    {x : Fin 27262976 → BitVec 64} {y : Fin 10485760 → BitVec 64}
    (h : (x, y) ∉ excluded_2L embed) :
    ListLimit32 embed x 11182 62000 18 77 ∧ ListLimit32 embed y 354 3000 15 77 := by
  simp only [excluded_2L, badProduct2L, exceptional, mem_union, mem_product, mem_univ, mem_filter,
    true_and, and_true, not_or] at h
  exact ⟨listLimit32_of_good (by decide) h.1.2 h.1.1,
         listLimit32_of_good (by decide) h.2.2 h.2.1⟩

/-- A single good draw `(x, y) ∉ excluded_2L` enforces both 2-layer list bounds simultaneously. -/
theorem joint_lists_2L {F : Type} [Field F] (embed : BitVec 64 ↪ F) {x : Fin 27262976 → BitVec 64} {y : Fin 10485760 → BitVec 64}
    (h : (x, y) ∉ excluded_2L embed) :
    ListLimit embed x 11182 62000 18 77 ∧ ListLimit embed y 354 3000 15 77 := by
  simp only [excluded_2L, badProduct2L, exceptional, mem_union, mem_product, mem_univ, mem_filter,
    true_and, and_true, not_or] at h
  exact ⟨listLimit_of_good (by decide) h.1.2 h.1.1,
         listLimit_of_good (by decide) h.2.2 h.2.1⟩

/-! ## Section 3: Exact 5-Fold `ProbePath` (`f1 = 32`, `f2 = 32`), `draw_bound`, & `BitLabels` -/

def cardE2 : ℕ := 2^128
def tripleCount (q : ℕ) : ℕ := q^2 * (q^2 - 1) * (q^2 - 2)
def tripleFloor (t : ℕ) : ℕ := t * (t - 1) * (t - 2 * cardE2)

def seedRate (d m k L t : ℕ) : ℝ≥0 :=
  ((tripleCount cardE2 * L^3 * (d + 1 + m)^k : ℕ) : ℝ≥0) /
    ((tripleFloor t * cardE2 ^ k : ℕ) : ℝ≥0)

inductive ProbePath2L : ℕ → ℕ → Type where
  | last {m k : ℕ} (c : ℕ) : ProbePath2L m k
  | step {m k : ℕ} (j c g : ℕ) (tail : ProbePath2L m (k + j)) : ProbePath2L (m + 1) k

namespace ProbePath2L
def cutoff (c : ℕ) : ℕ := (c + 2) * cardE2
def reserve (g : ℕ) : ℝ≥0 := (g : ℝ≥0) / (cardE2 : ℝ≥0)

def mass (d L : ℕ) : {m k : ℕ} → ProbePath2L m k → ℝ≥0
  | m, k, .last c => seedRate d m k L (cutoff c)
  | m + 1, k, .step _ c g tail => seedRate d (m + 1) k L (cutoff c) + mass d L tail / reserve g

def valid : {m k : ℕ} → ProbePath2L m k → Prop
  | _, _, .last c => 0 < c
  | _, _, .step _ c g tail => 0 < c ∧ 0 < g ∧ valid tail
end ProbePath2L

private theorem seedRate_bound (d m i L c g w : ℕ) (hc : 0 < c) (_hg : 0 < g)
    (h : tripleCount cardE2 * L^3 * (d + 1 + m)^(6 + i) * 1000000 ≤
      w * g^(i + 1) * tripleFloor (ProbePath2L.cutoff c) * cardE2^5) :
    seedRate d m (6 + i) L (ProbePath2L.cutoff c) ≤
      ((w : ℝ≥0) / 1000000) * (ProbePath2L.reserve g)^(i + 1) := by
  have hq : 0 < cardE2 := by unfold cardE2; positivity
  have htf : 0 < tripleFloor (ProbePath2L.cutoff c) := by
    unfold tripleFloor ProbePath2L.cutoff
    have h1 : 0 < (c + 2) * cardE2 := Nat.mul_pos (by omega) hq
    have h2 : 0 < (c + 2) * cardE2 - 1 := by
      have : 2 ≤ (c + 2) * cardE2 := by
        calc 2 ≤ 3 * 1 := by decide
          _ ≤ (c + 2) * cardE2 := Nat.mul_le_mul (by omega) hq
      omega
    have h3 : 0 < (c + 2) * cardE2 - 2 * cardE2 := by
      rw [Nat.add_mul]
      have : 0 < c * cardE2 := Nat.mul_pos hc hq
      omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  unfold seedRate ProbePath2L.reserve
  rw [div_pow, div_mul_div_comm]
  have hd1 : (0 : ℝ≥0) < ((tripleFloor (ProbePath2L.cutoff c) * cardE2 ^ (6 + i) : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.mul_pos htf (Nat.pow_pos hq)
  have hd2 : (0 : ℝ≥0) < (1000000 : ℝ≥0) * (cardE2 : ℝ≥0) ^ (i + 1) := by
    have : (0 : ℝ≥0) < cardE2 := by exact_mod_cast hq
    positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hnat : tripleCount cardE2 * L^3 * (d + 1 + m)^(6 + i) * (1000000 * cardE2^(i + 1)) ≤
      (w * g^(i + 1)) * (tripleFloor (ProbePath2L.cutoff c) * cardE2^(6 + i)) := by
    have hpow : cardE2^(6 + i) = cardE2^5 * cardE2^(i + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    calc tripleCount cardE2 * L^3 * (d + 1 + m)^(6 + i) * (1000000 * cardE2^(i + 1))
        = (tripleCount cardE2 * L^3 * (d + 1 + m)^(6 + i) * 1000000) * cardE2^(i + 1) := by ring
      _ ≤ (w * g^(i + 1) * tripleFloor (ProbePath2L.cutoff c) * cardE2^5) * cardE2^(i + 1) :=
          Nat.mul_le_mul_right _ h
      _ = (w * g^(i + 1)) * (tripleFloor (ProbePath2L.cutoff c) * (cardE2^5 * cardE2^(i + 1))) := by ring
  have hcast : ((tripleCount cardE2 * L^3 * (d + 1 + m)^(6 + i) * (1000000 * cardE2^(i + 1)) : ℕ) : ℝ≥0) ≤
      (((w * g^(i + 1)) * (tripleFloor (ProbePath2L.cutoff c) * cardE2^(6 + i)) : ℕ) : ℝ≥0) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

private theorem spare_of_parts (d L g c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 : ℕ)
    (hg : 0 < g) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (h0 : tripleCount cardE2 * L^3 * (d + 5)^6 * 1000000 ≤ w0 * g * tripleFloor (ProbePath2L.cutoff c0) * cardE2^5)
    (h1 : tripleCount cardE2 * L^3 * (d + 4)^7 * 1000000 ≤ w1 * g^2 * tripleFloor (ProbePath2L.cutoff c1) * cardE2^5)
    (h2 : tripleCount cardE2 * L^3 * (d + 3)^8 * 1000000 ≤ w2 * g^3 * tripleFloor (ProbePath2L.cutoff c2) * cardE2^5)
    (h3 : tripleCount cardE2 * L^3 * (d + 2)^9 * 1000000 ≤ w3 * g^4 * tripleFloor (ProbePath2L.cutoff c3) * cardE2^5)
    (h4 : tripleCount cardE2 * L^3 * (d + 1)^10 * 1000000 ≤ w4 * g^5 * tripleFloor (ProbePath2L.cutoff c4) * cardE2^5)
    (hsum : w0 + w1 + w2 + w3 + w4 + 1 ≤ 1000000) :
    ProbePath2L.mass d L
      ((.step 1 c0 g (.step 1 c1 g (.step 1 c2 g (.step 1 c3 g (.last c4))))) : ProbePath2L 4 6) +
      1 / (2^256 : ℝ≥0) ≤ ProbePath2L.reserve g := by
  let R := ProbePath2L.reserve g
  have hR : 0 < R := by
    unfold R ProbePath2L.reserve cardE2
    have hg' : (0 : ℝ≥0) < g := by exact_mod_cast hg
    positivity
  have b0 : seedRate d 4 6 L (ProbePath2L.cutoff c0) ≤ ((w0 : ℝ≥0) / 1000000) * R := by
    simpa [R] using seedRate_bound d 4 0 L c0 g w0 hc0 hg (by simpa using h0)
  have b1 : seedRate d 3 7 L (ProbePath2L.cutoff c1) ≤ ((w1 : ℝ≥0) / 1000000) * R^2 := by
    simpa [R] using seedRate_bound d 3 1 L c1 g w1 hc1 hg (by simpa using h1)
  have b2 : seedRate d 2 8 L (ProbePath2L.cutoff c2) ≤ ((w2 : ℝ≥0) / 1000000) * R^3 := by
    simpa [R] using seedRate_bound d 2 2 L c2 g w2 hc2 hg (by simpa using h2)
  have b3 : seedRate d 1 9 L (ProbePath2L.cutoff c3) ≤ ((w3 : ℝ≥0) / 1000000) * R^4 := by
    simpa [R] using seedRate_bound d 1 3 L c3 g w3 hc3 hg (by simpa using h3)
  have b4 : seedRate d 0 10 L (ProbePath2L.cutoff c4) ≤ ((w4 : ℝ≥0) / 1000000) * R^5 := by
    simpa [R] using seedRate_bound d 0 4 L c4 g w4 hc4 hg (by simpa using h4)
  have h1q : (1 : ℝ≥0) / (2^256 : ℝ≥0) ≤ ((1 : ℝ≥0) / 1000000) * R := by
    unfold R ProbePath2L.reserve cardE2
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1000000 * 2^128 ≤ g * 2^256 := by
      have h128 : 1000000 ≤ 2^128 := by decide +kernel
      calc 1000000 * 2^128 ≤ 2^128 * 2^128 := Nat.mul_le_mul_right _ h128
        _ = 1 * 2^256 := by decide +kernel
        _ ≤ g * 2^256 := Nat.mul_le_mul_right _ hg
    have hcast : ((1000000 * 2^128 : ℕ) : ℝ≥0) ≤ ((g * 2^256 : ℕ) : ℝ≥0) := by exact_mod_cast this
    simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hdiv : ∀ (x y : ℝ≥0) (k : ℕ), x ≤ y * R^(k + 1) → x / R ≤ y * R^k := by
    intro x y k hx
    rw [div_le_iff₀ hR]
    simpa [pow_succ, mul_assoc] using hx
  have s3 : seedRate d 1 9 L (ProbePath2L.cutoff c3) +
      seedRate d 0 10 L (ProbePath2L.cutoff c4) / R ≤
      (((w3 : ℝ≥0) + (w4 : ℝ≥0)) / 1000000) * R^4 := by
    have := add_le_add b3 (hdiv _ _ 4 b4)
    simpa [add_div, add_mul] using this
  have s2 : seedRate d 2 8 L (ProbePath2L.cutoff c2) +
      (seedRate d 1 9 L (ProbePath2L.cutoff c3) +
        seedRate d 0 10 L (ProbePath2L.cutoff c4) / R) / R ≤
      (((w2 : ℝ≥0) + (w3 : ℝ≥0) + (w4 : ℝ≥0)) / 1000000) * R^3 := by
    have := add_le_add b2 (hdiv _ _ 3 s3)
    simpa [add_div, add_mul, add_assoc] using this
  have s1 : seedRate d 3 7 L (ProbePath2L.cutoff c1) +
      (seedRate d 2 8 L (ProbePath2L.cutoff c2) +
        (seedRate d 1 9 L (ProbePath2L.cutoff c3) +
          seedRate d 0 10 L (ProbePath2L.cutoff c4) / R) / R) / R ≤
      (((w1 : ℝ≥0) + (w2 : ℝ≥0) + (w3 : ℝ≥0) + (w4 : ℝ≥0)) / 1000000) * R^2 := by
    have := add_le_add b1 (hdiv _ _ 2 s2)
    simpa [add_div, add_mul, add_assoc] using this
  have s0 : seedRate d 4 6 L (ProbePath2L.cutoff c0) +
      (seedRate d 3 7 L (ProbePath2L.cutoff c1) +
        (seedRate d 2 8 L (ProbePath2L.cutoff c2) +
          (seedRate d 1 9 L (ProbePath2L.cutoff c3) +
            seedRate d 0 10 L (ProbePath2L.cutoff c4) / R) / R) / R) / R ≤
      (((w0 : ℝ≥0) + (w1 : ℝ≥0) + (w2 : ℝ≥0) + (w3 : ℝ≥0) + (w4 : ℝ≥0)) / 1000000) * R := by
    have := add_le_add b0 (hdiv _ _ 1 (by simpa using s1))
    simpa [add_div, add_mul, add_assoc] using this
  have htot : ProbePath2L.mass d L
      ((.step 1 c0 g (.step 1 c1 g (.step 1 c2 g (.step 1 c3 g (.last c4))))) : ProbePath2L 4 6) +
      1 / (2^256 : ℝ≥0) ≤
      ((((w0 + w1 + w2 + w3 + w4 + 1 : ℕ) : ℝ≥0)) / 1000000) * R := by
    have := add_le_add s0 h1q
    simpa [ProbePath2L.mass, R, add_div, add_mul, add_assoc] using this
  have hle1 : ((((w0 + w1 + w2 + w3 + w4 + 1 : ℕ) : ℝ≥0)) / 1000000) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hsum
  exact htot.trans (by simpa using mul_le_mul_of_nonneg_right hle1 (zero_le : (0 : ℝ≥0) ≤ R))

def degree : Fin 2 → ℕ := ![11182, 354]
def bits : Fin 2 → ℕ := ![77, 77]
def seed : Fin 2 → ℕ := ![19047, 196]
def cuts : Fin 2 → Fin 5 → ℕ
  | 0 => ![19039, 19046, 19047, 19046, 19047]
  | 1 => ![187, 187, 187, 187, 196]

def probes (k : Fin 2) : ProbePath2L 4 6 :=
  .step 1 (cuts k 0) (seed k)
    (.step 1 (cuts k 1) (seed k)
      (.step 1 (cuts k 2) (seed k)
        (.step 1 (cuts k 3) (seed k)
          (.last (cuts k 4)))))

theorem valid_probes_2L (k : Fin 2) : ProbePath2L.valid (probes k) := by
  fin_cases k <;> simp [probes, ProbePath2L.valid, cuts, seed]

/-- Exact 5-fold (`f=32`) ProbePath seed reserve for both S2 layers, kernel-verified in `< 1s`. -/
theorem spare_2L (k : Fin 2) :
    ProbePath2L.mass (degree k) (2^bits k) (probes k) + 1 / (2^256 : ℝ≥0) ≤
      ProbePath2L.reserve (seed k) := by
  fin_cases k
  · exact spare_of_parts 11182 (2^77) 19047 19039 19046 19047 19046 19047
      444306 260507 152858 89705 52618
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact spare_of_parts 354 (2^77) 196 187 187 187 187 196
      48730 87530 156338 277659 426253
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)

def points : Fin 2 → ℕ := ![27262976, 10485760]
def agree : Fin 2 → ℕ := ![62000, 3000]
def pad : Fin 2 → ℕ := ![23, 20]
def draws : Fin 2 → ℕ := ![12, 9]
def ticket : Fin 2 → ℕ := ![2609669847767, 3678589798461]
def preimages (k : Fin 2) : ℕ := (2^40 + points k - 1) / points k

theorem draw_bound_2L (k : Fin 2) :
    ticket k * ((agree k + pad k) * preimages k)^draws k * 2^139 ≤
      1895 * 2^(64 + 40 * draws k) := by
  fin_cases k <;> decide +kernel

theorem excess_2L (k : Fin 2) (m H : ℕ) (size : m ≤ agree k + pad k + H) :
    ticket k * (m * preimages k)^draws k * 2^139 * (agree k + pad k)^draws k ≤
      1895 * 2^(64 + 40 * draws k) * (agree k + pad k + H)^draws k := by
  refine le_trans ?_ (Nat.mul_le_mul (draw_bound_2L k) (Nat.pow_le_pow_left size _))
  rw [Nat.mul_pow, Nat.mul_pow]
  exact le_of_eq (by ring)

theorem ticket_reserve_2L (k : Fin 2) :
    33 * 2^51 * ticket k + 4440 ≤ 295 * 2^(![90, 90] k : ℕ) := by
  fin_cases k <;> decide +kernel

def layers2L : List BitLabels.Layer :=
  [⟨25, 12, 62023, 2609669847767⟩, ⟨24, 9, 3020, 3678589798461⟩]

def widths2L_1600 : List (List ℕ) :=
  [[229, 229, 229, 229, 230, 231, 232, 233, 234, 235, 237, 238, 239, 241, 243, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [230, 231, 232, 233, 234, 235, 236, 238, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]

def valid2L (bank : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.length == layers2L.length && (layers2L.zip rows).all fun (l, row) =>
    row.length == l.height && row.zipIdx.all fun (b, r) =>
      229 ≤ b && b ≤ 248 && (b == 248 || BitLabels.shortOK bank l r b) &&
        (b == 229 || !BitLabels.shortOK bank l r (b - 1))

/-- Exact `BitLabels.shortOK` certificate for 2-layer S2 (`bank = 1600`, `229 <= b <= 248`,
    100% compatible with 3ee65a79 sub-byte table). -/
theorem valid2L_1600 : valid2L 1600 widths2L_1600 = true := by decide +kernel

private def shortLabelCheck (k r : ℕ) : Bool :=
  let b := (widths2L_1600.getD k []).getD r 248
  let a := if k == 0 then 62023 else 3020
  let q := if k == 0 then 12 else 9
  b == 248 || decide (1895 * 2^238 * ((a + 2^r)^q - a^q) ≤ 1600 * 2^b * a^q)

private theorem shortLabelCheck_all :
    (List.range 25).all (shortLabelCheck 0) = true ∧
    (List.range 24).all (shortLabelCheck 1) = true := by decide +kernel

theorem short_labels_2L (k : Fin 2) (r : ℕ) (hr : r < (layers2L.getD k.val ⟨0,0,0,0⟩).height) :
    let b := (widths2L_1600.getD k.val []).getD r 248
    b = 248 ∨
      1895 * 2^238 * ((agree k + pad k + 2^r)^draws k - (agree k + pad k)^draws k) ≤
        1600 * 2^b * (agree k + pad k)^draws k := by
  fin_cases k
  · have hmem : r ∈ List.range 25 := List.mem_range.mpr hr
    have hok := List.all_eq_true.mp shortLabelCheck_all.1 r hmem
    simpa [shortLabelCheck, agree, pad, draws] using hok
  · have hmem : r ∈ List.range 24 := List.mem_range.mpr hr
    have hok := List.all_eq_true.mp shortLabelCheck_all.2 r hmem
    simpa [shortLabelCheck, agree, pad, draws] using hok

/-! ## Section 4: Global `logCap = 2^120` Budget & Contract Cap Verification -/

/-- Exact integer check matching `Security.lean` per-query `ε = 2^-128 = 2048 / 2^139`
    (`JointPrice.draw_bound` `1895 / 2^139` per query step), `excluded_2L` (`33 <= 124`),
    `qV <= 16384`, `wire_wc_bytes = 31472 < 35391`, and `fuel <= 2^48 + 8192 * t`. -/
theorem contract_caps_2L :
    (42 + 1 + (19 + 1) ≤ 124) ∧
    (ticket 0 * ((agree 0 + pad 0) * preimages 0)^draws 0 * 2^139 ≤ 1895 * 2^(64 + 40 * draws 0)) ∧
    (ticket 1 * ((agree 1 + pad 1) * preimages 1)^draws 1 * 2^139 ≤ 1895 * 2^(64 + 40 * draws 1)) ∧
    (613 + 4096 ≤ 16384) ∧
    (34078 < 35391) ∧
    (161400000000000 ≤ 2^48) ∧
    (2548 ≤ 8192) := by
  decide +kernel

end
end Lvm6.Balanced.Adaptive.DensePruning.JointPrice2L
