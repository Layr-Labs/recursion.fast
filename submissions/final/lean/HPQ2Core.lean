import HPQ2P1
import Subfield32Code
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Subfield32GlueXBInd
import CombinedCert
import Lvm6WhirST

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

/-! # H-PQ2, part Core: concatenation of 40 modules (each in its own section). -/

-- ===== module Gauss =====
section

/-! CN-PX (P13): a functional Gauss–Jordan kernel finder and its correctness (proof-help for the solver `x2`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.Gauss

open Finset

variable {F : Type} [Field F] [DecidableEq F]

/-- The elimination state: which columns are pivots, and the reduced pivot row stored at its pivot column. -/
structure GS (F : Type) where
  piv : ℕ → Bool
  T : ℕ → ℕ → F

/-- The dot product on the first `N` columns. -/
def dot (N : ℕ) (u v : ℕ → F) : F := ∑ j ∈ range N, u j * v j

/-- The pivot columns below `N`. -/
def pivs (N : ℕ) (st : GS F) : Finset ℕ := (range N).filter fun p ↦ st.piv p = true

/-- A row reduced against the pivot rows. -/
def gred (N : ℕ) (st : GS F) (v : ℕ → F) : ℕ → F := fun q ↦ v q - ∑ p ∈ pivs N st, v p * st.T p q

/-- The first column below `N` where `w` is nonzero. -/
def firstNZ (N : ℕ) (w : ℕ → F) : Option ℕ := (List.range N).find? fun j ↦ decide (w j ≠ 0)

/-- One elimination step with the row `v`. -/
def gstep (N : ℕ) (st : GS F) (v : ℕ → F) : GS F :=
  match firstNZ N (gred N st v) with
  | none => st
  | some j =>
    ⟨Function.update st.piv j true, fun p q ↦
      if p = j then (gred N st v j)⁻¹ * gred N st v q
      else st.T p q - st.T p j * ((gred N st v j)⁻¹ * gred N st v q)⟩

/-- Elimination of the first `k` rows of `A`. -/
def gauss (N : ℕ) (A : ℕ → ℕ → F) : ℕ → GS F
  | 0 => ⟨fun _ ↦ false, fun _ _ ↦ 0⟩
  | k + 1 => gstep N (gauss N A k) (A k)

/-- The first free (non-pivot) column below `N`. -/
def firstFree (N : ℕ) (st : GS F) : Option ℕ := (List.range N).find? fun j ↦ !st.piv j

/-- The kernel vector of a free column `j₀`: `1` at `j₀`, `−T p j₀` at each pivot `p`. -/
def kerVec (N : ℕ) (st : GS F) (j₀ : ℕ) : ℕ → F := fun q ↦
  if q = j₀ then 1 else if q < N ∧ st.piv q = true then - st.T q j₀ else 0

/-- **The invariant**: pivot rows are reduced (unit at their pivot, zero at the other pivots). -/
def Red (N : ℕ) (st : GS F) : Prop :=
  ∀ p ∈ pivs N st, st.T p p = 1 ∧ ∀ p' ∈ pivs N st, p' ≠ p → st.T p p' = 0

theorem mem_pivs {N : ℕ} {st : GS F} {p : ℕ} : p ∈ pivs N st ↔ p < N ∧ st.piv p = true := by
  simp [pivs]

/-- The reduced row vanishes at the pivots. -/
theorem gred_piv {N : ℕ} {st : GS F} (hR : Red N st) (v : ℕ → F) {p : ℕ} (hp : p ∈ pivs N st) :
    gred N st v p = 0 := by
  simp only [gred]
  rw [Finset.sum_eq_single p (fun p' hp' hne ↦ by rw [(hR p' hp').2 p hp (Ne.symm hne), mul_zero])
    (fun h ↦ absurd hp h), (hR p hp).1, mul_one, sub_self]

theorem dot_sub_sum (N : ℕ) (st : GS F) (v c : ℕ → F) :
    dot N (gred N st v) c = dot N v c - ∑ p ∈ pivs N st, v p * dot N (st.T p) c := by
  simp only [dot, gred, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

theorem firstNZ_none {N : ℕ} {w : ℕ → F} (h : firstNZ N w = none) : ∀ j < N, w j = 0 := by
  intro j hj
  have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
  simpa using this

theorem firstNZ_some {N : ℕ} {w : ℕ → F} {j : ℕ} (h : firstNZ N w = some j) : j < N ∧ w j ≠ 0 := by
  have h1 := List.find?_some h
  have h2 := List.mem_range.1 (List.mem_of_find?_eq_some h)
  exact ⟨h2, by simpa using h1⟩

/-- `Red` is preserved by a step. -/
theorem red_gstep {N : ℕ} {st : GS F} (hR : Red N st) (v : ℕ → F) : Red N (gstep N st v) := by
  unfold gstep
  split
  · exact hR
  · rename_i j hj
    obtain ⟨hjN, hw⟩ := firstNZ_some hj
    set w := gred N st v
    have hjp : j ∉ pivs N st := fun h ↦ hw (gred_piv hR v h)
    have hmem : ∀ p, p ∈ pivs N ⟨Function.update st.piv j true, fun p q ↦ if p = j then (w j)⁻¹ * w q
        else st.T p q - st.T p j * ((w j)⁻¹ * w q)⟩ ↔ p = j ∨ p ∈ pivs N st := by
      intro p
      simp only [mem_pivs, Function.update_apply]
      by_cases hpj : p = j
      · subst hpj; simp [hjN]
      · simp [hpj]
    intro p hp
    rw [hmem] at hp
    simp only
    rcases hp with rfl | hp
    · refine ⟨by simp [inv_mul_cancel₀ hw], fun p' hp' hne ↦ ?_⟩
      rw [hmem] at hp'
      rcases hp' with rfl | hp'
      · exact absurd rfl hne
      · simp [show w p' = 0 from gred_piv hR v hp']
    · have hpj : p ≠ j := fun h ↦ hjp (h ▸ hp)
      refine ⟨?_, fun p' hp' hne ↦ ?_⟩
      · simp [hpj, (hR p hp).1, show w p = 0 from gred_piv hR v hp]
      · rw [hmem] at hp'
        rcases hp' with rfl | hp'
        · simp [hpj, inv_mul_cancel₀ hw]
        · simp [hpj, (hR p hp).2 p' hp' hne, show w p' = 0 from gred_piv hR v hp']

/-- The kernel of the processed rows is the kernel of the pivot rows, through a step. -/
theorem ker_gstep {N : ℕ} {st : GS F} (hR : Red N st) (v c : ℕ → F) :
    (∀ p ∈ pivs N (gstep N st v), dot N ((gstep N st v).T p) c = 0) ↔
      dot N v c = 0 ∧ ∀ p ∈ pivs N st, dot N (st.T p) c = 0 := by
  unfold gstep
  split
  · rename_i hn
    have h0 : dot N (gred N st v) c = 0 := by
      simp only [dot]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [firstNZ_none hn j (Finset.mem_range.1 hj), zero_mul]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [dot_sub_sum] at h0
      rw [Finset.sum_eq_zero fun p hp ↦ by rw [h p hp, mul_zero], sub_zero] at h0
      exact h0
    · exact fun h ↦ h.2
  · rename_i j hj
    obtain ⟨hjN, hw⟩ := firstNZ_some hj
    set w := gred N st v
    have hjp : j ∉ pivs N st := fun h ↦ hw (gred_piv hR v h)
    have hmem : ∀ p, p ∈ pivs N ⟨Function.update st.piv j true, fun p q ↦ if p = j then (w j)⁻¹ * w q
        else st.T p q - st.T p j * ((w j)⁻¹ * w q)⟩ ↔ p = j ∨ p ∈ pivs N st := by
      intro p
      simp only [mem_pivs, Function.update_apply]
      by_cases hpj : p = j
      · subst hpj; simp [hjN]
      · simp [hpj]
    have dw : dot N (fun q ↦ (w j)⁻¹ * w q) c = (w j)⁻¹ * dot N w c := by
      simp only [dot, Finset.mul_sum, mul_assoc]
    have dT : ∀ p, p ≠ j → dot N (fun q ↦ st.T p q - st.T p j * ((w j)⁻¹ * w q)) c =
        dot N (st.T p) c - st.T p j * ((w j)⁻¹ * dot N w c) := by
      intro p _
      simp only [dot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hwinv : (w j)⁻¹ ≠ 0 := inv_ne_zero hw
    simp only
    constructor
    · intro h
      have hwj := h j ((hmem j).2 (Or.inl rfl))
      simp only [ite_true] at hwj
      rw [dw] at hwj
      have hw0 : dot N w c = 0 := (mul_eq_zero.1 hwj).resolve_left hwinv
      have hT : ∀ p ∈ pivs N st, dot N (st.T p) c = 0 := by
        intro p hp
        have hpj : p ≠ j := fun e ↦ hjp (e ▸ hp)
        have := h p ((hmem p).2 (Or.inr hp))
        simp only [hpj, ite_false] at this
        rw [dT p hpj, hw0, mul_zero, mul_zero, sub_zero] at this
        exact this
      refine ⟨?_, hT⟩
      have := dot_sub_sum N st v c
      rw [Finset.sum_eq_zero fun p hp ↦ by rw [hT p hp, mul_zero], sub_zero] at this
      rw [← this]; exact hw0
    · rintro ⟨hv, hT⟩ p hp
      have hw0 : dot N w c = 0 := by
        rw [dot_sub_sum, hv, Finset.sum_eq_zero fun p hp ↦ by rw [hT p hp, mul_zero], sub_zero]
      rw [hmem] at hp
      by_cases hpj : p = j
      · subst hpj; simp only [ite_true]; rw [dw, hw0, mul_zero]
      · simp only [hpj, ite_false]
        rw [dT p hpj, hw0, mul_zero, mul_zero, sub_zero]
        exact hT p (hp.resolve_left hpj)

theorem red_gauss (N : ℕ) (A : ℕ → ℕ → F) : ∀ k, Red N (gauss N A k)
  | 0 => fun p hp ↦ by simp [mem_pivs, gauss] at hp
  | k + 1 => red_gstep (red_gauss N A k) (A k)

/-- **The kernel invariant**: after `k` rows, `c` is killed by the pivot rows iff by the first `k` rows. -/
theorem ker_gauss (N : ℕ) (A : ℕ → ℕ → F) (c : ℕ → F) : ∀ k,
    (∀ p ∈ pivs N (gauss N A k), dot N ((gauss N A k).T p) c = 0) ↔ ∀ i < k, dot N (A i) c = 0
  | 0 => by simp [mem_pivs, gauss]
  | k + 1 => by
    show (∀ p ∈ pivs N (gstep N (gauss N A k) (A k)), dot N ((gstep N (gauss N A k) (A k)).T p) c = 0) ↔ _
    rw [ker_gstep (red_gauss N A k), ker_gauss N A c k]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · exact fun h ↦ ⟨h k (Nat.lt_succ_self k), fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩

/-- The kernel vector of a free column is killed by every pivot row. -/
theorem dot_kerVec {N : ℕ} {st : GS F} (hR : Red N st) {j₀ : ℕ} (hj₀ : j₀ < N) (hf : st.piv j₀ = false)
    {p : ℕ} (hp : p ∈ pivs N st) : dot N (st.T p) (kerVec N st j₀) = 0 := by
  have hpj : p ≠ j₀ := fun e ↦ by rw [mem_pivs, e, hf] at hp; simp at hp
  simp only [dot, kerVec]
  rw [← Finset.sum_filter_add_sum_filter_not (range N) (fun q ↦ q = j₀)]
  have e1 : (range N).filter (fun q ↦ q = j₀) = {j₀} := by
    ext q; simp only [mem_filter, mem_range, mem_singleton]; constructor
    · exact fun h ↦ h.2
    · rintro rfl; exact ⟨hj₀, rfl⟩
  rw [e1, Finset.sum_singleton, if_pos rfl, mul_one]
  rw [Finset.sum_eq_single_of_mem p (by simp [hpj, (mem_pivs.1 hp).1])]
  · rw [if_neg hpj, if_pos (mem_pivs.1 hp), (hR p hp).1]; ring
  · intro q hq hqp
    simp only [mem_filter, mem_range] at hq
    rw [if_neg hq.2]
    split_ifs with h
    · rw [(hR p hp).2 q (mem_pivs.2 h) hqp]; ring
    · ring

/-- **Correctness of the kernel finder**: if the first `nr` rows of `A` kill a vector that is nonzero on the
first `N` columns, there is a free column, and its kernel vector is nonzero and killed by those rows. -/
theorem gauss_ker (N nr : ℕ) (A : ℕ → ℕ → F) (h : ∃ c : ℕ → F, (∃ j < N, c j ≠ 0) ∧ ∀ i < nr, dot N (A i) c = 0) :
    ∃ j₀, firstFree N (gauss N A nr) = some j₀ ∧ j₀ < N ∧
      kerVec N (gauss N A nr) j₀ j₀ = 1 ∧ ∀ i < nr, dot N (A i) (kerVec N (gauss N A nr) j₀) = 0 := by
  set st := gauss N A nr
  have hR := red_gauss N A nr
  obtain ⟨c, ⟨j, hjN, hcj⟩, hc⟩ := h
  have hcT := (ker_gauss N A c nr).2 hc
  cases hff : firstFree N st with
  | none =>
    exfalso
    have hall : ∀ q < N, st.piv q = true := fun q hq ↦ by
      have := List.find?_eq_none.1 hff q (List.mem_range.2 hq)
      simpa using this
    apply hcj
    have := hcT j (mem_pivs.2 ⟨hjN, hall j hjN⟩)
    simp only [dot] at this
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjN) (fun q hq hqj ↦ by
      rw [(hR j (mem_pivs.2 ⟨hjN, hall j hjN⟩)).2 q (mem_pivs.2 ⟨Finset.mem_range.1 hq,
        hall q (Finset.mem_range.1 hq)⟩) hqj, zero_mul]), (hR j (mem_pivs.2 ⟨hjN, hall j hjN⟩)).1,
      one_mul] at this
    exact this
  | some j₀ =>
    have h1 := List.find?_some hff
    have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hff)
    have hf : st.piv j₀ = false := by simpa using h1
    refine ⟨j₀, rfl, h2, by simp [kerVec], ?_⟩
    exact (ker_gauss N A _ nr).1 fun p hp ↦ dot_kerVec hR h2 hf hp

/-! ## Echelon form: a pivot row vanishes before its pivot, so the first free column's kernel vector is monic -/

/-- **Echelon**: every pivot row is zero at the columns before its pivot. -/
def Ech (N : ℕ) (st : GS F) : Prop := ∀ p ∈ pivs N st, ∀ q < p, st.T p q = 0

theorem firstNZ_before {N : ℕ} {w : ℕ → F} {j : ℕ} (h : firstNZ N w = some j) : ∀ q < j, w q = 0 := by
  intro q hq
  have := (List.find?_range_eq_some.1 h).2.2 q hq
  simpa using this

theorem ech_gstep {N : ℕ} {st : GS F} (hR : Red N st) (hE : Ech N st) (v : ℕ → F) : Ech N (gstep N st v) := by
  unfold gstep
  split
  · exact hE
  · rename_i j hj
    obtain ⟨hjN, hw⟩ := firstNZ_some hj
    have hb := firstNZ_before hj
    set w := gred N st v
    have hmem : ∀ p, p ∈ pivs N ⟨Function.update st.piv j true, fun p q ↦ if p = j then (w j)⁻¹ * w q
        else st.T p q - st.T p j * ((w j)⁻¹ * w q)⟩ ↔ p = j ∨ p ∈ pivs N st := by
      intro p
      simp only [mem_pivs, Function.update_apply]
      by_cases hpj : p = j
      · subst hpj; simp [hjN]
      · simp [hpj]
    intro p hp q hq
    rw [hmem] at hp
    simp only
    rcases hp with rfl | hp
    · simp [hb q hq]
    · have hjp : p ≠ j := fun e ↦ hw (by rw [← e]; exact gred_piv hR v hp)
      rw [if_neg hjp, hE p hp q hq]
      rcases lt_or_gt_of_ne hjp with h | h
      · rw [hb q (by omega)]; ring
      · rw [hE p hp j h]; ring

theorem ech_gauss (N : ℕ) (A : ℕ → ℕ → F) : ∀ k, Ech N (gauss N A k)
  | 0 => fun p hp ↦ by simp [mem_pivs, gauss] at hp
  | k + 1 => ech_gstep (red_gauss N A k) (ech_gauss N A k) (A k)

/-- The kernel vector of a free column `j₀` vanishes above `j₀` (in echelon form). -/
theorem kerVec_above {N : ℕ} {st : GS F} (hE : Ech N st) {j₀ q : ℕ} (hq : j₀ < q) :
    kerVec N st j₀ q = 0 := by
  simp only [kerVec, if_neg (Nat.ne_of_gt hq)]
  split_ifs with h
  · rw [hE q (mem_pivs.2 h) j₀ hq, neg_zero]
  · rfl

open Polynomial in
/-- The polynomial with coefficients `c` on the first `N` columns. -/
noncomputable def polyOf (N : ℕ) (c : ℕ → F) : F[X] := ∑ j ∈ range N, C (c j) * X ^ j

open Polynomial in
theorem coeff_polyOf (N : ℕ) (c : ℕ → F) (j : ℕ) : (polyOf N c).coeff j = if j < N then c j else 0 := by
  simp [polyOf, coeff_C_mul_X_pow, Finset.sum_ite_eq']

open Polynomial in
/-- **The kernel polynomial is monic of degree `j₀`.** -/
theorem kerPoly_monic {N : ℕ} {st : GS F} (hE : Ech N st) {j₀ : ℕ} (hj₀ : j₀ < N) :
    (polyOf N (kerVec N st j₀)).Monic ∧ (polyOf N (kerVec N st j₀)).natDegree = j₀ := by
  have hc : ∀ j, (polyOf N (kerVec N st j₀)).coeff j = if j < N then kerVec N st j₀ j else 0 :=
    coeff_polyOf N _
  have h1 : (polyOf N (kerVec N st j₀)).coeff j₀ = 1 := by rw [hc, if_pos hj₀]; simp [kerVec]
  have h0 : ∀ q, j₀ < q → (polyOf N (kerVec N st j₀)).coeff q = 0 := fun q hq ↦ by
    rw [hc]; split_ifs
    · exact kerVec_above hE hq
    · rfl
  have hd : (polyOf N (kerVec N st j₀)).natDegree = j₀ := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.2 fun q hq ↦ h0 q (by exact_mod_cast hq)
    · exact le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hd, h1], hd⟩

end Lvm6.Whir.PQ.Gauss


end

-- ===== module PQFields =====
section
-- CN-N1 (H-PQ2 piece N1): the field instances for the projected-quotient last level on the
-- leader's E2 = GF(2^128). New file; imports the leader's modules read-only.

/-!
# N1: `B = GF(2^32) ⊂ E2 = GF(2^128)`, the L2 domain in `B`, and the B-row re-reading

crypto-notes' PQ Lean (`ProjectedQuotients/*`) works over `{B K : Type} [Field B] [Fintype B]
[Field K] [Algebra B K] [Fintype K]` with `c = finrank B K`, a sample generator
`IsGenerator B ξ := IntermediateField.adjoin B {ξ} = ⊤` (`PolyMultLevels.IsGenerator`), points
`x : ι → B` (or `Dom : Finset B`) and a `B`-valued word `U : ι → W → B`. This file supplies those
objects for the leader's L2 (shape B):

* **`B32`**: `{x ∈ E2 | x^(2^32) = x}` as a `Subfield E2`; `card_B32 : |B32| = 2^32`,
  **`finrank_B32 : finrank B32 E2 = 4`**.
* **`isGen_B32_iff`**: `adjoin B32 {ξ} = ⊤ ↔ ξ.im ≠ 0` (`ξ ∉ K`), **`isGen_B32_omega`** (the
  generator `ω` of `E2 = K[ω]`), `card_gens_B32 : #{ξ | adjoin B32 {ξ} = ⊤} = 2^128 − 2^64`.
* **Domain inclusion**: `point_mem_B32 : v < 2^32 → algebraMap K E2 (point v) ∈ B32`; the leader's
  L2 positions `domE h` (`h ≤ 32`, deployed `h = 22`) factor through **`domB h : Fin (2^h) ↪ B32`**
  (`domE_eq_domB`). Distinctness of the `2^22` symbol points is the embedding `domB 22`
  (`domB_injective`, `card_DomB`); it is proved from `point_injOn`, not by enumeration.
* **The leaf-to-row transform (Prop. E)**, generic over a tower `B ⊆ F` and a `B`-basis `b` of `F`:
  `coordPoly b g t` (coordinate `t` of every coefficient of `g`); `eval_coordPoly`:
  `coordPoly b g t (c) = b.repr (g (c)) t` for `c ∈ B`; `coordTuple`, `rereadW`; **`agree_reread`**:
  the agreement set of an `F`-tuple with an `F`-word equals the agreement set of its coordinate
  tuple with the re-read `B`-word; `degLE_coordTuple`; `coordTuple_injective`; `leaf_eq_sum`
  (a leaf is recovered from its `B`-row).
* **Fallback `B = K = GF(2^64)`, `c = 2`**: `finrank_K_E2 : finrank K E2 = 2`, `isGen_K_iff`,
  `isGen_K_omega`; the domain is `point` itself.
-/

set_option autoImplicit false

namespace Lvm6.PQFields

open LeanVM.Parameters Polynomial Module Finset
open LeanVM.Protocol.Whir.AffineCombiner (agree mem_agree DegLE)

/-! ## Characteristic two and Frobenius fixed points in `E2` -/

instance charP_E2 : CharP E2 2 := charP_of_injective_algebraMap (algebraMap K E2).injective 2

theorem card_K : Fintype.card K = 2 ^ 64 := BF64.card_bf64

/-- `{x ∈ E2 | x^(2^n) = x}`, the fixed field of the `n`-th Frobenius power. -/
def fix (n : ℕ) : Subfield E2 := (iterateFrobenius E2 2 n).eqLocusField (RingHom.id E2)

theorem mem_fix {n : ℕ} {x : E2} : x ∈ fix n ↔ x ^ 2 ^ n = x := by
  simp [fix, RingHom.eqLocusField, iterateFrobenius_def]

theorem pow_two_pow_add (n : ℕ) (x : E2) (m : ℕ) : x ^ 2 ^ (n + m) = (x ^ 2 ^ n) ^ 2 ^ m := by
  rw [pow_add, pow_mul]

/-- At most `2^n` points are fixed by the `n`-th Frobenius power (`n ≥ 1`). -/
theorem card_fix_le {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun x : E2 ↦ x ^ 2 ^ n = x).card ≤ 2 ^ n := by
  have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hne : (X ^ 2 ^ n - X : E2[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  calc (univ.filter fun x : E2 ↦ x ^ 2 ^ n = x).card
      ≤ (X ^ 2 ^ n - X : E2[X]).roots.toFinset.card := by
        refine card_le_card fun x hx ↦ ?_
        rw [mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, hx.2, sub_self]
    _ ≤ (X ^ 2 ^ n - X : E2[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ 2 ^ n - X : E2[X]).natDegree := card_roots' _
    _ = 2 ^ n := natDegree_X_pow_sub_X h1

/-- The elements of `K` are fixed by the 64th Frobenius power. -/
theorem algebraMap_K_pow (a : K) : (algebraMap K E2 a) ^ 2 ^ 64 = algebraMap K E2 a := by
  rw [← map_pow, ← card_K, FiniteField.pow_card]

theorem algebraMap_K_im (a : K) : (algebraMap K E2 a).im = 0 := rfl

theorem eq_algebraMap_of_im {x : E2} (h : x.im = 0) : x = algebraMap K E2 x.re :=
  QuadraticAlgebra.ext rfl h

/-- **`fix 64` is `K`**: `x^(2^64) = x ↔ x.im = 0` (counting: `K` has `2^64` elements). -/
theorem pow64_iff {x : E2} : x ^ 2 ^ 64 = x ↔ x.im = 0 := by
  classical
  refine ⟨fun hx ↦ ?_, fun h ↦ by rw [eq_algebraMap_of_im h]; exact algebraMap_K_pow _⟩
  have hsub : univ.image (algebraMap K E2) ⊆ univ.filter fun x : E2 ↦ x ^ 2 ^ 64 = x :=
    fun y hy ↦ by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hy
      exact mem_filter.2 ⟨mem_univ _, algebraMap_K_pow a⟩
  have hcard : (univ.image (algebraMap K E2)).card = 2 ^ 64 := by
    rw [card_image_of_injective _ (algebraMap K E2).injective, card_univ, card_K]
  have heq := eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_fix_le (by norm_num))
  have hmem : x ∈ univ.image (algebraMap K E2) := heq ▸ mem_filter.2 ⟨mem_univ _, hx⟩
  obtain ⟨a, -, rfl⟩ := mem_image.1 hmem
  rfl

/-! ## The domain lies in `GF(2^32)` -/

/-- `x ↦ x^(2^32)` on machine words is the identity on the first 32 basis images. -/
private theorem frobN_coordinates :
    ∀ i : Fin 32, Lvm.FK.frobN 32 (Lvm6.Subfield32.coordinates[i.val]!) =
      Lvm6.Subfield32.coordinates[i.val]! := by
  decide +kernel

private theorem coordinates_lt : ∀ i : Fin 32, Lvm6.Subfield32.coordinates[i.val]! < 2 ^ 64 := by
  decide +kernel

private theorem ofBits_pow32 {c : ℕ} (hc : c < 2 ^ 64) (h : Lvm.FK.frobN 32 c = c) :
    K.ofBits c ^ 2 ^ 32 = K.ofBits c := by
  have e : K.ofBits c = Lvm.FK.toBF64 ⟨c.toUInt64⟩ := rfl
  have hv : (⟨c.toUInt64⟩ : Lvm.FK).val.toNat = c := by
    show c.toUInt64.toNat = c
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc]
  have hf : Lvm.FK.frob 32 ⟨c.toUInt64⟩ = ⟨c.toUInt64⟩ := by
    rw [Lvm.FK.eq_iff_toNat, Lvm.FK.frob_toNat, hv, h]
  rw [e, ← Lvm.FK.toBF64_npow, ← Lvm.FK.frob_eq_pow, hf]

/-- The `x^(2^32)`-fixed elements of `K` are closed under `+`. -/
private theorem pow32_add {a b : K} (ha : a ^ 2 ^ 32 = a) (hb : b ^ 2 ^ 32 = b) :
    (a + b) ^ 2 ^ 32 = a + b := by
  rw [add_pow_char_pow, ha, hb]

/-- **Every point `v < 2^32` lies in `GF(2^32)`**: `point v ^ (2^32) = point v` in `K`. -/
theorem point_pow32 : ∀ {v : ℕ}, v < 2 ^ 32 → Lvm6.Subfield32.point v ^ 2 ^ 32 =
    Lvm6.Subfield32.point v := by
  suffices h : ∀ n ≤ 32, ∀ v < 2 ^ n, Lvm6.Subfield32.point v ^ 2 ^ 32 = Lvm6.Subfield32.point v from
    fun {v} hv ↦ h 32 le_rfl v hv
  intro n
  induction n with
  | zero =>
    intro _ v hv
    obtain rfl : v = 0 := by simpa using hv
    rw [Lvm6.Subfield32.point_zero, zero_pow (by positivity)]
  | succ n ih =>
    intro hn v hv
    by_cases hlt : v < 2 ^ n
    · exact ih (by omega) v hlt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have hu : u < 2 ^ n := by rw [pow_succ] at hv; omega
    rw [LeanVM.Protocol.Whir.two_pow_add_eq_xor hu, Lvm6.Subfield32.point_xor]
    refine pow32_add ?_ (ih (by omega) u hu)
    have hi : n < 32 := by omega
    have e : Lvm6.Subfield32.point (2 ^ n) =
        K.ofBits (Lvm6.Subfield32.coordinates[(⟨n, hi⟩ : Fin 32).val]!) := by
      rw [Lvm6.Subfield32.point, Lvm6.Subfield32.coordinates_exact ⟨n, by omega⟩]
    rw [e]
    exact ofBits_pow32 (coordinates_lt ⟨n, hi⟩) (frobN_coordinates ⟨n, hi⟩)

/-! ## `B32 = GF(2^32)` -/

/-- **`B = GF(2^32)`** inside `E2`: the fixed field of `x ↦ x^(2^32)`. -/
def B32 : Subfield E2 := fix 32

theorem mem_B32 {x : E2} : x ∈ B32 ↔ x ^ 2 ^ 32 = x := mem_fix

/-- **Domain inclusion**: the leader's point `K(point v)` lies in `B32` for `v < 2^32`. -/
theorem point_mem_B32 {v : ℕ} (hv : v < 2 ^ 32) :
    algebraMap K E2 (Lvm6.Subfield32.point v) ∈ B32 := by
  rw [mem_B32, ← map_pow, point_pow32 hv]

theorem pow64_of_mem_B32 {x : E2} (hx : x ∈ B32) : x ^ 2 ^ 64 = x := by
  rw [mem_B32] at hx
  rw [show 64 = 32 + 32 from rfl, pow_two_pow_add, hx, hx]

/-- `B32 ⊆ K`: elements of `B32` have zero `ω`-part. -/
theorem im_of_mem_B32 {x : E2} (hx : x ∈ B32) : x.im = 0 := pow64_iff.1 (pow64_of_mem_B32 hx)

noncomputable instance : Fintype B32 := Fintype.ofFinite _

/-- The positions `v < 2^h` (`h ≤ 32`) as points of `B32`. -/
noncomputable def domB (h : ℕ) (hh : h ≤ 32) : Fin (2 ^ h) ↪ B32 where
  toFun p := ⟨algebraMap K E2 (Lvm6.Subfield32.point p),
    point_mem_B32 (lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh))⟩
  inj' p q hpq := by
    have hb : ∀ r : Fin (2 ^ h), (r : ℕ) < 2 ^ 64 := fun r ↦
      lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Fin.ext (Lvm6.Subfield32.point_injOn (hb p) (hb q)
      ((algebraMap K E2).injective (congrArg Subtype.val hpq)))

@[simp] theorem domB_coe (h : ℕ) (hh : h ≤ 32) (p : Fin (2 ^ h)) :
    ((domB h hh p : B32) : E2) = algebraMap K E2 (Lvm6.Subfield32.point p) := rfl

/-- **The leader's positions factor through `B32`**: `domE h p = ↑(domB h p)`. -/
theorem domE_eq_domB (h : ℕ) (hh : h ≤ 32) (p : Fin (2 ^ h)) :
    Lvm6.Subfield32.Deployed.domE h (by omega) p = algebraMap B32 E2 (domB h hh p) := rfl

/-- **Distinctness of the symbol points**: `p ↦ domB h p` is injective (deployed `h = 22`). -/
theorem domB_injective (h : ℕ) (hh : h ≤ 32) : Function.Injective (domB h hh) :=
  (domB h hh).injective

/-- The L2 domain as a `Finset B32` (`Dom` in the PQ statements). -/
noncomputable def DomB (h : ℕ) (hh : h ≤ 32) : Finset B32 := univ.map (domB h hh)

theorem card_DomB (h : ℕ) (hh : h ≤ 32) : (DomB h hh).card = 2 ^ h := by
  simp [DomB]

/-- `Fin (2^h) ≃ DomB h` (for PQ statements over `Dom : Finset B`). -/
noncomputable def domBEquiv (h : ℕ) (hh : h ≤ 32) : Fin (2 ^ h) ≃ DomB h hh :=
  Equiv.ofBijective (fun p ↦ ⟨domB h hh p, mem_map_of_mem _ (mem_univ p)⟩)
    ⟨fun p q hpq ↦ domB_injective h hh (congrArg Subtype.val hpq), fun ⟨y, hy⟩ ↦ by
      obtain ⟨p, -, rfl⟩ := mem_map.1 hy
      exact ⟨p, rfl⟩⟩

@[simp] theorem domBEquiv_apply (h : ℕ) (hh : h ≤ 32) (p : Fin (2 ^ h)) :
    ((domBEquiv h hh p : DomB h hh) : B32) = domB h hh p := rfl

/-- **`|B32| = 2^32`**: at most `2^32` roots of `X^(2^32) − X`, at least the `2^32` points. -/
theorem card_B32 : Fintype.card B32 = 2 ^ 32 := by
  classical
  apply le_antisymm
  · have : Fintype.card B32 = (univ.filter fun x : E2 ↦ x ^ 2 ^ 32 = x).card := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ mem_B32)
    rw [this]
    exact card_fix_le (by norm_num)
  · simpa using Fintype.card_le_of_injective _ (domB_injective 32 le_rfl)

/-- **`finrank B32 E2 = 4`** (`c = 4`): `2^128 = (2^32)^c`. -/
theorem finrank_B32 : finrank B32 E2 = 4 := by
  have h := Module.card_eq_pow_finrank (K := B32) (V := E2)
  rw [card_E2, card_B32, ← pow_mul] at h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

/-- A `B32`-basis of `E2` with four elements. -/
noncomputable def basisB32 : Basis (Fin 4) B32 E2 := Module.finBasisOfFinrankEq B32 E2 finrank_B32

/-! ## Generators over `B32` -/

/-- `ω`, the generator of `E2 = K[ω]`, `ω² = 1 + xω`. -/
def omega : E2 := QuadraticAlgebra.omega

theorem omega_im : omega.im = 1 := rfl

/-- `x = re + im·ω`. -/
theorem eq_re_add_im (x : E2) : x = algebraMap K E2 x.re + algebraMap K E2 x.im * omega := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [omega]

/-- `fix 64` as an intermediate field over `B32` (`B32 ⊆ fix 64`). -/
def fix64B : IntermediateField B32 E2 :=
  (fix 64).toIntermediateField fun x ↦ mem_fix.2 (pow64_of_mem_B32 x.2)

/-- **The generators over `B32`**: `adjoin B32 {ξ} = ⊤ ↔ ξ ∉ K`. -/
theorem isGen_B32_iff (ξ : E2) : IntermediateField.adjoin B32 {ξ} = ⊤ ↔ ξ.im ≠ 0 := by
  classical
  constructor
  · intro h hξ
    have hle : IntermediateField.adjoin B32 {ξ} ≤ fix64B :=
      IntermediateField.adjoin_simple_le_iff.2 (mem_fix.2 (pow64_iff.2 hξ))
    have hω : omega ∈ fix64B := hle (h ▸ IntermediateField.mem_top)
    have := pow64_iff.1 (mem_fix.1 hω)
    rw [omega_im] at this
    exact one_ne_zero this
  · intro hξ
    by_contra hne
    set L := IntermediateField.adjoin B32 {ξ}
    have hξL : ξ ∈ L := IntermediateField.mem_adjoin_simple_self B32 ξ
    have hcardL := Module.card_eq_pow_finrank (K := B32) (V := L)
    rw [card_B32, ← pow_mul] at hcardL
    set f := finrank B32 L
    -- `2^32 ≤ |L| < 2^128`
    have hlo : 2 ^ 32 ≤ Fintype.card L := by
      rw [← card_B32]
      exact Fintype.card_le_of_injective (algebraMap B32 L) (algebraMap B32 L).injective
    have hhi : Fintype.card L < 2 ^ 128 := by
      obtain ⟨z, hz⟩ : ∃ z, z ∉ L := by
        by_contra hall
        push Not at hall
        exact hne (eq_top_iff.2 fun z _ ↦ hall z)
      rw [← card_E2]
      exact Fintype.card_subtype_lt hz
    rw [hcardL] at hlo hhi
    have h1 : 1 ≤ f := by
      by_contra h0
      have : f = 0 := by omega
      rw [this] at hlo
      norm_num at hlo
    have h3 : f ≤ 3 := by
      by_contra h4
      have : 2 ^ 128 ≤ 2 ^ (32 * f) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow : ξ ^ 2 ^ (32 * f) = ξ := by
      have := FiniteField.pow_card (⟨ξ, hξL⟩ : L)
      rw [hcardL] at this
      exact congrArg Subtype.val this
    have h128 : ξ ^ 2 ^ 128 = ξ := by rw [← card_E2]; exact FiniteField.pow_card ξ
    have h64 : ξ ^ 2 ^ 64 = ξ := by
      interval_cases f
      · rw [show 64 = 32 + 32 from rfl, pow_two_pow_add, hpow, hpow]
      · exact hpow
      · have e : ξ ^ 2 ^ 32 = ξ := by
          calc ξ ^ 2 ^ 32 = (ξ ^ 2 ^ 96) ^ 2 ^ 32 := by rw [show 96 = 32 * 3 from rfl, hpow]
            _ = ξ ^ 2 ^ 128 := by rw [← pow_two_pow_add]
            _ = ξ := h128
        rw [show 64 = 32 + 32 from rfl, pow_two_pow_add, e, e]
    exact hξ (pow64_iff.1 h64)

/-- **A generator**: `B32(ω) = E2`. -/
theorem isGen_B32_omega : IntermediateField.adjoin B32 {omega} = ⊤ :=
  (isGen_B32_iff omega).2 (by rw [omega_im]; exact one_ne_zero)

theorem card_im_zero : (univ.filter fun x : E2 ↦ x.im = 0).card = 2 ^ 64 := by
  classical
  have : univ.filter (fun x : E2 ↦ x.im = 0) = univ.image (algebraMap K E2) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h ↦ ⟨x.re, (eq_algebraMap_of_im h).symm⟩, fun ⟨a, ha⟩ ↦ ha ▸ algebraMap_K_im a⟩
  rw [this, card_image_of_injective _ (algebraMap K E2).injective, card_univ, card_K]

open Classical in
/-- **The number of generators** over `B32`: `2^128 − 2^64`. -/
theorem card_gens_B32 :
    (univ.filter fun ξ : E2 ↦ IntermediateField.adjoin B32 {ξ} = ⊤).card = 2 ^ 128 - 2 ^ 64 := by
  classical
  have e : univ.filter (fun ξ : E2 ↦ IntermediateField.adjoin B32 {ξ} = ⊤) =
      univ.filter fun ξ : E2 ↦ ¬ ξ.im = 0 := filter_congr fun ξ _ ↦ isGen_B32_iff ξ
  rw [e, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, card_E2, card_im_zero]

/-! ## The leaf-to-row transform (Prop. E), generic over a tower `B ⊆ F` -/

section Reread

variable {B F : Type*} [Field B] [Field F] [Algebra B F] {ι : Type*} (b : Basis ι B F)

/-- Coordinate `t` of every coefficient of `g` in the basis `b`: `Σ_i b.repr (g_i) t · X^i`. -/
noncomputable def coordPoly (g : F[X]) (t : ι) : B[X] :=
  ∑ i ∈ range (g.natDegree + 1), monomial i (b.repr (g.coeff i) t)

theorem coeff_coordPoly (g : F[X]) (t : ι) (i : ℕ) :
    (coordPoly b g t).coeff i = b.repr (g.coeff i) t := by
  rw [coordPoly, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, Finsupp.zero_apply]

theorem natDegree_coordPoly_le (g : F[X]) (t : ι) : (coordPoly b g t).natDegree ≤ g.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ by
    rw [coeff_coordPoly, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero,
      Finsupp.zero_apply]

/-- **Evaluation commutes with the coordinates at points of `B`.** -/
theorem eval_coordPoly (g : F[X]) (t : ι) (c : B) :
    (coordPoly b g t).eval c = b.repr (g.eval (algebraMap B F c)) t := by
  have hd := natDegree_coordPoly_le b g t
  rw [eval_eq_sum_range' (n := g.natDegree + 1) (by omega),
    eval_eq_sum_range' (n := g.natDegree + 1) (by omega), map_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_coordPoly, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- **Reconstruction**: `g = Σ_t b_t · coordPoly b g t`. -/
theorem sum_coordPoly [Fintype ι] (g : F[X]) :
    ∑ t, C (b t) * (coordPoly b g t).map (algebraMap B F) = g := by
  ext i
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_map, coeff_coordPoly]
  conv_rhs => rw [← b.sum_repr (g.coeff i)]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Algebra.smul_def, mul_comm]

variable {ρ : Type*}

/-- The `B`-tuple of an `F`-tuple: lane `r`, coordinate `t`. -/
noncomputable def coordTuple (T : ρ → F[X]) : ρ × ι → B[X] := fun rt ↦ coordPoly b (T rt.1) rt.2

/-- **The re-read word**: entry `(r, t)` of column `j` is coordinate `t` of lane `r` of leaf `j`. -/
noncomputable def rereadW {n : Type*} (Q : ρ → n → F) : ρ × ι → n → B :=
  fun rt j ↦ b.repr (Q rt.1 j) rt.2

/-- **The lift back**: a `B`-tuple `V` as the `F`-tuple `r ↦ Σ_t b_t · V_(r,t)`. -/
noncomputable def liftT [Fintype ι] (V : ρ × ι → B[X]) : ρ → F[X] :=
  fun r ↦ ∑ t, C (b t) * (V (r, t)).map (algebraMap B F)

theorem coordTuple_liftT [Fintype ι] (V : ρ × ι → B[X]) : coordTuple b (liftT b V) = V := by
  funext rt
  ext i
  rw [coordTuple, coeff_coordPoly, liftT, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_map]
  have e : ∑ t, b t * algebraMap B F ((V (rt.1, t)).coeff i) =
      b.equivFun.symm fun t ↦ (V (rt.1, t)).coeff i := by
    rw [Basis.equivFun_symm_apply]
    exact sum_congr rfl fun t _ ↦ by rw [Algebra.smul_def, mul_comm]
  rw [e, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem liftT_coordTuple [Fintype ι] (T : ρ → F[X]) : liftT b (coordTuple b T) = T :=
  funext fun r ↦ sum_coordPoly b (T r)

theorem degLE_liftT [Fintype ι] {d : ℕ} {V : ρ × ι → B[X]} (h : DegLE d V) :
    DegLE d (liftT (ρ := ρ) b V) := fun r ↦
  natDegree_sum_le_of_forall_le _ _ fun t _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans (h (r, t)))

/-- The positions-first word (PQ's `U : ι → W → B`). -/
noncomputable def rereadU {n : Type*} (Q : ρ → n → F) : n → ρ × ι → B := fun j rt ↦ rereadW b Q rt j

theorem degLE_coordTuple {d : ℕ} {T : ρ → F[X]} (h : DegLE d T) : DegLE d (coordTuple b T) :=
  fun rt ↦ (natDegree_coordPoly_le b _ _).trans (h rt.1)

theorem coordTuple_injective [Fintype ι] : Function.Injective (coordTuple (ρ := ρ) b) :=
  fun T T' h ↦ funext fun r ↦ by
    rw [← sum_coordPoly b (T r), ← sum_coordPoly b (T' r)]
    exact sum_congr rfl fun t _ ↦ by rw [show coordPoly b (T r) t = coordPoly b (T' r) t from
      congrFun h (r, t)]

/-- **A leaf is recovered from its `B`-row**: `Q r j = Σ_t (rereadW b Q (r, t) j) • b t`. -/
theorem leaf_eq_sum [Fintype ι] {n : Type*} (Q : ρ → n → F) (r : ρ) (j : n) :
    Q r j = ∑ t, rereadW b Q (r, t) j • b t :=
  (b.sum_repr (Q r j)).symm

/-- Two leaves are equal iff their `B`-rows are. -/
theorem rereadW_col_eq_iff {n : Type*} (Q Q' : ρ → n → F) (j : n) :
    (∀ rt, rereadW b Q rt j = rereadW b Q' rt j) ↔ ∀ r, Q r j = Q' r j := by
  constructor
  · intro h r
    exact b.repr.injective (Finsupp.ext fun t ↦ h (r, t))
  · intro h rt
    simp only [rereadW, h rt.1]

/-- **Prop. E**: on a domain inside `B`, the honest leaf `(T_r(x_j))_r` re-reads as the
`B`-tuple `(coordPoly b T_r t (x_j))_{r,t}`. -/
theorem rereadW_codeword {n : Type*} (domB : n → B) (T : ρ → F[X]) (rt : ρ × ι) (j : n) :
    rereadW b (fun r j ↦ (T r).eval (algebraMap B F (domB j))) rt j =
      (coordTuple b T rt).eval (domB j) :=
  (eval_coordPoly b _ _ _).symm

/-- **Prop. E, agreement form**: the agreement set of an `F`-tuple with an `F`-word on a domain
inside `B` is the agreement set of its coordinate tuple with the re-read `B`-word. -/
theorem agree_reread [Fintype ρ] [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]
    (domF : n ↪ F) (domB : n ↪ B) (hdom : ∀ j, domF j = algebraMap B F (domB j))
    (T : ρ → F[X]) (Q : ρ → n → F) :
    agree domF T Q = agree domB (coordTuple b T) (rereadW b Q) := by
  ext j
  rw [mem_agree, mem_agree]
  have e : ∀ rt : ρ × ι, (coordTuple b T rt).eval (domB j) =
      rereadW b (fun r j ↦ (T r).eval (domF j)) rt j := fun rt ↦ by
    rw [rereadW, coordTuple, eval_coordPoly, hdom]
  simp only [e]
  exact (rereadW_col_eq_iff b (fun r j ↦ (T r).eval (domF j)) Q j).symm

end Reread

/-! ## Deployed instance: L2 over `B32` -/

/-- **Prop. E at the leader's L2** (`h ≤ 32`; deployed `h = 22`, 16 lanes, `ρ = Fin 4 → Bool`). -/
theorem agree_reread_L2 {m : ℕ} (h : ℕ) (hh : h ≤ 32) (b : Basis (Fin 4) B32 E2)
    (T : Lvm6.Whir.Tup E2 m) (Q : Lvm6.Whir.Wd E2 (2 ^ h) m) :
    agree (Lvm6.Subfield32.Deployed.domE h (by omega)) T Q =
      agree (domB h hh) (coordTuple b T) (rereadW b Q) :=
  agree_reread b _ _ (domE_eq_domB h hh) T Q

/-! ## Fallback: `B = K = GF(2^64)`, `c = 2` -/

/-- `finrank K E2 = 2`. -/
theorem finrank_K_E2 : finrank K E2 = 2 := by
  have h := Module.card_eq_pow_finrank (K := K) (V := E2)
  rw [card_E2, card_K, ← pow_mul] at h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

/-- **Generators over `K`**: `adjoin K {ξ} = ⊤ ↔ ξ.im ≠ 0`. -/
theorem isGen_K_iff (ξ : E2) : IntermediateField.adjoin K {ξ} = ⊤ ↔ ξ.im ≠ 0 := by
  constructor
  · intro h hξ
    have hle : IntermediateField.adjoin K {ξ} ≤ ⊥ := by
      rw [IntermediateField.adjoin_simple_le_iff, eq_algebraMap_of_im hξ]
      exact IntermediateField.algebraMap_mem _ _
    have hω : omega ∈ (⊥ : IntermediateField K E2) := hle (h ▸ IntermediateField.mem_top)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hω
    have := congrArg QuadraticAlgebra.im ha
    rw [algebraMap_K_im, omega_im] at this
    exact zero_ne_one this
  · intro hξ
    have hξL : ξ ∈ IntermediateField.adjoin K {ξ} := IntermediateField.mem_adjoin_simple_self K ξ
    set L := IntermediateField.adjoin K {ξ}
    have hω : omega ∈ L := by
      have e : omega = (algebraMap K E2 ξ.im)⁻¹ * (ξ - algebraMap K E2 ξ.re) := by
        have hne : algebraMap K E2 ξ.im ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (algebraMap K E2).injective]; exact hξ
        rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hne, sub_eq_iff_eq_add']
        exact eq_re_add_im ξ
      rw [e]
      exact L.mul_mem (L.inv_mem (L.algebraMap_mem _)) (L.sub_mem hξL (L.algebraMap_mem _))
    refine eq_top_iff.2 fun z _ ↦ ?_
    rw [eq_re_add_im z]
    exact L.add_mem (L.algebraMap_mem _) (L.mul_mem (L.algebraMap_mem _) hω)

theorem isGen_K_omega : IntermediateField.adjoin K {omega} = ⊤ :=
  (isGen_K_iff omega).2 (by rw [omega_im]; exact one_ne_zero)

open Classical in
/-- The number of generators over `K`: `2^128 − 2^64`. -/
theorem card_gens_K :
    (univ.filter fun ξ : E2 ↦ IntermediateField.adjoin K {ξ} = ⊤).card = 2 ^ 128 - 2 ^ 64 := by
  have e : univ.filter (fun ξ : E2 ↦ IntermediateField.adjoin K {ξ} = ⊤) =
      univ.filter fun ξ : E2 ↦ ¬ ξ.im = 0 := filter_congr fun ξ _ ↦ isGen_K_iff ξ
  rw [e, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, card_E2, card_im_zero]

/-- The fallback domain: positions `p < 2^h` as points of `K` (`h ≤ 64`). -/
noncomputable def domK (h : ℕ) (hh : h ≤ 64) : Fin (2 ^ h) ↪ K where
  toFun p := Lvm6.Subfield32.point p
  inj' p q hpq := by
    have hb : ∀ r : Fin (2 ^ h), (r : ℕ) < 2 ^ 64 := fun r ↦
      lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (Lvm6.Subfield32.point_injOn (hb p) (hb q) hpq)

theorem domE_eq_domK (h : ℕ) (hh : h ≤ 64) (p : Fin (2 ^ h)) :
    Lvm6.Subfield32.Deployed.domE h hh p = algebraMap K E2 (domK h hh p) := rfl

theorem agree_reread_L2K {m : ℕ} (h : ℕ) (hh : h ≤ 64) (b : Basis (Fin 2) K E2)
    (T : Lvm6.Whir.Tup E2 m) (Q : Lvm6.Whir.Wd E2 (2 ^ h) m) :
    agree (Lvm6.Subfield32.Deployed.domE h hh) T Q =
      agree (domK h hh) (coordTuple b T) (rereadW b Q) :=
  agree_reread b _ _ (domE_eq_domK h hh) T Q

end Lvm6.PQFields

end

-- ===== module PQInterface =====
section

/-!
# H-PQ2 interface: a named-array last level for the S leader (statements only)

Interface for the parallel provers of the H-PQ2 build (CN-SHIP, `campaign/cn-ship/PLAN.md`), against the
final S leader (`submissions/final/lean/` of the leader's entry). It replaces the leader's last level `finB`
(`FinOKS`/`FinOKSMchg`, `Subfield32Ladder.lean`), the level-1 → level-2 transition of `midB1` (`MidOKS`'s
`hgap`, `heO`/`heOT`, the list-weighted `heQ`/`heQT`, `glued2`, `den_wGlue`, `hglue`, `tailP2`, `TailFacts2`,
`card_qryBad2_le`), and level 2's descent (`fin_step`, `FinIn`, `RunFinS`, `descD`/`GoodL`), by:

* **N3** the level-2 record `FinPQ` (inner protocol + projection + response + queries), the level-1 record
  `MidLvPQ` (sample and answer in its tail), the ladder `LadPQ` with the constructor `LadPQ.last2` for the last
  two levels, the programs `tailPQ`, `termPQ`, `finPQP`, `ladPQP`, the hypotheses `FinOKPQ`, `LadOKPQ`, the
  extractor facts `FinSemPQ`, `OpenSemPQ`, and the specs `FinASpecPQ`, `FinASpecUPQ`, `LadASpecPQ`,
  `LadASpecUPQ`. Everything is generic over a **named array** `NamedIface` (the map `nm` from the level-2 word,
  a sample and an answer to the named fraction) and its success events `GammaGood`, `SmpGood`, `SmpCount`.
  H-PQ2 instantiates it with crypto-notes Thm 1G + Thm 4 + Lemma 6 (short samples in `E2 ⊃ B32`); split PM with
  RS-PM Thm 1 and the second polynomial (`post` = `mod σ^16`).
* **N0** the 1 → 2 composition, list-free (`ℓ' = 1`): `CardQryBadPQ`, `CardTBadPQ`, `TailASpecPQ`,
  `TailASpecUPQ`; escape `eQry2T L TQ 1 A = thrP TQ·((t + 2)/q + ((A − 1)/n)^t)`.
* **N4** `MidOKPQ` (the list-free `MidOKS` for level 1, MCHG fields included), `glued0`, `gluedCSum0`, the
  level-1 extractor step `MidStepPQ`.
* **N5** the level-2 extractor: `X2Step` (the machine step: crypto-notes Thm 2's extractor, a nonzero element of
  the kernel `𝒩(S)` on `Θ` agreeing columns, made monic and read), `FinSemRead`, the fuel `X2Fuel`.
* **The crossing from crypto-notes** (P1's port, `import Statements`): the deployed hypothesis is `Names` itself
  (`NamesAll`, from `row_unpacked` by `namesAll_of_row`, proved), carried to the ladder's counts by `NamesBridge`.
* The composition into the leader's top-level theorem: the seams `SeamDoom`, `SeamGood` (with leader controls
  `seamDoom_leader`, `seamGood_leader`), `ChainPQ`, and `ComposeLast2`, `ComposeDoom`, `ComposeGood`, which say
  that the level specs give the seams for `whirPQ` (statements; the proofs are `ladASpecS`'s mid case,
  `openASpecLS`'s and `openGoodA_B`'s with `ladPQP` for `ladPS`).

Field facts from CN-N1 (`PQFields.lean`, proved): `B32 ⊂ E2` (`card_B32 = 2^32`, `finrank_B32 = 4`), `domB`,
`domE_eq_domB`, `coordTuple`/`rereadW`/`liftT`, `agree_reread_L2`. The deployed named array is stated on the
`E2` side, at the leader's points `Deployed.domE 22`; crypto-notes' theorems are on the `B32` side, at `domB 22`.
`BridgePin` states the crossing (B-linear only; every `E2`-linear step stays on the `E2` side).

Every unproved fact is an explicit `def … : Prop`; nothing here is a `sorry` or an axiom. The level-2 escapes:
sample `eSmpT Ts ks N₁`, projection `eSmpT Tγ kg Nγ`, queries `eTermθ Tq t n Θ x`; the inner protocol's are inside
`InnerASpec` (each group `≤ εmax`); at the deployed ladder `εmax = εIB_enn = 2023·2^-139`.

Sources: CN-B `results/R1-*.md`, `R1-v2-box.md`, `R1-lean-plan.md`, `exp/critic-R1/VERDICT.md`; CN-A
`results/R1-*.md` §3-4, `R2-*.md`, `lean/PinnedLevel.lean` (`Pinned`, `readT` bodies copied),
`critic/AffineFold.lean`; crypto-notes `notes/000012-pq-zcash/notes/short-proofs/projected-quotient-testing.md`
(commit a9d52cd5) §1 (Thm 1 with `s`), §4 (Thm 2, Lemma "earlier oracles, later rounds", block fold readings),
§5 (Thm 1G).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal

/-! ## Part I. Field-generic mathematics -/

section Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Pins and readings (CN-A `PinnedLevel.lean`, same bodies) -/

/-- **A pin** of the word `Q` on the column set `S`: a monic `D` with `D(x)·Q u x = P u (x)` on `S`, every lane.
The rows are the fractions `P/D` on `S` (crypto-notes Thm 1: the named `P/D` "equals `U` on `A − r` points"). -/
def Pinned {n m : ℕ} (dom : Fin n ↪ F) (Q : Wd F n m) (S : Finset (Fin n)) (D : F[X]) (P : Tup F m) : Prop :=
  D.Monic ∧ ∀ x ∈ S, ∀ u, D.eval (dom x) * Q u x = (P u).eval (dom x)

/-- **The polynomial-part reading** `P u /ₘ D` of a pin (CN-A's `readT`). -/
noncomputable def readT {m : ℕ} (D : F[X]) (P : Tup F m) : Tup F m := fun u ↦ P u /ₘ D

/-- **The norm bound** `max(deg D, deg P − d) ≤ r₀` of a fraction at row degree `d` (crypto-notes `nrm d φ ≤ r₀`). -/
def PinBounds {m : ℕ} (d r₀ : ℕ) (D : F[X]) (P : Tup F m) : Prop :=
  D.natDegree ≤ r₀ ∧ ∀ u, (P u).natDegree ≤ d + r₀

/-- `D(x)·Q_u(x) = P_u(x)` on every lane at column `x` (crypto-notes `Fits`). -/
def FitsAt {n m : ℕ} (dom : Fin n ↪ F) (Q : Wd F n m) (D : F[X]) (P : Tup F m) (x : Fin n) : Prop :=
  ∀ u, D.eval (dom x) * Q u x = (P u).eval (dom x)

/-- A multiple `f·(D, P)` of a fraction (crypto-notes `f • φ` in `B[X]^(1+w)`). -/
def IsMul {m : ℕ} (χ : F[X] × Tup F m) (D : F[X]) (P : Tup F m) : Prop :=
  ∃ f : F[X], χ = (f * D, fun u ↦ f * P u)

/-- The columns where a polynomial `R` agrees with a word `q`. -/
def agreeSet {n : ℕ} (dom : Fin n ↪ F) (R : F[X]) (q : Fin n → F) : Finset (Fin n) :=
  univ.filter fun x ↦ R.eval (dom x) = q x

/-! ### The named array -/

/-- **A named array** at a last level (`n` columns, `m` lane variables, a sample of `ks + 1` field values, an
inner-protocol output `β`): the generic interface that H-PQ2 (crypto-notes Thm 1G, `ProjQuotientTest.Names`) and
split PM (RS-PM Thm 1) instantiate. `nm g s v` is the fraction the answer names (fixed before every later
challenge); its reading is `post (readT D P)`; `ker … S` is the extractor's kernel `𝒩(S)`. -/
structure NamedIface (F : Type) [Field F] [Fintype F] [DecidableEq F] (n m ks : ℕ) (β : Type) where
  /-- The evaluation domain (deployed: the leader's `Deployed.domE 22`, points of `B32`). -/
  dom : Fin n ↪ F
  /-- Row degree bound (crypto-notes `d`; deployed `255`: L2 commits only `lowMsgF`, whereas the leader's lanes
  have degree `≤ 259` with the high part), norm bound `r₀` (deployed 3), miss bound `m` (crypto-notes `m = r`,
  deployed 209), query threshold `Θ` (crypto-notes `A`, deployed 512), degree of a reading (`d + r₀`). -/
  dc : ℕ
  r₀ : ℕ
  ms : ℕ
  Θ : ℕ
  d : ℕ
  /-- The answer's length, the projection's last index, the response's length. -/
  na : ℕ
  kg : ℕ
  nr : ℕ
  /-- The map after the polynomial part (H-PQ2: crypto-notes' polynomial-part reading `trunc_H ∘ (P /ₘ D)`,
  i.e. the low part in the novel basis; `id` is also admissible since `φ` factors through `key`. The fixed-modulus
  reading is not of this form). -/
  post : Tup F m → Tup F m
  /-- A reading of a fraction within the norm bound has degree at most `d`. -/
  rd_deg : ∀ D P, PinBounds dc r₀ D P → DegLE d (post (readT D P))
  /-- The samples the verifier accepts; a refused sample counts as grinding (the verifier rejects and the prover
  redraws). Deployed (main's decision, the **one-set** law): every `ξ_t` is a generator of `E2` over `B32`, i.e.
  `ξ_t.im ≠ 0` (N1's `isGen_B32_iff`), and `NamesBridge`'s `coin` maps the accepted raw draws onto `𝒮.Coins`
  with uniform fibres, all `𝒮.A l = K°`. Its row is `row_one_set` at `ℓ = 116` packed (`ks + 1 = 2ℓ`). The
  classes law of `namesAll_of_row` (`𝒮.Classes`, "the encoded `ξ_l` lies in `𝒮.A l`") is not shipped: its
  classes come from a noncomputable injection, which the verifier cannot sample. -/
  smpOK : (Fin (ks + 1) → F) → Bool
  /-- The inner outputs whose final claim is admissible (crypto-notes: a final claim of gap `c'`). -/
  adm : β → Prop
  /-- The fraction named by a word, a sample and an answer (`none`: no name). -/
  nm : Wd F n m → (Fin (ks + 1) → F) → List F → Option (F[X] × Tup F m)
  /-- A named fraction has a monic denominator and is within the norm bound (crypto-notes `Cand`; `IsFrac`'s
  coprimality is not asked: it need not survive the lift to `E2`, and `readT` does not need it). -/
  nm_bd : ∀ g s v D P, nm g s v = some (D, P) → D.Monic ∧ PinBounds dc r₀ D P
  /-- The inner protocol's final claim on a fraction (`∂'φ = 0`: `Σ ψ'_i P_i = D·v'` in `ℛ'`). -/
  ClF : β → F[X] → Tup F m → Prop
  /-- The projected quotient word: the value at column `x` that the response must match (Lemma 5 form). -/
  qw : Wd F n m → (Fin (ks + 1) → F) → List F → β → (Fin (kg + 1) → F) → Fin n → F
  /-- The extractor's kernel `𝒩(S)` on a set of columns (crypto-notes `NS`, lifted to `E2` lanes). -/
  ker : Wd F n m → (Fin (ks + 1) → F) → List F → β → (Fin (kg + 1) → F) → Finset (Fin n) →
    Set (F[X] × Tup F m)
  /-- The response the verifier reads (format-enforced: coefficients in `B`, degree `< d`). -/
  Resp : List F → F[X]
  /-- The bounds on the number of bad samples and bad projections. -/
  N₁ : ℝ≥0∞
  Nγ : ℝ≥0∞

variable {n m ks : ℕ} {β : Type}

/-- The reading of a fraction. -/
noncomputable def NamedIface.rd (N : NamedIface F n m ks β) (D : F[X]) (P : Tup F m) : Tup F m :=
  N.post (readT D P)

open Classical in
/-- **A good projection** (crypto-notes `Found`, for a fixed sample, answer and final claim): whenever the response
agrees with the projected quotient word on a set `S` of `Θ` columns, the named fraction exists, fails to fit at
most `ms` columns of `S`, meets the final claim, and `𝒩(S)` is nonzero and consists of its multiples. -/
def GammaGood (N : NamedIface F n m ks β) (g : Wd F n m) (s : Fin (ks + 1) → F) (v : List F) (b : β)
    (γ : Fin (N.kg + 1) → F) : Prop :=
  ∀ rv (S : Finset (Fin n)), S ⊆ agreeSet N.dom (N.Resp rv) (N.qw g s v b γ) → S.card = N.Θ →
    ∃ D P, N.nm g s v = some (D, P) ∧ (S.filter fun x ↦ ¬ FitsAt N.dom g D P x).card ≤ N.ms ∧
      N.ClF b D P ∧ (∃ χ ∈ N.ker g s v b γ S, χ ≠ 0) ∧ ∀ χ ∈ N.ker g s v b γ S, IsMul χ D P

open Classical in
/-- **A good sample**: for every answer and every admissible final claim, at most `Nγ` projections fail
`GammaGood`. -/
def SmpGood (N : NamedIface F n m ks β) (g : Wd F n m) (s : Fin (ks + 1) → F) : Prop :=
  ∀ v b, N.adm b → ((univ.filter fun γ : Fin (N.kg + 1) → F ↦ ¬ GammaGood N g s v b γ).card : ℝ≥0∞) ≤ N.Nγ

open Classical in
/-- **The sample count** (the named-array theorem; H-PQ2: crypto-notes Thm 1G + Thm 4 + Lemma 6 with the
deployed law; split PM: RS-PM Thm 1): for every word, at most `N₁` accepted samples are not good. -/
def SmpCount (N : NamedIface F n m ks β) : Prop :=
  ∀ g : Wd F n m,
    ((univ.filter fun s : Fin (ks + 1) → F ↦ N.smpOK s = true ∧ ¬ SmpGood N g s).card : ℝ≥0∞) ≤ N.N₁

/-- **The level-2 doom**: the named fraction's reading violates the claim `W U = σ`. -/
def PinViol (N : NamedIface F n m ks β) (g : Wd F n m) (s : Fin (ks + 1) → F) (v : List F)
    (W : Tup F m →ₗ[F] F) (σ : F) : Prop :=
  ∀ D P, N.nm g s v = some (D, P) → W (N.rd D P) ≠ σ

/-- **A threshold group's escape** with `Nb` bad draws of `k + 1` values: `T/2^64 · Nb/|F|^(k+1)`. -/
noncomputable def eSmpT (F : Type) [Fintype F] (T k : ℕ) (Nb : ℝ≥0∞) : ℝ≥0∞ :=
  thrP T * (Nb / (Fintype.card F : ℝ≥0∞) ^ (k + 1))

/-- **The level-2 query escape** at `x` ambiguous positions: `T/2^64 · ((Θ − 1 + x)/n)^t` (`eFinTθ`'s form). -/
noncomputable def eTermθ (T t n Θ x : ℕ) : ℝ≥0∞ :=
  thrP T * (((Θ - 1 + x : ℕ) : ℝ≥0∞) / n) ^ t

/-! ### The list-free 1 → 2 transition (N0) -/

section Trans

variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-- **The next level's weight without OOD claims**: `W ∘ φ + Σ_k λ^(k+1) ev_{x_k} ∘ φ` (CN-A `glued0`). -/
noncomputable def glued0 (W : Tup F 0 →ₗ[F] F) (lam : F) (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) • (evx L.dom (ps k) ∘ₗ L.φ)

/-- **The next level's claim without OOD answers**: `σ + Σ_k λ^(k+1) c_k`. -/
def gluedC0 {t : ℕ} (σ lam : F) (c : Fin t → F) : F :=
  σ + ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * c k

/-- The claim with the committed scalar combination `cSum = Σ_k λ^(k+1) c_k`. -/
def gluedCSum0 (σ cSum : F) : F := σ + cSum

/-- **The query message's bad values for one tuple** `U` (fixed before the positions): the glued claim holds. -/
def QBadPQ (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F) (U : Tup F m')
    (v : Fin (L.kq + 1) → F) (lam : F) : Prop :=
  glued0 L W lam (L.pos v) U = gluedC0 σ lam (qVals L f hi (L.pos v))

open Classical in
/-- **N0, the list-free count** (CN-A §4(b) `card_qryBadPin_le`; `card_qryBad2_le` with the list `{U}`, no
`OodOK2`, no `hgap`): under the descent invariant at `(A, d)`, at most `|F|^(kq+1)·(t + 2) +
|F|·|F|^(kq+1)·((A − 1)/n)^t` draws (positions' challenges, `λ`) satisfy the glued claim of a fixed `U`,
`deg ≤ d'`. -/
def CardQryBadPQ (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ {n n' m' : ℕ} (L : TailIface F n n' m') (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F),
    (∀ hi, W (L.hp hi) = 0) → ∀ (σ : F) (A : ℕ) (hi : List F) (U : Tup F m'), DegLE L.d' U →
      TViol L.dom f W σ A L.d (fun _ ↦ True) →
      ((univ.filter fun u : Fin (L.kq + 2) → F ↦ QBadPQ L f W σ hi U (Fin.init u) (u (Fin.last _))).card :
          ℝ≥0∞) ≤
        (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((L.t + 2 : ℕ) : ℝ≥0∞) +
          Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)

/-- **The transition fact for one tuple** (`TailBackP2` with the list `{U}`): if the glued claim holds for `U`,
then `U`'s message meets the claim and its candidate agrees with `f` on at least `A` columns. -/
def TailBackPQ (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ) (hi : List F) (U : Tup F m')
    (ps : Fin L.t → Fin n) (lam cSum : F) : Prop :=
  glued0 L W lam ps U = gluedCSum0 σ cSum → W (L.φ U) = σ ∧ A ≤ (agree L.dom (L.cand hi U) f).card

open Classical in
/-- **N0's unconditional twin** (`card_tbad2_le` with the list `{U}`): the same count bounds the draws that
break `TailBackPQ` at the honest combination `cSum = Σ_k λ^(k+1) qVals_k`. -/
def CardTBadPQ (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ {n n' m' : ℕ} (L : TailIface F n n' m') (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ)
    (hi : List F) (U : Tup F m'),
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦ ¬ TailBackPQ L f W σ A hi U (L.pos (Fin.init u))
        (u (Fin.last _)) (∑ k : Fin L.t, (u (Fin.last _)) ^ ((k : ℕ) + 1) *
          qVals L f hi (L.pos (Fin.init u)) k)).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((L.t + 2 : ℕ) : ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)

end Trans

end Generic

/-! ## Part II. The ladder with a named last level -/

section Lad

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The level-1 tail's output**: high part, sample, answer, positions, `λ`, committed combination. -/
structure TailOutPQ (F : Type) (ks t n : ℕ) where
  hi : List F
  s : Fin (ks + 1) → F
  v : List F
  ps : Fin t → Fin n
  lam : F
  cSum : F

/-- **The level-1 tail program** (`tailP2` with the pair OOD group and `y, y'` replaced by the sample group
`grpT Ts ks`, refused unless `ok`, and the answer `readFs na`): high part; next commitment; bind; sample; answer; bind; queries and `λ`;
openings; `cSum`; the check `cSum = Σ_k λ^(k+1) vals_k`. -/
def tailPQ {n n' m' : ℕ} (L : TailIface F n n' m') (I : ChalIfaceT F) (ks na ht wd i Ts TQ : ℕ)
    (ok : (Fin (ks + 1) → F) → Bool) (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOutPQ F ks L.t n) :=
  readFs I.toChalIface L.nh >>= fun hi ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grpT Ts ks >>= fun sv ↦ VerifierProgram.require (ok (gv sv) = true) >>= fun _ ↦
  readFs I.toChalIface na >>= fun v ↦ I.sep >>= fun _ ↦
  (I.grpT TQ (L.kq + 1) >>= fun qv ↦
    queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦ pure (qv, rows)) >>= fun qr ↦
  readF I.toChalIface >>= fun cSum ↦
  VerifierProgram.require (cSum = ∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 1) * vals hi (qPos L qr.1) qr.2 k)
    >>= fun _ ↦ pure ⟨hi, gv sv, v, qPos L qr.1, qLam L qr.1, cSum⟩

variable (WI : WtIface F)

/-- **The named last level** (`n` columns, `ℓ` lane variables, a sample of `ks + 1`): the named array, the
inner protocol (12 virtual sumcheck rounds and the block fold, CN-B), the projection, response and queries. -/
structure FinPQ (n ℓ ks : ℕ) where
  /-- The inner protocol's output type and the named array. -/
  β : Type
  N : NamedIface F n (0 + ℓ) ks β
  /-- The thresholds: projection, queries. -/
  Tγ : ℕ
  Tq : ℕ
  /-- The commitment index. -/
  i : ℕ
  /-- The inner protocol, from the weight, claim, sample and answer. -/
  inner : WI.Wt (0 + ℓ) → F → (Fin (ks + 1) → F) → List F → VerifierProgram β
  /-- The query group: last index, number of positions, the position map. -/
  kq : ℕ
  t : ℕ
  pos : (Fin (kq + 1) → F) → Fin t → Fin n
  /-- The verifier's projected quotient value at the opened columns. -/
  pv : (Fin (ks + 1) → F) → List F → β → (Fin (N.kg + 1) → F) → (Fin t → Fin n) → List (List K) → Fin t → F
  /-- The level's word and admitted weights. -/
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop

variable {WI}

/-- **The terminal** (N3): projection `γ`; response; bind; positions; openings; the check that the response
matches the projected quotient at every position. -/
def termPQ (I : ChalIfaceT F) {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (s : Fin (ks + 1) → F) (v : List F)
    (b : V.β) : VerifierProgram Bool :=
  I.grpT V.Tγ V.N.kg >>= fun γv ↦ readFs I.toChalIface V.N.nr >>= fun rv ↦ I.sep >>= fun _ ↦
  I.grpT V.Tq V.kq >>= fun qv ↦
  queryOpenings V.i (List.ofFn fun k ↦ (V.pos (gv qv) k : ℕ)) >>= fun rows ↦
  if ∀ k, V.pv s v b (gv γv) (V.pos (gv qv)) rows k = (V.N.Resp rv).eval (V.N.dom (V.pos (gv qv) k)) then
    pure true
  else VerifierProgram.fail

/-- **The named last level's program**: the inner protocol, then the terminal. -/
def finPQP (I : ChalIfaceT F) {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (w : WI.Wt (0 + ℓ)) (σ : F)
    (s : Fin (ks + 1) → F) (v : List F) : VerifierProgram Bool :=
  V.inner w σ s v >>= fun b ↦ termPQ I V s v b

variable (WI) in
/-- **Level 1 before a named last level** (`MidLvS` without the OOD group, with the sample threshold `Ts`). -/
structure MidLvPQ (n ℓ n' ℓ' ks : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  Tf : ℕ
  Ts : ℕ
  TQ : ℕ
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  /-- The verifier's glued weight (meaning `glued0`). -/
  wGlue : WI.Wt 0 → TailOutPQ F ks L.t n → WI.Wt (0 + ℓ')
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The ladder with a named last level**: `last2 M V` is the last two levels (level 1 `M`, level 2 `V`);
`mid M rest` is a leader level `MidLvS` above. -/
inductive LadPQ (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) : ℕ → ℕ → Type 1 where
  | last2 {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI n ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) : LadPQ F WI n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (rest : LadPQ F WI n' ℓ') : LadPQ F WI n ℓ

namespace LadPQ

variable {n ℓ : ℕ}

/-- The first level's domain. -/
def dom : LadPQ F WI n ℓ → (Fin n ↪ F)
  | .last2 M _ => M.L.dom
  | .mid M _ => M.L.dom

/-- The first level's degree. -/
def d : LadPQ F WI n ℓ → ℕ
  | .last2 M _ => M.L.d
  | .mid M _ => M.L.d

/-- The first level's commitment index. -/
def i : LadPQ F WI n ℓ → ℕ
  | .last2 M _ => M.i
  | .mid M _ => M.i

/-- The first level's word. -/
def word : LadPQ F WI n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .last2 M _ => M.word
  | .mid M _ => M.word

/-- The weights the first level admits. -/
def WOK : LadPQ F WI n ℓ → WI.Wt (0 + ℓ) → Prop
  | .last2 M _ => M.WOK
  | .mid M _ => M.WOK

end LadPQ

variable (WI) in
/-- **The ladder program** (`ladPS` with `last2`). -/
def ladPQP (I : ChalIfaceT F) : {n ℓ : ℕ} → LadPQ F WI n ℓ → WI.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, ℓ, .last2 M V, w, σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailPQ M.L I _ V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs) >>= fun o ↦
      finPQP I V (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v
  | _, ℓ, .mid M rest, w, σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailP2 M.L I M.ht M.wd M.i M.TO M.TQ (M.vals rs) >>= fun o ↦
      ladPQP I rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)

end Lad

/-! ## Part III. Hypotheses and specifications over `E2` (adaptive, MCHG-Merkle) -/

section Hyp

open Lvm6.Params17BS
open scoped NNReal

variable {WI : WtIface E2} (εmax : ℝ≥0∞)

/-- **N2's required shape (doom)**: the inner protocol, from a good sample and a doomed named fraction, ends in
a final claim the named fraction fails (each group `≤ εmax`; CN-B: 12 rounds of `2/q` by CN-A
`card_lineFoldBad_le`, the block fold `(H − 1 + r₀)/q`, the fixed-modulus reading). -/
def InnerASpec {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (h2 : ℕ) : Prop :=
  ∀ w σ s v, V.WOK w → Nonempty (ASpecFam (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s ∧ PinViol V.N (V.word (commits h₀)) s v (WI.den w) σ)
    (fun b h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s ∧ V.N.adm b ∧
      ∀ D P, V.N.nm (V.word (commits h₀)) s v = some (D, P) → ¬ V.N.ClF b D P) εmax)

/-- **N2's required shape (unconditional)**: on return of the inner protocol, outside its bad sets, a named
fraction satisfying the final claim reads to a tuple meeting the claim, for admitted weights (soundness for
fractions; guarded as the leader's `OpenSemS .fin`), and the final claim is admissible. -/
def InnerASpecU {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (h2 : ℕ) : Prop :=
  ∀ w σ s v (Nl : ℕ), Nonempty (ASpecFam (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      h₀.length = Nl)
    (fun b h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      Nl ≤ h₀.length ∧ V.N.adm b ∧ (V.WOK w → ∀ D P, V.N.nm (V.word (commits h₀)) s v = some (D, P) →
        V.N.ClF b D P → WI.den w (V.N.rd D P) = σ)) εmax)

/-- **The named last level's hypotheses** (N3; replaces `FinOKS`/`FinOKSMchg`): thresholds, the named array's
counts and the projection escape, the inner protocol's shapes, the MCHG query law, the projected quotient read
from the opened columns, and the leader's domain. -/
structure FinOKPQ {h ℓ ks : ℕ} (V : FinPQ WI (2 ^ h) ℓ ks) : Prop where
  hTγ : V.Tγ ≤ 2 ^ 64
  hTq : V.Tq ≤ 2 ^ 64
  /-- The named-array theorem (deployed: crypto-notes Thm 1G + Thm 4 + Lemma 6 through `BridgePin`). -/
  hsmp : SmpCount V.N
  /-- The projection's escape. -/
  heγ : eSmpT E2 V.Tγ V.N.kg V.N.Nγ < 1
  heγT : eSmpT E2 V.Tγ V.N.kg V.N.Nγ ≤ εmax
  /-- The inner protocol (N2). -/
  hinner : InnerASpec εmax V h
  hinnerU : InnerASpecU εmax V h
  /-- The query group (MCHG positions, as `FinOKSMchg`). -/
  hc : 0 < mchgDrawC V.i
  hch : mchgDrawC V.i * h ≤ 128
  ht : V.t ≤ (V.kq + 1) * mchgDrawC V.i
  hpos_eq : V.pos = posE2 h (mchgDrawC V.i) (V.kq + 1) V.t hc ht
  hA : 2 ≤ V.N.Θ
  heq : eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 < 1
  heqT : eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 ≤ εmax
  hX : ∀ x, eTermθ V.Tq V.t (2 ^ h) V.N.Θ x ≤ eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 +
    mchgX (Function.update (fun _ => (0, 0)) V.i (x, 0))
  hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((V.N.Θ - 1 + (θ' V.i).1 : ℕ) : ℝ≥0∞) ^ V.t ≤
    mchgM θ' * ((V.N.Θ - 1 + (θ V.i).1 : ℕ) : ℝ≥0∞) ^ V.t
  /-- `pv` reads the projected quotient word at an opened column of commitment `V.i`. -/
  hcom : ∀ cs wd0 Wc, cs.length = V.i + 1 → cs[V.i]? = some (h, wd0, Wc) →
    ∀ s v b γ ps rows (r : Fin V.t), rows.length = V.t → rows.getD r.val [] = Wc (ps r).val →
      V.pv s v b γ ps rows r = V.N.qw (V.word cs) s v b γ (ps r)
  /-- The named array's domain is the leader's (`Deployed.domE`, `= ↑(domB h)` by N1's `domE_eq_domB`). -/
  hdom : ∀ j, V.N.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)

/-- **N3, the doom spec** (statement; replaces `finASpecS`): from a good sample and a doomed named fraction, the
named last level rejects, each group `≤ εmax`. Proof: `hinner`; the projection group (`SmpGood` gives
`GammaGood` outside `Nγ`); `finQryASpecθ_core` generalised to the response's agreement set (`< Θ` columns, else
`GammaGood` names a fraction with `ClF`, contradicting the inner protocol's post). -/
def FinASpecPQ {h ℓ ks : ℕ} (V : FinPQ WI (2 ^ h) ℓ ks) : Prop :=
  FinOKPQ εmax V → ∀ w σ s v, V.WOK w → Nonempty (ASpecFam (finPQP chalE2T V w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s ∧ PinViol V.N (V.word (commits h₀)) s v (WI.den w) σ)
    (fun b _ ↦ b = false) εmax)

/-- **The named last level's facts for the extractor** (replaces `OpenSemS .fin`): the run splits into the
inner protocol (output `b`, with the soundness-for-fractions fact), the projection `γ` and the response `rv`;
`γ` is good, and the response agrees with the projected quotient word on at least `Θ` columns. -/
def FinSemPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (w : WI.Wt (0 + ℓ)) (σ : E2) (s : Fin (ks + 1) → E2)
    (v : List E2) (cs : List (ℕ × ℕ × Word)) (l : List Ev) : Prop :=
  ∃ b l₁ l₂, l = l₁ ++ l₂ ∧ (V.inner w σ s v).after l₁ = some (.ret b) ∧ V.N.adm b ∧
    (V.WOK w → ∀ D P, V.N.nm (V.word (cs.take (V.i + 1))) s v = some (D, P) → V.N.ClF b D P →
      WI.den w (V.N.rd D P) = σ) ∧
    ∃ γv rv l₃ l₄ l₅, l₂ = l₃ ++ (l₄ ++ l₅) ∧ (chalE2T.grpT V.Tγ V.N.kg).after l₃ = some (.ret γv) ∧
      (readFs chalE2T.toChalIface V.N.nr).after l₄ = some (.ret rv) ∧
      GammaGood V.N (V.word (cs.take (V.i + 1))) s v b (gv γv) ∧
      V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card

/-- **N3, the unconditional spec** (statement; replaces `ladASpecUS .fin`): on acceptance, `FinSemPQ`. -/
def FinASpecUPQ {h ℓ ks : ℕ} (V : FinPQ WI (2 ^ h) ℓ ks) : Prop :=
  FinOKPQ εmax V → ∀ w σ s v (Nl : ℕ), Nonempty (ASpecFam (finPQP chalE2T V w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc)) ∧
      h₀.length = Nl ∧ SmpGood V.N (V.word (commits h₀)) s)
    (fun b h₀ ↦ b = true → FinSemPQ V w σ s v (commits h₀) (h₀.drop Nl)) εmax)

/-- **The list-free level-1 hypotheses** (N4; `MidOKS`/`MidOKSMchg` without `hgap`, `heO`, `heOT`, with the
sample escape, the list-free query escape `eQry2T L TQ 1 A`, and the glue `glued0` into the named level). -/
structure MidOKPQ {h ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks)
    (a : ℕ) : Prop where
  hTf : M.Tf ≤ 2 ^ 64
  hTs : M.Ts ≤ 2 ^ 64
  hTQ : M.TQ ≤ 2 ^ 64
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card E2) (2 ^ h) M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT E2 M.Tf (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT E2 M.Tf (M.par s) ≤ εmax
  hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1
  hstab : ∀ cs c, cs.length = M.i + 1 → M.word (cs ++ [c]) = M.word cs
  /-- The sample group's escape (the named array's first count). -/
  heS : eSmpT E2 M.Ts ks V.N.N₁ < 1
  heST : eSmpT E2 M.Ts ks V.N.N₁ ≤ εmax
  /-- The list-free query escape (`Lst = 1`). -/
  heQ : eQry2T M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  heQT : eQry2T M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  /-- The next level: index, domain, degree of a reading. -/
  hi' : V.i = M.i + 1
  hdom' : V.N.dom = M.L.dom'
  hd' : V.N.d ≤ M.L.d'
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0
  hglue : ∀ w, M.WOK w → ∀ rs (o : TailOutPQ E2 ks M.L.t (2 ^ h)), V.WOK (M.wGlue (wFolds WI ℓ rs w) o)
  den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOutPQ E2 ks M.L.t (2 ^ h)),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) = glued0 M.L (WI.den (wFolds WI ℓ rs w)) o.lam o.ps
  /-- MCHG positions and the ratio laws (as `MidOKSMchg`, at `Lst = 1`). -/
  hc : 0 < mchgDrawC M.i
  hch : mchgDrawC M.i * h ≤ 128
  ht : M.L.t ≤ (M.L.kq + 1) * mchgDrawC M.i
  hpos_eq : M.L.pos = posE2 h (mchgDrawC M.i) (M.L.kq + 1) M.L.t hc ht
  hA : 2 ≤ aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  hX : ∀ x y, eQry2Tθ M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) x y ≤
    eQry2Tθ M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) 0 0 +
      mchgX (Function.update (fun _ => (0, 0)) M.i (x, y))
  hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ - 1 + (θ' M.i).1 : ℕ) :
    ℝ≥0∞) ^ M.L.t ≤ mchgM θ' * ((aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ - 1 + (θ M.i).1 : ℕ) : ℝ≥0∞) ^ M.L.t
  hM2 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ h + (θ' M.i).2 : ℕ) : ℝ≥0∞) ^ M.L.t ≤
    mchgM θ' * ((2 ^ h + (θ M.i).2 : ℕ) : ℝ≥0∞) ^ M.L.t
  hcom : ∀ rs cs wd0 Wc, cs.length = M.i + 2 → cs[M.i]? = some (h, wd0, Wc) →
    ∀ hi ps rows (r : Fin M.L.t), rows.length = M.L.t → rows.getD r.val [] = Wc (ps r).val →
      M.vals rs hi ps rows r = qVals M.L (foldsQ M.L.dom ℓ rs (M.word cs)) hi ps r

/-- **The ladder's hypotheses** (`LadOKSMchg` with `last2`): leader levels keep `MidOKSMchg` verbatim; the last
two levels take `MidOKPQ` at height `h` and `FinOKPQ` at height `M.ht`. -/
def LadOKPQ : {n ℓ : ℕ} → LadPQ E2 WI n ℓ → ℕ → ℕ → Prop
  | n, _, .last2 (n' := n') M V, h, a =>
      (n = 2 ^ h ∧ ∀ hn : n = 2 ^ h, MidOKPQ εmax (hn ▸ M) V a) ∧
        (n' = 2 ^ M.ht ∧ ∀ hn' : n' = 2 ^ M.ht, FinOKPQ εmax (hn' ▸ V))
  | n, _, .mid M rest, h, a =>
      (n = 2 ^ h ∧ ∀ hn : n = 2 ^ h, MidOKSMchg εmax (hn ▸ M) a rest.i rest.dom rest.d rest.WOK) ∧
        LadOKPQ rest M.ht M.A'

/-- **The level-1 transition's facts** (replaces `TailFacts2`): the sample is good for the level-2 word, and
the named fraction's reading carries the transition back (`TailBackPQ`). -/
def TailFactsPQ {n n' ℓ' ks : ℕ} (L : TailIface E2 n n' (0 + ℓ')) (V : FinPQ WI n' ℓ' ks) (f : Wd E2 n 0)
    (g : Wd E2 n' (0 + ℓ')) (W : Tup E2 0 →ₗ[E2] E2) (σ : E2) (A : ℕ) (o : TailOutPQ E2 ks L.t n) : Prop :=
  SmpGood V.N g o.s ∧
    ∀ D P, V.N.nm g o.s o.v = some (D, P) → TailBackPQ L f W σ A o.hi (V.N.rd D P) o.ps o.lam o.cSum

/-- **N0, the transition's doom spec** (statement; replaces `tailASpecJ2`): from the descent invariant at
level 1, the tail ends with a good sample and a doomed named fraction at level 2; escapes `eSmpT Ts ks N₁`
(sample) and `eQry2Tθ L TQ 1 A x y` (queries, MCHG). -/
def TailASpecPQ {h ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks)
    (a : ℕ) : Prop :=
  MidOKPQ εmax M V a → SmpCount V.N → ∀ w, M.WOK w → ∀ rs σ, Nonempty (ASpecFam
    (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs))
    (fun h₀ ↦ ((commits h₀).length = M.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[M.i]? = some (h, wd0, Wc)) ∧
      TViol M.L.dom (foldsQ M.L.dom ℓ rs (M.word (commits h₀))) (WI.den (wFolds WI ℓ rs w))
        (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.L.d (fun _ ↦ True))
    (fun o h₀ ↦ ((commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (M.ht, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) o.s ∧
      PinViol V.N (V.word (commits h₀)) o.s o.v (WI.den (M.wGlue (wFolds WI ℓ rs w) o))
        (gluedCSum0 (foldsC ℓ rs σ) o.cSum)) εmax)

/-- **N0, the transition's unconditional spec** (statement; replaces `tailASpecUJ2`): on return,
`TailFactsPQ` holds. -/
def TailASpecUPQ {h ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks)
    (a : ℕ) : Prop :=
  MidOKPQ εmax M V a → SmpCount V.N → ∀ w rs σ (Nl : ℕ), Nonempty (ASpecFam
    (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs))
    (fun h₀ ↦ ((commits h₀).length = M.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[M.i]? = some (h, wd0, Wc)) ∧
      h₀.length = Nl)
    (fun o h₀ ↦ ((commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (M.ht, wd0, Wc)) ∧
      Nl ≤ h₀.length ∧
      TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word ((commits h₀).take (M.i + 1))))
        (V.word ((commits h₀).take (V.i + 1))) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ)
        (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) o) εmax)

variable (WI) in
/-- **The opening's facts for the extractor** (`OpenSemS` with `last2`). -/
def OpenSemPQ : {n ℓ : ℕ} → LadPQ E2 WI n ℓ → WI.Wt (0 + ℓ) → E2 → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .last2 M V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧
        (tailPQ M.L chalE2T _ V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (V.word (cs.take (V.i + 1)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) o ∧
        FinSemPQ V (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v cs l₄
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧
        (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemPQ rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
          M.A' cs l₄

/-- **The ladder's doom spec** (statement; replaces `ladASpecS`). -/
def LadASpecPQ {n ℓ : ℕ} (lad : LadPQ E2 WI n ℓ) (h a : ℕ) : Prop :=
  LadOKPQ εmax lad h a → ∀ w σ, lad.WOK w → Nonempty (ASpecFam (ladPQP WI chalE2T lad w σ)
    (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
      TViol lad.dom (lad.word (commits h₀)) (WI.den w) σ a lad.d (fun _ ↦ True))
    (fun b _ ↦ b = false) εmax)

/-- **The ladder's unconditional spec** (statement; replaces `ladASpecUS`): on acceptance, `OpenSemPQ`. -/
def LadASpecUPQ {n ℓ : ℕ} (lad : LadPQ E2 WI n ℓ) (h a : ℕ) : Prop :=
  LadOKPQ εmax lad h a → ∀ w σ (Nl : ℕ), Nonempty (ASpecFam (ladPQP WI chalE2T lad w σ)
    (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
      h₀.length = Nl)
    (fun b h₀ ↦ b = true → OpenSemPQ WI lad w σ a (commits h₀) (h₀.drop Nl)) εmax)

/-- **The doom composition for the last two levels** (statement; `ladASpecS`'s mid case with `TailASpecPQ`
for `tailASpecJ2` and `FinASpecPQ` for the rest): N0 and N3 give the `last2` case of `LadASpecPQ`. -/
def ComposeLast2 {h ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) : Prop :=
  ∀ a (hn' : n' = 2 ^ M.ht), TailASpecPQ εmax M V a → FinASpecPQ εmax (hn' ▸ V) →
    LadASpecPQ εmax (.last2 M V : LadPQ E2 WI (2 ^ h) ℓ) h a

/-- **The unconditional composition for the last two levels** (statement). -/
def ComposeLast2U {h ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) :
    Prop :=
  ∀ a (hn' : n' = 2 ^ M.ht), TailASpecUPQ εmax M V a → FinASpecUPQ εmax (hn' ▸ V) →
    LadASpecUPQ εmax (.last2 M V : LadPQ E2 WI (2 ^ h) ℓ) h a

end Hyp

/-! ## Part IV. The extractor (N4 step, N5) -/

section Ext

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

/-- **N4, the level-1 extractor step** (statement; replaces `mid_step` at level 1): from level 1's round
facts, `TailFactsPQ`, a reading `rd D P` of the named fraction meeting the glued claim, and the machine's level-1
run, the level-1 step outputs a level-1 tuple with `mid_step`'s conclusion (no level-2 agreement is needed). -/
def MidStepPQ (I : Array RecursionFast.Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' ks : ℕ} (nO lo : ℕ)
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (a : ℕ) : Prop :=
  MidOKPQ εmax M V a → (∀ j, M.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) → 1 ≤ M.L.d →
  ∀ (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)), M.WOK w →
  ∀ (rs : List (Rnd E2)) (o : TailOutPQ E2 ks M.L.t (2 ^ h)),
    GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ →
    TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (V.word (cs.take (V.i + 1)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) o →
    ∀ D P, V.N.nm (V.word (cs.take (V.i + 1))) o.s o.v = some (D, P) →
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) (V.N.rd D P) = gluedCSum0 (foldsC ℓ rs σ) o.cSum →
    (∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi (V.N.rd D P)) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) →
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x

/-- **N5, the level-2 machine step** (statement; replaces `fin_step`/`levelX 2`): the extractor program `x2`, from
a state laid out (`In2`, N5's layout) for the level-2 word `g`, a set `S` of `Θ` columns where the response agrees,
and the kernel `K = 𝒩(S)` it solves, outputs `post (readT D P)` for the fraction `(D, P)` of which every element of
`K` is a multiple, whenever `K ≠ 0` (crypto-notes Thm 2's extractor: a nonzero kernel element, made monic, then
read; the polynomial part is the same for every monic representative);
it keeps `Inv` and the output and leaves registers `[regs, lo)`. -/
def X2Step {n ℓ ks : ℕ} (I : Array RecursionFast.Word) (x2 : XIR) (L : LevelX) (d nO lo : ℕ)
    (V : FinPQ WI n ℓ ks)
    (In2 : St → Wd E2 n (0 + ℓ) → Finset (Fin n) → Set (Polynomial E2 × Tup E2 (0 + ℓ)) → Prop) : Prop :=
  ∀ s g S K, In2 s g S K → Inv s.M → S.card = V.N.Θ → (∃ χ ∈ K, χ ≠ 0) →
    ∀ D P, D.Monic → (∀ χ ∈ K, IsMul χ D P) →
      Lvm6.Subfield32.X.RepAt (semXIR I x2 s).M L d nO (V.N.post (readT D P)) ∧ Inv (semXIR I x2 s).M ∧
      (semXIR I x2 s).o = s.o ∧ ∀ x, regs ≤ x → x < lo → rd (semXIR I x2 s).M x = rd s.M x

/-- **The level-2 reading from the extractor facts** (statement; from `FinSemPQ`, `GammaGood`, `nm_bd`): for every
`Θ`-subset `S` of the response's agreement set (one exists), the named fraction is a fraction whose reading meets
the claim, `𝒩(S)` is nonzero and consists of its multiples. -/
def FinSemRead {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) : Prop :=
  ∀ w σ s v cs l, V.WOK w → FinSemPQ V w σ s v cs l →
    ∃ b γv rv, V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv)
        (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card ∧
      ∀ S, S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv)) →
      S.card = V.N.Θ → ∃ D P, V.N.nm (V.word (cs.take (V.i + 1))) s v = some (D, P) ∧ D.Monic ∧
        WI.den w (V.N.rd D P) = σ ∧
        (∃ χ ∈ V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S, χ ≠ 0) ∧
        ∀ χ ∈ V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S, IsMul χ D P

/-- **The PQ descent's state after `j` levels** (`lvRun` with `x2` for `levelX 2`). -/
def lvRunPQ (I : Array RecursionFast.Word) (x2 : XIR) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | 1 => semXIR I x2 s₀
  | j + 2 => semXIR I (Lvm6.Subfield32.Desc.levelX (1 - j) (Lv (1 - j))) (lvRunPQ I x2 Lv s₀ (j + 1))

/-- **The PQ descent program** (`descX6` with `x2` for `levelX 2`). -/
def descPQ (x2 : XIR) (Lv : ℕ → LevelX) (fin : XIR) : XIR :=
  .seq x2 (.seq (Lvm6.Subfield32.Desc.levelX 1 (Lv 1)) (.seq (Lvm6.Subfield32.Desc.levelX 0 (Lv 0)) fin))

/-- **N5, the fuel** (statement; replaces `descent_checked`): the PQ descent (levels `Lv`, final block
`Lvm6.XB.finXB`) behind the fill block `fill` meets the five facts at the leader's bounds (`cost ≤ 2·10^14`,
`sizeIR ≤ 345000`), which give `DescOkGB`. `Lv` is the PQ layout (level 1 reads a front without OOD values). -/
def X2Fuel (x2 fill : XIR) (Lv : ℕ → LevelX) : Prop :=
  Lvm6.Subfield32.Static.wellFormed (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) = true ∧
    Lvm6.Subfield32.Static.fixed (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) = true ∧
    Lvm6.FD.hasOutF (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) = false ∧
    cost (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) 0 ≤ 200000000000000 ∧
    sizeIR (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) ≤ 345000

/-- Control: the leader's own descent is `descPQ` with `x2 = levelX 2 (LvB FDep 2)`, and meets `X2Fuel`. -/
theorem x2Fuel_leader :
    X2Fuel (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2))
      Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) := by
  have e : (XIR.seq Lvm6.CompactB.fillIRBC
      (descPQ (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2))
        (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) Lvm6.XB.finXB)) = Lvm6.Subfield32.Desc.descBcC := rfl
  unfold X2Fuel
  rw [e]
  exact Lvm6.Subfield32.descent_checked

end Ext

/-! ## Part V. The deployed instance and the seams into the leader's top-level theorem -/

section Deployed

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Subfield32.Deployed
open Lvm6.Params17BS
open Lvm6.PQFields

/-- **The pin crossing from crypto-notes' `B32` side** (statement; from N1's `liftT`, `coordTuple_liftT`,
`domE_eq_domB`): a fraction `(D, P)` over `B32` fitting the 64 `B32`-rows `rereadU b g` at `domB 22` on `S` lifts
to `(D.map, liftT b P)` fitting the 16 `E2`-lanes of `g` at `Deployed.domE 22` on `S`, within the same norm bound,
and the polynomial part commutes with the lift. -/
def BridgePin : Prop :=
  ∀ {m : ℕ} (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 22) m) (S : Finset (Fin (2 ^ 22)))
    (D : Polynomial B32) (P : (Fin m → Bool) × Fin 4 → Polynomial B32) (dc r₀ : ℕ),
    D.Monic → (∀ x ∈ S, ∀ u, D.eval (domB 22 (by norm_num) x) * rereadU b g x u =
      (P u).eval (domB 22 (by norm_num) x)) →
    (D.natDegree ≤ r₀ ∧ ∀ u, (P u).natDegree ≤ dc + r₀) →
      Pinned (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S (D.map (algebraMap B32 E2)) (liftT b P) ∧
        PinBounds dc r₀ (D.map (algebraMap B32 E2)) (liftT b P) ∧
        readT (D.map (algebraMap B32 E2)) (liftT b P) = liftT b (fun u ↦ P u /ₘ D)

/-- **The doom seam** that `certifiedCompact`'s soundness branch consumes (`openASpecDB`'s statement, over an
opening program `Pw`). -/
def SeamDoom (Pw : StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ cl : StackClaim6, MA 22 (w₀B cl).2 → Nonempty (ASpecFam (Pw cl)
    (fun h ↦ (commits h).length = 1 ∧ (∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc)) ∧
      LeanVM.Protocol.EndToEnd.Front.Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
    (fun b _ ↦ b = false) εIB_enn)

/-- **The good-history seam** (`openGoodA_B`'s statement, over `Pw` and the good-history predicate `G`). -/
def SeamGood (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop) : Prop :=
  ∀ cl : StackClaim6, Nonempty (ASpecFam (Pw cl)
    (fun h ↦ (commits h).length = 1 ∧ ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc))
    (fun b h ↦ b = true → G cl h) εIB_enn)

/-- Control: the leader meets the doom seam. -/
theorem seamDoom_leader (hL : LadBOkMchg) : SeamDoom whirPB := fun cl hma ↦ openASpecDB hL cl hma

/-- Control: the leader meets the good-history seam with `GWB`. -/
theorem seamGood_leader (hL : LadBOkMchg) : SeamGood whirPB GWB := fun cl ↦ openGoodA_B hL cl

/-- **The PQ opening** at a deployed ladder `lad` (intended: `.mid midB0L (.last2 M1 V2)`). -/
noncomputable def whirPQ (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) (cl : StackClaim6) : VerifierProgram Bool :=
  ladPQP Lvm6.Subfield32.Deployed.WtE chalE2T lad (w₀B cl) cl.2

/-- **The PQ good history** (`GWB` with `OpenSemPQ`). -/
def GWPQ (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧ (whirPQ lad cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (1498785 - 6) (commits h) (h.drop N₀)

/-- **The deployed ladder's level 0 is the leader's**: index, domain, degree, word and admitted weights. -/
def SameTop (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : Prop :=
  lad.i = ladB.i ∧ lad.dom = ladB.dom ∧ lad.d = ladB.d ∧ lad.word = ladB.word ∧ lad.WOK = ladB.WOK

/-- **The doom composition at the top** (statement; `openASpecDB`'s proof, `openASpecLS` + `hholdDB`, with
`ladPQP`): the ladder's doom spec and hypotheses at `(23, 1498785 − 6)` and the leader's level 0 give the doom
seam for `whirPQ`. -/
def ComposeDoom (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : Prop :=
  LadASpecPQ εIB_enn lad 25 (1498785 - 6) → LadOKPQ εIB_enn lad 25 (1498785 - 6) → SameTop lad →
    SeamDoom (whirPQ lad)

/-- **The good-history composition at the top** (statement; `openGoodA_B`'s proof with `ladPQP`). -/
def ComposeGood (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : Prop :=
  LadASpecUPQ εIB_enn lad 25 (1498785 - 6) → LadOKPQ εIB_enn lad 25 (1498785 - 6) → SameTop lad →
    SeamGood (whirPQ lad) (GWPQ lad)

/-- **The chain seam** (statement; `chainDB` for `OpenSemPQ`, machine facts `Mach` (N5's `MachB`), and the PQ
descent's state): the extractor reaches a level-0 tuple of the leader's ball meeting the claim, laid out by
level 0, `Inv` kept, output untouched. -/
def ChainPQ (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) (x2 : XIR)
    (Mach : Array RecursionFast.Word → (ℕ → LevelX) → ℕ → ℕ → St → List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → List Ev → Prop) : Prop :=
  ∀ (I : Array RecursionFast.Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6), cl.Multiaffine 22 →
    ∀ cs l, OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (1498785 - 6) cs l → Mach I Lv n₀ b s₀ cs l →
      ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 16 - 1 + 6) U ∧
        1498785 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card ∧
        Lvm6.Subfield32.Deployed.WtE.den (w₀B cl) U = cl.2 ∧
        Lvm6.Subfield32.X.RepAt (lvRunPQ I x2 Lv s₀ 3).M (Lv 0) (2 ^ 16 - 1 + 6) n₀ U ∧
        Inv (lvRunPQ I x2 Lv s₀ 3).M ∧ (lvRunPQ I x2 Lv s₀ 3).o = s₀.o

end Deployed

/-! ## Part VI. The crossing from crypto-notes' `Names` (P1 port, `ProjQuotientTest`) -/

section Crossing

open ProjQuotientTest Lvm6.PQFields

/-- The 64 `B32`-rows of a level-2 tuple: 16 lanes by 4 `B32`-coordinates (N1's `rereadU` index). -/
abbrev Row64 : Type := (Fin (0 + 4) → Bool) × Fin 4

variable {ℓ w' : ℕ}

/-- **crypto-notes' Theorem 1G for every level-2 word** (the deployed hypothesis, not restated): `Names` for the
64 `B32`-rows `rereadU b g` at the points `domB 22`, with the short sample `𝒮` and the row `ρ`'s parameters and
certified errors `ε₁ = dy ρ.t₁`, `εγ = dy ρ.tγ`. -/
def NamesAll (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w') (ρ : Row) (O : Finset Row64) :
    Prop :=
  ∀ g : Wd E2 (2 ^ 22) (0 + 4), Names ρ.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) 𝒮.psi ρ.s ρ.A ρ.r
    ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ)

/-- **`NamesAll` from a certified row with unpacked classes** (`row_unpacked`, with N1's `card_B32` and
`finrank_B32`): what remains is a concrete `ρ` with `ρ.Holds` (kernel-certified), `ρ.Q = 2^32`, `ρ.c = 4`,
`2^22 ≤ ρ.n`, and a concrete short sample `𝒮` with `Classes`, `Unpacked`. -/
theorem namesAll_of_row (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w') {ρ : Row}
    (O : Finset Row64) (h : ρ.Holds) (hQ : ρ.Q = 2 ^ 32) (hn : 2 ^ 22 ≤ ρ.n) (hK : ρ.c = 4) {tot prod : ℕ}
    (hl : ρ.law = .unpacked ℓ w' tot prod) (hw : 0 < w') (hc : 𝒮.Classes) (hu : 𝒮.Unpacked)
    (h1 : ∑ l, (𝒮.A l).card ≤ tot) (h2 : prod ≤ ∏ l, (𝒮.A l).card) : NamesAll b 𝒮 ρ O := fun _ ↦
  row_unpacked h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw hc
    hu h1 h2

/-- **A final claim of gap `c'`** over `B32` (crypto-notes: `ℛ'` with `Gap B ℛ' c'`, `ψ'`, `v'`), the object
Theorems 1/1G quantify over; an admissible inner output encodes one. -/
structure FClaim (c' : ℕ) : Type 1 where
  R : Type
  [acg : AddCommGroup R]
  [modB : Module B32 R]
  [modX : Module (Polynomial B32) R]
  [tower : IsScalarTower B32 (Polynomial B32) R]
  [fin : Finite R]
  gap : Gap B32 R c'
  ψ' : Row64 → R
  v' : R

attribute [instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin

/-- The lift of a `B32`-side vector `(D, P)` (64 rows) to the `E2` side (16 lanes). -/
noncomputable def liftV (b : Module.Basis (Fin 4) B32 E2) (χ : Vec B32 Row64) :
    Polynomial E2 × Tup E2 (0 + 4) :=
  (χ.1.map (algebraMap B32 E2), liftT b χ.2)

open Classical in
/-- **The bridge from `Names` to the ladder's counts** (statement; P17b). The premises pin the deployed named
array `N` to crypto-notes' objects: the points and parameters of the row `ρ`; the sample encoding `coin` and the
answer encoding `ans`; one response polynomial (`ρ.s = 1`); `coin` has uniform fibres on the accepted
samples; admissible inner outputs encode final claims `fc` of gap `ρ.c'`; `N.ClF` is `∂' = 0` (crypto-notes `defect`) on lifted vectors; `N.ker` is the lift of `NS`; the counts are `ε₁·|E2|^(ks+1)` and
`εγ·|E2|^(kg+1)`. Still to pin inside P17b: `qw` is Lemma 5's residue form (crypto-notes `Agrees`) with values in
`B32`, `Resp` reads `B32`-polynomials of degree `< d`, `γ`'s encoding is a uniform `B32`-linear map, and `coin` maps
accepted samples (`smpOK`) onto `𝒮.Coins` under the one-set law. Conclusion: `SmpCount N`. -/
def NamesBridge {ks : ℕ} {β : Type} (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w') (ρ : Row)
    (O : Finset Row64) (N : NamedIface E2 (2 ^ 22) (0 + 4) ks β)
    (coin : (Fin (ks + 1) → E2) → 𝒮.Coins) (ans : ∀ s, List E2 → 𝒮.Mod (coin s))
    (fc : ∀ bo : β, N.adm bo → FClaim ρ.c') : Prop :=
  NamesAll b 𝒮 ρ O → ρ.s = 1 →
    (∃ c₀ : ℕ, ∀ o : 𝒮.Coins, (univ.filter fun s ↦ N.smpOK s = true ∧ coin s = o).card = c₀) →
    N.dom = Lvm6.Subfield32.Deployed.domE 22 (by norm_num) → N.Θ = ρ.A → N.ms = ρ.r →
    N.r₀ = ρ.r₀ → N.dc = ρ.d →
    (∀ bo (ha : N.adm bo) (χ : Vec B32 Row64),
      N.ClF bo (liftV b χ).1 (liftV b χ).2 ↔ defect (fc bo ha).ψ' (fc bo ha).v' χ = 0) →
    (∀ g s v bo (ha : N.adm bo) γ S, N.ker g s v bo γ S =
      liftV b '' (NS ρ.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) O
        (fun i ↦ (𝒮.psi (coin s) i, (fc bo ha).ψ' i)) (ans s v, (fc bo ha).v') S : Set (Vec B32 Row64))) →
    N.N₁ = ENNReal.ofReal (dy ρ.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (ks + 1) →
    N.Nγ = ENNReal.ofReal (dy ρ.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (N.kg + 1) → SmpCount N

end Crossing

/-! ## Part VII. The level-2 machine facts and the chain composition (P14) -/

section Chain

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Subfield32.Deployed
open Lvm6.Params17BS

/-- **The level-2 machine layout**: where `In2PQ` lays out the system (the matrix, `nr` rows of `dD + 1`
entries of `K = BF64`, row-major, one word each, at `mA`; the `Θ` points of `S`, one `K` word each, at `mX`; the
`K` coordinates of the word's lane values there, coordinate-major, at `mY`), the layout `L2` of `x2`'s output, and
the bound `lo` below which `x2` writes no cell. -/
structure X2Lay where
  mA : ℕ
  nr : ℕ
  dD : ℕ
  mX : ℕ
  mY : ℕ
  L2 : LevelX
  lo : ℕ

/-- **The solutions of a laid-out system** on the columns `S`: pairs `(D, P)` with `deg D ≤ dD`, `A·coeff(D) = 0`,
and each lane `P_u` the interpolant of `D·g_u` on `S` (`deg P_u < |S|`, `P_u(x) = D(x)·g_u(x)` on `S`). -/
def SysSet {n m : ℕ} (dom : Fin n ↪ E2) (g : Wd E2 n m) (S : Finset (Fin n)) (nr dD : ℕ) (A : ℕ → ℕ → E2) :
    Set (Polynomial E2 × Tup E2 m) :=
  {χ | χ.1.natDegree ≤ dD ∧ (∀ i < nr, ∑ j ∈ range (dD + 1), A i j * χ.1.coeff j = 0) ∧
    ∀ u, (χ.2 u).degree < S.card ∧ ∀ x ∈ S, (χ.2 u).eval (dom x) = χ.1.eval (dom x) * g u x}

variable {WI : WtIface E2}

/-- **N5's layout** `In2` (P14): the state lays out a linear system on `S` with `K = BF64` entries whose
solutions are the `E2`-span of `K` (for crypto-notes' `𝒩(S)`: `P` is fixed by `D` on `S`; `∂ = ∂' = 0` and the
mask degrees are `B32`-linear in `D`, and `B32 ⊂ K`), the points of `S` (in `K`) and the `K` coordinates of the
word's lane values there (coordinate `2⟨u⟩ + i` is component `i` of lane `u`, as in `ColsRepN`). No degree bound on
`K`: at a bad projection `𝒩(S)` has elements with `deg P_u > deg D + dc + r₀`; `X2StepF` takes the named
fraction's `PinBounds` instead. -/
def In2PQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (lay : X2Lay) (s : St) (g : Wd E2 n (0 + ℓ))
    (S : Finset (Fin n)) (K : Set (Polynomial E2 × Tup E2 (0 + ℓ))) : Prop :=
  Inv s.M ∧ 2 ^ 34 ≤ s.M.size ∧
    ∃ (A : ℕ → ℕ → BF64) (xs : ℕ → Fin n),
      (∀ i < lay.nr, ∀ j ≤ lay.dD, rdK s.M (lay.mA + (lay.dD + 1) * i + j) = A i j) ∧
      S = (range V.N.Θ).image xs ∧
      (∀ k < V.N.Θ, algebraMap BF64 E2 (rdK s.M (lay.mX + k)) = V.N.dom (xs k)) ∧
      (∀ k < V.N.Θ, ∀ u (i : Fin 2),
        rdK s.M (lay.mY + V.N.Θ * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k) =
          basisE2.coord i (g u (xs k))) ∧
      ((Submodule.span E2 K : Set (Polynomial E2 × Tup E2 (0 + ℓ))) =
        SysSet V.N.dom g S lay.nr lay.dD (fun i j ↦ algebraMap BF64 E2 (A i j)))

/-- **A level-2 run** (`RunFinS` for the named level): the inner protocol returns `b`, then the projection `γ`
and the response `rv`. -/
def RunFinPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (w : WI.Wt (0 + ℓ)) (σ : E2) (s : Fin (ks + 1) → E2)
    (v : List E2) (l : List Ev) (b : V.β) (γv rv : List E2) : Prop :=
  ∃ l₁ l₃ l₄ l₅, l = l₁ ++ (l₃ ++ (l₄ ++ l₅)) ∧ (V.inner w σ s v).after l₁ = some (.ret b) ∧
    (chalE2T.grpT V.Tγ V.N.kg).after l₃ = some (.ret γv) ∧
    (readFs chalE2T.toChalIface V.N.nr).after l₄ = some (.ret rv)

/-- **A level-1 run** (`RunMidS` with `tailPQ`). -/
def RunMidPQ {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI n ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (l : List Ev)
    (rs : List (Rnd E2)) (o : TailOutPQ E2 ks M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
    (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs)).after l₃ = some (.ret o)

/-- **The 2 → 1 glue** (`GlueIn` for `MidLvPQ`): from a level-2 tuple laid out by `Lp` (degree `d'`, `nP`
columns) in a state agreeing with `s₀` below `b`, level 1's run facts for its candidate. -/
def GlueInPQ (I : Array RecursionFast.Word) (k : ℕ) (L Lp : LevelX) (s₀ : St) (b lo : ℕ) (s : St)
    {h ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (d' nP nO : ℕ)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs : List (Rnd E2)) (o : TailOutPQ E2 ks M.L.t (2 ^ h)) :
    Prop :=
  ∀ U : Tup E2 (0 + ℓ'), Lvm6.Subfield32.X.RepAt s.M Lp d' nP U → Agree s₀ s b → Inv s.M →
    ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
      Lvm6.Subfield32.XGB.LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc

/-- **The level-2 system is laid out** (P13's builder, run before the descent): for every level-2 run whose
response agrees with the projected quotient word on `Θ` columns, `s₀` lays out (`In2PQ`) the system of
`K = 𝒩(S)` (`V.N.ker`) for some `Θ`-subset `S` of that agreement set. The weight and claim are universal: the
layout must not depend on them: provable only if the run's outputs are functions of the transcript
(`RunDetPQ`). -/
def SysOKPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (lay : X2Lay) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (s : Fin (ks + 1) → E2) (v : List E2) (l : List Ev) :
    Prop :=
  ∀ w σ bo γv rv, RunFinPQ V w σ s v l bo γv rv →
    V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v bo (gv γv))).card →
    ∃ S, S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v bo (gv γv)) ∧
      S.card = V.N.Θ ∧ In2PQ V lay s₀ (V.word (cs.take (V.i + 1))) S
        (V.N.ker (V.word (cs.take (V.i + 1))) s v bo (gv γv) S)

/-- **The machine facts of the PQ descent** (`MachB` with `x2` for level 2), for the ladder
`.mid midB0 (.last2 M1 V2)`: for every run of the three levels, the level-2 system is laid out (`SysOKPQ`), and
the 2 → 1 (`GlueInPQ`, from `x2`'s output laid out by `lay.L2` at degree `d2`) and 1 → 0 (`GlueIn`) glues hold;
the frame bound `b` is at most `x2`'s `lay.lo`. -/
def MachPQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR)
    (lay : X2Lay) (d2 : ℕ) (I : Array RecursionFast.Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  b ≤ lay.lo ∧ ∀ rs0 o0 l1 rs1 o1 l2, Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 →
    RunMidPQ M1 V2 l1 rs1 o1 l2 →
    SysOKPQ V2 lay s₀ cs o1.s o1.v l2 ∧
    GlueInPQ I 1 (Lv 1) lay.L2 s₀ b b (lvRunPQ I x2 Lv s₀ 1) M1 d2 (2 * 2 ^ ℓ') (2 * 2 ^ 4) cs rs1 o1 ∧
    Lvm6.Subfield32.XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (lvRunPQ I x2 Lv s₀ 2) Lvm6.Subfield32.XB.midB0
      M1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

/-- **The PQ front heap** (`FrontHeapB` without level 2's word, rounds and final polynomial; with the laid-out
level-2 system): level 0's rows, level 1's word, both levels' challenges and high parts. -/
structure FrontHeapPQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks)
    (lay : X2Lay) (F : Lvm6.X.FrontA) (s₀ : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2))
    (o0 : TailOut2 E2 Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.t (2 ^ 25))
    (rs1 : List (Rnd E2)) (o1 : TailOutPQ E2 ks M1.L.t (2 ^ 24)) (l2 : List Ev) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
    (∀ p < 2 ^ 25, c.2.2 p = List.replicate 21 0 ++ row p) ∧
    Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
    ∀ p < 2 ^ 25, ∀ t < 43, rdK s₀.M (Lvm6.XGB.wB6 0 + 43 * p + t) = (row p).getD t 0
  w1 : HoldsW s₀.M (Lvm6.XGB.wB6 1) 24 (0 + 4) (M1.word (cs.take (M1.i + 1)))
  ch0 : Lvm6.XGB.ChOK s₀.M (F.ch 0) 6 rs0
  ch1 : Lvm6.XGB.ChOK s₀.M (F.ch 1) 4 rs1
  hi0 : SclOK s₀.M (F.hi 0) 6 o0.hi
  hi1 : SclOK s₀.M (F.hi 1) 4 o1.hi
  sys : SysOKPQ V2 lay s₀ cs o1.s o1.v l2

/-- **`mach_ofPQ`** (statement; `mach_ofB` for the PQ descent, levels `LvB F`): the front heap gives the machine
facts, with `x2`'s output laid out as the leader's level 2 (`LvB F 2`, degree `2^8 − 1 + 4`) and written above
`bDep`. -/
def MachOfPQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR)
    (lay : X2Lay) (F : Lvm6.X.FrontA) : Prop :=
  Lvm6.XGB.CellsOK F → lay.L2 = Lvm6.Subfield32.Desc.LvB F 2 → Lvm6.XGB.bDep ≤ lay.lo → ∀ (I : Array RecursionFast.Word) (s₀ : St), Inv s₀.M → 2 ^ 34 ≤ s₀.M.size →
    ∀ cs l, (∀ rs0 o0 l1 rs1 o1 l2, Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 →
      RunMidPQ M1 V2 l1 rs1 o1 l2 → FrontHeapPQ M1 V2 lay F s₀ cs rs0 o0 rs1 o1 l2) →
    MachPQ M1 V2 x2 lay (2 ^ 8 - 1 + 4) I (Lvm6.Subfield32.Desc.LvB F) 86 Lvm6.XGB.bDep s₀ cs l

/-- **The machine step with the named fraction's norm bound** (`X2Step` plus `PinBounds`, which the composition
gets from `nm_bd`; CN-CRIT3 FIX-1). `X2Step` implies it. -/
def X2StepF {n ℓ ks : ℕ} (I : Array RecursionFast.Word) (x2 : XIR) (L : LevelX) (d nO lo : ℕ)
    (V : FinPQ WI n ℓ ks)
    (In2 : St → Wd E2 n (0 + ℓ) → Finset (Fin n) → Set (Polynomial E2 × Tup E2 (0 + ℓ)) → Prop) : Prop :=
  ∀ s g S K, In2 s g S K → Inv s.M → S.card = V.N.Θ → (∃ χ ∈ K, χ ≠ 0) →
    ∀ D P, D.Monic → PinBounds V.N.dc V.N.r₀ D P → (∀ χ ∈ K, IsMul χ D P) →
      Lvm6.Subfield32.X.RepAt (semXIR I x2 s).M L d nO (V.N.post (readT D P)) ∧ Inv (semXIR I x2 s).M ∧
      (semXIR I x2 s).o = s.o ∧ ∀ x, regs ≤ x → x < lo → rd (semXIR I x2 s).M x = rd s.M x

/-- **`ChainPQ` with the leader's decoder** `Deployed.wordE` (CN-CRIT3 FIX-3: inside this namespace `ChainPQ`'s
unqualified `wordE` is the legacy `Lvm6.Whir.wordE`, lane order `rowIdx`, not the leader's `63 − s`). -/
def ChainPQF (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) (x2 : XIR)
    (Mach : Array RecursionFast.Word → (ℕ → LevelX) → ℕ → ℕ → St →
      List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → List Ev → Prop) : Prop :=
  ∀ (I : Array RecursionFast.Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6), cl.Multiaffine 22 →
    ∀ cs l, OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (1498785 - 6) cs l → Mach I Lv n₀ b s₀ cs l →
      ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 16 - 1 + 6) U ∧
        1498785 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U
          (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs)).card ∧
        Lvm6.Subfield32.Deployed.WtE.den (w₀B cl) U = cl.2 ∧
        Lvm6.Subfield32.X.RepAt (lvRunPQ I x2 Lv s₀ 3).M (Lv 0) (2 ^ 16 - 1 + 6) n₀ U ∧
        Inv (lvRunPQ I x2 Lv s₀ 3).M ∧ (lvRunPQ I x2 Lv s₀ 3).o = s₀.o

/-- **The level-2 run is transcript-determined** (P18c; CN-CRIT3 FIX-2): its outputs do not depend on the weight
or the claim, so one layout `s₀` serves every `w, σ` in `SysOKPQ`. The current format (h₁₅ implied from σ₁₂ and
`w̃(r)`) violates it; sending h₁₅ (+16 B) and checking `σ₁₂ = w̃(r)·Σ_c eq(r; c)·h_c` restores it. -/
def RunDetPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) : Prop :=
  ∀ s v l w σ b γv rv w' σ' b' γv' rv', RunFinPQ V w σ s v l b γv rv → RunFinPQ V w' σ' s v l b' γv' rv' →
    b = b' ∧ γv = γv' ∧ rv = rv'

/-- **P14, the chain composition** (statement; `chainDB` for `.mid midB0 (.last2 M1 V2)`): the ladder's
hypotheses, the level-1 step (`MidStepPQ`, P11) and the machine step (`X2StepF` at `In2PQ`, P13) give `ChainPQF`
with the machine facts `MachPQ`. -/
def ChainComposePQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR)
    (lay : X2Lay) (d2 : ℕ) : Prop :=
  LadOKPQ εIB_enn (LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2) : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) 25 (1498785 - 6) →
    (∀ j, M1.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) → 1 ≤ M1.L.d →
    (∀ I L s lo, MidStepPQ (εmax := εIB_enn) I 1 L s (2 * 2 ^ 4) lo M1 V2 Lvm6.Subfield32.XB.midB0.A') →
    (∀ I, X2StepF I x2 lay.L2 d2 (2 * 2 ^ ℓ') lay.lo V2 (In2PQ V2 lay)) →
    ChainPQF (LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2) : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) x2
      (MachPQ M1 V2 x2 lay d2)

end Chain

/-! ## Controls -/

section Controls

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m ks : ℕ} {β : Type}

/-- Negative control: with no name, `GammaGood` fails once `Θ` columns can agree (here `Θ = 0`, `S = ∅`), so
the success event demands a named fraction. -/
theorem not_gammaGood_of_none (N : NamedIface F n m ks β) (g : Wd F n m) (s : Fin (ks + 1) → F) (v : List F)
    (b : β) (γ : Fin (N.kg + 1) → F) (hn : N.nm g s v = none) (hΘ : N.Θ = 0) (rv : List F) :
    ¬ GammaGood N g s v b γ := by
  intro hG
  obtain ⟨D, P, hsome, -⟩ := hG rv ∅ (Finset.empty_subset _) (by simp [hΘ])
  rw [hn] at hsome
  simp at hsome

/-- Positive control: `GammaGood` holds when no `Θ`-set of columns exists (`n < Θ`); the event is about
agreement sets, not the name alone. -/
theorem gammaGood_of_lt (N : NamedIface F n m ks β) (g : Wd F n m) (s : Fin (ks + 1) → F) (v : List F)
    (b : β) (γ : Fin (N.kg + 1) → F) (hΘ : n < N.Θ) : GammaGood N g s v b γ := by
  intro rv S _ hS
  have := Finset.card_le_univ S
  simp only [Fintype.card_fin] at this
  omega

/-- Control: the trivial bound `N₁ = ⊤` meets `SmpCount` (the count is a bound, not an existence claim). -/
theorem smpCount_of_top (N : NamedIface F n m ks β) (h : N.N₁ = ⊤) : SmpCount N := fun _ ↦ h ▸ le_top

/-- Control: a doomed named fraction is the only way `PinViol` constrains (`none` names nothing). -/
theorem pinViol_of_none (N : NamedIface F n m ks β) (g : Wd F n m) (s : Fin (ks + 1) → F) (v : List F)
    (W : Tup F m →ₗ[F] F) (σ : F) (hn : N.nm g s v = none) : PinViol N g s v W σ := by
  intro D P h
  rw [hn] at h
  simp at h

/-- Control: the level-2 query escape is the leader's `eFinTθ` at the same `t`, `n`, threshold and ambiguity. -/
theorem eTermθ_eq_eFinTθ {n : ℕ} (Fv : FinIface F n) (T Θ x : ℕ) :
    eTermθ T Fv.t n Θ x = eFinTθ Fv T Θ x := rfl

end Controls

end Lvm6.Whir.PQ

end

-- ===== module P13Alg =====
section

/-! CN-PX: the algebra behind the level-2 solver (P13), independent of the machine. -/

set_option autoImplicit false

namespace Lvm6.Whir.PQ

open Polynomial Finset

section Alg

variable {F : Type} [Field F] {m : ℕ}

/-- The multiples of a fraction form an `F`-subspace. -/
def mulSub (D : F[X]) (P : Lvm6.Whir.Tup F m) : Submodule F (F[X] × Lvm6.Whir.Tup F m) where
  carrier := {χ | IsMul χ D P}
  zero_mem' := ⟨0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, by ext <;> simp [add_mul]⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    refine ⟨C c * f, ?_⟩
    ext u <;> simp [smul_eq_C_mul, mul_assoc]

/-- Every element of the span of a set of multiples is a multiple. -/
theorem isMul_of_mem_span {K : Set (F[X] × Lvm6.Whir.Tup F m)} {D : F[X]} {P : Lvm6.Whir.Tup F m}
    (h : ∀ χ ∈ K, IsMul χ D P) {χ : F[X] × Lvm6.Whir.Tup F m} (hχ : χ ∈ Submodule.span F K) : IsMul χ D P :=
  (Submodule.span_le (p := mulSub D P)).2 (fun χ hχ ↦ h χ hχ) hχ

/-- **P2** (copied from CN-PRV-A's `readT_monic_rep`, `proofs/ProofsA.lean`). `(f·P_u) /ₘ (f·D) = P_u /ₘ D` when `D` and `f·D` are monic. -/
theorem readT_monic_rep₂ {m : ℕ} (D f : F[X]) (P : Lvm6.Whir.Tup F m) (hD : D.Monic)
    (hfD : (f * D).Monic) : readT (f * D) (fun u ↦ f * P u) = readT D P := by
  funext u
  simp only [readT]
  have hf : f ≠ 0 := by rintro rfl; simp at hfD
  refine (div_modByMonic_unique (P u /ₘ D) (f * (P u %ₘ D)) hfD ⟨?_, ?_⟩).1
  · conv_rhs => rw [← modByMonic_add_div (P u) D]
    ring
  · rw [degree_mul, degree_mul]
    by_cases hr : P u %ₘ D = 0
    · rw [hr, degree_zero, WithBot.add_bot]
      exact WithBot.bot_lt_iff_ne_bot.2 (by
        rw [← degree_mul]; exact degree_ne_bot.2 hfD.ne_zero)
    · have := degree_modByMonic_lt (P u) hD
      have hfb : f.degree ≠ ⊥ := degree_ne_bot.2 hf
      obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hfb
      rw [← ha]
      exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) this

/-- The normalisation of a multiple with `D` monic reads as `(D, P)`. -/
theorem readT_normalize {χ : F[X] × Lvm6.Whir.Tup F m} {D : F[X]} {P : Lvm6.Whir.Tup F m}
    (h : IsMul χ D P) (hD : D.Monic) (h0 : χ.1 ≠ 0) :
    readT (C χ.1.leadingCoeff⁻¹ * χ.1) (fun u ↦ C χ.1.leadingCoeff⁻¹ * χ.2 u) = readT D P := by
  obtain ⟨f, hf⟩ := h
  have hχ1 : χ.1 = f * D := by rw [hf]
  have hχ2 : χ.2 = fun u ↦ f * P u := by rw [hf]
  have hmon : (C χ.1.leadingCoeff⁻¹ * χ.1).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 h0))
  have e1 : C χ.1.leadingCoeff⁻¹ * χ.1 = (C χ.1.leadingCoeff⁻¹ * f) * D := by rw [hχ1, mul_assoc]
  have e2 : (fun u ↦ C χ.1.leadingCoeff⁻¹ * χ.2 u) = fun u ↦ (C χ.1.leadingCoeff⁻¹ * f) * P u := by
    rw [hχ2]; funext u; rw [mul_assoc]
  rw [e2, e1]
  rw [e1] at hmon
  exact readT_monic_rep₂ D _ P hD hmon

/-- A nonzero multiple bounds the reading's degree: if `deg χ.2 u ≤ deg χ.1 + d` then `deg (P_u /ₘ D) ≤ d`. -/
theorem readT_deg_of_mul {χ : F[X] × Lvm6.Whir.Tup F m} {D : F[X]} {P : Lvm6.Whir.Tup F m}
    (h : IsMul χ D P) (hD : D.Monic) (h0 : χ ≠ 0) {d : ℕ} (hd : ∀ u, (χ.2 u).natDegree ≤ χ.1.natDegree + d) :
    ∀ u, (readT D P u).natDegree ≤ d := by
  obtain ⟨f, rfl⟩ := h
  have hf : f ≠ 0 := by rintro rfl; exact h0 (by ext <;> simp)
  intro u
  have hu := hd u
  simp only [readT]
  rw [natDegree_divByMonic _ hD]
  by_cases hP : P u = 0
  · simp [hP]
  · simp only at hu
    rw [natDegree_mul hf hP, natDegree_mul hf hD.ne_zero] at hu
    omega

end Alg

section Sys

open Lvm6.Whir RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters

/-- A solution of a laid-out system with `D = 0` is zero (its lanes vanish on `|S|` points, degree `< |S|`). -/
theorem sys_fst_ne_zero {n m : ℕ} {dom : Fin n ↪ E2} {g : Wd E2 n m} {S : Finset (Fin n)} {nr dD : ℕ}
    {A : ℕ → ℕ → E2} {χ : Polynomial E2 × Tup E2 m} (hχ : χ ∈ SysSet dom g S nr dD A) (h0 : χ ≠ 0) :
    χ.1 ≠ 0 := by
  intro hD
  apply h0
  obtain ⟨-, -, hP⟩ := hχ
  refine Prod.ext hD (funext fun u ↦ ?_)
  obtain ⟨hdeg, hev⟩ := hP u
  show χ.2 u = 0
  by_cases hp : χ.2 u = 0
  · exact hp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (χ.2 u) (S.map dom) (fun y hy ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    rw [hev x hx, hD]; simp
  · rw [Finset.card_map]
    exact (natDegree_lt_iff_degree_lt hp).2 hdeg

end Sys

end Lvm6.Whir.PQ

end

-- ===== module Pipe =====
section

/-! CN-PX (P13): the solver's mathematics over `K = BF64`, coordinate by coordinate.

A system with `K` entries is solved over `K` (`gauss`, first free column, monic kernel polynomial `Dk`); each
`E2` lane `u` splits into its two `K` coordinates `i`, and the reading `P_u /ₘ Dk` is the `E2` combination of the
`K` readings `pipeQ = interp_S(Dk·y_{u,i}) /ₘ Dk`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ

open Polynomial Finset
open Lvm6.Whir RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters

/-- The lift of a `K` polynomial to `E2`. -/
noncomputable abbrev liftK (p : BF64[X]) : E2[X] := p.map (algebraMap BF64 E2)

/-- **A coordinate's reading over `K`**: the interpolant on the nodes `X` of `Dk·y`, divided by `Dk`. -/
noncomputable def pipeQ (Θ : ℕ) (X : ℕ → BF64) (Dk : BF64[X]) (y : ℕ → BF64) : BF64[X] :=
  Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * y k) /ₘ Dk

/-- The interpolant of a coordinate. -/
noncomputable def pipeI (Θ : ℕ) (X : ℕ → BF64) (Dk : BF64[X]) (y : ℕ → BF64) : BF64[X] :=
  Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * y k)

/-- **The `E2` lane** assembled from the two coordinates' interpolants. -/
noncomputable def pipeP (Θ : ℕ) (X : ℕ → BF64) (Dk : BF64[X]) (y : Fin 2 → ℕ → BF64) : E2[X] :=
  ∑ i : Fin 2, liftK (pipeI Θ X Dk (y i)) * C (basisE2 i)

theorem eval_liftK (p : BF64[X]) (x : BF64) : (liftK p).eval (algebraMap BF64 E2 x) = algebraMap BF64 E2 (p.eval x) := by
  simp [liftK, eval_map]

theorem degree_liftK (p : BF64[X]) : (liftK p).degree = p.degree :=
  degree_map _ _

/-- The lane's value at a node is `Dk(x)·z` when the coordinates are those of `z`. -/
theorem eval_pipeP {Θ : ℕ} {X : ℕ → BF64} (hX : Set.InjOn X ↑(range Θ)) (Dk : BF64[X]) {k : ℕ} (hk : k < Θ)
    (z : E2) (y : Fin 2 → ℕ → BF64) (hy : ∀ i, y i k = basisE2.coord i z) :
    (pipeP Θ X Dk y).eval (algebraMap BF64 E2 (X k)) = algebraMap BF64 E2 (Dk.eval (X k)) * z := by
  simp only [pipeP, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_liftK, pipeI]
  have hk' : k ∈ range Θ := mem_range.2 hk
  simp only [Lagrange.eval_interpolate_at_node _ hX hk', hy, map_mul]
  conv_rhs => rw [← basisE2.sum_repr z]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, ← Module.Basis.coord_apply]
  ring

theorem degree_pipeP_lt {Θ : ℕ} {X : ℕ → BF64} (hX : Set.InjOn X ↑(range Θ)) (Dk : BF64[X])
    (y : Fin 2 → ℕ → BF64) : (pipeP Θ X Dk y).degree < Θ := by
  have h : ∀ i : Fin 2, (liftK (pipeI Θ X Dk (y i)) * C (basisE2 i)).degree < Θ := fun i ↦ by
    calc _ ≤ (liftK (pipeI Θ X Dk (y i))).degree + (C (basisE2 i)).degree := degree_mul_le _ _
      _ ≤ (liftK (pipeI Θ X Dk (y i))).degree + 0 := by gcongr; exact degree_C_le
      _ < Θ := by
        rw [add_zero, degree_liftK]
        have := Lagrange.degree_interpolate_lt (fun k ↦ Dk.eval (X k) * y i k) hX
        rwa [card_range] at this
  simp only [pipeP, Fin.sum_univ_two]
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (h 0) (h 1))

/-- **The reading splits by coordinate**: `P /ₘ Dk = Σ_i lift(pipeQ_i)·b_i`. -/
theorem pipeP_divByMonic {Θ : ℕ} (X : ℕ → BF64) {Dk : BF64[X]} (hD : Dk.Monic) (y : Fin 2 → ℕ → BF64) :
    pipeP Θ X Dk y /ₘ liftK Dk = ∑ i : Fin 2, liftK (pipeQ Θ X Dk (y i)) * C (basisE2 i) := by
  have hDl : (liftK Dk).Monic := hD.map _
  refine (div_modByMonic_unique _ (∑ i : Fin 2, liftK (pipeI Θ X Dk (y i) %ₘ Dk) * C (basisE2 i)) hDl
    ⟨?_, ?_⟩).1
  · simp only [pipeP, pipeQ, Fin.sum_univ_two]
    have e : ∀ i : Fin 2, liftK (pipeI Θ X Dk (y i)) =
        liftK (pipeI Θ X Dk (y i) %ₘ Dk) + liftK Dk * liftK (pipeI Θ X Dk (y i) /ₘ Dk) := fun i ↦ by
      conv_lhs => rw [← modByMonic_add_div (pipeI Θ X Dk (y i)) Dk]
      simp [liftK, Polynomial.map_add, Polynomial.map_mul]
    rw [e 0, e 1]; simp only [pipeI]; ring
  · simp only [Fin.sum_univ_two]
    have h : ∀ i : Fin 2, (liftK (pipeI Θ X Dk (y i) %ₘ Dk) * C (basisE2 i)).degree < (liftK Dk).degree :=
      fun i ↦ by
        calc _ ≤ (liftK (pipeI Θ X Dk (y i) %ₘ Dk)).degree + (C (basisE2 i)).degree := degree_mul_le _ _
          _ ≤ (liftK (pipeI Θ X Dk (y i) %ₘ Dk)).degree + 0 := by gcongr; exact degree_C_le
          _ < (liftK Dk).degree := by
            rw [add_zero, degree_liftK, degree_liftK]
            exact degree_modByMonic_lt _ hD
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (h 0) (h 1))

/-! ## The `K` system and its first-free kernel polynomial -/

/-- The lift of a `K` matrix. -/
noncomputable abbrev liftA (A : ℕ → ℕ → BF64) : ℕ → ℕ → E2 := fun i j ↦ algebraMap BF64 E2 (A i j)

/-- **The solver's denominator**: the kernel polynomial of the first free column after elimination. -/
noncomputable def gaussD (N nr : ℕ) (A : ℕ → ℕ → BF64) : BF64[X] :=
  Gauss.polyOf N (Gauss.kerVec N (Gauss.gauss N A nr) ((Gauss.firstFree N (Gauss.gauss N A nr)).getD 0))

theorem gaussD_spec (N nr : ℕ) (A : ℕ → ℕ → BF64)
    (h : ∃ c : ℕ → BF64, (∃ j < N, c j ≠ 0) ∧ ∀ i < nr, Gauss.dot N (A i) c = 0) :
    (gaussD N nr A).Monic ∧ (gaussD N nr A).natDegree < N ∧
      ∀ i < nr, ∑ j ∈ range N, A i j * (gaussD N nr A).coeff j = 0 := by
  obtain ⟨j₀, hff, hj₀, -, hker⟩ := Gauss.gauss_ker N nr A h
  have e : gaussD N nr A = Gauss.polyOf N (Gauss.kerVec N (Gauss.gauss N A nr) j₀) := by
    rw [gaussD, hff, Option.getD_some]
  obtain ⟨hm, hd⟩ := Gauss.kerPoly_monic (Gauss.ech_gauss N A nr) hj₀
  rw [e]
  refine ⟨hm, by rw [hd]; exact hj₀, fun i hi ↦ ?_⟩
  rw [← hker i hi, Gauss.dot]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Gauss.coeff_polyOf, if_pos (mem_range.1 hj)]

theorem coord_lift_mul (i : Fin 2) (a : BF64) (z : E2) :
    basisE2.coord i (algebraMap BF64 E2 a * z) = a * basisE2.coord i z := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coord_comb (a : Fin 2 → BF64) (i : Fin 2) :
    basisE2.coord i (∑ j : Fin 2, algebraMap BF64 E2 (a j) * basisE2 j) = a i := by
  have : (∑ j : Fin 2, algebraMap BF64 E2 (a j) * basisE2 j) = ∑ j : Fin 2, a j • basisE2 j := by
    simp only [Algebra.smul_def]
  rw [this, Module.Basis.coord_apply, Module.Basis.repr_sum_self]

/-- An `E2` solution of a `K` system gives a nonzero `K` solution. -/
theorem kSol_of_sys {n m : ℕ} {dom : Fin n ↪ E2} {g : Wd E2 n m} {S : Finset (Fin n)} {nr dD : ℕ}
    {A : ℕ → ℕ → BF64} {χ : E2[X] × Tup E2 m} (hχ : χ ∈ SysSet dom g S nr dD (liftA A)) (h0 : χ ≠ 0) :
    ∃ c : ℕ → BF64, (∃ j < dD + 1, c j ≠ 0) ∧ ∀ i < nr, Gauss.dot (dD + 1) (A i) c = 0 := by
  have hD := sys_fst_ne_zero hχ h0
  have hlc : χ.1.coeff χ.1.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hD
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, basisE2.coord i (χ.1.coeff χ.1.natDegree) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hlc
    rw [← basisE2.sum_repr (χ.1.coeff χ.1.natDegree)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Module.Basis.coord_apply, hc i, zero_smul]
  refine ⟨fun j ↦ basisE2.coord i (χ.1.coeff j), ⟨_, by have := hχ.1; omega, hi⟩, fun r hr ↦ ?_⟩
  have h := congrArg (basisE2.coord i) (hχ.2.1 r hr)
  rw [map_sum, map_zero] at h
  rw [Gauss.dot, ← h]
  exact Finset.sum_congr rfl fun j _ ↦ (coord_lift_mul i _ _).symm

/-! ## The solver's mathematics: the system's solution and its reading -/

/-- The lanes' coordinates at the nodes. -/
noncomputable def laneY {n m : ℕ} (g : Wd E2 n m) (xs : ℕ → Fin n) (u : Fin m → Bool) : Fin 2 → ℕ → BF64 :=
  fun i k ↦ basisE2.coord i (g u (xs k))

/-- **The pipeline's element** of the system: `(Dk, interpolants)`. -/
noncomputable def pipeχ {n m : ℕ} (Θ : ℕ) (X : ℕ → BF64) (Dk : BF64[X]) (g : Wd E2 n m) (xs : ℕ → Fin n) :
    E2[X] × Tup E2 m :=
  (liftK Dk, fun u ↦ pipeP Θ X Dk (laneY g xs u))

theorem injOn_X {n : ℕ} {dom : Fin n ↪ E2} {Θ : ℕ} {X : ℕ → BF64} {xs : ℕ → Fin n}
    (hX : ∀ k < Θ, algebraMap BF64 E2 (X k) = dom (xs k)) (hS : ((range Θ).image xs).card = Θ) :
    Set.InjOn X ↑(range Θ) := by
  have hinj : Set.InjOn xs ↑(range Θ) := Finset.card_image_iff.1 (by rw [hS, card_range])
  intro a ha b hb hab
  have ha' := mem_range.1 ha; have hb' := mem_range.1 hb
  apply hinj ha hb
  apply dom.injective
  rw [← hX a ha', ← hX b hb', hab]

/-- **The pipeline solves the system**: `(Dk, interpolants)` is a nonzero solution with `Dk` monic. -/
theorem pipe_mem {n m : ℕ} {dom : Fin n ↪ E2} {g : Wd E2 n m} {nr dD Θ : ℕ} (A : ℕ → ℕ → BF64)
    (X : ℕ → BF64) (xs : ℕ → Fin n) (hX : ∀ k < Θ, algebraMap BF64 E2 (X k) = dom (xs k))
    (hS : ((range Θ).image xs).card = Θ)
    (hnz : ∃ χ ∈ SysSet dom g ((range Θ).image xs) nr dD (liftA A), χ ≠ 0) :
    pipeχ Θ X (gaussD (dD + 1) nr A) g xs ∈ SysSet dom g ((range Θ).image xs) nr dD (liftA A) ∧
      pipeχ Θ X (gaussD (dD + 1) nr A) g xs ≠ 0 ∧ (gaussD (dD + 1) nr A).Monic := by
  obtain ⟨χ, hχ, h0⟩ := hnz
  obtain ⟨hm, hdeg, hA⟩ := gaussD_spec (dD + 1) nr A (kSol_of_sys hχ h0)
  have hXi := injOn_X hX hS
  set Dk := gaussD (dD + 1) nr A
  refine ⟨⟨?_, fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩, fun h ↦ ?_, hm⟩
  · simp only [pipeχ, liftK, natDegree_map]; omega
  · have := congrArg (algebraMap BF64 E2) (hA i hi)
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pipeχ, liftK, coeff_map]
  · rw [hS]; exact degree_pipeP_lt hXi Dk _
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have hk' := mem_range.1 hk
    simp only [pipeχ]
    rw [← hX k hk', eval_pipeP hXi Dk hk' (g u (xs k)) _ (fun i ↦ rfl), eval_liftK]
  · have := congrArg Prod.fst h
    simp only [pipeχ, Prod.fst_zero, liftK] at this
    exact hm.ne_zero (Polynomial.map_injective _ (algebraMap BF64 E2).injective (by rw [this, Polynomial.map_zero]))

/-! ## P13 reduced to a machine statement over `K` -/

theorem pipeQ_congr {Θ : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {y y' : ℕ → BF64} (h : ∀ k < Θ, y k = y' k) :
    pipeQ Θ X Dk y = pipeQ Θ X Dk y' := by
  have e : ∀ k ∈ range Θ, (fun k ↦ Dk.eval (X k) * y k) k = (fun k ↦ Dk.eval (X k) * y' k) k :=
    fun k hk ↦ by simp only [h k (mem_range.1 hk)]
  exact congrArg (· /ₘ Dk) (Lagrange.interpolate_eq_of_values_eq_on _ _ e)

theorem novM_lift (x : ℕ) :
    liftK (Lvm.Nb.novM (M := BF64) Lvm6.Subfield32.point x) = Lvm.Nb.novM (M := E2) Lvm6.Subfield32.point x := by
  simp only [liftK, Lvm.Nb.novM, Polynomial.map_map]
  congr 1

/-- The coordinates of an `E2` combination of lifted `K` polynomials are bounded by its degree. -/
theorem natDegree_coord_le {q : Fin 2 → BF64[X]} {d : ℕ}
    (h : (∑ i : Fin 2, liftK (q i) * C (basisE2 i)).natDegree ≤ d) (i : Fin 2) : (q i).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  intro N hN
  have h1 := h N hN
  simp only [finsetSum_coeff, coeff_mul_C, liftK, coeff_map] at h1
  have h2 := congrArg (basisE2.coord i) h1
  rw [map_zero] at h2
  rw [← coord_comb (fun j ↦ (q j).coeff N) i, ← h2]

/-- **The solver's machine statement over `K`** (P13's remaining obligation, no `E2` and no protocol content):
from a `K` system at `mA`, `Θ` distinct nodes at `mX` and `C` coordinates of values at `mY` (coordinate `c` at
`mY + Θ·c`), whose system has a nonzero solution and whose readings `pipeQ` (interpolate `Dk·y` on the nodes,
divide by the first-free kernel polynomial `Dk`) have degree `≤ d2`, `x2` writes their novel-basis coefficients at
`L2`'s columns, keeps `Inv` and the output, and leaves the cells `[regs, lo)`. -/
def SolveSpecK (x2 : XIR) (lay : X2Lay) (Θ nC d2 : ℕ) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (A : ℕ → ℕ → BF64) (X : ℕ → BF64) (Y : ℕ → ℕ → BF64),
    Inv s.M → 2 ^ 34 ≤ s.M.size →
    (∀ i < lay.nr, ∀ j ≤ lay.dD, rdK s.M (lay.mA + (lay.dD + 1) * i + j) = A i j) →
    (∀ k < Θ, rdK s.M (lay.mX + k) = X k) →
    (∀ c < nC, ∀ k < Θ, rdK s.M (lay.mY + Θ * c + k) = Y c k) →
    Set.InjOn X ↑(range Θ) →
    (∃ v : ℕ → BF64, (∃ j < lay.dD + 1, v j ≠ 0) ∧ ∀ i < lay.nr, Gauss.dot (lay.dD + 1) (A i) v = 0) →
    (∀ c < nC, (pipeQ Θ X (gaussD (lay.dD + 1) lay.nr A) (Y c)).natDegree ≤ d2) →
    ∃ cf : ℕ → ℕ → BF64,
      (∀ c < nC, pipeQ Θ X (gaussD (lay.dD + 1) lay.nr A) (Y c) =
        ∑ x : Fin (d2 + 1), C (cf c x) * Lvm.Nb.novM (M := BF64) Lvm6.Subfield32.point x) ∧
      (∀ c < nC, ∀ x < d2 + 1, rdK (semXIR I x2 s).M (lay.L2.colB + lay.L2.str * c + x) = cf c x) ∧
      Inv (semXIR I x2 s).M ∧ (semXIR I x2 s).o = s.o ∧
      ∀ x, regs ≤ x → x < lay.lo → rd (semXIR I x2 s).M x = rd s.M x

variable {WI : WtIface E2}

/-- **P13 from the machine statement over `K`**: `SolveSpecK` gives `X2StepF` at `In2PQ`, for a named array whose
`post` is the identity and an output degree `d2 ≥ dc + r₀`. -/
theorem x2StepF_of_solveK {n ℓ ks : ℕ} (I : Array RecursionFast.Word) (x2 : XIR) (lay : X2Lay) (d2 nO : ℕ)
    (V : FinPQ WI n ℓ ks) (hpost : V.N.post = id) (hd : V.N.dc + V.N.r₀ ≤ d2)
    (hS : SolveSpecK x2 lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2) :
    X2StepF I x2 lay.L2 d2 nO lay.lo V (In2PQ V lay) := by
  intro s g S K hIn _ hSc hnz D P hD hPB hmul
  obtain ⟨hI, hsz, A, xs, hA, hSe, hX, hY, hspan⟩ := hIn
  subst hSe
  set Θ := V.N.Θ
  set X : ℕ → BF64 := fun k ↦ rdK s.M (lay.mX + k)
  set Y : ℕ → ℕ → BF64 := fun c k ↦ rdK s.M (lay.mY + Θ * c + k)
  have hXi : Set.InjOn X ↑(range Θ) := injOn_X hX hSc
  have hspan' : ∀ χ, χ ∈ SysSet V.N.dom g ((range Θ).image xs) lay.nr lay.dD (liftA A) ↔
      χ ∈ Submodule.span E2 K := fun χ ↦ by
    rw [← SetLike.mem_coe, hspan]
  obtain ⟨χ₀, hχ₀, hχ₀0⟩ := hnz
  have hnzS : ∃ χ ∈ SysSet V.N.dom g ((range Θ).image xs) lay.nr lay.dD (liftA A), χ ≠ 0 :=
    ⟨χ₀, (hspan' χ₀).2 (Submodule.subset_span hχ₀), hχ₀0⟩
  obtain ⟨hmem, -, hm⟩ := pipe_mem A X xs hX hSc hnzS
  set Dk := gaussD (lay.dD + 1) lay.nr A
  have hmulχ : IsMul (pipeχ Θ X Dk g xs) D P := isMul_of_mem_span hmul ((hspan' _).1 hmem)
  -- the reading of the pipeline's element is the named reading
  have hread : readT (liftK Dk) (fun u ↦ pipeP Θ X Dk (laneY g xs u)) = readT D P := by
    obtain ⟨f, hf⟩ := hmulχ
    have h1 : liftK Dk = f * D := congrArg Prod.fst hf
    have h2 : (fun u ↦ pipeP Θ X Dk (laneY g xs u)) = fun u ↦ f * P u := congrArg Prod.snd hf
    rw [h2, h1]
    exact readT_monic_rep₂ D f P hD (h1 ▸ hm.map _)
  have hsplit : ∀ u, readT D P u = ∑ i : Fin 2, liftK (pipeQ Θ X Dk (laneY g xs u i)) * C (basisE2 i) :=
    fun u ↦ by rw [← hread]; exact pipeP_divByMonic X hm _
  have hrd : ∀ u, (readT D P u).natDegree ≤ d2 := fun u ↦ by
    simp only [readT]
    rw [natDegree_divByMonic _ hD]
    have := hPB.2 u
    omega
  -- the coordinates
  have hYl : ∀ u (i : Fin 2), ∀ k < Θ, Y (2 * LeanVM.Protocol.Whir.bitsToNat u + i) k = laneY g xs u i k :=
    fun u i k hk ↦ hY k hk u i
  have hdeg : ∀ c < 2 * 2 ^ (0 + ℓ), (pipeQ Θ X Dk (Y c)).natDegree ≤ d2 := by
    intro c hc
    have hb : LeanVM.Protocol.Whir.bitsToNat (Lvm6.X.laneOf (0 + ℓ) (c / 2)) = c / 2 := by
      rw [Lvm6.X.bitsToNat_laneOf]; exact Nat.mod_eq_of_lt (by omega)
    have hi : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
    set u := Lvm6.X.laneOf (0 + ℓ) (c / 2)
    have hc'' : 2 * LeanVM.Protocol.Whir.bitsToNat u + ((⟨c % 2, hi⟩ : Fin 2) : ℕ) = c := by
      rw [hb]; show 2 * (c / 2) + c % 2 = c; omega
    rw [pipeQ_congr (y' := laneY g xs u ⟨c % 2, hi⟩) (fun k hk ↦ by have := hYl u ⟨c % 2, hi⟩ k hk; rwa [hc''] at this)]
    refine natDegree_coord_le (q := fun i ↦ pipeQ Θ X Dk (laneY g xs u i)) ?_ _
    rw [← hsplit]; exact hrd _
  obtain ⟨cf, hcf, hmemo, hI', hO, hF⟩ := hS I s A X Y hI hsz hA (fun k _ ↦ rfl) (fun c _ k _ ↦ rfl) hXi
    (kSol_of_sys (χ := χ₀) ((hspan' χ₀).2 (Submodule.subset_span hχ₀)) hχ₀0) hdeg
  refine ⟨?_, hI', hO, hF⟩
  rw [hpost]
  refine ⟨fun u x ↦ ∑ i : Fin 2, algebraMap BF64 E2 (cf (2 * LeanVM.Protocol.Whir.bitsToNat u + i) x) * basisE2 i,
    fun u ↦ ?_, fun u i _ x hx ↦ ?_⟩
  · show readT D P u = _
    rw [hsplit u]
    have hc : ∀ i : Fin 2, 2 * LeanVM.Protocol.Whir.bitsToNat u + (i : ℕ) < 2 * 2 ^ (0 + ℓ) := fun i ↦ by
      have := LeanVM.Protocol.Whir.bitsToNat_lt u; have := i.2; omega
    have e : ∀ i : Fin 2, pipeQ Θ X Dk (laneY g xs u i) = ∑ x : Fin (d2 + 1),
        C (cf (2 * LeanVM.Protocol.Whir.bitsToNat u + i) x) * Lvm.Nb.novM (M := BF64) Lvm6.Subfield32.point x :=
      fun i ↦ by rw [← pipeQ_congr (fun k hk ↦ hYl u i k hk)]; exact hcf _ (hc i)
    have hl : ∀ a : ℕ → BF64, liftK (∑ x : Fin (d2 + 1), C (a x) * Lvm.Nb.novM (M := BF64) Lvm6.Subfield32.point x) =
        ∑ x : Fin (d2 + 1), C (algebraMap BF64 E2 (a x)) * Lvm.Nb.novM (M := E2) Lvm6.Subfield32.point x := by
      intro a
      rw [liftK, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, ← novM_lift]
    simp only [e, hl, Fin.sum_univ_two, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [C_add, C_mul]
    ring
  · rw [coord_comb (fun i' ↦ cf (2 * LeanVM.Protocol.Whir.bitsToNat u + i') x) i]
    exact (hmemo _ (by have := LeanVM.Protocol.Whir.bitsToNat_lt u; have := i.2; omega) x hx)

end Lvm6.Whir.PQ


end

-- ===== module X13Defs =====
section

/-! CN-X13 (P13): shared definitions of the solver `x2`'s second linear system. -/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.X13

open Polynomial Finset

/-- The novel basis polynomial `X_x` over `K = BF64` on the leader's domain `point`. -/
noncomputable abbrev nov (x : ℕ) : BF64[X] := Lvm.Nb.novelX Lvm6.Subfield32.point x

/-- **The second system's matrix** (row `k < Θ`, column `j`): with `δ = deg Dk`,
* columns `j ≤ d2` (the quotient's novel coefficients): `Dk(X k)·X_j(X k)` if `j + δ < Θ`, else `0`;
* columns `d2 + 1 + i`, `i < dD` (the remainder's novel coefficients): `X_i(X k)` if `i < δ`, else `0`;
* columns `d2 + 1 + dD + c` (the right-hand sides): `Dk(X k)·Y c k`. -/
noncomputable def A2f (Θ d2 dD : ℕ) (X : ℕ → BF64) (Dk : BF64[X]) (Y : ℕ → ℕ → BF64) (k j : ℕ) : BF64 :=
  if j ≤ d2 then (if j + Dk.natDegree < Θ then Dk.eval (X k) * (nov j).eval (X k) else 0)
  else if j < d2 + 1 + dD then
    (if j - (d2 + 1) < Dk.natDegree then (nov (j - (d2 + 1))).eval (X k) else 0)
  else Dk.eval (X k) * Y (j - (d2 + 1 + dD)) k

end Lvm6.Whir.PQ.X13

namespace Lvm6.Whir.PQ.X13
/-- The register holding `δ = deg Dk` (written by the main program, read by `buildIR`). -/
def rDelta : ℕ := 140
end Lvm6.Whir.PQ.X13

end

-- ===== module Build =====
section
/-! CN-X13b (P13): `buildIR`, the extractor block that writes the rows of `A2f` (one node `k` at a
time: `y = X k`, `e = Dk(y)` as a sum of powers, the novel-basis table `tab[x] = X_x(y)`,
`x < 512`, by the doubling recursion, then the row), and `buildIR_sem'`: what it computes.

`buildIR_sem'` is `BuildStmt.lean`'s `buildIR_sem` plus one hypothesis `hRr`: the input cells
(`Dk`'s coefficients, `X`, `Y`) are heap cells (`regs ≤ x`). Without it the inputs may sit in the
registers the program writes (`4 … 11`, `100 … 139`), and the statement fails for this program.

Registers written: `4 … 11` (the compiler's `cTmp` and the field routines' scratch), `100 … 126`.
Heap written: the rows `[a2B, a2B + N2·Θ)` and the table `[tabB, tabB + 512)`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Lvm6.Whir.PQ.X13
open Polynomial Finset RecursionFast Lvm.X
open Lvm6.Subfield32.Machine (copyPoint)

/-! ## Registers -/
def rNc : ℕ := 100
def rNn : ℕ := 101
def rPX : ℕ := 102
def rPY : ℕ := 103
def rD : ℕ := 104
def rY : ℕ := 105
def rE : ℕ := 106
def rPw : ℕ := 107
def rT : ℕ := 108
def rC : ℕ := 110
def rCn : ℕ := 111
def rP : ℕ := 112
def rW : ℕ := 113
def rWd : ℕ := 114
def rA : ℕ := 115
def rPt : ℕ := 116
def rPv : ℕ := 117
def rH : ℕ := 118
def rIv : ℕ := 119
def rQ : ℕ := 120
def rJ : ℕ := 121
def rF : ℕ := 122
def rTh : ℕ := 123
def rV : ℕ := 126

/-! ## The program -/

/-- One term of `Dk(y)`: `e += c_j·pw`, `pw *= y`, `p += 1`. -/
def evalBody : XIR :=
  .seq (.load rT rP) (.seq (mulK rT rT rPw) (.seq (addK rE rE rT) (.seq (mulK rPw rPw rY)
    (.blk [.op .add rP rP cOne]))))

/-- `e := Dk(y)` from the coefficients at `dB`. -/
def evalIR (dD dB : ℕ) : XIR :=
  .seq (.blk [.const rE 0, .const rPw 1, .const rP (toWord dB), .const rCn (toWord (dD + 1))])
    (.loopK rC rCn (toWord (dD + 1)) evalBody)

/-- One factor of `W_v(y)` and of `W_v(pt 2^v)`. -/
def wBody : XIR :=
  .seq (copyPoint rPt rA) (.seq (addK rT rY rPt) (.seq (mulK rW rW rT) (.seq (addK rT rPv rPt)
    (.seq (mulK rWd rWd rT) (.blk [.op .add rA rA cOne])))))

/-- `rH := Ŵ_v(y)`. -/
def wIR (v : ℕ) : XIR :=
  .seq (.blk [.const rW 1, .const rWd 1, .const rA (toWord (2 ^ v))])
    (.seq (copyPoint rPv rA)
      (.seq (.blk [.const rA 0, .const rCn (toWord (2 ^ v))])
        (.seq (.loopK rC rCn (toWord (2 ^ v)) wBody) (.seq (invK rIv rWd) (mulK rH rW rIv)))))

/-- `tab[q] := tab[p]·Ŵ`. -/
def fillBody : XIR :=
  .seq (.load rT rP) (.seq (mulK rV rT rH) (.seq (.store rQ rV)
    (.blk [.op .add rP rP cOne, .op .add rQ rQ cOne])))

/-- `tab[2^v + x] := tab[x]·Ŵ_v(y)`, `x < 2^v`. -/
def fillIR (v tabB : ℕ) : XIR :=
  .seq (.blk [.const rP (toWord tabB), .const rQ (toWord (tabB + 2 ^ v)), .const rCn (toWord (2 ^ v))])
    (.loopK rC rCn (toWord (2 ^ v)) fillBody)

/-- Stage `v` of the table. -/
def stage (tabB v : ℕ) : XIR := .seq (wIR v) (fillIR v tabB)

/-- The stages `< v`. -/
def stages (tabB : ℕ) : ℕ → XIR
  | 0 => .blk []
  | v + 1 => .seq (stages tabB v) (stage tabB v)

/-- The table `tab[x] = X_x(y)`, `x < 512`. -/
def tabIR (tabB : ℕ) : XIR :=
  .seq (.blk [.const rV 1, .const rQ (toWord tabB)]) (.seq (.store rQ rV) (stages tabB 9))

/-- Columns `j ≤ d2`. -/
def body1 : XIR :=
  .seq (.blk [.op .add rT rJ rDelta, .op .ltu rF rT rTh])
    (.seq (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0]))
      (.seq (.store rD rV) (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne])))

/-- Columns `d2 + 1 + i`, `i < dD`. -/
def body2 : XIR :=
  .seq (.blk [.op .ltu rF rJ rDelta])
    (.seq (.ite rF (.load rV rP) (.blk [.const rV 0]))
      (.seq (.store rD rV) (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne])))

/-- Columns `d2 + 1 + dD + c`, `c < nC`. -/
def body3 : XIR :=
  .seq (.load rT rP) (.seq (mulK rV rE rT) (.seq (.store rD rV)
    (.blk [.op .add rP rP rTh, .op .add rD rD cOne])))

def seg1 (d2 tabB : ℕ) : XIR :=
  .seq (.blk [.const rJ 0, .const rP (toWord tabB), .const rCn (toWord (d2 + 1))])
    (.loopK rC rCn (toWord (d2 + 1)) body1)

def seg2 (dD tabB : ℕ) : XIR :=
  .seq (.blk [.const rJ 0, .const rP (toWord tabB), .const rCn (toWord dD)])
    (.loopK rC rCn (toWord dD) body2)

def seg3 (nC : ℕ) : XIR :=
  .seq (.blk [.op .or rP rPY rPY, .const rCn (toWord nC)]) (.loopK rC rCn (toWord nC) body3)

/-- One node `k`: `y`, `e`, the table, the row. -/
def nodeIR (d2 dD nC dB tabB : ℕ) : XIR :=
  .seq (.load rY rPX) (.seq (evalIR dD dB) (.seq (tabIR tabB)
    (.seq (seg1 d2 tabB) (.seq (seg2 dD tabB) (.seq (seg3 nC)
      (.blk [.op .add rPX rPX cOne, .op .add rPY rPY cOne]))))))


/-- **The program**: for each node `k < Θ`, row `k` of `A2f` at `a2B + N2·k`. -/
def buildIR (Θ d2 dD nC dB mX mY a2B tabB : ℕ) : XIR :=
  .seq (.blk [.const rNn (toWord Θ), .const rPX (toWord mX), .const rPY (toWord mY),
      .const rD (toWord a2B), .const rTh (toWord Θ)])
    (.loopK rNc rNn (toWord Θ) (nodeIR d2 dD nC dB tabB))

/-! ## Generic helpers -/



attribute [local irreducible] entryK storeM

/-- The registers the program may write. -/
def Wr (x : ℕ) : Prop := x < 12 ∨ (100 ≤ x ∧ x < 140)

/-- **A `loopK` by an invariant on the memory** that ignores the counter and `cTmp`. -/
theorem loopK_inv (I : Array Word) {c n K : ℕ} (b : XIR) (hb : WF b) (P : ℕ → Mem → Prop)
    (s : St) (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (hP : ∀ j M M', (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → P j M →
      P j M')
    (h0 : P 0 s.M)
    (hstep : ∀ j (s' : St), j < K → Inv s'.M → P j s'.M → P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M := by
  have := loopK_run I b (fun j (s' : St) => Inv s'.M ∧ P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc, hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s' : St) hj ⟨h1, h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by omega),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2, this.1⟩

open Lvm6.Subfield32.Machine in
theorem lok_basis (r : ℕ) (hr : r < regs) : ∀ gs, LoK (basisCode r gs)
  | [] => by simp [basisCode, LoK]
  | g :: gs => ⟨fun p hp => by
      simp only [shearCode, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [regs] at hr
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prim.dst, regs] <;> omega,
    lok_basis r hr gs⟩

open Lvm6.Subfield32.Machine in
theorem noLoopT_basis (r : ℕ) : ∀ gs, NoLoopT (basisCode r gs)
  | [] => by simp [basisCode, NoLoopT]
  | g :: gs => ⟨trivial, noLoopT_basis r gs⟩

open Lvm6.Subfield32.Machine in
theorem hasOutF_basis (r : ℕ) : ∀ gs, Lvm6.FD.hasOutF (basisCode r gs) = false
  | [] => rfl
  | g :: gs => by simp [basisCode, Lvm6.FD.hasOutF, hasOutF_basis r gs]

theorem lok_copyPoint (d b : ℕ) (hd : d < regs) : LoK (copyPoint d b) :=
  ⟨fun p hp => by simp at hp; subst hp; exact hd, lok_basis d hd _⟩

theorem noLoopT_copyPoint (d b : ℕ) : NoLoopT (copyPoint d b) := ⟨trivial, noLoopT_basis d _⟩

theorem hasOutF_copyPoint (d b : ℕ) : Lvm6.FD.hasOutF (copyPoint d b) = false := by
  simp [copyPoint, Lvm6.FD.hasOutF, hasOutF_basis]

theorem writes_copyPoint {d b q : ℕ} (h : Writes (copyPoint d b) q) : q = d ∨ q = 7 ∨ q = 8 := by
  rcases h with h | h
  · obtain ⟨p, hp, he⟩ := h; simp at hp; subst hp; simp [Prim.dst] at he; omega
  · by_contra hc; push Not at hc
    exact Lvm6.Subfield32.Machine.basis_no_write d q hc.1 hc.2.1 hc.2.2 _ h

theorem writes_invK {d a q : ℕ} (h : Writes (invK d a) q) : q = d ∨ (5 ≤ q ∧ q < 12) := by
  obtain ⟨p, hp, he⟩ := h
  have := invKC_dst d a p hp; omega

theorem lok_invK (d a : ℕ) (hd : d < regs) : LoK (invK d a) := fun p hp => by
  have := invKC_dst d a p hp; simp [regs] at *; omega

theorem lok_mulK (d a b : ℕ) (hd : d < regs) : LoK (mulK d a b) := fun p hp => by
  have := mulKC_dst d a b p hp; simp [regs] at *; omega

theorem notw_copyPoint {d b q : ℕ} (h1 : q ≠ d) (h2 : q ≠ 7) (h3 : q ≠ 8) :
    Writes (copyPoint d b) q ↔ False :=
  ⟨fun h => by rcases writes_copyPoint h with h | h | h <;> contradiction, False.elim⟩

theorem notw_invK {d a q : ℕ} (h1 : q ≠ d) (h2 : q < 5 ∨ 12 ≤ q) : Writes (invK d a) q ↔ False :=
  ⟨fun h => by rcases writes_invK h with h | h <;> omega, False.elim⟩



/-! ## Well formed, no `loopT`, no output -/

theorem wf_copyPoint' (d b : ℕ) (hd : 8 < d) : WF (copyPoint d b) :=
  Lvm6.Subfield32.Machine.copyPoint_wf d b hd

theorem wf_evalIR (dD dB : ℕ) : WF (evalIR dD dB) := by
  simp +decide [evalIR, evalBody, WF, Writes, mulKC, redC, mulK, addK, Prim.dst, rE, rPw, rP, rCn, rC, rT, rY,
    cTmp, regs, cOne]

theorem wf_stage (tabB v : ℕ) : WF (stage tabB v) := by
  simp +decide [stage, wIR, fillIR, wBody, fillBody, WF, Writes, mulKC, redC, Prim.dst, rW, rWd,
    rA, rPv, rPt, rH, rIv, rP, rQ, rV, rCn, rC, rT, rY, cTmp, regs, cOne, mulK, addK, wf_copyPoint',
    wf_invK, notw_copyPoint]

theorem wf_stages (tabB : ℕ) : ∀ v, WF (stages tabB v)
  | 0 => by simp [stages, WF]
  | v + 1 => ⟨wf_stages tabB v, wf_stage tabB v⟩

theorem wf_tabIR (tabB : ℕ) : WF (tabIR tabB) := by
  refine ⟨?_, ?_, wf_stages tabB 9⟩
  · simp +decide [WF, Prim.dst, rV, rQ]
  · simp +decide [WF, rQ, cTmp]

theorem wf_nodeIR (d2 dD nC dB tabB : ℕ) : WF (nodeIR d2 dD nC dB tabB) := by
  refine ⟨by simp +decide [WF, rY], wf_evalIR dD dB, wf_tabIR tabB, ?_, ?_, ?_, ?_⟩
  · simp +decide [seg1, body1, WF, Writes, mulKC, redC, Prim.dst, rJ, rP, rCn, rC, rT, rF, rV, rD,
      rE, cTmp, regs, mulK]
  · simp +decide [seg2, body2, WF, Writes, Prim.dst, rJ, rP, rCn, rC, rF, rV, rD, cTmp, regs]
  · simp +decide [seg3, body3, WF, Writes, mulKC, redC, Prim.dst, rP, rCn, rC, rT, rV, rD, rPY,
      rE, cTmp, regs, mulK]
  · simp +decide [WF, Prim.dst, rPX, rPY]

/-- The registers the table writes. -/
abbrev StW (q : ℕ) : Prop := q < 12 ∨ q = 108 ∨ (110 ≤ q ∧ q ≤ 120) ∨ q = 126

theorem writes_stage {tabB v q : ℕ} (h : Writes (stage tabB v) q) : StW q := by
  by_contra hn
  simp only [StW, not_or, not_and, not_lt, not_le] at hn
  simp (disch := omega) only [stage, wIR, fillIR, wBody, fillBody, Writes, mulK, addK, mulKC, redC,
    List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil,
    exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, notw_copyPoint, notw_invK, rW, rWd, rA, rPv, rPt, rH, rIv, rP, rQ,
    rV, rCn, rC, rT, rY, cTmp] at h
  omega

theorem writes_stages {tabB q : ℕ} : ∀ {v}, Writes (stages tabB v) q → StW q
  | 0, h => by obtain ⟨p, hp, _⟩ := h; simp at hp
  | v + 1, h => h.elim writes_stages writes_stage

theorem notw_tabIR {tabB q : ℕ} (h : ¬ StW q) : Writes (tabIR tabB) q ↔ False := by
  refine ⟨fun hw => h ?_, False.elim⟩
  rcases hw with ⟨p, hp, he⟩ | hw | hw
  · simp at hp; rcases hp with rfl | rfl <;> simp [Prim.dst, rV, rQ] at he <;> omega
  · simp [Writes, cTmp] at hw; omega
  · exact writes_stages hw


/- `¬ Writes P r` for concrete code and registers. -/
-- (tactic `notw` expanded in place at its uses)

/-! ## Steps -/

section Steps
variable (I : Array Word) (s : St)

theorem mulK_step (hM : Inv s.M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < regs) (ha : 9 ≤ a)
    (hb : 9 ≤ b) :
    rdK (semXIR I (mulK d a b) s).M d = rdK s.M a * rdK s.M b ∧
    (∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ d → rd (semXIR I (mulK d a b) s).M i = rd s.M i) ∧
    Inv (semXIR I (mulK d a b) s).M :=
  ⟨mulK_sem hM hd hd' ha hb, fun i h1 h2 => by rw [mulK, sem_blk]; exact mulKC_frame _ _ _ h1 h2 _,
    inv_sem I (wf_mulK d a b (by omega)) hM⟩

theorem addK_step (hM : Inv s.M) {d a b : ℕ} (hd : 4 ≤ d) (hd' : d < regs) :
    rdK (semXIR I (addK d a b) s).M d = rdK s.M a + rdK s.M b ∧
    (∀ i, i ≠ d → rd (semXIR I (addK d a b) s).M i = rd s.M i) ∧
    Inv (semXIR I (addK d a b) s).M :=
  ⟨addK_sem hM hd', fun i h => by
    rw [addK, sem_blk]; exact rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm h) _,
    inv_sem I (wf_addK d a b hd) hM⟩

theorem invK_step (hM : Inv s.M) {d a : ℕ} (hd : 12 ≤ d) (hd' : d < regs) :
    rdK (semXIR I (invK d a) s).M d = (rdK s.M a)⁻¹ ∧
    (∀ i, (i < 5 ∨ 12 ≤ i) → i ≠ d → rd (semXIR I (invK d a) s).M i = rd s.M i) ∧
    Inv (semXIR I (invK d a) s).M :=
  ⟨invK_sem hM hd hd', fun i h1 h2 => by rw [invK, sem_blk]; exact invKC_frame _ _ h1 h2 _,
    inv_sem I (wf_invK d a (by omega)) hM⟩

theorem copyPoint_step (hM : Inv s.M) {d b : ℕ} (hd : 8 < d) (hd' : d < regs) :
    rdK (semXIR I (copyPoint d b) s).M d = Lvm6.Subfield32.point (rd s.M b).toNat ∧
    (∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ d → rd (semXIR I (copyPoint d b) s).M i = rd s.M i) ∧
    Inv (semXIR I (copyPoint d b) s).M :=
  ⟨congrArg wK (Lvm6.Subfield32.Machine.copyPoint_eq d b hd hd' I s hM),
    fun i h1 h2 => Lvm6.Subfield32.Machine.copyPoint_frame d b i hd hd' h1 h2 I s hM,
    inv_sem I (wf_copyPoint' d b hd) hM⟩

/-- A one-statement block `d := a + b` on small numbers. -/
theorem add_step (hM : Inv s.M) {d a b x y : ℕ} (hd : 4 ≤ d) (hd' : d < regs)
    (ha : rd s.M a = toWord x) (hb : rd s.M b = toWord y) :
    rd (semXIR I (.blk [.op .add d a b]) s).M d = toWord (x + y) ∧
    (∀ i, i ≠ d → rd (semXIR I (.blk [.op .add d a b]) s).M i = rd s.M i) ∧
    Inv (semXIR I (.blk [.op .add d a b]) s).M := by
  have hs := hM.1
  refine ⟨?_, fun i h => ?_, inv_sem I (P := .blk [.op .add d a b]) (by simp [WF, Prim.dst]; omega) hM⟩
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp [regs] at *; omega), ha, hb, add_toWord]
  · exact rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm h)

theorem one_word (hM : Inv s.M) : rd s.M cOne = toWord 1 := hM.2 0 (by decide)

end Steps


/-! ## `e = Dk(y)` -/

theorem evalBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {p : ℕ} (hP : rd s.M rP = toWord p)
    (hp : p + 1 < 2 ^ 64) :
    rdK (semXIR I evalBody s).M rE = rdK s.M rE + rdK s.M p * rdK s.M rPw ∧
    rdK (semXIR I evalBody s).M rPw = rdK s.M rPw * rdK s.M rY ∧
    rd (semXIR I evalBody s).M rP = toWord (p + 1) := by
  rw [evalBody, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := rT) (p := rP) (by decide) (by decide) hP
    (by omega)
  generalize semXIR I (.load rT rP) s = s1 at l1 l2 hM1
  rw [semXIR_seq]
  obtain ⟨m1, m2, hM2⟩ := mulK_step I s1 hM1 (d := rT) (a := rT) (b := rPw) (by decide) (by decide)
    (by decide) (by decide)
  generalize semXIR I (mulK rT rT rPw) s1 = s2 at m1 m2 hM2
  rw [semXIR_seq]
  obtain ⟨a1, a2, hM3⟩ := addK_step I s2 hM2 (d := rE) (a := rE) (b := rT) (by decide) (by decide)
  generalize semXIR I (addK rE rE rT) s2 = s3 at a1 a2 hM3
  rw [semXIR_seq]
  obtain ⟨n1, n2, hM4⟩ := mulK_step I s3 hM3 (d := rPw) (a := rPw) (b := rY) (by decide)
    (by decide) (by decide) (by decide)
  generalize semXIR I (mulK rPw rPw rY) s3 = s4 at n1 n2 hM4
  have hP4 : rd s4.M rP = toWord p := by
    rw [n2 _ (by decide) (by decide), a2 _ (by decide), m2 _ (by decide) (by decide),
      l2 _ (by decide), hP]
  obtain ⟨b1, b2, -⟩ := add_step I s4 hM4 (d := rP) (a := rP) (b := cOne) (by decide) (by decide)
    hP4 (one_word s4 hM4)
  refine ⟨?_, ?_, b1⟩
  · rw [rdK_eq (b2 _ (by decide)), rdK_eq (n2 _ (by decide) (by decide)), a1, m1,
      rdK_eq (m2 _ (by decide) (by decide)), rdK_eq l1, rdK_eq (l2 _ (by decide)),
      rdK_eq (l2 _ (by decide))]
  · rw [rdK_eq (b2 _ (by decide)), n1, rdK_eq (a2 _ (by decide)), rdK_eq (a2 _ (by decide)),
      rdK_eq (m2 _ (by decide) (by decide)), rdK_eq (m2 _ (by decide) (by decide)),
      rdK_eq (l2 _ (by decide)), rdK_eq (l2 _ (by decide))]


theorem lok_evalBody : LoK evalBody := by
  simp +decide [evalBody, LoK, mulK, addK, mulKC, redC, Prim.dst, rT, rE, rPw, rP, regs]

theorem lok_evalIR (dD dB : ℕ) : LoK (evalIR dD dB) := by
  simp +decide [evalIR, evalBody, LoK, mulK, addK, mulKC, redC, Prim.dst, rT, rE, rPw, rP, rCn, rC,
    regs]

/-- **`e := Dk(y)`.** -/
theorem evalIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {dD dB : ℕ} {Dk : BF64[X]}
    (hdB : regs ≤ dB) (hdB2 : dB + dD + 2 < 2 ^ 64)
    (hD : ∀ j ≤ dD, rdK s.M (dB + j) = Dk.coeff j) (hDdeg : Dk.natDegree ≤ dD) :
    rdK (semXIR I (evalIR dD dB) s).M rE = Dk.eval (rdK s.M rY) := by
  have hs := hM.1
  rw [evalIR, semXIR_seq]
  set B : XIR := .blk [.const rE 0, .const rPw 1, .const rP (toWord dB), .const rCn (toWord (dD + 1))]
  have hB : WF B := by simp +decide [B, WF, Prim.dst, rE, rPw, rP, rCn]
  have hM0 := inv_sem I hB hM
  have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have v0 : rd (semXIR I B s).M rE = 0 ∧ rd (semXIR I B s).M rPw = 1 ∧
      rd (semXIR I B s).M rP = toWord dB ∧ rd (semXIR I B s).M rCn = toWord (dD + 1) := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rE, rPw, rP, rCn]; simp only [regs] at hs; omega)) only [rd_set_self, rd_set_ne]
  have k0 : ∀ i, regs ≤ i → rd (semXIR I B s).M i = rd s.M i := fun i hi =>
    hframeK I B s (by simp +decide [B, LoK, Prim.dst, rE, rPw, rP, rCn, regs]) i hi
  have y0 : rd (semXIR I B s).M rY = rd s.M rY :=
    rd_blk_of_not_dst I _ s (by simp +decide [Prim.dst, rE, rPw, rP, rCn, rY])
  generalize semXIR I B s = s0 at hM0 z0 v0 k0 y0
  set y := rdK s.M rY
  let P : ℕ → Mem → Prop := fun j M => rd M rP = toWord (dB + j) ∧
    rdK M rE = ∑ i ∈ range j, Dk.coeff i * y ^ i ∧ rdK M rPw = y ^ j ∧ rd M rY = rd s.M rY ∧
    (∀ i, regs ≤ i → rd M i = rd s.M i)
  have hfin := loopK_inv I evalBody (wf_evalIR dD dB).2.2.2.2 P s0 hM0 (c := rC) (n := rCn)
    (K := dD + 1) (by decide) (by decide) (by decide) v0.2.2.2 (by omega)
    (fun j M M' hag _ ⟨p1, p2, p3, p4, p5⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide), p1], by rw [rdK_eq (hag _ (by decide) (by decide)), p2],
        by rw [rdK_eq (hag _ (by decide) (by decide)), p3], by rw [hag _ (by decide) (by decide), p4],
        fun i hi => by rw [hag _ (by simp [rC, regs] at *; omega) (by simp [cTmp, regs] at *; omega), p5 i hi]⟩)
    ⟨by rw [v0.2.2.1, Nat.add_zero], by rw [rdK, v0.1]; simp; rfl, by rw [rdK, v0.2.1]; simp; rfl,
      y0, k0⟩
    (fun j s' hj hM' ⟨p1, p2, p3, p4, p5⟩ => by
      obtain ⟨e1, e2, e3⟩ := evalBody_sem I s' hM' p1 (by omega)
      have hy : rdK s'.M rY = y := rdK_eq p4
      refine ⟨e3.trans (by rw [Nat.add_assoc]), ?_, ?_, ?_, fun i hi => ?_⟩
      · rw [e1, p2, p3, Finset.sum_range_succ, rdK_eq (p5 _ (by omega)), hD j (by omega)]
      · rw [e2, p3, pow_succ, hy]
      · rw [frame I evalBody s' (wf_evalIR dD dB).2.2.2.2 hM' rY (by decide)
          (by simp +decide [evalBody, Writes, mulK, addK, mulKC, redC, Prim.dst, rT, rE, rPw, rP, rY]), p4]
      · rw [hframeK I evalBody s' lok_evalBody i hi, p5 i hi])
  rw [hfin.1.2.1, eval_eq_sum_range' (n := dD + 1) (by omega)]


/-! ## The table -/

local notation "pt" => Lvm6.Subfield32.point

theorem wBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a : ℕ} (hA : rd s.M rA = toWord a)
    (ha : a + 1 < 2 ^ 64) :
    rdK (semXIR I wBody s).M rW = rdK s.M rW * (rdK s.M rY + pt a) ∧
    rdK (semXIR I wBody s).M rWd = rdK s.M rWd * (rdK s.M rPv + pt a) ∧
    rd (semXIR I wBody s).M rA = toWord (a + 1) := by
  rw [wBody, semXIR_seq]
  obtain ⟨c1, c2, hM1⟩ := copyPoint_step I s hM (d := rPt) (b := rA) (by decide) (by decide)
  rw [hA, toNat_toWord (by omega)] at c1
  generalize semXIR I (copyPoint rPt rA) s = s1 at c1 c2 hM1
  rw [semXIR_seq]
  obtain ⟨a1, a2, hM2⟩ := addK_step I s1 hM1 (d := rT) (a := rY) (b := rPt) (by decide) (by decide)
  generalize semXIR I (addK rT rY rPt) s1 = s2 at a1 a2 hM2
  rw [semXIR_seq]
  obtain ⟨m1, m2, hM3⟩ := mulK_step I s2 hM2 (d := rW) (a := rW) (b := rT) (by decide) (by decide)
    (by decide) (by decide)
  generalize semXIR I (mulK rW rW rT) s2 = s3 at m1 m2 hM3
  rw [semXIR_seq]
  obtain ⟨b1, b2, hM4⟩ := addK_step I s3 hM3 (d := rT) (a := rPv) (b := rPt) (by decide) (by decide)
  generalize semXIR I (addK rT rPv rPt) s3 = s4 at b1 b2 hM4
  rw [semXIR_seq]
  obtain ⟨n1, n2, hM5⟩ := mulK_step I s4 hM4 (d := rWd) (a := rWd) (b := rT) (by decide)
    (by decide) (by decide) (by decide)
  generalize semXIR I (mulK rWd rWd rT) s4 = s5 at n1 n2 hM5
  have hA5 : rd s5.M rA = toWord a := by
    rw [n2 _ (by decide) (by decide), b2 _ (by decide), m2 _ (by decide) (by decide),
      a2 _ (by decide), c2 _ (by decide) (by decide), hA]
  obtain ⟨d1, d2, -⟩ := add_step I s5 hM5 (d := rA) (a := rA) (b := cOne) (by decide) (by decide)
    hA5 (one_word s5 hM5)
  refine ⟨?_, ?_, d1⟩ <;> simp only [rdK] at c1 a1 m1 b1 n1 ⊢ <;>
    simp (disch := decide) only [d2, n1, n2, b1, b2, m1, m2, a1, a2, c1, c2]


theorem lok_wBody : LoK wBody :=
  ⟨lok_copyPoint _ _ (by decide), by simp +decide [LoK, mulK, addK, mulKC, redC, Prim.dst, rT, rW, rWd, rA, regs]⟩

theorem lok_wIR (v : ℕ) : LoK (wIR v) :=
  ⟨by simp +decide [LoK, Prim.dst, rW, rWd, rA, regs], lok_copyPoint _ _ (by decide),
    by simp +decide [LoK, Prim.dst, rA, rCn, regs], ⟨by decide, lok_wBody⟩,
    lok_invK _ _ (by decide), lok_mulK _ _ _ (by decide)⟩

theorem eval_normW (v : ℕ) (y : BF64) : (Lvm.Nb.normW pt v).eval y =
    (∏ a ∈ range (2 ^ v), (y + pt a)) * (∏ a ∈ range (2 ^ v), (pt (2 ^ v) + pt a))⁻¹ := by
  rw [Lvm.Nb.normW, eval_mul, eval_C, Lvm.Nb.eval_subW, Lvm.Nb.eval_subW, mul_comm]
  simp only [CharTwo.sub_eq_add]

/-- **`rH := Ŵ_v(y)`.** -/
theorem wIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {v : ℕ} (hv : 2 ^ v + 1 < 2 ^ 64) :
    rdK (semXIR I (wIR v) s).M rH = (Lvm.Nb.normW pt v).eval (rdK s.M rY) := by
  have hs := hM.1
  simp only [regs] at hs
  rw [wIR, semXIR_seq]
  set B : XIR := .blk [.const rW 1, .const rWd 1, .const rA (toWord (2 ^ v))]
  have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rW, rWd, rA]) hM
  have v0 : rd (semXIR I B s).M rW = 1 ∧ rd (semXIR I B s).M rWd = 1 ∧
      rd (semXIR I B s).M rA = toWord (2 ^ v) ∧ rd (semXIR I B s).M rY = rd s.M rY := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rW, rWd, rA]; omega)) only [rd_set_self, rd_set_ne]
  generalize semXIR I B s = s0 at hM0 v0
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM1⟩ := copyPoint_step I s0 hM0 (d := rPv) (b := rA) (by decide) (by decide)
  rw [v0.2.2.1, toNat_toWord (by omega)] at c1
  generalize semXIR I (copyPoint rPv rA) s0 = s1 at c1 c2 hM1
  rw [semXIR_seq]
  set B2 : XIR := .blk [.const rA 0, .const rCn (toWord (2 ^ v))]
  have hM2 := inv_sem I (P := B2) (by simp +decide [B2, WF, Prim.dst, rCn, rA]) hM1
  have z1 := hM1.1
  simp only [regs] at z1
  have v2 : rd (semXIR I B2 s1).M rA = toWord 0 ∧ rd (semXIR I B2 s1).M rCn = toWord (2 ^ v) ∧
      (∀ i, i ≠ rA → i ≠ rCn → rd (semXIR I B2 s1).M i = rd s1.M i) := by
    simp only [B2, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, fun i h1 h2 => ?_⟩ <;>
    simp (disch := first | decide | assumption | exact Ne.symm ‹_› | (simp only [size_set, rCn, rA]; omega)) only [rd_set_self, rd_set_ne]
    rfl
  generalize semXIR I B2 s1 = s2 at hM2 v2
  set y := rdK s.M rY
  set pv := pt (2 ^ v)
  rw [semXIR_seq]
  let P : ℕ → Mem → Prop := fun j M => rd M rA = toWord j ∧
    rdK M rW = ∏ a ∈ range j, (y + pt a) ∧ rdK M rWd = ∏ a ∈ range j, (pv + pt a) ∧
    rdK M rY = y ∧ rdK M rPv = pv
  have hfin := loopK_inv I wBody (wf_stage 0 v).1.2.2.2.1.2.2.2 P s2 hM2 (c := rC) (n := rCn)
    (K := 2 ^ v) (by decide) (by decide) (by decide) v2.2.1 (by omega)
    (fun j M M' hag _ ⟨p1, p2, p3, p4, p5⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide), p1], by rw [rdK_eq (hag _ (by decide) (by decide)), p2],
        by rw [rdK_eq (hag _ (by decide) (by decide)), p3], by rw [rdK_eq (hag _ (by decide) (by decide)), p4],
        by rw [rdK_eq (hag _ (by decide) (by decide)), p5]⟩)
    ⟨v2.1, by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)), rdK_eq (c2 _ (by decide) (by decide)), rdK, v0.1]; simp; rfl,
      by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)), rdK_eq (c2 _ (by decide) (by decide)), rdK, v0.2.1]; simp; rfl,
      by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)), rdK_eq (c2 _ (by decide) (by decide)), rdK_eq v0.2.2.2],
      by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)), c1]⟩
    (fun j s' hj hM' ⟨p1, p2, p3, p4, p5⟩ => by
      obtain ⟨e1, e2, e3⟩ := wBody_sem I s' hM' p1 (by omega)
      have hw : ∀ r, r < regs → ¬ Writes wBody r → rdK (semXIR I wBody s').M r = rdK s'.M r :=
        fun r hr hw => rdK_eq (frame I wBody s' (wf_stage 0 v).1.2.2.2.1.2.2.2 hM' r hr hw)
      refine ⟨e3, ?_, ?_, ?_, ?_⟩
      · rw [e1, p2, p4, Finset.prod_range_succ]
      · rw [e2, p3, p5, Finset.prod_range_succ]
      · rw [hw rY (by decide) (by unfold wBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p4]
      · rw [hw rPv (by decide) (by unfold wBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p5])
  generalize semXIR I (.loopK rC rCn (toWord (2 ^ v)) wBody) s2 = s3 at hfin
  obtain ⟨⟨-, f2, f3, -, -⟩, hM3⟩ := hfin
  rw [semXIR_seq]
  obtain ⟨i1, i2, hM4⟩ := invK_step I s3 hM3 (d := rIv) (a := rWd) (by decide) (by decide)
  generalize semXIR I (invK rIv rWd) s3 = s4 at i1 i2 hM4
  obtain ⟨m1, -, -⟩ := mulK_step I s4 hM4 (d := rH) (a := rW) (b := rIv) (by decide) (by decide)
    (by decide) (by decide)
  rw [m1, i1, rdK_eq (i2 _ (by decide) (by decide)), f2, f3, eval_normW]


/-- Two pointer increments `a += 1`, `b += 1`. -/
theorem add2_step (I : Array Word) (s : St) (hM : Inv s.M) {a b x y : ℕ} (ha4 : 4 ≤ a)
    (hb4 : 4 ≤ b) (har : a < regs) (hbr : b < regs) (hab : a ≠ b)
    (hx : rd s.M a = toWord x) (hy : rd s.M b = toWord y) :
    rd (semXIR I (.blk [.op .add a a cOne, .op .add b b cOne]) s).M a = toWord (x + 1) ∧
    rd (semXIR I (.blk [.op .add a a cOne, .op .add b b cOne]) s).M b = toWord (y + 1) ∧
    (∀ i, i ≠ a → i ≠ b → rd (semXIR I (.blk [.op .add a a cOne, .op .add b b cOne]) s).M i =
      rd s.M i) ∧
    Inv (semXIR I (.blk [.op .add a a cOne, .op .add b b cOne]) s).M := by
  have hs := hM.1
  have h1 := one_word s hM
  have hb1 : b ≠ cOne := by simp [cOne]; omega
  have ha1 : a ≠ cOne := by simp [cOne]; omega
  simp only [regs] at hs har hbr
  refine ⟨?_, ?_, fun i h1 h2 => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; omega),
    inv_sem I (P := .blk [.op .add a a cOne, .op .add b b cOne]) (by simp [WF, Prim.dst]; omega) hM⟩
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm hab), rd_set_self (by omega), hx, h1, add_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp; omega), rd_set_ne hab, rd_set_ne ha1, hy, h1, add_toWord]

theorem fillBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {p q : ℕ}
    (hP : rd s.M rP = toWord p) (hQ : rd s.M rQ = toWord q) (hp : p + 1 < 2 ^ 64)
    (hq : regs ≤ q) (hq2 : q + 1 < 2 ^ 64) (hqs : q < s.M.size) :
    rdK (semXIR I fillBody s).M q = rdK s.M p * rdK s.M rH ∧
    (∀ i, regs ≤ i → i ≠ q → rd (semXIR I fillBody s).M i = rd s.M i) ∧
    rd (semXIR I fillBody s).M rP = toWord (p + 1) ∧
    rd (semXIR I fillBody s).M rQ = toWord (q + 1) := by
  have hqr : ∀ i, i < regs → i ≠ q := fun i hi => by omega
  rw [fillBody, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := rT) (p := rP) (by decide) (by decide) hP
    (by omega)
  have z1 := size_sem I (.load rT rP) s
  generalize semXIR I (.load rT rP) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨m1, m2, hM2⟩ := mulK_step I s1 hM1 (d := rV) (a := rT) (b := rH) (by decide) (by decide)
    (by decide) (by decide)
  have z2 := size_sem I (mulK rV rT rH) s1
  generalize semXIR I (mulK rV rT rH) s1 = s2 at m1 m2 hM2 z2
  rw [semXIR_seq]
  have hQ2 : rd s2.M rQ = toWord q := by
    rw [m2 _ (by decide) (by decide), l2 _ (by decide), hQ]
  obtain ⟨c1, c2, hM3⟩ := store_sem I s2 hM2 (p := rQ) (v := rV) (x := q) (by decide) (by decide)
    hQ2 hq (by omega) (by omega)
  generalize semXIR I (.store rQ rV) s2 = s3 at c1 c2 hM3
  have hP3 : rd s3.M rP = toWord p := by
    rw [c2 _ (hqr _ (by decide)) (by decide), m2 _ (by decide) (by decide),
      l2 _ (by decide), hP]
  have hQ3 : rd s3.M rQ = toWord q := by
    rw [c2 _ (hqr _ (by decide)) (by decide), hQ2]
  obtain ⟨d1, d2, d3, -⟩ := add2_step I s3 hM3 (a := rP) (b := rQ) (by decide) (by decide)
    (by decide) (by decide) (by decide) hP3 hQ3
  refine ⟨?_, fun i hi hiq => ?_, d1, d2⟩
  · rw [rdK_eq (d3 _ (Ne.symm (hqr _ (by decide))) (Ne.symm (hqr _ (by decide)))), rdK_eq c1, m1,
      rdK_eq l1, rdK_eq (l2 _ (by decide))]
  · have hr : ∀ r, r < regs → r ≠ i := fun r hr => by omega
    rw [d3 _ (hr _ (by decide)).symm (hr _ (by decide)).symm, c2 _ hiq (hr _ (by decide)).symm,
      m2 _ (Or.inr (by simp [regs] at hi; omega)) (hr _ (by decide)).symm, l2 _ (hr _ (by decide)).symm]

/-- **One doubling**: `tab[2^v + x] := tab[x]·M[rH]`, `x < 2^v`. -/
theorem fillIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {v tabB : ℕ} (hv : v < 9)
    (hT : regs ≤ tabB) (hTe : tabB + 512 ≤ s.M.size) (hT2 : tabB + 512 < 2 ^ 64) :
    (∀ x < 2 ^ v, rdK (semXIR I (fillIR v tabB) s).M (tabB + 2 ^ v + x) =
      rdK s.M (tabB + x) * rdK s.M rH) ∧
    (∀ i, regs ≤ i → (i < tabB + 2 ^ v ∨ tabB + 2 ^ v + 2 ^ v ≤ i) →
      rd (semXIR I (fillIR v tabB) s).M i = rd s.M i) ∧
    Inv (semXIR I (fillIR v tabB) s).M := by
  have hs := hM.1
  have hv2 : 2 ^ v ≤ 256 := by
    calc 2 ^ v ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  have hv1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  simp only [regs] at hs hT
  rw [fillIR, semXIR_seq]
  set B : XIR := .blk [.const rP (toWord tabB), .const rQ (toWord (tabB + 2 ^ v)),
    .const rCn (toWord (2 ^ v))]
  have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rP, rQ, rCn]) hM
  have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have v0 : rd (semXIR I B s).M rP = toWord tabB ∧ rd (semXIR I B s).M rQ = toWord (tabB + 2 ^ v) ∧
      rd (semXIR I B s).M rCn = toWord (2 ^ v) ∧ rd (semXIR I B s).M rH = rd s.M rH := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rP, rQ, rCn]; omega)) only [rd_set_self, rd_set_ne]
  have k0 : ∀ i, regs ≤ i → rd (semXIR I B s).M i = rd s.M i := fun i hi =>
    hframeK I B s (by simp +decide [B, LoK, Prim.dst, rP, rQ, rCn, regs]) i hi
  generalize semXIR I B s = s0 at hM0 z0 v0 k0
  let P : ℕ → Mem → Prop := fun j M => M.size = s.M.size ∧ rd M rP = toWord (tabB + j) ∧
    rd M rQ = toWord (tabB + 2 ^ v + j) ∧ rd M rH = rd s.M rH ∧
    (∀ x < j, rdK M (tabB + 2 ^ v + x) = rdK s.M (tabB + x) * rdK s.M rH) ∧
    (∀ i, regs ≤ i → (i < tabB + 2 ^ v ∨ tabB + 2 ^ v + j ≤ i) → rd M i = rd s.M i)
  have hfin := loopK_inv I fillBody (wf_stage 0 v).2.2.2.2.2 P s0 hM0 (c := rC) (n := rCn)
    (K := 2 ^ v) (by decide) (by decide) (by decide) v0.2.2.1 (by omega)
    (fun j M M' hag hz ⟨p0, p1, p2, p3, p4, p5⟩ => by
      have hr : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
        hag _ (by simp [rC, regs] at *; omega) (by simp [cTmp, regs] at *; omega)
      refine ⟨hz.trans p0, by rw [hag _ (by decide) (by decide), p1], by rw [hag _ (by decide) (by decide), p2],
        by rw [hag _ (by decide) (by decide), p3], fun x hx => ?_, fun i hi h => by rw [hr i hi, p5 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; omega)), p4 x hx])
    ⟨z0, by rw [v0.1, Nat.add_zero], by rw [v0.2.1, Nat.add_zero], v0.2.2.2,
      fun x hx => absurd hx (by omega), fun i hi _ => k0 i hi⟩
    (fun j s' hj hM' ⟨p0, p1, p2, p3, p4, p5⟩ => by
      obtain ⟨e1, e2, e3, e4⟩ := fillBody_sem I s' hM' p1 p2 (by omega) (by simp only [regs]; omega)
        (by omega) (by omega)
      have hH : rd (semXIR I fillBody s').M rH = rd s.M rH := by
        rw [frame I fillBody s' (wf_stage 0 v).2.2.2.2.2 hM' rH (by decide) (by unfold fillBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p3]
      refine ⟨by rw [size_sem, p0], e3.trans (by rw [Nat.add_assoc]), e4.trans (by rw [Nat.add_assoc]), hH,
        fun x hx => ?_, fun i hi h => ?_⟩
      · by_cases hxj : x = j
        · subst hxj
          rw [e1, rdK_eq (p5 _ (by simp only [regs]; omega) (by omega)), rdK_eq p3]
        · rw [rdK_eq (e2 _ (by simp only [regs]; omega) (by omega)), p4 x (by omega)]
      · rw [e2 _ hi (by omega), p5 i hi (by omega)])
  refine ⟨fun x hx => hfin.1.2.2.2.2.1 x hx, fun i hi h => hfin.1.2.2.2.2.2 i hi h, hfin.2⟩


theorem nov_zero : nov 0 = 1 := by simp [nov, Lvm.Nb.novelX, Lvm.Nb.bitProd, Lvm.Nb.bitSel]

/-- **Stage `v`** of the table. -/
theorem stage_sem (I : Array Word) (s : St) (hM : Inv s.M) {v tabB : ℕ} (hv : v < 9)
    (hT : regs ≤ tabB) (hTe : tabB + 512 ≤ s.M.size) (hT2 : tabB + 512 < 2 ^ 64)
    (htab : ∀ x < 2 ^ v, rdK s.M (tabB + x) = (nov x).eval (rdK s.M rY)) :
    (∀ x < 2 ^ (v + 1), rdK (semXIR I (stage tabB v) s).M (tabB + x) = (nov x).eval (rdK s.M rY)) ∧
    (∀ i, regs ≤ i → (i < tabB ∨ tabB + 512 ≤ i) → rd (semXIR I (stage tabB v) s).M i = rd s.M i) ∧
    rd (semXIR I (stage tabB v) s).M rY = rd s.M rY ∧ Inv (semXIR I (stage tabB v) s).M := by
  have hv2 : 2 ^ v ≤ 256 := by
    calc 2 ^ v ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  rw [stage, semXIR_seq]
  have w1 := wIR_sem I s hM (v := v) (by omega)
  have w2 : ∀ i, regs ≤ i → rd (semXIR I (wIR v) s).M i = rd s.M i := hframeK I _ s (lok_wIR v)
  have w3 : rd (semXIR I (wIR v) s).M rY = rd s.M rY :=
    frame I (wIR v) s (wf_stage tabB v).1 hM rY (by decide) (by unfold wIR wBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega)))
  have hM1 := inv_sem I (wf_stage tabB v).1 hM
  have z1 := size_sem I (wIR v) s
  generalize semXIR I (wIR v) s = s1 at w1 w2 w3 hM1 z1
  obtain ⟨f1, f2, hM2⟩ := fillIR_sem I s1 hM1 hv hT (by omega) hT2
  have f3 : rd (semXIR I (fillIR v tabB) s1).M rY = rd s1.M rY :=
    frame I (fillIR v tabB) s1 (wf_stage tabB v).2 hM1 rY (by decide) (by unfold fillIR fillBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega)))
  refine ⟨fun x hx => ?_, fun i hi h => ?_, f3.trans w3, hM2⟩
  · by_cases hxv : x < 2 ^ v
    · rw [rdK_eq (f2 _ (by omega) (by omega)), rdK_eq (w2 _ (by omega)), htab x hxv]
    · obtain ⟨x', rfl⟩ : ∃ x', x = 2 ^ v + x' := ⟨x - 2 ^ v, by omega⟩
      rw [pow_succ] at hx
      rw [← Nat.add_assoc, f1 x' (by omega), w1, rdK_eq (w2 _ (by omega)), htab x' (by omega),
        show nov (2 ^ v + x') = _ from Lvm.Nb.novelX_two_pow_add _ (by omega : x' < 2 ^ v), eval_mul]
  · rw [f2 i hi (by omega), w2 i hi]

theorem stages_sem (I : Array Word) (s : St) (hM : Inv s.M) {tabB : ℕ}
    (hT : regs ≤ tabB) (hTe : tabB + 512 ≤ s.M.size) (hT2 : tabB + 512 < 2 ^ 64)
    (h0 : rdK s.M tabB = 1) : ∀ v ≤ 9,
    (∀ x < 2 ^ v, rdK (semXIR I (stages tabB v) s).M (tabB + x) = (nov x).eval (rdK s.M rY)) ∧
    (∀ i, regs ≤ i → (i < tabB ∨ tabB + 512 ≤ i) → rd (semXIR I (stages tabB v) s).M i = rd s.M i) ∧
    rd (semXIR I (stages tabB v) s).M rY = rd s.M rY ∧ Inv (semXIR I (stages tabB v) s).M
  | 0, _ => ⟨fun x hx => by
      obtain rfl : x = 0 := by simpa using hx
      simp only [stages, sem_blk', runPrims_nil, Nat.add_zero, h0, nov_zero, eval_one],
      fun _ _ _ => rfl, rfl, hM⟩
  | v + 1, hv => by
    obtain ⟨a1, a2, a3, hM1⟩ := stages_sem I s hM hT hTe hT2 h0 v (by omega)
    rw [stages, semXIR_seq]
    have z1 := size_sem I (stages tabB v) s
    obtain ⟨b1, b2, b3, hM2⟩ := stage_sem I (semXIR I (stages tabB v) s) hM1 (v := v) (tabB := tabB)
      (by omega) hT (by omega) hT2 (fun x hx => by rw [a1 x hx, rdK_eq a3])
    refine ⟨fun x hx => by rw [b1 x hx, rdK_eq a3], fun i hi h => by rw [b2 i hi h, a2 i hi h],
      b3.trans a3, hM2⟩


/-- **The table** `tab[x] = X_x(y)`, `x < 512`. -/
theorem tabIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {tabB : ℕ}
    (hT : regs ≤ tabB) (hTe : tabB + 512 ≤ s.M.size) (hT2 : tabB + 512 < 2 ^ 64) :
    (∀ x < 512, rdK (semXIR I (tabIR tabB) s).M (tabB + x) = (nov x).eval (rdK s.M rY)) ∧
    (∀ i, regs ≤ i → (i < tabB ∨ tabB + 512 ≤ i) → rd (semXIR I (tabIR tabB) s).M i = rd s.M i) ∧
    Inv (semXIR I (tabIR tabB) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  rw [tabIR, semXIR_seq]
  set B : XIR := .blk [.const rV 1, .const rQ (toWord tabB)]
  have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rV, rQ]) hM
  have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have v0 : rd (semXIR I B s).M rV = 1 ∧ rd (semXIR I B s).M rQ = toWord tabB ∧
      rd (semXIR I B s).M rY = rd s.M rY := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rV, rQ]; omega)) only [rd_set_self, rd_set_ne]
  have k0 : ∀ i, regs ≤ i → rd (semXIR I B s).M i = rd s.M i := fun i hi =>
    hframeK I B s (by simp +decide [B, LoK, Prim.dst, rV, rQ, regs]) i hi
  generalize semXIR I B s = s0 at hM0 z0 v0 k0
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM1⟩ := store_sem I s0 hM0 (p := rQ) (v := rV) (x := tabB) (by decide) (by decide)
    v0.2.1 hT (by omega) (by omega)
  have z1 := size_sem I (.store rQ rV) s0
  generalize semXIR I (.store rQ rV) s0 = s1 at c1 c2 hM1 z1
  obtain ⟨a1, a2, a3, hM2⟩ := stages_sem I s1 hM1 hT (by omega) hT2 (by rw [rdK, c1, v0.1]; rfl) 9
    (le_refl _)
  have hY : rdK s1.M rY = rdK s.M rY := rdK_eq ((c2 _ (by simp [regs] at hT; simp [rY]; omega)
    (by decide)).trans v0.2.2)
  refine ⟨fun x hx => by rw [a1 x (by norm_num; omega), hY], fun i hi h => ?_, hM2⟩
  rw [a2 i hi h, c2 i (by omega) (by simp [regs, cTmp] at *; omega), k0 i hi]

/-! ## The row -/

/-- Three pointer increments. -/
theorem add3_step (I : Array Word) (s : St) (hM : Inv s.M) {j p d : ℕ}
    (hJ : rd s.M rJ = toWord j) (hP : rd s.M rP = toWord p) (hD : rd s.M rD = toWord d) :
    rd (semXIR I (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne]) s).M rJ =
      toWord (j + 1) ∧
    rd (semXIR I (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne]) s).M rP =
      toWord (p + 1) ∧
    rd (semXIR I (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne]) s).M rD =
      toWord (d + 1) ∧
    (∀ i, i ≠ rJ → i ≠ rP → i ≠ rD →
      rd (semXIR I (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne]) s).M i =
        rd s.M i) := by
  have hs := hM.1
  have h1 := one_word s hM
  simp only [regs] at hs
  refine ⟨?_, ?_, ?_, fun i h1 h2 h3 => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; omega)⟩ <;>
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rJ, rP, rD]; omega)) only [rd_set_self, rd_set_ne, hJ, hP, hD, h1, add_toWord]

/-- The row bodies' tail: `M[d] := M[rV]`, three increments. -/
theorem tail_sem (I : Array Word) (s : St) (hM : Inv s.M) {j p d : ℕ}
    (hJ : rd s.M rJ = toWord j) (hP : rd s.M rP = toWord p) (hD : rd s.M rD = toWord d)
    (hd : regs ≤ d) (hd2 : d < 2 ^ 64) (hds : d < s.M.size) :
    let T : XIR := .seq (.store rD rV) (.blk [.op .add rJ rJ cOne, .op .add rP rP cOne, .op .add rD rD cOne])
    rd (semXIR I T s).M d = rd s.M rV ∧ rd (semXIR I T s).M rJ = toWord (j + 1) ∧
    rd (semXIR I T s).M rP = toWord (p + 1) ∧ rd (semXIR I T s).M rD = toWord (d + 1) ∧
    (∀ i, regs ≤ i → i ≠ d → rd (semXIR I T s).M i = rd s.M i) := by
  intro T
  have hr : ∀ r, r < regs → r ≠ d := fun r hr => by omega
  simp only [T]
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM1⟩ := store_sem I s hM (p := rD) (v := rV) (x := d) (by decide) (by decide)
    hD hd hd2 hds
  generalize semXIR I (.store rD rV) s = s1 at c1 c2 hM1
  have e : ∀ r, r < regs → r ≠ cTmp → rd s1.M r = rd s.M r := fun r h1 h2 => c2 r (hr r h1) h2
  obtain ⟨a1, a2, a3, a4⟩ := add3_step I s1 hM1 (j := j) (p := p) (d := d)
    (by rw [e _ (by decide) (by decide), hJ]) (by rw [e _ (by decide) (by decide), hP])
    (by rw [e _ (by decide) (by decide), hD])
  have hd' : ∀ r, r < regs → d ≠ r := fun r h => (hr r h).symm
  refine ⟨by rw [a4 _ (hd' _ (by decide)) (hd' _ (by decide)) (hd' _ (by decide)), c1], a1, a2, a3,
    fun i hi hid => ?_⟩
  have hi' : ∀ r, r < regs → i ≠ r := fun r h => by omega
  rw [a4 _ (hi' _ (by decide)) (hi' _ (by decide)) (hi' _ (by decide)), c2 i hid (hi' _ (by decide))]


theorem bW_ne (b : Bool) (h : b = true) : bW b ≠ 0 := by subst h; decide

/-- The row's guarded body result: `rV` and the cells the tail needs. -/
structure Mid (s s2 : St) (j p d : ℕ) : Prop where
  inv : Inv s2.M
  size : s2.M.size = s.M.size
  j : rd s2.M rJ = toWord j
  p : rd s2.M rP = toWord p
  d : rd s2.M rD = toWord d
  heap : ∀ i, regs ≤ i → rd s2.M i = rd s.M i

theorem body1_sem (I : Array Word) (s : St) (hM : Inv s.M) {j p d δ Θ : ℕ}
    (hJ : rd s.M rJ = toWord j) (hP : rd s.M rP = toWord p) (hD : rd s.M rD = toWord d)
    (hδ : rd s.M rDelta = toWord δ) (hΘ : rd s.M rTh = toWord Θ)
    (hj : j + δ < 2 ^ 64) (hΘ2 : Θ < 2 ^ 64) (hp : p < 2 ^ 64) (hpr : regs ≤ p)
    (hd : regs ≤ d) (hd2 : d + 1 < 2 ^ 64) (hds : d < s.M.size) :
    rdK (semXIR I body1 s).M d = (if j + δ < Θ then rdK s.M rE * rdK s.M p else 0) ∧
    rd (semXIR I body1 s).M rJ = toWord (j + 1) ∧
    rd (semXIR I body1 s).M rP = toWord (p + 1) ∧ rd (semXIR I body1 s).M rD = toWord (d + 1) ∧
    (∀ i, regs ≤ i → i ≠ d → rd (semXIR I body1 s).M i = rd s.M i) := by
  have hs := hM.1
  simp only [regs] at hs
  rw [body1, semXIR_seq]
  set B : XIR := .blk [.op .add rT rJ rDelta, .op .ltu rF rT rTh]
  have hM1 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rT, rF]) hM
  have z1 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have f1 : rd (semXIR I B s).M rF = bW (decide (j + δ < Θ)) := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rT, rF]; omega)) only [rd_set_self, rd_set_ne, hJ, hδ, hΘ, add_toWord]
    exact ltW_toWord hj hΘ2
  have k1 : ∀ i, i ≠ rT → i ≠ rF → rd (semXIR I B s).M i = rd s.M i := fun i h1 h2 =>
    rd_blk_of_not_dst I _ s (by simp [Prim.dst, B]; omega)
  generalize semXIR I B s = s1 at hM1 z1 f1 k1
  rw [semXIR_seq]
  have hmid : Mid s (semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1)
      j p d ∧ rdK (semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1).M rV =
        (if j + δ < Θ then rdK s.M rE * rdK s.M p else 0) := by
    by_cases h : j + δ < Θ
    · have hne : rd s1.M rF ≠ 0 := by rw [f1]; exact bW_ne _ (by simpa using h)
      rw [show semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1 =
        semXIR I (.seq (.load rT rP) (mulK rV rE rT)) s1 from if_neg hne, semXIR_seq, if_pos h]
      obtain ⟨l1, l2, hM2⟩ := load_sem I s1 hM1 (d := rT) (p := rP) (by decide) (by decide)
        (by rw [k1 _ (by decide) (by decide), hP]) hp
      have z2 := size_sem I (.load rT rP) s1
      generalize semXIR I (.load rT rP) s1 = s2 at l1 l2 hM2 z2
      obtain ⟨m1, m2, hM3⟩ := mulK_step I s2 hM2 (d := rV) (a := rE) (b := rT) (by decide) (by decide)
        (by decide) (by decide)
      have e : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ rV → i ≠ rT → i ≠ rF →
          rd (semXIR I (mulK rV rE rT) s2).M i = rd s.M i := fun i a b c d =>
        by rw [m2 i a b, l2 i c, k1 i c d]
      refine ⟨⟨hM3, by rw [size_sem, z2, z1], by rw [e _ (by decide) (by decide) (by decide) (by decide), hJ],
        by rw [e _ (by decide) (by decide) (by decide) (by decide), hP],
        by rw [e _ (by decide) (by decide) (by decide) (by decide), hD],
        fun i hi => e i (Or.inr (by simp [regs] at hi; omega)) (by simp [rV, regs] at *; omega)
          (by simp [rT, regs] at *; omega) (by simp [rF, regs] at *; omega)⟩, ?_⟩
      rw [m1, rdK_eq (l2 _ (by decide)), rdK_eq (k1 _ (by decide) (by decide)), rdK_eq l1,
        rdK_eq (k1 p (by simp [rT, regs] at *; omega) (by simp [rF, regs] at *; omega))]
    · have he : rd s1.M rF = 0 := by rw [f1]; simp [h, bW]
      rw [show semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1 =
        semXIR I (.blk [.const rV 0]) s1 from if_pos he, if_neg h]
      have e : ∀ i, i ≠ rV → i ≠ rT → i ≠ rF → rd (semXIR I (.blk [.const rV 0]) s1).M i = rd s.M i :=
        fun i a b c => by rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; omega), k1 i b c]
      refine ⟨⟨inv_sem I (P := .blk [.const rV 0]) (by simp +decide [WF, Prim.dst, rV]) hM1,
        by rw [size_sem, z1], by rw [e _ (by decide) (by decide) (by decide), hJ],
        by rw [e _ (by decide) (by decide) (by decide), hP],
        by rw [e _ (by decide) (by decide) (by decide), hD],
        fun i hi => e i (by simp [rV, regs] at *; omega) (by simp [rT, regs] at *; omega)
          (by simp [rF, regs] at *; omega)⟩, ?_⟩
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run, rdK]
      rw [rd_set_self (by simp [rV]; omega)]; rfl
  obtain ⟨⟨i1, i2, i3, i4, i5, i6⟩, hv⟩ := hmid
  generalize semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1 = s2
    at i1 i2 i3 i4 i5 i6 hv
  obtain ⟨t1, t2, t3, t4, t5⟩ := tail_sem I s2 i1 i3 i4 i5 hd (by omega) (by omega)
  refine ⟨by rw [rdK_eq t1, hv], t2, t3, t4, fun i hi hid => by rw [t5 i hi hid, i6 i hi]⟩


theorem body2_sem (I : Array Word) (s : St) (hM : Inv s.M) {j p d δ : ℕ}
    (hJ : rd s.M rJ = toWord j) (hP : rd s.M rP = toWord p) (hD : rd s.M rD = toWord d)
    (hδ : rd s.M rDelta = toWord δ) (hj : j < 2 ^ 64) (hδ2 : δ < 2 ^ 64) (hp : p < 2 ^ 64)
    (hpr : regs ≤ p) (hd : regs ≤ d) (hd2 : d + 1 < 2 ^ 64) (hds : d < s.M.size) :
    rdK (semXIR I body2 s).M d = (if j < δ then rdK s.M p else 0) ∧
    rd (semXIR I body2 s).M rJ = toWord (j + 1) ∧
    rd (semXIR I body2 s).M rP = toWord (p + 1) ∧ rd (semXIR I body2 s).M rD = toWord (d + 1) ∧
    (∀ i, regs ≤ i → i ≠ d → rd (semXIR I body2 s).M i = rd s.M i) := by
  have hs := hM.1
  simp only [regs] at hs
  rw [body2, semXIR_seq]
  set B : XIR := .blk [.op .ltu rF rJ rDelta]
  have hM1 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rF]) hM
  have z1 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have f1 : rd (semXIR I B s).M rF = bW (decide (j < δ)) := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rF]; omega)) only [rd_set_self, hJ, hδ]
    exact ltW_toWord hj hδ2
  have k1 : ∀ i, i ≠ rF → rd (semXIR I B s).M i = rd s.M i := fun i h1 =>
    rd_blk_of_not_dst I _ s (by simp [Prim.dst, B]; omega)
  generalize semXIR I B s = s1 at hM1 z1 f1 k1
  rw [semXIR_seq]
  have hmid : Mid s (semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1) j p d ∧
      rdK (semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1).M rV =
        (if j < δ then rdK s.M p else 0) := by
    by_cases h : j < δ
    · have hne : rd s1.M rF ≠ 0 := by rw [f1]; exact bW_ne _ (by simpa using h)
      rw [show semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1 =
        semXIR I (.load rV rP) s1 from if_neg hne, if_pos h]
      obtain ⟨l1, l2, hM2⟩ := load_sem I s1 hM1 (d := rV) (p := rP) (by decide) (by decide)
        (by rw [k1 _ (by decide), hP]) hp
      have e : ∀ i, i ≠ rV → i ≠ rF → rd (semXIR I (.load rV rP) s1).M i = rd s.M i :=
        fun i a b => by rw [l2 i a, k1 i b]
      refine ⟨⟨hM2, by rw [size_sem, z1], by rw [e _ (by decide) (by decide), hJ],
        by rw [e _ (by decide) (by decide), hP], by rw [e _ (by decide) (by decide), hD],
        fun i hi => e i (by simp [rV, regs] at *; omega) (by simp [rF, regs] at *; omega)⟩, ?_⟩
      rw [rdK_eq l1, rdK_eq (k1 p (by simp [rF, regs] at *; omega))]
    · have he : rd s1.M rF = 0 := by rw [f1]; simp [h, bW]
      rw [show semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1 =
        semXIR I (.blk [.const rV 0]) s1 from if_pos he, if_neg h]
      have e : ∀ i, i ≠ rV → i ≠ rF → rd (semXIR I (.blk [.const rV 0]) s1).M i = rd s.M i :=
        fun i a c => by rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; omega), k1 i c]
      refine ⟨⟨inv_sem I (P := .blk [.const rV 0]) (by simp +decide [WF, Prim.dst, rV]) hM1,
        by rw [size_sem, z1], by rw [e _ (by decide) (by decide), hJ],
        by rw [e _ (by decide) (by decide), hP], by rw [e _ (by decide) (by decide), hD],
        fun i hi => e i (by simp [rV, regs] at *; omega) (by simp [rF, regs] at *; omega)⟩, ?_⟩
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run, rdK]
      rw [rd_set_self (by simp [rV]; omega)]; rfl
  obtain ⟨⟨i1, i2, i3, i4, i5, i6⟩, hv⟩ := hmid
  generalize semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1 = s2 at i1 i2 i3 i4 i5 i6 hv
  obtain ⟨t1, t2, t3, t4, t5⟩ := tail_sem I s2 i1 i3 i4 i5 hd (by omega) (by omega)
  refine ⟨by rw [rdK_eq t1, hv], t2, t3, t4, fun i hi hid => by rw [t5 i hi hid, i6 i hi]⟩

theorem body3_sem (I : Array Word) (s : St) (hM : Inv s.M) {p d Θ : ℕ}
    (hP : rd s.M rP = toWord p) (hD : rd s.M rD = toWord d) (hΘ : rd s.M rTh = toWord Θ)
    (hp : p + Θ < 2 ^ 64) (hd : regs ≤ d) (hd2 : d + 1 < 2 ^ 64) (hds : d < s.M.size) :
    rdK (semXIR I body3 s).M d = rdK s.M rE * rdK s.M p ∧
    rd (semXIR I body3 s).M rP = toWord (p + Θ) ∧ rd (semXIR I body3 s).M rD = toWord (d + 1) ∧
    (∀ i, regs ≤ i → i ≠ d → rd (semXIR I body3 s).M i = rd s.M i) := by
  have hs := hM.1
  have hr : ∀ r, r < regs → r ≠ d := fun r hr => by omega
  simp only [regs] at hs
  rw [body3, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := rT) (p := rP) (by decide) (by decide) hP (by omega)
  have z1 := size_sem I (.load rT rP) s
  generalize semXIR I (.load rT rP) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨m1, m2, hM2⟩ := mulK_step I s1 hM1 (d := rV) (a := rE) (b := rT) (by decide) (by decide)
    (by decide) (by decide)
  have z2 := size_sem I (mulK rV rE rT) s1
  generalize semXIR I (mulK rV rE rT) s1 = s2 at m1 m2 hM2 z2
  have e2 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ rV → i ≠ rT → rd s2.M i = rd s.M i := fun i a b c => by
    rw [m2 i a b, l2 i c]
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM3⟩ := store_sem I s2 hM2 (p := rD) (v := rV) (x := d) (by decide) (by decide)
    (by rw [e2 _ (by decide) (by decide) (by decide), hD]) hd (by omega) (by omega)
  generalize semXIR I (.store rD rV) s2 = s3 at c1 c2 hM3
  have e3 : ∀ r, r < regs → r ≠ cTmp → r ≠ rV → r ≠ rT → (r < 5 ∨ 9 ≤ r) → rd s3.M r = rd s.M r :=
    fun r h1 h2 h3 h4 h5 => by rw [c2 r (hr r h1) h2, e2 r h5 h3 h4]
  have h1 := one_word s3 hM3
  have h1s := one_word s hM
  set B : XIR := .blk [.op .add rP rP rTh, .op .add rD rD cOne]
  have b1 : rd (semXIR I B s3).M rP = toWord (p + Θ) ∧ rd (semXIR I B s3).M rD = toWord (d + 1) := by
    have z3 := hM3.1; simp only [regs] at z3
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    have := e3 rP (by decide) (by decide) (by decide) (by decide) (by decide)
    have := e3 rD (by decide) (by decide) (by decide) (by decide) (by decide)
    have := e3 rTh (by decide) (by decide) (by decide) (by decide) (by decide)
    constructor <;>
    simp (disch := first | decide | (simp only [size_set, rP, rD]; omega)) only [rd_set_self, rd_set_ne, *, add_toWord]
  have b2 : ∀ i, i ≠ rP → i ≠ rD → rd (semXIR I B s3).M i = rd s3.M i := fun i a b =>
    rd_blk_of_not_dst I _ s3 (by simp [Prim.dst, B]; omega)
  refine ⟨?_, b1.1, b1.2, fun i hi hid => ?_⟩
  · rw [rdK_eq (b2 _ (hr _ (by decide)).symm (hr _ (by decide)).symm), rdK_eq c1, m1,
      rdK_eq (l2 _ (by decide)), rdK_eq l1]
  · have hi' : ∀ r, r < regs → i ≠ r := fun r h => by omega
    rw [b2 _ (hi' _ (by decide)) (hi' _ (by decide)), c2 i hid (hi' _ (by decide)),
      e2 i (Or.inr (by simp [regs] at hi; omega)) (hi' _ (by decide)) (hi' _ (by decide))]


theorem wf_body1 : WF body1 := (wf_nodeIR 0 0 0 0 0).2.2.2.1.2.2.2.2
theorem wf_body2 : WF body2 := (wf_nodeIR 0 0 0 0 0).2.2.2.2.1.2.2.2.2
theorem wf_body3 : WF body3 := (wf_nodeIR 0 0 0 0 0).2.2.2.2.2.1.2.2.2.2

/-- **Columns `j ≤ d2`** of a row at `b`. -/
theorem seg1_sem (I : Array Word) (s : St) (hM : Inv s.M) {d2 tabB b δ Θ : ℕ}
    (hD : rd s.M rD = toWord b) (hδ : rd s.M rDelta = toWord δ) (hΘ : rd s.M rTh = toWord Θ)
    (hδ2 : δ < 2 ^ 9) (hΘ2 : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 9)
    (hb : regs ≤ b) (hbe : b + d2 + 1 ≤ s.M.size) (hb2 : b + d2 + 2 < 2 ^ 64)
    (hT : regs ≤ tabB) (hT2 : tabB + 512 < 2 ^ 64) (hdis : b + d2 + 1 ≤ tabB ∨ tabB + 512 ≤ b) :
    (∀ j ≤ d2, rdK (semXIR I (seg1 d2 tabB) s).M (b + j) =
      if j + δ < Θ then rdK s.M rE * rdK s.M (tabB + j) else 0) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + d2 + 1 ≤ i) → rd (semXIR I (seg1 d2 tabB) s).M i = rd s.M i) ∧
    rd (semXIR I (seg1 d2 tabB) s).M rD = toWord (b + d2 + 1) ∧
    Inv (semXIR I (seg1 d2 tabB) s).M := by
  have hs := hM.1
  simp only [regs] at hs hb hT
  rw [seg1, semXIR_seq]
  set B : XIR := .blk [.const rJ 0, .const rP (toWord tabB), .const rCn (toWord (d2 + 1))]
  have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rJ, rP, rCn]) hM
  have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have v0 : rd (semXIR I B s).M rJ = toWord 0 ∧ rd (semXIR I B s).M rP = toWord tabB ∧
      rd (semXIR I B s).M rCn = toWord (d2 + 1) := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rJ, rP, rCn]; omega)) only [rd_set_self, rd_set_ne]
    rfl
  have k0 : ∀ i, i ≠ rJ → i ≠ rP → i ≠ rCn → rd (semXIR I B s).M i = rd s.M i := fun i a b c =>
    rd_blk_of_not_dst I _ s (by simp [B, Prim.dst]; omega)
  generalize semXIR I B s = s0 at hM0 z0 v0 k0
  let P : ℕ → Mem → Prop := fun j M => M.size = s.M.size ∧ rd M rJ = toWord j ∧
    rd M rP = toWord (tabB + j) ∧ rd M rD = toWord (b + j) ∧ rd M rE = rd s.M rE ∧
    rd M rDelta = toWord δ ∧ rd M rTh = toWord Θ ∧
    (∀ x < j, rdK M (b + x) = if x + δ < Θ then rdK s.M rE * rdK s.M (tabB + x) else 0) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + j ≤ i) → rd M i = rd s.M i)
  have hfin := loopK_inv I body1 wf_body1 P s0 hM0 (c := rC) (n := rCn)
    (K := d2 + 1) (by decide) (by decide) (by decide) v0.2.2 (by omega)
    (fun j M M' hag hz ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ => by
      have hr : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
        hag _ (by simp [rC, regs] at *; omega) (by simp [cTmp, regs] at *; omega)
      refine ⟨hz.trans p0, by rw [hag _ (by decide) (by decide), p1],
        by rw [hag _ (by decide) (by decide), p2], by rw [hag _ (by decide) (by decide), p3],
        by rw [hag _ (by decide) (by decide), p4], by rw [hag _ (by decide) (by decide), p5],
        by rw [hag _ (by decide) (by decide), p6], fun x hx => ?_,
        fun i hi h => by rw [hr i hi, p8 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; omega)), p7 x hx])
    ⟨z0, v0.1, by rw [v0.2.1, Nat.add_zero], by rw [k0 _ (by decide) (by decide) (by decide), hD, Nat.add_zero],
      k0 _ (by decide) (by decide) (by decide), by rw [k0 _ (by decide) (by decide) (by decide), hδ],
      by rw [k0 _ (by decide) (by decide) (by decide), hΘ], fun x hx => absurd hx (by omega),
      fun i hi _ => k0 i (by simp [rJ, regs] at *; omega) (by simp [rP, regs] at *; omega)
        (by simp [rCn, regs] at *; omega)⟩
    (fun j s' hj hM' ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ => by
      obtain ⟨e1, e2, e3, e4, e5⟩ := body1_sem I s' hM' p1 p2 p3 p5 p6 (by omega) (by omega)
        (by omega) (by simp only [regs]; omega) (by simp only [regs]; omega) (by omega) (by omega)
      have hw : ∀ r, r < regs → ¬ Writes body1 r → rd (semXIR I body1 s').M r = rd s'.M r :=
        fun r hr hw => frame I body1 s' wf_body1 hM' r hr hw
      refine ⟨by rw [size_sem, p0], e2, e3.trans (by rw [Nat.add_assoc]),
        e4.trans (by rw [Nat.add_assoc]),
        by rw [hw rE (by decide) (by unfold body1; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p4],
        by rw [hw rDelta (by decide) (by unfold body1; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p5],
        by rw [hw rTh (by decide) (by unfold body1; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p6], fun x hx => ?_, fun i hi h => ?_⟩
      · by_cases hxj : x = j
        · subst hxj
          rw [e1, rdK_eq p4, rdK_eq (p8 _ (by simp only [regs]; omega) (by omega))]
        · rw [rdK_eq (e5 _ (by simp only [regs]; omega) (by omega)), p7 x (by omega)]
      · rw [e5 _ hi (by omega), p8 i hi (by omega)])
  refine ⟨fun j hj => hfin.1.2.2.2.2.2.2.2.1 j (by omega), fun i hi h => hfin.1.2.2.2.2.2.2.2.2 i hi h,
    hfin.1.2.2.2.1.trans (by rw [Nat.add_assoc]), hfin.2⟩

/-- **Columns `d2 + 1 + i`, `i < dD`** of a row, at `b`. -/
theorem seg2_sem (I : Array Word) (s : St) (hM : Inv s.M) {dD tabB b δ : ℕ}
    (hD : rd s.M rD = toWord b) (hδ : rd s.M rDelta = toWord δ) 
    (hδ2 : δ < 2 ^ 9) (hdD : dD < 2 ^ 9)
    (hb : regs ≤ b) (hbe : b + dD ≤ s.M.size) (hb2 : b + dD + 1 < 2 ^ 64)
    (hT : regs ≤ tabB) (hT2 : tabB + 512 < 2 ^ 64) (hdis : b + dD ≤ tabB ∨ tabB + 512 ≤ b) :
    (∀ j < dD, rdK (semXIR I (seg2 dD tabB) s).M (b + j) =
      if j < δ then rdK s.M (tabB + j) else 0) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + dD ≤ i) → rd (semXIR I (seg2 dD tabB) s).M i = rd s.M i) ∧
    rd (semXIR I (seg2 dD tabB) s).M rD = toWord (b + dD) ∧
    Inv (semXIR I (seg2 dD tabB) s).M := by
  have hs := hM.1
  simp only [regs] at hs hb hT
  rw [seg2, semXIR_seq]
  set B : XIR := .blk [.const rJ 0, .const rP (toWord tabB), .const rCn (toWord dD)]
  have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rJ, rP, rCn]) hM
  have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have v0 : rd (semXIR I B s).M rJ = toWord 0 ∧ rd (semXIR I B s).M rP = toWord tabB ∧
      rd (semXIR I B s).M rCn = toWord dD := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rJ, rP, rCn]; omega)) only [rd_set_self, rd_set_ne]
    rfl
  have k0 : ∀ i, i ≠ rJ → i ≠ rP → i ≠ rCn → rd (semXIR I B s).M i = rd s.M i := fun i a b c =>
    rd_blk_of_not_dst I _ s (by simp [B, Prim.dst]; omega)
  generalize semXIR I B s = s0 at hM0 z0 v0 k0
  let P : ℕ → Mem → Prop := fun j M => M.size = s.M.size ∧ rd M rJ = toWord j ∧
    rd M rP = toWord (tabB + j) ∧ rd M rD = toWord (b + j) ∧ rd M rDelta = toWord δ ∧
    (∀ x < j, rdK M (b + x) = if x < δ then rdK s.M (tabB + x) else 0) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + j ≤ i) → rd M i = rd s.M i)
  have hfin := loopK_inv I body2 wf_body2 P s0 hM0 (c := rC) (n := rCn)
    (K := dD) (by decide) (by decide) (by decide) v0.2.2 (by omega)
    (fun j M M' hag hz ⟨p0, p1, p2, p3, p5, p7, p8⟩ => by
      have hr : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
        hag _ (by simp [rC, regs] at *; omega) (by simp [cTmp, regs] at *; omega)
      refine ⟨hz.trans p0, by rw [hag _ (by decide) (by decide), p1],
        by rw [hag _ (by decide) (by decide), p2], by rw [hag _ (by decide) (by decide), p3],
        by rw [hag _ (by decide) (by decide), p5], fun x hx => ?_,
        fun i hi h => by rw [hr i hi, p8 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; omega)), p7 x hx])
    ⟨z0, v0.1, by rw [v0.2.1, Nat.add_zero], by rw [k0 _ (by decide) (by decide) (by decide), hD, Nat.add_zero],
      by rw [k0 _ (by decide) (by decide) (by decide), hδ], fun x hx => absurd hx (by omega),
      fun i hi _ => k0 i (by simp [rJ, regs] at *; omega) (by simp [rP, regs] at *; omega)
        (by simp [rCn, regs] at *; omega)⟩
    (fun j s' hj hM' ⟨p0, p1, p2, p3, p5, p7, p8⟩ => by
      obtain ⟨e1, e2, e3, e4, e5⟩ := body2_sem I s' hM' p1 p2 p3 p5 (by omega) (by omega)
        (by omega) (by simp only [regs]; omega) (by simp only [regs]; omega) (by omega) (by omega)
      have hw : ∀ r, r < regs → ¬ Writes body2 r → rd (semXIR I body2 s').M r = rd s'.M r :=
        fun r hr hw => frame I body2 s' wf_body2 hM' r hr hw
      refine ⟨by rw [size_sem, p0], e2, e3.trans (by rw [Nat.add_assoc]),
        e4.trans (by rw [Nat.add_assoc]),
        by rw [hw rDelta (by decide) (by unfold body2; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p5], fun x hx => ?_, fun i hi h => ?_⟩
      · by_cases hxj : x = j
        · subst hxj
          rw [e1, rdK_eq (p8 _ (by simp only [regs]; omega) (by omega))]
        · rw [rdK_eq (e5 _ (by simp only [regs]; omega) (by omega)), p7 x (by omega)]
      · rw [e5 _ hi (by omega), p8 i hi (by omega)])
  refine ⟨fun j hj => hfin.1.2.2.2.2.2.1 j (by omega), fun i hi h => hfin.1.2.2.2.2.2.2 i hi h,
    hfin.1.2.2.2.1, hfin.2⟩


/-- **Columns `d2 + 1 + dD + c`, `c < nC`** of a row, at `b`. -/
theorem seg3_sem (I : Array Word) (s : St) (hM : Inv s.M) {nC b py Θ : ℕ}
    (hD : rd s.M rD = toWord b) (hPY : rd s.M rPY = toWord py) (hΘ : rd s.M rTh = toWord Θ)
    (hb : regs ≤ b) (hbe : b + nC ≤ s.M.size) (hb2 : b + nC + 1 < 2 ^ 64)
    (hpy : 0 < nC → py + Θ * nC < 2 ^ 64)
    (hY : ∀ c < nC, regs ≤ py + Θ * c ∧ (py + Θ * c < b ∨ b + nC ≤ py + Θ * c)) :
    (∀ c < nC, rdK (semXIR I (seg3 nC) s).M (b + c) = rdK s.M rE * rdK s.M (py + Θ * c)) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + nC ≤ i) → rd (semXIR I (seg3 nC) s).M i = rd s.M i) ∧
    rd (semXIR I (seg3 nC) s).M rD = toWord (b + nC) ∧
    Inv (semXIR I (seg3 nC) s).M := by
  have hs := hM.1
  simp only [regs] at hs hb
  rw [seg3, semXIR_seq]
  set B : XIR := .blk [.op .or rP rPY rPY, .const rCn (toWord nC)]
  have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rP, rCn]) hM
  have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
  have v0 : rd (semXIR I B s).M rP = toWord py ∧ rd (semXIR I B s).M rCn = toWord nC := by
    simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rP, rCn]; omega)) only [rd_set_self, rd_set_ne, hPY, eval_or, BitVec.or_self]
  have k0 : ∀ i, i ≠ rP → i ≠ rCn → rd (semXIR I B s).M i = rd s.M i := fun i a b =>
    rd_blk_of_not_dst I _ s (by simp [B, Prim.dst]; omega)
  generalize semXIR I B s = s0 at hM0 z0 v0 k0
  let P : ℕ → Mem → Prop := fun j M => M.size = s.M.size ∧
    rd M rP = toWord (py + Θ * j) ∧ rd M rD = toWord (b + j) ∧ rd M rE = rd s.M rE ∧
    rd M rTh = toWord Θ ∧
    (∀ x < j, rdK M (b + x) = rdK s.M rE * rdK s.M (py + Θ * x)) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + j ≤ i) → rd M i = rd s.M i)
  have hfin := loopK_inv I body3 wf_body3 P s0 hM0 (c := rC) (n := rCn)
    (K := nC) (by decide) (by decide) (by decide) v0.2 (by omega)
    (fun j M M' hag hz ⟨p0, p2, p3, p4, p6, p7, p8⟩ => by
      have hr : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
        hag _ (by simp [rC, regs] at *; omega) (by simp [cTmp, regs] at *; omega)
      refine ⟨hz.trans p0, by rw [hag _ (by decide) (by decide), p2],
        by rw [hag _ (by decide) (by decide), p3], by rw [hag _ (by decide) (by decide), p4],
        by rw [hag _ (by decide) (by decide), p6], fun x hx => ?_,
        fun i hi h => by rw [hr i hi, p8 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; omega)), p7 x hx])
    ⟨z0, by rw [v0.1, Nat.mul_zero, Nat.add_zero], by rw [k0 _ (by decide) (by decide), hD, Nat.add_zero],
      k0 _ (by decide) (by decide), by rw [k0 _ (by decide) (by decide), hΘ],
      fun x hx => absurd hx (by omega),
      fun i hi _ => k0 i (by simp [rP, regs] at *; omega) (by simp [rCn, regs] at *; omega)⟩
    (fun j s' hj hM' ⟨p0, p2, p3, p4, p6, p7, p8⟩ => by
      have hmul : Θ * j + Θ ≤ Θ * nC := by
        have := Nat.mul_le_mul_left Θ (show j + 1 ≤ nC by omega); rw [Nat.mul_succ] at this; omega
      have hpy' := hpy (by omega)
      obtain ⟨e1, e3, e4, e5⟩ := body3_sem I s' hM' p2 p3 p6 (by omega)
        (by simp only [regs]; omega) (by omega) (by omega)
      have hw : ∀ r, r < regs → ¬ Writes body3 r → rd (semXIR I body3 s').M r = rd s'.M r :=
        fun r hr hw => frame I body3 s' wf_body3 hM' r hr hw
      refine ⟨by rw [size_sem, p0], e3.trans (by rw [Nat.mul_succ, Nat.add_assoc]),
        e4.trans (by rw [Nat.add_assoc]),
        by rw [hw rE (by decide) (by unfold body3; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p4],
        by rw [hw rTh (by decide) (by unfold body3; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p6], fun x hx => ?_, fun i hi h => ?_⟩
      · by_cases hxj : x = j
        · subst hxj
          obtain ⟨y1, y2⟩ := hY x hj
          rw [e1, rdK_eq p4, rdK_eq (p8 _ y1 (by omega))]
        · rw [rdK_eq (e5 _ (by simp only [regs]; omega) (by omega)), p7 x (by omega)]
      · rw [e5 _ hi (by omega), p8 i hi (by omega)])
  exact ⟨fun j hj => hfin.1.2.2.2.2.2.1 j hj, fun i hi h => hfin.1.2.2.2.2.2.2 i hi h,
    hfin.1.2.2.1, hfin.2⟩


/-! ## One node -/

/-- **Node `k`**: row `k` of `A2f` at `b`. -/
theorem nodeIR_sem (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size)
    {Θ d2 dD nC dB mX mY tabB k b : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64}
    (hΘs : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 9) (hdD : dD < 2 ^ 9) (hnC : nC ≤ 2 ^ 6)
    (hb : regs ≤ b) (hbe : b + (d2 + 1 + dD + nC) ≤ 2 ^ 34)
    (hT : regs ≤ tabB) (hTe : tabB + 512 ≤ 2 ^ 34)
    (hdis : b + (d2 + 1 + dD + nC) ≤ tabB ∨ tabB + 512 ≤ b)
    (hdB : regs ≤ dB) (hdB2 : dB + dD < 2 ^ 34)
    (hRy : ∀ c < nC, regs ≤ mY + Θ * c + k ∧ mY + Θ * c + k < 2 ^ 34 ∧
      (mY + Θ * c + k < b ∨ b + (d2 + 1 + dD + nC) ≤ mY + Θ * c + k) ∧
      (mY + Θ * c + k < tabB ∨ tabB + 512 ≤ mY + Θ * c + k))
    (hD : ∀ j ≤ dD, rdK s.M (dB + j) = Dk.coeff j) (hDdeg : Dk.natDegree ≤ dD)
    (hδ : rd s.M rDelta = toWord Dk.natDegree)
    (hX : rdK s.M (mX + k) = X k) (hX2 : mX + k < 2 ^ 34)
    (hYm : ∀ c < nC, rdK s.M (mY + Θ * c + k) = Y c k)
    (hPX : rd s.M rPX = toWord (mX + k)) (hPY : rd s.M rPY = toWord (mY + k))
    (hDr : rd s.M rD = toWord b) (hTh : rd s.M rTh = toWord Θ) :
    (∀ j < d2 + 1 + dD + nC, rdK (semXIR I (nodeIR d2 dD nC dB tabB) s).M (b + j) =
      A2f Θ d2 dD X Dk Y k j) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + (d2 + 1 + dD + nC) ≤ i) → (i < tabB ∨ tabB + 512 ≤ i) →
      rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M i = rd s.M i) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rPX = toWord (mX + k + 1) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rPY = toWord (mY + k + 1) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rD = toWord (b + (d2 + 1 + dD + nC)) ∧
    Inv (semXIR I (nodeIR d2 dD nC dB tabB) s).M := by
  have hδ9 : Dk.natDegree < 2 ^ 9 := by omega
  have hwf := wf_nodeIR d2 dD nC dB tabB
  rw [nodeIR, semXIR_seq]
  -- y
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := rY) (p := rPX) (by decide) (by decide) hPX
    (by omega)
  have z1 := size_sem I (.load rY rPX) s
  generalize semXIR I (.load rY rPX) s = s1 at l1 l2 hM1 z1
  have hy1 : rdK s1.M rY = X k := by rw [rdK_eq l1, hX]
  have hr1 : ∀ i, regs ≤ i → rd s1.M i = rd s.M i := fun i hi => l2 i (by simp [rY, regs] at *; omega)
  rw [semXIR_seq]
  -- e
  have e1 := evalIR_sem I s1 hM1 (dD := dD) (dB := dB) (Dk := Dk) hdB (by omega)
    (fun j hj => by rw [rdK_eq (hr1 _ (by omega)), hD j hj]) hDdeg
  rw [hy1] at e1
  have er : ∀ r, r < regs → ¬ Writes (evalIR dD dB) r → rd (semXIR I (evalIR dD dB) s1).M r = rd s1.M r :=
    fun r hr hw => frame I _ s1 hwf.2.1 hM1 r hr hw
  have eh : ∀ i, regs ≤ i → rd (semXIR I (evalIR dD dB) s1).M i = rd s1.M i :=
    hframeK I _ s1 (lok_evalIR dD dB)
  have hM2 := inv_sem I hwf.2.1 hM1
  have z2 := size_sem I (evalIR dD dB) s1
  have ey : rd (semXIR I (evalIR dD dB) s1).M rY = rd s1.M rY := er rY (by decide) (by unfold evalIR evalBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega)))
  have ex : ∀ r, r = rPX ∨ r = rPY ∨ r = rD ∨ r = rTh ∨ r = rDelta →
      rd (semXIR I (evalIR dD dB) s1).M r = rd s.M r := by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      rw [er _ (by decide) (by unfold evalIR evalBody; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), l2 _ (by decide)]
  generalize semXIR I (evalIR dD dB) s1 = s2 at e1 er eh hM2 z2 ey ex
  rw [semXIR_seq]
  -- the table
  obtain ⟨t1, t2, hM3⟩ := tabIR_sem I s2 hM2 (tabB := tabB) hT (by omega) (by omega)
  have tr : ∀ r, r < regs → ¬ StW r → rd (semXIR I (tabIR tabB) s2).M r = rd s2.M r :=
    fun r hr hw => frame I _ s2 hwf.2.2.1 hM2 r hr (fun h => by rw [notw_tabIR hw] at h; exact h)
  have z3 := size_sem I (tabIR tabB) s2
  rw [rdK_eq ey, hy1] at t1
  have te : rdK (semXIR I (tabIR tabB) s2).M rE = Dk.eval (X k) := by
    rw [rdK_eq (tr _ (by decide) (by decide)), e1]
  have tx : ∀ r, r = rPX ∨ r = rPY ∨ r = rD ∨ r = rTh ∨ r = rDelta →
      rd (semXIR I (tabIR tabB) s2).M r = rd s.M r := by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> rw [tr _ (by decide) (by decide), ex _ (by simp)]
  generalize semXIR I (tabIR tabB) s2 = s3 at t1 t2 hM3 tr z3 te tx
  have h3 : ∀ i, regs ≤ i → (i < tabB ∨ tabB + 512 ≤ i) → rd s3.M i = rd s.M i := fun i hi h =>
    by rw [t2 i hi h, eh i hi, hr1 i hi]
  have hwf1 : WF (seg1 d2 tabB) := hwf.2.2.2.1
  have hwf2 : WF (seg2 dD tabB) := hwf.2.2.2.2.1
  have hwf3 : WF (seg3 nC) := hwf.2.2.2.2.2.1
  rw [semXIR_seq]
  -- columns `j ≤ d2`
  obtain ⟨a1, a2, a3, hM4⟩ := seg1_sem I s3 hM3 (d2 := d2) (tabB := tabB) (b := b)
    (δ := Dk.natDegree) (Θ := Θ) (by rw [tx _ (by simp), hDr]) (by rw [tx _ (by simp), hδ])
    (by rw [tx _ (by simp), hTh]) hδ9 hΘs hd2 hb (by omega) (by omega) hT (by omega) (by omega)
  have ar : ∀ r, r < regs → ¬ Writes (seg1 d2 tabB) r → rd (semXIR I (seg1 d2 tabB) s3).M r = rd s3.M r :=
    fun r hr hw => frame I _ s3 hwf1 hM3 r hr hw
  have z4 := size_sem I (seg1 d2 tabB) s3
  have ae : rdK (semXIR I (seg1 d2 tabB) s3).M rE = Dk.eval (X k) := by
    rw [rdK_eq (ar _ (by decide) (by unfold seg1 body1; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega)))), te]
  have ax : ∀ r, r = rPX ∨ r = rPY ∨ r = rTh ∨ r = rDelta →
      rd (semXIR I (seg1 d2 tabB) s3).M r = rd s.M r := by
    rintro r (rfl | rfl | rfl | rfl) <;> rw [ar _ (by decide) (by unfold seg1 body1; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), tx _ (by simp)]
  generalize semXIR I (seg1 d2 tabB) s3 = s4 at a1 a2 a3 hM4 ar z4 ae ax
  rw [semXIR_seq]
  -- columns `d2 + 1 + i`
  obtain ⟨b1, b2, b3, hM5⟩ := seg2_sem I s4 hM4 (dD := dD) (tabB := tabB) (b := b + d2 + 1)
    (δ := Dk.natDegree) a3 (by rw [ax _ (by simp), hδ]) hδ9 hdD (by omega) (by omega) (by omega)
    hT (by omega) (by omega)
  have br : ∀ r, r < regs → ¬ Writes (seg2 dD tabB) r → rd (semXIR I (seg2 dD tabB) s4).M r = rd s4.M r :=
    fun r hr hw => frame I _ s4 hwf2 hM4 r hr hw
  have z5 := size_sem I (seg2 dD tabB) s4
  have be : rdK (semXIR I (seg2 dD tabB) s4).M rE = Dk.eval (X k) := by
    rw [rdK_eq (br _ (by decide) (by unfold seg2 body2; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega)))), ae]
  have bx : ∀ r, r = rPX ∨ r = rPY ∨ r = rTh →
      rd (semXIR I (seg2 dD tabB) s4).M r = rd s.M r := by
    rintro r (rfl | rfl | rfl) <;> rw [br _ (by decide) (by unfold seg2 body2; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), ax _ (by simp)]
  generalize semXIR I (seg2 dD tabB) s4 = s5 at b1 b2 b3 hM5 br z5 be bx
  have h5 : ∀ i, regs ≤ i → (i < b ∨ b + (d2 + 1 + dD) ≤ i) → (i < tabB ∨ tabB + 512 ≤ i) →
      rd s5.M i = rd s.M i := fun i hi h h' => by
    rw [b2 i hi (by omega), a2 i hi (by omega), h3 i hi h']
  rw [semXIR_seq]
  -- columns `d2 + 1 + dD + c`
  obtain ⟨c1, c2, c3, hM6⟩ := seg3_sem I s5 hM5 (nC := nC) (b := b + d2 + 1 + dD) (py := mY + k)
    (Θ := Θ) b3 (by rw [bx _ (by simp), hPY]) (by rw [bx _ (by simp), hTh]) (by omega) (by omega)
    (by omega) (fun hn => by
      obtain ⟨-, y2, -, -⟩ := hRy (nC - 1) (by omega)
      have : Θ * nC = Θ * (nC - 1) + Θ := by
        rw [← Nat.mul_succ]; congr 1; omega
      have : Θ ≤ 2 ^ 12 := hΘs
      omega)
    (fun c hc => by obtain ⟨y1, -, y3, -⟩ := hRy c hc; constructor <;> omega)
  have cr : ∀ r, r < regs → ¬ Writes (seg3 nC) r → rd (semXIR I (seg3 nC) s5).M r = rd s5.M r :=
    fun r hr hw => frame I _ s5 hwf3 hM5 r hr hw
  have cx : ∀ r, r = rPX ∨ r = rPY → rd (semXIR I (seg3 nC) s5).M r = rd s.M r := by
    rintro r (rfl | rfl) <;> rw [cr _ (by decide) (by unfold seg3 body3; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), bx _ (by simp)]
  generalize semXIR I (seg3 nC) s5 = s6 at c1 c2 c3 hM6 cr cx
  -- the pointers
  obtain ⟨d1, d2', d3, hM7⟩ := add2_step I s6 hM6 (a := rPX) (b := rPY) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [cx _ (by simp), hPX]) (by rw [cx _ (by simp), hPY])
  have dh : ∀ i, regs ≤ i → rd (semXIR I (.blk [.op .add rPX rPX cOne, .op .add rPY rPY cOne]) s6).M i =
      rd s6.M i := fun i hi => d3 i (by simp [rPX, regs] at *; omega) (by simp [rPY, regs] at *; omega)
  refine ⟨fun j hj => ?_, fun i hi h h' => ?_, d1, d2', ?_, hM7⟩
  · rw [rdK_eq (dh _ (by omega))]
    unfold A2f
    by_cases hj1 : j ≤ d2
    · rw [if_pos hj1, rdK_eq (c2 _ (by omega) (by omega)), rdK_eq (b2 _ (by omega) (by omega)),
        a1 j hj1, t1 j (by omega), te]
    · rw [if_neg hj1]
      by_cases hj2 : j < d2 + 1 + dD
      · rw [if_pos hj2, rdK_eq (c2 _ (by omega) (by omega))]
        have := b1 (j - (d2 + 1)) (by omega)
        rw [show b + d2 + 1 + (j - (d2 + 1)) = b + j by omega] at this
        rw [this, rdK_eq (a2 _ (by omega) (by omega)), t1 _ (by omega)]
      · rw [if_neg hj2]
        have := c1 (j - (d2 + 1 + dD)) (by omega)
        rw [show b + d2 + 1 + dD + (j - (d2 + 1 + dD)) = b + j by omega] at this
        obtain ⟨y1, -, y3, y4⟩ := hRy (j - (d2 + 1 + dD)) (by omega)
        rw [this, be, ← hYm _ (by omega)]
        congr 1
        rw [show mY + k + Θ * (j - (d2 + 1 + dD)) = mY + Θ * (j - (d2 + 1 + dD)) + k by omega]
        exact rdK_eq (h5 _ y1 (by omega) y4)
  · rw [dh i hi, c2 i hi (by omega), h5 i hi (by omega) h']
  · rw [d3 _ (by decide) (by decide), c3]; congr 1; omega


/-! ## The program -/

theorem wf_buildIR (Θ d2 dD nC dB mX mY a2B tabB : ℕ) : WF (buildIR Θ d2 dD nC dB mX mY a2B tabB) := by
  refine ⟨by simp +decide [WF, Prim.dst, rNn, rPX, rPY, rD, rTh], ⟨by decide, by decide, by decide⟩,
    by decide, fun h => ?_, wf_nodeIR d2 dD nC dB tabB⟩
  have hn : ¬ StW 100 := by decide
  simp (disch := first | decide | omega) only [nodeIR, evalIR, evalBody, seg1, seg2, seg3, body1, body2, body3,
    Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or,
    exists_false, Prim.dst, notw_tabIR hn, rNc, rY, rE, rPw, rT, rC, rCn, rP, rJ, rF, rV, rD, rPX, rPY,
    cTmp, rDelta] at h
  omega

theorem writes_buildIR {Θ d2 dD nC dB mX mY a2B tabB q : ℕ}
    (h : Writes (buildIR Θ d2 dD nC dB mX mY a2B tabB) q) : Wr q := by
  by_contra hn
  have hs : ¬ StW q := by simp only [Wr, StW] at *; omega
  simp only [Wr, not_or, not_and, not_lt] at hn
  simp (disch := omega) only [buildIR, nodeIR, evalIR, evalBody, seg1, seg2, seg3, body1, body2, body3,
    Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or,
    exists_false, Prim.dst, notw_tabIR hs, rNc, rNn, rY, rE, rPw, rT, rC, rCn, rP, rJ, rF, rV, rD,
    rPX, rPY, rTh, cTmp, rDelta] at h
  omega

theorem noLoopT_buildIR (Θ d2 dD nC dB mX mY a2B tabB : ℕ) :
    NoLoopT (buildIR Θ d2 dD nC dB mX mY a2B tabB) := by
  have hs : ∀ v, NoLoopT (stages tabB v) := by
    intro v; induction v with
    | zero => trivial
    | succ v ih => simp [stages, stage, wIR, fillIR, wBody, fillBody, NoLoopT, mulK, addK, invK,
        noLoopT_copyPoint, ih]
  simp [buildIR, nodeIR, evalIR, evalBody, tabIR, seg1, seg2, seg3, body1, body2, body3, NoLoopT,
    mulK, addK, hs]

theorem hasOutF_buildIR (Θ d2 dD nC dB mX mY a2B tabB : ℕ) :
    Lvm6.FD.hasOutF (buildIR Θ d2 dD nC dB mX mY a2B tabB) = false := by
  have hs : ∀ v, Lvm6.FD.hasOutF (stages tabB v) = false := by
    intro v; induction v with
    | zero => rfl
    | succ v ih => simp [stages, stage, wIR, fillIR, wBody, fillBody, Lvm6.FD.hasOutF, ih, mulK, addK,
        invK, hasOutF_copyPoint]
  simp [buildIR, nodeIR, evalIR, evalBody, tabIR, seg1, seg2, seg3, body1, body2, body3,
    Lvm6.FD.hasOutF, mulK, addK, hs]


theorem mul_lt_mul_aux {N k k' j : ℕ} (hk : k' < k) (hj : j < N) : N * k' + j < N * k := by
  have := Nat.mul_le_mul_left N (show k' + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega

/-- **`buildIR_sem` with the input cells in the heap** (`hRr`: the cells of `Dk`, `X`, `Y` are
not registers; the statement is otherwise `buildIR_sem`'s). -/
theorem buildIR_sem' (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size)
    {Θ d2 dD nC dB mX mY a2B tabB : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64}
    (hΘ : dD < Θ) (hΘs : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 9) (hdD : dD < 2 ^ 9) (hnC : nC ≤ 2 ^ 6)
    (hA2 : regs ≤ a2B) (hA2e : a2B + (d2 + 1 + dD + nC) * Θ ≤ 2 ^ 34)
    (hT : regs ≤ tabB) (hTe : tabB + 512 ≤ 2 ^ 34)
    (hdisjAT : a2B + (d2 + 1 + dD + nC) * Θ ≤ tabB ∨ tabB + 512 ≤ a2B)
    (hRd : ∀ x, (dB ≤ x ∧ x ≤ dB + dD) ∨ (mX ≤ x ∧ x < mX + Θ) ∨ (mY ≤ x ∧ x < mY + Θ * nC) →
      x < 2 ^ 34 ∧ (x < a2B ∨ a2B + (d2 + 1 + dD + nC) * Θ ≤ x) ∧ (x < tabB ∨ tabB + 512 ≤ x))
    (hRr : ∀ x, (dB ≤ x ∧ x ≤ dB + dD) ∨ (mX ≤ x ∧ x < mX + Θ) ∨ (mY ≤ x ∧ x < mY + Θ * nC) →
      regs ≤ x)
    (hD : ∀ j ≤ dD, rdK s.M (dB + j) = Dk.coeff j) (hDdeg : Dk.natDegree ≤ dD)
    (hδ : rd s.M rDelta = toWord Dk.natDegree)
    (hXm : ∀ k < Θ, rdK s.M (mX + k) = X k)
    (hYm : ∀ c < nC, ∀ k < Θ, rdK s.M (mY + Θ * c + k) = Y c k) :
    (∀ k < Θ, ∀ j < d2 + 1 + dD + nC,
      rdK (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M (a2B + (d2 + 1 + dD + nC) * k + j) =
        A2f Θ d2 dD X Dk Y k j) ∧
    (∀ x, (12 ≤ x ∧ x < 100) ∨ 140 ≤ x → (x < a2B ∨ a2B + (d2 + 1 + dD + nC) * Θ ≤ x) →
      (x < tabB ∨ tabB + 512 ≤ x) →
      rd (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M x = rd s.M x) ∧
    Inv (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M ∧
    (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).o = s.o := by
  set N := d2 + 1 + dD + nC with hN
  have hwf := wf_buildIR Θ d2 dD nC dB mX mY a2B tabB
  have hs := hM.1
  simp only [regs] at hs hA2 hT
  -- the inputs
  have hdB : regs ≤ dB := hRr dB (Or.inl ⟨le_refl _, by omega⟩)
  have hdB2 : dB + dD < 2 ^ 34 := (hRd (dB + dD) (Or.inl ⟨by omega, le_refl _⟩)).1
  have hYc : ∀ c < nC, ∀ k < Θ, mY ≤ mY + Θ * c + k ∧ mY + Θ * c + k < mY + Θ * nC := by
    intro c hc k hk
    have := mul_lt_mul_aux (N := Θ) (j := k) hc hk; omega
  have key : (∀ k < Θ, ∀ j < N, rdK (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M
        (a2B + N * k + j) = A2f Θ d2 dD X Dk Y k j) ∧
      (∀ i, regs ≤ i → (i < a2B ∨ a2B + N * Θ ≤ i) → (i < tabB ∨ tabB + 512 ≤ i) →
        rd (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M i = rd s.M i) := by
    rw [buildIR, semXIR_seq]
    set B : XIR := .blk [.const rNn (toWord Θ), .const rPX (toWord mX), .const rPY (toWord mY),
        .const rD (toWord a2B), .const rTh (toWord Θ)]
    have hM0 := inv_sem I (P := B) (by simp +decide [B, WF, Prim.dst, rNn, rPX, rPY, rD, rTh]) hM
    have z0 : (semXIR I B s).M.size = s.M.size := size_sem ..
    have v0 : rd (semXIR I B s).M rNn = toWord Θ ∧ rd (semXIR I B s).M rPX = toWord mX ∧
        rd (semXIR I B s).M rPY = toWord mY ∧ rd (semXIR I B s).M rD = toWord a2B ∧
        rd (semXIR I B s).M rTh = toWord Θ ∧ rd (semXIR I B s).M rDelta = rd s.M rDelta := by
      simp only [B, sem_blk', runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set, rNn, rPX, rPY, rD, rTh]; omega)) only [rd_set_self, rd_set_ne]
    have k0 : ∀ i, regs ≤ i → rd (semXIR I B s).M i = rd s.M i := fun i hi =>
      hframeK I B s (by simp +decide [B, LoK, Prim.dst, rNn, rPX, rPY, rD, rTh, regs]) i hi
    generalize semXIR I B s = s0 at hM0 z0 v0 k0
    let P : ℕ → Mem → Prop := fun k M => M.size = s.M.size ∧
      rd M rPX = toWord (mX + k) ∧ rd M rPY = toWord (mY + k) ∧ rd M rD = toWord (a2B + N * k) ∧
      rd M rTh = toWord Θ ∧ rd M rDelta = rd s.M rDelta ∧
      (∀ k' < k, ∀ j < N, rdK M (a2B + N * k' + j) = A2f Θ d2 dD X Dk Y k' j) ∧
      (∀ i, regs ≤ i → (i < a2B ∨ a2B + N * k ≤ i) → (i < tabB ∨ tabB + 512 ≤ i) → rd M i = rd s.M i)
    have hfin := loopK_inv I (nodeIR d2 dD nC dB tabB) (wf_nodeIR ..) P s0 hM0 (c := rNc)
      (n := rNn) (K := Θ) (by decide) (by decide) (by decide) v0.1 (by omega)
      (fun j M M' hag hz ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ => by
        have hr : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
          hag _ (by simp [rNc, regs] at *; omega) (by simp [cTmp, regs] at *; omega)
        refine ⟨hz.trans p0, by rw [hag _ (by decide) (by decide), p1],
          by rw [hag _ (by decide) (by decide), p2], by rw [hag _ (by decide) (by decide), p3],
          by rw [hag _ (by decide) (by decide), p4], by rw [hag _ (by decide) (by decide), p5],
          fun k' hk' x hx => ?_, fun i hi h h' => by rw [hr i hi, p7 i hi h h']⟩
        rw [rdK_eq (hr _ (by simp only [regs]; omega)), p6 k' hk' x hx])
      ⟨z0, by rw [v0.2.1, Nat.add_zero], by rw [v0.2.2.1, Nat.add_zero],
        by rw [v0.2.2.2.1, Nat.mul_zero, Nat.add_zero], v0.2.2.2.2.1, v0.2.2.2.2.2,
        fun k' hk' => absurd hk' (by omega), fun i hi _ _ => k0 i hi⟩
      (fun k s' hk hM' ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ => by
        have hNk : N * k + N ≤ N * Θ := by
          have := Nat.mul_le_mul_left N (show k + 1 ≤ Θ by omega); rw [Nat.mul_succ] at this; omega
        have hNΘ : N * Θ = (d2 + 1 + dD + nC) * Θ := by rw [hN]
        have hin : ∀ x, (dB ≤ x ∧ x ≤ dB + dD) ∨ (mX ≤ x ∧ x < mX + Θ) ∨ (mY ≤ x ∧ x < mY + Θ * nC) →
            rd s'.M x = rd s.M x := fun x hx => by
          obtain ⟨r1, r2, r3⟩ := hRd x hx
          exact p7 x (hRr x hx) (by omega) r3
        obtain ⟨n1, n2, n3, n4, n5, hM''⟩ := nodeIR_sem I s' hM' (by omega) (Θ := Θ) (d2 := d2)
          (dD := dD) (nC := nC) (dB := dB) (mX := mX) (mY := mY) (tabB := tabB) (k := k)
          (b := a2B + N * k) (X := X) (Dk := Dk) (Y := Y) hΘs hd2 hdD hnC (by simp only [regs]; omega)
          (by omega) (by simp only [regs]; omega) hTe (by omega) hdB hdB2
          (fun c hc => by
            have hx := hYc c hc k hk
            obtain ⟨r1, r2, r3⟩ := hRd _ (Or.inr (Or.inr hx))
            exact ⟨hRr _ (Or.inr (Or.inr hx)), r1, by omega, r3⟩)
          (fun j hj => by rw [rdK_eq (hin _ (Or.inl ⟨by omega, by omega⟩)), hD j hj]) hDdeg
          (by rw [p5, hδ]) (by rw [rdK_eq (hin _ (Or.inr (Or.inl ⟨by omega, by omega⟩))), hXm k hk])
          (by have := (hRd (mX + k) (Or.inr (Or.inl ⟨by omega, by omega⟩))).1; omega)
          (fun c hc => by rw [rdK_eq (hin _ (Or.inr (Or.inr (hYc c hc k hk)))), hYm c hc k hk])
          p1 p2 p3 p4
        have hw : ∀ r, r < regs → ¬ Writes (nodeIR d2 dD nC dB tabB) r →
            rd (semXIR I (nodeIR d2 dD nC dB tabB) s').M r = rd s'.M r :=
          fun r hr hw => frame I _ s' (wf_nodeIR ..) hM' r hr hw
        have hnw : ∀ r, ¬ Wr r → ¬ Writes (nodeIR d2 dD nC dB tabB) r := fun r hr hw' =>
          hr (writes_buildIR (Θ := Θ) (mX := mX) (mY := mY) (a2B := a2B) (Or.inr (Or.inr (Or.inr hw'))))
        refine ⟨by rw [size_sem, p0], n3.trans (by rw [Nat.add_assoc]), n4.trans (by rw [Nat.add_assoc]),
          n5.trans (by rw [Nat.mul_succ, Nat.add_assoc]),
          by rw [hw rTh (by decide) (by unfold nodeIR evalIR evalBody seg1 seg2 seg3 body1 body2 body3; ((simp (disch := decide) only [Writes, mulK, addK, mulKC, redC, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left, or_false, false_or, exists_false, Prim.dst, Lvm6.Whir.PQ.X13.notw_copyPoint, Lvm6.Whir.PQ.X13.notw_invK, Lvm6.Whir.PQ.X13.notw_tabIR, rNc, rNn, rPX, rPY, rD, rY, rE, rPw, rT, rC, rCn, rP, rW, rWd, rA, rPt, rPv, rH, rIv, rQ, rJ, rF, rTh, rV, cTmp, cOne, cRed, rDelta] <;> first | decide | omega))), p4],
          by rw [hw rDelta (by decide) (hnw _ (by simp [Wr, rDelta])), p5], fun k' hk' x hx => ?_,
          fun i hi h h' => ?_⟩
        · by_cases hkk : k' = k
          · subst hkk; exact n1 x hx
          · have := mul_lt_mul_aux (N := N) (k := k) (k' := k') (j := x) (by omega) hx
            rw [rdK_eq (n2 _ (by simp only [regs]; omega) (by omega) (by omega)), p6 k' (by omega) x hx]
        · rw [n2 i hi (by rw [Nat.mul_succ] at h; omega) h', p7 i hi (by rw [Nat.mul_succ] at h; omega) h'])
    exact ⟨hfin.1.2.2.2.2.2.2.1, hfin.1.2.2.2.2.2.2.2⟩
  refine ⟨?_, ?_, inv_sem I hwf hM, Lvm6.FD.sem_oF I _ s (hasOutF_buildIR ..)⟩
  · intro k hk j hj
    rw [show (d2 + 1 + dD + nC) * k = N * k by rw [hN]]
    exact key.1 k hk j hj
  · intro x hx h h'
    by_cases hxr : x < regs
    · rw [frame I _ s hwf hM x hxr (fun hw => by
        have := writes_buildIR hw; simp only [Wr] at this; omega)]
    · exact key.2 x (by omega) (by rw [show N * Θ = (d2 + 1 + dD + nC) * Θ by rw [hN]]; omega) h'

end Lvm6.Whir.PQ.X13


end

-- ===== module GX1 =====
section

set_option autoImplicit false

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X

attribute [local irreducible] entryK storeM

/-! ## Registers of the Gauss block -/
def gD : ℕ := 64
def gS : ℕ := 65
def gA : ℕ := 66
def gF : ℕ := 67
def gU : ℕ := 68
def gV : ℕ := 69
def gT1 : ℕ := 70
def gT2 : ℕ := 71
def gC1 : ℕ := 72
def gN1 : ℕ := 73

/-- One cell of the linear map: `M[d] := a·M[d] + f·M[s]`, then `d += 1`, `s += 1`. -/
def linBody : XIR :=
  .seq (.load gU gD) (.seq (.load gV gS) (.seq (mulK gT1 gA gU) (.seq (mulK gT2 gF gV)
    (.seq (.blk [.op .xor gT1 gT1 gT2]) (.seq (.store gD gT1) (.blk [.op .add gD gD cOne, .op .add gS gS cOne]))))))

theorem wf_linBody : WF linBody := by
  refine (Lvm6.Subfield32.Static.wellFormed_iff _).1 ?_
  decide

theorem linBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {d0 s0 : ℕ} (hd : regs ≤ d0)
    (hds : d0 < s.M.size) (hd2 : d0 + 1 < 2 ^ 64) (hss : regs ≤ s0) (hs2 : s0 + 1 < 2 ^ 64)
    (hD : rd s.M gD = toWord d0) (hS : rd s.M gS = toWord s0) :
    rdK (semXIR I linBody s).M d0 = rdK s.M gA * rdK s.M d0 + rdK s.M gF * rdK s.M s0 ∧
    rd (semXIR I linBody s).M gD = toWord (d0 + 1) ∧ rd (semXIR I linBody s).M gS = toWord (s0 + 1) ∧
    (∀ x, regs ≤ x → x ≠ d0 → rd (semXIR I linBody s).M x = rd s.M x) := by
  have hs := hM.1
  simp only [regs] at hs hd hss
  simp only [linBody, Lvm.X.semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := gU) (p := gD) (by decide) (by decide) hD (by omega)
  have z1 := size_sem I (.load gU gD) s
  generalize semXIR I (.load gU gD) s = s1 at l1 l2 hM1 z1
  obtain ⟨m1, m2, hM2⟩ := load_sem I s1 hM1 (d := gV) (p := gS) (by decide) (by decide)
    (by rw [l2 _ (by decide), hS]) (by omega)
  have z2 := size_sem I (.load gV gS) s1
  generalize semXIR I (.load gV gS) s1 = s2 at m1 m2 hM2 z2
  have k3 := mulK_sem (I := I) (s := s2) hM2 (d := gT1) (a := gA) (b := gU) (by decide) (by decide) (by decide) (by decide)
  have f3 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ gT1 → rd (semXIR I (mulK gT1 gA gU) s2).M i = rd s2.M i :=
    fun i h1 h2 => by rw [mulK, sem_blk]; exact mulKC_frame _ _ _ h1 h2 _
  have hM3 := inv_sem I (wf_mulK gT1 gA gU (by decide)) hM2
  have z3 := size_sem I (mulK gT1 gA gU) s2
  generalize semXIR I (mulK gT1 gA gU) s2 = s3 at k3 f3 hM3 z3
  have k4 := mulK_sem (I := I) (s := s3) hM3 (d := gT2) (a := gF) (b := gV) (by decide) (by decide) (by decide) (by decide)
  have f4 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ gT2 → rd (semXIR I (mulK gT2 gF gV) s3).M i = rd s3.M i :=
    fun i h1 h2 => by rw [mulK, sem_blk]; exact mulKC_frame _ _ _ h1 h2 _
  have hM4 := inv_sem I (wf_mulK gT2 gF gV (by decide)) hM3
  have z4 := size_sem I (mulK gT2 gF gV) s3
  generalize semXIR I (mulK gT2 gF gV) s3 = s4 at k4 f4 hM4 z4
  have k5 : rdK (semXIR I (.blk [.op .xor gT1 gT1 gT2]) s4).M gT1 = rdK s4.M gT1 + rdK s4.M gT2 :=
    addK_sem (d := gT1) (a := gT1) (b := gT2) hM4 (by decide)
  have f5 : ∀ i, i ≠ gT1 → rd (semXIR I (.blk [.op .xor gT1 gT1 gT2]) s4).M i = rd s4.M i :=
    fun i h => rd_blk_of_not_dst I _ s4 (by simp [Prim.dst]; exact Ne.symm h)
  have hM5 := inv_sem I (P := .blk [.op .xor gT1 gT1 gT2]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide)) hM4
  have z5 := size_sem I (.blk [.op .xor gT1 gT1 gT2]) s4
  generalize semXIR I (.blk [.op .xor gT1 gT1 gT2]) s4 = s5 at k5 f5 hM5 z5
  -- the pointer gD survives to s5
  have pD : rd s5.M gD = toWord d0 := by
    rw [f5 _ (by decide), f4 _ (by decide) (by decide), f3 _ (by decide) (by decide), m2 _ (by decide),
      l2 _ (by decide), hD]
  obtain ⟨c1, c2, hM6⟩ := store_sem I s5 hM5 (p := gD) (v := gT1) (x := d0) (by decide) (by decide) pD
    (by simp only [regs]; omega) (by omega) (by omega)
  have z6 := size_sem I (.store gD gT1) s5
  generalize semXIR I (.store gD gT1) s5 = s6 at c1 c2 hM6 z6
  -- back to s: cells outside the registers touched
  have e5 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ gT1 → i ≠ gT2 → i ≠ gU → i ≠ gV → rd s5.M i = rd s.M i :=
    fun i h1 h2 h3 h4 h5 => by
      rw [f5 _ h2, f4 _ h1 h3, f3 _ h1 h2, m2 _ h5, l2 _ h4]
  have h1c : rd s6.M cOne = 1 := hM6.2 0 (by decide)
  have v5 : rdK s5.M gT1 = rdK s.M gA * rdK s.M d0 + rdK s.M gF * rdK s.M s0 := by
    rw [k5, rdK_eq (f4 gT1 (by decide) (by decide)), k3, k4, rdK_eq (f3 gF (by decide) (by decide)),
      rdK_eq (f3 gV (by decide) (by decide)), rdK_eq m1, rdK_eq (m2 gA (by decide)), rdK_eq (m2 gU (by decide)),
      rdK_eq (m2 gF (by decide)), rdK_eq l1, rdK_eq (l2 gA (by decide)), rdK_eq (l2 gF (by decide)),
      rdK_eq (l2 s0 (by simp only [gU]; omega))]
  have e6 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ gT1 → i ≠ gT2 → i ≠ gU → i ≠ gV → i ≠ d0 → i ≠ cTmp → rd s6.M i = rd s.M i :=
    fun i h1 h2 h3 h4 h5 h6 h7 => (c2 i h6 h7).trans (e5 i h1 h2 h3 h4 h5)
  have hsz6 : 256 ≤ s6.M.size := by omega
  refine ⟨?_, ?_, ?_, fun x hx hxd => ?_⟩
  · rw [rdK_eq (rd_blk_of_not_dst I _ s6 (by simp [Prim.dst, gD, gS]; omega)), rdK_eq c1, v5]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [gD]; omega), h1c,
      e6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [gD]; omega) (by decide), hD,
      add_one_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, gS]; omega), rd_set_ne (by decide), rd_set_ne (by decide), h1c,
      e6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [gS]; omega) (by decide), hS,
      add_one_toWord]
  · simp only [regs] at hx
    rw [rd_blk_of_not_dst I _ s6 (by simp [Prim.dst, gD, gS]; omega),
      e6 x (by omega) (by simp only [gT1]; omega) (by simp only [gT2]; omega) (by simp only [gU]; omega)
        (by simp only [gV]; omega) hxd (by simp only [cTmp]; omega)]

/-- `n` cells `M[d + q] := a·M[d + q] + f·M[s + q]` from the pointers `gD = d`, `gS = s`. -/
def linLoop (n : ℕ) : XIR := .seq (.blk [.const gN1 (toWord n)]) (.loopK gC1 gN1 (toWord n) linBody)

theorem wf_linLoop (n : ℕ) : WF (linLoop n) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem nw_linBody {r : ℕ} (hr : r ≠ gU ∧ r ≠ gV ∧ r ≠ gT1 ∧ r ≠ gT2 ∧ r ≠ gD ∧ r ≠ gS ∧ r ≠ cTmp ∧
    (r < 5 ∨ 9 ≤ r)) : ¬ Writes linBody r := by
  rw [← Lvm6.Subfield32.Static.writesB_iff]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  simp only [linBody, Lvm6.Subfield32.Static.writesB, mulK, mulKC, redC, List.cons_append, List.nil_append,
    List.any_cons, List.any_nil, Prim.dst, beq_iff_eq, Bool.or_false, Bool.or_eq_true, not_or, 
    gU, gV, gT1, gT2, gD, gS, cTmp] at *
  omega

theorem linLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n d0 s0 : ℕ} (hd : regs ≤ d0)
    (hdn : d0 + n ≤ s.M.size) (hd2 : d0 + n < 2 ^ 64) (hss : regs ≤ s0) (hs2 : s0 + n < 2 ^ 64)
    (hdisj : ∀ q < n, s0 + q < d0 ∨ d0 + n ≤ s0 + q)
    (hD : rd s.M gD = toWord d0) (hS : rd s.M gS = toWord s0) :
    (∀ q < n, rdK (semXIR I (linLoop n) s).M (d0 + q) =
      rdK s.M gA * rdK s.M (d0 + q) + rdK s.M gF * rdK s.M (s0 + q)) ∧
    rd (semXIR I (linLoop n) s).M gD = toWord (d0 + n) ∧ rd (semXIR I (linLoop n) s).M gS = toWord (s0 + n) ∧
    (∀ x, regs ≤ x → (x < d0 ∨ d0 + n ≤ x) → rd (semXIR I (linLoop n) s).M x = rd s.M x) := by
  have hs := hM.1
  simp only [regs] at hs hd hss
  rw [linLoop, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const gN1 (toWord n)]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have n0 : rd (semXIR I (.blk [.const gN1 (toWord n)]) s).M gN1 = toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [gN1]; omega)]
  have k0 : ∀ r, r ≠ gN1 → rd (semXIR I (.blk [.const gN1 (toWord n)]) s).M r = rd s.M r :=
    fun r hr => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z0 := size_sem I (.blk [.const gN1 (toWord n)]) s
  generalize semXIR I (.blk [.const gN1 (toWord n)]) s = s0' at hM0 n0 k0 z0
  have hn64 : n < 2 ^ 64 := by omega
  let P : ℕ → St → Prop := fun j t => Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M gD = toWord (d0 + j) ∧ rd t.M gS = toWord (s0 + j) ∧
    rd t.M gA = rd s.M gA ∧ rd t.M gF = rd s.M gF ∧
    (∀ q < j, rdK t.M (d0 + q) = rdK s.M gA * rdK s.M (d0 + q) + rdK s.M gF * rdK s.M (s0 + q)) ∧
    (∀ x, 256 ≤ x → (x < d0 ∨ d0 + j ≤ x) → rd t.M x = rd s.M x)
  have hE : ∀ i, i ≠ gC1 → i ≠ cTmp → rd (entryK gC1 gN1 (toWord n) s0'.M) i = rd s0'.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC1 gN1 (toWord n) s0'.M, s0'.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, ?_,
      fun q hq => absurd hq (by omega), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hD, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hS, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide)]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide)]
    · rw [hE _ (by simp only [gC1]; omega) (by simp only [cTmp]; omega), k0 _ (by simp only [gN1]; omega)]
  have hstep : ∀ j t, j < n → P j t → P (j + 1) (decS gC1 (semXIR I linBody t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨b1, b2, b3, b4⟩ := linBody_sem I t i1 (d0 := d0 + j) (s0 := s0 + j) (by simp only [regs]; omega)
      (by omega) (by omega) (by simp only [regs]; omega) (by omega) i3 i4
    have bI := inv_sem I wf_linBody i1
    have bz := size_sem I linBody t
    have fr : ∀ r, r < 256 → ¬ Writes linBody r → rd (semXIR I linBody t).M r = rd t.M r :=
      fun r hr hw => frame I linBody t wf_linBody i1 r hr hw
    have dc : ∀ i, i ≠ gC1 → rd (decS gC1 (semXIR I linBody t)).M i = rd (semXIR I linBody t).M i :=
      fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS bI (by decide), by rw [size_decS, bz, i2], ?_, ?_, ?_, ?_, fun q hq => ?_, fun x hx hx' => ?_⟩
    · rw [dc _ (by decide), b2, Nat.add_assoc]
    · rw [dc _ (by decide), b3, Nat.add_assoc]
    · rw [dc _ (by decide), fr _ (by decide) (nw_linBody (by decide)), i5]
    · rw [dc _ (by decide), fr _ (by decide) (nw_linBody (by decide)), i6]
    · rw [rdK_eq (dc _ (by simp only [gC1]; omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
      · rw [rdK_eq (b4 _ (by simp only [regs]; omega) (by omega)), i7 q hq]
      · rw [hq, b1, rdK_eq i5, rdK_eq i6, rdK_eq (i8 _ (by omega) (by omega)),
          rdK_eq (i8 _ (by omega) (by rcases hdisj j hj with h | h <;> omega))]
    · rw [dc _ (by simp only [gC1]; omega), b4 _ (by simp only [regs]; omega) (by omega), i8 x hx (by omega)]
  have := loopK_run I linBody P s0' hM0 (by decide) (by decide) (by decide) n0 hn64 h0 hstep
  obtain ⟨-, -, r3, r4, -, -, r7, r8⟩ := this
  exact ⟨r7, r3, r4, fun x hx hx' => r8 x (by simp only [regs] at hx; omega) hx'⟩

end Lvm6.Whir.PQ.X13

end

-- ===== module GX2 =====
section

set_option autoImplicit false

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X

attribute [local irreducible] entryK storeM

def gI : ℕ := 74
def gC0 : ℕ := 75
def gN0 : ℕ := 76
def gP : ℕ := 77
def gC2 : ℕ := 78
def gN2 : ℕ := 79
def gR : ℕ := 80
def gK : ℕ := 81
def gFl : ℕ := 82
def gFd : ℕ := 83
def gJ : ℕ := 84
def gQ : ℕ := 85
def gC3 : ℕ := 86
def gN3 : ℕ := 87
def gIv : ℕ := 88
def gW : ℕ := 89
def gE : ℕ := 90
def gRA : ℕ := 91

-- (tactic `ro` expanded in place at its uses)

-- (tactic `rset` expanded in place at its uses)

/-- After a block, a register it does not name. -/
theorem rd_blk_keep (I : Array Word) (ps : List Prim) (s : St) {r : ℕ}
    (h : ∀ p ∈ ps, p.dst ≠ r) : rd (semXIR I (.blk ps) s).M r = rd s.M r := rd_blk_of_not_dst I ps s h

theorem rd_cOne {M : Mem} (h : Inv M) : rd M cOne = 1 := h.2 0 (by decide)

theorem rdK_one {M : Mem} {r : ℕ} (h : rd M r = 1) : rdK M r = 1 := by rw [rdK, h]; rfl

theorem rdK_zero {M : Mem} {r : ℕ} (h : rd M r = 0) : rdK M r = 0 := by rw [rdK, h]; rfl

theorem nwr {P : XIR} {r : ℕ} (h : Lvm6.Subfield32.Static.writesB P r = false) : ¬ Writes P r := by
  rw [← Lvm6.Subfield32.Static.writesB_iff, h]; decide

/-! ## R2: the reduction against the pivot rows -/

/-- One pivot `p`: if `piv[p]`, `w += A[i][p]·T[p]`; then `p += 1`, `gR += N`. -/
def redBody (N pB wB : ℕ) : XIR :=
  .seq (.blk [.const gK (toWord pB), .op .add gK gK gP]) (.seq (.load gFl gK)
    (.seq (.ite gFl (.seq (.blk [.op .add gK gRA gP]) (.seq (.load gF gK)
        (.seq (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) (linLoop N)))) (.blk []))
      (.blk [.op .add gP gP cOne, .const gK (toWord N), .op .add gR gR gK])))

theorem wf_redBody (N pB wB : ℕ) : WF (redBody N pB wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem redBody_sem (I : Array Word) (t : St) (hM : Inv t.M) {N pB wB tB ra p : ℕ}
    (hsz : 2 ^ 34 ≤ t.M.size)
    (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 34) (hpB : 256 ≤ pB) (hpe : pB + p < 2 ^ 34)
    (hra : 256 ≤ ra + p) (hrae : ra + p < 2 ^ 34) (htb : 256 ≤ tB + N * p) (hte : tB + N * p + N ≤ 2 ^ 34)
    (hdisW : wB + N ≤ tB + N * p ∨ tB + N * p + N ≤ wB)
    (hdisP : pB + p < wB ∨ wB + N ≤ pB + p) (hdisA : ra + p < wB ∨ wB + N ≤ ra + p)
    (hP : rd t.M gP = toWord p) (hR : rd t.M gR = toWord (tB + N * p)) (hRA : rd t.M gRA = toWord ra)
    (hpiv : rd t.M (pB + p) = 0 ∨ rd t.M (pB + p) = 1) :
    (∀ q < N, rdK (semXIR I (redBody N pB wB) t).M (wB + q) = rdK t.M (wB + q) +
      (if rd t.M (pB + p) = 0 then 0 else rdK t.M (ra + p) * rdK t.M (tB + N * p + q))) ∧
    rd (semXIR I (redBody N pB wB) t).M gP = toWord (p + 1) ∧
    rd (semXIR I (redBody N pB wB) t).M gR = toWord (tB + N * (p + 1)) ∧
    (∀ x, 256 ≤ x → (x < wB ∨ wB + N ≤ x) → rd (semXIR I (redBody N pB wB) t).M x = rd t.M x) := by
  have hs : 256 ≤ t.M.size := by omega
  simp only [redBody, Lvm.X.semXIR_seq]
  -- first block: gK := pB + p
  have hM1 := inv_sem I (P := .blk [.const gK (toWord pB), .op .add gK gK gP])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have a1 : rd (semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gP]) t).M gK = toWord (pB + p) := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [hP, add_toWord]
  have k1 : ∀ r, r ≠ gK → rd (semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gP]) t).M r = rd t.M r :=
    fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
  have z1 := size_sem I (.blk [.const gK (toWord pB), .op .add gK gK gP]) t
  generalize semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gP]) t = t1 at hM1 a1 k1 z1
  obtain ⟨l1, l2, hM2⟩ := load_sem I t1 hM1 (d := gFl) (p := gK) (by decide) (by decide) a1 (by omega)
  have z2 := size_sem I (.load gFl gK) t1
  generalize semXIR I (.load gFl gK) t1 = t2 at l1 l2 hM2 z2
  rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))] at l1
  have e2 : ∀ r, r ≠ gK → r ≠ gFl → rd t2.M r = rd t.M r := fun r h1 h2 => (l2 r h2).trans (k1 r h1)
  -- the branch
  have hbr : ∃ t3 : St, semXIR I (.ite gFl (.seq (.blk [.op .add gK gRA gP]) (.seq (.load gF gK)
        (.seq (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) (linLoop N)))) (.blk [])) t2 = t3 ∧
      Inv t3.M ∧ t3.M.size = t.M.size ∧
      (∀ q < N, rdK t3.M (wB + q) = rdK t.M (wB + q) +
        (if rd t.M (pB + p) = 0 then 0 else rdK t.M (ra + p) * rdK t.M (tB + N * p + q))) ∧
      rd t3.M gP = toWord p ∧ rd t3.M gR = toWord (tB + N * p) ∧
      (∀ x, 256 ≤ x → (x < wB ∨ wB + N ≤ x) → rd t3.M x = rd t.M x) := by
    refine ⟨_, rfl, ?_⟩
    rw [Lvm.X.semXIR_ite]
    by_cases h0 : rd t.M (pB + p) = 0
    · rw [if_pos (by rw [l1, h0])]
      refine ⟨hM2, by rw [sem_blk']; simp [z2, z1], fun q hq => ?_, ?_, ?_, fun x hx _ => ?_⟩
      · rw [if_pos h0, add_zero, sem_blk']; simp only [runPrims_nil]
        exact rdK_eq (e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))
      · rw [sem_blk']; simp only [runPrims_nil]; rw [e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hP]
      · rw [sem_blk']; simp only [runPrims_nil]; rw [e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR]
      · rw [sem_blk']; simp only [runPrims_nil]; rw [e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
    · have h1 : rd t.M (pB + p) = 1 := hpiv.resolve_left h0
      rw [if_neg (by rw [l1, h1]; decide)]
      simp only [Lvm.X.semXIR_seq]
      have hM3 := inv_sem I (P := .blk [.op .add gK gRA gP]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
      have a3 : rd (semXIR I (.blk [.op .add gK gRA gP]) t2).M gK = toWord (ra + p) := by
        rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
        rw [e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hRA, hP, add_toWord]
      have k3 : ∀ r, r ≠ gK → rd (semXIR I (.blk [.op .add gK gRA gP]) t2).M r = rd t2.M r :=
        fun r hr => rd_blk_keep I _ t2 (by simp [Prim.dst]; exact Ne.symm hr)
      have z3 := size_sem I (.blk [.op .add gK gRA gP]) t2
      generalize semXIR I (.blk [.op .add gK gRA gP]) t2 = t3 at hM3 a3 k3 z3
      obtain ⟨m1, m2, hM4⟩ := load_sem I t3 hM3 (d := gF) (p := gK) (by decide) (by decide) a3 (by omega)
      have z4 := size_sem I (.load gF gK) t3
      generalize semXIR I (.load gF gK) t3 = t4 at m1 m2 hM4 z4
      have e4 : ∀ r, r ≠ gK → r ≠ gFl → r ≠ gF → rd t4.M r = rd t.M r :=
        fun r h1 h2 h3 => (m2 r h3).trans ((k3 r h1).trans (e2 r h1 h2))
      rw [k3 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))] at m1
      have hM5 := inv_sem I (P := .blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR])
        ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM4
      have b5 : rd (semXIR I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4).M gA = 1 ∧
          rd (semXIR I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4).M gD = toWord wB ∧
          rd (semXIR I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4).M gS =
            toWord (tB + N * p) ∧
          rd (semXIR I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4).M gF = rd t.M (ra + p) := by
        rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
        refine ⟨by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_, ?_⟩
        · (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR]
        · (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [m1]
      have k5 : ∀ r, r ≠ gA → r ≠ gD → r ≠ gS →
          rd (semXIR I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4).M r = rd t4.M r :=
        fun r h1 h2 h3 => rd_blk_keep I _ t4 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
      have z5 := size_sem I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4
      generalize semXIR I (.blk [.const gA 1, .const gD (toWord wB), .op .or gS gR gR]) t4 = t5 at hM5 b5 k5 z5
      obtain ⟨b5a, b5d, b5s, b5f⟩ := b5
      have e5 : ∀ r, r ≠ gK → r ≠ gFl → r ≠ gF → r ≠ gA → r ≠ gD → r ≠ gS → rd t5.M r = rd t.M r :=
        fun r h1 h2 h3 h4 h5 h6 => (k5 r h4 h5 h6).trans (e4 r h1 h2 h3)
      obtain ⟨n1, -, -, n4⟩ := linLoop_sem I t5 hM5 (n := N) (d0 := wB) (s0 := tB + N * p)
        (by simp only [regs]; omega) (by omega) (by omega) (by simp only [regs]; omega) (by omega)
        (fun q hq => by rcases hdisW with h | h <;> omega) b5d b5s
      have fr6 : ∀ r, r < 256 → ¬ Writes (linLoop N) r → rd (semXIR I (linLoop N) t5).M r = rd t5.M r :=
        fun r hr hw => frame I (linLoop N) t5 (wf_linLoop N) hM5 r hr hw
      refine ⟨inv_sem I (wf_linLoop N) hM5, by rw [size_sem, z5, z4, z3, z2, z1], fun q hq => ?_, ?_, ?_,
        fun x hx hx' => ?_⟩
      · rw [n1 q hq, if_neg h0, rdK_one b5a, rdK_eq b5f,
          rdK_eq (e5 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))),
          rdK_eq (e5 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
        rw [one_mul]
      · rw [fr6 _ (by decide) (nwr rfl), e5 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hP]
      · rw [fr6 _ (by decide) (nwr rfl), e5 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR]
      · rw [n4 x (by simp only [regs]; omega) hx', e5 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
  obtain ⟨t3, ht3, hM3, z3, w3, p3, r3, f3⟩ := hbr
  rw [ht3]
  refine ⟨fun q hq => ?_, ?_, ?_, fun x hx hx' => ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ t3 (by simp [Prim.dst]; refine ⟨?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), w3 q hq]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [rd_cOne hM3, p3, add_one_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [r3, add_toWord]; congr 1; ring
  · rw [rd_blk_keep I _ t3 (by simp [Prim.dst]; refine ⟨?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), f3 x hx hx']

end Lvm6.Whir.PQ.X13

end

-- ===== module GX3 =====
section

set_option autoImplicit false

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset

attribute [local irreducible] entryK storeM

theorem row_lt {N p q : ℕ} (hp : p < N) (hq : q < N) : N * p + q < N * N := by
  have : N * p + N ≤ N * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp
  omega

theorem row_le {N p : ℕ} (hp : p < N) : N * p + N ≤ N * N := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp

theorem row_disj {N p j q : ℕ} (hq : q < N) (hpj : p ≠ j) : N * j + q < N * p ∨ N * p + N ≤ N * j + q := by
  rcases Nat.lt_or_gt_of_ne hpj with h | h
  · right; have : N * (p + 1) ≤ N * j := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this; omega
  · left; have : N * (j + 1) ≤ N * p := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this; omega

theorem rdK_eq_zero_iff {M : Mem} {x : ℕ} : rdK M x = 0 ↔ rd M x = 0 := by
  rw [rdK, show (0 : BF64) = wK 0 from rfl, wK_inj]

/-! ## R2 loop -/

/-- The reduction of `w` against the pivot rows `p < N`. -/
def redLoop (N tB pB wB : ℕ) : XIR :=
  .seq (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)])
    (.loopK gC2 gN2 (toWord N) (redBody N pB wB))

theorem redLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {N tB pB wB ra : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20)
    (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 34) (hpB : 256 ≤ pB) (hpe : pB + N ≤ 2 ^ 34)
    (hra : 256 ≤ ra) (hrae : ra + N ≤ 2 ^ 34) (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 34)
    (hdisW : wB + N ≤ tB ∨ tB + N * N ≤ wB)
    (hdisP : pB + N ≤ wB ∨ wB + N ≤ pB) (hdisA : ra + N ≤ wB ∨ wB + N ≤ ra)
    (hRA : rd s.M gRA = toWord ra)
    (hpiv : ∀ p < N, rd s.M (pB + p) = 0 ∨ rd s.M (pB + p) = 1) :
    (∀ q < N, rdK (semXIR I (redLoop N tB pB wB) s).M (wB + q) = rdK s.M (wB + q) +
      ∑ p ∈ range N, (if rd s.M (pB + p) = 0 then 0 else rdK s.M (ra + p) * rdK s.M (tB + N * p + q))) ∧
    (∀ x, 256 ≤ x → (x < wB ∨ wB + N ≤ x) → rd (semXIR I (redLoop N tB pB wB) s).M x = rd s.M x) ∧
    rd (semXIR I (redLoop N tB pB wB) s).M gRA = toWord ra := by
  have hs : 256 ≤ s.M.size := by omega
  rw [redLoop, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0 : rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M gP = toWord 0 ∧
      rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M gR = toWord tB ∧
      rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M gN2 = toWord N := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_, ?_⟩ <;> ((simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ r, r ≠ gP → r ≠ gR → r ≠ gN2 →
      rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M r = rd s.M r :=
    fun r h1 h2 h3 => rd_blk_keep I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
  have z0 := size_sem I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s
  generalize semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s = s0 at hM0 b0 k0 z0
  obtain ⟨b0p, b0r, b0n⟩ := b0
  let P : ℕ → St → Prop := fun p t => Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M gP = toWord p ∧ rd t.M gR = toWord (tB + N * p) ∧ rd t.M gRA = toWord ra ∧
    (∀ x, 256 ≤ x → (x < wB ∨ wB + N ≤ x) → rd t.M x = rd s.M x) ∧
    (∀ q < N, rdK t.M (wB + q) = rdK s.M (wB + q) +
      ∑ p' ∈ range p, (if rd s.M (pB + p') = 0 then 0 else rdK s.M (ra + p') * rdK s.M (tB + N * p' + q)))
  have hE : ∀ i, i ≠ gC2 → i ≠ cTmp → rd (entryK gC2 gN2 (toWord N) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC2 gN2 (toWord N) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, fun x hx _ => ?_,
      fun q hq => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), b0p]
    · rw [hE _ (by decide) (by decide), b0r, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide) (by decide) (by decide), hRA]
    · rw [hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k0 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
    · rw [range_zero, sum_empty, add_zero, rdK_eq (hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), rdK_eq (k0 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
  have hstep : ∀ p t, p < N → P p t → P (p + 1) (decS gC2 (semXIR I (redBody N pB wB) t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hTp := row_le hp
    obtain ⟨b1, b2, b3, b4⟩ := redBody_sem I t i1 (N := N) (pB := pB) (wB := wB) (tB := tB) (ra := ra) (p := p)
      (by omega) hw hwe hpB (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases hdisW with h | h <;> omega) (by rcases hdisP with h | h <;> omega)
      (by rcases hdisA with h | h <;> omega) i3 i4 i5
      (by rw [i6 _ (by omega) (by rcases hdisP with h | h <;> omega)]; exact hpiv p hp)
    have bI := inv_sem I (wf_redBody N pB wB) i1
    have fr : ∀ r, r < 256 → ¬ Writes (redBody N pB wB) r → rd (semXIR I (redBody N pB wB) t).M r = rd t.M r :=
      fun r hr hw => frame I _ t (wf_redBody N pB wB) i1 r hr hw
    have dc : ∀ i, i ≠ gC2 → rd (decS gC2 (semXIR I (redBody N pB wB) t)).M i =
        rd (semXIR I (redBody N pB wB) t).M i := fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS bI (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, fun x hx hx' => ?_,
      fun q hq => ?_⟩
    · rw [dc _ (by decide), b2]
    · rw [dc _ (by decide), b3]
    · rw [dc _ (by decide), fr _ (by decide) (nwr rfl), i5]
    · rw [dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), b4 x hx hx', i6 x hx hx']
    · have key : (if rd t.M (pB + p) = 0 then 0 else rdK t.M (ra + p) * rdK t.M (tB + N * p + q)) =
          (if rd s.M (pB + p) = 0 then 0 else rdK s.M (ra + p) * rdK s.M (tB + N * p + q)) := by
        rw [i6 (pB + p) (by omega) (by rcases hdisP with h | h <;> omega),
          rdK_eq (i6 (ra + p) (by omega) (by rcases hdisA with h | h <;> omega)),
          rdK_eq (i6 (tB + N * p + q) (by omega) (by have := row_lt hp hq; rcases hdisW with h | h <;> omega))]
      rw [rdK_eq (dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), b1 q hq, i7 q hq, sum_range_succ, add_assoc, key]
  have := loopK_run I (redBody N pB wB) P s0 hM0 (by decide) (by decide) (by decide) b0n (by omega) h0 hstep
  obtain ⟨-, -, -, -, r5, r6, r7⟩ := this
  exact ⟨r7, r6, r5⟩

/-! ## R1: copy the row -/

def copyRow (N wB : ℕ) : XIR :=
  .seq (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) (linLoop N)

theorem wf_copyRow (N wB : ℕ) : WF (copyRow N wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem copyRow_sem (I : Array Word) (s : St) (hM : Inv s.M) {N wB ra : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 34)
    (hra : 256 ≤ ra) (hrae : ra + N ≤ 2 ^ 34) (hdisA : ra + N ≤ wB ∨ wB + N ≤ ra)
    (hRA : rd s.M gRA = toWord ra) :
    (∀ q < N, rdK (semXIR I (copyRow N wB) s).M (wB + q) = rdK s.M (ra + q)) ∧
    (∀ x, 256 ≤ x → (x < wB ∨ wB + N ≤ x) → rd (semXIR I (copyRow N wB) s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  rw [copyRow, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0 : rd (semXIR I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s).M gD =
        toWord wB ∧
      rd (semXIR I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s).M gS =
        toWord ra ∧
      rd (semXIR I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s).M gA = 0 ∧
      rd (semXIR I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s).M gF = 1 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_, by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])⟩
    (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, hRA]
  have k0 : ∀ x, 256 ≤ x →
      rd (semXIR I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s).M x = rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  have z0 := size_sem I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s
  generalize semXIR I (.blk [.const gD (toWord wB), .op .or gS gRA gRA, .const gA 0, .const gF 1]) s = s0
    at hM0 b0 k0 z0
  obtain ⟨b1, b2, b3, b4⟩ := b0
  obtain ⟨n1, -, -, n4⟩ := linLoop_sem I s0 hM0 (n := N) (d0 := wB) (s0 := ra) (by simp only [regs]; omega)
    (by omega) (by omega) (by simp only [regs]; omega) (by omega)
    (fun q hq => by rcases hdisA with h | h <;> omega) b1 b2
  refine ⟨fun q hq => ?_, fun x hx hx' => ?_⟩
  · rw [n1 q hq, rdK_zero b3, rdK_one b4, zero_mul, one_mul, zero_add, rdK_eq (k0 _ (by omega))]
  · rw [n4 x (by simp only [regs]; omega) hx', k0 x hx]

/-! ## R3: the first nonzero entry -/

def findBody (wB : ℕ) : XIR :=
  .seq (.blk [.const gK (toWord wB), .op .add gK gK gQ]) (.seq (.load gW gK)
    (.seq (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ, .const gFd 1]) (.blk [])))
      (.blk [.op .add gQ gQ cOne])))

def findLoop (N wB : ℕ) : XIR :=
  .seq (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)])
    (.loopK gC3 gN3 (toWord N) (findBody wB))

theorem wf_findBody (wB : ℕ) : WF (findBody wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem wf_findLoop (N wB : ℕ) : WF (findLoop N wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem firstNZ_succ (q : ℕ) (w : ℕ → BF64) : Gauss.firstNZ (q + 1) w =
    match Gauss.firstNZ q w with | some j => some j | none => if w q ≠ 0 then some q else none := by
  simp only [Gauss.firstNZ, List.range_succ, List.find?_append]
  cases h : List.find? (fun j ↦ decide (w j ≠ 0)) (List.range q) with
  | some j => rfl
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil]
    by_cases hw : w q = 0 <;> simp [hw]

/-- The find loop's result. -/
def FindOK (M : Mem) (o : Option ℕ) : Prop :=
  match o with | none => rd M gFd = 0 | some j => rd M gFd = 1 ∧ rd M gJ = toWord j

theorem findLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {N wB : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 34) :
    FindOK (semXIR I (findLoop N wB) s).M (Gauss.firstNZ N (fun q ↦ rdK s.M (wB + q))) ∧
    (∀ x, 256 ≤ x → rd (semXIR I (findLoop N wB) s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  rw [findLoop, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0 : rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M gFd = 0 ∧
      rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M gQ = toWord 0 ∧
      rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M gN3 = toWord N := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_, ?_⟩ <;> ((simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ x, 256 ≤ x →
      rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M x = rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  have z0 := size_sem I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s
  generalize semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s = s0
    at hM0 b0 k0 z0
  obtain ⟨b1, b2, b3⟩ := b0
  set w : ℕ → BF64 := fun q ↦ rdK s.M (wB + q)
  let P : ℕ → St → Prop := fun q t => Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M gQ = toWord q ∧
    (∀ x, 256 ≤ x → rd t.M x = rd s.M x) ∧ FindOK t.M (Gauss.firstNZ q w)
  have hE : ∀ i, i ≠ gC3 → i ≠ cTmp → rd (entryK gC3 gN3 (toWord N) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC3 gN3 (toWord N) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), b2]
    · rw [hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k0 x hx]
    · show rd _ gFd = 0
      rw [hE _ (by decide) (by decide), b1]
  have hstep : ∀ q t, q < N → P q t → P (q + 1) (decS gC3 (semXIR I (findBody wB) t)) := by
    rintro q t hq ⟨i1, i2, i3, i4, i5⟩
    have dc : ∀ i, i ≠ gC3 → rd (decS gC3 (semXIR I (findBody wB) t)).M i =
        rd (semXIR I (findBody wB) t).M i := fun i h => rd_decS (Ne.symm h) _
    simp only [findBody, Lvm.X.semXIR_seq] at dc ⊢
    have hM1 := inv_sem I (P := .blk [.const gK (toWord wB), .op .add gK gK gQ])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) i1
    have a1 : rd (semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t).M gK = toWord (wB + q) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [i3, add_toWord]
    have k1 : ∀ r, r ≠ gK → rd (semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t).M r = rd t.M r :=
      fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
    have z1 := size_sem I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t
    generalize semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t = t1 at hM1 a1 k1 z1 dc
    obtain ⟨l1, l2, hM2⟩ := load_sem I t1 hM1 (d := gW) (p := gK) (by decide) (by decide) a1 (by omega)
    have z2 := size_sem I (.load gW gK) t1
    generalize semXIR I (.load gW gK) t1 = t2 at l1 l2 hM2 z2 dc
    rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i4 _ (by omega)] at l1
    have e2 : ∀ r, r ≠ gK → r ≠ gW → rd t2.M r = rd t.M r := fun r h1 h2 => (l2 r h2).trans (k1 r h1)
    -- the branch: its effect on gFd, gJ
    have hbr : ∀ r, r ≠ gJ → r ≠ gFd →
        rd (semXIR I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ, .const gFd 1]) (.blk []))) t2).M r =
          rd t2.M r := by
      intro r h1 h2
      rw [Lvm.X.semXIR_ite]; split
      · rw [Lvm.X.semXIR_ite]; split
        · rfl
        · exact rd_blk_keep I _ t2 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
      · rfl
    have hfd : FindOK (semXIR I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ, .const gFd 1])
        (.blk []))) t2).M (Gauss.firstNZ (q + 1) w) := by
      rw [firstNZ_succ]
      have hfd2 : rd t2.M gFd = rd t.M gFd := e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
      have hj2 : rd t2.M gJ = rd t.M gJ := e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
      have hq2 : rd t2.M gQ = toWord q := by rw [e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i3]
      have hs2 : 256 ≤ t2.M.size := by omega
      revert i5
      cases Gauss.firstNZ q w with
      | some j =>
        rintro ⟨f1, f2⟩
        rw [Lvm.X.semXIR_ite, if_neg (by rw [hfd2, f1]; decide)]
        rw [sem_blk']; simp only [runPrims_nil]
        exact ⟨by rw [hfd2, f1], by rw [hj2, f2]⟩
      | none =>
        intro f0
        rw [Lvm.X.semXIR_ite, if_pos (by rw [hfd2]; exact f0), Lvm.X.semXIR_ite]
        by_cases hwq : w q = 0
        · rw [if_pos (by rw [l1]; exact rdK_eq_zero_iff.1 hwq)]
          simp only [hwq, ne_eq, not_true_eq_false, if_false]
          show rd t2.M gFd = 0
          rw [hfd2]; exact f0
        · rw [if_neg (by rw [l1]; exact fun h => hwq (rdK_eq_zero_iff.2 h))]
          simp only [ne_eq, hwq, not_false_eq_true, if_true]
          rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
          refine ⟨by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_⟩
          (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, hq2]
    have z3 := size_sem I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ, .const gFd 1]) (.blk []))) t2
    have hM3 := inv_sem I (P := .ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ, .const gFd 1]) (.blk [])))
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
    generalize semXIR I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ, .const gFd 1]) (.blk []))) t2 = t3
      at hbr hfd z3 hM3 dc
    have hM4 := inv_sem I (P := .blk [.op .add gQ gQ cOne]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
    have k4 : ∀ r, r ≠ gQ → rd (semXIR I (.blk [.op .add gQ gQ cOne]) t3).M r = rd t3.M r :=
      fun r hr => rd_blk_keep I _ t3 (by simp [Prim.dst]; exact Ne.symm hr)
    refine ⟨inv_decS hM4 (by decide), by rw [size_decS, size_sem, z3, z2, z1, i2], ?_, fun x hx => ?_, ?_⟩
    · rw [dc _ (by decide), sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
      rw [rd_cOne hM3, hbr _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i3, add_one_toWord]
    · rw [dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hbr _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i4 x hx]
    · have g1 : rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gFd = rd t3.M gFd := by
        rw [rd_decS (by decide), k4 _ (by decide)]
      have g2 : rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gJ = rd t3.M gJ := by
        rw [rd_decS (by decide), k4 _ (by decide)]
      revert hfd
      cases Gauss.firstNZ (q + 1) w with
      | none => intro h; show rd _ gFd = 0; rw [g1]; exact h
      | some j => rintro ⟨h1, h2⟩; exact ⟨by rw [g1, h1], by rw [g2, h2]⟩
  have := loopK_run I (findBody wB) P s0 hM0 (by decide) (by decide) (by decide) b3 (by omega) h0 hstep
  obtain ⟨-, -, -, r4, r5⟩ := this
  exact ⟨r5, r4⟩

end Lvm6.Whir.PQ.X13

end

-- ===== module GX4 =====
section

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset

attribute [local irreducible] entryK storeM

-- (tactic `dsts` expanded in place at its uses)

theorem toWord_tB_add (tB N j : ℕ) : toWord (j * N + tB) = toWord (tB + N * j) := by
  congr 1; ring

theorem eval_eq_toWord {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    XOp.eq.eval (toWord a) (toWord b) = if a = b then 1 else 0 := by
  rw [eqW_toWord ha hb, bW]; by_cases h : a = b <;> simp [h]

/-! ## The update of the other rows -/

def updBody (N tB : ℕ) : XIR :=
  .seq (.blk [.op .eq gE gP gJ]) (.seq (.ite gE (.blk []) (.seq (.blk [.op .add gK gR gJ]) (.seq (.load gF gK)
    (.seq (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB), .op .add gS gS gK,
      .op .or gD gR gR, .const gA 1]) (linLoop N)))))
    (.blk [.op .add gP gP cOne, .const gK (toWord N), .op .add gR gR gK]))

theorem wf_updBody (N tB : ℕ) : WF (updBody N tB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem updBody_sem (I : Array Word) (t : St) (hM : Inv t.M) {N tB p j : ℕ}
    (hsz : 2 ^ 34 ≤ t.M.size) (hN : N < 2 ^ 20) (hp : p < N) (hj : j < N)
    (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 34)
    (hP : rd t.M gP = toWord p) (hR : rd t.M gR = toWord (tB + N * p)) (hJ : rd t.M gJ = toWord j) :
    (∀ q < N, rdK (semXIR I (updBody N tB) t).M (tB + N * p + q) =
      if p = j then rdK t.M (tB + N * p + q)
      else rdK t.M (tB + N * p + q) + rdK t.M (tB + N * p + j) * rdK t.M (tB + N * j + q)) ∧
    rd (semXIR I (updBody N tB) t).M gP = toWord (p + 1) ∧
    rd (semXIR I (updBody N tB) t).M gR = toWord (tB + N * (p + 1)) ∧
    rd (semXIR I (updBody N tB) t).M gJ = toWord j ∧
    (∀ x, 256 ≤ x → (x < tB + N * p ∨ tB + N * p + N ≤ x) → rd (semXIR I (updBody N tB) t).M x = rd t.M x) := by
  have hs : 256 ≤ t.M.size := by omega
  have hrl := row_lt hp (show 0 < N by omega)
  have hrN := row_le hp
  have hjl := row_le hj
  simp only [updBody, Lvm.X.semXIR_seq]
  have hM1 := inv_sem I (P := .blk [.op .eq gE gP gJ]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have a1 : rd (semXIR I (.blk [.op .eq gE gP gJ]) t).M gE = if p = j then 1 else 0 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [hP, hJ, eval_eq_toWord (by omega) (by omega)]
  have k1 : ∀ r, r ≠ gE → rd (semXIR I (.blk [.op .eq gE gP gJ]) t).M r = rd t.M r :=
    fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
  have z1 := size_sem I (.blk [.op .eq gE gP gJ]) t
  generalize semXIR I (.blk [.op .eq gE gP gJ]) t = t1 at hM1 a1 k1 z1
  have hbr : ∃ t2 : St, semXIR I (.ite gE (.blk []) (.seq (.blk [.op .add gK gR gJ]) (.seq (.load gF gK)
      (.seq (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB), .op .add gS gS gK,
        .op .or gD gR gR, .const gA 1]) (linLoop N))))) t1 = t2 ∧ Inv t2.M ∧ t2.M.size = t.M.size ∧
      (∀ q < N, rdK t2.M (tB + N * p + q) =
        if p = j then rdK t.M (tB + N * p + q)
        else rdK t.M (tB + N * p + q) + rdK t.M (tB + N * p + j) * rdK t.M (tB + N * j + q)) ∧
      rd t2.M gP = toWord p ∧ rd t2.M gR = toWord (tB + N * p) ∧ rd t2.M gJ = toWord j ∧
      (∀ x, 256 ≤ x → (x < tB + N * p ∨ tB + N * p + N ≤ x) → rd t2.M x = rd t.M x) := by
    refine ⟨_, rfl, ?_⟩
    rw [Lvm.X.semXIR_ite]
    by_cases hpj : p = j
    · rw [if_neg (by rw [a1, if_pos hpj]; decide), sem_blk']; simp only [runPrims_nil]
      refine ⟨hM1, z1, fun q _ => by rw [if_pos hpj]; exact rdK_eq (k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), by rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hP],
        by rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR], by rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hJ], fun x hx _ => k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))⟩
    · rw [if_pos (by rw [a1, if_neg hpj])]
      simp only [Lvm.X.semXIR_seq]
      have hM2 := inv_sem I (P := .blk [.op .add gK gR gJ]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM1
      have a2 : rd (semXIR I (.blk [.op .add gK gR gJ]) t1).M gK = toWord (tB + N * p + j) := by
        rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
        rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR, hJ, add_toWord]
      have k2 : ∀ r, r ≠ gK → rd (semXIR I (.blk [.op .add gK gR gJ]) t1).M r = rd t1.M r :=
        fun r hr => rd_blk_keep I _ t1 (by simp [Prim.dst]; exact Ne.symm hr)
      have z2 := size_sem I (.blk [.op .add gK gR gJ]) t1
      generalize semXIR I (.blk [.op .add gK gR gJ]) t1 = t2 at hM2 a2 k2 z2
      obtain ⟨m1, m2, hM3⟩ := load_sem I t2 hM2 (d := gF) (p := gK) (by decide) (by decide) a2 (by omega)
      have z3 := size_sem I (.load gF gK) t2
      generalize semXIR I (.load gF gK) t2 = t3 at m1 m2 hM3 z3
      rw [k2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))] at m1
      have e3 : ∀ r, r ≠ gK → r ≠ gE → r ≠ gF → rd t3.M r = rd t.M r :=
        fun r h1 h2 h3 => (m2 r h3).trans ((k2 r h1).trans (k1 r h2))
      have hM4 := inv_sem I (P := .blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB),
        .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
      have b4 : rd (semXIR I (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB),
            .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) t3).M gS = toWord (tB + N * j) ∧
          rd (semXIR I (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB),
            .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) t3).M gD = toWord (tB + N * p) ∧
          rd (semXIR I (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB),
            .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) t3).M gA = 1 := by
        rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
        refine ⟨?_, ?_, by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])⟩
        · (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [e3 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hJ, mul_toWord, add_toWord, toWord_tB_add]
        · (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, e3 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR]
      have k4 : ∀ r, r ≠ gK → r ≠ gS → r ≠ gD → r ≠ gA → rd (semXIR I (.blk [.const gK (toWord N),
          .op .mul gS gJ gK, .const gK (toWord tB), .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) t3).M r =
            rd t3.M r :=
        fun r h1 h2 h3 h4 => rd_blk_keep I _ t3 (by
          simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩)
      have z4 := size_sem I (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB),
        .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) t3
      generalize semXIR I (.blk [.const gK (toWord N), .op .mul gS gJ gK, .const gK (toWord tB),
        .op .add gS gS gK, .op .or gD gR gR, .const gA 1]) t3 = t4 at hM4 b4 k4 z4
      obtain ⟨b4s, b4d, b4a⟩ := b4
      have e4 : ∀ r, r ≠ gK → r ≠ gE → r ≠ gF → r ≠ gS → r ≠ gD → r ≠ gA → rd t4.M r = rd t.M r :=
        fun r h1 h2 h3 h4 h5 h6 => (k4 r h1 h4 h5 h6).trans (e3 r h1 h2 h3)
      have hdj := fun q (hq : q < N) => row_disj (N := N) (p := p) (j := j) hq hpj
      obtain ⟨n1, -, -, n4⟩ := linLoop_sem I t4 hM4 (n := N) (d0 := tB + N * p) (s0 := tB + N * j)
        (by simp only [regs]; omega) (by omega) (by omega) (by simp only [regs]; omega) (by omega)
        (fun q hq => by rcases hdj q hq with h | h <;> omega) b4d b4s
      have fr5 : ∀ r, r < 256 → ¬ Writes (linLoop N) r → rd (semXIR I (linLoop N) t4).M r = rd t4.M r :=
        fun r hr hw => frame I (linLoop N) t4 (wf_linLoop N) hM4 r hr hw
      refine ⟨inv_sem I (wf_linLoop N) hM4, by rw [size_sem, z4, z3, z2, z1], fun q hq => ?_, ?_, ?_, ?_,
        fun x hx hx' => ?_⟩
      · rw [n1 q hq, if_neg hpj, rdK_one b4a, one_mul, rdK_eq (k4 gF (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))),
          rdK_eq m1, rdK_eq (e4 (tB + N * p + q) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))),
          rdK_eq (e4 (tB + N * j + q) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
      · rw [fr5 _ (by decide) (nwr rfl), e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hP]
      · rw [fr5 _ (by decide) (nwr rfl), e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hR]
      · rw [fr5 _ (by decide) (nwr rfl), e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hJ]
      · rw [n4 x (by simp only [regs]; omega) hx', e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
  obtain ⟨t2, ht2, hM2, z2, w2, p2, r2, j2, f2⟩ := hbr
  rw [ht2]
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, fun x hx hx' => ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ t2 (by simp [Prim.dst]; refine ⟨?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), w2 q hq]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [rd_cOne hM2, p2, add_one_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [r2, add_toWord]; congr 1; ring
  · rw [rd_blk_keep I _ t2 (by simp [Prim.dst]; refine ⟨?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), j2]
  · rw [rd_blk_keep I _ t2 (by simp [Prim.dst]; refine ⟨?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), f2 x hx hx']

def updLoop (N tB : ℕ) : XIR :=
  .seq (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) (.loopK gC2 gN2 (toWord N) (updBody N tB))

theorem wf_updLoop (N tB : ℕ) : WF (updLoop N tB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

/-- The updated rows: row `j` kept, row `p ≠ j` gets `+ T[p][j]·T[j]`. -/
def updF (N tB j : ℕ) (M : Mem) (p q : ℕ) : BF64 :=
  if p = j then rdK M (tB + N * p + q)
  else rdK M (tB + N * p + q) + rdK M (tB + N * p + j) * rdK M (tB + N * j + q)

theorem updLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {N tB j : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20) (hj : j < N)
    (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 34) (hJ : rd s.M gJ = toWord j) :
    (∀ p < N, ∀ q < N, rdK (semXIR I (updLoop N tB) s).M (tB + N * p + q) = updF N tB j s.M p q) ∧
    (∀ x, 256 ≤ x → (x < tB ∨ tB + N * N ≤ x) → rd (semXIR I (updLoop N tB) s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  rw [updLoop, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0 : rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M gP = toWord 0 ∧
      rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M gR = toWord tB ∧
      rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M gN2 = toWord N := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_, ?_⟩ <;> ((simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ r, r ≠ gP → r ≠ gR → r ≠ gN2 →
      rd (semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s).M r = rd s.M r :=
    fun r h1 h2 h3 => rd_blk_keep I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
  have z0 := size_sem I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s
  generalize semXIR I (.blk [.const gP 0, .const gR (toWord tB), .const gN2 (toWord N)]) s = s0 at hM0 b0 k0 z0
  obtain ⟨b0p, b0r, b0n⟩ := b0
  let P : ℕ → St → Prop := fun p t => Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M gP = toWord p ∧ rd t.M gR = toWord (tB + N * p) ∧ rd t.M gJ = toWord j ∧
    (∀ x, 256 ≤ x → (x < tB ∨ tB + N * N ≤ x) → rd t.M x = rd s.M x) ∧
    (∀ p' < N, ∀ q < N, rdK t.M (tB + N * p' + q) = if p' < p then updF N tB j s.M p' q
      else rdK s.M (tB + N * p' + q))
  have hE : ∀ i, i ≠ gC2 → i ≠ cTmp → rd (entryK gC2 gN2 (toWord N) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC2 gN2 (toWord N) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, fun x hx _ => ?_,
      fun p' hp' q hq => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), b0p]
    · rw [hE _ (by decide) (by decide), b0r, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide) (by decide) (by decide), hJ]
    · rw [hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k0 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
    · rw [if_neg (by omega), rdK_eq (hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), rdK_eq (k0 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
  have hstep : ∀ p t, p < N → P p t → P (p + 1) (decS gC2 (semXIR I (updBody N tB) t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := updBody_sem I t i1 (N := N) (tB := tB) (p := p) (j := j)
      (by omega) hN hp hj htb hte i3 i4 i5
    have bI := inv_sem I (wf_updBody N tB) i1
    have dc : ∀ i, i ≠ gC2 → rd (decS gC2 (semXIR I (updBody N tB) t)).M i =
        rd (semXIR I (updBody N tB) t).M i := fun i h => rd_decS (Ne.symm h) _
    have hrow : ∀ q < N, rdK t.M (tB + N * j + q) = rdK s.M (tB + N * j + q) := fun q hq => by
      rw [i7 j hj q hq]; split_ifs
      · simp only [updF, if_true]
      · rfl
    refine ⟨inv_decS bI (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, fun x hx hx' => ?_,
      fun p' hp' q hq => ?_⟩
    · rw [dc _ (by decide), b2]
    · rw [dc _ (by decide), b3]
    · rw [dc _ (by decide), b4]
    · have := row_le hp
      rw [dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), b5 x hx (by omega), i6 x hx hx']
    · rw [rdK_eq (dc _ (by have := row_lt hp' hq; (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
      by_cases hpp : p' = p
      · subst hpp
        rw [b1 q hq, if_pos (Nat.lt_succ_self _)]
        have hjq : j < N := hj
        rw [i7 p' hp' q hq, if_neg (lt_irrefl _)]
        unfold updF
        split_ifs with h
        · rfl
        · rw [i7 p' hp' j hj, if_neg (lt_irrefl _), hrow q hq]
      · have hd := row_disj (N := N) (p := p) (j := p') hq (Ne.symm hpp)
        rw [rdK_eq (b5 _ (by omega) (by rcases hd with h | h <;> omega)), i7 p' hp' q hq]
        by_cases hlt : p' < p
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  have := loopK_run I (updBody N tB) P s0 hM0 (by decide) (by decide) (by decide) b0n (by omega) h0 hstep
  obtain ⟨-, -, -, -, -, r6, r7⟩ := this
  exact ⟨fun p hp q hq => by rw [r7 p hp q hq, if_pos hp], r6⟩

/-- The new pivot `j` (in `gJ`): `T[j] := w/w[j]`, the other rows reduced, `piv[j] := 1`. -/
def updU (N tB pB wB : ℕ) : XIR :=
  .seq (.blk [.const gK (toWord wB), .op .add gK gK gJ]) (.seq (.load gW gK) (.seq (invK gIv gW)
    (.seq (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB), .op .add gD gD gK,
      .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) (.seq (linLoop N) (.seq (updLoop N tB)
    (.seq (.blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1]) (.store gK gW)))))))

theorem wf_updU (N tB pB wB : ℕ) : WF (updU N tB pB wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem updU_sem (I : Array Word) (s : St) (hM : Inv s.M) {N tB pB wB j : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20) (hj : j < N)
    (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 34) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 34)
    (hpB : 256 ≤ pB + j) (hpe : pB + j < 2 ^ 34)
    (hdW : wB + N ≤ tB ∨ tB + N * N ≤ wB) (hdP : pB + j < tB ∨ tB + N * N ≤ pB + j)
    (hJ : rd s.M gJ = toWord j) :
    (∀ p < N, ∀ q < N, rdK (semXIR I (updU N tB pB wB) s).M (tB + N * p + q) =
      if p = j then (rdK s.M (wB + j))⁻¹ * rdK s.M (wB + q)
      else rdK s.M (tB + N * p + q) + rdK s.M (tB + N * p + j) * ((rdK s.M (wB + j))⁻¹ * rdK s.M (wB + q))) ∧
    rd (semXIR I (updU N tB pB wB) s).M (pB + j) = 1 ∧
    (∀ x, 256 ≤ x → (x < tB ∨ tB + N * N ≤ x) → x ≠ pB + j →
      rd (semXIR I (updU N tB pB wB) s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  have hjl := row_le hj
  simp only [updU, Lvm.X.semXIR_seq]
  have hM1 := inv_sem I (P := .blk [.const gK (toWord wB), .op .add gK gK gJ])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have a1 : rd (semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gJ]) s).M gK = toWord (wB + j) := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [hJ, add_toWord]
  have k1 : ∀ r, r ≠ gK → rd (semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gJ]) s).M r = rd s.M r :=
    fun r hr => rd_blk_keep I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z1 := size_sem I (.blk [.const gK (toWord wB), .op .add gK gK gJ]) s
  generalize semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gJ]) s = s1 at hM1 a1 k1 z1
  obtain ⟨l1, l2, hM2⟩ := load_sem I s1 hM1 (d := gW) (p := gK) (by decide) (by decide) a1 (by omega)
  have z2 := size_sem I (.load gW gK) s1
  generalize semXIR I (.load gW gK) s1 = s2 at l1 l2 hM2 z2
  rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))] at l1
  have i3 := invK_sem (I := I) (s := s2) hM2 (d := gIv) (a := gW) (by decide) (by decide)
  have f3 : ∀ i, (i < 5 ∨ 12 ≤ i) → i ≠ gIv → rd (semXIR I (invK gIv gW) s2).M i = rd s2.M i :=
    fun i h1 h2 => by rw [invK, sem_blk]; exact invKC_frame _ _ h1 h2 _
  have hM3 := inv_sem I (wf_invK gIv gW (by decide)) hM2
  have z3 := size_sem I (invK gIv gW) s2
  generalize semXIR I (invK gIv gW) s2 = s3 at i3 f3 hM3 z3
  rw [rdK_eq l1] at i3
  have e3 : ∀ r, (r < 5 ∨ 12 ≤ r) → r ≠ gK → r ≠ gW → r ≠ gIv → rd s3.M r = rd s.M r :=
    fun r h1 h2 h3 h4 => (f3 r h1 h4).trans ((l2 r h3).trans (k1 r h2))
  have hM4 := inv_sem I (P := .blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
    .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
  have b4 : rd (semXIR I (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
        .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) s3).M gD = toWord (tB + N * j) ∧
      rd (semXIR I (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
        .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) s3).M gS = toWord wB ∧
      rd (semXIR I (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
        .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) s3).M gA = 0 ∧
      rd (semXIR I (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
        .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) s3).M gF = rd s3.M gIv := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_⟩
    · (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [e3 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hJ, mul_toWord, add_toWord, toWord_tB_add]
    · (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self]
  have k4 : ∀ r, r ≠ gK → r ≠ gD → r ≠ gS → r ≠ gA → r ≠ gF → rd (semXIR I (.blk [.const gK (toWord N),
      .op .mul gD gJ gK, .const gK (toWord tB), .op .add gD gD gK, .const gS (toWord wB), .const gA 0,
      .op .or gF gIv gIv]) s3).M r = rd s3.M r :=
    fun r h1 h2 h3 h4 h5 => rd_blk_keep I _ s3 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5⟩)
  have z4 := size_sem I (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
    .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) s3
  generalize semXIR I (.blk [.const gK (toWord N), .op .mul gD gJ gK, .const gK (toWord tB),
    .op .add gD gD gK, .const gS (toWord wB), .const gA 0, .op .or gF gIv gIv]) s3 = s4 at hM4 b4 k4 z4
  obtain ⟨b4d, b4s, b4a, b4f⟩ := b4
  have e4 : ∀ r, (r < 5 ∨ 12 ≤ r) → r ≠ gK → r ≠ gW → r ≠ gIv → r ≠ gD → r ≠ gS → r ≠ gA → r ≠ gF →
      rd s4.M r = rd s.M r :=
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => (k4 r h2 h5 h6 h7 h8).trans (e3 r h1 h2 h3 h4)
  obtain ⟨n1, -, -, n4⟩ := linLoop_sem I s4 hM4 (n := N) (d0 := tB + N * j) (s0 := wB)
    (by simp only [regs]; omega) (by omega) (by omega) (by simp only [regs]; omega) (by omega)
    (fun q hq => by rcases hdW with h | h <;> omega) b4d b4s
  have fr5 : ∀ r, r < 256 → ¬ Writes (linLoop N) r → rd (semXIR I (linLoop N) s4).M r = rd s4.M r :=
    fun r hr hw => frame I (linLoop N) s4 (wf_linLoop N) hM4 r hr hw
  have hM5 := inv_sem I (wf_linLoop N) hM4
  have z5 := size_sem I (linLoop N) s4
  generalize semXIR I (linLoop N) s4 = s5 at n1 n4 fr5 hM5 z5
  have hJ5 : rd s5.M gJ = toWord j := by
    rw [fr5 _ (by decide) (nwr rfl), e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hJ]
  have h5 : ∀ x, 256 ≤ x → (x < tB + N * j ∨ tB + N * j + N ≤ x) → rd s5.M x = rd s.M x := fun x hx hx' => by
    rw [n4 x (by simp only [regs]; omega) hx', e4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
  have r5 : ∀ q < N, rdK s5.M (tB + N * j + q) = (rdK s.M (wB + j))⁻¹ * rdK s.M (wB + q) := fun q hq => by
    rw [n1 q hq, rdK_zero b4a, zero_mul, zero_add, rdK_eq b4f, i3,
      rdK_eq (e4 (wB + q) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
  obtain ⟨u1, u2⟩ := updLoop_sem I s5 hM5 (N := N) (tB := tB) (j := j) (by omega) hN hj htb hte hJ5
  have hM6 := inv_sem I (wf_updLoop N tB) hM5
  have z6 := size_sem I (updLoop N tB) s5
  have fr6 : ∀ r, r < 256 → ¬ Writes (updLoop N tB) r → rd (semXIR I (updLoop N tB) s5).M r = rd s5.M r :=
    fun r hr hw => frame I _ s5 (wf_updLoop N tB) hM5 r hr hw
  generalize semXIR I (updLoop N tB) s5 = s6 at u1 u2 hM6 z6 fr6
  have hJ6 : rd s6.M gJ = toWord j := by rw [fr6 _ (by decide) (nwr rfl), hJ5]
  have hM7 := inv_sem I (P := .blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM6
  have b7 : rd (semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1]) s6).M gK =
        toWord (pB + j) ∧
      rd (semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1]) s6).M gW = 1 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])⟩
    (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [hJ6, add_toWord]
  have k7 : ∀ r, r ≠ gK → r ≠ gW →
      rd (semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1]) s6).M r = rd s6.M r :=
    fun r h1 h2 => rd_blk_keep I _ s6 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have z7 := size_sem I (.blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1]) s6
  generalize semXIR I (.blk [.const gK (toWord pB), .op .add gK gK gJ, .const gW 1]) s6 = s7 at hM7 b7 k7 z7
  obtain ⟨b7k, b7w⟩ := b7
  obtain ⟨c1, c2, -⟩ := store_sem I s7 hM7 (p := gK) (v := gW) (x := pB + j) (by decide) (by decide) b7k
    (by simp only [regs]; omega) (by omega) (by omega)
  refine ⟨fun p hp q hq => ?_, by rw [c1, b7w], fun x hx hx' hxp => ?_⟩
  · have hrl := row_lt hp hq
    rw [rdK_eq (c2 _ (by rcases hdP with h | h <;> omega) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), rdK_eq (k7 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), u1 p hp q hq]
    unfold updF
    by_cases hpj : p = j
    · subst hpj; rw [if_pos rfl, if_pos rfl, r5 q hq]
    · have hd := row_disj (N := N) (p := j) (j := p) hq (Ne.symm hpj)
      have hd' := row_disj (N := N) (p := j) (j := p) hj (Ne.symm hpj)
      rw [if_neg hpj, if_neg hpj, r5 q hq, rdK_eq (h5 _ (by omega) (by rcases hd with h | h <;> omega)),
        rdK_eq (h5 _ (by omega) (by rcases hd' with h | h <;> omega))]
  · rw [c2 x hxp (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k7 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), u2 x hx hx', h5 x hx (by omega)]

end Lvm6.Whir.PQ.X13

end

-- ===== module GX5 =====
section

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset

attribute [local irreducible] entryK storeM

/-! ## The functional side: states agreeing below `N` -/

/-- **The memory holds the elimination state** (pivot rows at `tB + N·p`, flags at `pB`). -/
def GRel (N tB pB : ℕ) (M : Mem) (st : Gauss.GS BF64) : Prop :=
  (∀ p < N, ∀ q < N, rdK M (tB + N * p + q) = st.T p q) ∧
  (∀ p < N, rd M (pB + p) = if st.piv p then 1 else 0)

/-- Two states agreeing below `N`. -/
def GEq (N : ℕ) (st st' : Gauss.GS BF64) : Prop :=
  (∀ p < N, ∀ q < N, st.T p q = st'.T p q) ∧ (∀ p < N, st.piv p = st'.piv p)

theorem GRel.of_geq {N tB pB : ℕ} {M : Mem} {st st' : Gauss.GS BF64} (h : GRel N tB pB M st) (e : GEq N st st') :
    GRel N tB pB M st' :=
  ⟨fun p hp q hq => (h.1 p hp q hq).trans (e.1 p hp q hq), fun p hp => by rw [h.2 p hp, e.2 p hp]⟩

theorem firstNZ_congr {N : ℕ} {w w' : ℕ → BF64} (h : ∀ q < N, w q = w' q) :
    Gauss.firstNZ N w = Gauss.firstNZ N w' := by
  have key : ∀ n ≤ N, Gauss.firstNZ n w = Gauss.firstNZ n w' := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [firstNZ_succ, firstNZ_succ, ih (by omega), h n (by omega)]
  exact key N le_rfl

theorem pivs_congr {N : ℕ} {st st' : Gauss.GS BF64} (e : GEq N st st') : Gauss.pivs N st = Gauss.pivs N st' := by
  unfold Gauss.pivs
  exact Finset.filter_congr fun p hp => by rw [e.2 p (mem_range.1 hp)]

theorem gred_congr {N : ℕ} {st st' : Gauss.GS BF64} {v v' : ℕ → BF64} (e : GEq N st st')
    (hv : ∀ j < N, v j = v' j) : ∀ q < N, Gauss.gred N st v q = Gauss.gred N st' v' q := by
  intro q hq
  simp only [Gauss.gred]
  rw [hv q hq, pivs_congr e]
  refine congrArg (v' q - ·) (Finset.sum_congr rfl fun p hp => ?_)
  have hp' := (Gauss.mem_pivs.1 hp).1
  rw [hv p hp', e.1 p hp' q hq]

theorem gstep_congr {N : ℕ} {st st' : Gauss.GS BF64} {v v' : ℕ → BF64} (e : GEq N st st')
    (hv : ∀ j < N, v j = v' j) : GEq N (Gauss.gstep N st v) (Gauss.gstep N st' v') := by
  have hg := gred_congr e hv
  have hf := firstNZ_congr hg
  unfold Gauss.gstep
  rw [hf]
  cases h : Gauss.firstNZ N (Gauss.gred N st' v') with
  | none => exact e
  | some j =>
    have hj := (Gauss.firstNZ_some h).1
    refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
    · simp only
      rw [hg j hj, hg q hq, e.1 p hp q hq, e.1 p hp j hj]
    · simp only [Function.update_apply]
      split_ifs; · rfl
      exact e.2 p hp

theorem gauss_congr {N : ℕ} {A A' : ℕ → ℕ → BF64} : ∀ k, (∀ i < k, ∀ j < N, A i j = A' i j) →
    GEq N (Gauss.gauss N A k) (Gauss.gauss N A' k)
  | 0, _ => ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | k + 1, h => gstep_congr (gauss_congr k fun i hi j hj => h i (by omega) j hj) (h k (by omega))

/-- The reduced row in characteristic 2, as the machine sums it. -/
theorem gred_char2 (N : ℕ) (st : Gauss.GS BF64) (v : ℕ → BF64) (q : ℕ) :
    Gauss.gred N st v q = v q + ∑ p ∈ range N, (if st.piv p then v p * st.T p q else 0) := by
  simp only [Gauss.gred, Gauss.pivs, Finset.sum_filter, CharTwo.sub_eq_add]

theorem wf_redLoop (N tB pB wB : ℕ) : WF (redLoop N tB pB wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

/-! ## One row -/

/-- **One elimination step** with the row at `gRA` (`T`, flags, `w` consecutive at `gB`). -/
def rowIR (N aS gB : ℕ) : XIR :=
  .seq (copyRow N (gB + N * N + N)) (.seq (redLoop N gB (gB + N * N) (gB + N * N + N))
    (.seq (findLoop N (gB + N * N + N)) (.seq (.ite gFd (updU N gB (gB + N * N) (gB + N * N + N)) (.blk []))
      (.blk [.const gK (toWord aS), .op .add gRA gRA gK]))))

theorem wf_rowIR (N aS gB : ℕ) : WF (rowIR N aS gB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem rowIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {N aS gB ra : ℕ} {st : Gauss.GS BF64}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20) (hg : 256 ≤ gB) (hge : gB + N * N + 2 * N ≤ 2 ^ 34)
    (hra : 256 ≤ ra) (hrae : ra + N ≤ 2 ^ 34) (hdis : ra + N ≤ gB ∨ gB + N * N + 2 * N ≤ ra)
    (hRA : rd s.M gRA = toWord ra) (hG : GRel N gB (gB + N * N) s.M st) :
    GRel N gB (gB + N * N) (semXIR I (rowIR N aS gB) s).M (Gauss.gstep N st (fun j ↦ rdK s.M (ra + j))) ∧
    rd (semXIR I (rowIR N aS gB) s).M gRA = toWord (ra + aS) ∧
    (∀ x, 256 ≤ x → (x < gB ∨ gB + N * N + 2 * N ≤ x) → rd (semXIR I (rowIR N aS gB) s).M x = rd s.M x) ∧
    Inv (semXIR I (rowIR N aS gB) s).M ∧ (semXIR I (rowIR N aS gB) s).M.size = s.M.size := by
  have hs : 256 ≤ s.M.size := by omega
  set tB := gB
  set pB := gB + N * N
  set wB := gB + N * N + N
  set v : ℕ → BF64 := fun j ↦ rdK s.M (ra + j)
  simp only [rowIR, Lvm.X.semXIR_seq]
  -- R1
  obtain ⟨c1, c2⟩ := copyRow_sem I s hM (N := N) (wB := wB) (ra := ra) hsz (by omega) (by omega) hra hrae
    (by omega) hRA
  have hM1 := inv_sem I (wf_copyRow N wB) hM
  have z1 := size_sem I (copyRow N wB) s
  have fr1 : ∀ r, r < 256 → ¬ Writes (copyRow N wB) r → rd (semXIR I (copyRow N wB) s).M r = rd s.M r :=
    fun r hr hw => frame I _ s (wf_copyRow N wB) hM r hr hw
  generalize semXIR I (copyRow N wB) s = s1 at c1 c2 hM1 z1 fr1
  have hRA1 : rd s1.M gRA = toWord ra := by rw [fr1 _ (by decide) (nwr rfl), hRA]
  -- R2
  have hpiv1 : ∀ p < N, rd s1.M (pB + p) = if st.piv p then 1 else 0 := fun p hp => by
    rw [c2 _ (by omega) (by omega), hG.2 p hp]
  obtain ⟨d1, d2, d3⟩ := redLoop_sem I s1 hM1 (N := N) (tB := tB) (pB := pB) (wB := wB) (ra := ra)
    (by omega) hN (by omega) (by omega) (by omega) (by omega) hra hrae hg (by omega) (by omega) (by omega)
    (by omega) hRA1 (fun p hp => by rw [hpiv1 p hp]; split_ifs <;> simp)
  have hM2 := inv_sem I (wf_redLoop N tB pB wB) hM1
  have z2 := size_sem I (redLoop N tB pB wB) s1
  have fr2 : ∀ r, r < 256 → ¬ Writes (redLoop N tB pB wB) r →
      rd (semXIR I (redLoop N tB pB wB) s1).M r = rd s1.M r :=
    fun r hr hw => frame I _ s1 (wf_redLoop N tB pB wB) hM1 r hr hw
  generalize semXIR I (redLoop N tB pB wB) s1 = s2 at d1 d2 d3 hM2 z2 fr2
  have hw2 : ∀ q < N, rdK s2.M (wB + q) = Gauss.gred N st v q := fun q hq => by
    rw [d1 q hq, gred_char2, c1 q hq]
    refine congrArg (v q + ·) (Finset.sum_congr rfl fun p hp => ?_)
    have hp' := mem_range.1 hp
    have hrl := row_lt hp' hq
    rw [hpiv1 p hp', rdK_eq (c2 (ra + p) (by omega) (by omega)),
      rdK_eq (c2 (tB + N * p + q) (by omega) (by omega)), hG.1 p hp' q hq]
    by_cases h : st.piv p
    · rw [if_pos h, if_pos h, if_neg (by decide)]
    · rw [if_neg h, if_neg h, if_pos rfl]
  -- R3
  obtain ⟨f1, f2⟩ := findLoop_sem I s2 hM2 (N := N) (wB := wB) (by omega) hN (by omega) (by omega)
  rw [firstNZ_congr hw2] at f1
  have hM3 := inv_sem I (wf_findLoop N wB) hM2
  have z3 := size_sem I (findLoop N wB) s2
  have fr3 : ∀ r, r < 256 → ¬ Writes (findLoop N wB) r → rd (semXIR I (findLoop N wB) s2).M r = rd s2.M r :=
    fun r hr hw => frame I _ s2 (wf_findLoop N wB) hM2 r hr hw
  generalize semXIR I (findLoop N wB) s2 = s3 at f1 f2 hM3 z3 fr3
  have hRA3 : rd s3.M gRA = toWord ra := by
    rw [fr3 _ (by decide) (nwr rfl), d3]
  -- the state before R4, against `s`
  have hT3 : ∀ p < N, ∀ q < N, rdK s3.M (tB + N * p + q) = st.T p q := fun p hp q hq => by
    have hrl := row_lt hp hq
    rw [rdK_eq (f2 _ (by omega)), rdK_eq (d2 _ (by omega) (by omega)), rdK_eq (c2 _ (by omega) (by omega)),
      hG.1 p hp q hq]
  have hP3 : ∀ p < N, rd s3.M (pB + p) = if st.piv p then 1 else 0 := fun p hp => by
    rw [f2 _ (by omega), d2 _ (by omega) (by omega), hpiv1 p hp]
  have hW3 : ∀ q < N, rdK s3.M (wB + q) = Gauss.gred N st v q := fun q hq => by
    rw [rdK_eq (f2 _ (by omega)), hw2 q hq]
  have hX3 : ∀ x, 256 ≤ x → (x < gB ∨ gB + N * N + 2 * N ≤ x) → rd s3.M x = rd s.M x := fun x hx hx' => by
    rw [f2 x hx, d2 x hx (by omega), c2 x hx (by omega)]
  -- R4
  have hR4 : ∃ s4 : St, semXIR I (.ite gFd (updU N tB pB wB) (.blk [])) s3 = s4 ∧ Inv s4.M ∧
      s4.M.size = s.M.size ∧ GRel N gB (gB + N * N) s4.M (Gauss.gstep N st v) ∧ rd s4.M gRA = toWord ra ∧
      (∀ x, 256 ≤ x → (x < gB ∨ gB + N * N + 2 * N ≤ x) → rd s4.M x = rd s.M x) := by
    refine ⟨_, rfl, ?_⟩
    rw [Lvm.X.semXIR_ite]
    unfold Gauss.gstep
    revert f1
    cases h : Gauss.firstNZ N (Gauss.gred N st v) with
    | none =>
      intro f1
      rw [if_pos (show rd s3.M gFd = 0 from f1), sem_blk']; simp only [runPrims_nil]
      exact ⟨hM3, by rw [z3, z2, z1], ⟨hT3, hP3⟩, hRA3, hX3⟩
    | some j =>
      intro f1
      obtain ⟨f1a, f1b⟩ : rd s3.M gFd = 1 ∧ rd s3.M gJ = toWord j := f1
      have hj := (Gauss.firstNZ_some h).1
      rw [if_neg (by rw [f1a]; decide)]
      obtain ⟨u1, u2, u3⟩ := updU_sem I s3 hM3 (N := N) (tB := tB) (pB := pB) (wB := wB) (j := j)
        (by omega) hN hj hg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1b
      have hM4 := inv_sem I (wf_updU N tB pB wB) hM3
      refine ⟨hM4, by rw [size_sem, z3, z2, z1], ⟨fun p hp q hq => ?_, fun p hp => ?_⟩, ?_, fun x hx hx' => ?_⟩
      · rw [u1 p hp q hq]
        simp only
        split_ifs
        · rw [hW3 j hj, hW3 q hq]
        · rw [hT3 p hp q hq, hT3 p hp j hj, hW3 j hj, hW3 q hq, CharTwo.sub_eq_add]
      · simp only [Function.update_apply]
        by_cases hpj : p = j
        · subst hpj; rw [if_pos rfl, if_pos rfl]; exact u2
        · rw [if_neg hpj, u3 _ (by omega) (by omega) (by omega), hP3 p hp]
      · rw [frame I _ s3 (wf_updU N tB pB wB) hM3 _ (by decide) (nwr rfl), hRA3]
      · rw [u3 x hx (by omega) (by omega), hX3 x hx hx']
  obtain ⟨s4, hs4, hM4, z4, hG4, hRA4, hX4⟩ := hR4
  rw [hs4]
  refine ⟨⟨fun p hp q hq => ?_, fun p hp => ?_⟩, ?_, fun x hx hx' => ?_, ?_, ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), hG4.1 p hp q hq]
  · rw [rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hG4.2 p hp]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [hRA4, add_toWord]
  · rw [rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hX4 x hx hx']
  · exact inv_sem I (P := .blk [.const gK (toWord aS), .op .add gRA gRA gK])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM4
  · rw [size_sem, z4]

/-! ## The whole elimination -/

/-- **Gaussian elimination** of the `rows × N` matrix at `mA` (row stride `N`) into `T`/flags at `gB`. -/
def gaussIR (N rows mA gB : ℕ) : XIR :=
  .seq (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0, .const gF 0])
    (.seq (linLoop (N * N + N)) (.seq (.blk [.const gRA (toWord mA), .const gN0 (toWord rows)])
      (.loopK gC0 gN0 (toWord rows) (rowIR N N gB))))

theorem wf_gaussIR (N rows mA gB : ℕ) : WF (gaussIR N rows mA gB) :=
  (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem gaussIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {N rows mA gB : ℕ} {A : ℕ → ℕ → BF64}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20) (hrows : rows < 2 ^ 20) (hg : 256 ≤ gB)
    (hge : gB + N * N + 2 * N ≤ 2 ^ 34) (hm : 256 ≤ mA) (hme : mA + N * rows ≤ 2 ^ 34)
    (hdis : mA + N * rows ≤ gB ∨ gB + N * N + 2 * N ≤ mA)
    (hA : ∀ i < rows, ∀ j < N, rdK s.M (mA + N * i + j) = A i j) :
    GRel N gB (gB + N * N) (semXIR I (gaussIR N rows mA gB) s).M (Gauss.gauss N A rows) ∧
    (∀ x, 256 ≤ x → (x < gB ∨ gB + N * N + 2 * N ≤ x) → rd (semXIR I (gaussIR N rows mA gB) s).M x = rd s.M x) ∧
    Inv (semXIR I (gaussIR N rows mA gB) s).M ∧ (semXIR I (gaussIR N rows mA gB) s).M.size = s.M.size := by
  have hs : 256 ≤ s.M.size := by omega
  simp only [gaussIR, Lvm.X.semXIR_seq]
  have hM1 := inv_sem I (P := .blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
    .const gF 0]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b1 : rd (semXIR I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
        .const gF 0]) s).M gD = toWord gB ∧
      rd (semXIR I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
        .const gF 0]) s).M gS = toWord (gB + N * N + N) ∧
      rd (semXIR I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
        .const gF 0]) s).M gA = 0 ∧
      rd (semXIR I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
        .const gF 0]) s).M gF = 0 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
  have z1 := size_sem I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
    .const gF 0]) s
  have k1 : ∀ x, 256 ≤ x → rd (semXIR I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)),
      .const gA 0, .const gF 0]) s).M x = rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  generalize semXIR I (.blk [.const gD (toWord gB), .const gS (toWord (gB + N * N + N)), .const gA 0,
    .const gF 0]) s = s1 at hM1 b1 z1 k1
  obtain ⟨b1d, b1s, b1a, b1f⟩ := b1
  obtain ⟨l1, -, -, l4⟩ := linLoop_sem I s1 hM1 (n := N * N + N) (d0 := gB) (s0 := gB + N * N + N)
    (by simp only [regs]; omega) (by omega) (by omega) (by simp only [regs]; omega) (by omega)
    (fun q hq => Or.inr (by omega)) b1d b1s
  have hM2 := inv_sem I (wf_linLoop (N * N + N)) hM1
  have z2 := size_sem I (linLoop (N * N + N)) s1
  generalize semXIR I (linLoop (N * N + N)) s1 = s2 at l1 l4 hM2 z2
  have hz2 : ∀ q < N * N + N, rdK s2.M (gB + q) = 0 := fun q hq => by
    rw [l1 q hq, rdK_zero b1a, rdK_zero b1f, zero_mul, zero_mul, add_zero]
  have hk2 : ∀ x, 256 ≤ x → (x < gB ∨ gB + N * N + N ≤ x) → rd s2.M x = rd s.M x := fun x hx hx' => by
    rw [l4 x (by simp only [regs]; omega) (by omega), k1 x hx]
  have hM3 := inv_sem I (P := .blk [.const gRA (toWord mA), .const gN0 (toWord rows)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
  have b3 : rd (semXIR I (.blk [.const gRA (toWord mA), .const gN0 (toWord rows)]) s2).M gRA = toWord mA ∧
      rd (semXIR I (.blk [.const gRA (toWord mA), .const gN0 (toWord rows)]) s2).M gN0 = toWord rows := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_⟩ <;> (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
  have z3 := size_sem I (.blk [.const gRA (toWord mA), .const gN0 (toWord rows)]) s2
  have k3 : ∀ x, 256 ≤ x → rd (semXIR I (.blk [.const gRA (toWord mA), .const gN0 (toWord rows)]) s2).M x =
      rd s2.M x :=
    fun x hx => rd_blk_keep I _ s2 (by simp [Prim.dst]; refine ⟨?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  generalize semXIR I (.blk [.const gRA (toWord mA), .const gN0 (toWord rows)]) s2 = s3 at hM3 b3 z3 k3
  obtain ⟨b3r, b3n⟩ := b3
  let A' : ℕ → ℕ → BF64 := fun i j ↦ rdK s.M (mA + N * i + j)
  let P : ℕ → St → Prop := fun i t => Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M gRA = toWord (mA + N * i) ∧
    GRel N gB (gB + N * N) t.M (Gauss.gauss N A' i) ∧
    (∀ x, 256 ≤ x → (x < gB ∨ gB + N * N + 2 * N ≤ x) → rd t.M x = rd s.M x)
  have hE : ∀ i, i ≠ gC0 → i ≠ cTmp → rd (entryK gC0 gN0 (toWord rows) s3.M) i = rd s3.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC0 gN0 (toWord rows) s3.M, s3.o⟩ := by
    refine ⟨inv_entryK hM3 (by decide), by simp only [size_entryK, z3, z2, z1], ?_, ⟨fun p hp q hq => ?_,
      fun p hp => ?_⟩, fun x hx hx' => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), b3r, Nat.mul_zero, Nat.add_zero]
    · have := row_lt hp hq
      rw [rdK_eq (hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), rdK_eq (k3 _ (by omega)), add_assoc, hz2 _ (by omega)]; rfl
    · rw [hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k3 _ (by omega), ← rdK_eq_zero_iff.1 (hz2 (N * N + p) (by omega))]
      · simp only [Gauss.gauss, Bool.false_eq_true, if_false]; rw [add_assoc]
    · rw [hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k3 x hx, hk2 x hx (by omega)]
  have hstep : ∀ i t, i < rows → P i t → P (i + 1) (decS gC0 (semXIR I (rowIR N N gB) t)) := by
    rintro i t hi ⟨i1, i2, i3, i4, i5⟩
    have hil : N * i + N ≤ N * rows := by
      have := Nat.mul_le_mul_left N (show i + 1 ≤ rows by omega); rw [Nat.mul_succ] at this; exact this
    obtain ⟨r1, r2, r3, r4, r5⟩ := rowIR_sem I t i1 (N := N) (aS := N) (gB := gB) (ra := mA + N * i)
      (st := Gauss.gauss N A' i) (by omega) hN hg hge (by omega) (by omega)
      (by rcases hdis with h | h <;> omega) i3 i4
    have dc : ∀ x, x ≠ gC0 → rd (decS gC0 (semXIR I (rowIR N N gB) t)).M x = rd (semXIR I (rowIR N N gB) t).M x :=
      fun x h => rd_decS (Ne.symm h) _
    have hrow : GEq N (Gauss.gstep N (Gauss.gauss N A' i) fun j ↦ rdK t.M (mA + N * i + j))
        (Gauss.gauss N A' (i + 1)) :=
      gstep_congr ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩ fun j hj =>
        rdK_eq (i5 _ (by omega) (by rcases hdis with h | h <;> omega))
    refine ⟨inv_decS r4 (by decide), by rw [size_decS, r5, i2], ?_, ⟨fun p hp q hq => ?_, fun p hp => ?_⟩,
      fun x hx hx' => ?_⟩
    · rw [dc _ (by decide), r2, Nat.mul_succ, Nat.add_assoc]
    · have := row_lt hp hq
      rw [rdK_eq (dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), r1.1 p hp q hq, hrow.1 p hp q hq]
    · rw [dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), r1.2 p hp, hrow.2 p hp]
    · rw [dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), r3 x hx hx', i5 x hx hx']
  have := loopK_run I (rowIR N N gB) P s3 hM3 (by decide) (by decide) (by decide) b3n (by omega) h0 hstep
  obtain ⟨p1, p2, -, p4, p5⟩ := this
  exact ⟨p4.of_geq (gauss_congr rows hA), p5, p1, p2⟩

end Lvm6.Whir.PQ.X13

end

-- ===== module GX6 =====
section

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset

attribute [local irreducible] entryK storeM

/-! ## The first zero flag (the first free column) -/

def findZBody (wB : ℕ) : XIR :=
  .seq (.blk [.const gK (toWord wB), .op .add gK gK gQ]) (.seq (.load gW gK)
    (.seq (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ, .const gFd 1])))
      (.blk [.op .add gQ gQ cOne])))

def findZLoop (N wB : ℕ) : XIR :=
  .seq (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)])
    (.loopK gC3 gN3 (toWord N) (findZBody wB))

theorem wf_findZBody (wB : ℕ) : WF (findZBody wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem wf_findZLoop (N wB : ℕ) : WF (findZLoop N wB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem findZLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {N wB : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 20) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 34) :
    FindOK (semXIR I (findZLoop N wB) s).M (Gauss.firstNZ N (fun q ↦ if rd s.M (wB + q) = 0 then (1 : BF64) else 0)) ∧
    (∀ x, 256 ≤ x → rd (semXIR I (findZLoop N wB) s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  rw [findZLoop, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0 : rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M gFd = 0 ∧
      rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M gQ = toWord 0 ∧
      rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M gN3 = toWord N := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_, ?_⟩ <;> ((simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ x, 256 ≤ x →
      rd (semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s).M x = rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  have z0 := size_sem I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s
  generalize semXIR I (.blk [.const gFd 0, .const gJ 0, .const gQ 0, .const gN3 (toWord N)]) s = s0
    at hM0 b0 k0 z0
  obtain ⟨b1, b2, b3⟩ := b0
  set w : ℕ → BF64 := fun q ↦ if rd s.M (wB + q) = 0 then (1 : BF64) else 0
  let P : ℕ → St → Prop := fun q t => Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M gQ = toWord q ∧
    (∀ x, 256 ≤ x → rd t.M x = rd s.M x) ∧ FindOK t.M (Gauss.firstNZ q w)
  have hE : ∀ i, i ≠ gC3 → i ≠ cTmp → rd (entryK gC3 gN3 (toWord N) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC3 gN3 (toWord N) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), b2]
    · rw [hE _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k0 x hx]
    · show rd _ gFd = 0
      rw [hE _ (by decide) (by decide), b1]
  have hstep : ∀ q t, q < N → P q t → P (q + 1) (decS gC3 (semXIR I (findZBody wB) t)) := by
    rintro q t hq ⟨i1, i2, i3, i4, i5⟩
    have dc : ∀ i, i ≠ gC3 → rd (decS gC3 (semXIR I (findZBody wB) t)).M i =
        rd (semXIR I (findZBody wB) t).M i := fun i h => rd_decS (Ne.symm h) _
    simp only [findZBody, Lvm.X.semXIR_seq] at dc ⊢
    have hM1 := inv_sem I (P := .blk [.const gK (toWord wB), .op .add gK gK gQ])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) i1
    have a1 : rd (semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t).M gK = toWord (wB + q) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [i3, add_toWord]
    have k1 : ∀ r, r ≠ gK → rd (semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t).M r = rd t.M r :=
      fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
    have z1 := size_sem I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t
    generalize semXIR I (.blk [.const gK (toWord wB), .op .add gK gK gQ]) t = t1 at hM1 a1 k1 z1 dc
    obtain ⟨l1, l2, hM2⟩ := load_sem I t1 hM1 (d := gW) (p := gK) (by decide) (by decide) a1 (by omega)
    have z2 := size_sem I (.load gW gK) t1
    generalize semXIR I (.load gW gK) t1 = t2 at l1 l2 hM2 z2 dc
    rw [k1 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i4 _ (by omega)] at l1
    have e2 : ∀ r, r ≠ gK → r ≠ gW → rd t2.M r = rd t.M r := fun r h1 h2 => (l2 r h2).trans (k1 r h1)
    -- the branch: its effect on gFd, gJ
    have hbr : ∀ r, r ≠ gJ → r ≠ gFd →
        rd (semXIR I (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ, .const gFd 1]))) t2).M r =
          rd t2.M r := by
      intro r h1 h2
      rw [Lvm.X.semXIR_ite]; split
      · rw [Lvm.X.semXIR_ite]; split
        · exact rd_blk_keep I _ t2 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
        · rfl
      · rfl
    have hfd : FindOK (semXIR I (.ite gFd (.blk []) (.ite gW (.blk [])
        (.blk [.op .or gJ gQ gQ, .const gFd 1]))) t2).M (Gauss.firstNZ (q + 1) w) := by
      rw [firstNZ_succ]
      have hfd2 : rd t2.M gFd = rd t.M gFd := e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
      have hj2 : rd t2.M gJ = rd t.M gJ := e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
      have hq2 : rd t2.M gQ = toWord q := by rw [e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i3]
      have hs2 : 256 ≤ t2.M.size := by omega
      revert i5
      cases Gauss.firstNZ q w with
      | some j =>
        rintro ⟨f1, f2⟩
        rw [Lvm.X.semXIR_ite, if_neg (by rw [hfd2, f1]; decide)]
        rw [sem_blk']; simp only [runPrims_nil]
        exact ⟨by rw [hfd2, f1], by rw [hj2, f2]⟩
      | none =>
        intro f0
        rw [Lvm.X.semXIR_ite, if_pos (by rw [hfd2]; exact f0), Lvm.X.semXIR_ite]
        by_cases hr : rd s.M (wB + q) = 0
        · have hwq : w q ≠ 0 := by simp only [w, if_pos hr]; exact one_ne_zero
          rw [if_pos (by rw [l1]; exact hr)]
          simp only [ne_eq, hwq, not_false_eq_true, if_true]
          rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
          refine ⟨by (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_⟩
          (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, hq2]
        · have hwq : w q = 0 := by simp only [w, if_neg hr]
          rw [if_neg (by rw [l1]; exact hr)]
          simp only [hwq, ne_eq, not_true_eq_false, if_false]
          show rd t2.M gFd = 0
          rw [hfd2]; exact f0
    have z3 := size_sem I (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ, .const gFd 1]))) t2
    have hM3 := inv_sem I (P := .ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ, .const gFd 1])))
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
    generalize semXIR I (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ, .const gFd 1]))) t2 = t3
      at hbr hfd z3 hM3 dc
    have hM4 := inv_sem I (P := .blk [.op .add gQ gQ cOne]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
    have k4 : ∀ r, r ≠ gQ → rd (semXIR I (.blk [.op .add gQ gQ cOne]) t3).M r = rd t3.M r :=
      fun r hr => rd_blk_keep I _ t3 (by simp [Prim.dst]; exact Ne.symm hr)
    refine ⟨inv_decS hM4 (by decide), by rw [size_decS, size_sem, z3, z2, z1, i2], ?_, fun x hx => ?_, ?_⟩
    · rw [dc _ (by decide), sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
      rw [rd_cOne hM3, hbr _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i3, add_one_toWord]
    · rw [dc _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k4 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hbr _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), e2 _ (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i4 x hx]
    · have g1 : rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gFd = rd t3.M gFd := by
        rw [rd_decS (by decide), k4 _ (by decide)]
      have g2 : rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gJ = rd t3.M gJ := by
        rw [rd_decS (by decide), k4 _ (by decide)]
      revert hfd
      cases Gauss.firstNZ (q + 1) w with
      | none => intro h; show rd _ gFd = 0; rw [g1]; exact h
      | some j => rintro ⟨h1, h2⟩; exact ⟨by rw [g1, h1], by rw [g2, h2]⟩
  have := loopK_run I (findZBody wB) P s0 hM0 (by decide) (by decide) (by decide) b3 (by omega) h0 hstep
  obtain ⟨-, -, -, r4, r5⟩ := this
  exact ⟨r5, r4⟩

theorem firstFree_eq (N : ℕ) (st : Gauss.GS BF64) :
    Gauss.firstFree N st = Gauss.firstNZ N (fun q ↦ if st.piv q then (0 : BF64) else 1) := by
  unfold Gauss.firstFree Gauss.firstNZ
  congr 1
  funext j
  rcases h : st.piv j <;> simp [h]

end Lvm6.Whir.PQ.X13

end

-- ===== module GX7 =====
section

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset

attribute [local irreducible] entryK storeM

/-! ## Registers of the product loop and the output block -/
def oA : ℕ := 141
def oB : ℕ := 142
def oD : ℕ := 143
def oU : ℕ := 144
def oV : ℕ := 145
def oT : ℕ := 146
def oSt : ℕ := 147
def oC : ℕ := 148
def oN : ℕ := 149
def oC2 : ℕ := 150
def oN2 : ℕ := 151
def oRc : ℕ := 152
def oDc : ℕ := 153
def oK : ℕ := 154

-- (tactic `ro2` expanded in place at its uses)

-- (tactic `rset2` expanded in place at its uses)

/-- One product cell: `M[d] := M[a]·M[b]`, then `a += 1`, `b += st`, `d += 1`. -/
def pmBody : XIR :=
  .seq (.load oU oA) (.seq (.load oV oB) (.seq (mulK oT oU oV) (.seq (.store oD oT)
    (.blk [.op .add oA oA cOne, .op .add oB oB oSt, .op .add oD oD cOne]))))

theorem wf_pmBody : WF pmBody := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem pmBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b d st : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (ha : 256 ≤ a) (hae : a < 2 ^ 34) (hb : 256 ≤ b) (hbe : b < 2 ^ 34)
    (hd : 256 ≤ d) (hde : d < 2 ^ 34) (hst : st < 2 ^ 34)
    (hA : rd s.M oA = toWord a) (hB : rd s.M oB = toWord b) (hD : rd s.M oD = toWord d)
    (hS : rd s.M oSt = toWord st) :
    rdK (semXIR I pmBody s).M d = rdK s.M a * rdK s.M b ∧
    rd (semXIR I pmBody s).M oA = toWord (a + 1) ∧ rd (semXIR I pmBody s).M oB = toWord (b + st) ∧
    rd (semXIR I pmBody s).M oD = toWord (d + 1) ∧
    (∀ x, (x < 5 ∨ 9 ≤ x) → x ≠ oU → x ≠ oV → x ≠ oT → x ≠ oA → x ≠ oB → x ≠ oD → x ≠ cTmp → x ≠ d →
      rd (semXIR I pmBody s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  simp only [pmBody, Lvm.X.semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := oU) (p := oA) (by decide) (by decide) hA (by omega)
  have z1 := size_sem I (.load oU oA) s
  generalize semXIR I (.load oU oA) s = s1 at l1 l2 hM1 z1
  obtain ⟨m1, m2, hM2⟩ := load_sem I s1 hM1 (d := oV) (p := oB) (by decide) (by decide)
    (by rw [l2 _ (by decide), hB]) (by omega)
  have z2 := size_sem I (.load oV oB) s1
  generalize semXIR I (.load oV oB) s1 = s2 at m1 m2 hM2 z2
  have k3 := mulK_sem (I := I) (s := s2) hM2 (d := oT) (a := oU) (b := oV) (by decide) (by decide) (by decide)
    (by decide)
  have f3 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ oT → rd (semXIR I (mulK oT oU oV) s2).M i = rd s2.M i :=
    fun i h1 h2 => by rw [mulK, sem_blk]; exact mulKC_frame _ _ _ h1 h2 _
  have hM3 := inv_sem I (wf_mulK oT oU oV (by decide)) hM2
  have z3 := size_sem I (mulK oT oU oV) s2
  generalize semXIR I (mulK oT oU oV) s2 = s3 at k3 f3 hM3 z3
  have e3 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ oT → i ≠ oU → i ≠ oV → rd s3.M i = rd s.M i :=
    fun i h1 h2 h3 h4 => by rw [f3 i h1 h2, m2 i h4, l2 i h3]
  obtain ⟨c1, c2, hM4⟩ := store_sem I s3 hM3 (p := oD) (v := oT) (x := d) (by decide) (by decide)
    (by rw [e3 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hD]) (by simp only [regs]; omega) (by omega) (by omega)
  have z4 := size_sem I (.store oD oT) s3
  generalize semXIR I (.store oD oT) s3 = s4 at c1 c2 hM4 z4
  have e4 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ oT → i ≠ oU → i ≠ oV → i ≠ d → i ≠ cTmp → rd s4.M i = rd s.M i :=
    fun i h1 h2 h3 h4 h5 h6 => (c2 i h5 h6).trans (e3 i h1 h2 h3 h4)
  have v4 : rdK s4.M d = rdK s.M a * rdK s.M b := by
    rw [rdK_eq c1, k3, rdK_eq m1, rdK_eq (m2 oU (by decide)), rdK_eq l1, rdK_eq (l2 b (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
  have hs4 : 256 ≤ s4.M.size := by omega
  have h1c : rd s4.M cOne = 1 := rd_cOne hM4
  refine ⟨?_, ?_, ?_, ?_, fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_, ?_, ?_⟩ <;> (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), v4]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [h1c, e4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hA, add_one_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [e4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hB,
      e4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hS, add_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [h1c, e4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), hD, add_one_toWord]
  · rw [rd_blk_keep I _ s4 (by simp [Prim.dst]; exact ⟨Ne.symm h5, Ne.symm h6, Ne.symm h7⟩),
      e4 x h1 h4 h2 h3 h9 h8]

/-- `n` product cells `M[d + q] := M[a + q]·M[b + st·q]` from the pointers `oA = a`, `oB = b`, `oD = d`. -/
def pmLoop (n st : ℕ) : XIR :=
  .seq (.blk [.const oN (toWord n), .const oSt (toWord st)]) (.loopK oC oN (toWord n) pmBody)

theorem wf_pmLoop (n st : ℕ) : WF (pmLoop n st) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem pmLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n st a0 b0 d0 : ℕ}
    (hsz : 2 ^ 34 ≤ s.M.size) (hn : n < 2 ^ 20) (hst : st < 2 ^ 12)
    (ha : 256 ≤ a0) (hae : a0 + n ≤ 2 ^ 34) (hb : 256 ≤ b0) (hbe : b0 + st * n < 2 ^ 34)
    (hd : 256 ≤ d0) (hde : d0 + n ≤ 2 ^ 34)
    (hdisA : ∀ q < n, a0 + q < d0 ∨ d0 + n ≤ a0 + q) (hdisB : ∀ q < n, b0 + st * q < d0 ∨ d0 + n ≤ b0 + st * q)
    (hA : rd s.M oA = toWord a0) (hB : rd s.M oB = toWord b0) (hD : rd s.M oD = toWord d0) :
    (∀ q < n, rdK (semXIR I (pmLoop n st) s).M (d0 + q) = rdK s.M (a0 + q) * rdK s.M (b0 + st * q)) ∧
    (∀ x, 256 ≤ x → (x < d0 ∨ d0 + n ≤ x) → rd (semXIR I (pmLoop n st) s).M x = rd s.M x) := by
  have hs : 256 ≤ s.M.size := by omega
  rw [pmLoop, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const oN (toWord n), .const oSt (toWord st)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0' : rd (semXIR I (.blk [.const oN (toWord n), .const oSt (toWord st)]) s).M oN = toWord n ∧
      rd (semXIR I (.blk [.const oN (toWord n), .const oSt (toWord st)]) s).M oSt = toWord st := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_⟩ <;> (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
  have k0 : ∀ r, r ≠ oN → r ≠ oSt →
      rd (semXIR I (.blk [.const oN (toWord n), .const oSt (toWord st)]) s).M r = rd s.M r :=
    fun r h1 h2 => rd_blk_keep I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have z0 := size_sem I (.blk [.const oN (toWord n), .const oSt (toWord st)]) s
  generalize semXIR I (.blk [.const oN (toWord n), .const oSt (toWord st)]) s = s0 at hM0 b0' k0 z0
  obtain ⟨b0n, b0s⟩ := b0'
  let P : ℕ → St → Prop := fun j t => Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M oA = toWord (a0 + j) ∧ rd t.M oB = toWord (b0 + st * j) ∧ rd t.M oD = toWord (d0 + j) ∧
    rd t.M oSt = toWord st ∧
    (∀ q < j, rdK t.M (d0 + q) = rdK s.M (a0 + q) * rdK s.M (b0 + st * q)) ∧
    (∀ x, 256 ≤ x → (x < d0 ∨ d0 + j ≤ x) → rd t.M x = rd s.M x)
  have hE : ∀ i, i ≠ oC → i ≠ cTmp → rd (entryK oC oN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK oC oN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, ?_,
      fun q hq => absurd hq (by omega), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), k0 _ (by decide) (by decide), hA, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide) (by decide), hB, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide) (by decide), hD, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), b0s]
    · rw [hE _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k0 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))]
  have hstep : ∀ j t, j < n → P j t → P (j + 1) (decS oC (semXIR I pmBody t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hbj : st * j + st ≤ st * n := by
      have := Nat.mul_le_mul_left st (show j + 1 ≤ n by omega); rw [Nat.mul_succ] at this; exact this
    obtain ⟨c1, c2, c3, c4, c5⟩ := pmBody_sem I t i1 (a := a0 + j) (b := b0 + st * j) (d := d0 + j) (st := st)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i3 i4 i5 i6
    have bI := inv_sem I wf_pmBody i1
    have dc : ∀ i, i ≠ oC → rd (decS oC (semXIR I pmBody t)).M i = rd (semXIR I pmBody t).M i :=
      fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS bI (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, ?_, fun q hq => ?_,
      fun x hx hx' => ?_⟩
    · rw [dc _ (by decide), c2, Nat.add_assoc]
    · rw [dc _ (by decide), c3, Nat.mul_succ, Nat.add_assoc]
    · rw [dc _ (by decide), c4, Nat.add_assoc]
    · rw [dc _ (by decide), c5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i6]
    · rw [rdK_eq (dc _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
      · rw [rdK_eq (c5 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by omega)),
          i7 q hq]
      · rw [hq, c1, rdK_eq (i8 _ (by omega) (by rcases hdisA j hj with h | h <;> omega)),
          rdK_eq (i8 _ (by omega) (by rcases hdisB j hj with h | h <;> omega))]
    · rw [dc _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), c5 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by omega),
        i8 x hx (by omega)]
  have := loopK_run I pmBody P s0 hM0 (by decide) (by decide) (by decide) b0n (by omega) h0 hstep
  obtain ⟨-, -, -, -, -, -, r7, r8⟩ := this
  exact ⟨r7, r8⟩

end Lvm6.Whir.PQ.X13

end

-- ===== module GX8 =====
section

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset

attribute [local irreducible] entryK storeM

theorem col_le {str c n : ℕ} (h : c < n) : str * c + str ≤ str * n := by
  have := Nat.mul_le_mul_left str (show c + 1 ≤ n by omega); rw [Nat.mul_succ] at this; exact this

theorem rdK_flag {M : Mem} {x : ℕ} {b : Bool} (h : rd M x = if b then 1 else 0) :
    rdK M x = if b then (1 : BF64) else 0 := by
  cases b
  · rw [if_neg (by decide)]; exact rdK_zero (by rw [h]; rfl)
  · rw [if_pos rfl]; exact rdK_one (by rw [h]; rfl)

/-! ## Phase 2: the kernel vector of the first free column -/

/-- **The denominator's coefficients**: `j₀` = the first free column of the state at `gB` (`N` columns), the
kernel vector `kerVec` written at `dB`, `j₀` into `rDelta`. -/
def kerIR (N gB dB : ℕ) : XIR :=
  .seq (findZLoop N (gB + N * N)) (.seq (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
    .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) (.seq (pmLoop N N)
    (.seq (.blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1]) (.seq (.store oK oU)
      (.blk [.op .or rDelta gJ gJ])))))

theorem wf_kerIR (N gB dB : ℕ) : WF (kerIR N gB dB) := (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem kerIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {N gB dB j₀ : ℕ} {st : Gauss.GS BF64}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 12) (hg : 256 ≤ gB) (hge : gB + N * N + 2 * N ≤ 2 ^ 34)
    (hd : 256 ≤ dB) (hde : dB + N ≤ 2 ^ 34) (hdis : dB + N ≤ gB ∨ gB + N * N + 2 * N ≤ dB)
    (hG : GRel N gB (gB + N * N) s.M st) (hff : Gauss.firstFree N st = some j₀) :
    (∀ q < N, rdK (semXIR I (kerIR N gB dB) s).M (dB + q) = Gauss.kerVec N st j₀ q) ∧
    rd (semXIR I (kerIR N gB dB) s).M rDelta = toWord j₀ ∧
    (∀ x, 256 ≤ x → (x < dB ∨ dB + N ≤ x) → rd (semXIR I (kerIR N gB dB) s).M x = rd s.M x) ∧
    Inv (semXIR I (kerIR N gB dB) s).M ∧ (semXIR I (kerIR N gB dB) s).M.size = s.M.size := by
  have hs : 256 ≤ s.M.size := by omega
  have hj : j₀ < N := (List.mem_range.1 (List.mem_of_find?_eq_some hff))
  simp only [kerIR, Lvm.X.semXIR_seq]
  obtain ⟨f1, f2⟩ := findZLoop_sem I s hM (N := N) (wB := gB + N * N) hsz (by omega) (by omega) (by omega)
  have e1 : Gauss.firstNZ N (fun q ↦ if rd s.M (gB + N * N + q) = 0 then (1 : BF64) else 0) = some j₀ := by
    rw [← hff, firstFree_eq]
    refine firstNZ_congr fun q hq => ?_
    rw [hG.2 q hq]
    cases st.piv q
    · simp
    · simp only [if_true]; rw [if_neg (by decide)]
  rw [e1] at f1
  obtain ⟨-, f1j⟩ : rd _ gFd = 1 ∧ rd _ gJ = toWord j₀ := f1
  have hM1 := inv_sem I (wf_findZLoop N (gB + N * N)) hM
  have z1 := size_sem I (findZLoop N (gB + N * N)) s
  generalize semXIR I (findZLoop N (gB + N * N)) s = s1 at f1j f2 hM1 z1
  have hM2 := inv_sem I (P := .blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
    .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM1
  have b2 : rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
        .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1).M oA = toWord (gB + N * N) ∧
      rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
        .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1).M oB = toWord (gB + j₀) ∧
      rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
        .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1).M oD = toWord dB := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨by (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_, by (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])⟩
    (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, f1j, add_toWord, Nat.add_comm]
  have k2 : ∀ x, 256 ≤ x → rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
      .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1).M x = rd s1.M x :=
    fun x hx => rd_blk_keep I _ s1 (by simp [Prim.dst]; (repeat' constructor) <;> (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  have kJ : rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
      .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1).M gJ = toWord j₀ := by
    rw [rd_blk_keep I _ s1 (by simp [Prim.dst]; (repeat' constructor) <;> (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), f1j]
  have z2 := size_sem I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
      .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1
  generalize semXIR I (.blk [.const oA (toWord (gB + N * N)), .const oK (toWord gB),
      .op .or oB gJ gJ, .op .add oB oB oK, .const oD (toWord dB)]) s1 = s2 at hM2 b2 k2 kJ z2
  obtain ⟨b2a, b2b, b2d⟩ := b2
  obtain ⟨p1, p2⟩ := pmLoop_sem I s2 hM2 (n := N) (st := N) (a0 := gB + N * N) (b0 := gB + j₀) (d0 := dB)
    (by omega) (by omega) hN (by omega) (by omega) (by omega) (by omega)
    hd hde (fun q hq => by rcases hdis with h | h <;> omega)
    (fun q hq => by have := row_lt hq hj; rcases hdis with h | h <;> omega) b2a b2b b2d
  have hM3 := inv_sem I (wf_pmLoop N N) hM2
  have z3 := size_sem I (pmLoop N N) s2
  have fr3 : ∀ r, r < 256 → ¬ Writes (pmLoop N N) r → rd (semXIR I (pmLoop N N) s2).M r = rd s2.M r :=
    fun r hr hw => frame I _ s2 (wf_pmLoop N N) hM2 r hr hw
  generalize semXIR I (pmLoop N N) s2 = s3 at p1 p2 hM3 z3 fr3
  have kJ3 : rd s3.M gJ = toWord j₀ := by rw [fr3 _ (by decide) (nwr rfl), kJ]
  have hM4 := inv_sem I (P := .blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
  have b4 : rd (semXIR I (.blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1]) s3).M oK =
        toWord (dB + j₀) ∧
      rd (semXIR I (.blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1]) s3).M oU = 1 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, by (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])⟩
    (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [kJ3, add_toWord]
  have k4 : ∀ x, x ≠ oK → x ≠ oU →
      rd (semXIR I (.blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1]) s3).M x = rd s3.M x :=
    fun x h1 h2 => rd_blk_keep I _ s3 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have z4 := size_sem I (.blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1]) s3
  generalize semXIR I (.blk [.const oK (toWord dB), .op .add oK oK gJ, .const oU 1]) s3 = s4 at hM4 b4 k4 z4
  obtain ⟨b4k, b4u⟩ := b4
  obtain ⟨c1, c2, hM5⟩ := store_sem I s4 hM4 (p := oK) (v := oU) (x := dB + j₀) (by decide) (by decide) b4k
    (by simp only [regs]; omega) (by omega) (by omega)
  have z5 := size_sem I (.store oK oU) s4
  generalize semXIR I (.store oK oU) s4 = s5 at c1 c2 hM5 z5
  have kJ5 : rd s5.M gJ = toWord j₀ := by rw [c2 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), kJ3]
  refine ⟨fun q hq => ?_, ?_, fun x hx hx' => ?_, ?_, ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ s5 (by simp [Prim.dst]; (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
    by_cases hqj : q = j₀
    · rw [hqj, rdK_eq c1, rdK_one b4u]; simp [Gauss.kerVec]
    · rw [rdK_eq (c2 _ (by omega) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), rdK_eq (k4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), p1 q hq]
      have hrl := row_lt hq hj
      rw [rdK_eq (k2 _ (by omega)), rdK_eq (f2 _ (by omega)), rdK_flag (hG.2 q hq),
        rdK_eq (k2 _ (by omega)), rdK_eq (f2 _ (by omega)), show gB + j₀ + N * q = gB + N * q + j₀ by ring,
        hG.1 q hq j₀ hj]
      simp only [Gauss.kerVec, if_neg hqj, hq, true_and]
      cases st.piv q
      · simp
      · simp [CharTwo.neg_eq]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
    rw [eval_or, BitVec.or_self, kJ5]
  · rw [rd_blk_keep I _ s5 (by simp [Prim.dst]; (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), c2 _ (by omega) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k4 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))),
      p2 x hx hx', k2 x hx, f2 x hx]
  · exact inv_sem I (P := .blk [.op .or rDelta gJ gJ]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM5
  · rw [size_sem, z5, z4, z3, z2, z1]

/-! ## Phase 5: the output columns -/

def outBody (N gB d2 str : ℕ) : XIR :=
  .seq (.blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc]) (.seq (pmLoop (d2 + 1) N)
    (.blk [.op .add oRc oRc cOne, .const oK (toWord str), .op .add oDc oDc oK]))

/-- **The output**: column `c < nC` at `colB + str·c`, cell `x ≤ d2` = `flag(x)·T[x][f₀ + c]`. -/
def outIR (N gB f0 d2 nC colB str : ℕ) : XIR :=
  .seq (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB), .const oN2 (toWord nC)])
    (.loopK oC2 oN2 (toWord nC) (outBody N gB d2 str))

theorem wf_outIR (N gB f0 d2 nC colB str : ℕ) : WF (outIR N gB f0 d2 nC colB str) :=
  (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl

theorem outIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {N gB f0 d2 nC colB str : ℕ}
    {st : Gauss.GS BF64}
    (hsz : 2 ^ 34 ≤ s.M.size) (hN : N < 2 ^ 12) (hg : 256 ≤ gB) (hge : gB + N * N + 2 * N ≤ 2 ^ 34)
    (hd2 : d2 < N) (hf : f0 + nC ≤ N) (hnC : nC < 2 ^ 12) (hstr : d2 + 1 ≤ str) (hstr' : str < 2 ^ 34)
    (hc : 256 ≤ colB) (hce : colB + str * nC ≤ 2 ^ 34)
    (hdis : colB + str * nC ≤ gB ∨ gB + N * N + 2 * N ≤ colB)
    (hG : GRel N gB (gB + N * N) s.M st) :
    (∀ c < nC, ∀ x < d2 + 1, rdK (semXIR I (outIR N gB f0 d2 nC colB str) s).M (colB + str * c + x) =
      (if st.piv x then (1 : BF64) else 0) * st.T x (f0 + c)) ∧
    (∀ x, 256 ≤ x → (x < colB ∨ colB + str * nC ≤ x) →
      rd (semXIR I (outIR N gB f0 d2 nC colB str) s).M x = rd s.M x) ∧
    Inv (semXIR I (outIR N gB f0 d2 nC colB str) s).M := by
  have hs : 256 ≤ s.M.size := by omega
  rw [outIR, Lvm.X.semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
    .const oN2 (toWord nC)]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0 : rd (semXIR I (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
        .const oN2 (toWord nC)]) s).M oRc = toWord (gB + f0) ∧
      rd (semXIR I (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
        .const oN2 (toWord nC)]) s).M oDc = toWord colB ∧
      rd (semXIR I (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
        .const oN2 (toWord nC)]) s).M oN2 = toWord nC := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]; refine ⟨?_, ?_, ?_⟩ <;> (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
  have k0 : ∀ x, 256 ≤ x → rd (semXIR I (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
      .const oN2 (toWord nC)]) s).M x = rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; (repeat' constructor) <;> (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))
  have z0 := size_sem I (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
      .const oN2 (toWord nC)]) s
  generalize semXIR I (.blk [.const oRc (toWord (gB + f0)), .const oDc (toWord colB),
      .const oN2 (toWord nC)]) s = s0 at hM0 b0 k0 z0
  obtain ⟨b0r, b0d, b0n⟩ := b0
  let P : ℕ → St → Prop := fun c t => Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M oRc = toWord (gB + f0 + c) ∧ rd t.M oDc = toWord (colB + str * c) ∧
    (∀ c' < c, ∀ x < d2 + 1, rdK t.M (colB + str * c' + x) =
      (if st.piv x then (1 : BF64) else 0) * st.T x (f0 + c')) ∧
    (∀ x, 256 ≤ x → (x < colB ∨ colB + str * c ≤ x) → rd t.M x = rd s.M x)
  have hE : ∀ i, i ≠ oC2 → i ≠ cTmp → rd (entryK oC2 oN2 (toWord nC) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK oC2 oN2 (toWord nC) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_,
      fun c' hc' => absurd hc' (by omega), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), b0r, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), b0d, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k0 x hx]
  have hstep : ∀ c t, c < nC → P c t → P (c + 1) (decS oC2 (semXIR I (outBody N gB d2 str) t)) := by
    rintro c t hcn ⟨i1, i2, i3, i4, i5, i6⟩
    have hcc := col_le (str := str) hcn
    have dc : ∀ i, i ≠ oC2 → rd (decS oC2 (semXIR I (outBody N gB d2 str) t)).M i =
        rd (semXIR I (outBody N gB d2 str) t).M i := fun i h => rd_decS (Ne.symm h) _
    simp only [outBody, Lvm.X.semXIR_seq] at dc ⊢
    have hM1 := inv_sem I (P := .blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) i1
    have b1 : rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc])
          t).M oA = toWord (gB + N * N) ∧
        rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc])
          t).M oB = toWord (gB + f0 + c) ∧
        rd (semXIR I (.blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc])
          t).M oD = toWord (colB + str * c) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      refine ⟨by (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]), ?_, ?_⟩
      · (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, i3]
      · (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds]); rw [eval_or, BitVec.or_self, i4]
    have k1 : ∀ x, x ≠ oA → x ≠ oB → x ≠ oD → rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),
        .op .or oB oRc oRc, .op .or oD oDc oDc]) t).M x = rd t.M x :=
      fun x h1 h2 h3 => rd_blk_keep I _ t (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
    have z1 := size_sem I (.blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc]) t
    generalize semXIR I (.blk [.const oA (toWord (gB + N * N)), .op .or oB oRc oRc, .op .or oD oDc oDc]) t = t1
      at hM1 b1 k1 z1 dc
    obtain ⟨b1a, b1b, b1d⟩ := b1
    -- the reads lie in the Gauss region, untouched
    have hrd : ∀ x, gB ≤ x → x < gB + N * N + 2 * N → rd t1.M x = rd s.M x := fun x h1 h2 => by
      rw [k1 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i6 x (by omega) (by rcases hdis with h | h <;> omega)]
    obtain ⟨p1, p2⟩ := pmLoop_sem I t1 hM1 (n := d2 + 1) (st := N) (a0 := gB + N * N) (b0 := gB + f0 + c)
      (d0 := colB + str * c) (by omega) (by omega) hN (by omega) (by omega) (by omega)
      (by have := row_le (show d2 < N from hd2); have := Nat.mul_add_one N d2; omega)
      (by omega) (by omega) (fun q hq => by rcases hdis with h | h <;> omega)
      (fun q hq => by have := row_lt (show q < N by omega) (show f0 + c < N by omega)
                      rcases hdis with h | h <;> omega) b1a b1b b1d
    have hM2 := inv_sem I (wf_pmLoop (d2 + 1) N) hM1
    have z2 := size_sem I (pmLoop (d2 + 1) N) t1
    have fr2 : ∀ r, r < 256 → ¬ Writes (pmLoop (d2 + 1) N) r →
        rd (semXIR I (pmLoop (d2 + 1) N) t1).M r = rd t1.M r :=
      fun r hr hw => frame I _ t1 (wf_pmLoop (d2 + 1) N) hM1 r hr hw
    generalize semXIR I (pmLoop (d2 + 1) N) t1 = t2 at p1 p2 hM2 z2 fr2 dc
    have hM3 := inv_sem I (P := .blk [.op .add oRc oRc cOne, .const oK (toWord str), .op .add oDc oDc oK])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
    have k3 : ∀ x, x ≠ oRc → x ≠ oK → x ≠ oDc → rd (semXIR I (.blk [.op .add oRc oRc cOne, .const oK (toWord str),
        .op .add oDc oDc oK]) t2).M x = rd t2.M x :=
      fun x h1 h2 h3 => rd_blk_keep I _ t2 (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
    refine ⟨inv_decS hM3 (by decide), by rw [size_decS, size_sem, z2, z1, i2], ?_, ?_, fun c' hc' x hx => ?_,
      fun x hx hx' => ?_⟩
    · rw [dc _ (by decide), sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
      rw [rd_cOne hM2, fr2 _ (by decide) (nwr rfl), k1 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i3, add_one_toWord,
        Nat.add_assoc]
    · rw [dc _ (by decide), sem_blk']; simp only [runPrims, List.foldl, Prim.run]; (simp (disch := (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) only [rd_set_self, rd_set_ne, Array.size_setIfInBounds])
      rw [fr2 _ (by decide) (nwr rfl), k1 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), i4, add_toWord, Nat.mul_succ,
        Nat.add_assoc]
    · rw [rdK_eq (dc _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))), rdK_eq (k3 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | hc'
      · have := col_le (str := str) hc'
        rw [rdK_eq (p2 _ (by omega) (Or.inl (by omega))), rdK_eq (k1 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega)))),
          i5 c' hc' x hx]
      · rw [hc', p1 x hx, rdK_eq (hrd _ (by omega) (by omega)), rdK_flag (hG.2 x (by omega)),
          rdK_eq (hrd _ (by omega) (by have := row_lt (show x < N by omega) (show f0 + c < N by omega); omega)),
          show gB + f0 + c + N * x = gB + N * x + (f0 + c) by ring, hG.1 x (by omega) (f0 + c) (by omega)]
    · have := Nat.mul_add_one str c
      rw [dc _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), k3 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))), p2 x hx (by omega), k1 _ (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))) (by (first | decide | omega | (simp only [oA, oB, oD, oU, oV, oT, oSt, oC, oN, oC2, oN2, oRc, oDc, oK, rDelta, gD, gS, gA, gF, gU, gV, gT1, gT2, gC1, gN1, gI, gC0, gN0, gP, gC2, gN2, gR, gK, gFl, gFd, gJ, gQ, gC3, gN3, gIv, gW, gE, gRA, cTmp, cOne, regs, Array.size_setIfInBounds] at *; omega))),
        i6 x hx (by omega)]
  have := loopK_run I (outBody N gB d2 str) P s0 hM0 (by decide) (by decide) (by decide) b0n (by omega) h0 hstep
  obtain ⟨r1, -, -, -, r5, r6⟩ := this
  exact ⟨r5, r6, r1⟩

end Lvm6.Whir.PQ.X13

end

-- ===== module Gauss2 =====
section

/-! CN-X13 (P13): the second system's Gauss–Jordan kernel vector reads the quotient `pipeQ`. -/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Gauss

open Finset

variable {F : Type} [Field F] [DecidableEq F]

/-- A column that is zero in the processed rows stays zero in every stored row. -/
theorem T_zero_col (N : ℕ) (A : ℕ → ℕ → F) {z : ℕ} :
    ∀ k, (∀ i < k, A i z = 0) → ∀ p, (gauss N A k).T p z = 0
  | 0, _, _ => rfl
  | k + 1, h, p => by
    have ih := T_zero_col N A k (fun i hi ↦ h i (by omega))
    have hg : gred N (gauss N A k) (A k) z = 0 := by
      simp only [gred, h k (by omega), ih, mul_zero, sum_const_zero, sub_zero]
    show (gstep N (gauss N A k) (A k)).T p z = 0
    unfold gstep
    split
    · exact ih p
    · simp only [hg, mul_zero, ih, sub_zero]
      split_ifs <;> rfl

/-- A zero column is never a pivot. -/
theorem piv_zero_col {N : ℕ} {A : ℕ → ℕ → F} {k z : ℕ} (hz : z < N) (h : ∀ i < k, A i z = 0) :
    (gauss N A k).piv z = false := by
  by_contra hp
  have hm : z ∈ pivs N (gauss N A k) := mem_pivs.2 ⟨hz, by simpa using hp⟩
  have := (red_gauss N A k z hm).1
  rw [T_zero_col N A k h] at this
  exact zero_ne_one this

/-- A vector killed by the processed rows and zero at every free column is zero at every pivot. -/
theorem ker_piv_zero {N k : ℕ} {A : ℕ → ℕ → F} {c : ℕ → F} (hk : ∀ i < k, dot N (A i) c = 0)
    (hc : ∀ q < N, (gauss N A k).piv q = false → c q = 0) {p : ℕ}
    (hp : p ∈ pivs N (gauss N A k)) : c p = 0 := by
  have hR := red_gauss N A k
  have h := (ker_gauss N A c k).2 hk p hp
  simp only [dot] at h
  rw [Finset.sum_eq_single_of_mem p (mem_range.2 (mem_pivs.1 hp).1) (fun q hq hqp ↦ ?_),
    (hR p hp).1, one_mul] at h
  · exact h
  · by_cases hq' : (gauss N A k).piv q = true
    · rw [(hR p hp).2 q (mem_pivs.2 ⟨mem_range.1 hq, hq'⟩) hqp, zero_mul]
    · rw [hc q (mem_range.1 hq) (by simpa using hq'), mul_zero]

/-- The kernel vector of a free column is killed by the processed rows. -/
theorem kerVec_ker {N k : ℕ} {A : ℕ → ℕ → F} {j : ℕ} (hj : j < N)
    (hf : (gauss N A k).piv j = false) : ∀ i < k, dot N (A i) (kerVec N (gauss N A k) j) = 0 :=
  (ker_gauss N A _ k).1 fun _ hp ↦ dot_kerVec (red_gauss N A k) hj hf hp

omit [DecidableEq F] in
theorem dot_sub (N : ℕ) (u a b : ℕ → F) :
    dot N u (fun q ↦ a q - b q) = dot N u a - dot N u b := by
  simp [dot, mul_sub, sum_sub_distrib]

end Lvm6.Whir.PQ.Gauss

namespace Lvm6.Whir.PQ.X13

open Polynomial Finset

theorem card_le {Θ : ℕ} {X : ℕ → BF64} (hX : Set.InjOn X ↑(range Θ)) : Θ ≤ 2 ^ 64 := by
  classical
  have := Finset.card_le_univ ((range Θ).image X)
  rwa [card_image_of_injOn hX, card_range, BF64.card_bf64] at this

theorem nov_deg {x : ℕ} (hx : x < 2 ^ 64) : nov x ≠ 0 ∧ (nov x).natDegree = x :=
  Lvm.Nb.novelX_natDegree Lvm6.Subfield32.point_injOn hx

theorem natDeg_lt {p : BF64[X]} {m : ℕ} (hm : 0 < m) (h : p.degree < m) : p.natDegree < m := by
  by_cases hp : p = 0
  · simp [hp, hm]
  · exact (natDegree_lt_iff_degree_lt hp).2 h

theorem degree_sum_lt (s : Finset ℕ) (c : ℕ → BF64) (m : ℕ)
    (h : ∀ x ∈ s, c x ≠ 0 → x < m ∧ x < 2 ^ 64) : (∑ x ∈ s, C (c x) * nov x).degree < m := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  have hj' : m ≤ j := by exact_mod_cast hj
  rw [finsetSum_coeff]
  refine sum_eq_zero fun x hx ↦ ?_
  by_cases h0 : c x = 0
  · simp [h0]
  · obtain ⟨h1, h2⟩ := h x hx h0
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [(nov_deg h2).2]; omega

/-- The novel polynomials are linearly independent. -/
theorem sum_nov_eq_zero : ∀ (n : ℕ) (c : ℕ → BF64), (∀ x < n, c x ≠ 0 → x < 2 ^ 64) →
    ∑ x ∈ range n, C (c x) * nov x = 0 → ∀ x < n, c x = 0
  | 0, _, _, _, x, hx => absurd hx (Nat.not_lt_zero _)
  | n + 1, c, hc, h, x, hx => by
    rw [sum_range_succ] at h
    have hlt := degree_sum_lt (range n) c n
      (fun y hy hy0 ↦ ⟨mem_range.1 hy, hc y (by simp at hy; omega) hy0⟩)
    have hn : c n = 0 := by
      by_contra h0
      have hco := congrArg (fun p ↦ p.coeff n) h
      simp only [coeff_add, coeff_C_mul, coeff_zero] at hco
      rw [coeff_eq_zero_of_degree_lt hlt, zero_add] at hco
      obtain ⟨hne, hd⟩ := nov_deg (hc n (by omega) h0)
      have h1 : (nov n).coeff (nov n).natDegree ≠ 0 := leadingCoeff_ne_zero.2 hne
      rw [hd] at h1
      exact h1 ((mul_eq_zero.1 hco).resolve_left h0)
    rw [hn, C_0, zero_mul, add_zero] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact sum_nov_eq_zero n c (fun y hy ↦ hc y (by omega)) h x hx
    · exact hn

theorem expand {P : BF64[X]} {m : ℕ} (hm : m ≤ 2 ^ 64) (hP : P.degree < m) :
    ∃ q : ℕ → BF64, (∀ x, q x ≠ 0 → x < m) ∧ P = ∑ x ∈ range m, C (q x) * nov x := by
  obtain ⟨q', hq'⟩ := Lvm.Nb.novel_expand (M := BF64) Lvm6.Subfield32.point_injOn m hm P hP
  refine ⟨fun x ↦ if h : x < m then q' ⟨x, h⟩ else 0, fun x hx ↦ ?_, ?_⟩
  · by_contra h; exact hx (dif_neg h)
  · rw [hq', ← Fin.sum_univ_eq_sum_range (fun x ↦ C (if h : x < m then q' ⟨x, h⟩ else 0) * nov x)]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [Lvm.Nb.novM]

theorem sum_extend {q : ℕ → BF64} {m n : ℕ} (hq : ∀ x, q x ≠ 0 → x < m) (hmn : m ≤ n) :
    ∑ x ∈ range m, C (q x) * nov x = ∑ x ∈ range n, C (q x) * nov x := by
  refine sum_subset (fun x hx ↦ mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hmn)) fun x _ hx ↦ ?_
  have : q x = 0 := by by_contra h; exact hx (mem_range.2 (hq x h))
  simp [this]

/-- A row of the second system, split into its quotient, remainder and right-hand-side parts. -/
theorem dot_split {Θ d2 dD nC : ℕ} (X : ℕ → BF64) (Dk : BF64[X]) (Y : ℕ → ℕ → BF64) (k : ℕ)
    (w : ℕ → BF64) :
    Gauss.dot (d2 + 1 + dD + nC) (A2f Θ d2 dD X Dk Y k) w =
      Dk.eval (X k) *
        (∑ j ∈ range (d2 + 1), C (if j + Dk.natDegree < Θ then w j else 0) * nov j).eval (X k) +
      (∑ i ∈ range dD, C (if i < Dk.natDegree then w (d2 + 1 + i) else 0) * nov i).eval (X k) +
      ∑ c ∈ range nC, Dk.eval (X k) * Y c k * w (d2 + 1 + dD + c) := by
  rw [Gauss.dot, sum_range_add _ (d2 + 1 + dD) nC, sum_range_add _ (d2 + 1) dD]
  simp only [eval_finsetSum, eval_mul, eval_C, mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun j hj ↦ ?_
    have : j ≤ d2 := by simp at hj; omega
    simp only [A2f, if_pos this]; split_ifs <;> ring
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < dD := by simpa using hi
    simp only [A2f, if_neg (show ¬ d2 + 1 + i ≤ d2 by omega),
      if_pos (show d2 + 1 + i < d2 + 1 + dD by omega), Nat.add_sub_cancel_left]
    split_ifs <;> ring
  · refine sum_congr rfl fun c _ ↦ ?_
    simp only [A2f, if_neg (show ¬ d2 + 1 + dD + c ≤ d2 by omega),
      if_neg (show ¬ d2 + 1 + dD + c < d2 + 1 + dD by omega), Nat.add_sub_cancel_left]

/-- The live columns of the second system (those not identically zero, below the right-hand sides). -/
def live (Θ d2 dD δ j : ℕ) : Prop :=
  (j ≤ d2 ∧ j + δ < Θ) ∨ (d2 < j ∧ j < d2 + 1 + dD ∧ j - (d2 + 1) < δ)

theorem zero_col {Θ d2 dD : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64} {q : ℕ}
    (hq : q < d2 + 1 + dD) (hnl : ¬ live Θ d2 dD Dk.natDegree q) (k : ℕ) :
    A2f Θ d2 dD X Dk Y k q = 0 := by
  simp only [live, not_or, not_and, not_lt] at hnl
  simp only [A2f]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **Injectivity on the live columns.** -/
theorem inj {Θ d2 dD nC : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64}
    (hX : Set.InjOn X ↑(range Θ)) (hm : Dk.Monic) (hδ : Dk.natDegree ≤ dD) (hΘ : dD < Θ)
    {w : ℕ → BF64} (hw : ∀ q, w q ≠ 0 → live Θ d2 dD Dk.natDegree q)
    (hk : ∀ k < Θ, Gauss.dot (d2 + 1 + dD + nC) (A2f Θ d2 dD X Dk Y k) w = 0) : ∀ q, w q = 0 := by
  have h64 := card_le hX
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' =
      ∑ j ∈ range (d2 + 1), C (if j + Dk.natDegree < Θ then w j else 0) * nov j := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' =
      ∑ i ∈ range dD, C (if i < Dk.natDegree then w (d2 + 1 + i) else 0) * nov i := ⟨_, rfl⟩
  have hQd : Q'.degree < (Θ - Dk.natDegree : ℕ) := by
    rw [hQ']
    refine degree_sum_lt _ _ _ fun j _ h ↦ ?_
    by_cases h1 : j + Dk.natDegree < Θ
    · omega
    · exact absurd (if_neg h1) h
  have hRd : R'.degree < Dk.natDegree := by
    rw [hR']
    refine degree_sum_lt _ _ _ fun i _ h ↦ ?_
    by_cases h1 : i < Dk.natDegree
    · omega
    · exact absurd (if_neg h1) h
  have hev : ∀ y ∈ (range Θ).image X, (Dk * Q' + R').eval y = 0 := by
    intro y hy
    obtain ⟨k, hk', rfl⟩ := mem_image.1 hy
    have := hk k (mem_range.1 hk')
    rw [dot_split, ← hQ', ← hR', sum_eq_zero (fun c _ ↦ by
      rw [show w (d2 + 1 + dD + c) = 0 by
        by_contra h; have := hw _ h; simp only [live] at this; omega, mul_zero]), add_zero] at this
    rw [eval_add, eval_mul]; exact this
  have hP : Dk * Q' + R' = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ hev ?_
    rw [card_image_of_injOn hX, card_range]
    have hQn := natDeg_lt (by omega) hQd
    have hRn := natDeg_lt (m := Θ) (by omega) (lt_of_lt_of_le hRd (by exact_mod_cast (show Dk.natDegree ≤ Θ by omega)))
    have h1 := natDegree_mul_le (p := Dk) (q := Q')
    have h2 := natDegree_add_le (Dk * Q') R'
    omega
  have hu := div_modByMonic_unique Q' R' hm ⟨(add_comm R' (Dk * Q')).trans hP,
    by rwa [degree_eq_natDegree hm.ne_zero]⟩
  rw [zero_divByMonic, zero_modByMonic] at hu
  have ha := sum_nov_eq_zero (d2 + 1) (fun j ↦ if j + Dk.natDegree < Θ then w j else 0)
    (fun x _ h ↦ by
      by_cases h1 : x + Dk.natDegree < Θ
      · omega
      · exact absurd (if_neg h1) h) (by rw [← hQ']; exact hu.1.symm)
  have hb := sum_nov_eq_zero dD (fun i ↦ if i < Dk.natDegree then w (d2 + 1 + i) else 0)
    (fun x _ h ↦ by
      by_cases h1 : x < Dk.natDegree
      · omega
      · exact absurd (if_neg h1) h) (by rw [← hR']; exact hu.2.symm)
  intro q
  by_contra hq0
  rcases hw q hq0 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have := ha q (by omega); simp only [if_pos h2] at this; exact hq0 this
  · have := hb (q - (d2 + 1)) (by omega)
    simp only [if_pos h3, show d2 + 1 + (q - (d2 + 1)) = q by omega] at this
    exact hq0 this

theorem gauss2_read {Θ d2 dD nC : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64}
    (hX : Set.InjOn X ↑(range Θ)) (hm : Dk.Monic) (hδ : Dk.natDegree ≤ dD) (hΘ : dD < Θ)
    {c : ℕ} (hc : c < nC) (hdeg : (pipeQ Θ X Dk (Y c)).natDegree ≤ d2) :
    pipeQ Θ X Dk (Y c) = ∑ x : Fin (d2 + 1),
      C (Gauss.kerVec (d2 + 1 + dD + nC) (Gauss.gauss (d2 + 1 + dD + nC) (A2f Θ d2 dD X Dk Y) Θ)
        (d2 + 1 + dD + c) x) * Lvm.Nb.novM (M := BF64) Lvm6.Subfield32.point x := by
  have h64 := card_le hX
  have hfN : d2 + 1 + dD + c < d2 + 1 + dD + nC := by omega
  have hIdeg : (Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * Y c k)).degree < Θ := by
    have := Lagrange.degree_interpolate_lt (fun k ↦ Dk.eval (X k) * Y c k) hX
    rwa [card_range] at this
  set I := Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * Y c k) with hI
  have hQdef : pipeQ Θ X Dk (Y c) = I /ₘ Dk := rfl
  have hQn : (I /ₘ Dk).natDegree < min (d2 + 1) (Θ - Dk.natDegree) := by
    have h1 := natDeg_lt (by omega) hIdeg
    have h2 := hdeg
    rw [hQdef] at h2
    rw [natDegree_divByMonic I hm] at h2 ⊢
    omega
  obtain ⟨q, hq0, hqQ⟩ := expand (P := I /ₘ Dk) (m := min (d2 + 1) (Θ - Dk.natDegree))
    (by omega) ((degree_le_natDegree).trans_lt (by exact_mod_cast hQn))
  have hRd : (I %ₘ Dk).degree < Dk.natDegree := by
    have := degree_modByMonic_lt I hm
    rwa [degree_eq_natDegree hm.ne_zero] at this
  obtain ⟨r, hr0, hrR⟩ := expand (P := I %ₘ Dk) (m := Dk.natDegree) (by omega) hRd
  have hdec := modByMonic_add_div I Dk
  -- the reference kernel vector
  set f := d2 + 1 + dD + c with hf
  set N := d2 + 1 + dD + nC with hN
  set A := A2f Θ d2 dD X Dk Y with hA
  set st := Gauss.gauss N A Θ with hst
  let vs : ℕ → BF64 := fun j ↦
    if j ≤ d2 then q j else if j < d2 + 1 + dD then r (j - (d2 + 1)) else if j = f then 1 else 0
  have hvs_f : vs f = 1 := by
    simp only [vs, if_neg (show ¬ f ≤ d2 by omega), if_neg (show ¬ f < d2 + 1 + dD by omega),
      ↓reduceIte]
  have hvs_supp : ∀ j, vs j ≠ 0 → live Θ d2 dD Dk.natDegree j ∨ j = f := by
    intro j hj
    simp only [vs] at hj
    split_ifs at hj with h1 h2 h3
    · have := hq0 j hj; left; left; omega
    · have := hr0 _ hj; left; right; omega
    · right; exact h3
    · exact absurd rfl hj
  have hvs_ker : ∀ k < Θ, Gauss.dot N (A k) vs = 0 := by
    intro k hk
    rw [hN, hA, dot_split]
    have e1 : ∑ j ∈ range (d2 + 1), C (if j + Dk.natDegree < Θ then vs j else 0) * nov j =
        I /ₘ Dk := by
      rw [hqQ, sum_extend hq0 (min_le_left _ _)]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ d2 := by simp at hj; omega
      simp only [vs, if_pos hj']
      split_ifs with h
      · rfl
      · rw [show q j = 0 by by_contra h0; have := hq0 j h0; omega]
    have e2 : ∑ i ∈ range dD, C (if i < Dk.natDegree then vs (d2 + 1 + i) else 0) * nov i =
        I %ₘ Dk := by
      rw [hrR, sum_extend hr0 hδ]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' : i < dD := by simpa using hi
      simp only [vs, if_neg (show ¬ d2 + 1 + i ≤ d2 by omega),
        if_pos (show d2 + 1 + i < d2 + 1 + dD by omega), Nat.add_sub_cancel_left]
      split_ifs with h
      · rfl
      · rw [show r i = 0 by by_contra h0; have := hr0 i h0; omega]
    have e3 : ∑ c' ∈ range nC, Dk.eval (X k) * Y c' k * vs (d2 + 1 + dD + c') =
        Dk.eval (X k) * Y c k := by
      rw [sum_eq_single c (fun c' _ hc' ↦ by
        simp only [vs, if_neg (show ¬ d2 + 1 + dD + c' ≤ d2 by omega),
          if_neg (show ¬ d2 + 1 + dD + c' < d2 + 1 + dD by omega),
          if_neg (show d2 + 1 + dD + c' ≠ f by omega), mul_zero])
        (fun h ↦ absurd (mem_range.2 hc) h), hvs_f, mul_one]
    rw [e1, e2, e3]
    have hnode : I.eval (X k) = Dk.eval (X k) * Y c k :=
      Lagrange.eval_interpolate_at_node _ hX (mem_range.2 hk)
    have hd := congrArg (fun p ↦ p.eval (X k)) hdec
    simp only [eval_add, eval_mul] at hd
    have h2 : Dk.eval (X k) * Y c k + Dk.eval (X k) * Y c k = 0 := CharTwo.add_self_eq_zero _
    linear_combination hd + hnode + h2
  -- every live column is a pivot
  have hpiv_live : ∀ j, live Θ d2 dD Dk.natDegree j → st.piv j = true := by
    intro j hj
    by_contra hjf
    have hjf' : st.piv j = false := by simpa using hjf
    have hjN : j < N := by simp only [live] at hj; omega
    have hK := Gauss.kerVec_ker hjN hjf'
    have hzero := inj (nC := nC) hX hm hδ hΘ (w := Gauss.kerVec N st j) (fun q hq ↦ by
      by_cases hqj : q = j
      · rw [hqj]; exact hj
      by_cases hjq : j < q
      · exact absurd (Gauss.kerVec_above (Gauss.ech_gauss N A Θ) hjq) hq
      by_contra hnl
      have hqlt : q < d2 + 1 + dD := by simp only [live] at hj; omega
      have hpq : st.piv q = false :=
        Gauss.piv_zero_col (by omega) fun i _ ↦ zero_col hqlt hnl i
      apply hq
      simp [Gauss.kerVec, hqj, hpq]) hK j
    simp [Gauss.kerVec] at hzero
  -- the right-hand side `f` is free
  have hvs_np : ∀ q < N, st.piv q = false → q ≠ f → vs q = 0 := by
    intro q _ hpq hqf
    by_contra h
    rcases hvs_supp q h with hl | hl
    · rw [hpiv_live q hl] at hpq; exact absurd hpq (by simp)
    · exact hqf hl
  have hf_free : st.piv f = false := by
    by_contra hpf
    have hpf' : st.piv f = true := by simpa using hpf
    have := Gauss.ker_piv_zero (c := vs) hvs_ker (fun q hq hpq ↦ hvs_np q hq hpq (by
      rintro rfl; rw [hpf'] at hpq; exact absurd hpq (by simp)))
      (Gauss.mem_pivs.2 ⟨hfN, hpf'⟩)
    rw [hvs_f] at this; exact one_ne_zero this
  -- the kernel vector of `f` is the reference vector
  have hker_f := Gauss.kerVec_ker hfN hf_free
  have hw_ker : ∀ i < Θ, Gauss.dot N (A i) (fun q ↦ Gauss.kerVec N st f q - vs q) = 0 := by
    intro i hi
    rw [Gauss.dot_sub, hker_f i hi, hvs_ker i hi, sub_zero]
  have hw_np : ∀ q < N, st.piv q = false → Gauss.kerVec N st f q - vs q = 0 := by
    intro q hq hpq
    by_cases hqf : q = f
    · rw [hqf, hvs_f]; simp [Gauss.kerVec]
    · rw [hvs_np q hq hpq hqf]; simp [Gauss.kerVec, hqf, hpq]
  have hw_all : ∀ q < N, Gauss.kerVec N st f q = vs q := by
    intro q hq
    rw [← sub_eq_zero]
    by_cases hpq : st.piv q = true
    · exact Gauss.ker_piv_zero (c := fun q ↦ Gauss.kerVec N st f q - vs q) hw_ker hw_np
        (Gauss.mem_pivs.2 ⟨hq, hpq⟩)
    · exact hw_np q hq (by simpa using hpq)
  rw [hQdef, hqQ, sum_extend hq0 (min_le_left _ _),
    ← Fin.sum_univ_eq_sum_range (fun x ↦ C (q x) * nov x)]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx : (x : ℕ) ≤ d2 := by omega
  rw [hw_all x (by omega)]
  simp [vs, if_pos hx, Lvm.Nb.novM]

end Lvm6.Whir.PQ.X13


end

-- ===== module GX9 =====
section

/-! CN-X13 (P13): the solver program `x2P` and its machine statement `SolveSpecK`.

Five phases, all loop counts constants:
1. `gaussIR` eliminates the `nr × (dD+1)` system at `mA` (`Gauss.gauss`);
2. `kerIR` writes the kernel vector of the first free column (the coefficients of `Dk = gaussD`) and `deg Dk`;
3. `buildIR` writes the `Θ × N2` matrix `A2f` (novel-basis columns scaled by `Dk(x_k)`, `x^j` columns for the
   multiples of `Dk`, right-hand sides `Dk(x_k)·y_c(x_k)`);
4. `gaussIR` eliminates it;
5. `outIR` writes, for each `c < nC`, the kernel vector of the right-hand column `c` on the first `d2 + 1`
   unknowns: the novel coefficients of `pipeQ` (`gauss2_read`). -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset Polynomial

/-! ## The scratch layout (from `sB`) -/

/-- Phase-1 elimination state. -/
def g1B (dD sB : ℕ) : ℕ := sB
/-- The denominator's coefficients. -/
def dBB (dD sB : ℕ) : ℕ := sB + (dD + 1) * (dD + 1) + 2 * (dD + 1)
/-- The second system. -/
def a2BB (dD sB : ℕ) : ℕ := dBB dD sB + (dD + 1)
/-- The interpolation table. -/
def tabBB (Θ dD N2 sB : ℕ) : ℕ := a2BB dD sB + N2 * Θ
/-- Phase-4 elimination state. -/
def g2B (Θ dD N2 sB : ℕ) : ℕ := tabBB Θ dD N2 sB + 512
/-- The end of the scratch. -/
def endB (Θ dD N2 sB : ℕ) : ℕ := g2B Θ dD N2 sB + N2 * N2 + 2 * N2

/-- **The solver** for the layout `lay`, `Θ` nodes, `nC` value coordinates, output degree `d2`, scratch at `sB`. -/
def x2P (lay : X2Lay) (Θ nC d2 sB : ℕ) : XIR :=
  .seq (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB))
    (.seq (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB))
    (.seq (buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB)
      (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
    (.seq (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
      (outIR (d2 + 1 + lay.dD + nC) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (d2 + 1 + lay.dD) d2 nC
        lay.L2.colB lay.L2.str))))

/-- **The layout conditions**: sizes, the scratch `[sB, end)` above `lo` below `2^34`, inputs at or above `regs`
and outside the scratch, the output columns (stride at least `d2 + 1`) above `lo` and outside the scratch. -/
structure LayOK (lay : X2Lay) (Θ nC d2 sB : ℕ) : Prop where
  hΘ : lay.dD < Θ
  hΘs : Θ ≤ 2 ^ 12
  hd2 : d2 < 2 ^ 9
  hdD : lay.dD < 2 ^ 9
  hnC : nC ≤ 2 ^ 6
  hnr : lay.nr < 2 ^ 20
  hlo : lay.lo ≤ sB
  hsB : 256 ≤ sB
  hend : endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ 2 ^ 34
  hmA : 256 ≤ lay.mA
  hmAe : lay.mA + (lay.dD + 1) * lay.nr ≤ 2 ^ 34
  hmAd : lay.mA + (lay.dD + 1) * lay.nr ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.mA
  hmX : 256 ≤ lay.mX
  hmXe : lay.mX + Θ ≤ 2 ^ 34
  hmXd : lay.mX + Θ ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.mX
  hmY : 256 ≤ lay.mY
  hmYe : lay.mY + Θ * nC ≤ 2 ^ 34
  hmYd : lay.mY + Θ * nC ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.mY
  hstr : d2 + 1 ≤ lay.L2.str
  hstr' : lay.L2.str < 2 ^ 34
  hcol : lay.lo ≤ lay.L2.colB
  hcol' : 256 ≤ lay.L2.colB
  hcole : lay.L2.colB + lay.L2.str * nC ≤ 2 ^ 34
  hcold : lay.L2.colB + lay.L2.str * nC ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.L2.colB

theorem kerVec_low {N : ℕ} {st : Gauss.GS BF64} {f x : ℕ} (hx : x < f) (hxN : x < N) :
    Gauss.kerVec N st f x = (if st.piv x then (1 : BF64) else 0) * st.T x f := by
  simp only [Gauss.kerVec, if_neg (Nat.ne_of_lt hx), hxN, true_and]
  cases st.piv x
  · simp
  · simp [CharTwo.neg_eq]

theorem hasOutF_x2P (lay : X2Lay) (Θ nC d2 sB : ℕ) : Lvm6.FD.hasOutF (x2P lay Θ nC d2 sB) = false := by
  simp only [x2P, Lvm6.FD.hasOutF, hasOutF_buildIR, Bool.false_or]
  all_goals rfl

/-- **P13's machine statement** for `x2P`. -/
theorem solveSpecK_x2P (lay : X2Lay) (Θ nC d2 sB : ℕ) (hL : LayOK lay Θ nC d2 sB) :
    SolveSpecK (x2P lay Θ nC d2 sB) lay Θ nC d2 := by
  intro I s A X Y hM hsz hA hX hY hinj hker hdeg
  obtain ⟨hΘ, hΘs, hd2, hdD, hnC, hnr, hlo, hsB, hend, hmA, hmAe, hmAd, hmX, hmXe, hmXd, hmY, hmYe, hmYd,
    hstr, hstr', hcol, hcol', hcole, hcold⟩ := hL
  simp only [endB, g2B, tabBB, a2BB, dBB] at hend hmAd hmXd hmYd hcold
  have hN1s : (lay.dD + 1) * (lay.dD + 1) ≤ 2 ^ 9 * 2 ^ 9 := Nat.mul_le_mul (by omega) (by omega)
  have hN2s : (d2 + 1 + lay.dD + nC) * (d2 + 1 + lay.dD + nC) ≤ 2 ^ 11 * 2 ^ 11 := Nat.mul_le_mul (by omega) (by omega)
  have hN2Θ : (d2 + 1 + lay.dD + nC) * Θ ≤ (d2 + 1 + lay.dD + nC) * (d2 + 1 + lay.dD + nC) + (d2 + 1 + lay.dD + nC) * Θ := by omega
  have ho : (semXIR I (x2P lay Θ nC d2 sB) s).o = s.o := Lvm6.FD.sem_oF I _ s (hasOutF_x2P ..)
  simp only [x2P, Lvm.X.semXIR_seq] at ho ⊢
  -- Phase 1
  obtain ⟨q1, q2, q3, -⟩ := gaussIR_sem I s hM (N := (lay.dD + 1)) (rows := lay.nr) (mA := lay.mA) (gB := g1B lay.dD sB)
    (A := A) hsz (by omega) hnr (by simp only [g1B]; omega) (by simp only [g1B]; omega) hmA hmAe
    (by simp only [g1B]; omega) (fun i hi j hj => hA i hi j (by omega))
  have z1 := size_sem I (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB)) s
  generalize semXIR I (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB)) s = s1 at ho q1 q2 q3 z1
  obtain ⟨j₀, hff, hj₀, -, -⟩ := Gauss.gauss_ker (lay.dD + 1) lay.nr A hker
  set st1 := Gauss.gauss (lay.dD + 1) A lay.nr
  -- Phase 2
  obtain ⟨k1, k2, k3, k4, -⟩ := kerIR_sem I s1 q3 (N := (lay.dD + 1)) (gB := g1B lay.dD sB) (dB := dBB lay.dD sB) (j₀ := j₀)
    (st := st1) (by omega) (by omega) (by simp only [g1B]; omega) (by simp only [g1B]; omega)
    (by simp only [dBB]; omega) (by simp only [dBB]; omega) (by simp only [dBB, g1B]; omega) q1 hff
  have z2 := size_sem I (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB)) s1
  generalize semXIR I (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB)) s1 = s2 at ho k1 k2 k3 k4 z2
  set Dk := gaussD (lay.dD + 1) lay.nr A with hDk
  have eDk : Dk = Gauss.polyOf (lay.dD + 1) (Gauss.kerVec (lay.dD + 1) st1 j₀) := by rw [hDk, gaussD, hff, Option.getD_some]
  obtain ⟨hmon, hdeg0⟩ := Gauss.kerPoly_monic (Gauss.ech_gauss (lay.dD + 1) A lay.nr) hj₀
  rw [← eDk] at hmon hdeg0
  have hs12 : ∀ x, 256 ≤ x → (x < sB ∨ dBB lay.dD sB + (lay.dD + 1) ≤ x) → rd s2.M x = rd s.M x := fun x hx hx' => by
    rw [k3 x hx (by simp only [dBB] at hx' ⊢; omega), q2 x hx (by simp only [g1B, dBB] at hx' ⊢; omega)]
  -- Phase 3
  obtain ⟨b1, b2, b3, -⟩ := buildIR_sem' I s2 k4 (by omega) (Θ := Θ) (d2 := d2) (dD := lay.dD) (nC := nC)
    (dB := dBB lay.dD sB) (mX := lay.mX) (mY := lay.mY) (a2B := a2BB lay.dD sB) (tabB := tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB)
    (X := X) (Dk := Dk) (Y := Y) hΘ hΘs hd2 hdD hnC (by simp only [regs, a2BB, dBB]; omega)
    (by simp only [a2BB, dBB]; omega) (by simp only [regs, tabBB, a2BB, dBB]; omega)
    (by simp only [tabBB, a2BB, dBB]; omega) (Or.inl (by simp only [tabBB]; omega))
    (fun x hx => by simp only [tabBB, a2BB, dBB] at hx ⊢; omega)
    (fun x hx => by simp only [regs, dBB] at hx ⊢; omega)
    (fun j hj => by
      rw [k1 j (by omega), eDk, Gauss.coeff_polyOf, if_pos (by omega)])
    (by omega) (by rw [k2, hdeg0])
    (fun k hk => by rw [rdK_eq (hs12 _ (by omega) (by simp only [dBB]; omega)), hX k hk])
    (fun c hc k hk => by
      have := col_le (str := Θ) hc
      rw [rdK_eq (hs12 _ (by omega) (by simp only [dBB]; omega)), hY c hc k hk])
  have z3 := size_sem I (buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB) (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s2
  generalize semXIR I (buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB) (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s2 = s3
    at ho b1 b2 b3 z3
  -- Phase 4
  obtain ⟨r1, r2, r3, -⟩ := gaussIR_sem I s3 b3 (N := (d2 + 1 + lay.dD + nC)) (rows := Θ) (mA := a2BB lay.dD sB)
    (gB := g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (A := A2f Θ d2 lay.dD X Dk Y) (by omega) (by omega) (by omega)
    (by simp only [g2B, tabBB, a2BB, dBB]; omega) (by simp only [g2B, tabBB, a2BB, dBB]; omega)
    (by simp only [a2BB, dBB]; omega) (by simp only [a2BB, dBB]; omega)
    (Or.inl (by simp only [g2B, tabBB]; omega)) b1
  have z4 := size_sem I (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s3
  generalize semXIR I (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s3 = s4 at ho r1 r2 r3 z4
  set st2 := Gauss.gauss (d2 + 1 + lay.dD + nC) (A2f Θ d2 lay.dD X Dk Y) Θ
  -- Phase 5
  obtain ⟨o1, o2, o3⟩ := outIR_sem I s4 r3 (N := (d2 + 1 + lay.dD + nC)) (gB := g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (f0 := d2 + 1 + lay.dD) (d2 := d2)
    (nC := nC) (colB := lay.L2.colB) (str := lay.L2.str) (st := st2) (by omega) (by omega)
    (by simp only [g2B, tabBB, a2BB, dBB]; omega) (by simp only [g2B, tabBB, a2BB, dBB]; omega)
    (by omega) (by omega) (by omega) hstr hstr' hcol' hcole
    (by simp only [g2B, tabBB, a2BB, dBB]; omega) r1
  refine ⟨fun c x ↦ Gauss.kerVec (d2 + 1 + lay.dD + nC) st2 (d2 + 1 + lay.dD + c) x, fun c hc => ?_, fun c hc x hx => ?_, o3, ?_,
    fun x hx hx' => ?_⟩
  · exact gauss2_read hinj hmon (by rw [hdeg0]; omega) hΘ hc (hdeg c hc)
  · rw [o1 c hc x hx]; exact (kerVec_low (by omega) (by omega)).symm
  · exact ho
  · simp only [regs] at hx
    rw [o2 x (by omega) (Or.inl (by omega)), r2 x (by omega) (Or.inl (by simp only [g2B, tabBB, a2BB, dBB]; omega)),
      b2 x (Or.inr (by omega)) (Or.inl (by simp only [a2BB, dBB]; omega))
        (Or.inl (by simp only [tabBB, a2BB, dBB]; omega)),
      hs12 x (by omega) (Or.inl (by omega))]

end Lvm6.Whir.PQ.X13

end

-- ===== module GX10 =====
section

/-! CN-X13 (P15): the fuel of `x2P` at the deployed sizes (`Θ = 512`, `nC = 32`, `d2 = 259`, `dD = 256`,
`nr ≤ 2^19`): `X2Fuel (x2P lay 512 32 259 sB) fillIRBC (LvB FDep)`.

`x2P`'s cost is `14,438,933,539 + nr · 5,991,819` (at most `3.16·10^12` for `nr ≤ 2^19`), below the
leader's level 2 (`cost ≥ 5.29·10^12`), and its size `47,492` is below the leader's level 2 (`62,577`); the other
four facts and the rest of the descent come from the leader's `descent_checked`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Lvm6.Subfield32.Static Lvm6.Whir Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters

theorem cost_seq0 (p q : XIR) : cost (.seq p q) 0 = cost p 0 + cost q 0 + 1 := rfl
theorem size_seq (p q : XIR) : sizeIR (.seq p q) = sizeIR p + sizeIR q + 1 := rfl

/-! ## The blocks' cost and size do not depend on the addresses -/

theorem cost_gaussIR (N rows mA gB : ℕ) (h : rows < 2 ^ 64) :
    cost (gaussIR N rows mA gB) 0 = cost (gaussIR N 0 0 0) 0 + rows * (cost (rowIR N N 0) 0 + 3) := by
  have e1 : cost (rowIR N N gB) 0 = cost (rowIR N N 0) 0 := rfl
  simp only [gaussIR, cost, toNat_toWord h, toNat_toWord (show 0 < 2 ^ 64 by decide), e1, List.length_cons,
    List.length_nil]
  ring

theorem size_gaussIR (N rows mA gB : ℕ) : sizeIR (gaussIR N rows mA gB) = sizeIR (gaussIR N 0 0 0) := rfl
theorem cost_kerIR (N gB dB : ℕ) : cost (kerIR N gB dB) 0 = cost (kerIR N 0 0) 0 := rfl
theorem size_kerIR (N gB dB : ℕ) : sizeIR (kerIR N gB dB) = sizeIR (kerIR N 0 0) := rfl
theorem cost_buildIR (Θ d2 dD nC dB mX mY a2B tabB : ℕ) :
    cost (buildIR Θ d2 dD nC dB mX mY a2B tabB) 0 = cost (buildIR Θ d2 dD nC 0 0 0 0 0) 0 := rfl
theorem size_buildIR (Θ d2 dD nC dB mX mY a2B tabB : ℕ) :
    sizeIR (buildIR Θ d2 dD nC dB mX mY a2B tabB) = sizeIR (buildIR Θ d2 dD nC 0 0 0 0 0) := rfl
theorem cost_outIR (N gB f0 d2 nC colB str : ℕ) :
    cost (outIR N gB f0 d2 nC colB str) 0 = cost (outIR N 0 f0 d2 nC 0 0) 0 := rfl
theorem size_outIR (N gB f0 d2 nC colB str : ℕ) :
    sizeIR (outIR N gB f0 d2 nC colB str) = sizeIR (outIR N 0 f0 d2 nC 0 0) := rfl

/-- The closed numbers (kernel evaluation of `x2P`'s blocks at the deployed sizes). -/
theorem x2P_numbers :
    cost (gaussIR 441 0 0 0) 0 = 8771521 ∧ cost (rowIR 441 441 0) 0 = 17583816 ∧ cost (kerIR 441 0 0) 0 = 20779 ∧
    cost (buildIR 696 259 440 32 0 0 0 0 0) 0 = 731516898 ∧ cost (gaussIR 732 0 0 0) 0 = 24145051 ∧
    cost (rowIR 732 732 0) 0 = 48357066 ∧
    cost (outIR 732 0 700 259 32 0 0) 0 = 258798 ∧
    sizeIR (gaussIR 441 0 0 0) = 1506 ∧ sizeIR (kerIR 441 0 0) = 103 ∧
    sizeIR (buildIR 696 259 440 32 0 0 0 0 0) = 44300 ∧ sizeIR (gaussIR 732 0 0 0) = 1506 ∧
    sizeIR (outIR 732 0 700 259 32 0 0) = 73 := by decide +kernel

/-- The leader's level 2 at its deployed layout: cost and size (kernel evaluation). -/
theorem levelX2_numbers :
    5295559266667 ≤ cost (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2)) 0 ∧
    62577 ≤ sizeIR (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2)) := by decide +kernel

theorem wellFormed_x2P (lay : X2Lay) (Θ nC d2 sB : ℕ) : wellFormed (x2P lay Θ nC d2 sB) = true := by
  have hb := (wellFormed_iff _).2 (wf_buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB)
    (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
  have sw : ∀ p q, wellFormed (.seq p q) = (wellFormed p && wellFormed q) := fun _ _ => rfl
  rw [x2P, sw, sw, sw, sw, hb, (wellFormed_iff _).2 (wf_gaussIR ..), (wellFormed_iff _).2 (wf_kerIR ..),
    (wellFormed_iff _).2 (wf_gaussIR ..), (wellFormed_iff _).2 (wf_outIR ..)]
  rfl

theorem fixed_x2P (lay : X2Lay) (Θ nC d2 sB : ℕ) : fixed (x2P lay Θ nC d2 sB) = true := by
  have hb := (fixed_iff _).2 (noLoopT_buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB)
    (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
  have sf : ∀ p q, fixed (.seq p q) = (fixed p && fixed q) := fun _ _ => rfl
  rw [x2P, sf, sf, sf, sf, hb]
  have e1 : fixed (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB)) = true := rfl
  have e2 : fixed (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB)) = true := rfl
  have e3 : fixed (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) =
    true := rfl
  have e4 : fixed (outIR (d2 + 1 + lay.dD + nC) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (d2 + 1 + lay.dD) d2 nC
    lay.L2.colB lay.L2.str) = true := rfl
  rw [e1, e2, e3, e4]; rfl

theorem cost_x2P (lay : X2Lay) (sB : ℕ) (hdD : lay.dD = 440) (hnr : lay.nr ≤ 512) :
    cost (x2P lay 696 32 259 sB) 0 ≤ 500000000000 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := x2P_numbers
  rw [x2P, hdD, cost_seq0, cost_seq0, cost_seq0, cost_seq0, cost_gaussIR 441 lay.nr _ _ (by omega), cost_kerIR,
    cost_buildIR, cost_gaussIR 732 696 _ _ (by norm_num), cost_outIR]
  norm_num only [n1, n2, n3, n4, n5, n6, n7]
  omega

theorem size_x2P (lay : X2Lay) (sB : ℕ) (hdD : lay.dD = 440) : sizeIR (x2P lay 696 32 259 sB) = 47492 := by
  obtain ⟨-, -, -, -, -, -, -, s1, s2, s3, s4, s5⟩ := x2P_numbers
  rw [x2P, hdD, size_seq, size_seq, size_seq, size_seq, size_gaussIR 441, size_kerIR, size_buildIR,
    size_gaussIR 732, size_outIR]
  norm_num only [s1, s2, s3, s4, s5]

/-- **P15**: the PQ descent with `x2P` at the deployed sizes meets the fuel bounds. -/
theorem x2Fuel_x2P (lay : X2Lay) (sB : ℕ) (hdD : lay.dD = 440) (hnr : lay.nr ≤ 512) :
    X2Fuel (x2P lay 696 32 259 sB) Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := Lvm6.Subfield32.descent_checked
  obtain ⟨l1, l2⟩ := levelX2_numbers
  have e : Lvm6.Subfield32.Desc.descBcC = .seq Lvm6.CompactB.fillIRBC
      (descPQ (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2))
        (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) Lvm6.XB.finXB) := rfl
  have sw : ∀ p q, wellFormed (.seq p q) = (wellFormed p && wellFormed q) := fun _ _ => rfl
  have sf : ∀ p q, fixed (.seq p q) = (fixed p && fixed q) := fun _ _ => rfl
  have sh : ∀ p q, Lvm6.FD.hasOutF (.seq p q) = (Lvm6.FD.hasOutF p || Lvm6.FD.hasOutF q) := fun _ _ => rfl
  have sc : ∀ p q, cost (.seq p q) 0 = cost p 0 + cost q 0 + 1 := fun _ _ => rfl
  have ss : ∀ p q, sizeIR (.seq p q) = sizeIR p + sizeIR q + 1 := fun _ _ => rfl
  rw [e] at d1 d2 d3 d4 d5
  simp only [descPQ, sw, sf, sh, sc, ss, Bool.and_eq_true, Bool.or_eq_false_iff] at d1 d2 d3 d4 d5
  unfold X2Fuel
  simp only [descPQ, sw, sf, sh, sc, ss, Bool.and_eq_true, Bool.or_eq_false_iff]
  have hc := cost_x2P lay sB hdD hnr
  have hs := size_x2P lay sB hdD
  refine ⟨⟨d1.1, wellFormed_x2P .., d1.2.2⟩, ⟨d2.1, fixed_x2P .., d2.2.2⟩, ⟨d3.1, hasOutF_x2P .., d3.2.2⟩,
    by omega, by omega⟩

/-- **P13**: `x2P` is a machine step at `In2PQ` (named array with `post = id`, `dc + r₀ ≤ d2`), for every layout
meeting `LayOK`. -/
theorem x2StepF_x2P {WI : WtIface E2} {n ℓ ks : ℕ} (I : Array RecursionFast.Word) (lay : X2Lay) (d2 nO sB : ℕ)
    (V : FinPQ WI n ℓ ks) (hpost : V.N.post = id) (hd : V.N.dc + V.N.r₀ ≤ d2)
    (hL : LayOK lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2 sB) :
    X2StepF I (x2P lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2 sB) lay.L2 d2 nO lay.lo V (In2PQ V lay) :=
  x2StepF_of_solveK I _ lay d2 nO V hpost hd (solveSpecK_x2P lay _ _ d2 sB hL)

/-- A layout at the deployed sizes: `L2` the leader's level-2 layout, `lo = bDep`, inputs below `lo`, scratch at
`8.3·10^9` (above `L2`'s columns, which end at `8,234,217,728`). -/
def layEx (nr : ℕ) : X2Lay :=
  ⟨1600000000, nr, 440, 2000000000, 3000000000, Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2, Lvm6.XGB.bDep⟩

/-- Positive control: `LayOK` holds at the deployed sizes (`Θ = 512`, `nC = 32`, `d2 = 259`, `nr = 2^19`), so
`solveSpecK_x2P` and `x2StepF_x2P` are not vacuous there. -/
theorem layOK_layEx : LayOK (layEx 512) 696 32 259 8300000000 := by
  constructor <;> decide +kernel

/-- Negative control: `LayOK` fails when the scratch starts below `lo`. -/
theorem not_layOK_low : ¬ LayOK (layEx 512) 696 32 259 1000 := fun h => by
  have := h.hlo; revert this; decide +kernel

end Lvm6.Whir.PQ.X13


end

-- ===== module ProofsB =====
section

/-!
# CN-PRV-B: proofs of the H-PQ2 obligations P3, P4, P11, P12

Each theorem states exactly the interface's `Prop` (`Lvm6.Whir.PQ`, `PQInterface.lean`):

* P3 `cardQryBadPQ : CardQryBadPQ F` (the leader's `card_qryBad2_le` for one tuple, no OOD);
* P4 `cardTBadPQ : CardTBadPQ F` (`card_tbad2_le` for one tuple);
* P11 `midStepPQ : MidStepPQ …` (the leader's `mid_step` at level 1);
* P12 `finSemRead : FinSemRead V`.
-/

namespace Lvm6.Whir.PQ

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal

section Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Trans

variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-- The glued claim's discrepancy coefficients (degree `t` in `λ`): `W(φU) − σ`, then the query discrepancies. -/
noncomputable def coefQ0 (W : Tup F 0 →ₗ[F] F) (σ : F) (ps : Fin L.t → Fin n) (c : Fin L.t → F)
    (U : Tup F m') : Fin (L.t + 1) → F :=
  Fin.cons (W (L.φ U) - σ) fun k ↦ evx L.dom (ps k) (L.φ U) - c k

/-- The glued claim's discrepancy is the polynomial `Σ_j coefQ0_j λ^j`. -/
theorem glued0_sub (W : Tup F 0 →ₗ[F] F) (σ lam : F) (ps : Fin L.t → Fin n) (c : Fin L.t → F)
    (U : Tup F m') :
    glued0 L W lam ps U - gluedC0 σ lam c =
      ∑ j : Fin (L.t + 1), coefQ0 L W σ ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ]
  simp only [glued0, gluedC0, coefQ0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, mul_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring

/-- A nonzero discrepancy has at most `t` roots `λ`, so at most `t + 2`. -/
theorem card_glued0_root_le (W : Tup F 0 →ₗ[F] F) (σ : F) (ps : Fin L.t → Fin n) (c : Fin L.t → F)
    (U : Tup F m') (hc : coefQ0 L W σ ps c U ≠ 0) :
    (univ.filter fun lam ↦ glued0 L W lam ps U = gluedC0 σ lam c).card ≤ L.t + 2 := by
  have e : (univ.filter fun lam ↦ glued0 L W lam ps U = gluedC0 σ lam c) =
      univ.filter fun lam ↦ ∑ j : Fin (L.t + 1), coefQ0 L W σ ps c U j * lam ^ (j : ℕ) = 0 := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← glued0_sub, sub_eq_zero]
  rw [e]
  refine (LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le _ (Function.ne_iff.mp hc)).trans ?_
  omega

/-- A zero discrepancy puts every position in the candidate's agreement set with `f`. -/
theorem pos_mem_agree_of_coef (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F)
    (U : Tup F m') (v : Fin (L.kq + 1) → F)
    (hc : coefQ0 L W σ (L.pos v) (qVals L f hi (L.pos v)) U = 0) (k : Fin L.t) :
    L.pos v k ∈ agree L.dom (L.cand hi U) f := by
  have := congrFun hc k.succ
  simp only [coefQ0, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
    LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [mem_agree0]
  simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, this]
  ring

omit [Field F] [DecidableEq F] in
/-- The split count over `(positions' challenges, λ)`: per challenge, at most `X` bad `λ` unless `P v`. -/
theorem card_snoc_le {k : ℕ} (B : (Fin (k + 1) → F) → F → Prop) (P : (Fin (k + 1) → F) → Prop)
    [∀ v, DecidablePred (B v)] [DecidablePred P]
    {_ : DecidablePred fun u : Fin (k + 2) → F ↦ B (Fin.init u) (u (Fin.last _))}
    (X : ℕ) (hB : ∀ v, ¬ P v → (univ.filter fun lam ↦ B v lam).card ≤ X) :
    ((univ.filter fun u : Fin (k + 2) → F ↦ B (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (k + 1) * (X : ℝ≥0∞) +
        Fintype.card F * ((univ.filter P).card : ℝ≥0∞) := by
  have hsplit : (univ.filter fun u : Fin (k + 2) → F ↦ B (Fin.init u) (u (Fin.last _))).card =
      ∑ v : Fin (k + 1) → F, (univ.filter fun lam ↦ B v lam).card := by
    rw [Finset.card_filter, ← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last]
  have hlam : ∀ v, ((univ.filter fun lam ↦ B v lam).card : ℝ≥0∞) ≤
      (X : ℝ≥0∞) + (if P v then (Fintype.card F : ℝ≥0∞) else 0) := by
    intro v
    by_cases hp : P v
    · simp only [hp, ↓reduceIte]
      refine le_add_left ?_
      exact_mod_cast (Finset.card_le_univ _)
    · simp only [hp, ↓reduceIte, add_zero]
      exact_mod_cast hB v hp
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin (k + 1) → F, ((univ.filter fun lam ↦ B v lam).card : ℝ≥0∞)
      ≤ ∑ v : Fin (k + 1) → F, ((X : ℝ≥0∞) + (if P v then (Fintype.card F : ℝ≥0∞) else 0)) :=
        Finset.sum_le_sum fun v _ ↦ hlam v
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm (Fintype.card F : ℝ≥0∞)]
        push_cast
        ring

end Trans

open Classical in
/-- **P3**: `CardQryBadPQ`. -/
theorem cardQryBadPQ : CardQryBadPQ F := by
  intro n n' m' L f W hWH σ A hi U hU hv
  set co := fun v : Fin (L.kq + 1) → F ↦ coefQ0 L W σ (L.pos v) (qVals L f hi (L.pos v)) U
  refine (card_snoc_le (fun v lam ↦ QBadPQ L f W σ hi U v lam) (fun v ↦ co v = 0) (L.t + 2) ?_).trans ?_
  · intro v hv
    refine le_trans (Finset.card_le_card ?_) (card_glued0_root_le L W σ _ _ U hv)
    intro lam hl
    simp only [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2⟩
  gcongr
  by_cases h0 : W (L.φ U) = σ
  · set S := agree L.dom (L.cand hi U) f
    have hS : S.card ≤ A - 1 := by
      by_contra hlt
      have hA : A ≤ S.card := by omega
      refine hv (L.cand hi U) (L.cand_deg U hi hU) hA trivial ?_
      simp only [TailIface.cand, map_add, hWH, add_zero, h0]
    calc _ ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun v hv' ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
          exact pos_mem_agree_of_coef L f W σ hi U v hv'
      _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
      _ ≤ _ := by gcongr
  · rw [Finset.filter_false_of_mem fun v _ hc ↦ h0 (by simpa [co, coefQ0, sub_eq_zero] using congrFun hc 0)]
    simp

open Classical in
/-- **P4**: `CardTBadPQ`. -/
theorem cardTBadPQ : CardTBadPQ F := by
  intro n n' m' L f W σ A hi U
  set co := fun v : Fin (L.kq + 1) → F ↦ coefQ0 L W σ (L.pos v) (qVals L f hi (L.pos v)) U
  set S := agree L.dom (L.cand hi U) f
  refine (card_snoc_le (fun v lam ↦ ¬ TailBackPQ L f W σ A hi U (L.pos v) lam
    (∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) * qVals L f hi (L.pos v) k)) (fun v ↦ co v = 0 ∧ S.card < A)
    (L.t + 2) ?_).trans ?_
  · intro v hv
    by_cases hc : co v = 0
    · have hA : A ≤ S.card := by
        by_contra h
        exact hv ⟨hc, by omega⟩
      have hW : W (L.φ U) = σ := by
        simpa [co, coefQ0, sub_eq_zero] using congrFun hc 0
      rw [Finset.filter_false_of_mem fun lam _ hb ↦ hb fun _ ↦ ⟨hW, hA⟩]
      simp
    · refine le_trans (Finset.card_le_card ?_) (card_glued0_root_le L W σ (L.pos v) (qVals L f hi (L.pos v)) U hc)
      intro lam hl
      simp only [TailBackPQ, Finset.mem_filter, Finset.mem_univ, true_and, not_imp] at hl ⊢
      exact hl.1
  gcongr
  by_cases hS : S.card < A
  · calc _ ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun v hv' ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
          exact pos_mem_agree_of_coef L f W σ hi U v hv'.1
      _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
      _ ≤ _ := by gcongr; omega
  · rw [Finset.filter_false_of_mem fun v _ h ↦ hS h.2]
    simp

end Generic

section Ext

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Params17BS

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

/-- **P11**: `MidStepPQ` (the leader's `mid_step` with the named reading for the list member). -/
theorem midStepPQ (I : Array RecursionFast.Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' ks : ℕ}
    (nO lo : ℕ) (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (a : ℕ) :
    MidStepPQ (εmax := εmax) I i L s nO lo M V a := by
  intro hok hdom hd1 w σ cs hw rs o hG htf D P hnm hUw hM
  obtain ⟨-, htb⟩ := htf
  rw [hok.den_wGlue w hw rs o] at hUw
  have hU : DegLE M.L.d' (V.N.rd D P) := fun r ↦
    (V.N.rd_deg D P (V.N.nm_bd _ _ _ D P hnm).2 r).trans hok.hd'
  obtain ⟨hq0, hA⟩ := htb D P hnm hUw
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi (V.N.rd D P)) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg _ o.hi hU) hA hWc

/-- **P12**: `FinSemRead`. -/
theorem finSemRead {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) : FinSemRead V := by
  intro w σ s v cs l hw hF
  obtain ⟨b, l₁, l₂, -, -, -, hsound, γv, rv, l₃, l₄, l₅, -, -, -, hgood, hΘ⟩ := hF
  refine ⟨b, γv, rv, hΘ, fun S hS hc ↦ ?_⟩
  obtain ⟨D, P, hnm, -, hcl, hk, hmul⟩ := hgood rv S hS hc
  exact ⟨D, P, hnm, (V.N.nm_bd _ _ _ D P hnm).1, hsound hw D P hnm hcl, hk, hmul⟩

end Ext

end Lvm6.Whir.PQ


end

-- ===== module ProofsF =====
section

/-!
# CN-PF: proofs of the H-PQ2 obligations P7, P8

Each theorem states exactly the interface's `Prop` (`Lvm6.Whir.PQ`, `PQInterface.lean`):

* P7 `finASpecPQ : FinASpecPQ εmax V` (the named last level's doom spec);
* P8 `finASpecUPQ : FinASpecUPQ εmax V` (its unconditional twin).

Both run the leader's `finQryASpecθ_core` on a final-level interface `fvPQ V hok R` whose final polynomial is the
response `R` and whose word is the projected quotient word, so the leader's agreement `agree` is the interface's
`agreeSet` (`agree_fvPQ`).
-/

namespace Lvm6.Whir.PQ

open Lvm6.Params17BS
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal

section P78

variable {WI : WtIface E2} {εmax : ℝ≥0∞} {h ℓ ks : ℕ}

/-- Proof helper: the leader's final-level interface carrying the named level's domain and query positions, with
the constant final polynomial `R` (the response). -/
noncomputable def fvPQ (V : FinPQ WI (2 ^ h) ℓ ks) (hok : FinOKPQ εmax V) (R : E2[X]) :
    FinIface E2 (2 ^ h) where
  dom := V.N.dom
  d := R.natDegree
  nf := 0
  fpoly := fun _ _ ↦ R
  fdeg := fun _ _ ↦ le_rfl
  kq := V.kq
  t := V.t
  pos := V.pos
  card_pos S := by
    classical
    rw [hok.hpos_eq]
    convert card_posE2 hok.hc hok.hch hok.ht S using 2

/-- Proof helper: the leader's agreement of a scalar polynomial with a one-lane word is `agreeSet`. -/
theorem agree_eq_agreeSet {n : ℕ} (dom : Fin n ↪ E2) (R : E2[X]) (q : Fin n → E2) :
    agree dom (fun _ : Fin 0 → Bool ↦ R) (fun _ ↦ q) = agreeSet dom R q := by
  ext x
  rw [mem_agree0]
  simp [agreeSet]

/-- Proof helper: an agreement set of at least `Θ` columns contains a `Θ`-subset, so a good projection names a
fraction meeting the final claim. -/
theorem gammaGood_name {n m : ℕ} {β : Type} (N : NamedIface E2 n m ks β) (g : Wd E2 n m) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : β) (γ : Fin (N.kg + 1) → E2) (rv : List E2) (hG : GammaGood N g s v b γ)
    (hΘ : N.Θ ≤ (agreeSet N.dom (N.Resp rv) (N.qw g s v b γ)).card) :
    ∃ D P, N.nm g s v = some (D, P) ∧ N.ClF b D P := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hΘ
  obtain ⟨D, P, hnm, -, hcl, -⟩ := hG rv S hS hcard
  exact ⟨D, P, hnm, hcl⟩


open Classical in
/-- Proof helper: the terminal's query stage, on the leader's `finQryASpecθ_core`. From the commitment invariant,
on acceptance the response agrees with the projected quotient word on at least `Θ` columns. -/
noncomputable def termQry (V : FinPQ WI (2 ^ h) ℓ ks) (hok : FinOKPQ εmax V) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : V.β) (γ : Fin (V.N.kg + 1) → E2) (rv : List E2) (Pre : List Ev → Prop)
    (hpre : ∀ h₀, Pre h₀ → (commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc))
    (Post : Bool → List Ev → Prop)
    (hPost : ∀ h₀ l, Pre h₀ → commits l = [] →
      V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (commits h₀)) s v b γ)).card →
      Post true (h₀ ++ l)) :
    ASpecFam (chalE2T.grpT V.Tq V.kq >>= fun qv ↦
      queryOpenings V.i (List.ofFn fun k ↦ (V.pos (gv qv) k : ℕ)) >>= fun rows ↦
      if ∀ k, V.pv s v b γ (V.pos (gv qv)) rows k = (V.N.Resp rv).eval (V.N.dom (V.pos (gv qv) k)) then
        pure true
      else VerifierProgram.fail) Pre Post εmax :=
  finQryASpecθ_core (fvPQ V hok (V.N.Resp rv)) V.i V.Tq (mchgDrawC V.i) hok.hTq hok.hc hok.hch hok.ht rfl
    hok.hpos_eq (V.pv s v b γ) (fun _ ↦ V.N.Resp rv) (fun cs _ ↦ V.N.qw (V.word cs) s v b γ) V.N.Θ hok.hA
    (pure true) ⟨true, rfl⟩ Pre
    (fun h₀ hp ↦ by
      obtain ⟨hl, wd0, Wc, hc0⟩ := hpre h₀ hp
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ hok.hcom (commits h₀) wd0 Wc hl hc0 s v b γ ps rows r hr heq⟩)
    Post
    (fun h₀ b' l hp hret hcm hag ↦ by
      cases hret
      exact hPost h₀ l hp hcm (by rwa [← agree_eq_agreeSet]))
    εmax hok.heqT hok.hX hok.hM1

open Classical in
/-- Proof helper: the projection group's escape from a good sample (`SmpGood` at an admissible final claim). -/
theorem grpTE_gamma_le (V : FinPQ WI (2 ^ h) ℓ ks) (g : Wd E2 (2 ^ h) (0 + ℓ)) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : V.β) (hs : SmpGood V.N g s) (hb : V.N.adm b) (Q : Prop) (hQ : Q) :
    grpTE E2 V.Tγ V.N.kg (fun u ↦ ¬ (Q ∧ GammaGood V.N g s v b u)) ≤ eSmpT E2 V.Tγ V.N.kg V.N.Nγ := by
  refine le_trans (grpTE_mono E2 (Q := fun u ↦ ¬ GammaGood V.N g s v b u) fun u hu hg ↦ hu ⟨hQ, hg⟩) ?_
  rw [grpTE_eq]
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right (hs v b hb) _)

variable (εmax) in
/-- **P7, N3's doom spec**: from a good sample and a doomed named fraction, the named last level rejects. -/
theorem finASpecPQ (V : FinPQ WI (2 ^ h) ℓ ks) : FinASpecPQ εmax V := by
  intro hok w σ s v hw
  obtain ⟨Sin⟩ := hok.hinner w σ s v hw
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  refine ⟨Sin.bind' fun b ↦ ?_⟩
  let Inv : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧
    (∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)) ∧ SmpGood V.N (V.word cs) s ∧ V.N.adm b ∧
    ∀ D P, V.N.nm (V.word cs) s v = some (D, P) → ¬ V.N.ClF b D P
  unfold termPQ
  refine (ASpecFam.ofNoQuery (noQuery_grp6T V.Tγ V.N.kg) (reach_noGrind_zero (noGrind_grp6T V.Tγ V.N.kg))
    ((chalE2T.grpSpecT V.Tγ V.N.kg hok.hTγ Inv (fun u cs ↦ Inv cs ∧ GammaGood V.N (V.word cs) s v b u)
      (eSmpT E2 V.Tγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦
        grpTE_gamma_le V (V.word cs) s v b hI.2.2.1 hI.2.2.2.1 _ hI).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) hok.heγT le_rfl le_rfl)).bind' fun γv ↦ ?_
  let Inv' : List (ℕ × ℕ × Word) → Prop := fun cs ↦ Inv cs ∧ GammaGood V.N (V.word cs) s v b (gv γv)
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.nr) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.nr))
    ((readFsSpec chalE2 (Inv := Inv') (T := 0) h0 h0 V.N.nr).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun rv ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec Inv' εmax 0)).bind' fun _ ↦ ?_
  exact termQry V hok s v b (gv γv) rv (fun h₀ ↦ Inv' (commits h₀)) (fun _ hp ↦ ⟨hp.1.1, hp.1.2.1⟩)
    (fun b' _ ↦ b' = false) (fun h₀ _ hp _ hag ↦ by
      obtain ⟨D, P, hnm, hcl⟩ := gammaGood_name V.N _ s v b (gv γv) rv hp.2 hag
      exact absurd hcl (hp.1.2.2.2.2 D P hnm))

variable (εmax) in
/-- **P8, N3's unconditional spec**: on acceptance, the run splits into the inner protocol, a good projection and
a response agreeing with the projected quotient word on at least `Θ` columns (`FinSemPQ`). -/
theorem finASpecUPQ (V : FinPQ WI (2 ^ h) ℓ ks) : FinASpecUPQ εmax V := by
  intro hok w σ s v Nl
  obtain ⟨Sin⟩ := hok.hinnerU w σ s v Nl
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  let Sm : List Ev → Prop := fun h₀ ↦ V.i + 1 ≤ (commits h₀).length ∧
    SmpGood V.N (V.word ((commits h₀).take (V.i + 1))) s
  have hSm : ∀ h₀ l, Sm h₀ → Sm (h₀ ++ l) := fun h₀ l hj ↦
    ⟨le_commits_append hj.1 l, by simp only [take_commits_append hj.1 l]; exact hj.2⟩
  refine ⟨(((Sin.runRec Nl).frameAll Sm hSm).mono (fun h₀ hp ↦ ⟨⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.1⟩,
    le_of_eq hp.1.symm, by rw [List.take_of_length_le (le_of_eq hp.1)]; exact hp.2.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun b ↦ ASpecFam.atLen fun N₁ ↦ ?_⟩
  let J1 : List Ev → Prop := fun h₀ ↦ Sm h₀ ∧ RunAt (V.inner w σ s v) Nl N₁ b h₀ ∧ V.N.adm b ∧
    (V.WOK w → ∀ D P, V.N.nm (V.word ((commits h₀).take (V.i + 1))) s v = some (D, P) → V.N.ClF b D P →
      WI.den w (V.N.rd D P) = σ)
  have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦
    ⟨hSm h₀ l hj.1, hj.2.1.append l, hj.2.2.1, by simp only [take_commits_append hj.1.1 l]; exact hj.2.2.2⟩
  let Inv1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧
    (∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)) ∧ SmpGood V.N (V.word cs) s ∧ V.N.adm b
  unfold termPQ
  refine ((((ASpecFam.ofNoQuery (noQuery_grp6T V.Tγ V.N.kg) (reach_noGrind_zero (noGrind_grp6T V.Tγ V.N.kg))
    ((chalE2T.grpSpecT V.Tγ V.N.kg hok.hTγ Inv1 (fun u cs ↦ Inv1 cs ∧ GammaGood V.N (V.word cs) s v b u)
      (eSmpT E2 V.Tγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦
        grpTE_gamma_le V (V.word cs) s v b hI.2.2.1 hI.2.2.2 _ hI).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) hok.heγT le_rfl le_rfl)).runRec N₁).frameAll J1 hJ1).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨⟨hl, hc, -, hadm, hsnd⟩, hrun⟩, hsm⟩, hN⟩ := hp
      have ht : (commits h₀).take (V.i + 1) = commits h₀ := List.take_of_length_le (le_of_eq hl)
      refine ⟨⟨⟨hl, hc, ?_, hadm⟩, hN⟩, hsm, hN ▸ hrun, hadm, ?_⟩
      · have := hsm.2; rwa [ht] at this
      · rw [ht]; exact hsnd)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun γv ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2 : List Ev → Prop := fun h₀ ↦ J1 h₀ ∧ RunAt (chalE2T.grpT V.Tγ V.N.kg) N₁ N₂ γv h₀ ∧
    GammaGood V.N (V.word ((commits h₀).take (V.i + 1))) s v b (gv γv)
  have hJ2 : ∀ h₀ l, J2 h₀ → J2 (h₀ ++ l) := fun h₀ l hj ↦
    ⟨hJ1 h₀ l hj.1, hj.2.1.append l, by simp only [take_commits_append hj.1.1.1 l]; exact hj.2.2⟩
  let Inv2 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧
    ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)
  refine ((((ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.nr) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.nr))
    ((readFsSpec chalE2 (Inv := Inv2) (T := 0) h0 h0 V.N.nr).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl (by split_ifs <;> simp) le_rfl)).runRec N₂).frameAll J2 hJ2).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨⟨hI, hgg⟩, hrun⟩, hj1⟩, hN⟩ := hp
      have ht : (commits h₀).take (V.i + 1) = commits h₀ := List.take_of_length_le (le_of_eq hI.1)
      exact ⟨⟨⟨hI.1, hI.2.1⟩, hN⟩, hj1, hN ▸ hrun, by rw [ht]; exact hgg⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun rv ↦ ASpecFam.atLen fun N₃ ↦ ?_
  let J3 : List Ev → Prop := fun h₀ ↦ J2 h₀ ∧ RunAt (readFs chalE2 V.N.nr) N₂ N₃ rv h₀
  have hJ3 : ∀ h₀ l, J3 h₀ → J3 (h₀ ++ l) := fun h₀ l hj ↦ ⟨hJ2 h₀ l hj.1, hj.2.append l⟩
  let PostR : Bool → List Ev → Prop := fun b' h₀ ↦ b' = true →
    V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv)
      (V.N.qw (V.word ((commits h₀).take (V.i + 1))) s v b (gv γv))).card
  have Rem := (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec Inv2 εmax 0)).bind' fun _ ↦
      termQry V hok s v b (gv γv) rv (fun h₀ ↦ Inv2 (commits h₀)) (fun _ hp ↦ hp) PostR
        (fun h₀ l hp hcm hag _ ↦ by
          simp only [VerifierProgram.commits_app, hcm, List.append_nil, List.take_of_length_le (le_of_eq hp.1)]
          exact hag)
  refine (Rem.frameAll J3 hJ3).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨hI, hrun⟩, hj2⟩, hN⟩ := hp
      exact ⟨hI, hj2, hN ▸ hrun⟩)
    (fun b' h₀ hp hbt ↦ ?_) le_rfl
  obtain ⟨hag, ⟨⟨⟨-, hr1, hadm, hsnd⟩, hr2, hgg⟩, hr3⟩⟩ := hp
  obtain ⟨e1, a1⟩ := split_runs hr1
  obtain ⟨e2, a2⟩ := split_runs hr2
  obtain ⟨e3, a3⟩ := split_runs hr3
  exact ⟨b, _, _, e1, a1, hadm, hsnd, γv, rv, _, _, _, by rw [← e3]; exact e2, a2, a3, hgg, hag hbt⟩

end P78

end Lvm6.Whir.PQ

end

-- ===== module ProofsT =====
section

/-!
# CN-PT: proofs of the H-PQ2 obligations P5, P6, P9, P10

Against `PQInterface.lean` (namespace `Lvm6.Whir.PQ`, olean of 02:05, with `SmpCount V.N →` in the tail specs).
Each theorem states the interface's `Prop` verbatim:

* P5 `tailASpecPQ : TailASpecPQ εmax M V a`, P6 `tailASpecUPQ : TailASpecUPQ εmax M V a`, on the list-free query
  core `PT.tailQryCore0` (the leader's `tailQryASpecθ_core` with the OOD terms removed and the list replaced by the
  named reading, at most one tuple);
* P9 `composeLast2 : ComposeLast2 εmax M V`, `composeLast2U : ComposeLast2U εmax M V`, and the ladder's mid case
  `ladASpecPQ_mid`, `ladASpecUPQ_mid` (`ladASpecS`'s / `ladASpecUS`'s, with `ladPQP`); corollaries
  `ladASpecPQ_mid_last2`, `ladASpecUPQ_mid_last2` for the deployed shape `.mid M0 (.last2 M1 V2)`, from N3's
  `FinASpecPQ` / `FinASpecUPQ` alone;
* P10 `composeDoom : ComposeDoom lad`, `composeGood : ComposeGood lad`.

Helpers live in `Lvm6.Whir.PQ.PT`; `coefQ0`/`glued0_sub` are copies of CN-PRV-B's.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ

namespace PT

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal

section Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ} (L : TailIface F n n' m')

/-- The glued claim's discrepancy coefficients (degree `t` in `λ`): `W(φU) − σ`, then the query discrepancies
(copy of CN-PRV-B's `coefQ0`). -/
noncomputable def coefQ0 (W : Tup F 0 →ₗ[F] F) (σ : F) (ps : Fin L.t → Fin n) (c : Fin L.t → F)
    (U : Tup F m') : Fin (L.t + 1) → F :=
  Fin.cons (W (L.φ U) - σ) fun k ↦ evx L.dom (ps k) (L.φ U) - c k

/-- The glued claim's discrepancy is the polynomial `Σ_j coefQ0_j λ^j` (copy of CN-PRV-B's). -/
theorem glued0_sub (W : Tup F 0 →ₗ[F] F) (σ lam : F) (ps : Fin L.t → Fin n) (c : Fin L.t → F)
    (U : Tup F m') :
    glued0 L W lam ps U - gluedC0 σ lam c =
      ∑ j : Fin (L.t + 1), coefQ0 L W σ ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ]
  simp only [glued0, gluedC0, coefQ0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, mul_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring

end Generic

noncomputable section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset Lvm.E2V Lvm6
  Lvm6.Params17BS
open scoped ENNReal NNReal

open Classical in
/-- **The list-free tail query core** (the leader's `tailQryASpecθ_core` with the OOD terms removed and the list
`tupleList` replaced by any family `Us` of at most `Lst` tuples, fixed before the positions). -/
noncomputable def tailQryCore0 {h n' m' : ℕ} (L : TailIface E2 (2 ^ h) n' m')
    (i TQ c : ℕ) (hTQ : TQ ≤ 2 ^ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : L.t ≤ (L.kq + 1) * c)
    (hc_eq : mchgDrawC i = c)
    (hpos_eq : L.pos = posE2 h c (L.kq + 1) L.t hc ht)
    (vals : List E2 → (Fin L.t → Fin (2 ^ h)) → List (List K) → Fin L.t → E2)
    (hi : List E2)
    (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0)
    (W : Tup E2 0 →ₗ[E2] E2) (σv : E2) (A Lst : ℕ) (hA : 2 ≤ A)
    (Pre : List Ev → Prop)
    (Us : List Ev → Finset (Tup E2 m')) (hUs : ∀ h₀, Pre h₀ → (Us h₀).card ≤ Lst)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[i]? = some (h, wd, Wc) ∧
      ∀ ps rows (r : Fin L.t), rows.length = L.t → rows.getD r.val [] = Wc (ps r).val →
        vals hi ps rows r = qVals L (cur (commits h₀)) hi ps r)
    (Good : List Ev → List E2 → List (List K) → Prop)
    (hGood_wit : ∀ h₀, Pre h₀ → ∃ S : Finset (Fin (2 ^ h)), S.card ≤ A - 1 ∧
      ∀ qv rows, qv.length = L.kq + 2 → rows.length = L.t → ¬ Good h₀ qv rows →
        ∃ U ∈ Us h₀,
          glued0 L W (qLam L qv) (qPos L qv) U = gluedC0 σv (qLam L qv) (vals hi (qPos L qv) rows) ∧
          (coefQ0 L W σv (qPos L qv) (vals hi (qPos L qv) rows) U = 0 →
            ∀ r : Fin L.t, vals hi (qPos L qv) rows r = qVals L (cur (commits h₀)) hi (qPos L qv) r →
              qPos L qv r ∈ S))
    (Post : List E2 × List (List K) → List Ev → Prop)
    (hPost : ∀ h₀ qv rows l, Pre h₀ → Good h₀ qv rows → commits l = [] →
      Post (qv, rows) (h₀ ++ l))
    (εmax : ENNReal) (heQ : eQry2Tθ L TQ (Lst) A 0 0 ≤ εmax)
    (hX : ∀ x y, eQry2Tθ L TQ (Lst) A x y ≤
      eQry2Tθ L TQ (Lst) A 0 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, y)))
    (hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((A - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ L.t)
    (hM2 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ h + (θ' i).2 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ h + (θ i).2 : ℕ) : ℝ≥0∞) ^ L.t) :
    ASpecFam (grp6T TQ (L.kq + 1) >>= fun qv =>
        queryOpenings i (List.ofFn fun k => (qPos L qv k : ℕ)) >>= fun rows =>
        pure (qv, rows))
      Pre Post εmax := by
  classical
  let done : ℕ → ℕ := fun m => min L.t (m * c)
  let rem : ℕ → ℕ := fun m => L.t - done m
  let dm : ℕ → ℕ := fun m => done (m + 1) - done m
  let getW : List Ev → Word := fun h₀ =>
    match (commits h₀)[i]? with | some (_, _, Wc) => Wc | none => fun _ => []
  let getS : List Ev → Finset (Fin (2 ^ h)) := fun h₀ =>
    if hp : Pre h₀ then (hGood_wit h₀ hp).choose else ∅
  let okPref : List Ev → List E2 → List Snap → Prop := fun h₀ xs σs =>
    ∀ r : Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        getS h₀ ∪ ambigPos h (getW h₀) (σs.getD (r.val / c) (fun _ _ => ∅)) i
  let prodCard : List Ev → List E2 → List Snap → ENNReal := fun h₀ xs σs =>
    ∏ r : Fin (done xs.length),
      (((σs.getD (r.val / c) (fun _ _ => ∅)) i (drawDig h (xs.getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)
  let lamCoef : ENNReal := (((L.t + 2) * Lst : ℕ) : ENNReal) / (Fintype.card E2 : ENNReal)
  let pEff : Amb → ENNReal := fun θ => (((A - 1 + (θ i).1 : ℕ) : ENNReal) / ((2 ^ h : ℕ) : ENNReal))
  let pRow : Amb → ENNReal := fun θ => (((2 ^ h + (θ i).2 : ℕ) : ENNReal) / ((2 ^ h : ℕ) : ENNReal))
  let Φ : Amb → List Ev → List E2 → List Snap → ENNReal := fun θ h₀ xs σs =>
    if xs.length ≤ L.kq + 1 then
      (if okPref h₀ xs σs then pEff θ ^ rem xs.length else 0) +
      prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef
    else
      if ∃ rows, AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k : ℕ)) rows ∧ ¬ Good h₀ xs rows then 1 else 0
  let eQ : Amb → ENNReal := fun θ => eQry2Tθ L TQ (Lst) A (θ i).1 (θ i).2
  have hqPos_eq : ∀ (xs : List E2) (r : Fin L.t),
      qPos L xs r = drawDig h (xs.getD (r.val / c) 0) (r.val % c) := fun xs r => by
    unfold qPos; rw [hpos_eq]; rfl
  have hdone_full : done (L.kq + 1) = L.t := Nat.min_eq_left ht
  have hrem_full : rem (L.kq + 1) = 0 := by simp [rem, hdone_full]
  have hΦ0 : ∀ θ h₀, Pre h₀ → thrP TQ * Φ θ h₀ [] [] ≤ eQ θ := by
    intro θ h₀ hp
    have hdone0 : done 0 = 0 := by simp [done]
    have hrem0 : rem 0 = L.t := by simp [rem, hdone0]
    have hok0 : okPref h₀ [] [] := fun r => absurd r.isLt (by simp [hdone0])
    have hprod0 : prodCard h₀ [] [] = 1 := by
      unfold prodCard
      rw [Finset.prod_eq_one]
      intro r; exact absurd r.isLt (by simp [hdone0])
    simp only [Φ, List.length_nil, Nat.zero_le, ↓reduceIte, hok0, hrem0, hprod0, one_mul]
    simp only [eQ, eQry2Tθ]
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    rw [add_comm, mul_comm]
  have hΦstep : ∀ θ h₀ xs σs σ, Pre h₀ → xs.length ≤ L.kq + 1 → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ θ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs σ hp hle hlen hσ
    obtain ⟨wd, Wc, hcom_i, hvals_c⟩ := hcom h₀ hp
    have hgetW : getW h₀ = Wc := by simp [getW, hcom_i]
    have hScard : (getS h₀).card ≤ A - 1 := by simp only [getS, hp, ↓reduceDIte]; exact (hGood_wit h₀ hp).choose_spec.1
    by_cases hlt : xs.length < L.kq + 1
    · -- Position draw `m = xs.length ≤ L.kq`
      set m := xs.length
      have hlen_y : ∀ y : E2, (xs ++ [y]).length = m + 1 := fun _ => by simp [m]
      have hle1 : ∀ y : E2, (xs ++ [y]).length ≤ L.kq + 1 := fun y => by rw [hlen_y y]; omega
      have hdm_le : dm m ≤ c := by
        unfold dm done
        have : (m + 1) * c = m * c + c := by ring
        omega
      have hdone_add : done (m + 1) = done m + dm m := by
        unfold dm done
        have : (m + 1) * c = m * c + c := by ring
        omega
      have hrem_add : rem m = dm m + rem (m + 1) := by
        unfold rem
        have h1 : done (m + 1) ≤ L.t := Nat.min_le_left _ _
        omega
      have hdone_eq_mc : ∀ r : ℕ, done m ≤ r → r < done (m + 1) → r / c = m ∧ r % c = r - done m := by
        intro r hr1 hr2
        have hmul1 : (m + 1) * c = m * c + c := by ring
        have hlt_mc : m * c < L.t := by
          by_contra hge
          have h1 : done m = L.t := Nat.min_eq_left (by omega)
          have h2 : done (m + 1) = L.t := Nat.min_eq_left (by omega)
          omega
        have hdm_eq : done m = m * c := Nat.min_eq_right (by omega)
        have hdm1_le : done (m + 1) ≤ (m + 1) * c := Nat.min_le_right _ _
        have hr_lo : m * c ≤ r := by omega
        have hr_hi : r < m * c + c := by omega
        have hdiv : r / c = m := by
          have hr_eq : r = c * m + (r - m * c) := by rw [Nat.mul_comm c m]; omega
          rw [hr_eq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : r % c = r - m * c := by
          have hda := Nat.div_add_mod r c
          rw [hdiv, Nat.mul_comm c m] at hda; omega
        exact ⟨hdiv, by omega⟩
      have hget_old : ∀ (y : E2) (r : ℕ), r < done m →
          (xs ++ [y]).getD (r / c) 0 = xs.getD (r / c) 0 ∧
          (σs ++ [σ]).getD (r / c) (fun _ _ => ∅) = σs.getD (r / c) (fun _ _ => ∅) := by
        intro y r hr
        have hr_mc : r < m * c := lt_of_lt_of_le hr (Nat.min_le_right _ _)
        have hrc : r / c < m := (Nat.div_lt_iff_lt_mul hc).mpr hr_mc
        have h1 : r / c < xs.length := hrc
        have h2 : r / c < σs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2, and_self]
      have hget_new : ∀ (y : E2),
          (xs ++ [y]).getD m 0 = y ∧ (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
        intro y
        have h1 : (xs ++ [y]).getD m 0 = y := by
          rw [List.getD_eq_getElem?_getD, show m = xs.length from rfl, List.getElem?_concat_length]; rfl
        have h2 : (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
          rw [List.getD_eq_getElem?_getD, show m = σs.length from hlen.symm, List.getElem?_concat_length]; rfl
        exact ⟨h1, h2⟩
      have hok_split : ∀ y : E2, okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
          okPref h₀ xs σs ∧ ∀ u : Fin (dm m), drawDig h y u.val ∈ getS h₀ ∪ ambigPos h Wc σ i := by
        intro y
        have hdone_y : done (xs ++ [y]).length = done (m + 1) := by rw [hlen_y y]
        unfold okPref
        constructor
        · intro hall
          refine ⟨fun r => ?_, fun u => ?_⟩
          · have hrlt : r.val < done m := r.isLt
            have hlt' : r.val < done (xs ++ [y]).length := by rw [hdone_y]; omega
            have h := hall ⟨r.val, hlt'⟩
            have ho := hget_old y r.val hrlt
            simpa only [ho.1, ho.2] using h
          · have hult := u.isLt
            have hlt1 : done m + u.val < done (m + 1) := by omega
            have hlt' : done m + u.val < done (xs ++ [y]).length := by rw [hdone_y]; exact hlt1
            have h := hall ⟨done m + u.val, hlt'⟩
            obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
            have hmod' : (done m + u.val) % c = u.val := by omega
            have hn := hget_new y
            simpa only [hdiv, hmod', hn.1, hn.2, hgetW] using h
        · rintro ⟨hold, hnew⟩ r
          have hrlt : r.val < done (m + 1) := by rw [← hdone_y]; exact r.isLt
          by_cases hr : r.val < done m
          · have ho := hget_old y r.val hr
            simpa only [ho.1, ho.2] using hold ⟨r.val, hr⟩
          · obtain ⟨hdiv, hmod⟩ := hdone_eq_mc r.val (by omega) hrlt
            have hu : r.val - done m < dm m := by omega
            have hn := hget_new y
            simpa only [hdiv, hmod, hn.1, hn.2, hgetW] using hnew ⟨r.val - done m, hu⟩
      have hprod_split : ∀ y : E2, prodCard h₀ (xs ++ [y]) (σs ++ [σ]) =
          prodCard h₀ xs σs * ∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal) := by
        intro y
        have hdone_y : done (xs ++ [y]).length = done m + dm m := by rw [hlen_y y, hdone_add]
        unfold prodCard
        have hfin_eq : (∏ r : Fin (done (xs ++ [y]).length),
            ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
              (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)) =
            (∏ r : Fin (done m + dm m),
              ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
                (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)) := by
          refine Finset.prod_bij (fun r _ => ⟨r.val, by rw [← hdone_y]; exact r.isLt⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val, by rw [hdone_y]; exact r.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hfin_eq, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          have ho := hget_old y r.val r.isLt
          simp only [Fin.val_castAdd, ho.1, ho.2]
        · refine Finset.prod_congr rfl fun u _ => ?_
          have hult := u.isLt
          obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) (by omega)
          have hmod' : (done m + u.val) % c = u.val := by omega
          have hn := hget_new y
          simp only [Fin.val_natAdd, hdiv, hmod', hn.1, hn.2]
      -- Now evaluate the expectation over `y : E2`
      have hle_xs : xs.length ≤ L.kq + 1 := hle
      simp only [Φ, hle_xs, ↓reduceIte, hle1]
      rw [Finset.sum_add_distrib, mul_add]
      refine add_le_add ?_ ?_
      · -- Term 1: `okPref` indicator
        by_cases hok : okPref h₀ xs σs
        · simp only [hok, ↓reduceIte, hok_split, true_and]
          set S_eff := getS h₀ ∪ ambigPos h Wc σ i
          have hSeff_card : S_eff.card ≤ A - 1 + (θ i).1 := by
            have ha := card_ambigPos_leθ hσ hcom_i
            have hu := Finset.card_union_le (getS h₀) (ambigPos h Wc σ i)
            show (getS h₀ ∪ ambigPos h Wc σ i).card ≤ A - 1 + (θ i).1
            omega
          have hite_prod : ∀ y : E2, (if ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff then pEff θ ^ rem (m + 1) else 0) =
              (∏ u : Fin (dm m), (if drawDig h y u.val ∈ S_eff then (1 : ENNReal) else 0)) * pEff θ ^ rem (m + 1) := by
            intro y
            by_cases hall : ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff
            · rw [ite_eq_left hall, Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)), one_mul]
            · rw [ite_eq_right hall]
              push Not at hall; obtain ⟨u0, hu0⟩ := hall
              rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0), zero_mul]
          simp_rw [hlen_y, hite_prod, ← Finset.sum_mul, ← mul_assoc]
          rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p ∈ S_eff then (1 : ENNReal) else 0)]
          have hsum_ind : ∑ p : Fin (2 ^ h), (if p ∈ S_eff then (1 : ENNReal) else 0) = (S_eff.card : ENNReal) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext p; simp
          rw [hsum_ind, hrem_add, pow_add]
          refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
          exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
        · simp only [hok, ↓reduceIte, hok_split, false_and, Finset.sum_const_zero, mul_zero, le_rfl]
      · -- Term 2: `prodCard`
        simp_rw [hlen_y, hprod_split]
        have hfact : ∀ y : E2,
            prodCard h₀ xs σs * (∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal)) *
              pRow θ ^ rem (m + 1) * lamCoef =
            (∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal)) *
              (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := fun y => by ring
        simp_rw [hfact, ← Finset.sum_mul, ← mul_assoc]
        rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => ((σ i p.val).card : ENNReal))]
        have hsum_le := sum_snap_card_leθ hσ hcom_i
        have hpow_le : ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m ≤
            pRow θ ^ dm m := pow_le_pow_left' (ENNReal.div_le_div_right hsum_le _) _
        calc ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m *
              prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef
            = ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m *
                (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := by ring
          _ ≤ pRow θ ^ dm m * (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := mul_le_mul' hpow_le le_rfl
          _ = prodCard h₀ xs σs * pRow θ ^ rem m * lamCoef := by rw [hrem_add, pow_add]; ring
    · -- Final draw `lam` (`xs.length = L.kq + 1`)!
      have hlen_eq : xs.length = L.kq + 1 := by omega
      have hnot_le : ∀ y : E2, ¬ (xs ++ [y]).length ≤ L.kq + 1 := fun _ => by simp; omega
      simp only [Φ, hnot_le, hlen_eq, le_rfl, ↓reduceIte, hrem_full, pow_zero, mul_one]
      by_cases hok : okPref h₀ xs σs
      · -- `okPref` holds -> RHS ≥ 1 ≥ avg_y (if ... then 1 else 0)!
        simp only [hok, ↓reduceIte]
        refine le_trans ?_ le_self_add
        calc (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, (if ∃ rows, _ then (1 : ENNReal) else 0)
            ≤ (Fintype.card E2 : ENNReal)⁻¹ * ∑ _y : E2, (1 : ENNReal) := by
              gcongr with y; split_ifs <;> simp
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
      · -- `¬ okPref` -> every bad `(rows, U)` has `coefQ2 ≠ 0` -> at most `prodCard * (t + 2) * L'` bad `lam`!
        simp only [hok, ↓reduceIte, zero_add]
        set ps : Fin L.t → Fin (2 ^ h) := fun r => drawDig h (xs.getD (r.val / c) 0) (r.val % c)
        have hps_eq : ∀ (y : E2) (r : Fin L.t), qPos L (xs ++ [y]) r = ps r := fun y r => by
          rw [hqPos_eq]
          have hrc : r.val / c < xs.length := by
            rw [hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
          simp only [ps, List.getD_eq_getElem?_getD, List.getElem?_append_left hrc]
        have hlam_eq : ∀ y : E2, qLam L (xs ++ [y]) = y := fun y => by
          unfold qLam
          rw [List.getD_eq_getElem?_getD, ← hlen_eq, List.getElem?_concat_length]; rfl
        let validF : Finset (Fin L.t → List K) :=
          Fintype.piFinset fun r : Fin L.t => (σs.getD (r.val / c) (fun _ _ => ∅)) i (ps r).val
        have hcard_validF : (validF.card : ENNReal) = prodCard h₀ xs σs := by
          have hdeq : done xs.length = L.t := by rw [hlen_eq, hdone_full]
          rw [Fintype.card_piFinset, Nat.cast_prod]
          unfold prodCard
          refine Finset.prod_bij (fun r _ => ⟨r.val, by rw [hdeq]; exact r.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val, by have hr := r.isLt; omega⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        set Ls := Us h₀
        let badL : (Fin L.t → List K) × Tup E2 m' → Finset E2 := fun pU =>
          Finset.univ.filter fun lam : E2 =>
            let co := coefQ0 L W σv ps (vals hi ps (List.ofFn pU.1)) pU.2
            co ≠ 0 ∧ ∑ j : Fin (L.t + 1), co j * lam ^ (j : ℕ) = 0
        have hbad_sub : (Finset.univ.filter fun lam : E2 =>
            ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows) ⊆ (validF ×ˢ Ls).biUnion badL := by
          intro lam hlam
          obtain ⟨rows, hans, hng⟩ := (Finset.mem_filter.mp hlam).2
          obtain ⟨ht', wd', Wc', hc', hrlen, hr_mem⟩ := hans
          rw [hcom_i, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
          obtain ⟨rfl, rfl, rfl⟩ := hc'
          have hrlen' : rows.length = L.t := by simpa using hrlen
          let f : Fin L.t → List K := fun r => rows[r.val]'(by omega)
          have hf_eq : List.ofFn f = rows := List.ext_getElem (by simp [hrlen']) fun r h1 h2 => by simp [f]
          have hf_mem : f ∈ validF := by
            rw [Fintype.mem_piFinset]
            intro r
            have hr' := hr_mem r.val (by simp)
            have hrc : r.val / c < σs.length := by
              rw [hlen, hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
            rw [hc_eq, List.getElem?_append_left hrc] at hr'
            have hget : (σs.getD (r.val / c) (fun _ _ => ∅)) = σs[r.val / c]'hrc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrc]; rfl
            rw [hget]
            rw [List.getElem?_eq_getElem hrc] at hr'
            have hps_r : (List.ofFn fun k : Fin L.t => (qPos L (xs ++ [lam]) k : ℕ))[r.val]'(by simp) % 2 ^ h =
                (ps r).val := by
              rw [List.getElem_ofFn, hps_eq lam r, Nat.mod_eq_of_lt (ps r).isLt]
            have hrow_r : rows.getD r.val [] = f r :=
              List.getD_eq_getElem _ _ (by omega)
            simpa only [hrow_r, hps_r] using hr'
          obtain ⟨U, hU, hgl, hzero⟩ := (hGood_wit h₀ hp).choose_spec.2 (xs ++ [lam]) rows
            (by simp [hlen_eq]) hrlen' hng
          have hps_fun : qPos L (xs ++ [lam]) = ps := funext (hps_eq lam)
          rw [hps_fun, hlam_eq lam, ← hf_eq] at hgl
          rw [hps_fun, ← hf_eq] at hzero
          have hco_ne : coefQ0 L W σv ps (vals hi ps (List.ofFn f)) U ≠ 0 := by
            intro hco0
            apply hok
            intro r
            have hdeq : done xs.length = L.t := by rw [hlen_eq, hdone_full]
            have hr_lt : r.val < L.t := by have hr := r.isLt; omega
            let r' : Fin L.t := ⟨r.val, hr_lt⟩
            by_cases hcan : f r' = Wc (ps r').val
            · have hget_f : (List.ofFn f).getD r'.val [] = Wc (ps r').val := by
                rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; exact hcan
              have hv := hvals_c ps (List.ofFn f) r' (by simp) hget_f
              refine Finset.mem_union_left _ ?_
              simp only [getS, hp, ↓reduceDIte]
              exact hzero hco0 r' hv
            · refine Finset.mem_union_right _ ?_
              rw [hgetW]
              simp only [ambigPos, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f r', Fintype.mem_piFinset.mp hf_mem r', hcan⟩
          refine Finset.mem_biUnion.mpr ⟨(f, U), Finset.mem_product.mpr ⟨hf_mem, hU⟩, ?_⟩
          simp only [badL, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hco_ne, by rw [← glued0_sub, hgl, sub_self]⟩
        have hbadL_card : ∀ pU ∈ validF ×ˢ Ls, (badL pU).card ≤ L.t + 2 := by
          intro pU _
          set co := coefQ0 L W σv ps (vals hi ps (List.ofFn pU.1)) pU.2
          by_cases hco : co = 0
          · have : badL pU = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1 hco
            rw [this]; simp
          · have hsub : badL pU ⊆ Finset.univ.filter fun lam : E2 => ∑ j : Fin (L.t + 1), co j * lam ^ (j : ℕ) = 0 := by
              intro lam hlam
              simp only [badL, Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
              exact hlam.2
            exact ((Finset.card_le_card hsub).trans
              (LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le co (Function.ne_iff.mp hco))).trans (by omega)
        have hcard_le : ((Finset.univ.filter fun lam : E2 =>
            ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows).card : ENNReal) ≤
            prodCard h₀ xs σs * (((L.t + 2) * Lst : ℕ) : ENNReal) := by
          have hnat : (Finset.univ.filter fun lam : E2 =>
              ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card ≤
              validF.card * ((L.t + 2) * Lst) := by
            calc _ ≤ ((validF ×ˢ Ls).biUnion badL).card := Finset.card_le_card hbad_sub
              _ ≤ ∑ pU ∈ validF ×ˢ Ls, (badL pU).card := Finset.card_biUnion_le
              _ ≤ ∑ _pU ∈ validF ×ˢ Ls, (L.t + 2) := Finset.sum_le_sum hbadL_card
              _ = validF.card * Ls.card * (L.t + 2) := by
                  rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
              _ ≤ validF.card * Lst * (L.t + 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hUs h₀ hp))
              _ = validF.card * ((L.t + 2) * Lst) := by ring
          calc _ ≤ ((validF.card * ((L.t + 2) * Lst) : ℕ) : ENNReal) := by exact_mod_cast hnat
            _ = prodCard h₀ xs σs * (((L.t + 2) * Lst : ℕ) : ENNReal) := by
                rw [Nat.cast_mul, hcard_validF]
        have hsum_ind : ∑ y : E2, (if ∃ rows, AnsOK h₀ (σs ++ [σ]) i
              (List.ofFn fun k => (qPos L (xs ++ [y]) k : ℕ)) rows ∧ ¬ Good h₀ (xs ++ [y]) rows
              then (1 : ENNReal) else 0) =
            ((Finset.univ.filter fun lam : E2 =>
              ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card : ENNReal) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_ind]
        calc (Fintype.card E2 : ENNReal)⁻¹ * _
            ≤ (Fintype.card E2 : ENNReal)⁻¹ * (prodCard h₀ xs σs * (((L.t + 2) * Lst : ℕ) : ENNReal)) :=
              mul_le_mul' le_rfl hcard_le
          _ = prodCard h₀ xs σs * lamCoef := by
              unfold lamCoef; rw [div_eq_mul_inv]; ring
  have hΦleaf : ∀ θ h₀ xs σs rows, Pre h₀ → xs.length = L.kq + 1 + 1 → σs.length = L.kq + 1 + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k : ℕ)) rows → ¬ Good h₀ xs rows → 1 ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs rows _ hxl _ hans hng
    have hnot : ¬ xs.length ≤ L.kq + 1 := by omega
    simp only [Φ, hnot, ↓reduceIte]
    rw [ite_eq_left ⟨rows, hans, hng⟩]
  have hu1 : ∀ θ : Amb, A - 1 + (θ i).1 ≠ 0 := fun θ => by omega
  have hu2 : ∀ θ : Amb, 2 ^ h + (θ i).2 ≠ 0 := fun θ => by positivity
  have he : ∀ θ, eQ θ ≤ εmax + mchgX θ := fun θ =>
    (hX (θ i).1 (θ i).2).trans (add_le_add heQ (mchgX_mono (update_zero_le θ i le_rfl le_rfl)))
  have heraise : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * eQ θ' ≤ mchgM θ' * eQ θ := by
    intro θ θ' hθ
    simp only [eQ, eQry2Tθ]
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add, mul_add]
    refine add_le_add ?_ (ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) le_rfl (hM1 θ θ' hθ))
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    exact mul_le_mul' le_rfl (ratio_pow_le (hu2 θ) (Nat.add_le_add_left (hθ i).2 _) le_rfl (hM2 θ θ' hθ))
  have hΦraise : ∀ θ θ' : Amb, θ ≤ θ' → ∀ h₀ xs σs, mchgM θ * Φ θ' h₀ xs σs ≤ mchgM θ' * Φ θ h₀ xs σs := by
    intro θ θ' hθ h₀ xs σs
    simp only [Φ]
    split_ifs
    · rw [mul_add, mul_add]
      refine add_le_add ?_ ?_
      · exact ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) (Nat.sub_le _ _) (hM1 θ θ' hθ)
      · have hr := ratio_pow_le (n := 2 ^ h) (r := rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
          (Nat.sub_le _ _) (hM2 θ θ' hθ)
        calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
            = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length) := by ring
          _ ≤ prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length) := mul_le_mul' le_rfl hr
          _ = mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef) := by ring
    · rw [mul_add, mul_add]
      refine add_le_add (by simp) ?_
      have hr := ratio_pow_le (n := 2 ^ h) (r := rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
        (Nat.sub_le _ _) (hM2 θ θ' hθ)
      calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
          = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length) := by ring
        _ ≤ prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length) := mul_le_mul' le_rfl hr
        _ = mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef) := by ring
    all_goals exact mul_le_mul' (mchgM_mono hθ) le_rfl
  have hPost' : ∀ h₀ xs rows a l, Pre h₀ → Good h₀ xs rows →
      VerifierProgram.ret (xs, rows) = VerifierProgram.ret a → commits l = [] → Post a (h₀ ++ l) :=
    fun h₀ xs rows a l hp hgd hret hcm => by
      simp only [VerifierProgram.ret.injEq] at hret; subst hret
      exact hPost h₀ xs rows l hp hgd hcm
  exact
    { S := fun θ => grp6T_query_ASpecθ θ TQ (L.kq + 1) i hTQ
        (fun qv => List.ofFn fun k => (qPos L qv k : ℕ))
        (fun qv rows => VerifierProgram.ret (qv, rows))
        (fun qv rows => Or.inl ⟨_, rfl⟩)
        Pre Good Post (εmax + mchgX θ) (eQ θ) (he θ) (Φ θ) (hΦ0 θ) (hΦstep θ) (hΦleaf θ) hPost'
      D_eq := fun θ θ' => by rw [grp6T_query_ASpecθ_D, grp6T_query_ASpecθ_D]
      raise := fun θ θ' hθ h₀ l σs => by
        rw [grp6T_query_ASpecθ_V, grp6T_query_ASpecθ_V]
        exact grp6TV_raise (mchgM_mono hθ) (heraise θ θ' hθ) (hΦraise θ θ' hθ) h₀ l σs }

/-- A zero discrepancy at an honest value puts the position in the candidate's agreement set. -/
theorem pos_mem_agree_of_coef0 {h n' m' : ℕ} (L : TailIface E2 (2 ^ h) n' m') (f : Wd E2 (2 ^ h) 0)
    (W : Tup E2 0 →ₗ[E2] E2) (σ : E2) (hi : List E2) (U : Tup E2 m') (ps : Fin L.t → Fin (2 ^ h))
    (c : Fin L.t → E2) (hc : coefQ0 L W σ ps c U = 0) (k : Fin L.t) (hk : c k = qVals L f hi ps k) :
    ps k ∈ agree L.dom (L.cand hi U) f := by
  have := congrFun hc k.succ
  simp only [coefQ0, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, hk, qVals, evx,
    LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [mem_agree0]
  simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, this]
  ring

/-- The named reading as a finset of at most one tuple. -/
noncomputable def namedU {WI : WtIface E2} {n' ℓ' ks : ℕ} (V : FinPQ WI n' ℓ' ks) (g : Wd E2 n' (0 + ℓ'))
    (s : Fin (ks + 1) → E2) (v : List E2) : Finset (Tup E2 (0 + ℓ')) :=
  ((V.N.nm g s v).map fun DP ↦ V.N.rd DP.1 DP.2).toFinset

theorem card_namedU_le {WI : WtIface E2} {n' ℓ' ks : ℕ} (V : FinPQ WI n' ℓ' ks) (g : Wd E2 n' (0 + ℓ'))
    (s : Fin (ks + 1) → E2) (v : List E2) : (namedU V g s v).card ≤ 1 := by
  unfold namedU
  cases V.N.nm g s v <;> simp

theorem mem_namedU {WI : WtIface E2} {n' ℓ' ks : ℕ} {V : FinPQ WI n' ℓ' ks} {g : Wd E2 n' (0 + ℓ')}
    {s : Fin (ks + 1) → E2} {v : List E2} {U : Tup E2 (0 + ℓ')} :
    U ∈ namedU V g s v ↔ ∃ D P, V.N.nm g s v = some (D, P) ∧ V.N.rd D P = U := by
  unfold namedU
  rcases V.N.nm g s v with _ | ⟨D, P⟩
  · simp
  · simp only [Option.map_some, Option.mem_toFinset, Option.mem_def, Option.some.injEq]
    exact ⟨fun e ↦ ⟨D, P, rfl, e⟩, fun ⟨D', P', e, e'⟩ ↦ by cases e; exact e'⟩

end

end PT

noncomputable section

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram
  Finset Lvm.E2V Lvm6 Lvm6.Params17BS PT
open scoped ENNReal NNReal

open Classical in
/-- **P5**: `TailASpecPQ`. -/
theorem tailASpecPQ {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' ks : ℕ}
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (a : ℕ) :
    TailASpecPQ εmax M V a := by
  intro hok hsmp w hw rs σ
  refine ⟨?_⟩
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  set W := WI.den (wFolds WI ℓ rs w) with hWdef
  set σv := foldsC ℓ rs σ
  set A := aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  let cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0 := fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)
  let D0 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    (cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc)) ∧
      TViol M.L.dom (cur cs) W σv A M.L.d (fun _ ↦ True)
  let C1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = M.i + 2 ∧ (∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc)) ∧
      (∃ wd1 Wc1, cs[M.i + 1]? = some (M.ht, wd1, Wc1))
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    C1 cs ∧ TViol M.L.dom (cur cs) W σv A M.L.d (fun _ ↦ True)
  have hWH := hok.hWH w hw rs
  unfold tailPQ
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 M.L.nh) (reach_noGrind_zero (noGrind_readFs_chalE2 M.L.nh))
    ((readFsSpec chalE2 (Inv := D0) (T := 0) h0 h0 M.L.nh).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun hi ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _)) (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) M.ht M.wd (fun h₀ word hP _ ↦ by
      rw [commits_append_commit]
      obtain ⟨⟨hl, wd0, Wc, hci⟩, hT⟩ := hP
      refine ⟨⟨by simp [hl], ⟨wd0, Wc, by rw [List.getElem?_append_left (by omega)]; exact hci⟩,
        ⟨M.wd, word, by rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl⟩⟩, ?_⟩
      show TViol M.L.dom (foldsQ M.L.dom ℓ rs (M.word (commits h₀ ++ [(M.ht, M.wd, word)]))) W σv A M.L.d _
      rw [hok.hstab _ _ hl]
      exact hT) h0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec D1 εmax 0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_grp6T M.Ts ks) (reach_noGrind_zero (noGrind_grp6T M.Ts ks))
    ((chalE2T.grpSpecT M.Ts ks hok.hTs D1
      (fun u cs ↦ D1 cs ∧ (V.N.smpOK u = true → SmpGood V.N (V.word cs) u))
      (eSmpT E2 M.Ts ks V.N.N₁) hok.heS fun cs hI ↦ by
        refine le_trans (grpTE_mono E2
          (Q := fun u ↦ V.N.smpOK u = true ∧ ¬ SmpGood V.N (V.word cs) u) fun u hu ↦ by
            by_contra hc
            exact hu ⟨hI, fun hk ↦ by by_contra hs; exact hc ⟨hk, hs⟩⟩) ?_
        rw [grpTE_eq]
        unfold eSmpT
        gcongr
        exact hsmp (V.word cs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heST le_rfl le_rfl)).bind' fun sv ↦ ?_
  set s := (gv sv : Fin (ks + 1) → E2)
  refine (ASpecFam.require (c := V.N.smpOK s = true)
    (Post := fun _ h₀ ↦ D1 (commits h₀) ∧ SmpGood V.N (V.word (commits h₀)) s)
    fun _ hp hc ↦ ⟨hp.1, hp.2 hc⟩).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.na) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.na))
    ((readFsSpec chalE2 (Inv := fun cs ↦ D1 cs ∧ SmpGood V.N (V.word cs) s) (T := 0) h0 h0 V.N.na).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun v ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (fun cs ↦ D1 cs ∧ SmpGood V.N (V.word cs) s) εmax 0)).bind' fun _ ↦ ?_
  let Us : List Ev → Finset (Tup E2 (0 + ℓ')) := fun h₀ ↦ namedU V (V.word (commits h₀)) s v
  let Gd : List Ev → List E2 → List (List K) → Prop := fun h₀ qv rows ↦
    ∀ U ∈ Us h₀, glued0 M.L W (qLam M.L qv) (qPos M.L qv) U ≠
      gluedC0 σv (qLam M.L qv) (M.vals rs hi (qPos M.L qv) rows)
  let Q2 : List E2 × List (List K) → List (ℕ × ℕ × Word) → Prop := fun qr cs ↦
    C1 cs ∧ SmpGood V.N (V.word cs) s ∧ ∀ U ∈ namedU V (V.word cs) s v,
      glued0 M.L W (qLam M.L qr.1) (qPos M.L qr.1) U ≠
        gluedC0 σv (qLam M.L qr.1) (M.vals rs hi (qPos M.L qr.1) qr.2)
  refine (tailQryCore0 M.L M.i M.TQ (mchgDrawC M.i) hok.hTQ hok.hc hok.hch hok.ht rfl hok.hpos_eq
    (M.vals rs) hi cur W σv A 1 hok.hA
    (fun h₀ ↦ D1 (commits h₀) ∧ SmpGood V.N (V.word (commits h₀)) s) Us
    (fun h₀ _ ↦ card_namedU_le V _ s v)
    (fun h₀ hp ↦ by
      obtain ⟨wd0, Wc, hc0⟩ := hp.1.1.2.1
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ hok.hcom rs (commits h₀) wd0 Wc hp.1.1.1 hc0 hi ps rows r hr heq⟩)
    Gd
    (fun h₀ hp ↦ by
      rcases hnm : V.N.nm (V.word (commits h₀)) s v with _ | ⟨D, P⟩
      · refine ⟨∅, by simp, fun qv rows _ _ hng ↦ False.elim (hng fun U hU ↦ ?_)⟩
        obtain ⟨D, P, he, -⟩ := mem_namedU.mp hU
        rw [hnm] at he; cases he
      · set U₀ := V.N.rd D P
        have hU₀ : U₀ ∈ Us h₀ := mem_namedU.mpr ⟨D, P, hnm, rfl⟩
        have hdeg : DegLE M.L.d' U₀ := fun r ↦
          ((V.N.rd_deg D P (V.N.nm_bd _ _ _ D P hnm).2) r).trans hok.hd'
        have hone : ∀ U ∈ Us h₀, U = U₀ := fun U hU ↦ by
          obtain ⟨D', P', he, rfl⟩ := mem_namedU.mp hU
          rw [hnm] at he; cases he; rfl
        by_cases hW₀ : W (M.L.φ U₀) = σv
        · refine ⟨agree M.L.dom (M.L.cand hi U₀) (cur (commits h₀)), ?_, fun qv rows _ _ hng ↦ ?_⟩
          · by_contra hlt
            exact hp.1.2 _ (M.L.cand_deg U₀ hi hdeg) (by simp only [TailIface.cand] at hlt; omega) trivial
              (by rw [map_add, hW₀, hWdef, hWH, add_zero])
          · simp only [Gd, not_forall, not_not, exists_prop] at hng
            obtain ⟨U, hU, hgl⟩ := hng
            obtain rfl := hone U hU
            exact ⟨U₀, hU, hgl, fun hco0 r hvr ↦
              pos_mem_agree_of_coef0 M.L _ W σv hi U₀ _ _ hco0 r hvr⟩
        · refine ⟨∅, by simp, fun qv rows _ _ hng ↦ ?_⟩
          simp only [Gd, not_forall, not_not, exists_prop] at hng
          obtain ⟨U, hU, hgl⟩ := hng
          obtain rfl := hone U hU
          refine ⟨U₀, hU, hgl, fun hco0 ↦ absurd ?_ hW₀⟩
          simpa [PT.coefQ0, sub_eq_zero] using congrFun hco0 0)
    (fun qr h₀ ↦ Q2 qr (commits h₀))
    (fun h₀ qv rows l hp hgd hcm ↦ by
      have hc_eq' : commits (h₀ ++ l) = commits h₀ := by rw [VerifierProgram.commits_app, hcm, List.append_nil]
      show Q2 _ (commits (h₀ ++ l))
      rw [hc_eq']
      exact ⟨hp.1.1, hp.2, hgd⟩)
    εmax (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hok.heQT) hok.hX hok.hM1 hok.hM2).bind'
    fun qr ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := Q2 qr) h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun cSum ↦ ?_
  let TP : TailOutPQ E2 ks M.L.t (2 ^ h) → List Ev → Prop := fun o h₀ ↦
    ((commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (M.ht, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) o.s ∧
      PinViol V.N (V.word (commits h₀)) o.s o.v (WI.den (M.wGlue (wFolds WI ℓ rs w) o))
        (gluedCSum0 (foldsC ℓ rs σ) o.cSum)
  refine (ASpecFam.require
    (c := cSum = ∑ k : Fin M.L.t, (qLam M.L qr.1) ^ ((k : ℕ) + 1) * M.vals rs hi (qPos M.L qr.1) qr.2 k)
    (Post := fun _ h₀ ↦ TP ⟨hi, s, v, qPos M.L qr.1, qLam M.L qr.1, cSum⟩ h₀)
    fun h₀ hp hEq ↦ ?_).bind' fun _ ↦ ASpecFam.ret (Post := TP) _
  obtain ⟨⟨hl, -, hnx⟩, hsg, hgd⟩ := hp
  refine ⟨⟨by rw [hl, hok.hi'], by rw [hok.hi']; exact hnx⟩, hsg, fun D P hnm ↦ ?_⟩
  rw [hok.den_wGlue w hw rs]
  have := hgd (V.N.rd D P) (mem_namedU.mpr ⟨D, P, hnm, rfl⟩)
  simpa only [gluedCSum0, gluedC0, hEq] using this


open Classical in
/-- **P6**: `TailASpecUPQ`. -/
theorem tailASpecUPQ {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' ks : ℕ}
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (a : ℕ) :
    TailASpecUPQ εmax M V a := by
  intro hok hsmp w rs σ Nl
  refine ⟨?_⟩
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  set W := WI.den (wFolds WI ℓ rs w) with hWdef
  set σv := foldsC ℓ rs σ
  set A := aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  let cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0 := fun cs ↦ foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))
  let nxt : List (ℕ × ℕ × Word) → Wd E2 n' (0 + ℓ') := fun cs ↦ V.word (cs.take (V.i + 1))
  let D0 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc)
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = M.i + 2 ∧ (∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc)) ∧
      (∃ wd1 Wc1, cs[M.i + 1]? = some (M.ht, wd1, Wc1))
  have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = M.word (cs.take (M.i + 1)) :=
    fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      conv_lhs => rw [e]
      exact hok.hstab _ x hl1
  let TF : TailOutPQ E2 ks M.L.t (2 ^ h) → List Ev → Prop := fun o h₀ ↦
    ((commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (M.ht, wd0, Wc)) ∧
      TailFactsPQ M.L V (cur (commits h₀)) (nxt (commits h₀)) W σv A o
  suffices S : ASpecFam (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs))
      (fun h₀ ↦ D0 (commits h₀)) TF εmax by
    exact (S.frameAll (fun h₀ ↦ Nl ≤ h₀.length) fun h₀ l hj ↦ by simp; omega).mono
      (fun _ hp ↦ ⟨hp.1, le_of_eq hp.2.symm⟩) (fun _ _ hp ↦ ⟨hp.1.1, hp.2, hp.1.2⟩) le_rfl
  unfold tailPQ
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 M.L.nh) (reach_noGrind_zero (noGrind_readFs_chalE2 M.L.nh))
    ((readFsSpec chalE2 (Inv := D0) (T := 0) h0 h0 M.L.nh).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun hi ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _)) (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) M.ht M.wd (fun h₀ word hP _ ↦ by
      rw [commits_append_commit]
      obtain ⟨hl, wd0, Wc, hci⟩ := hP
      exact ⟨by simp [hl], ⟨wd0, Wc, by rw [List.getElem?_append_left (by omega)]; exact hci⟩,
        ⟨M.wd, word, by rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl⟩⟩) h0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec D1 εmax 0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_grp6T M.Ts ks) (reach_noGrind_zero (noGrind_grp6T M.Ts ks))
    ((chalE2T.grpSpecT M.Ts ks hok.hTs D1
      (fun u cs ↦ D1 cs ∧ (V.N.smpOK u = true → SmpGood V.N (nxt cs) u))
      (eSmpT E2 M.Ts ks V.N.N₁) hok.heS fun cs hI ↦ by
        refine le_trans (grpTE_mono E2
          (Q := fun u ↦ V.N.smpOK u = true ∧ ¬ SmpGood V.N (nxt cs) u) fun u hu ↦ by
            by_contra hc
            exact hu ⟨hI, fun hk ↦ by by_contra hs; exact hc ⟨hk, hs⟩⟩) ?_
        rw [grpTE_eq]
        unfold eSmpT
        gcongr
        exact hsmp (nxt cs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heST le_rfl le_rfl)).bind' fun sv ↦ ?_
  set s := (gv sv : Fin (ks + 1) → E2)
  refine (ASpecFam.require (c := V.N.smpOK s = true)
    (Post := fun _ h₀ ↦ D1 (commits h₀) ∧ SmpGood V.N (nxt (commits h₀)) s)
    fun _ hp hc ↦ ⟨hp.1, hp.2 hc⟩).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.na) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.na))
    ((readFsSpec chalE2 (Inv := fun cs ↦ D1 cs ∧ SmpGood V.N (nxt cs) s) (T := 0) h0 h0 V.N.na).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun v ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (fun cs ↦ D1 cs ∧ SmpGood V.N (nxt cs) s) εmax 0)).bind' fun _ ↦ ?_
  let Us : List Ev → Finset (Tup E2 (0 + ℓ')) := fun h₀ ↦ namedU V (nxt (commits h₀)) s v
  let Gd : List Ev → List E2 → List (List K) → Prop := fun h₀ qv rows ↦
    ∀ U ∈ Us h₀, TailBackPQ M.L (cur (commits h₀)) W σv A hi U (qPos M.L qv) (qLam M.L qv)
      (∑ k : Fin M.L.t, (qLam M.L qv) ^ ((k : ℕ) + 1) * M.vals rs hi (qPos M.L qv) rows k)
  let Q2 : List E2 × List (List K) → List (ℕ × ℕ × Word) → Prop := fun qr cs ↦
    D1 cs ∧ SmpGood V.N (nxt cs) s ∧ ∀ U ∈ namedU V (nxt cs) s v,
      TailBackPQ M.L (cur cs) W σv A hi U (qPos M.L qr.1) (qLam M.L qr.1)
        (∑ k : Fin M.L.t, (qLam M.L qr.1) ^ ((k : ℕ) + 1) * M.vals rs hi (qPos M.L qr.1) qr.2 k)
  refine (tailQryCore0 M.L M.i M.TQ (mchgDrawC M.i) hok.hTQ hok.hc hok.hch hok.ht rfl hok.hpos_eq
    (M.vals rs) hi cur W σv A 1 hok.hA
    (fun h₀ ↦ D1 (commits h₀) ∧ SmpGood V.N (nxt (commits h₀)) s) Us
    (fun h₀ _ ↦ card_namedU_le V _ s v)
    (fun h₀ hp ↦ by
      obtain ⟨wd0, Wc, hc0⟩ := hp.1.2.1
      refine ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ ?_⟩
      rw [hok.hcom rs (commits h₀) wd0 Wc hp.1.1 hc0 hi ps rows r hr heq, hword _ hp.1.1])
    Gd
    (fun h₀ hp ↦ by
      rcases hnm : V.N.nm (nxt (commits h₀)) s v with _ | ⟨D, P⟩
      · refine ⟨∅, by simp, fun qv rows _ _ hng ↦ False.elim (hng fun U hU ↦ ?_)⟩
        obtain ⟨D, P, he, -⟩ := mem_namedU.mp hU
        rw [hnm] at he; cases he
      · set U₀ := V.N.rd D P
        have hone : ∀ U ∈ Us h₀, U = U₀ := fun U hU ↦ by
          obtain ⟨D', P', he, rfl⟩ := mem_namedU.mp hU
          rw [hnm] at he; cases he; rfl
        by_cases hc : W (M.L.φ U₀) = σv ∧ (agree M.L.dom (M.L.cand hi U₀) (cur (commits h₀))).card < A
        · refine ⟨agree M.L.dom (M.L.cand hi U₀) (cur (commits h₀)), by omega, fun qv rows _ _ hng ↦ ?_⟩
          simp only [Gd, not_forall, exists_prop] at hng
          obtain ⟨U, hU, hng⟩ := hng
          have hUe := hone U hU
          subst hUe
          simp only [TailBackPQ, not_imp] at hng
          exact ⟨_, hU, hng.1, fun hco0 r hvr ↦ pos_mem_agree_of_coef0 M.L _ W σv hi _ _ _ hco0 r hvr⟩
        · refine ⟨∅, by simp, fun qv rows _ _ hng ↦ ?_⟩
          simp only [Gd, not_forall, exists_prop] at hng
          obtain ⟨U, hU, hng⟩ := hng
          have hUe := hone U hU
          subst hUe
          simp only [TailBackPQ, not_imp] at hng
          refine ⟨_, hU, hng.1, fun hco0 ↦ False.elim ?_⟩
          have hW0 : W (M.L.φ U₀) = σv := by simpa [PT.coefQ0, sub_eq_zero] using congrFun hco0 0
          exact hng.2 ⟨hW0, by by_contra hlt; exact hc ⟨hW0, by omega⟩⟩)
    (fun qr h₀ ↦ Q2 qr (commits h₀))
    (fun h₀ qv rows l hp hgd hcm ↦ by
      have hc_eq' : commits (h₀ ++ l) = commits h₀ := by rw [VerifierProgram.commits_app, hcm, List.append_nil]
      show Q2 _ (commits (h₀ ++ l))
      rw [hc_eq']
      exact ⟨hp.1, hp.2, hgd⟩)
    εmax (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hok.heQT) hok.hX hok.hM1 hok.hM2).bind'
    fun qr ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := Q2 qr) h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun cSum ↦ ?_
  refine (ASpecFam.require
    (c := cSum = ∑ k : Fin M.L.t, (qLam M.L qr.1) ^ ((k : ℕ) + 1) * M.vals rs hi (qPos M.L qr.1) qr.2 k)
    (Post := fun _ h₀ ↦ TF ⟨hi, s, v, qPos M.L qr.1, qLam M.L qr.1, cSum⟩ h₀)
    fun h₀ hp hEq ↦ ?_).bind' fun _ ↦ ASpecFam.ret (Post := TF) _
  obtain ⟨⟨hl, -, hnx⟩, hsg, hgd⟩ := hp
  refine ⟨⟨by rw [hl, hok.hi'], by rw [hok.hi']; exact hnx⟩, hsg, fun D P hnm ↦ ?_⟩
  have := hgd (V.N.rd D P) (mem_namedU.mpr ⟨D, P, hnm, rfl⟩)
  simpa only [hEq] using this


/-! ### P9: the last two levels -/

section Casts

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

/-! Transport along `n = n'` (CN-CRIT2's `Casts.lean`, CN-PX's `SmpCast.lean`). -/

theorem cast_i {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) : (e ▸ V).i = V.i := by subst e; rfl

theorem cast_WOK {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) : (e ▸ V).WOK = V.WOK := by
  subst e; rfl

theorem smpCount_cast {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) :
    SmpCount (e ▸ V).N ↔ SmpCount V.N := by subst e; rfl

theorem cast_smpGood {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) (cs : List (ℕ × ℕ × Word)) s :
    SmpGood (e ▸ V).N ((e ▸ V).word cs) s ↔ SmpGood V.N (V.word cs) s := by subst e; rfl

theorem cast_pinViol {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) (cs : List (ℕ × ℕ × Word)) s v W σ :
    PinViol (e ▸ V).N ((e ▸ V).word cs) s v W σ ↔ PinViol V.N (V.word cs) s v W σ := by subst e; rfl

theorem finSemPQ_cast {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) w σ s v cs l :
    FinSemPQ (e ▸ V) w σ s v cs l ↔ FinSemPQ V w σ s v cs l := by subst e; rfl

theorem finPQP_cast {n n' ℓ ks : ℕ} (e : n = n') (V : FinPQ WI n ℓ ks) w σ s v :
    finPQP chalE2T (e ▸ V) w σ s v = finPQP chalE2T V w σ s v := by subst e; rfl

/-- Transport an `ASpecFam` along an equality of programs. -/
def famOfEq {α : Type} {p q : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
    {ε : ℝ≥0∞} (e : p = q) (S : ASpecFam p Pre Post ε) : ASpecFam q Pre Post ε := e ▸ S

end Casts

/-- **P9a**: `ComposeLast2`. -/
theorem composeLast2 {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' ks : ℕ}
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) : ComposeLast2 εmax M V := by
  intro a hn' hT hF hok w σ hw
  have hM : MidOKPQ εmax M V a := hok.1.2 rfl
  have hFO := hok.2.2 hn'
  have hsmp : SmpCount V.N := (smpCount_cast hn' V).1 hFO.hsmp
  have TS := hT hM hsmp w hw
  refine ⟨?_⟩
  refine (ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    ((roundsSpecJT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
      M.Tf hM.hTf M.par ℓ M.t₀ hM.hpar hM.he hM.heT hM.hchain M.word (WI.den w) σ a hM.ha
      (fun _ _ ↦ True)).mono (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
  have TSr := (TS rs σ).some
  refine (TSr.mono (fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2⟩, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ?_
  have hw' : (hn' ▸ V).WOK (M.wGlue (wFolds WI ℓ rs w) o) := by rw [cast_WOK]; exact hM.hglue w hw rs o
  have FS := (hF hFO (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v hw').some
  refine (famOfEq (finPQP_cast hn' V _ _ _ _) FS).mono (fun h₀ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
  obtain ⟨⟨hl, hx⟩, hsg, hpv⟩ := hp
  refine ⟨by rw [cast_i]; exact hl, by rw [cast_i]; exact hx, (cast_smpGood hn' V _ _).2 hsg,
    (cast_pinViol hn' V _ _ _ _ _).2 hpv⟩

/-- **P9b**: `ComposeLast2U`. -/
theorem composeLast2U {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' ks : ℕ}
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) : ComposeLast2U εmax M V := by
  intro a hn' hT hF hok w σ N
  have hM : MidOKPQ εmax M V a := hok.1.2 rfl
  have hFO := hok.2.2 hn'
  have hsmp : SmpCount V.N := (smpCount_cast hn' V).1 hFO.hsmp
  refine ⟨?_⟩
  let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
  let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
    GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
  refine ((ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ)
    (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    (roundsSpecUT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
      false M.Tf hM.hTf M.par ℓ M.t₀ hM.hpar hM.he hM.heT hM.hchain Qf (WI.den w) σ a hM.ha
      (fun _ _ ↦ True))).runRec N).mono
    (fun _ hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, fun hbf ↦ absurd hbf (by decide)⟩, hp.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpecFam.atLen fun N₁ ↦ ?_
  let J1 : List Ev → Prop := fun h₀ ↦ M.i + 1 ≤ (commits h₀).length ∧ Gd rs (commits h₀) ∧
    RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h₀
  have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦ ⟨le_commits_append hj.1 l, by
    simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
  let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
  let nxt := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
  let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
  have TS := (hT hM hsmp w rs σ N₁).some
  refine (((TS.runRec N₁).frameAll J1 hJ1).mono
    (fun _ hp ↦ ⟨⟨⟨hp.1.1.1, hp.2⟩, hp.2⟩, le_of_eq hp.1.1.1.1.symm, hp.1.1.2.2, by
      rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ V.i + 1 ≤ (commits hh).length ∧
    TailFactsPQ M.L V (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A o ∧
    RunAt (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs)) N₁ N₂ o hh
  have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
    simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
      take_commits_append hj.1.1 l]; exact hj.2.2.1, hj.2.2.2.append l⟩
  have FS := (hF hFO (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v N₂).some
  refine (((famOfEq (finPQP_cast hn' V _ _ _ _) FS).frameAll J2 hJ2).mono (fun hh hp ↦ ?_)
    (fun b hh hp hbt ↦ ?_) le_rfl)
  · obtain ⟨⟨⟨⟨⟨hl, hx⟩, -, htf⟩, hr⟩, hj1⟩, hN⟩ := hp
    have hnx : nxt (commits hh) = V.word (commits hh) := by
      simp only [nxt, List.take_of_length_le (le_of_eq hl)]
    refine ⟨⟨by rw [cast_i]; exact hl, by rw [cast_i]; exact hx, hN,
      (cast_smpGood hn' V _ _).2 (by rw [← hnx]; exact htf.1)⟩,
      hj1, by rw [hl], htf, by rw [← hN]; exact hr⟩
  · obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, (finSemPQ_cast hn' V _ _ _ _ _ _).1 (hq hbt)⟩


/-! ### P9: the ladder recursion (`ladASpecS`'s / `ladASpecUS`'s mid case, with `ladPQP`) -/

/-- **P9c**: a leader level above a ladder with a doom spec has a doom spec. -/
theorem ladASpecPQ_mid {WI : WtIface E2} (εmax : ℝ≥0∞) {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WI n ℓ n' ℓ')
    (rest : LadPQ E2 WI n' ℓ') (h a : ℕ) (hR : LadASpecPQ εmax rest M.ht M.A') :
    LadASpecPQ εmax (.mid M rest) h a := by
  intro hok w σ hw
  have hn : n = 2 ^ h := hok.1.1
  subst hn
  have hM := hok.1.2 rfl
  have hrest := hok.2
  have hb := hM.base
  refine ⟨?_⟩
  refine (ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    ((roundsSpecJT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
      M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain M.word (WI.den w) σ a hb.ha
      (fun _ _ ↦ True)).mono (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
  refine ((tailASpecJ2 M.L M.ht M.wd M.i M.TO M.TQ (mchgDrawC M.i) hb.hTO hb.hTQ
    hM.hc hM.hch hM.ht rfl hM.hpos_eq (M.vals rs) (fun _ ↦ True)
    (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
    (hb.hWH w hw rs) (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' hM.hA
    (fun _ _ ↦ True)
    (fun cs c hl _ ↦ ⟨by rw [hb.hstab cs c hl], rfl, trivial⟩)
    (fun cs wd0 Wc hl _ hc0 hi ps rows r hr heq ↦ hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq)
    hb.hgap hb.heO hb.heOT (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hb.heQT) hM.hX hM.hM1 hM.hM2).mono
    (fun _ hp ↦ ⟨⟨hp.1.1, trivial, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩,
      hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ?_
  refine ((hR hrest (M.wGlue (wFolds WI ℓ rs w) o)
    (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) (hb.hglue w hw rs o)).some).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
  obtain ⟨⟨hl, -, hnxt⟩, hT⟩ := hp
  refine ⟨by rw [hl, hb.hi'], by rw [hb.hi']; exact hnxt, ?_⟩
  rw [hb.den_wGlue w hw rs o, hb.hdom', hb.hd']
  exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial


/-- **P9d**: a leader level above a ladder with an unconditional spec has one. -/
theorem ladASpecUPQ_mid {WI : WtIface E2} (εmax : ℝ≥0∞) {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WI n ℓ n' ℓ')
    (rest : LadPQ E2 WI n' ℓ') (h a : ℕ) (hR : LadASpecUPQ εmax rest M.ht M.A') :
    LadASpecUPQ εmax (.mid M rest) h a := by
  intro hok w σ N
  refine ⟨?_⟩
  have hn : n = 2 ^ h := hok.1.1
  subst hn
  have hM := hok.1.2 rfl
  have hrest := hok.2
  have hb := hM.base
  let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
  let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
    GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
  refine ((ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ)
    (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    (roundsSpecUT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
      false M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain Qf (WI.den w) σ a hb.ha
      (fun _ _ ↦ True))).runRec N).mono
    (fun _ hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, fun hbf ↦ absurd hbf (by decide)⟩, hp.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpecFam.atLen fun N₁ ↦ ?_
  let J1 : List Ev → Prop := fun h₀ ↦ M.i + 1 ≤ (commits h₀).length ∧ Gd rs (commits h₀) ∧
    RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h₀
  have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦ ⟨le_commits_append hj.1 l, by
    simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
  let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
  let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
  let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
  have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
    have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
    have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
    have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
    rw [e, hb.hstab _ x hl1]
    simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
  refine ((((tailASpecU2 M.L M.ht M.wd M.i M.TO M.TQ (mchgDrawC M.i) hb.hTO hb.hTQ
    hM.hc hM.hch hM.ht rfl hM.hpos_eq (M.vals rs) cur nxt
    (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' hM.hA
    (fun cs wd0 Wc hl hc0 hi ps rows r hr heq ↦ by
      rw [hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq, hword _ hl])
    hb.hgap hb.heO hb.heOT (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hb.heQT) hM.hX hM.hM1 hM.hM2).runRec N₁).frameAll J1 hJ1).mono
    (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.1.symm, hp.1.1.2.2, by
      rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
    TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
    RunAt (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs)) N₁ N₂ o hh
  have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
    simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
      take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
  refine (((hR hrest (M.wGlue (wFolds WI ℓ rs w) o)
    (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).some).frameAll J2 hJ2).mono
    (fun _ hp ↦ ⟨⟨by rw [hp.1.1.1.1.1, hb.hi'], by rw [hb.hi']; exact hp.1.1.1.1.2, hp.2⟩, hp.1.2,
      le_of_eq hp.1.1.1.1.1.symm, hp.1.1.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
    (fun b hh hp hbt ↦ ?_) le_rfl
  obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
  obtain ⟨e1, a1⟩ := split_runs hr1
  obtain ⟨e2, a2⟩ := split_runs hr2
  exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hbt⟩


end


/-! ### The compositions with P5/P6 discharged (only N3's level-2 specs remain as hypotheses) -/

section Comp

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram
  Finset Lvm.E2V Lvm6 Lvm6.Params17BS
open scoped ENNReal

/-- The doom spec of the last two levels from N3's `FinASpecPQ` alone. -/
theorem ladASpecPQ_last2 {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' ks : ℕ}
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (a : ℕ) (hn' : n' = 2 ^ M.ht)
    (hF : FinASpecPQ εmax (hn' ▸ V)) : LadASpecPQ εmax (.last2 M V : LadPQ E2 WI (2 ^ h) ℓ) h a :=
  composeLast2 εmax M V a hn' (tailASpecPQ εmax M V a) hF

/-- The unconditional spec of the last two levels from N3's `FinASpecUPQ` alone. -/
theorem ladASpecUPQ_last2 {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' ks : ℕ}
    (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V : FinPQ WI n' ℓ' ks) (a : ℕ) (hn' : n' = 2 ^ M.ht)
    (hF : FinASpecUPQ εmax (hn' ▸ V)) : LadASpecUPQ εmax (.last2 M V : LadPQ E2 WI (2 ^ h) ℓ) h a :=
  composeLast2U εmax M V a hn' (tailASpecUPQ εmax M V a) hF

/-- The deployed shape `.mid M0 (.last2 M1 V2)`: doom spec from N3's `FinASpecPQ`. -/
theorem ladASpecPQ_mid_last2 {WI : WtIface E2} (εmax : ℝ≥0∞) {n ℓ h₁ ℓ' n'' ℓ'' ks : ℕ}
    (M0 : MidLvS E2 WI n ℓ (2 ^ h₁) ℓ') (M1 : MidLvPQ WI (2 ^ h₁) ℓ' n'' ℓ'' ks) (V2 : FinPQ WI n'' ℓ'' ks)
    (hh : M0.ht = h₁) (hn'' : n'' = 2 ^ M1.ht) (hF : FinASpecPQ εmax (hn'' ▸ V2)) (h a : ℕ) :
    LadASpecPQ εmax (.mid M0 (.last2 M1 V2)) h a :=
  ladASpecPQ_mid εmax M0 _ h a (by rw [hh]; exact ladASpecPQ_last2 εmax M1 V2 M0.A' hn'' hF)

/-- The deployed shape `.mid M0 (.last2 M1 V2)`: unconditional spec from N3's `FinASpecUPQ`. -/
theorem ladASpecUPQ_mid_last2 {WI : WtIface E2} (εmax : ℝ≥0∞) {n ℓ h₁ ℓ' n'' ℓ'' ks : ℕ}
    (M0 : MidLvS E2 WI n ℓ (2 ^ h₁) ℓ') (M1 : MidLvPQ WI (2 ^ h₁) ℓ' n'' ℓ'' ks) (V2 : FinPQ WI n'' ℓ'' ks)
    (hh : M0.ht = h₁) (hn'' : n'' = 2 ^ M1.ht) (hF : FinASpecUPQ εmax (hn'' ▸ V2)) (h a : ℕ) :
    LadASpecUPQ εmax (.mid M0 (.last2 M1 V2)) h a :=
  ladASpecUPQ_mid εmax M0 _ h a (by rw [hh]; exact ladASpecUPQ_last2 εmax M1 V2 M0.A' hn'' hF)

end Comp

/-! ### P10: the seams for `whirPQ` -/

section Seams

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Subfield32.Deployed
open Lvm6.Params17BS
open Lvm6.PQFields
open scoped ENNReal

/-- **P10a**: `ComposeDoom` (`openASpecDB`'s proof: `openASpecLS` + `hholdDB`, with `ladPQP`). -/
theorem composeDoom (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : ComposeDoom lad := by
  intro hS hok hst cl hma
  obtain ⟨hi, hdom, hd, hword, hWOK⟩ := hst
  have hw : lad.WOK (w₀B cl) := by rw [hWOK]; exact ⟨rfl, hma⟩
  obtain ⟨S⟩ := hS hok (w₀B cl) cl.2 hw
  have hB : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
  have hi1 : lad.i + 1 = 1 := by rw [hi]; exact hB
  have hi0 : lad.i = 0 := by omega
  refine ⟨S.mono (fun h hp ↦ ⟨by rw [hi1]; exact hp.1, by rw [hi0]; exact hp.2.1, ?_⟩) (fun _ _ hp ↦ hp) le_rfl⟩
  rw [hdom, hword, hd]
  intro U hU hag _ hWU
  exact hp.2.2 (decDB U) ⟨U, ⟨hU, hag⟩, rfl⟩ (hholdDB cl (commits h) U hU hag hWU)

/-- **P10b**: `ComposeGood` (`openGoodA_B`'s proof with `ladPQP`). -/
theorem composeGood (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : ComposeGood lad := by
  intro hS hok hst cl
  have hB : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
  have hi1 : lad.i + 1 = 1 := by rw [hst.1]; exact hB
  have hi0 : lad.i = 0 := by omega
  refine ⟨ASpecFam.atLen fun N ↦ ?_⟩
  have hR : ∀ θ h₀ σs₀ l σs b,
      ((commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (25, wd0, Wc)) ∧
        h₀.length = N) →
      AReachθ θ (whirPQ lad cl) h₀ σs₀ l σs → (whirPQ lad cl).after l = some (.ret b) →
      (whirPQ lad cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun _ h₀ _ l _ b hp _ ha ↦ by
      refine ⟨by rw [← hp.2.2]; simpa using ha, ?_⟩
      rw [← hp.2.2]; simpa [hi1] using hp.1
  exact (((hS hok (w₀B cl) cl.2 N).some).traceAnd
    (fun b h ↦ (whirPQ lad cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1)
    (fun θ h₀ σs₀ l σs b hp hr ha ↦ hR θ h₀ σs₀ l σs b hp hr ha)).mono
    (fun _ hp ↦ ⟨by rw [hi1]; exact hp.1.1, by simpa [hi0] using hp.1.2, hp.2⟩)
    (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl

end Seams

end Lvm6.Whir.PQ


end

-- ===== module ProofsX =====
section

/-!
# CN-PX: P14, the chain composition of the PQ descent (draft statements included until merged)
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ

open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal



section MidV
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
section Steps

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

/-- The leader's `mid_step` with the next level's index, domain, degree, word and admitted weights given as
values (for a level above a `LadPQ`, whose projections are not a `LadS`'s). Proof: `mid_step`'s, verbatim. -/
theorem mid_step_v (I : Array RecursionFast.Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' nO lo : ℕ}
    (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (ri : ℕ) (rdom : Fin n' ↪ E2) (rdg : ℕ)
    (rword : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → Wd E2 n' (0 + ℓ')) (rWOK : WI.Wt (0 + ℓ') → Prop) {a : ℕ}
    (hok : MidOKS εmax M a ri rdom rdg rWOK)
    (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j))
    (hd1 : 1 ≤ M.L.d) (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (hw : M.WOK w) (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rword (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rdg U)
    (hUa : M.A' ≤ (agree rdom U (rword (cs.take (ri + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
    (hM : ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧
      Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L M.L.d nO U₀ ∧
      Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨-, htb⟩ := htf
  rw [hok.den_wGlue w hw rs o] at hUw
  have hi : ri + 1 = M.i + 2 := by rw [hok.hi']
  rw [hi, hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq0, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc

end Steps
end MidV

/-! ## P14: the chain composition -/

section ChainProof

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Params17BS

/-- **P14**: `ChainComposePQ` (the leader's `chainDB`, with `x2` and `MidStepPQ` for the two named levels). -/
theorem chainComposePQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n' ℓ' ks)
    (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR) (lay : X2Lay) (d2 : ℕ) :
    ChainComposePQ M1 V2 x2 lay d2 := by
  intro hok hdom1 hd1 hmid hx2 I Lv n₀ b s₀ cl hma cs l hs hM
  obtain ⟨⟨-, k0⟩, ⟨-, k1⟩, -⟩ := hok
  have k0 := k0 rfl
  have k1 := k1 rfl
  have hw0 : Lvm6.Subfield32.XB.midB0.WOK (Lvm6.Subfield32.Deployed.w₀B cl) :=
    ⟨rfl, Lvm6.Subfield32.Deployed.MA_w₀B cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hfs⟩ := hs1
  obtain ⟨bo, m1, m2, em, hinn, -, hsnd, γv, rv, m3, m4, m5, em2, hγ, hrv, hGG, hΘ⟩ := hfs
  obtain ⟨hb, hM⟩ := hM
  obtain ⟨hsys, hg1, hg0⟩ := hM rs0 o0 l1 rs1 o1 l2 ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩
    ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
  obtain ⟨S, hS, hSc, hIn⟩ := hsys _ _ bo γv rv ⟨m1, m3, m4, m5, by rw [em, em2], hinn, hγ, hrv⟩ hΘ
  obtain ⟨D, P, hnm, -, hClF, hnz, hmul⟩ := hGG rv S hS hSc
  have hw1 := k0.base.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have hden := hsnd hw2 D P hnm hClF
  obtain ⟨hR2, hI2, hO2, hF2⟩ := hx2 I s₀ _ S _ hIn hIn.1 hSc hnz D P (V2.N.nm_bd _ _ _ D P hnm).1 (V2.N.nm_bd _ _ _ D P hnm).2 hmul
  have g1 : Agree s₀ (lvRunPQ I x2 Lv s₀ 1) b := fun x hx hxb ↦ hF2 x hx (lt_of_lt_of_le hxb hb)
  obtain ⟨U1, hU1, hA1, hW1, hR1, hI1, hO1, hF1⟩ := hmid I (Lv 1) (lvRunPQ I x2 Lv s₀ 1) b k1 hdom1 hd1 _ _ cs
    hw1 rs1 o1 hG1 htf1 D P hnm hden (hg1 _ hR2 g1 hI2)
  have g2 : Agree s₀ (lvRunPQ I x2 Lv s₀ 2) b := g1.step hF1
  obtain ⟨U0, hU0, hA0, hW0, hR0, hI0, hO0, -⟩ := mid_step_v I 0 (Lv 0) (lvRunPQ I x2 Lv s₀ 2)
    Lvm6.Subfield32.XB.midB0 _ _ _ _ _ k0.base (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (15 + 1) - 1 + 6; norm_num)
    (Lvm6.Subfield32.Deployed.w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1 hW1 (hg0 U1 hR1 g2 hI1)
  rw [Lvm6.Subfield32.XB.midB0_word_take cs] at hA0
  refine ⟨U0, hU0, ?_, hW0, ?_, ?_, ?_⟩
  · have e : (Lvm6.Subfield32.XB.midB0.L.dom) = Lvm6.Subfield32.Deployed.domE 25 (by norm_num) := rfl
    rw [← e]
    exact hA0
  · exact hR0
  · exact hI0
  · exact hO0.trans (hO1.trans hO2)

end ChainProof

end Lvm6.Whir.PQ


end

-- ===== module PQSeamsD =====
section

/-!
# H-PQ2 integration (CN-INT): the deployed opening seams and the level-2 chain

For the deployed H-PQ2 ladder `ladPQD M1 V2 = .mid midB0L (.last2 M1 V2)` (level 0 the leader's `midB0L`,
level 1 `M1 : MidLvPQ`, level 2 `V2 : FinPQ`; the objects themselves are CN-PD's, so they are parameters here):

* `sameTop_D`: level 0 is the leader's (`SameTop`, by `rfl`).
* `ladOK_D`: P19's ladder hypotheses reduce to the last two levels: level 0's `.mid` case is the leader's
  `midB0L_ok_mchg` (proved at H-PQ2's ledger), given `M1`'s index, domain, degree and admitted weights.
* `seamDoom_D`, `seamGood_D`: the doom and good-history seams for `whirPQ (ladPQD M1 V2)`, from the ladder
  hypotheses alone (P5-P10 compositions, P7/P8 proved for every `V`).
* `chain_D`: `ChainPQF` with the machine facts `MachPQ`, from the ladder hypotheses, `M1`'s domain and degree and
  P13's machine step `X2StepF` (P11's `midStepPQ` is proved); `chain_D_solveK`: the same from P13's `SolveSpecK`
  when `post = id`.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Int

open Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters LeanVM.Protocol.Compile
open scoped ENNReal

/-- **The deployed H-PQ2 ladder**: the leader's level 0 `midB0` (`= midB0L`), then the named last two levels. -/
noncomputable abbrev ladPQD {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6) :=
  LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2)

variable {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
  (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)

/-- Level 0 of the deployed ladder is the leader's. -/
theorem sameTop_D : SameTop (ladPQD M1 V2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [LadPQ.i, LadPQ.dom, LadPQ.d, LadPQ.word, LadPQ.WOK, Lvm6.Whir.LadS.i, Lvm6.Whir.LadS.dom,
      Lvm6.Whir.LadS.d, Lvm6.Whir.LadS.word, Lvm6.Whir.LadS.WOK, Lvm6.Subfield32.Deployed.ladB,
      Lvm6.Subfield32.XB.midB0]

/-- Level 0's height and agreement end (where level 1's hypotheses sit). -/
theorem midB0_ht_A' : Lvm6.Subfield32.XB.midB0.ht = 24 ∧ Lvm6.Subfield32.XB.midB0.A' = 270139 - 4 :=
  ⟨rfl, rfl⟩

/-- **P19, reduced to the last two levels.** Level 0's MCHG case is `midB0L_ok_mchg` (the leader's, proved at
H-PQ2's tree-2 ledger); it needs `M1` to present the leader's level-1 interface (index 1, domain `domE 22`, degree
`2^12 − 1 + 4`, admitted weights `wokE 12 4`). The last two levels' hypotheses `h2` are at level 0's height `22`
and end `270139 − 4` (`midB0_ht_A'`). -/
theorem ladOK_D (hi : M1.i = 1) (hdom : M1.L.dom = Lvm6.Subfield32.Deployed.domE 24 (by norm_num))
    (hd : M1.L.d = 2 ^ 12 - 1 + 4) (hW : M1.WOK = Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2 : LadOKPQ Lvm6.Params17BS.εIB_enn (LadPQ.last2 M1 V2 : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) (0 + 4))
      24 (270139 - 4)) :
    LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 25 (1498785 - 6) := by
  refine ⟨⟨rfl, fun _ ↦ ?_⟩, ?_⟩
  swap
  · rw [midB0_ht_A'.1, midB0_ht_A'.2]; exact h2
  simp only [LadPQ.i, LadPQ.dom, LadPQ.d, LadPQ.WOK, hi, hdom, hd, hW]
  exact Lvm6.Subfield32.Deployed.midB0L_ok_mchg

/-- **The doom seam for the deployed PQ opening** (`openASpecDB`'s shape), from the ladder hypotheses. -/
theorem seamDoom_D (hn : n'' = 2 ^ M1.ht)
    (hok : LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 25 (1498785 - 6)) :
    SeamDoom (whirPQ (ladPQD M1 V2)) :=
  composeDoom (ladPQD M1 V2)
    (ladASpecPQ_mid_last2 Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.XB.midB0 M1 V2 rfl hn
      (finASpecPQ Lvm6.Params17BS.εIB_enn (hn ▸ V2)) 25 (1498785 - 6))
    hok (sameTop_D M1 V2)

/-- **The good-history seam for the deployed PQ opening** (`openGoodA_B`'s shape, good history `GWPQ`). -/
theorem seamGood_D (hn : n'' = 2 ^ M1.ht)
    (hok : LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 25 (1498785 - 6)) :
    SeamGood (whirPQ (ladPQD M1 V2)) (GWPQ (ladPQD M1 V2)) :=
  composeGood (ladPQD M1 V2)
    (ladASpecUPQ_mid_last2 Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.XB.midB0 M1 V2 rfl hn
      (finASpecUPQ Lvm6.Params17BS.εIB_enn (hn ▸ V2)) 25 (1498785 - 6))
    hok (sameTop_D M1 V2)

/-- **The level-2 chain for the deployed ladder** (`chainDB`'s conclusion, `ChainPQF`), with machine facts
`MachPQ`: from the ladder hypotheses, `M1`'s domain and degree, and P13's machine step (P11 is `midStepPQ`). -/
theorem chain_D (x2 : Lvm.X.XIR) (lay : X2Lay) (d2 : ℕ)
    (hok : LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 25 (1498785 - 6))
    (hdom1 : ∀ j, M1.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (hd1 : 1 ≤ M1.L.d)
    (hx2 : ∀ I, X2StepF I x2 lay.L2 d2 (2 * 2 ^ ℓ'') lay.lo V2 (In2PQ V2 lay)) :
    ChainPQF (ladPQD M1 V2) x2 (MachPQ M1 V2 x2 lay d2) :=
  chainComposePQ M1 V2 x2 lay d2 hok hdom1 hd1
    (fun I L s lo ↦ midStepPQ I 1 L s (2 * 2 ^ 4) lo M1 V2 Lvm6.Subfield32.XB.midB0.A') hx2

/-- `chain_D` from P13's `K`-level machine statement `SolveSpecK`, for a named array with `post = id`. -/
theorem chain_D_solveK (x2 : Lvm.X.XIR) (lay : X2Lay) (d2 : ℕ)
    (hok : LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 25 (1498785 - 6))
    (hdom1 : ∀ j, M1.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (hd1 : 1 ≤ M1.L.d)
    (hpost : V2.N.post = id) (hdc : V2.N.dc + V2.N.r₀ ≤ d2)
    (hS : SolveSpecK x2 lay V2.N.Θ (2 * 2 ^ (0 + ℓ'')) d2) :
    ChainPQF (ladPQD M1 V2) x2 (MachPQ M1 V2 x2 lay d2) :=
  chain_D M1 V2 x2 lay d2 hok hdom1 hd1 fun I ↦
    x2StepF_of_solveK I x2 lay d2 (2 * 2 ^ ℓ'') V2 hpost hdc hS

end Lvm6.Whir.PQ.Int


end

-- ===== module PQSpine =====
section

/-!
# H-PQ2 integration (CN-INT): the six-checkpoint spine over a level-2 opening `Pw`

`KBB.Four.rest`/`prog`/`adaptive` (`SixCheckpointAdaptive`) with the leader's opening `whirPB` replaced by any
`Pw`, its two seams (`SeamDoom Pw`, `SeamGood Pw G`) taken in place of the leader's `openASpecDB` / `openGoodA_B`,
and the post's good-history predicate `GWB` replaced by `G` (`RGBG G`; `RGBG GWB = RGB`). The proofs are the
leader's, verbatim up to these substitutions. `adaptivePQ` instantiates it at the deployed PQ ladder.
-/

set_option autoImplicit false

namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed Lvm6.Whir
open scoped ENNReal

/-- `KBB.Four.rest` with the level-2 opening `Pw` in place of `whirPB`. -/
noncomputable def restW (Pw : StackClaim6 → VerifierProgram Bool) (Ti : TInst6) (x : Hdr) (y : E2)
    (c0 c1 : StackClaim6) : VerifierProgram Bool :=
  openingPhase Ti x y >>= fun o ↦
    ringPhaseB P17B o.1 (c0 :: c1 :: o.2) >>= fun cl ↦ Pw cl

/-- `KBB.Four.prog` with the level-2 opening `Pw` in place of `whirPB`. -/
noncomputable def progW (Pw : StackClaim6 → VerifierProgram Bool) (Ti : TInst6) (bytes : List UInt8) :
    VerifierProgram Bool :=
  e2Read >>= fun y ↦ commitB >>= fun c ↦ restW Pw Ti (hdrView P17B bytes) y c.1 c.2

/-- `RGB` with the opening's good history `G` in place of `GWB`. -/
def RGBG (G : StackClaim6 → List Ev → Prop) (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    G cl h

/-- Control: at the leader's opening the generalized program is the leader's. -/
theorem progW_whirPB : progW whirPB = prog := rfl

/-- Control: at the leader's good history the generalized post is the leader's. -/
theorem RGBG_GWB : RGBG GWB = RGB := rfl

private def firstTreeW (h : List Ev) : Prop :=
  ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc)

private theorem firstTreeW_append {h₀ l : List Ev} (hl : commits l = []) (h : firstTreeW h₀) : firstTreeW (h₀ ++ l) := by
  obtain ⟨wd0, Wc, hc⟩ := h
  refine ⟨wd0, Wc, ?_⟩
  rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc

private noncomputable def liftFollowsW {α : Type} {p : VerifierProgram α} {os : List Op}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ℝ≥0∞}
    (hF : Follows p os) (ho : noOpnB os = true) (S : Spec p Pre Post εmax 0 0) :
    ASpecFam p Pre Post εmax :=
  ASpecFam.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S

private noncomputable def commitPinnedW :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧
        firstTreeW h ∧ Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ firstTreeW h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W, b, x, ds, y, y', rfl, -, -⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨64, W, ?_⟩
    simp [VerifierProgram.commits_app, hp, commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2⟩) le_rfl le_rfl le_rfl


open Classical in
noncomputable def doomAdaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (hDm : Lvm6.Whir.PQ.SeamDoom Pw) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1) (fun h ↦ JTB c0 c1 h ∧ firstTreeW h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn :=
  ((liftFollowsW (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((phaseSpec Ti hok hlay hc x y c0 c1).frame firstTreeW
      (fun _ _ hr hj ↦ firstTreeW_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦
  if hm : maLength o then
    ((liftFollowsW (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ firstTreeW h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]; exact hj.2.1,
              firstTreeW_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, fun c hc' ↦ hst c (by simp [hc'])⟩⟩,
          ⟨hp.1.1.2.1, hp.1.1.2.2.1, hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (hDm cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1, hp.2.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl

open Classical in
noncomputable def foundAdaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hGd : Lvm6.Whir.PQ.SeamGood Pw G) (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6)
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1) (fun h ↦ foundT Ti x c0 c1 h ∧ firstTreeW h)
      (fun b h ↦ b = true → found Ti x h ∧ RGBG G h) Params17BS.εIB_enn :=
  (liftFollowsW (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).frame firstTreeW
      (fun _ _ hr hj ↦ firstTreeW_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).bind' fun o ↦
  if hm : maLength o then
    ((liftFollowsW (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ foundT Ti x c0 c1 h ∧ firstTreeW h)
          fun h₀ l hr hj ↦ ⟨foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            firstTreeW_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      ((hGd cl).some.frameAll
        (fun h ↦ found Ti x h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l h ↦ ⟨found_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨⟨hp.2.1.2.1, hp.2.2⟩, hp.2.1.1, hp.1.1, fun q hq hcl ↦
          (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl

noncomputable def restAdaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hDm : Lvm6.Whir.PQ.SeamDoom Pw) (hGd : Lvm6.Whir.PQ.SeamGood Pw G) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1)
      (fun h ↦ IDBc.pinned h ∧ (commits h).length = 1 ∧ firstTreeW h ∧ TiedB c0 c1 h)
      (fun b h ↦ b = true → found Ti x h ∧ RGBG G h) Params17BS.εIB_enn := by
  classical
  refine (ASpecFam.exPre (ι := Bool) (Pre := casePre (fun h ↦ foundT Ti x c0 c1 h ∧ firstTreeW h)
    (fun h ↦ JTB c0 c1 h ∧ firstTreeW h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomAdaptiveW Pw hDm Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun _ _ hb ht ↦ by simp [hb] at ht) le_rfl
    · exact foundAdaptiveW Pw G hGd Ti x y c0 c1 h0 h1
  · by_cases hf : found Ti x h
    · exact ⟨true,⟨hf,hp.2.1,hp.2.2.2⟩,hp.2.2.1⟩
    · exact ⟨false,⟨hp.1,hp.2.1,hp.2.2.2⟩,hp.2.2.1,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩

open Classical in
noncomputable def adaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hDm : Lvm6.Whir.PQ.SeamDoom Pw) (hGd : Lvm6.Whir.PQ.SeamGood Pw G) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (bytes : List UInt8) :
    ASpecFam (progW Pw Ti bytes) (fun h ↦ h = [])
      (fun b h ↦ b = true → found Ti (hdrView P17B bytes) h ∧ RGBG G h) Params17BS.εIB_enn :=
  (liftFollowsW Ty.fp_e2Read.follows rfl
    ((e2ReadSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
      (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)).bind' fun y ↦
  (liftFollowsW commitB_follows commitNoOpen
    ((commitPinnedW.retInv (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) commitB_ma.ret).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl)).bind' fun c ↦
  if hm : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
    (restAdaptiveW Pw G hDm hGd Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl


/-! ### The non-adaptive spine (`KBB.Four.chain`), for `KBcompactG`'s non-adaptive `Spec`

`KBcompactG` (the B branch's `KCert` inside `K3`, whose `εB` enters `εFSMchg`) takes a non-adaptive `Spec` of the
program. The PQ interface states only the adaptive seams, so the non-adaptive ones are named here
(`SeamDoomS`, `SeamGoodS`: `openSpecDB`'s and `openGood_B`'s statements over `Pw`); the leader meets them. -/

/-- **The non-adaptive doom seam** (`openSpecDB`'s statement over `Pw`). -/
def SeamDoomS (Pw : StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ cl : StackClaim6, MA 22 (w₀B cl).2 → Nonempty (Spec (Pw cl)
    (fun h ↦ (commits h).length = 1 ∧ Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
    (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn 0 0)

/-- **The non-adaptive good-history seam** (`openGood_B`'s statement over `Pw` and `G`). -/
def SeamGoodS (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop) : Prop :=
  ∀ cl : StackClaim6, Nonempty (Spec (Pw cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → G cl h) Lvm6.Params17BS.εIB_enn 0 0)

/-- Control: the leader meets the non-adaptive doom seam. -/
theorem seamDoomS_leader : SeamDoomS whirPB := fun cl hma ↦ openSpecDB cl hma

/-- Control: the leader meets the non-adaptive good-history seam. -/
theorem seamGoodS_leader : SeamGoodS whirPB GWB := fun cl ↦ openGood_B cl

open Classical in
noncomputable def doomRestW (Pw : StackClaim6 → VerifierProgram Bool) (hDm : SeamDoomS Pw) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (restW Pw Ti x y c0 c1) (fun h ↦ JTB c0 c1 h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  ((phaseSpec Ti hok hlay hc x y c0 c1).retInv maLength (phaseMA Ti x y).ret).bind' fun o ↦
  if hm : maLength o then
    (((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, fun c hc' ↦ hst c (by simp [hc'])⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (hDm cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
noncomputable def foundRestW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hGd : SeamGoodS Pw G) (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6)
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (restW Pw Ti x y c0 c1) (foundT Ti x c0 c1)
      (fun b h ↦ b = true → found Ti x h ∧ RGBG G h) Params17BS.εIB_enn 0 0 :=
  ((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).retInv maLength (phaseMA Ti x y).ret).bind' fun o ↦
  if hm : maLength o then
    (((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (foundT Ti x c0 c1) fun h₀ l hr hj ↦ foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((hGd cl).some.frame
        (fun h ↦ found Ti x h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨found_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def restSpecW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hDm : SeamDoomS Pw) (hGd : SeamGoodS Pw G) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (restW Pw Ti x y c0 c1) (JTB c0 c1) (fun b h ↦ b = true → found Ti x h ∧ RGBG G h)
      Params17BS.εIB_enn 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (foundT Ti x c0 c1)
    (fun h ↦ JTB c0 c1 h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomRestW Pw hDm Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h) (fun _ _ hb ht ↦ by
        simp [hb] at ht) le_rfl le_rfl le_rfl
    · exact foundRestW Pw G hGd Ti x y c0 c1 h0 h1
  · by_cases hf : found Ti x h
    · exact ⟨true,hf,hp.2.1,hp.2.2⟩
    · exact ⟨false,hp,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩

open Classical in
noncomputable def chainW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hDm : SeamDoomS Pw) (hGd : SeamGoodS Pw G) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (bytes : List UInt8) :
    Spec (progW Pw Ti bytes) (fun h ↦ h = [])
      (fun b h ↦ b = true → found Ti (hdrView P17B bytes) h ∧ RGBG G h) Params17BS.εIB_enn 0 0 :=
  ((e2ReadSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
    (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun y ↦
  ((commitSpecB.retInv (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) commitB_ma.ret).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
  if hm : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
    (restSpecW Pw G hDm hGd Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

/-- Control: at the leader's opening and seams, `chainW` is the leader's `chain`. -/
theorem chainW_leader (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (bytes : List UInt8) :
    chainW whirPB GWB seamDoomS_leader seamGoodS_leader Ti hok hlay hc bytes = chain Ti hok hlay hc bytes := rfl

/-- **The adaptive spec of the deployed H-PQ2 program** `progW (whirPQ (ladPQD M1 V2))`: the leader's spine with
the PQ seams, from the ladder hypotheses alone (`n'' = 2^{M1.ht}` and P19's `LadOKPQ`). -/
noncomputable def adaptivePQ {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) (hn : n'' = 2 ^ M1.ht)
    (hok : Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.Int.ladPQD M1 V2) 25 (1498785 - 6))
    (Ti : TInst6) (hok' : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti) (bytes : List UInt8) :
    ASpecFam (progW (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)) Ti bytes) (fun h ↦ h = [])
      (fun b h ↦ b = true → found Ti (hdrView P17B bytes) h ∧
        RGBG (Lvm6.Whir.PQ.GWPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)) h) Params17BS.εIB_enn :=
  adaptiveW _ _ (Lvm6.Whir.PQ.Int.seamDoom_D M1 V2 hn hok) (Lvm6.Whir.PQ.Int.seamGood_D M1 V2 hn hok)
    Ti hok' hlay hc bytes

/-- Control: at the leader's opening and seams, `adaptiveW` is the leader's `adaptive`. -/
theorem adaptiveW_leader (hL : LadBOkMchg) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hc : PhB.ComRegOk Ti) (bytes : List UInt8) :
    adaptiveW whirPB GWB (Lvm6.Whir.PQ.seamDoom_leader hL) (Lvm6.Whir.PQ.seamGood_leader hL) Ti hok hlay hc bytes =
      adaptive hL Ti hok hlay hc bytes := rfl

end Lvm6.KBB.Four


end

-- ===== module PQCert =====
section

/-!
# H-PQ2 integration (CN-INT): the generic top-level certificate

`certifiedPQG` is `CombinedCert.certifiedCompactG` abstracted over the shape-B verifier `VS`, the extractor's
decoder `decB`, the good-history predicate `G` (leader: `RGB`) and the submission `S`; the shape-B replay and
descent (the format/front/twin/extractor layers, `descendsBC` in the leader) is the named obligation `ReplayB`.
`certifiedCompact_ofPQG` re-derives the leader's certificate from it (non-vacuity control).
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Int.Top

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
theorem extractB_PQ (VS : SProg) (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h) :
    Rel (accV (VScU3 VS) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, y, hS, hKids⟩ := hE
  obtain ⟨hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact KBB.Four.node hB VS vk c hc hvk hb hS hKids

private theorem εIB_add_εL6_lt_one' : Params17BS.εIB + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB, εL6]
  norm_num

private theorem εIB_lt_one' : Params17BS.εIB < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB]
  norm_num


set_option maxRecDepth 4000 in
/-- Abstracted over `P` so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactPQ (VS : SProg) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VS) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one'
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_PQ VS hB vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))

set_option maxRecDepth 4000 in
/-- Unified MCHG + P17 knowledge certificate (`KCertMchg`) for the deployed two-shape union scheme. -/
noncomputable def KMcompactPQ (VS : SProg) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ x, ASpecFam (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCertMchg (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3
      (Rel (accV (VScU3 VS) vk)) :=
  { K0 := K3 hB VS P (ok₂ vk) vk (KBcompactPQ VS G P SI hF hB vk)
    εM := Params17BS.εIB
    εM_lt_one := by rw [← NNReal.coe_lt_coe]; push_cast [Params17BS.εIB]; norm_num
    PostM := fun x b h => b = true →
      Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h
    specM := fun x _ hmx => by
      have hxb : isBH x = true := by
        unfold mode3 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
      have hP : (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).P x = P x := by
        show (if isBH x = true then P x else _) = _; rw [hxb]; rfl
      rw [hP]
      exact hSIM x
    extM := fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
    extractM := fun {c x h_act h_rep} hpre _ hmx hsnq hpost => by
      have hxb : isBH x = true := by
        unfold mode3 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
      have hok0 : (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).ok c x = true :=
        (Bool.and_eq_true _ _ |>.mp hpre).1
      have hok : ok₂ vk c x = true := by
        change (if isBH x = true then ok₂ vk c x else _) = true at hok0
        rwa [hxb, ite_eq_left rfl] at hok0
      have hE_act : Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_act :=
        (Lvm6.BipBridge.SameNQ.found_iff (hdrView P17B x) hsnq).mpr (hpost rfl).1
      exact extractB_PQ VS hB vk hok hE_act
    capOffs := Lvm6.offsF
    capN := Lvm6.capNF
    capOffs_le := Lvm6.offsF_le
    capN_le := by decide
    capsOK := Lvm6.BipBridge.capsOK_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF
    capsMchg := Lvm6.BipBridge.capsMchg_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF }


/-- **The shape-B replay and descent obligation** (for H-PQ2: the format, front, twin and extractor layers): an
accepting run of `VS` on a short proof `π` (with no full-bad log) gives a raw shape-B proof `raw` accepted by the
MCHG verifier of `schemeBU … P`, whose header key `π` carries off the domain, such that every MCHG extraction
`(x, h)` of `raw` whose replayed history `h_rep` is good (`found ∧ G`) is what the extractor `EXU2C … decB`
returns in the domain: the witness `witOfB (hdrView P17B x) (pick6 IDB h)`. -/
def ReplayB (VS : SProg) (decB : XIR) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ (hB : V.staticOk6 V.base6 = true) vk L c π, isS π = true → (VS vk c π).runLog L = some true → ¬ FullBad L →
    ∃ raw : Proof, Cert.isB raw = true ∧
      (VBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true ∧
      (¬ W.InDomW c π L → hdrKey6C π = X.hdrKey6 raw) ∧
      ∀ x h h_rep, ExBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg)
          (fun _ x h => (x, h)) c raw L = some (x, h) →
        SameNQ h h_rep → (Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_rep ∧ G h_rep) → W.InDomW c π L →
        EXU2C (accV (VScU3 VS)) DD decB c π L =
          some (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))

set_option maxRecDepth 4000 in
/-- **Generic end-to-end `CertificateR`** for a two-shape submission `S` whose shape-B verifier is `VS`, whose
extractor's decoder is `decB`, whose shape-B program is `P` with post `found ∧ G`. The leader's
`certifiedCompactG` is the instance `VS = VSBcompact`, `decB = decBOfC frontAllBC descBcC`, `G = RGB`
(`certifiedCompact_ofPQG`); H-PQ2 instantiates it at its own verifier, decoder and `G = RGBG (GWPQ lad)`.

The hypotheses:
* `hS`: `S` is the two-shape submission of `VS` and `decB` (the leader's `submissionCompact_eq`);
* `hComp`, `hSize`: the extractor program computes `EXU2C` and fits `progCap` (`computesU2C`, `sizeU2C`);
* `hqVS`, `VS_off`: `VS`'s query bound and its off-guard value (`queries_VSBcompact`, `VSBcompact_off`);
* `hSIB`, `hSIBM`: the non-adaptive and adaptive specs of `P` (`SIB`, `SIBMchg`; for H-PQ2 `chainW`/`adaptiveW`);
* `hF`, `hProgAll`: `P` follows the leader's schedule and meets MCHG's program conditions;
* `hRepB`: the shape-B replay and descent (`ReplayB`; the leader's is `repB_leader`). -/
theorem certifiedPQG (S : Submission) (VS : SProg) (decB : XIR) (G : List Ev → Prop)
    (P : List UInt8 → VerifierProgram Bool)
    (hS : S = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp : Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize : (extXU2C DD decB).body.size ≤ progCap)
    (hqVS : ∀ H vk c π, ((VS vk c π).queries H).length ≤ qVlvm)
    (VS_off : ¬ V.guard6 = true → VS = W.VSoff)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIBM : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      ASpecFam (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hProgAll : ∀ (hB : V.staticOk6 V.base6 = true) vk,
      MchgProgOK (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3)
    (hRepB : ReplayB VS decB G P) :
    CertificateR XB.declared6B S := by
  rw [hS]
  set EX := EXU2C (accV (VScU3 VS)) DD decB
  set extX := extXU2C DD decB
  have hq : ∀ H vk c π, isS π = true → ((VScU3 VS vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 VS hqVS H vk c π
  have hc : Computes extX EX XB.fuel6B := hComp
  have hsz : extX.body.size ≤ progCap := hSize
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU2C _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · by_cases hg : V.guard6 = true
    · set KBc := KBcompactPQ VS G P (hSIB hg) hF hg vk
      set KM := KMcompactPQ VS G P (hSIB hg) (hSIBM hg) hF hg vk
      have hε : εFSMchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold εFSMchg
        have he1 : KM.K0.ε = 0 := by
          show max (K0 hg VS vk).ε KBc.ε = 0
          rw [K0_ε_eq hg VS vk, show KBc.ε = 0 from rfl, max_self]
        have he2 : KM.K0.εB = Params17BS.εIB := by
          show max (K0 hg VS vk).εB KBc.εB = _
          rw [K0_εB_eq hg VS vk, show KBc.εB = Params17BS.εIB + 0 from rfl,
            add_zero, max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast [εI6, Params17BS.εIB]; norm_num)]
          exact add_zero _
        have heM : KM.εM = Params17BS.εIB := rfl
        rw [he1, he2, heM, zero_add, max_self]
        refine max_le ?_ (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
        rw [← NNReal.coe_le_coe]
        push_cast [Params17BS.εIB, fullBadCount]
        norm_num
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      have hNoFS := noMerkleFS_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
      have hProg := hProgAll hg vk
      have hTag0 := commitsTagOK0_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
      change KS (Rel ((submissionOf (VScU3 VS) EX extX).acc vk))
        (Vwith (VScU3 VS) vk) EX
        (submissionOf (VScU3 VS) EX extX).ε
        qVlvm
      rw [submissionOf_acc, submissionOf_ε]
      refine ks_of_kcert_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hε
        (fun H c π => V_queries_le (VScU3 VS) H (hq H) vk c π) ?_
      intro L c π _ hoff hμ hacc
      obtain ⟨hbm, -, -⟩ := muMchg_lt_one (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 hoff hμ
      have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
      have hp17 : ¬ BadP17 L := fun h => hbm (Or.inr (Or.inl h))
      cases hS : isS π
      · obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 VS) vk c π hS hacc
        exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
      · rw [V_S (VScU3 VS) vk c π hS] at hacc
        cases hb : isB π
        · rw [VScU3_not_isB VS vk c π hb] at hacc
          obtain ⟨hszπ, haccP17⟩ := VSc6_replays hg vk c π L hacc
          let raw := π.extract 0 rawBytes
          have hbRaw : isB raw = false := by
            have h7 : 7 < rawBytes := by decide
            have h7π : 7 < π.size := by rw [hszπ]; decide
            have h7ex : 7 < (π.data.extract 0 rawBytes).size := by
              rw [Array.size_extract]
              change 7 < min rawBytes π.size - 0
              omega
            unfold isB at hb ⊢
            rw [show raw.data = π.data.extract 0 rawBytes from ByteArray.data_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7ex, Option.getD_some,
              Array.getElem_extract]
            simp only [Nat.zero_add]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7π, Option.getD_some] at hb
            exact hb
          have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
            rw [VBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) c raw hbRaw]
            exact haccP17
          obtain ⟨x, h, hpre, -, hEx, hcase⟩ :=
            final_good_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            (ExBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
              (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hbRaw).symm.trans
              (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
          have hxb : isBH x = false := by
            rw [(ExBip_hdr hp).1, show V.hdrLen (toV P17) = 824 from rfl, isBH_take raw 824 (by norm_num)]
            exact hbRaw
          have hmx : mode3 x = .tag228 := by simp [mode3, hxb]
          rcases hcase with ⟨_, hr, ha, hBd, hBp, hDp⟩ | ⟨hmchg, _⟩
          · have hok3 : (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)).ok c x = true :=
              (Bool.and_eq_true _ _ |>.mp hpre).1
            have hR : Rel (accV (VScU3 VS) vk) c (KM.K0.ext c x h) :=
              KM.K0.extract hok3 hr ha hBd hBp hDp
            rw [show KM.K0 = K3 hg VS P (ok₂ vk) vk KBc from rfl,
                K3_ext_off hg VS P (ok₂ vk) vk KBc c x h hxb] at hR
            by_cases hD : W.InDomW c π L
            · have hG : X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h := by
                change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).Reachable h at hr
                change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).after h = some (.ret true) at ha
                change ¬ (if isBH x = true then _ else (K0 hg VS vk).B x h) at hBd
                rw [hxb] at hr ha hBd
                simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
                have hD0 : (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h := by
                  by_contra hD0; exact hBd (Or.inl hD0)
                exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
                  (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
              obtain ⟨hI, hO, hH⟩ := descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hp
                hszπ hD.2.1 hD.2.2 hfb hp17 hG
              have hEq := ex6F_some_memB (accV (VScU3 VS))
                decB (Whir.I6 P17) hS hszπ hD hp hI hO hH
              exact ⟨ExtSpec6F (Whir.I6 P17) c x h, hEq, hR⟩
            · have hkRaw : X.hdrKey6 raw = vk := hdrKey6_of_ExBip hp
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_fallback hszπ).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VS) vk) c w
              rw [show EX c π L = search (accV (VScU3 VS)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
          · rw [hmx] at hmchg; cases hmchg
        · rw [VScU3_isB VS vk c π hb] at hacc
          obtain ⟨raw, hBraw, haccBU, hkeyB, hdescB⟩ := hRepB hg vk L c π hS hacc hfb
          have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
            rw [VBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC c raw hBraw]
            exact haccBU
          obtain ⟨x, h, hpre, hvx, hEx, hcase⟩ :=
            final_good_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp : ExBip (schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk)) (fun _ => .mchg)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            (ExBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC
              (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans
              (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
          have hxb : isBH x = true := by
            rw [(exBip_runB _ _ _ _ hp).1, isBH_take raw 824 (by norm_num)]
            exact hBraw
          have hmx : mode3 x = .mchg := by simp [mode3, hxb]
          rcases hcase with ⟨htag, _⟩ | ⟨_, h_rep, hsnq, hpost⟩
          · rw [hmx] at htag; cases htag
          · have hR : Rel (accV (VScU3 VS) vk) c
                (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) :=
              KM.extractM hpre hvx hmx hsnq hpost
            by_cases hD : W.InDomW c π L
            · exact ⟨_, hdescB x h h_rep hp hsnq (hpost rfl) hD, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk) c x).symm.trans (ExBip_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (exBip_runB _ _ _ _ hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : hdrKey6C π = vk := (hkeyB hD).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VS) vk) c w
              rw [show EX c π L = search (accV (VScU3 VS)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
    · have hoff : VScU3 VS = W.VSoff :=
        Cert.VScU3_off VS hg (VS_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [show (XB.submissionOfB (VScU3 VS) EX extX).δ = 0 from
      submissionOf_δ (VScU3 VS) EX extX]
    exact complete (VScU3 VS) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 VS) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU3 VS) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 VS) EX extX).δ = 0 from
        submissionOf_δ (VScU3 VS) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega


/-! ## The leader instance (non-vacuity control) -/

/-- **The leader's shape-B replay and descent** (`VSBcompact_replays`, `descendsBC`, `hdrTapeBC`, `extEqBC_tape`,
`hdrKey6C_eq_of_front`) is `ReplayB` at `VSBcompact`, `decBOfC frontAllBC descBcC`, `RGB` and `P₂`, from the retired leader's format facts `OpsDBEq`, `LadBtB`, `RegionsB`,
`NDBEq` (false at FORMAT-HPQ2's schedule; CN-FMT). -/
theorem repB_leader (hO : Lvm6.Subfield32.Deployed.OpsDBEq) (hT : Lvm6.KBB.Four.LadBtB)
    (hR : Lvm6.CompactB.RegionsB) (hN0 : Lvm6.Subfield32.XB.NDBEq) (hFk : Lvm6.XB.FillOKB) :
    ReplayB Lvm6.CombinedWire.VSBcompact (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) Lvm6.Subfield32.Snd.RGB P₂ := by
  intro hB vk L c π hS hacc hfb
  obtain ⟨hπsz, front, raw, hexp, -, hBraw, -, hFM, haccBU⟩ :=
    Lvm6.CombinedWire.VSBcompact_replays (V.Φ6 V.base6 hB) L vk c π hacc
  refine ⟨raw, hBraw, haccBU, fun _ ↦ hdrKey6C_eq_of_front hπsz hexp hFM, fun x h h_rep hp hsnq hpost hD ↦ ?_⟩
  obtain ⟨⟨hpin, -⟩, cl, hma, htie, hgw⟩ := hpost
  obtain ⟨hI, hO, hH⟩ := Lvm6.CombinedCert.descendsBC hR hN0 hFk (V.Φ6 V.base6 hB) vk P₂ (ok₂ vk) (followsP₂ hO x)
    ((qlenAll_P₂ hT).q x) hp hsnq hπsz hexp hFM hD hfb hpin hma htie hgw
  have hTape := hdrTapeBC (c := c) (L := L) hπsz hexp hFM (exBip_runB _ _ _ _ hp).1
  exact extEqBC_tape (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD
    (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH

/-- **Control: the leader's certificate through `certifiedPQG`** (from the retired leader's level-2 facts and its
format facts). Every hypothesis of `certifiedPQG` other than `LadBOkMchg`/`FinBSubOK` (inside
`SIBMchg`/`mchgProgOK_scheme3`) and the format facts `OpsDBEq`, `LadBtB`, `RegionsB`, `NDBEq` (false at FORMAT-HPQ2's
schedule) is discharged by the leader's proofs, so `certifiedPQG`'s hypotheses are jointly satisfiable in shape. -/
theorem certifiedCompact_ofPQG (hL : Lvm6.Subfield32.Deployed.LadBOkMchg) (hFS : Lvm6.BipBridge.FinBSubOK)
    (hO : Lvm6.Subfield32.Deployed.OpsDBEq) (hT : Lvm6.KBB.Four.LadBtB)
    (hR : Lvm6.CompactB.RegionsB) (hN0 : Lvm6.Subfield32.XB.NDBEq) (hFk : Lvm6.XB.FillOKB) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  certifiedPQG _ Lvm6.CombinedWire.VSBcompact (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) Lvm6.Subfield32.Snd.RGB
    P₂ Lvm6.CombinedCert.submissionCompact_eq
    (Lvm6.CombinedCert.computesU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact))) Lvm6.CombinedCert.sizeU2C
    Lvm6.CombinedWire.queries_VSBcompact Lvm6.CombinedWire.VSBcompact_off SIB (SIBMchg hL) (followsP₂ hO)
    (fun hB vk ↦ mchgProgOK_scheme3 hFS hO (V.Φ6 V.base6 hB) vk (ok₂ vk)) (repB_leader hO hT hR hN0 hFk)

/-! ## H-PQ2 -/

/-- **The H-PQ2 shape-B program**: the leader's spine with the PQ opening of the deployed ladder. -/
noncomputable abbrev P₂PQ {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) : List UInt8 → VerifierProgram Bool :=
  Lvm6.KBB.Four.progW (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)) V.base6.Ti

/-- **The H-PQ2 good history**: `RGB` with the PQ opening's good history `GWPQ`. -/
abbrev GPQ {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) : List Ev → Prop :=
  Lvm6.KBB.Four.RGBG (Lvm6.Whir.PQ.GWPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2))

set_option maxRecDepth 4000 in
/-- **The H-PQ2 integration theorem**: `CertificateR XB.declared6B S` for the two-shape submission `S` of a
shape-B verifier `VS` and decoder `decB`, with the shape-B program `P₂PQ M1 V2` (the leader's spine with the PQ
opening of `.mid midB0 (.last2 M1 V2)`). The adaptive spec is proved (`adaptivePQ`: P5-P10 compositions, P7/P8);
the remaining obligations are the hypotheses:
* the deployed objects: `hS`, `hComp`, `hSize`, `hqVS`, `VS_off` (verifier, twin, extractor program);
* P19 at the deployed ladder, reduced to the last two levels (`ladOK_D`): `hn`, `hi`, `hdom`, `hd`, `hW`, `h2`;
* the non-adaptive seams `hDmS`, `hGdS` (`KBcompactG`'s non-adaptive `Spec`; not in the interface);
* the schedule: `hF` (`P₂PQ` follows `opsOf (levsB P17B) (sched6B P17B)`: holds only once `P17B`'s schedule is
  FORMAT-HPQ2's) and the opening's MCHG invariant `hsub` (`whirPB_subOK`'s analogue);
* the shape-B replay and descent `hRepB` (format, front, `x2` descent: `MachOfPQ`, `X2StepF`/`SolveSpecK`,
  `RunDetPQ` enter here, through `chain_D`). -/
theorem certifiedHPQ2 {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (S : Submission) (VS : SProg) (decB : XIR)
    (hS : S = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp : Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize : (extXU2C DD decB).body.size ≤ progCap)
    (hqVS : ∀ H vk c π, ((VS vk c π).queries H).length ≤ qVlvm)
    (VS_off : ¬ V.guard6 = true → VS = W.VSoff)
    (hn : n'' = 2 ^ M1.ht) (hi : M1.i = 1)
    (hdom : M1.L.dom = Lvm6.Subfield32.Deployed.domE 24 (by norm_num))
    (hd : M1.L.d = 2 ^ 12 - 1 + 4) (hW : M1.WOK = Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2 : Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn
      (Lvm6.Whir.PQ.LadPQ.last2 M1 V2 : Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) (0 + 4))
      24 (270139 - 4))
    (hDmS : Lvm6.KBB.Four.SeamDoomS (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)))
    (hGdS : Lvm6.KBB.Four.SeamGoodS (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2))
      (Lvm6.Whir.PQ.GWPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)))
    (hF : ∀ x, Follows (P₂PQ M1 V2 x) (opsOf (levsB P17B) (sched6B P17B)))
    (hsub : ∀ cl, Lvm6.BipBridge.MchgSubOK (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl) 1)
    (hRepB : ReplayB VS decB (GPQ M1 V2) (P₂PQ M1 V2)) :
    CertificateR XB.declared6B S := by
  have hok := Lvm6.Whir.PQ.Int.ladOK_D M1 V2 hi hdom hd hW h2
  refine certifiedPQG S VS decB (GPQ M1 V2) (P₂PQ M1 V2) hS hComp hSize hqVS VS_off
    (fun hB x ↦ (Lvm6.KBB.Four.chainW _ _ hDmS hGdS V.base6.Ti (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge le_rfl le_rfl)
    (fun hB x ↦ (Lvm6.KBB.Four.adaptivePQ M1 V2 hn hok V.base6.Ti (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge)
    hF (fun hB vk ↦ Lvm6.BipBridge.mchgProgOK_scheme3G (V.Φ6 V.base6 hB) vk (P₂PQ M1 V2) (ok₂ vk) hF
      fun x ↦ Lvm6.BipBridge.progW_subOK _ hsub x) hRepB

end Lvm6.Whir.PQ.Int.Top


end

-- ===== module ProofsD =====
section

/-!
# CN-PD: the deployed level-2 objects of H-PQ2 and their proofs

Deployed objects (FORMAT-HPQ2 §2.3, §5, §7, with the approved changelog: 2-bit sumcheck grinds, `h₁₅`
sent, tree-2 widths):

* `eqAt r b`: `eq(r; b) = Π_i (bit i of b ? r_i : 1 + r_i)`, LSB first (`multilinear::eq_table`).
* `roundD`, `roundsD`: the 12 sumcheck rounds `E(2) G(2)`: message `(c0, c2)`, challenge `r_k` from a
  2-bit group (`T = 2^62`), claim `σ_k = c0 + r_k(σ_{k-1} + c2) + r_k² c2`.
* `wTil w r = Σ_b eq(r; b) w[b]`, with `w[b] = Φ(bits b)` (lane bits first, then coefficient bits).
* `Xp c' y`: `X'_{c'}(y) = Π_{k ∈ bits c'} P_k(y)`, `P_k` the normalized subspace polynomial of
  `span(γ'_0..γ'_{k-1})` at `γ'_k`, `γ'_j = Ŵ_4(β_{4+j})`.
* `innerD`: rounds; `E(16)` (`h`); the check `σ₁₂ = w̃(r)·Σ_{c'} eq(r_9..12; c') h_{c'}`; `G(5)` (`ζ`,
  refused unless `ζ.im ≠ 0`); `E(15)` (`V_0..V_14`); the refusal `r_5 r_6 r_7 r_8 ≠ 0`; `V_15` implied by
  `Σ_u eq(r_5..8; u) V_u = h(ζ)`. Output `OutD = (r, h, ζ, V)`, a function of the transcript.

Deviation from FORMAT §5 (sent to CN-N7 and main): crypto-notes' `Split` needs a monic `sg`; `Ŵ_4` is not
monic (`W_4(β_4) ≠ 1`), so the proofs use `sg = W_4` and the challenge `c·ζ`, `c = W_4(β_4)`; the ideal,
`Φ`, `Mu` and every verifier equation are unchanged. `ClFD` and `admD` take the basis `b` of `E2` over `B32` as
a parameter (FORMAT fixes `(1, x, y, xy)`; nothing here depends on the choice).

Proved here: the novel basis and `splitD`; the escapes of a sumcheck round (`round_esc_le`), the `ζ` group
(`zeta_esc_le`), the level-2 query group (`query_esc_le`), the sample group at `rowD` (`smp_esc_le`;
`smp_esc_rowOne_gt` shows why `rowOne`'s `ε₁ = 2^-128` fails) and the projection (`gam_esc_le`); P17a at the
deployed row and lane-numbered sample (`p17a_D`); P18c in the form `runDet_of_shp` + `shp_innerD`.
-/

namespace Lvm6.Whir.PQ.CNPD

open LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile Finset
open scoped ENNReal

/-! ## Specification: the inner protocol -/

/-- `eq(r; b) = Π_{i < |r|} (bit i of b ? r_i : 1 + r_i)`, LSB first. -/
def eqAt (r : List E2) (b : ℕ) : E2 :=
  ∏ i ∈ range r.length, if b.testBit i then r.getD i 0 else 1 + r.getD i 0

/-- The 12 bits of a level-2 index `b = 16c + ℓ` as field values (`0`/`1`), LSB first: the argument of the
weight's multiaffine `Φ` (`denE`'s `bl u ++ bl c`). -/
def bitsE (b : ℕ) : List E2 := (List.range 12).map fun i ↦ if b.testBit i then 1 else 0

/-- `w̃(r) = Σ_{b < 2^12} eq(r; b)·w[b]`, the multilinear extension of the weight table `w[b] = Φ(bits b)`. -/
noncomputable def wTil (Φ : List E2 → E2) (r : List E2) : E2 :=
  ∑ b ∈ range (2 ^ 12), eqAt r b * Φ (bitsE b)

/-- `γ'_j = Ŵ_4(β_{4+j})` in `K`. -/
noncomputable def gam' (j : ℕ) : K :=
  Lvm6.Subfield32.Whir.normVanishingAt 4 (Lvm6.Subfield32.Whir.basisVec (4 + j))

/-- The point `Σ_{j < k, bit j of v} γ'_j` of `span(γ'_0..γ'_{k-1})`. -/
noncomputable def spanPt (k v : ℕ) : K := ∑ j ∈ range k, if v.testBit j then gam' j else 0

/-- `P_k(y) = Π_{v < 2^k} (y + s_v) / Π_{v < 2^k} (γ'_k + s_v)`: the normalized subspace polynomial of
`span(γ'_0..γ'_{k-1})` at `γ'_k`. -/
noncomputable def Pk (k : ℕ) (y : E2) : E2 :=
  (∏ v ∈ range (2 ^ k), (y + algebraMap K E2 (spanPt k v))) /
    algebraMap K E2 (∏ v ∈ range (2 ^ k), (gam' k + spanPt k v))

/-- `X'_{c'}(y) = Π_{k < 4, bit k of c'} P_k(y)`. -/
noncomputable def Xp (c : ℕ) (y : E2) : E2 := ∏ k ∈ range 4, if c.testBit k then Pk k y else 1

/-- One sumcheck round (`E(2) G(2)`): read `(c0, c2)`, draw `r` at `T = 2^62`, and move the claim to
`c0 + r(σ + c2) + r²c2`; the challenge is appended. -/
noncomputable def roundD (st : E2 × List E2) : VerifierProgram (E2 × List E2) :=
  readFs chalE2T.toChalIface 2 >>= fun m ↦ chalE2T.grpT (2 ^ 62) 0 >>= fun rv ↦
    pure (m.getD 0 0 + gv (k := 1) rv 0 * (st.1 + m.getD 1 0) + gv (k := 1) rv 0 ^ 2 * m.getD 1 0,
      st.2 ++ [gv (k := 1) rv 0])

/-- `k` sumcheck rounds. -/
noncomputable def roundsD : ℕ → E2 × List E2 → VerifierProgram (E2 × List E2)
  | 0, st => pure st
  | k + 1, st => roundD st >>= roundsD k

/-- The inner protocol's output: the 12 round challenges, `h_0..h_15`, `ζ` and `V_0..V_15`. -/
structure OutD where
  /-- `r_1..r_12`. -/
  rs : List E2
  /-- `h_0..h_15` (row `H`, `E(16)`). -/
  h : List E2
  /-- The block-fold challenge. -/
  ζ : E2
  /-- `V_0..V_15` (`V_15` implied). -/
  V : List E2

/-- `r_5 r_6 r_7 r_8`. -/
def r58 (rs : List E2) : E2 := rs.getD 4 0 * rs.getD 5 0 * rs.getD 6 0 * rs.getD 7 0

/-- `h(ζ) = Σ_{c' < 16} h_{c'} X'_{c'}(ζ)`. -/
noncomputable def hAt (h : List E2) (ζ : E2) : E2 := ∑ c ∈ range 16, h.getD c 0 * Xp c ζ

/-- `V_15 = (h(ζ) + Σ_{u < 15} eq(r_5..8; u) V_u) / (r_5 r_6 r_7 r_8)`. -/
noncomputable def v15 (rs h V : List E2) (ζ : E2) : E2 :=
  (hAt h ζ + ∑ u ∈ range 15, eqAt ((rs.drop 4).take 4) u * V.getD u 0) / r58 rs

/-- **The deployed inner protocol** (FORMAT §2.3 `R_k`, `H`, `Z`, `V`): 12 rounds from `σ`; `h` (16 values);
the check `σ₁₂ = w̃(r)·Σ_{c'} eq(r_9..12; c') h_{c'}`; `ζ` from a 5-bit group, refused unless `ζ.im ≠ 0`;
`V_0..V_14`; the refusal `r_5 r_6 r_7 r_8 ≠ 0`; output with `V_15` implied. -/
noncomputable def innerD (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) (_s : Fin (159 + 1) → E2)
    (_v : List E2) : VerifierProgram OutD :=
  roundsD 12 (σ, []) >>= fun st ↦
  readFs chalE2T.toChalIface 16 >>= fun h ↦
  VerifierProgram.require
    (st.1 = wTil w.2 st.2 * ∑ c ∈ range 16, eqAt (st.2.drop 8) c * h.getD c 0) >>= fun _ ↦
  chalE2T.grpT (2 ^ 59) 0 >>= fun zv ↦
  VerifierProgram.require ((gv (k := 1) zv 0).im ≠ 0) >>= fun _ ↦
  readFs chalE2T.toChalIface 15 >>= fun V ↦
  VerifierProgram.require (r58 st.2 ≠ 0) >>= fun _ ↦
  pure ⟨st.2, h, gv (k := 1) zv 0, V ++ [v15 st.2 h V (gv (k := 1) zv 0)]⟩

/-! ## Specification: the split and the block fold over `B32` (crypto-notes' objects) -/

section Split

open Polynomial Lvm6.PQFields ProjQuotientTest

/-- The point `point v` of `B32` (`v < 2^32`; reduced mod `2^32` otherwise). -/
noncomputable def ptB (v : ℕ) : B32 := domB 32 le_rfl ⟨v % 2 ^ 32, Nat.mod_lt _ (by positivity)⟩

/-- `W_i = Π_{v < 2^i} (X + point v)` over `B32` (the leader's `vanishing i`, monic). -/
noncomputable def vanB (i : ℕ) : B32[X] := ∏ v ∈ range (2 ^ i), (X + C (ptB v))

/-- `W_i(β_i)` in `B32` (`β_i = point 2^i`). -/
noncomputable def cB (i : ℕ) : B32 := (vanB i).eval (ptB (2 ^ i))

/-- `Ŵ_i = W_i / W_i(β_i)` over `B32`. -/
noncomputable def WhB (i : ℕ) : B32[X] := C (cB i)⁻¹ * vanB i

/-- The novel basis polynomial `X_u = Π_{i < 4, bit i of u} Ŵ_i` over `B32` (`u < 16`). -/
noncomputable def novelB (u : ℕ) : B32[X] := ∏ i ∈ range 4, if u.testBit i then WhB i else 1

/-- `W_4`, the split's monic `sg` (FORMAT's `Ŵ_4 = c⁻¹ W_4`, `c = cB 4`). -/
noncomputable def W4B : B32[X] := vanB 4

end Split

/-! ## Proof helpers: the novel basis over `B32` -/

section NovelAux

open Polynomial Lvm6.PQFields

theorem ptB_coe {v : ℕ} (hv : v < 2 ^ 32) : ((ptB v : B32) : E2) = algebraMap K E2 (Lvm6.Subfield32.point v) := by
  rw [ptB, domB_coe]
  simp only [Nat.mod_eq_of_lt hv]

theorem vanB_monic (i : ℕ) : (vanB i).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem natDegree_vanB (i : ℕ) : (vanB i).natDegree = 2 ^ i := by
  rw [vanB, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp

theorem cB_coe {i : ℕ} (hi : i ≤ 4) :
    ((cB i : B32) : E2) = algebraMap K E2 (Lvm6.Subfield32.Whir.vanishingAt i
      (Lvm6.Subfield32.Whir.basisVec i)) := by
  have h2 : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [cB, vanB, eval_prod, Lvm6.Subfield32.Whir.vanishingAt, map_prod]
  push_cast
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv' : v < 2 ^ 32 := lt_trans (Finset.mem_range.1 hv) h2
  simp only [eval_add, eval_X, eval_C]
  push_cast
  rw [ptB_coe h2, ptB_coe hv', Lvm6.Subfield32.Whir.basisVec]

theorem cB_ne_zero {i : ℕ} (hi : i ≤ 4) : cB i ≠ 0 := by
  intro h
  have := cB_coe hi
  rw [h] at this
  push_cast at this
  exact Lvm6.Subfield32.Whir.vanishingAt_basisVec_ne_zero (i := i) (by omega)
    ((algebraMap K E2).injective (by rw [← this, map_zero]))

theorem natDegree_WhB {i : ℕ} (hi : i ≤ 4) : (WhB i).natDegree = 2 ^ i := by
  rw [WhB, natDegree_C_mul (inv_ne_zero (cB_ne_zero hi)), natDegree_vanB]

theorem WhB_ne_zero {i : ℕ} (hi : i ≤ 4) : WhB i ≠ 0 := by
  rw [WhB]
  exact mul_ne_zero (by simpa using cB_ne_zero hi) (vanB_monic i).ne_zero

theorem novelB_ne_zero (u : ℕ) : novelB u ≠ 0 := by
  rw [novelB, Finset.prod_ne_zero_iff]
  intro i hi
  split_ifs
  · exact WhB_ne_zero (by simp at hi; omega)
  · exact one_ne_zero

theorem natDegree_novelB {u : ℕ} (hu : u < 16) : (novelB u).natDegree = u := by
  rw [novelB, natDegree_prod _ _ fun i hi ↦ by
    split_ifs
    · exact WhB_ne_zero (by simp at hi; omega)
    · exact one_ne_zero]
  have : ∀ i ∈ range 4, (if u.testBit i then WhB i else 1).natDegree =
      if u.testBit i then 2 ^ i else 0 := fun i hi ↦ by
    split_ifs
    · exact natDegree_WhB (by simp at hi; omega)
    · exact natDegree_one
  rw [Finset.sum_congr rfl this]
  interval_cases u <;> decide

/-- A family of nonzero polynomials of distinct degrees `natDegree (f i) = i` is linearly independent. -/
theorem linIndep_of_natDegree {R : Type} [Field R] {n : ℕ} (f : Fin n → R[X]) (hf0 : ∀ i, f i ≠ 0)
    (hdeg : ∀ i, (f i).natDegree = i) : LinearIndependent R f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := univ.filter fun i ↦ g i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [S, hi]⟩
  set m := S.max' hS
  have hm : g m ≠ 0 := by simpa [S] using S.max'_mem hS
  have hc := congrArg (fun p ↦ p.coeff m) hg
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero] at hc
  rw [Finset.sum_eq_single m] at hc
  · rw [← hdeg m, coeff_natDegree] at hc
    exact mul_ne_zero hm (leadingCoeff_ne_zero.2 (hf0 m)) hc
  · intro j _ hjm
    rcases lt_or_gt_of_ne hjm with hj | hj
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg j]; exact hj), mul_zero]
    · have : g j = 0 := by
        by_contra hg0
        exact absurd (S.le_max' j (by simp [S, hg0])) (not_le.2 hj)
      rw [this, zero_mul]
  · simp

theorem novelB_mem {u : ℕ} (hu : u < 16) : novelB u ∈ degreeLT B32 16 := by
  rw [mem_degreeLT, degree_eq_natDegree (novelB_ne_zero u), natDegree_novelB hu]
  exact_mod_cast hu

theorem linIndep_novelB : LinearIndependent B32 fun u : Fin 16 ↦
    (⟨novelB u, novelB_mem u.isLt⟩ : degreeLT B32 16) := by
  refine LinearIndependent.of_comp (degreeLT B32 16).subtype ?_
  exact linIndep_of_natDegree (fun u : Fin 16 ↦ novelB u) (fun u ↦ novelB_ne_zero u)
    (fun u ↦ natDegree_novelB u.isLt)

theorem finrank_degreeLT16 : Module.finrank B32 (degreeLT B32 16) = 16 := by
  rw [(degreeLTEquiv B32 16).finrank_eq, Module.finrank_fin_fun]

theorem mem_span_novelB : ∀ n : ℕ, n ≤ 16 → ∀ p : B32[X], p.degree < (n : WithBot ℕ) →
    p ∈ Submodule.span B32 (Set.range fun u : Fin 16 ↦ novelB u) := by
  intro n
  induction n with
  | zero =>
    intro _ p hp
    have : p = 0 := by
      rw [Nat.cast_zero] at hp
      exact Polynomial.degree_eq_bot.1 (WithBot.lt_coe_bot.1 hp |> fun h ↦ by simpa using hp)
    rw [this]; exact Submodule.zero_mem _
  | succ n ih =>
    intro hn p hp
    by_cases hlt : p.degree < n
    · exact ih (by omega) p hlt
    · have hp0 : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.degree = n := by
        have : p.degree ≤ n := Order.le_of_lt_succ (by exact_mod_cast hp)
        exact le_antisymm this (not_lt.1 hlt)
      have hnd : (novelB n).degree = n := by
        rw [degree_eq_natDegree (novelB_ne_zero n), natDegree_novelB (by omega)]
      set c := p.leadingCoeff / (novelB n).leadingCoeff
      have hlc : (novelB n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (novelB_ne_zero n)
      have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp0) hlc
      have hq : (p - C c * novelB n).degree < n := by
        have h1 : (C c * novelB n).degree = p.degree := by
          rw [degree_C_mul hc0, hnd, hdeg]
        have h2 : (C c * novelB n).leadingCoeff = p.leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlc]
        rw [← hdeg]; exact degree_sub_lt_left h1.symm hp0 h2.symm
      have hmem := ih (by omega) _ hq
      have hv : novelB n ∈ Submodule.span B32 (Set.range fun u : Fin 16 ↦ novelB u) :=
        Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩
      have : p = (p - C c * novelB n) + c • novelB n := by rw [smul_eq_C_mul]; ring
      rw [this]
      exact Submodule.add_mem _ hmem (Submodule.smul_mem _ c hv)

theorem span_novelB : ⊤ ≤ Submodule.span B32 (Set.range fun u : Fin 16 ↦
    (⟨novelB u, novelB_mem u.isLt⟩ : degreeLT B32 16)) := by
  rintro ⟨x, hx⟩ -
  have hx' := mem_span_novelB 16 le_rfl x (mem_degreeLT.1 hx)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B32).1 hx'
  refine (Submodule.mem_span_range_iff_exists_fun B32).2 ⟨c, Subtype.ext ?_⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul, hc]

end NovelAux

section Split2

open Polynomial Lvm6.PQFields

/-- The novel basis `(X_u)_{u < 16}` of `B32[X]_{<16}` (the split's `b`). -/
noncomputable def basisNovel : Module.Basis (Fin 16) B32 (degreeLT B32 16) :=
  Module.Basis.mk linIndep_novelB span_novelB

/-- **The deployed split** (FORMAT §5, with the monic `sg = W_4`): `B₀ = B = B32`, `μ = 16`, `b u = X_u`. -/
noncomputable def splitD : PolyMultLevels.Split B32 B32 (Fin 16) 16 where
  sg := W4B
  monic := vanB_monic 4
  deg := natDegree_vanB 4
  pos := by norm_num
  b := basisNovel

end Split2

/-! ## Specification: the final claim (`Folding` weights, `Mu`, `v'`, `ClF`, `adm`) -/

section Fold

open Polynomial Lvm6.PQFields ProjQuotientTest

variable (b : Module.Basis (Fin 4) B32 E2)

/-- The lane number `ℓ = Σ_i u_i 2^i` of a lane index (LSB first). -/
def laneN (u : Fin 4 → Bool) : ℕ := ∑ i : Fin 4, if u i then 2 ^ (i : ℕ) else 0

/-- `c = W_4(β_4) ∈ B32`, the leading coefficient that relates `Ŵ_4 = c⁻¹ W_4`. -/
noncomputable def cE : E2 := ((cB 4 : B32) : E2)

/-- The split's challenge `c·ζ` (FORMAT's `ζ` under `sg = W_4`). -/
noncomputable def zeta' (o : OutD) : E2 := cE * o.ζ

/-- `y'_{(ℓ,j)} = eq(r_1..4; ℓ)·b_j`. -/
noncomputable def y1 (o : OutD) (i : Row64) : E2 := eqAt (o.rs.take 4) (laneN i.1) * b i.2

/-- `y''_u = eq(r_5..8; u)`. -/
noncomputable def y2 (o : OutD) (u : Fin 16) : E2 := eqAt ((o.rs.drop 4).take 4) u

open Classical in
/-- A `B32`-polynomial `G` with `G(z) = t` (exists when `z` generates `E2` over `B32`; `0` otherwise). -/
noncomputable def gPre (z t : E2) : B32[X] := if h : ∃ G : B32[X], aeval z G = t then h.choose else 0

/-- `Mu_i = G_i(σ)` with `G_i(c ζ) = y'_i` (FORMAT §5's `G_i(ζ)` under `sg = W_4`). -/
noncomputable def MuD (o : OutD) (i : Row64) : B32[X] := aeval W4B (gPre (zeta' o) (y1 b o i))

/-- The final claim's `v'` in `ℛ' = FoldMod σ (cζ)`: the class whose components at `cζ` are `V_0..V_15`. -/
noncomputable def vD (o : OutD) : FoldMod splitD (zeta' o) :=
  Ideal.Quotient.mk _ (∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) *
    aeval W4B (gPre (zeta' o) (o.V.getD u 0)))

/-- FORMAT §5's `Φ(p) = Σ_u y''_u p_u(ζ)` (components under `sg = W_4`, evaluated at `cζ`). -/
noncomputable def PhiD (o : OutD) (p : B32[X]) : E2 := ∑ u : Fin 16, y2 o u * aeval (zeta' o) (splitD.cmp p u)

/-- **The admissible outputs**: `ζ` generates `E2` over `B32` (the inner program refuses the others). -/
def admD (o : OutD) : Prop := o.ζ.im ≠ 0

/-- **The final claim on a fraction** (`∂'φ = 0` in `ℛ'`, crypto-notes `defect`): `(D, P)` is the lift along `b`
of a `B32`-vector `χ` with `Σ_i ψ'_i P_i = D·v'`, `ψ'_i = Mu_i`. -/
def ClFD (o : OutD) (D : E2[X]) (P : Tup E2 (0 + 4)) : Prop :=
  ∃ χ : Vec B32 Row64, liftV b χ = (D, P) ∧
    defect (R := FoldMod splitD (zeta' o)) (fun i ↦ Ideal.Quotient.mk _ (MuD b o i)) (vD o) χ = 0

end Fold

/-! ## Load-bearing: the deployed escapes are within `εIB` (P19 numerics) -/

section Num

open Lvm6.Params17BS

/-- `a·2^-p ≤ εIB` in `ℝ≥0∞` from `a·2^139 ≤ 2023·2^p` in `ℕ`. -/
theorem ennreal_le_εIB {a p : ℕ} (h : a * 2 ^ 139 ≤ εIBU * 2 ^ p) : (a : ℝ≥0∞) * 2⁻¹ ^ p ≤ εIB_enn := by
  have hn := ENNReal.coe_le_coe.mpr (nnreal_le_of h)
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast] at hn
  simpa [εIB_enn] using hn

theorem card_E2_enn : (Fintype.card E2 : ℝ≥0∞) = 2 ^ 128 := by rw [card_E2]; norm_num

/-- `thrP T · (a/|E2|) = (a·T)·2^-192`. -/
theorem thrP_mul_div_card (T a : ℕ) :
    thrP T * ((a : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) = ((a * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
  rw [thrP_eq, card_E2_enn, div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul,
    show (2 : ℝ≥0∞)⁻¹ ^ 192 = 2⁻¹ ^ 64 * 2⁻¹ ^ 128 by rw [← pow_add]]
  ring

/-- **A sumcheck round's escape** (2 roots of a nonzero quadratic, 2-bit grind `T = 2^62`) is within `εIB`. -/
theorem round_esc_le : thrP (2 ^ 62) * ((2 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εIB_enn := by
  rw [thrP_mul_div_card]; exact ennreal_le_εIB (by norm_num)

/-- **The `ζ` group's escape** (at most `r₀ + H − 1 = 18` bad accepted `ζ`, 5-bit grind `T = 2^59`). -/
theorem zeta_esc_le : thrP (2 ^ 59) * ((18 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εIB_enn := by
  rw [thrP_mul_div_card]; exact ennreal_le_εIB (by norm_num)

/-- **The level-2 query group's escape** at `Θ = 512`, `t = 9`, `n = 2^22`, `T = 2^53` (11 bits). -/
theorem query_esc_le : eTermθ (2 ^ 49) 9 (2 ^ 22) 696 0 ≤ εIB_enn := by
  have : eTermθ (2 ^ 49) 9 (2 ^ 22) 696 0 = ((695 ^ 9 * 2 ^ 49 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (64 + 198) := by
    rw [eTermθ, thrP_eq, div_eq_mul_inv, mul_pow, show 696 - 1 + 0 = 695 from rfl]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
    rw [ENNReal.inv_pow, ← pow_mul, pow_add]
    ring
  rw [this]; exact ennreal_le_εIB (Nat.le_of_ble_eq_true rfl)

end Num

/-! ## Load-bearing: the deployed row and short sample (P17a at the deployed objects) -/

section RowD

open ProjQuotientTest Lvm6.PQFields Polynomial
open scoped Classical

/-- **One-set twin of `namesAll_of_row`** (copied from CN-PI's `ProofsI`): `row_one_set` + `card_B32` +
`finrank_B32` ⇒ `NamesAll`. -/
theorem namesAll_of_row_one {ℓ w' : ℕ} (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w')
    {ρ : Row} (O : Finset Row64) (h : ρ.Holds) (hQ : ρ.Q = 2 ^ 32) (hn : 2 ^ 22 ≤ ρ.n) (hK : ρ.c = 4)
    {a₀ a : ℕ} (hl : ρ.law = .one ℓ w' a₀) (hw : 0 < w') (ha : ∀ l, (𝒮.A l).card = a) (h1 : a₀ ≤ a) :
    NamesAll b 𝒮 ρ O := fun _ ↦
  row_one_set h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw
    ha h1

/-- **The deployed one-set row with `ε₁ = 2023·2^-139`**: CN-P1's `cnRowOne` with the sample target
`t₁ = (2023, 139)` in place of `(1, 128)` (at `(1, 128)` the sample group, `T = 2^64`, escapes `2^-128 > εIB`).
`n = 2^22`, `d = 255`, `Q = 2^32`, `s = 1`, `A = 512`, `c = 4`, `r₀ = 3`, `c' = 4`, `r = 209`, one set,
`ℓ = 80`, `w' = 16`; `εγ = 2^-125`, `εq = 2^-129`. -/
def rowD : Row :=
  ⟨4194304,255,32,1,696,4,3,4,193,.one 80 16 (2^128-2^65),.independent 4194304 11,(2023,139),(1,125),(1,129),
   (2935,150),(3757132090,157),1,387,411,409⟩

theorem rowD_check : rowD.check = true := by decide +kernel

theorem rowD_holds : rowD.Holds := Row.sound rowD_check

/-- Negative control: the same row at 114 samples fails the checker. -/
theorem rowD_114_rejected :
    (⟨4194304,255,32,1,696,4,3,4,193,.one 79 16 (2^128-2^65),.independent 4194304 11,(2023,139),(1,125),
      (1,129),(2935,150),(3757132090,157),1,387,411,409⟩ : Row).check = false := by decide +kernel

/-- The generators of `E2` over `B32`, as the verifier tests them (`ξ.im ≠ 0`). -/
noncomputable def GensD : Finset E2 := univ.filter fun ξ : E2 ↦ ξ.im ≠ 0

theorem mem_GensD {ξ : E2} : ξ ∈ GensD ↔ ξ.im ≠ 0 := by
  rw [GensD, mem_filter]; exact and_iff_right (mem_univ _)

theorem card_GensD : GensD.card = 2 ^ 128 - 2 ^ 64 := by
  rw [← card_gens_B32]
  congr 1
  ext ξ
  rw [mem_GensD, mem_filter, isGen_B32_iff]
  exact (and_iff_right (mem_univ _)).symm

theorem laneN_lt (u : Fin 4 → Bool) : laneN u < 16 := by
  unfold laneN
  have : ∀ i : Fin 4, (if u i then 2 ^ (i : ℕ) else 0) ≤ 2 ^ (i : ℕ) := fun i ↦ by split_ifs <;> simp
  calc _ ≤ ∑ i : Fin 4, 2 ^ (i : ℕ) := Finset.sum_le_sum fun i _ ↦ this i
    _ < 16 := by decide

theorem laneN_injective : Function.Injective laneN := by
  intro u v h
  revert u v
  decide

/-- **The deployed one-set short sample** (FORMAT §2.1): `A_l = K°` (the generators) for all 80 samples,
`a (ℓ, j) = ℓ` (the lane number, LSB first), `lam (ℓ, j) = b_j`; so `S_t = Σ_ℓ α_t^ℓ L_ℓ`. -/
noncomputable def shortD (b : Module.Basis (Fin 4) B32 E2) : Short B32 E2 Row64 80 16 where
  A _ := GensD
  gen _ _ h := (isGen_B32_iff _).2 (mem_GensD.1 h)
  ne _ := card_pos.1 (by rw [card_GensD]; norm_num)
  a i := laneN i.1
  lt i := laneN_lt i.1
  lam i := b i.2
  ind t := by
    have hinj : Function.Injective fun i : {i : Row64 // laneN i.1 = t} ↦ i.1.2 := by
      intro i j e
      exact Subtype.ext (Prod.ext (laneN_injective (i.2.trans j.2.symm)) e)
    exact b.linearIndependent.comp _ hinj

/-- **P17a at the deployed row and sample.** -/
theorem p17a_D (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row64) : NamesAll b (shortD b) rowD O :=
  namesAll_of_row_one b (shortD b) O rowD_holds rfl (by decide) rfl rfl (by norm_num) (fun _ ↦ card_GensD)
    (by norm_num)

end RowD

/-! ## Load-bearing: the sample and projection escapes at `rowD` (P19 numerics) -/

section NumRow

open ProjQuotientTest Lvm6.Params17BS

theorem eSmpT_ofReal (T k : ℕ) (q : ℝ) :
    eSmpT E2 T k (ENNReal.ofReal q * (Fintype.card E2 : ℝ≥0∞) ^ (k + 1)) = thrP T * ENNReal.ofReal q := by
  rw [eSmpT, ENNReal.mul_div_cancel_right (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top (by simp))]

theorem ofReal_dy (m e : ℕ) : ENNReal.ofReal (dy (m, e) : ℝ) = (m : ℝ≥0∞) * 2⁻¹ ^ e := by
  rw [dy]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- **The sample group's escape** at `rowD` (`T = 2^64`, `N₁ = ε₁·|E2|^232`, `ε₁ = 2023·2^-139`) is `εIB`. -/
theorem smp_esc_le : eSmpT E2 (2 ^ 64) 159
    (ENNReal.ofReal (dy rowD.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (159 + 1)) ≤ εIB_enn := by
  rw [eSmpT_ofReal, show rowD.t₁ = (2023, 139) from rfl, ofReal_dy, thrP_eq, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- **The projection group's escape** at `rowD` (`T = 2^60`, 4 bits; `Nγ = εγ·|E2|^132`, `εγ = 2^-125`). -/
theorem gam_esc_le : eSmpT E2 (2 ^ 60) 95
    (ENNReal.ofReal (dy rowD.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (95 + 1)) ≤ εIB_enn := by
  rw [eSmpT_ofReal, show rowD.tγ = (1, 125) from rfl, ofReal_dy, thrP_eq]
  have : ((2 ^ 60 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 64 * ((1 : ℕ) * 2⁻¹ ^ 125) = ((2 ^ 60 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (64 + 125) := by
    rw [pow_add]; push_cast; ring
  rw [this]; exact ennreal_le_εIB (by norm_num)

/-- At `rowOne`'s `ε₁ = 2^-128` the sample group's escape exceeds `εIB` (control: why `rowD`). -/
theorem smp_esc_rowOne_gt : εIB_enn < eSmpT E2 (2 ^ 64) 159
    (ENNReal.ofReal (dy (1, 128)) * (Fintype.card E2 : ℝ≥0∞) ^ (159 + 1)) := by
  rw [eSmpT_ofReal, ofReal_dy, thrP_eq, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul, εIB_enn]
  have h : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 = (2048 : ℝ≥0∞) * 2⁻¹ ^ 139 := by
    rw [show (139 : ℕ) = 11 + 128 from rfl, pow_add, ← mul_assoc,
      show (2048 : ℝ≥0∞) = 2 ^ 11 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_pow, Nat.cast_one]
  rw [h]
  have h0 : (2 : ℝ≥0∞)⁻¹ ^ 139 ≠ 0 := by simp
  have ht : (2 : ℝ≥0∞)⁻¹ ^ 139 ≠ ⊤ := by simp
  exact (ENNReal.mul_lt_mul_iff_left h0 ht).2 (by norm_num)

end NumRow

/-! ## Load-bearing: the level-2 run is transcript-determined (P18c, `RunDetPQ`) -/

section Det

open VerifierProgram

variable {α β γ δ : Type}

/-- **Same shape**: two programs expect the same events in the same order, either may refuse at any node, and
where both return, the values are related by `R`. -/
inductive Shp (R : α → β → Prop) : VerifierProgram α → VerifierProgram β → Prop
  | ret {a b} : R a b → Shp R (.ret a) (.ret b)
  | failL {q} : Shp R .fail q
  | failR {p} : Shp R p .fail
  | read {k k'} : (∀ x, Shp R (k x) (k' x)) → Shp R (.read k) (.read k')
  | sample {k k'} : (∀ x, Shp R (k x) (k' x)) → Shp R (.sample k) (.sample k')
  | grind {n k k'} : Shp R k k' → Shp R (.grind n k) (.grind n k')
  | commit {h w k k'} : Shp R k k' → Shp R (.commit h w k) (.commit h w k')
  | query {i ps k k'} : (∀ r, Shp R (k r) (k' r)) → Shp R (.query i ps k) (.query i ps k')

theorem after_ret_cons {a : α} {e : Ev} {es : List Ev} {r : VerifierProgram α} :
    (VerifierProgram.ret a).after (e :: es) = some r → False := by
  cases e <;> simp [after]

theorem after_fail {l : List Ev} {a : α} : (VerifierProgram.fail : VerifierProgram α).after l ≠ some (.ret a) := by
  cases l with
  | nil => simp [after]
  | cons e es => cases e <;> simp [after]

/-- **Two same-shape returning runs on one history consume the same prefix and return related values.** -/
theorem Shp.unique {R : α → β → Prop} {p : VerifierProgram α} {q : VerifierProgram β} (hs : Shp R p q) :
    ∀ {l₁ l₂ r₁ r₂ : List Ev} {a b}, p.after l₁ = some (.ret a) → q.after l₂ = some (.ret b) →
      l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ R a b := by
  induction hs with
  | ret hab =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 _
    cases l₁ with
    | cons e es => exact (after_ret_cons h1).elim
    | nil =>
      cases l₂ with
      | cons e es => exact (after_ret_cons h2).elim
      | nil => simp [after] at h1 h2; subst h1; subst h2; exact ⟨rfl, hab⟩
  | failL => intro _ _ _ _ _ _ h1; exact (after_fail h1).elim
  | failR => intro _ _ _ _ _ _ _ h2; exact (after_fail h2).elim
  | read _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after, reduceCtorEq] at h1 h2
        simp only [List.cons_append, List.cons.injEq, Ev.read.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain ⟨h, hR⟩ := ih _ h1 h2 he
        exact ⟨by rw [h], hR⟩
  | sample _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after, reduceCtorEq] at h1 h2
        simp only [List.cons_append, List.cons.injEq, Ev.sample.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain ⟨h, hR⟩ := ih _ h1 h2 he
        exact ⟨by rw [h], hR⟩
  | grind _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after, reduceCtorEq] at h1 h2
        rename_i b1 b2
        split_ifs at h1 h2 with hb1 hb2
        subst hb1; subst hb2
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨-, he⟩ := he
        obtain ⟨h, hR⟩ := ih h1 h2 he
        exact ⟨by rw [h], hR⟩
  | commit _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after, reduceCtorEq] at h1 h2
        split_ifs at h1 h2
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨he0, he⟩ := he
        obtain ⟨h, hR⟩ := ih h1 h2 he
        exact ⟨by rw [h, he0], hR⟩
  | query _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after, reduceCtorEq] at h1 h2
        simp only [List.cons_append, List.cons.injEq, Ev.query.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain ⟨h, hR⟩ := ih _ h1 h2 he
        exact ⟨by rw [h], hR⟩

theorem Shp.refl (p : VerifierProgram α) : Shp Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | fail => exact .failL
  | read k ih => exact .read ih
  | sample k ih => exact .sample ih
  | grind b k ih => exact .grind ih
  | commit h w k ih => exact .commit ih
  | query i ps k ih => exact .query ih

theorem Shp.bind {R : α → β → Prop} {S : γ → δ → Prop} {p : VerifierProgram α} {q : VerifierProgram β}
    (hs : Shp R p q) {f : α → VerifierProgram γ} {g : β → VerifierProgram δ}
    (hf : ∀ a b, R a b → Shp S (f a) (g b)) : Shp S (p >>= f) (q >>= g) := by
  induction hs with
  | ret hab => exact hf _ _ hab
  | failL => exact .failL
  | failR => exact .failR
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

theorem Shp.require (c c' : Prop) [Decidable c] [Decidable c'] :
    Shp (fun _ _ ↦ True) (VerifierProgram.require c) (VerifierProgram.require c') := by
  unfold VerifierProgram.require
  split_ifs
  · exact .ret trivial
  · exact .failR
  · exact .failL
  · exact .failL

theorem shp_roundsD (k : ℕ) {st st' : E2 × List E2} (h : st.2 = st'.2) :
    Shp (fun x y ↦ x.2 = y.2) (roundsD k st) (roundsD k st') := by
  induction k generalizing st st' with
  | zero => exact .ret h
  | succ k ih =>
    refine Shp.bind (R := fun x y ↦ x.2 = y.2) ?_ fun a b hab ↦ ih hab
    refine Shp.bind (Shp.refl _) fun m m' hm ↦ ?_
    subst hm
    refine Shp.bind (Shp.refl _) fun r r' hr ↦ ?_
    subst hr
    exact .ret (by simp [h])

/-- **The deployed inner program's output is a function of the transcript** (not of `w`, `σ`). -/
theorem shp_innerD (w w' : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ σ' : E2) (s : Fin (159 + 1) → E2)
    (v : List E2) : Shp Eq (innerD w σ s v) (innerD w' σ' s v) := by
  unfold innerD
  refine Shp.bind (R := fun x y : E2 × List E2 ↦ x.2 = y.2) (p := roundsD 12 (σ, []))
    (q := roundsD 12 (σ', [])) (shp_roundsD 12 rfl) fun st st' hst ↦ ?_
  refine Shp.bind (Shp.refl _) fun h h' hh ↦ ?_
  subst hh
  refine Shp.bind (Shp.require _ _) fun _ _ _ ↦ ?_
  refine Shp.bind (Shp.refl _) fun z z' hz ↦ ?_
  subst hz
  refine Shp.bind (Shp.require _ _) fun _ _ _ ↦ ?_
  refine Shp.bind (Shp.refl _) fun V V' hV ↦ ?_
  subst hV
  refine Shp.bind (S := Eq) (Shp.require _ _) fun _ _ _ ↦ ?_
  exact .ret (by rw [hst])

/-- **`RunDetPQ` from same-shape inner programs**: if the inner programs for any two weights and claims have
the same shape with equal outputs, the level-2 run is transcript-determined. -/
theorem runDet_of_shp {WI : Lvm6.Whir.WtIface E2} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks)
    (h : ∀ w σ w' σ' s v, Shp Eq (V.inner w σ s v) (V.inner w' σ' s v)) : RunDetPQ V := by
  intro s v l w σ b γv rv w' σ' b' γv' rv' h1 h2
  obtain ⟨l₁, l₃, l₄, l₅, rfl, a1, a3, a4⟩ := h1
  obtain ⟨m₁, m₃, m₄, m₅, he, c1, c3, c4⟩ := h2
  obtain ⟨rfl, rfl⟩ := (h w σ w' σ' s v).unique a1 c1 he
  have he := List.append_cancel_left he
  obtain ⟨rfl, rfl⟩ := (Shp.refl _).unique a3 c3 he
  have he := List.append_cancel_left he
  obtain ⟨rfl, rfl⟩ := (Shp.refl _).unique a4 c4 he
  exact ⟨rfl, rfl, rfl⟩

end Det

end Lvm6.Whir.PQ.CNPD

end

-- ===== module PQFollow =====
section

/-!
# H-PQ2 integration (CN-FMT): the PQ shape-B program follows FORMAT-HPQ2's schedule (CN-INT item 4)

`sched6B P17B` is FORMAT-HPQ2 §1's schedule (`Lvm6FormatP17B.levelPartB`: level 1's tail
`… CAP(2) B G(0) D(159) E(80) G D(4) D(1) OPEN(1) E(1)`, level 2
`[E(2) G]×12 E(16) G E(15) G D(95) K(128) B G D(1) OPEN(2)`; threshold groups have schedule grind `0`).

* `opsOpenPQ_eq`: the opening part's operations (kernel evaluation).
* `follows_innerD`: CN-PD's inner protocol `innerD` follows `innerOpsD` (12 rounds, `h`, `ζ`, `v'`).
* `follows_whirPQ`: the PQ opening `whirPQ (ladPQD M1 V2)` follows the opening part, for any level 1 `M1` and
  level 2 `V2` with FORMAT-HPQ2's counts and an inner protocol following `innerOpsD`.
* `follows_P₂PQ`: the H-PQ2 shape-B program `P₂PQ M1 V2` follows `opsOf (levsB P17B) (sched6B P17B)` (hypothesis
  `hF` of `certifiedHPQ2`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Int.Fmt

open Lvm6 Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Subfield32.Deployed
open Lvm6.Whir.PQ.Int.Top Lvm6.Whir.PQ.CNPD

/-- The operations of a sumcheck round of the inner protocol: `E(2)`, then a ground group without further draws. -/
def rndOpsD : List Op := [.rd, .rd] ++ (.rd :: List.replicate (0 + 1) .smp)

/-- **The inner protocol's operations** (FORMAT-HPQ2 §2.3 `R_k`, `H`, `Z`, `V`): 12 rounds, `E(16)`, `G`,
`E(15)`. -/
def innerOpsD : List Op :=
  (List.replicate 12 rndOpsD).flatten ++ (List.replicate 16 .rd ++ ((.rd :: List.replicate (0 + 1) .smp) ++
    List.replicate 15 .rd))

/-- **Level 1's tail operations** (`tailPQ`): the high part, the commitment, the bind, the sample group
(`ks + 1` draws), the answers, the second bind, the query group (`kq + 2` draws), the openings, `cSum`. -/
def tailOpsPQ (nh ht wd ks na kq i : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate (ks + 1) .smp) ++ ([] ++
    (List.replicate na .rd ++ ([.smp] ++ (((.rd :: List.replicate (kq + 1 + 1) .smp) ++ ([.opn i] ++ [])) ++
      ([.rd] ++ ([] ++ [])))))))))

/-- **Level 2's terminal operations** (`termPQ`): the projection group, the response, the bind, the query group,
the openings. -/
def termOpsPQ (kg nr kq i : ℕ) : List Op :=
  (.rd :: List.replicate (kg + 1) .smp) ++ (List.replicate nr .rd ++ ([.smp] ++
    ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ []))))

/-- **The opening part's operations at FORMAT-HPQ2**: level 0 (the leader's), level 1's 4 rounds and tail,
level 2's inner protocol and terminal. -/
def opsOpenPQ : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps2 6 24 32 15 4 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOpsPQ 4 22 32 159 80 3 1 ++
  (innerOpsD ++ termOpsPQ 95 128 1 2))))

/-- **The schedule's opening part is `opsOpenPQ`** (kernel). -/
theorem opsOpenPQ_eq : opsOf (levsB P17B) (openPartB P17B) = opsOpenPQ := by decide +kernel

theorem follows_roundD (st : E2 × List E2) : Follows (roundD st) rndOpsD := by
  unfold roundD rndOpsD
  exact Follows.bind' (follows_readFs 2) fun _ ↦ Follows.bind' (o₂ := []) (follows_grpT _ _) fun _ ↦ rfl

theorem follows_roundsD : ∀ (k : ℕ) (st : E2 × List E2), Follows (roundsD k st) (List.replicate k rndOpsD).flatten
  | 0, _ => rfl
  | k + 1, st => by
    rw [List.replicate_succ, List.flatten_cons]
    exact Follows.bind' (follows_roundD st) fun st' ↦ follows_roundsD k st'

/-- **CN-PD's inner protocol follows `innerOpsD`.** -/
theorem follows_innerD (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) (s : Fin (159 + 1) → E2) (v : List E2) :
    Follows (innerD w σ s v) innerOpsD := by
  unfold innerD innerOpsD
  exact Follows.bind' (follows_roundsD 12 _) fun _ ↦ Follows.bind' (follows_readFs 16) fun _ ↦
    Follows.bind' (o₁ := []) (follows_require _) fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
    Follows.bind' (o₁ := []) (follows_require _) fun _ ↦ Follows.bind' (o₂ := []) (follows_readFs 15) fun _ ↦
    Follows.bind' (o₁ := []) (o₂ := []) (follows_require _) fun _ ↦ rfl

theorem follows_tailPQ {n n' m' : ℕ} (L : TailIface E2 n n' m') (ks na ht wd i Ts TQ : ℕ)
    (ok : (Fin (ks + 1) → E2) → Bool) (vals) :
    Follows (tailPQ L chalE2T ks na ht wd i Ts TQ ok vals) (tailOpsPQ L.nh ht wd ks na L.kq i) := by
  unfold tailPQ tailOpsPQ
  exact Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (follows_readFs _) fun _ ↦
        Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
        Follows.bind' (Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl) fun _ ↦
          Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_require _) fun _ ↦ rfl

theorem follows_termPQ {n ℓ ks : ℕ} (V : FinPQ Lvm6.Subfield32.Deployed.WtE n ℓ ks) (s : Fin (ks + 1) → E2) (v : List E2) (b : V.β) :
    Follows (termPQ chalE2T V s v b) (termOpsPQ V.N.kg V.N.nr V.kq V.i) := by
  unfold termPQ termOpsPQ
  exact Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' (follows_readFs _) fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' (o₁ := [Op.opn V.i])
        (show Follows (VerifierProgram.queryOpenings V.i _) [Op.opn V.i] from ⟨rfl, fun _ ↦ rfl⟩)
        fun _ ↦ follows_ite (fun _ ↦ rfl) (fun _ ↦ trivial)

/-- **FORMAT-HPQ2's counts for the last two levels** (§1, §7): level 1's high part `E(4)`, tree 2's height and
row width (`2^22` rows of 32 words), level-1 commitment index `1`, sample `ks + 1 = 232`, answers `na = 80`,
level-1 query group `kq + 2 = 6` draws; level 2's projection `kg + 1 = 132` draws, response `nr = 128`, query
group `kq + 1 = 2` draws, commitment index `2`; its inner protocol follows `innerOpsD`. -/
structure FmtPQ {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) : Prop where
  nh : M1.L.nh = 4
  ht : M1.ht = 22
  wd : M1.wd = 32
  i1 : M1.i = 1
  ks : ks = 159
  na : V2.N.na = 80
  kq1 : M1.L.kq = 3
  kg : V2.N.kg = 95
  nr : V2.N.nr = 128
  kq2 : V2.kq = 1
  i2 : V2.i = 2
  inner : ∀ w σ s v, Follows (V2.inner w σ s v) innerOpsD

theorem follows_last2 {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (hf : FmtPQ M1 V2) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) :
    Follows (ladPQP Lvm6.Subfield32.Deployed.WtE chalE2T (.last2 M1 V2) w σ) ((List.replicate 4 roundOps).flatten ++
      (tailOpsPQ 4 22 32 159 80 3 1 ++ (innerOpsD ++ termOpsPQ 95 128 1 2))) := by
  obtain ⟨hnh, hht, hwd, hi1, rfl, hna, hkq1, hkg, hnr, hkq2, hi2, hin⟩ := hf
  rw [show tailOpsPQ 4 22 32 159 80 3 1 = tailOpsPQ M1.L.nh M1.ht M1.wd 159 V2.N.na M1.L.kq M1.i by
      rw [hnh, hht, hwd, hna, hkq1, hi1],
    show termOpsPQ 95 128 1 2 = termOpsPQ V2.N.kg V2.N.nr V2.kq V2.i by rw [hkg, hnr, hkq2, hi2]]
  rw [ladPQP]
  exact Follows.bind' (follows_roundsPT M1.Tf 4) fun rs ↦ Follows.bind' (follows_tailPQ _ _ _ _ _ _ _ _ _ _)
    fun o ↦ Follows.bind' (hin _ _ _ _) fun b ↦ follows_termPQ V2 _ _ b

/-- **The PQ opening follows the schedule's opening part.** -/
theorem follows_whirPQ {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (hf : FmtPQ M1 V2) (cl : StackClaim6) :
    Follows (whirPQ (ladPQD M1 V2) cl) (opsOf (levsB P17B) (openPartB P17B)) := by
  rw [opsOpenPQ_eq]
  unfold whirPQ ladPQD
  rw [ladPQP]
  exact Follows.bind' (follows_roundsPT Lvm6.Subfield32.XB.midB0.Tf 6) fun _ ↦
    Follows.bind' (follows_tailP2 _ _ _ _ _ _ _) fun _ ↦ follows_last2 M1 V2 hf _ _

/-- **`hF` of `certifiedHPQ2`**: the H-PQ2 shape-B program follows FORMAT-HPQ2's schedule. -/
theorem follows_P₂PQ {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (hf : FmtPQ M1 V2) (x : List UInt8) :
    Follows (P₂PQ M1 V2 x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [Lvm6.KBB.Four.scheduleParts]
  unfold P₂PQ Lvm6.KBB.Four.progW Lvm6.KBB.Four.restW
  exact Follows.bind' (Ty.fp_e2Read.follows) fun _ ↦ Follows.bind' Lvm6.KBB.Four.commitB_follows fun c ↦
    Follows.bind' (Lvm6.KBB.Four.phaseFollows _ _ _ _) fun o ↦
    Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦ follows_whirPQ M1 V2 hf cl

end Lvm6.Whir.PQ.Int.Fmt

end

-- ===== module PQNumD =====
section

/-!
# H-PQ2 integration (CN-INT): P19's escape fields at the deployed sample `rowD`

The escape fields of `MidOKPQ` (sample group, `heS`/`heST`) and `FinOKPQ` (projection `heγ`/`heγT`, query group
`heq`/`heqT`) at the deployed parameters, from CN-PD's `smp_esc_le`, `gam_esc_le`, `query_esc_le` (`ProofsD`) at
`rowD` (`ε₁ = 2023·2^-139`, `εγ = 2^-125`): what remains of these fields for the deployed `M1`, `V2` is that they
carry these thresholds, counts and named-array bounds.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Int

open Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters ProjQuotientTest
open scoped ENNReal

/-- **Level 1's sample-group escape at `rowD`** (`MidOKPQ.heS`, `heST`): sample threshold `2^64`, `159 + 1`
samples, `N₁ = ε₁·|E2|^232` with `rowD`'s `ε₁`. -/
theorem midSmp_D {WI : WtIface E2} {h ℓ n' ℓ' : ℕ} (M : MidLvPQ WI (2 ^ h) ℓ n' ℓ' 159) (V : FinPQ WI n' ℓ' 159)
    (hTs : M.Ts = 2 ^ 64)
    (hN : V.N.N₁ = ENNReal.ofReal (dy CNPD.rowD.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (159 + 1)) :
    eSmpT E2 M.Ts 159 V.N.N₁ < 1 ∧ eSmpT E2 M.Ts 159 V.N.N₁ ≤ Lvm6.Params17BS.εIB_enn := by
  rw [hTs, hN]
  exact ⟨lt_of_le_of_lt CNPD.smp_esc_le Lvm6.Params17BS.εIB_lt_one, CNPD.smp_esc_le⟩

/-- **Level 2's projection escape at `rowD`** (`FinOKPQ.heγ`, `heγT`): threshold `2^60`, `kg = 95`,
`Nγ = εγ·|E2|^132` with `rowD`'s `εγ`. -/
theorem finGam_D {WI : WtIface E2} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (hT : V.Tγ = 2 ^ 60) (hk : V.N.kg = 95)
    (hN : V.N.Nγ = ENNReal.ofReal (dy CNPD.rowD.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (95 + 1)) :
    eSmpT E2 V.Tγ V.N.kg V.N.Nγ < 1 ∧ eSmpT E2 V.Tγ V.N.kg V.N.Nγ ≤ Lvm6.Params17BS.εIB_enn := by
  rw [hT, hk, hN]
  exact ⟨lt_of_le_of_lt CNPD.gam_esc_le Lvm6.Params17BS.εIB_lt_one, CNPD.gam_esc_le⟩

/-- **Level 2's query-group escape** (`FinOKPQ.heq`, `heqT`): `T = 2^53`, `t = 9`, `n = 2^22`, `Θ = 696`. -/
theorem finQry_D {WI : WtIface E2} {ℓ ks : ℕ} (V : FinPQ WI (2 ^ 22) ℓ ks) (hT : V.Tq = 2 ^ 49) (ht : V.t = 9)
    (hΘ : V.N.Θ = 696) :
    eTermθ V.Tq V.t (2 ^ 22) V.N.Θ 0 < 1 ∧ eTermθ V.Tq V.t (2 ^ 22) V.N.Θ 0 ≤ Lvm6.Params17BS.εIB_enn := by
  rw [hT, ht, hΘ]
  exact ⟨lt_of_le_of_lt CNPD.query_esc_le Lvm6.Params17BS.εIB_lt_one, CNPD.query_esc_le⟩

end Lvm6.Whir.PQ.Int


end

-- ===== module ProofsA =====
section

/-!
# CN-PRV-A: obligations P2, P16 and P17a of the H-PQ2 interface (`cnn3/PQInterface.lean`)

* **P2** (`readT_monic_rep`, `readT_of_isMul`): the polynomial-part reading is the same for every monic
  representative `f·(D, P)` of a fraction `(D, P)` with `D` monic. The interface has no named `Prop` for P2
  (INTERFACE.md §3 states it in prose: `(f·P) /ₘ (f·D) = P /ₘ D` for monic `f·D`, `D`); it is stated here over
  the interface's `readT` and `IsMul`.
* **P16** (`p16 : BridgePin`).
* **P17a**: the deployed row `rowPQ` (`ρ.Holds` by kernel `decide`), the short sample
  `shortPQ : Short B32 E2 Row64 110 64` with `Classes` and `Unpacked`, and
  `p17a : NamesAll b shortPQ rowPQ O` (by the interface's `namesAll_of_row`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ

open Polynomial Finset

/-! ## P2: the reading is the same for every monic representative -/

section P2

variable {F : Type} [Field F]

/-- **P2.** `(f·P_u) /ₘ (f·D) = P_u /ₘ D` when `D` and `f·D` are monic. -/
theorem readT_monic_rep {m : ℕ} (D f : F[X]) (P : Lvm6.Whir.Tup F m) (hD : D.Monic)
    (hfD : (f * D).Monic) : readT (f * D) (fun u ↦ f * P u) = readT D P := by
  funext u
  simp only [readT]
  have hf : f ≠ 0 := by rintro rfl; simp at hfD
  refine (div_modByMonic_unique (P u /ₘ D) (f * (P u %ₘ D)) hfD ⟨?_, ?_⟩).1
  · conv_rhs => rw [← modByMonic_add_div (P u) D]
    ring
  · rw [degree_mul, degree_mul]
    by_cases hr : P u %ₘ D = 0
    · rw [hr, degree_zero, WithBot.add_bot]
      exact WithBot.bot_lt_iff_ne_bot.2 (by
        rw [← degree_mul]; exact degree_ne_bot.2 hfD.ne_zero)
    · have := degree_modByMonic_lt (P u) hD
      have hfb : f.degree ≠ ⊥ := degree_ne_bot.2 hf
      obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hfb
      rw [← ha]
      exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) this

/-- **P2, kernel form**: every monic multiple `χ = f·(D, P)` (`IsMul`) of a fraction with `D` monic has the
same reading. -/
theorem readT_of_isMul {m : ℕ} {χ : F[X] × Lvm6.Whir.Tup F m} {D : F[X]} {P : Lvm6.Whir.Tup F m}
    (h : IsMul χ D P) (hD : D.Monic) (hχ : χ.1.Monic) : readT χ.1 χ.2 = readT D P := by
  obtain ⟨f, rfl⟩ := h
  exact readT_monic_rep D f P hD hχ

end P2


/-! ## P16: the pin crossing -/

section P16

open Lvm6.PQFields

/-- `(Σ_t C c_t · p_t) /ₘ q = Σ_t C c_t · (p_t /ₘ q)` for monic `q` over a field, with the `p_t` mapped. -/
private theorem sum_divByMonic_map {B E : Type} [Field B] [Field E] (φ : B →+* E) {ι : Type} (s : Finset ι)
    (c : ι → E) (p : ι → B[X]) {D : B[X]} (hD : D.Monic) :
    (∑ t ∈ s, C (c t) * (p t).map φ) /ₘ D.map φ = ∑ t ∈ s, C (c t) * ((p t /ₘ D).map φ) := by
  refine (div_modByMonic_unique _ (∑ t ∈ s, C (c t) * ((p t %ₘ D).map φ)) (hD.map φ) ⟨?_, ?_⟩).1
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    conv_rhs => rw [← modByMonic_add_div (p t) D]
    rw [Polynomial.map_add, Polynomial.map_mul]
    ring
  · rw [degree_map]
    have hbot : (⊥ : WithBot ℕ) < D.degree := WithBot.bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hD.ne_zero)
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hbot).2 fun t _ ↦ ?_)
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
    rw [zero_add, degree_map]
    exact degree_modByMonic_lt _ hD

/-- **P16.** The pin crossing from crypto-notes' `B32` side to the `E2` lanes. -/
theorem p16 : BridgePin := by
  intro m b g S D P dc r₀ hD hfit hbd
  refine ⟨⟨hD.map _, fun x hxS u ↦ ?_⟩, ⟨natDegree_map_le.trans hbd.1, fun u ↦ ?_⟩, ?_⟩
  · rw [domE_eq_domB 22 (by norm_num), eval_map, eval₂_at_apply, liftT, eval_finsetSum]
    conv_lhs => rw [leaf_eq_sum b g u x]
    rw [mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [eval_mul, eval_C, eval_map, eval₂_at_apply, ← hfit x hxS (u, t)]
    simp only [rereadU, Algebra.smul_def, map_mul]
    ring
  · exact natDegree_sum_le_of_forall_le _ _ fun t _ ↦
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hbd.2 (u, t)))
  · funext u
    exact sum_divByMonic_map _ _ _ _ hD

end P16

/-! ## P17a: the deployed row and the short sample -/

namespace P17a


open ProjQuotientTest Lvm6.PQFields LeanVM.Parameters
open scoped Classical

/-- **The deployed row** (CN-P1's `cnRowUnp`, `RowProbe.lean`): `n = 2^22`, `d = 255`, `L = 32` (`Q = 2^32`),
`s = 1`, `A = 512`, `c = 4`, `r₀ = 3`, `c' = 4`, `r = 209`; unpacked classes, `ℓ = 110` classes of size `2^121`,
`w' = 64` exponents; 10 independent query points; targets `ε₁ = 2^-128`, `εγ = 2^-125`, `εq = 2^-129`. -/
def rowPQ : Row :=
  ⟨4194304,255,32,1,512,4,3,4,209,.unpacked 110 64 (110*2^121) (2^(121*110)),.independent 4194304 10,(1,128),(1,125),
   (1,129),(27955209,150),(17981240,157),1,419,257,257⟩

theorem rowPQ_check : rowPQ.check = true := by decide +kernel

/-- `ρ.Holds` from the kernel-checked certificate. -/
theorem rowPQ_holds : rowPQ.Holds := Row.sound rowPQ_check

/-- Negative control: the same row with 109 classes fails the checker. -/
theorem rowPQ_109_rejected :
    (⟨4194304,255,32,1,512,4,3,4,209,.unpacked 109 64 (109*2^121) (2^(121*109)),.independent 4194304 10,(1,128),
      (1,125),(1,129),(27955209,150),(17981240,157),1,419,257,257⟩ : Row).check = false := by decide +kernel

/-! ### Generators of `E2` over `B32` and their minimal polynomials -/

/-- The generators of `E2` over `B32`. (The finsets below are irreducible: unfolding them would make the
elaborator enumerate `E2` or `Fin (2^119)`.) -/
@[irreducible] noncomputable def Gens : Finset E2 := univ.filter fun ξ : E2 ↦ PolyMultLevels.IsGenerator B32 ξ

theorem mem_Gens {ξ : E2} : ξ ∈ Gens ↔ PolyMultLevels.IsGenerator B32 ξ := by
  rw [Gens, mem_filter]; exact and_iff_right (mem_univ _)

theorem card_Gens : Gens.card = 2 ^ 128 - 2 ^ 64 := by
  rw [← card_gens_B32, Gens]; rfl

theorem natDegree_minpoly_of_gen {ξ : E2} (h : PolyMultLevels.IsGenerator B32 ξ) :
    (minpoly B32 ξ).natDegree = 4 := by
  have hx : IsIntegral B32 ξ := IsIntegral.of_finite B32 ξ
  have := IntermediateField.adjoin.finrank hx
  rw [show IntermediateField.adjoin B32 {ξ} = ⊤ from h, IntermediateField.finrank_top', finrank_B32] at this
  exact this.symm

theorem gen_of_natDegree {ξ : E2} (h : (minpoly B32 ξ).natDegree = 4) : PolyMultLevels.IsGenerator B32 ξ := by
  have hx : IsIntegral B32 ξ := IsIntegral.of_finite B32 ξ
  refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
  rw [IntermediateField.adjoin.finrank hx, IntermediateField.finrank_top', finrank_B32, h]

/-- The generators with minimal polynomial `p` (a class). -/
@[irreducible] noncomputable def fib (p : Polynomial B32) : Finset E2 :=
  Gens.filter fun ξ ↦ minpoly B32 ξ = p

theorem mem_fib {p : Polynomial B32} {ξ : E2} :
    ξ ∈ fib p ↔ PolyMultLevels.IsGenerator B32 ξ ∧ minpoly B32 ξ = p := by
  rw [fib, mem_filter, mem_Gens]

/-- **Each class has four elements**: the roots in `E2` of the (separable, split) minimal polynomial. -/
theorem card_fib {ξ : E2} (h : PolyMultLevels.IsGenerator B32 ξ) : (fib (minpoly B32 ξ)).card = 4 := by
  have hx : IsIntegral B32 ξ := IsIntegral.of_finite B32 ξ
  set p := minpoly B32 ξ with hp
  have e : fib p = (p.rootSet E2).toFinset := by
    ext ξ'
    rw [mem_fib, Set.mem_toFinset, mem_rootSet]
    constructor
    · rintro ⟨-, h'⟩
      exact ⟨minpoly.ne_zero hx, h' ▸ minpoly.aeval B32 ξ'⟩
    · rintro ⟨-, h'⟩
      have hq : p = minpoly B32 ξ' :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) h' (minpoly.monic hx)
      exact ⟨gen_of_natDegree (hq ▸ natDegree_minpoly_of_gen h), hq.symm⟩
  rw [e, Set.toFinset_card]
  rw [← natDegree_minpoly_of_gen h]
  convert card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable B32 ξ)
    (Normal.splits inferInstance ξ)

/-- The minimal polynomials of the generators (the classes). -/
@[irreducible] noncomputable def Pols : Finset (Polynomial B32) := Gens.image (minpoly B32)

theorem mem_Pols {p : Polynomial B32} : p ∈ Pols ↔ ∃ ξ : E2, PolyMultLevels.IsGenerator B32 ξ ∧ minpoly B32 ξ = p := by
  rw [Pols, mem_image]; simp only [mem_Gens]

theorem card_fib_of_mem {p : Polynomial B32} (hp : p ∈ Pols) : (fib p).card = 4 := by
  obtain ⟨ξ, hξ, rfl⟩ := mem_Pols.1 hp
  exact card_fib hξ

theorem card_Pols : 4 * Pols.card = 2 ^ 128 - 2 ^ 64 := by
  have h := card_eq_sum_card_image (minpoly B32) Gens
  rw [card_Gens, ← Pols] at h
  rw [h, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← card_fib_of_mem hp, fib]

theorem card_Pols_ge : 110 * 2 ^ 119 ≤ Pols.card := by
  have := card_Pols
  omega

/-- An injection of `110 × 2^119` slots into the classes. -/
noncomputable def slot : Fin 110 × Fin (2 ^ 119) ↪ Pols :=
  (Function.Embedding.nonempty_of_card_le (by simpa using card_Pols_ge)).some

/-- Class `l` of the sample: the generators whose class fills one of the `2^119` slots of row `l`. -/
@[irreducible] noncomputable def Acl (l : Fin 110) : Finset E2 := univ.biUnion fun k ↦ fib (slot (l, k))

theorem mem_Acl {l : Fin 110} {ξ : E2} : ξ ∈ Acl l ↔ ∃ k, ξ ∈ fib (slot (l, k)) := by
  unfold Acl
  rw [mem_biUnion]
  exact ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, mem_univ _, h⟩⟩

theorem card_Acl (l : Fin 110) : (Acl l).card = 2 ^ 121 := by
  unfold Acl
  rw [card_biUnion]
  · have : ∀ k, (fib (slot (l, k))).card = 4 := fun k ↦ card_fib_of_mem (slot (l, k)).2
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    norm_num
  · intro k _ k' _ hk
    refine disjoint_left.2 fun ξ h h' ↦ hk ?_
    have e := (mem_fib.1 h).2.symm.trans (mem_fib.1 h').2
    exact congrArg Prod.snd (slot.injective (Subtype.ext e))

theorem card_Row64 : Fintype.card Row64 = 64 := by
  simp only [Row64, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- `Row64 ≃ Fin 64` (16 lanes × 4 coordinates). -/
noncomputable def eRow : Row64 ≃ Fin 64 := Fintype.equivFinOfCardEq card_Row64

/-- **The short sample** of the deployed last level: 110 classes of `2^121` generators each (no two classes
conjugate), exponents `a = eRow` (distinct, `< 64`), scalars `λ = 1`. -/
noncomputable def shortPQ : Short B32 E2 Row64 110 64 where
  A := Acl
  gen l ξ h := by
    obtain ⟨k, hk⟩ := mem_Acl.1 h
    exact (mem_fib.1 hk).1
  ne l := card_pos.1 (by rw [card_Acl]; positivity)
  a i := eRow i
  lt i := (eRow i).isLt
  lam _ := 1
  ind t := by
    have : Subsingleton {i : Row64 // (eRow i : ℕ) = t} :=
      ⟨fun i j ↦ Subtype.ext (eRow.injective (Fin.ext (i.2.trans j.2.symm)))⟩
    rcases isEmpty_or_nonempty {i : Row64 // (eRow i : ℕ) = t} with h | h
    · exact linearIndependent_empty_type
    · obtain ⟨i⟩ := h
      exact LinearIndependent.of_subsingleton i one_ne_zero

theorem shortPQ_classes : shortPQ.Classes := by
  intro l l' hl ξ hξ ξ' hξ' e
  obtain ⟨k, hk⟩ := mem_Acl.1 (show ξ ∈ Acl l from hξ)
  obtain ⟨k', hk'⟩ := mem_Acl.1 (show ξ' ∈ Acl l' from hξ')
  have e' := (mem_fib.1 hk).2.symm.trans (e.trans (mem_fib.1 hk').2)
  exact hl (congrArg Prod.fst (slot.injective (Subtype.ext e')))

theorem shortPQ_unpacked : shortPQ.Unpacked := fun _ _ h ↦ eRow.injective (Fin.ext h)

theorem shortPQ_sum : ∑ l, (shortPQ.A l).card ≤ 110 * 2 ^ 121 := by
  simp [shortPQ, card_Acl]

theorem shortPQ_prod : 2 ^ (121 * 110) ≤ ∏ l, (shortPQ.A l).card := by
  simp only [shortPQ, card_Acl, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  exact le_rfl

end P17a

open P17a Lvm6.PQFields LeanVM.Parameters in
/-- **P17a.** `NamesAll` at the deployed row and short sample, for every `B32`-basis `b` of `E2` and every `O`. -/
theorem p17a (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row64) : NamesAll b shortPQ rowPQ O :=
  namesAll_of_row b shortPQ O rowPQ_holds rfl (by decide) rfl rfl (by norm_num) shortPQ_classes
    shortPQ_unpacked shortPQ_sum shortPQ_prod

end Lvm6.Whir.PQ

end

-- ===== module ProofsI =====
section

/-!
# CN-PI: P17a under the one-set sample law (PROVER-RULES rule 6, FIX-A)

* `rowOne`: CN-P1's one-set packed row (`cnRowOne`, `RowProbe.lean`), `ℓ = 116`, `w' = 16`,
  `a₀ = 2^128 − 2^65`; `rowOne.Holds` by kernel `decide`.
* `shortOne b : Short B32 E2 Row64 116 16`: every set `A l` is the set of generators of `E2` over `B32`,
  i.e. `{ξ | ξ.im ≠ 0}` (N1's `isGen_B32_iff`), of size `2^128 − 2^64`; row `(u, c)` (lane `u`, coordinate `c`)
  has exponent `a (u, c) = u ∈ Fin 16` and scalar `λ (u, c) = b c`, so the four rows of one exponent carry the
  `B32`-basis `b`.
* `p17a_one b O : NamesAll b (shortOne b) rowOne O`, through `row_one_set` (the interface's `namesAll_of_row` is
  the unpacked-classes route, so this is its one-set twin, `namesAll_of_row_one`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ

open Polynomial Finset

namespace P17aOne

open ProjQuotientTest Lvm6.PQFields LeanVM.Parameters
open scoped Classical

/-- **One-set twin of `namesAll_of_row`**: `row_one_set` + `card_B32` + `finrank_B32` ⇒ `NamesAll`, given a
certified row with law `.one ℓ w' a₀`, `ρ.Q = 2^32`, `ρ.c = 4`, `2^22 ≤ ρ.n`, and a short sample whose sets all
have one size `a ≥ a₀`. -/
theorem namesAll_of_row_one {ℓ w' : ℕ} (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w')
    {ρ : Row} (O : Finset Row64) (h : ρ.Holds) (hQ : ρ.Q = 2 ^ 32) (hn : 2 ^ 22 ≤ ρ.n) (hK : ρ.c = 4)
    {a₀ a : ℕ} (hl : ρ.law = .one ℓ w' a₀) (hw : 0 < w') (ha : ∀ l, (𝒮.A l).card = a) (h1 : a₀ ≤ a) :
    NamesAll b 𝒮 ρ O := fun _ ↦
  row_one_set h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw
    ha h1

/-- **The deployed one-set row** (CN-P1's `cnRowOne`): `n = 2^22`, `d = 255`, `L = 32` (`Q = 2^32`), `s = 1`,
`A = 512`, `c = 4`, `r₀ = 3`, `c' = 4`, `r = 209`; one set of at least `2^128 − 2^65` generators, packed,
`ℓ = 116`, `w' = 16`; 10 independent query points; targets `ε₁ = 2^-128`, `εγ = 2^-125`, `εq = 2^-129`. -/
def rowOne : Row :=
  ⟨4194304,255,32,1,512,4,3,4,209,.one 116 16 (2^128-2^65),.independent 4194304 10,(1,128),(1,125),(1,129),
   (27955209,150),(17981240,157),1,419,257,257⟩

theorem rowOne_check : rowOne.check = true := by decide +kernel

/-- `ρ.Holds` from the kernel-checked certificate. -/
theorem rowOne_holds : rowOne.Holds := Row.sound rowOne_check

/-- Negative control: the same row with 114 samples fails the checker. (At 115 the kernel's reduction of
`check` gets stuck, so 116 is not certified minimal; 114, 113 and 110 are rejected.) -/
theorem rowOne_114_rejected :
    (⟨4194304,255,32,1,512,4,3,4,209,.one 114 16 (2^128-2^65),.independent 4194304 10,(1,128),(1,125),(1,129),
      (27955209,150),(17981240,157),1,419,257,257⟩ : Row).check = false := by decide +kernel

/-- The generators of `E2` over `B32`, as the verifier tests them: `ξ.im ≠ 0`. -/
@[irreducible] noncomputable def GensIm : Finset E2 := univ.filter fun ξ : E2 ↦ ξ.im ≠ 0

theorem mem_GensIm {ξ : E2} : ξ ∈ GensIm ↔ ξ.im ≠ 0 := by
  rw [GensIm, mem_filter]; exact and_iff_right (mem_univ _)

theorem gen_of_mem_GensIm {ξ : E2} (h : ξ ∈ GensIm) : PolyMultLevels.IsGenerator B32 ξ :=
  (isGen_B32_iff ξ).2 (mem_GensIm.1 h)

theorem card_GensIm : GensIm.card = 2 ^ 128 - 2 ^ 64 := by
  rw [← card_gens_B32]
  congr 1
  ext ξ
  rw [mem_GensIm, mem_filter, isGen_B32_iff]
  exact (and_iff_right (mem_univ _)).symm

/-- The 16 lanes, numbered. -/
noncomputable def eLane : (Fin (0 + 4) → Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by simp)

/-- **The one-set short sample** for a basis `b`: `A l = {ξ | ξ.im ≠ 0}` for all 116 samples, exponent of row
`(u, c)` the lane number of `u`, scalar `b c`. -/
noncomputable def shortOne (b : Module.Basis (Fin 4) B32 E2) : Short B32 E2 Row64 116 16 where
  A _ := GensIm
  gen _ _ h := gen_of_mem_GensIm h
  ne _ := card_pos.1 (by rw [card_GensIm]; norm_num)
  a i := eLane i.1
  lt i := (eLane i.1).isLt
  lam i := b i.2
  ind t := by
    have hinj : Function.Injective fun i : {i : Row64 // (eLane i.1 : ℕ) = t} ↦ i.1.2 := by
      intro i j e
      refine Subtype.ext (Prod.ext (eLane.injective (Fin.ext (i.2.trans j.2.symm))) e)
    exact b.linearIndependent.comp _ hinj

theorem shortOne_card (b : Module.Basis (Fin 4) B32 E2) (l : Fin 116) :
    ((shortOne b).A l).card = 2 ^ 128 - 2 ^ 64 := card_GensIm

/-- Every set of the one-set sample is exactly the set of generators (`ξ.im ≠ 0`). -/
theorem shortOne_A (b : Module.Basis (Fin 4) B32 E2) (l : Fin 116) (ξ : E2) :
    ξ ∈ (shortOne b).A l ↔ ξ.im ≠ 0 := mem_GensIm

/-- The one-set sample is not a classes sample (any two sets share a generator), so `namesAll_of_row` does not
apply to it: the twin above is needed. -/
theorem shortOne_not_classes (b : Module.Basis (Fin 4) B32 E2) : ¬ (shortOne b).Classes := by
  intro h
  obtain ⟨ξ, hξ⟩ := (shortOne b).ne 0
  exact h 0 1 (by decide) ξ hξ ξ hξ rfl

end P17aOne

open P17aOne Lvm6.PQFields LeanVM.Parameters in
/-- **P17a under the one-set law.** `NamesAll` at the deployed one-set row and short sample, for every
`B32`-basis `b` of `E2` and every `O`. -/
theorem p17a_one (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row64) : NamesAll b (shortOne b) rowOne O :=
  namesAll_of_row_one b (shortOne b) O rowOne_holds rfl (by decide) rfl rfl (by norm_num) (shortOne_card b)
    (by norm_num)

/-! ## P18, the block-fold challenge as a threshold group (incomplete; see the report)

The block fold's `ζ` is one `E2` value, drawn by the threshold group `grpT Tζ 0` and **refused unless it is a
generator of `E2` over `B32`** (`ζ.im ≠ 0`, VERDICT2: `block_fold_gap` needs `IsGenerator B₀ ζ`). With
`B₀ = B = B32`, `F = E2`: P1's `block_fold_error` over the set of generators bounds the bad accepted `ζ` (roots of
`Ψ ≠ 0`) by `r₀ + max(deg h, e + ⌊d/μ⌋)` (deployed `r₀ + H − 1 = 18`), and `block_fold_defect` turns every other
accepted `ζ` into `∂'φ ≠ 0` once the check `Φ(v') = h(ζ)` passes. -/

namespace P18

open ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram
open scoped Classical ENNReal

variable {I W : Type} [Fintype I] [Fintype W] {μ d r₀ e : ℕ} (σ : PolyMultLevels.Split B32 B32 I μ)

/-- The bad accepted block-fold challenges: generators `ζ` (`ζ.im ≠ 0`) that are roots of `Ψ`. -/
noncomputable def bfBad {φ : Vec B32 W} (hD : φ.1.Monic) (h : E2[X]) (y : W × I → E2[X]) : Finset E2 :=
  univ.filter fun ζ : E2 ↦ ζ.im ≠ 0 ∧ (Psi σ hD h y).eval ζ = 0

/-- **The count of bad accepted `ζ`**, from P1's `block_fold_error` over the generators (`Zs = GensIm`). -/
theorem card_bfBad_le {φ : Vec B32 W} (hD : φ.1.Monic) (hn : nrm d φ ≤ r₀) {h : E2[X]}
    {y : W × I → E2[X]} (hy : ∀ j, (y j).natDegree ≤ e) (hΨ : Psi σ hD h y ≠ 0) :
    (bfBad σ hD h y).card ≤ r₀ + max h.natDegree (e + d / μ) := by
  have hE := block_fold_error (σ := σ) hD hn hy hΨ P17aOne.GensIm
  have hpos : (0 : ℝ) < (P17aOne.GensIm.card : ℝ) := by
    rw [P17aOne.card_GensIm]; norm_num
  rw [PolyMultLevels.Pr, Fintype.card_coe, Module.finrank_self, one_mul,
    div_le_div_iff_of_pos_right hpos] at hE
  have e1 : (univ.filter fun ζ : P17aOne.GensIm ↦ (Psi σ hD h y).eval ζ.1 = 0).card =
      (bfBad σ hD h y).card := by
    refine Finset.card_bij (fun ζ _ ↦ ζ.1) (fun ζ hζ ↦ ?_) (fun _ _ _ _ e ↦ Subtype.ext e) (fun ζ hζ ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hζ
      simp only [bfBad, mem_filter, mem_univ, true_and]
      exact ⟨P17aOne.mem_GensIm.1 ζ.2, hζ⟩
    · simp only [bfBad, mem_filter, mem_univ, true_and] at hζ
      exact ⟨⟨ζ, P17aOne.mem_GensIm.2 hζ.1⟩, by simp [hζ.2], rfl⟩
  have hE' : ((univ.filter fun ζ : P17aOne.GensIm ↦ (Psi σ hD h y).eval ζ.1 = 0).card : ℝ) ≤
      ((r₀ + max h.natDegree (e + d / μ) : ℕ) : ℝ) := by convert hE
  rw [← e1]
  exact_mod_cast hE'

/-- **The `ζ` group's escape** at threshold `T`: the bad draws of the one-value group `grpT T 0` are the bad
accepted `ζ`, so `grpTE ≤ thrP T · (r₀ + max(deg h, e + ⌊d/μ⌋)) / |E2|`. -/
theorem grpTE_bf_le (T : ℕ) {φ : Vec B32 W} (hD : φ.1.Monic) (hn : nrm d φ ≤ r₀) {h : E2[X]}
    {y : W × I → E2[X]} (hy : ∀ j, (y j).natDegree ≤ e) (hΨ : Psi σ hD h y ≠ 0) :
    grpTE E2 T 0 (fun u ↦ ¬ ((u 0).im ≠ 0 → (Psi σ hD h y).eval (u 0) ≠ 0)) ≤
      thrP T * (((r₀ + max h.natDegree (e + d / μ) : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpTE, pow_one]
  gcongr
  have : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ ((u 0).im ≠ 0 → (Psi σ hD h y).eval (u 0) ≠ 0)).card =
      (bfBad σ hD h y).card := by
    refine Finset.card_bij (fun u _ ↦ u 0) (fun u hu ↦ ?_) (fun u _ u' _ e ↦ ?_) (fun ζ hζ ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and, not_imp, not_not] at hu
      simp only [bfBad, mem_filter, mem_univ, true_and]
      exact hu
    · funext i
      have : i = 0 := Fin.ext (by omega)
      rw [this]; exact e
    · simp only [bfBad, mem_filter, mem_univ, true_and] at hζ
      exact ⟨fun _ ↦ ζ, by simpa using hζ, rfl⟩
  calc _ = (bfBad σ hD h y).card := by convert this
    _ ≤ _ := card_bfBad_le σ hD hn hy hΨ

/-- **The `ζ` group spec** (the leader's threshold group rule): from any invariant of the commitments under which
`Ψ ≠ 0`, the drawn `ζ` is not a bad accepted one, escape `thrP T · (r₀ + max(deg h, e + ⌊d/μ⌋)) / |E2|`. -/
noncomputable def bfGrpSpec (T : ℕ) (hT : T ≤ 2 ^ 64) (Inv : List (ℕ × ℕ × Word) → Prop)
    (φ : List (ℕ × ℕ × Word) → Vec B32 W) (hD : ∀ cs, (φ cs).1.Monic) (h : List (ℕ × ℕ × Word) → E2[X])
    (y : List (ℕ × ℕ × Word) → W × I → E2[X]) (k : ℕ)
    (hgood : ∀ cs, Inv cs → nrm d (φ cs) ≤ r₀ ∧ (∀ j, (y cs j).natDegree ≤ e) ∧
      Psi σ (hD cs) (h cs) (y cs) ≠ 0 ∧ r₀ + max (h cs).natDegree (e + d / μ) ≤ k)
    (he : thrP T * ((k : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) < 1) :
    Spec (chalE2T.grpT T 0) (fun h₀ ↦ Inv (commits h₀))
      (fun v h₀ ↦ (gv (k := 1) v 0).im ≠ 0 →
        (Psi σ (hD (commits h₀)) (h (commits h₀)) (y (commits h₀))).eval (gv (k := 1) v 0) ≠ 0)
      (thrP T * ((k : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞))) 0 0 :=
  chalE2T.grpSpecT T 0 hT Inv (fun u cs ↦ (u 0).im ≠ 0 → (Psi σ (hD cs) (h cs) (y cs)).eval (u 0) ≠ 0) _ he
    fun cs hI ↦ by
      obtain ⟨hn, hy, hΨ, hk⟩ := hgood cs hI
      refine (grpTE_bf_le σ T (hD cs) hn hy hΨ).trans ?_
      gcongr

/-- **The block fold's doom on an accepted good `ζ`** (P1's `block_fold_defect`): if `ζ` is a generator, not a
root of `Ψ`, and the check `Φ(v') = h(ζ)` passes for a representative `g` of `v'`, then `∂'φ ≠ 0` in
`ℛ' = B32[X]/m_ζ(σ)`. -/
theorem bf_defect_ne {y : W × I → E2[X]} {Φ : B32[X] → E2} {Mu : W → B32[X]} {ζ : E2}
    (hF : Folding σ ζ y Φ Mu) {φ : Vec B32 W} (hD : φ.1.Monic) {h : E2[X]} (hΨ : (Psi σ hD h y).eval ζ ≠ 0)
    {g : B32[X]} (hg : Φ g = h.eval ζ) :
    defect (R := FoldMod σ ζ) (fun i ↦ Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ ≠ 0 :=
  block_fold_defect (σ := σ) hF hD hΨ hg

/-- **The final claim has gap 4** for an accepted `ζ` (P1's `block_fold_gap`, `L = E2`): the admissibility that
`NamesBridge`'s `fc` needs (`c' = 4`). -/
theorem bf_gap {ζ : E2} (hζ : ζ.im ≠ 0) : Gap B32 (FoldMod σ ζ) 4 := by
  have := block_fold_gap (L := E2) (σ := σ) (by simp) ((isGen_B32_iff ζ).2 hζ)
  rwa [finrank_B32] at this

end P18

/-! ## P17b, the two counting steps of `NamesBridge` (incomplete; see the report)

`NamesBridge` turns crypto-notes' `Pr` bounds into the counts of `SmpCount`. The two conversions are generic in
the encodings: a map `enc : A → C` with uniform fibres `c₀` on the accepted draws carries `Pr_C(bad) ≤ ε` to
`#{accepted a | bad (enc a)} ≤ ε · card A`. They serve both the sample (`coin`, FIX-B's fibre premise, `N₁`) and the
projection (`γ`'s encoding, `Nγ`). -/

namespace P17b

open scoped Classical ENNReal

/-- **Pr to count through uniform fibres.** If every `c : C` has exactly `c₀` accepted preimages under `enc`, then
the accepted `a` with `enc a` bad number at most `ε · |A|`, for `Pr_C(bad) ≤ ε`. -/
theorem card_bad_le_of_fibres {A C : Type} [Fintype A] [Fintype C] (enc : A → C) (acc : A → Prop)
    (c₀ : ℕ) (hfib : ∀ c, (Finset.univ.filter fun a ↦ acc a ∧ enc a = c).card = c₀) (bad : C → Prop)
    {ε : ℝ} (hε : PolyMultLevels.Pr bad ≤ ε) :
    ((Finset.univ.filter fun a ↦ acc a ∧ bad (enc a)).card : ℝ≥0∞) ≤
      ENNReal.ofReal ε * (Fintype.card A : ℝ≥0∞) := by
  -- the accepted bad draws are the union of the fibres over the bad values
  have hsplit : (Finset.univ.filter fun a ↦ acc a ∧ bad (enc a)).card =
      c₀ * (Finset.univ.filter bad).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := enc) (t := Finset.univ.filter bad)]
    · rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← hfib c]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hc⟩, rfl⟩
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      exact ha.2
  have hacc : c₀ * Fintype.card C ≤ Fintype.card A := by
    have : (Finset.univ.filter fun a ↦ acc a).card = c₀ * Fintype.card C := by
      rw [Finset.card_eq_sum_card_fiberwise (f := enc) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        Finset.sum_congr rfl fun c _ ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ]
      rw [← hfib c]
      congr 1
      ext a
      simp
    rw [← this]
    exact Finset.card_le_univ _
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [hsplit, this, mul_zero, Nat.cast_zero]; exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    simpa using this
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rw [hsplit]
  have key : ((c₀ * (Finset.univ.filter bad).card : ℕ) : ℝ) ≤ ε * (Fintype.card A : ℝ) := by
    push_cast
    calc (c₀ : ℝ) * (Finset.univ.filter bad).card ≤ c₀ * (ε * Fintype.card C) := by gcongr
      _ = ε * ((c₀ * Fintype.card C : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ε * Fintype.card A := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card A),
    ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key

end P17b

end Lvm6.Whir.PQ


end

-- ===== module ProofsD2 =====
section

/-!
# CN-PD2: the deployed named array `V2.N`, P17b at `V2.N`, P18c at `V2`

Continues CN-PD's `ProofsD.lean` (FORMAT-HPQ2 §2.1, §2.3, §3, §5, §7).

**Deviation from FORMAT §7 (approved, extractor-internal):** `post = id`. FORMAT's reading is
`trunc_H ∘ (P /ₘ D)` per component. The level-2 weights (`WtE.den`, `denE 8`) read only the low part
`lowMsgF 8` (the remainder mod `W_8`), so `den w (id (readT D P))` is the claim on the low part of the
polynomial part; the extractor reads `readT D P` itself (`den_rd_liftV`: what is weighed is the novel low part
`(P/ₘD) mod W_8` of the lifted `B32` quotients).

Contents:
* **`V2.N`** (`N2`): `nm` (`nmD`, Theorem 1G's named fraction from `Names` at `rowD`, filtered to norm `≤ 3`,
  lifted by `liftV`), `qw` (`qwD`, the residue form `genc γ` on crypto-notes' `word`, values in `B32`), `ker`
  (`kerD`, the lift of `𝒩(S)`), `Resp` (`RespD`, `B32` coefficients in the novel basis, `code_255` unread), the
  counts `ε₁·|E2|^232`, `εγ·|E2|^132`; **`V2`** (`FinPQ`, `inner = innerD`, `WOK = wokE 8 4`).
* **P17b**: `smpCount_V2 : SmpCount (N2 b)` (and `namesBridge_V2`). The projection encoding `genc` is
  injective (`genc_inj`) into a space no larger than the draws (`card_hom_le`); the coin encoding is
  injective on accepted samples (`coinD_injOn`); `Found` at `genc γ` gives `GammaGood` (`gammaGood_of_found`).
* **P18c**: `runDet_V2 : RunDetPQ (V2 b)`.
* The cheap `FinOKPQ` fields at `V2`: `hcom_V2`, `hdom_V2`, `hc_V2`, `hch_V2`, `ht_V2`, `hpos_V2`, `hA_V2`,
  `hTγ_V2`, `hTq_V2`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

namespace Lvm6.Whir.PQ.CNPD2

open Polynomial Finset ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ.CNPD
open scoped ENNReal

/-! ## The sample (FORMAT §2.1) -/

/-- The draw index of `ξ_l`: `d_{2l}`. -/
def ixi (l : Fin 80) : Fin (159 + 1) := ⟨2 * l, by omega⟩

/-- The draw index of `α_l`: `d_{2l+1}`. -/
def ixa (l : Fin 80) : Fin (159 + 1) := ⟨2 * l + 1, by omega⟩

/-- **`smpOK`**: every `ξ_l = d_{2l}` generates `E2` over `B32` (`ξ_l.im ≠ 0`). -/
@[irreducible] def smpOKD (s : Fin (159 + 1) → E2) : Bool := decide (∀ l : Fin 80, (s (ixi l)).im ≠ 0)

/-- A fixed generator (`ω`), the coin of a refused `ξ_l` (never used on accepted samples). -/
noncomputable def gen0 : (GensD : Finset E2) := ⟨omega, mem_GensD.2 (by rw [omega_im]; exact one_ne_zero)⟩

variable (b : Module.Basis (Fin 4) B32 E2)

/-- **`coin`**: the identity on accepted draws, `o l = (ξ_l, α_l) = (d_{2l}, d_{2l+1})`. -/
noncomputable def coinD (s : Fin (159 + 1) → E2) : (shortD b).Coins := fun l ↦
  (if h : (s (ixi l)).im ≠ 0 then ⟨s (ixi l), mem_GensD.2 h⟩ else gen0, s (ixa l))

/-- **`ans`**: the 80 answer values `v_t` as an element of `𝒮.Mod (coin s) = E2^80`. -/
noncomputable def ansD (s : Fin (159 + 1) → E2) (v : List E2) : (shortD b).Mod (coinD b s) :=
  Module.AEval.of B32 (Fin 80 → E2) _ fun t ↦ v.getD t 0

/-! ## The final claim of an admissible inner output (FORMAT §5) -/

theorem zeta'_im {o : OutD} (h : admD o) : (zeta' o).im ≠ 0 := by
  have hc : cE ≠ 0 := by
    rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)
  have hre : cE = algebraMap K E2 cE.re := eq_algebraMap_of_im (im_of_mem_B32 (cB 4).2)
  have hre0 : cE.re ≠ 0 := by
    intro h0; rw [h0, map_zero] at hre; exact hc hre
  rw [zeta', hre, ← Algebra.smul_def, QuadraticAlgebra.im_smul, smul_eq_mul]
  exact mul_ne_zero hre0 h

/-- **The final claim** `(ℛ' = FoldMod σ ζ', ψ' = Mu, v')` of an admissible output: gap `4 = c'`. -/
noncomputable def fcD (bo : OutD) (ha : admD bo) : FClaim rowD.c' where
  R := FoldMod splitD (zeta' bo)
  gap := P18.bf_gap splitD (zeta'_im ha)
  ψ' i := Ideal.Quotient.mk _ (MuD b bo i)
  v' := vD bo

/-! ## The projection `γ` (FORMAT §2.3 `Γ`, §3): the deployed residue form

`γ = (γ_0..γ_115, γ_{0,0}..γ_{0,15})` (draws `e_0..e_131`) acts on `ℛ × ℛ'` as
`(m, m') ↦ τ(Σ_t γ_t m_t + c·top((γ_0 · m') mod N))`, with `τ = b.coord 0` (coordinate `a0` for FORMAT's
basis), `γ_0(X) = Σ_u γ_{0,u} X_u`, `N = W_4 − ζ'` (monic; FORMAT's `N = Ŵ_4 + ζ = c⁻¹ N`), `c = W_4(β_4)`,
and `top` the coefficient of `X^15`. On the word's column this is FORMAT's `τ(G_E(x))`: the `ℛ'` term
`(γ_0(x)·Lr(x) + W(x))/N̂(x)` is `c·top(γ_0·(x − X)⁻¹(Lr(x) − V))`. -/

/-- `τ`: coordinate 0 in the basis `b`. -/
noncomputable def tau : E2 →ₗ[B32] B32 := b.coord 0

/-- `N = W_4 − ζ'` over `E2` (monic, degree 16). -/
noncomputable def Nz (z : E2) : E2[X] := W4B.map (algebraMap B32 E2) - C z

theorem natDegree_W4map : (W4B.map (algebraMap B32 E2)).natDegree = 16 := by
  rw [natDegree_map, W4B, natDegree_vanB]; norm_num

theorem W4B_monic : W4B.Monic := vanB_monic 4

theorem Nz_monic (z : E2) : (Nz z).Monic := by
  refine Monic.sub_of_left (W4B_monic.map _) (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (W4B_monic.map _).ne_zero, natDegree_W4map]; norm_num

theorem natDegree_Nz (z : E2) : (Nz z).natDegree = 16 := by
  rw [Nz, natDegree_sub_C, natDegree_W4map]

/-- `W_4 ≡ ζ'` modulo `N`: `N ∣ G(W_4) − G(ζ')` for every `G ∈ B32[X]`. -/
theorem Nz_dvd (z : E2) (G : B32[X]) :
    Nz z ∣ (aeval W4B G).map (algebraMap B32 E2) - C (aeval z G) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := G.map (algebraMap B32 E2))
  refine ⟨q.comp (W4B.map (algebraMap B32 E2)), ?_⟩
  rw [← comp_eq_aeval, Polynomial.map_comp, ← eval_map_algebraMap]
  calc (G.map (algebraMap B32 E2)).comp (W4B.map (algebraMap B32 E2)) -
        C ((G.map (algebraMap B32 E2)).eval z)
      = (G.map (algebraMap B32 E2) - C ((G.map (algebraMap B32 E2)).eval z)).comp
          (W4B.map (algebraMap B32 E2)) := by rw [sub_comp, C_comp]
    _ = Nz z * q.comp (W4B.map (algebraMap B32 E2)) := by
        rw [hq, mul_comp, sub_comp, X_comp, C_comp]; rfl

/-- `p ↦ c·top((γ_0 · p) mod N)` on `B32[X]`. -/
noncomputable def lamT (z : E2) (g0 : E2[X]) : B32[X] →ₗ[B32] E2 where
  toFun p := cE * ((g0 * p.map (algebraMap B32 E2)) %ₘ Nz z).coeff 15
  map_add' p q := by rw [Polynomial.map_add, mul_add, add_modByMonic, coeff_add, mul_add]
  map_smul' c p := by
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C, RingHom.id_apply, Algebra.smul_def,
      show g0 * (C (algebraMap B32 E2 c) * p.map (algebraMap B32 E2)) =
        algebraMap B32 E2 c • (g0 * p.map (algebraMap B32 E2)) by rw [smul_eq_C_mul]; ring,
      smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    ring

theorem lamT_eq_zero (z : E2) (g0 : E2[X]) {p : B32[X]} (h : Nz z ∣ p.map (algebraMap B32 E2)) :
    lamT z g0 p = 0 := by
  show cE * _ = 0
  rw [(modByMonic_eq_zero_iff_dvd (Nz_monic z)).2 (dvd_mul_of_dvd_right h _), coeff_zero, mul_zero]

theorem lamT_ideal (z : E2) (g0 : E2[X]) {p : B32[X]}
    (hp : p ∈ Ideal.span {aeval splitD.sg (minpoly B32 z)}) : lamT z g0 p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨r, rfl⟩ := hp
  refine lamT_eq_zero z g0 ?_
  rw [Polynomial.map_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

theorem lamT_congr {z : E2} {g0 : E2[X]} {p q : B32[X]}
    (h : (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 z)}) p) = Ideal.Quotient.mk _ q) :
    lamT z g0 p = lamT z g0 q := by
  rw [Ideal.Quotient.eq] at h
  have := lamT_ideal z g0 h
  rwa [map_sub, sub_eq_zero] at this

/-- The residue form on `ℛ' = FoldMod σ ζ'`. -/
noncomputable def lamQ (z : E2) (g0 : E2[X]) : FoldMod splitD z →ₗ[B32] E2 where
  toFun m := lamT z g0 (Quotient.out m)
  map_add' m m' := by
    rw [← map_add]
    exact lamT_congr (by rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out])
  map_smul' c m := by
    rw [RingHom.id_apply, ← map_smul]
    refine lamT_congr ?_
    rw [Ideal.Quotient.mk_out, ← Ideal.Quotient.mkₐ_eq_mk B32, map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mk_out]

theorem lamQ_mk (z : E2) (g0 : E2[X]) (p : B32[X]) :
    lamQ z g0 (Ideal.Quotient.mk _ p) = lamT z g0 p :=
  lamT_congr (Ideal.Quotient.mk_out _)

/-- `m ↦ Σ_t γ_t m_t` on `E2^80`. -/
noncomputable def rfun (γ : Fin (95 + 1) → E2) : (Fin 80 → E2) →ₗ[B32] E2 where
  toFun m := ∑ t : Fin 80, γ ⟨t, by omega⟩ * m t
  map_add' m m' := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c m := by simp only [Pi.smul_apply, mul_smul_comm, ← smul_sum, RingHom.id_apply]

/-- `γ_0(X) = Σ_u γ_{0,u} X_u` (novel basis). -/
noncomputable def gam0 (γ : Fin (95 + 1) → E2) : E2[X] :=
  ∑ u : Fin 16, C (γ ⟨80 + u, by omega⟩) * (novelB u).map (algebraMap B32 E2)

/-- **The encoding of the projection draws** as crypto-notes' `γ : (ℛ × ℛ') × (O → B) →ₗ[B] B^s`
(`O = ∅`, `s = 1`). -/
noncomputable def genc (o : (shortD b).Coins) (bo : OutD) (γ : Fin (95 + 1) → E2) :
    ((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row64) → B32) →ₗ[B32]
      Fin 1 → B32 :=
  LinearMap.pi fun _ ↦ tau b ∘ₗ
    (rfun γ ∘ₗ (Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (o l).1.1).symm.toLinearMap ∘ₗ
        LinearMap.fst B32 _ _ + lamQ (zeta' bo) (gam0 γ) ∘ₗ LinearMap.snd B32 _ _) ∘ₗ
      LinearMap.fst B32 _ _

/-! ## The response (FORMAT §3, §4.1 "Decoding `Resp`") -/

/-- `Σ_{i<k} bit_i(c)·2^i = c` for `c < 2^k`. -/
theorem sum_testBit : ∀ (k c : ℕ), c < 2 ^ k → ∑ i ∈ range k, (if c.testBit i then 2 ^ i else 0) = c
  | 0, c, hc => by simp at hc; simp [hc]
  | k + 1, c, hc => by
    rw [sum_range_succ', Nat.testBit_zero]
    have ih := sum_testBit k (c / 2) (by rw [pow_succ] at hc; omega)
    have e : ∀ i ∈ range k, (if c.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (if (c / 2).testBit i then 2 ^ i else 0) := fun i _ ↦ by
      rw [Nat.testBit_succ]; split_ifs <;> ring
    rw [sum_congr rfl e, ← mul_sum, ih]
    have := Nat.div_add_mod c 2
    split_ifs with h <;> simp at h <;> omega

/-- The novel basis `X_c = Π_{i < 8, bit i of c} Ŵ_i` over `B32` (`c < 256`). -/
noncomputable def novel8 (c : ℕ) : B32[X] := ∏ i ∈ range 8, if c.testBit i then WhB i else 1

theorem natDegree_novel8_le {c : ℕ} (hc : c < 2 ^ 8) : (novel8 c).natDegree ≤ c := by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ range 8, (if c.testBit i then WhB i else 1).natDegree ≤
      if c.testBit i then 2 ^ i else 0 := fun i _ ↦ by
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (natDegree_vanB i).le
    · simp
  exact (sum_le_sum this).trans (sum_testBit 8 c hc).le

/-- `code_c`: the 32-bit half `c mod 2` of the **raw** 64-bit integer of word `⌊c/2⌋` of the response
(FORMAT §4.1, `pq2.rs:718-720`: `g_c = expand((words[c/2] >> 32·(c%2)) as u32)`). A read word arrives as
`⟨K.ofBits w, 0⟩`, and `(K.ofBits w).toBitVec.toNat = w` for `w < 2^64`. -/
noncomputable def codeAt (rv : List E2) (c : ℕ) : ℕ :=
  if c % 2 = 0 then (rv.getD (c / 2) 0).re.toBitVec.toNat % 2 ^ 32
  else (rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ 32 % 2 ^ 32

/-- **The response** `g = Σ_{c < 255} expand(code_c) X_c ∈ B32[X]` (`code_255` is not read). -/
noncomputable def respB (rv : List E2) : B32[X] := ∑ c ∈ range 255, C (ptB (codeAt rv c)) * novel8 c

theorem respB_degree (rv : List E2) : (respB rv).degree < 255 := by
  have : (respB rv).natDegree ≤ 254 := natDegree_sum_le_of_forall_le _ _ fun c hc ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novel8_le (by simp at hc; omega)).trans (by simp at hc; omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (254 : ℕ) < 255))

/-- The response as crypto-notes' `g : Fin s → B[X]_{<d}` (`s = 1`, `d = 255`). -/
noncomputable def respG (rv : List E2) : Fin 1 → degreeLT B32 255 :=
  fun _ ↦ ⟨respB rv, mem_degreeLT.2 (respB_degree rv)⟩

/-- **`Resp`**: the response over `E2`. -/
noncomputable def RespD (rv : List E2) : E2[X] := (respB rv).map (algebraMap B32 E2)

/-! ### Completeness control: FORMAT §4.1's encoding decodes back -/

theorem domB32_bijective : Function.Bijective (domB 32 le_rfl) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨domB_injective 32 le_rfl, by simp [card_B32]⟩

/-- `contract` on `B32`: the code `v < 2^32` with `expand v = b` (`domB 32` is a bijection). -/
noncomputable def codeB (b : B32) : ℕ := ((Equiv.ofBijective _ domB32_bijective).symm b : ℕ)

theorem codeB_lt (b : B32) : codeB b < 2 ^ 32 := ((Equiv.ofBijective _ domB32_bijective).symm b).isLt

theorem ptB_codeB (b : B32) : ptB (codeB b) = b := by
  have e : (⟨codeB b % 2 ^ 32, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ 32)) =
      (Equiv.ofBijective _ domB32_bijective).symm b := Fin.ext (Nat.mod_eq_of_lt (codeB_lt b))
  rw [ptB, e]
  exact Equiv.ofBijective_apply_symm_apply _ domB32_bijective b

/-- **FORMAT §4.1's encoding** of the response coefficients `g_0..g_255`: word `k` is the integer
`code(g_2k) | code(g_2k+1) << 32`, which the read delivers as `⟨K.ofBits ·, 0⟩`. -/
noncomputable def wordsOf (g : ℕ → B32) : List E2 :=
  List.ofFn fun k : Fin 128 ↦ (⟨K.ofBits (codeB (g (2 * k)) + 2 ^ 32 * codeB (g (2 * k + 1))), 0⟩ : E2)

theorem codeAt_wordsOf (g : ℕ → B32) {c : ℕ} (hc : c < 256) : codeAt (wordsOf g) c = codeB (g c) := by
  have hk : c / 2 < 128 := by omega
  have hw : (wordsOf g).getD (c / 2) 0 =
      (⟨K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1))), 0⟩ : E2) := by
    rw [wordsOf, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  have h0 := codeB_lt (g (2 * (c / 2)))
  have h1 := codeB_lt (g (2 * (c / 2) + 1))
  have hn : (K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)))).toBitVec.toNat =
      codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)) := by
    rw [K.ofBits, BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [codeAt, hw]
  dsimp only
  rw [hn]
  split_ifs with h
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, show 2 * (c / 2) = c by omega]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt h1,
      show 2 * (c / 2) + 1 = c by omega]

/-- **Guard (completeness control for `Resp`)**: `Resp` of FORMAT §4.1's words of `g = Σ_{c<255} g_c X_c`
is `g` (`g_255`, the high half of word 127, is not read). -/
theorem respD_wordsOf (g : ℕ → B32) :
    RespD (wordsOf g) = (∑ c ∈ range 255, C (g c) * novel8 c).map (algebraMap B32 E2) := by
  rw [RespD, respB]
  refine congrArg (Polynomial.map _) (sum_congr rfl fun c hc ↦ ?_)
  rw [codeAt_wordsOf g (by have := mem_range.1 hc; omega), ptB_codeB]

/-! ## The projected quotient word, the name, the kernel -/

/-- The final claim's quotient rows `ψ'_i = [μ_i]` in `FoldMod` (crypto-notes' `ℛ'`; the same as `fcD`'s). -/
noncomputable def psD (bo : OutD) : Row64 → FoldMod splitD (zeta' bo) :=
  fun i ↦ Ideal.Quotient.mk _ (MuD b bo i)

/-- **`qw`**: the residue form `γ` applied to the word's column at `x` (crypto-notes `Agrees`' right-hand
side; FORMAT §3's `τ(G_E(x))`), with values in `B32`. -/
noncomputable def qwD (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (x : Fin (2 ^ 22)) : E2 :=
  ((genc b (coinD b s) bo γ (ProjQuotientTest.word (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) x) 0 : B32) : E2)

/-- `qw` reads only the word's column at `x`. -/
theorem qwD_col (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (x : Fin (2 ^ 22)) :
    qwD b g s v bo γ x = qwD b (fun u _ ↦ g u x) s v bo γ x := by
  unfold qwD
  have e : rereadU b g x = rereadU b (fun u _ ↦ g u x) x := rfl
  simp only [ProjQuotientTest.word, e]

open Classical in
/-- What `Names` gives for a word `g`, coins `o` and answer `v`: an optional candidate `φs` that every final
claim of gap `c'` finds except with probability `εγ` over `γ` (the body of `NamesFit` at `rowD`). -/
def GoodPhi (g : Wd E2 (2 ^ 22) (0 + 4)) (o : (shortD b).Coins) (v : (shortD b).Mod o)
    (φs : Option (Vec B32 Row64)) : Prop :=
  (∀ φ ∈ φs, Cand rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B32 R'] [Module B32[X] R'] [IsScalarTower B32 B32[X] R']
      [Finite R'], Gap B32 R' rowD.c' → ∀ (ψ' : Row64 → R') (v' : R'),
      PolyMultLevels.Pr (fun γ : ((shortD b).Mod o × R') × ((∅ : Finset Row64) → B32) →ₗ[B32]
          Fin rowD.s → B32 ↦
        ¬ Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
          ((shortD b).psi o) v ψ' v' φs γ) ≤ dy rowD.tγ

open Classical in
/-- **`nm`**: Theorem 1G's named fraction (chosen from `Names`), kept only if its norm is `≤ r₀`, lifted to
the `E2` lanes by `liftV`. It returns only lifts of `B32` vectors. -/
noncomputable def nmD (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) :
    Option (E2[X] × Tup E2 (0 + 4)) :=
  if h : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs then
    (h.choose.filter fun φ ↦ decide (nrm rowD.d φ ≤ rowD.r₀)).map (liftV b)
  else none

/-- **`ker`**: the lift of crypto-notes' `𝒩(S)` (of the final claim `(psD, vD)`); it returns only lifts of
`B32` vectors. -/
noncomputable def kerD (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (_γ : Fin (95 + 1) → E2) (S : Finset (Fin (2 ^ 22))) : Set (E2[X] × Tup E2 (0 + 4)) :=
  liftV b '' (NS rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) S : Set (Vec B32 Row64))

theorem nmD_some {g : Wd E2 (2 ^ 22) (0 + 4)} {s : Fin (159 + 1) → E2} {v : List E2} {D : E2[X]}
    {P : Tup E2 (0 + 4)} (h : nmD b g s v = some (D, P)) :
    ∃ φs φ, GoodPhi b g (coinD b s) (ansD b s v) φs ∧ φs = some φ ∧ nrm rowD.d φ ≤ rowD.r₀ ∧
      liftV b φ = (D, P) := by
  unfold nmD at h
  split_ifs at h with hφ
  refine ⟨hφ.choose, ?_⟩
  rcases e : hφ.choose with _ | φ
  · rw [e] at h; simp at h
  · rw [e] at h
    simp only [Option.filter, Option.map] at h
    split_ifs at h with hn
    · simp only [Option.some.injEq] at h
      exact ⟨φ, by rw [← e]; exact hφ.choose_spec, rfl, by simpa using hn, h⟩

theorem nmD_bd (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (D : E2[X])
    (P : Tup E2 (0 + 4)) (h : nmD b g s v = some (D, P)) : D.Monic ∧ PinBounds 255 3 D P := by
  obtain ⟨φs, φ, hG, rfl, hn, hl⟩ := nmD_some b h
  simp only [liftV, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  have hc := hG.1 φ rfl
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 255) ≤ 3 := hn
  refine ⟨hc.1.1.map _, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective]
    exact (le_max_left _ _).trans hn'
  · refine degLE_liftT b fun i ↦ ?_
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 255) (mem_univ i)).trans
      ((le_max_right _ _).trans hn')
    omega

/-! ## The deployed named array `V2.N` and level `V2` -/

theorem natDegree_divByMonic_le' (p q : E2[X]) : (p /ₘ q).natDegree ≤ p.natDegree := by
  by_cases hq : q.Monic
  · rw [natDegree_divByMonic _ hq]; omega
  · rw [divByMonic_eq_of_not_monic _ hq, natDegree_zero]; omega

/-- **The deployed named array** (FORMAT §2.1, §3, §7): points `domE 22`, `d = 255`, `r₀ = 3`, `m = 193`,
`Θ = 696`, reading degree `258`, answer `E(80)`, `γ` of `132` draws, response `K(128)`; `post = id`
(extractor-internal; FORMAT's `trunc_H` deviates); the one-set sample law; counts `ε₁·|E2|^232`,
`εγ·|E2|^132` at `rowD`. -/
noncomputable def N2 : NamedIface E2 (2 ^ 22) (0 + 4) 159 OutD where
  dom := Lvm6.Subfield32.Deployed.domE 22 (by norm_num)
  dc := 255
  r₀ := 3
  ms := 193
  Θ := 696
  d := 258
  na := 80
  kg := 95
  nr := 128
  post := id
  rd_deg _ _ h u := (natDegree_divByMonic_le' _ _).trans (h.2 u)
  smpOK := smpOKD
  adm := admD
  nm := nmD b
  nm_bd := nmD_bd b
  ClF := ClFD b
  qw := qwD b
  ker := kerD b
  Resp := RespD
  N₁ := ENNReal.ofReal (dy rowD.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (159 + 1)
  Nγ := ENNReal.ofReal (dy rowD.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (95 + 1)

/-- **The verifier's projected quotient at an opened column**: `qw` on the lanes of the opened row
(lane `u` = the `E2` value of words `2u, 2u+1`, as the leader's `laneVal false`). -/
noncomputable def pvD (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (95 + 1) → E2)
    (ps : Fin 9 → Fin (2 ^ 22)) (rows : List (List K)) (k : Fin 9) : E2 :=
  qwD b (fun u _ ↦ Lvm6.Subfield32.Deployed.laneVal false (Lvm6.Subfield32.Deployed.rowAt rows k)
    (Lvm6.Subfield32.Whir.bitsToNat u)) s v bo γ (ps k)

/-- **The deployed level 2** (FORMAT §2.3, §7): `inner = innerD`; `γ` at `T = 2^60`; queries at `T = 2^53`,
`t = 9` from two `E2` draws (`mchgDrawC 2 = 5` positions each); commitment `2`; the word of tree 2 (lane `u` =
words `2u, 2u+1` of the 256-byte leaf); admitted weights `wokE 8 4`. -/
noncomputable def V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 159 where
  β := OutD
  N := N2 b
  Tγ := 2 ^ 60
  Tq := 2 ^ 49
  i := 2
  inner := innerD
  kq := 1
  t := 9
  pos := posE2 22 (Lvm6.Params17BS.mchgDrawC 2) (1 + 1) 9 (by decide) (by decide)
  pv := pvD b
  word := Lvm6.Subfield32.Deployed.wordE false 2 (0 + 4) 22
  WOK := Lvm6.Subfield32.Deployed.wokE 8 4

/-! ## P18c: the level-2 run is transcript-determined -/

/-- **P18c at `V2`.** -/
theorem runDet_V2 : RunDetPQ (V2 b) :=
  runDet_of_shp (V2 b) fun w σ w' σ' s v ↦ shp_innerD w w' σ σ' s v

/-! ## P17b, step 1: the projection encoding is injective, onto a space no larger than its draws -/

theorem tau_nondeg {δ : E2} (h : ∀ e, tau b (δ * e) = 0) : δ = 0 := by
  by_contra hδ
  have := h (δ⁻¹ * b 0)
  rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, tau, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  exact one_ne_zero this

theorem genc_r (o : (shortD b).Coins) (bo : OutD) (γ : Fin (95 + 1) → E2) (m : Fin 80 → E2) :
    genc b o bo γ ((Module.AEval.of B32 (Fin 80 → E2) (fun l ↦ (o l).1.1) m, 0), 0) 0 =
      tau b (rfun γ m) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem genc_q (o : (shortD b).Coins) (bo : OutD) (γ : Fin (95 + 1) → E2) (q : FoldMod splitD (zeta' bo)) :
    genc b o bo γ ((0, q), 0) 0 = tau b (lamQ (zeta' bo) (gam0 γ) q) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, zero_add]

theorem rfun_single (γ : Fin (95 + 1) → E2) (t : Fin 80) (e : E2) :
    rfun γ (Pi.single t e) = γ ⟨t, by omega⟩ * e := by
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t (fun t' _ h ↦ by rw [Pi.single_eq_of_ne h, mul_zero])
    (fun h ↦ (h (mem_univ t)).elim), Pi.single_eq_same]

theorem lamT_sub (z : E2) (g0 g0' : E2[X]) (p : B32[X]) :
    lamT z g0 p - lamT z g0' p = lamT z (g0 - g0') p := by
  show cE * _ - cE * _ = cE * _
  rw [sub_mul, sub_modByMonic, coeff_sub, mul_sub]

theorem modByMonic_congr {N a c : E2[X]} (hN : N.Monic) (h : N ∣ a - c) : a %ₘ N = c %ₘ N := by
  rw [← sub_eq_zero, ← sub_modByMonic]
  exact (modByMonic_eq_zero_iff_dvd hN).2 h

/-- The top-coefficient form is nondegenerate on polynomials of degree `< 16`. -/
theorem eq_zero_of_top {N δ : E2[X]} (hN : N.Monic) (hd : N.natDegree = 16) (hδ : δ.degree < 16)
    (h : ∀ k, ((δ * X ^ k) %ₘ N).coeff 15 = 0) : δ = 0 := by
  by_contra h0
  have hn : δ.natDegree ≤ 15 := by
    have := (degree_eq_natDegree h0) ▸ hδ
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hk := h (15 - δ.natDegree)
  have hdeg : (δ * X ^ (15 - δ.natDegree)).degree < N.degree := by
    rw [degree_eq_natDegree hN.ne_zero, hd, degree_mul, degree_X_pow, degree_eq_natDegree h0]
    exact_mod_cast (by omega : δ.natDegree + (15 - δ.natDegree) < 16)
  rw [(modByMonic_eq_self_iff hN).2 hdeg, coeff_mul_X_pow'] at hk
  simp only [show 15 - δ.natDegree ≤ 15 from by omega, ite_true,
    show 15 - (15 - δ.natDegree) = δ.natDegree from by omega, coeff_natDegree] at hk
  exact h0 (leadingCoeff_eq_zero.1 hk)

theorem natDegree_novelB_map {u : ℕ} (hu : u < 16) : ((novelB u).map (algebraMap B32 E2)).natDegree = u := by
  rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective, natDegree_novelB hu]

theorem degree_gam0_sub (γ γ' : Fin (95 + 1) → E2) : (gam0 γ - gam0 γ').degree < 16 := by
  have : (gam0 γ - gam0 γ').natDegree ≤ 15 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (15 : ℕ) < 16))

theorem gam0_inj {γ γ' : Fin (95 + 1) → E2} (h : gam0 γ = gam0 γ') (u : Fin 16) :
    γ ⟨80 + u, by omega⟩ = γ' ⟨80 + u, by omega⟩ := by
  have hli := linIndep_of_natDegree (R := E2) (fun u : Fin 16 ↦ (novelB u).map (algebraMap B32 E2))
    (fun u ↦ by
      intro h0
      have := natDegree_novelB_map (u := u) u.isLt
      rw [h0, natDegree_zero] at this
      exact novelB_ne_zero u (by
        have h1 : (novelB u).map (algebraMap B32 E2) = 0 := h0
        exact (Polynomial.map_eq_zero_iff (algebraMap B32 E2).injective).1 h1))
    (fun u ↦ natDegree_novelB_map u.isLt)
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun u ↦ γ ⟨80 + u, by omega⟩ - γ' ⟨80 + u, by omega⟩) (by
    rw [← sub_eq_zero] at h
    rw [← h, gam0, gam0, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_C_mul, C_sub, sub_mul])
  exact sub_eq_zero.1 (this u)

theorem lamT_aeval_mul (z : E2) (δ : E2[X]) (G : B32[X]) (k : ℕ) :
    lamT z δ (aeval W4B G * X ^ k) = cE * (aeval z G * ((δ * X ^ k) %ₘ Nz z).coeff 15) := by
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have hd : Nz z ∣ δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) -
      C (aeval z G) * (δ * X ^ k) := by
    rw [show δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) - C (aeval z G) * (δ * X ^ k) =
      ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * (δ * X ^ k) by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd _ G) _
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, modByMonic_congr (Nz_monic _) hd,
    ← smul_eq_C_mul, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem mem_range_aeval {z e : E2} (hz : z.im ≠ 0) : ∃ G : B32[X], aeval z G = e := by
  have hgen : IntermediateField.adjoin B32 {z} = ⊤ := (isGen_B32_iff _).2 hz
  have he : e ∈ Algebra.adjoin B32 {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨G, rfl⟩ := he
  exact ⟨G, rfl⟩

theorem cE_ne_zero : cE ≠ 0 := by rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)

/-- **The projection encoding is injective** (for an admissible output). -/
theorem genc_inj (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) : Function.Injective (genc b o bo) := by
  intro γ γ' h
  have hz := zeta'_im ha
  have hR : ∀ t : Fin 80, γ ⟨t, by omega⟩ = γ' ⟨t, by omega⟩ := fun t ↦ by
    refine sub_eq_zero.1 (tau_nondeg b fun e ↦ ?_)
    have h1 := genc_r b o bo γ (Pi.single t e)
    have h2 := genc_r b o bo γ' (Pi.single t e)
    rw [h, h2, rfun_single, rfun_single] at h1
    rw [sub_mul, map_sub, h1, sub_self]
  have hQ : gam0 γ = gam0 γ' := by
    rw [← sub_eq_zero]
    refine eq_zero_of_top (Nz_monic (zeta' bo)) (natDegree_Nz _) (degree_gam0_sub γ γ') fun k ↦ ?_
    have hG : ∀ G : B32[X], tau b (cE * (aeval (zeta' bo) G *
        (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15)) = 0 := fun G ↦ by
      have h1 := genc_q b o bo γ
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      have h2 := genc_q b o bo γ'
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      rw [h, h2, lamQ_mk, lamQ_mk] at h1
      rw [← lamT_aeval_mul, ← lamT_sub, map_sub, h1, sub_self]
    have h2 : cE * (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15 = 0 :=
      tau_nondeg b fun e ↦ by
        obtain ⟨G, hGe⟩ := mem_range_aeval (e := e) hz
        rw [← hGe]
        convert hG G using 2
        ring
    exact (mul_eq_zero.1 h2).resolve_left cE_ne_zero
  funext k
  by_cases hk : (k : ℕ) < 80
  · have := hR ⟨k, hk⟩; simpa using this
  · have := gam0_inj hQ ⟨k - 80, by omega⟩
    have e : (⟨80 + (k - 80), by omega⟩ : Fin (95 + 1)) = k := Fin.ext (by simp; omega)
    simpa only [e] using this

theorem foldMod_monic (bo : OutD) (_ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).Monic := by
  rw [← comp_eq_aeval]
  exact (minpoly.monic (IsIntegral.of_finite B32 _)).comp W4B_monic
    (by rw [show splitD.sg = W4B from rfl, W4B, natDegree_vanB]; norm_num)

theorem foldMod_natDegree (bo : OutD) (ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).natDegree = 64 := by
  rw [← comp_eq_aeval, natDegree_comp, P17a.natDegree_minpoly_of_gen ((isGen_B32_iff _).2 (zeta'_im ha)),
    show splitD.sg = W4B from rfl, W4B, natDegree_vanB]
  norm_num

theorem finrank_foldMod (bo : OutD) (ha : admD bo) :
    Module.finrank B32 (FoldMod splitD (zeta' bo)) = 64 := by
  show Module.finrank B32 (AdjoinRoot (aeval splitD.sg (minpoly B32 (zeta' bo)))) = 64
  rw [(AdjoinRoot.powerBasis' (foldMod_monic bo ha)).finrank, AdjoinRoot.powerBasis'_dim,
    foldMod_natDegree bo ha]

theorem finrank_mod (o : (shortD b).Coins) : Module.finrank B32 ((shortD b).Mod o) = 320 := by
  rw [← (Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (o l).1.1).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_B32]

/-- **The space of projections is no larger than the space of draws** (`|B32|^528 = |E2|^132`). -/
theorem card_hom_le (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) :
    Fintype.card (((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row64) → B32) →ₗ[B32]
      Fin 1 → B32) ≤ Fintype.card (Fin (95 + 1) → E2) := by
  have : Module.Finite B32 ((shortD b).Mod o) := Module.Finite.of_finite
  have : Module.Finite B32 (FoldMod splitD (zeta' bo)) := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := B32), Module.finrank_linearMap, Module.finrank_prod,
    Module.finrank_prod, finrank_mod, finrank_foldMod bo ha, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, card_B32, Fintype.card_fun, card_E2]
  have e0 : Fintype.card (∅ : Finset Row64) = 0 := by simp
  rw [e0, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]

open Classical in
/-- **Pr to count through an injective encoding** (into a space no larger than the draws). -/
theorem card_bad_le_of_inj {A C : Type} [Fintype A] [Fintype C] (enc : A → C)
    (hinj : Function.Injective enc) (hc : Fintype.card C ≤ Fintype.card A) (bad : C → Prop) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) :
    ((Finset.univ.filter fun a ↦ bad (enc a)).card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (Fintype.card A : ℝ≥0∞) := by
  classical
  have h1 : (Finset.univ.filter fun a ↦ bad (enc a)).card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha) hinj.injOn
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ bad (enc a)).card = 0 by omega, Nat.cast_zero]; exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  have key : ((Finset.univ.filter fun a ↦ bad (enc a)).card : ℝ) ≤ ε * (Fintype.card A : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * Fintype.card A := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card A), ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key

/-! ## P17b, step 2: lifts, fits, agreement -/

theorem liftV_injective : Function.Injective (liftV b) := by
  intro χ χ' h
  simp only [liftV, Prod.mk.injEq] at h
  have h1 := Polynomial.map_injective _ (algebraMap B32 E2).injective h.1
  have h2 : χ.2 = χ'.2 := by
    rw [← coordTuple_liftT b χ.2, ← coordTuple_liftT b χ'.2, h.2]
  exact Prod.ext h1 h2

theorem liftV_zero : liftV b 0 = (0, 0) := by
  simp only [liftV, Prod.fst_zero, Prod.snd_zero, Polynomial.map_zero, Prod.mk.injEq, true_and]
  funext r
  simp [liftT]

theorem liftV_smul (f : B32[X]) (φ : Vec B32 Row64) :
    liftV b (f • φ) = (f.map (algebraMap B32 E2) * (liftV b φ).1,
      fun u ↦ f.map (algebraMap B32 E2) * (liftV b φ).2 u) := by
  simp only [liftV, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Polynomial.map_mul, Prod.mk.injEq,
    true_and]
  funext r
  simp only [liftT, Pi.smul_apply, smul_eq_mul, Polynomial.map_mul, mul_sum]
  exact sum_congr rfl fun t _ ↦ by ring

theorem fitsAt_of_fits (g : Wd E2 (2 ^ 22) (0 + 4)) (φ : Vec B32 Row64) (hm : φ.1.Monic)
    (hn : nrm 255 φ ≤ 3) (x : Fin (2 ^ 22)) (hx : Fits (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) φ x) :
    FitsAt (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g (liftV b φ).1 (liftV b φ).2 x := by
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 255) ≤ 3 := hn
  have hb : φ.1.natDegree ≤ 3 ∧ ∀ u, (φ.2 u).natDegree ≤ 255 + 3 := ⟨(le_max_left _ _).trans hn', fun u ↦ by
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 255) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  have := (Lvm6.Whir.PQ.p16 b g {x} φ.1 φ.2 255 3 hm (fun y hy u ↦ by
    rw [Finset.mem_singleton] at hy; subst hy; exact hx u) hb).1.2 x (Finset.mem_singleton_self x)
  exact this

set_option maxRecDepth 8000 in
theorem agrees_of_agreeSet (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (rv : List E2) (p : Fin (2 ^ 22))
    (hp : p ∈ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ)) :
    Agrees rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
      (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo)
      (genc b (coinD b s) bo γ) (respG rv) p := by
  rw [agreeSet, mem_filter] at hp
  have h := hp.2
  rw [qwD, RespD, domE_eq_domB 22 (by norm_num), eval_map,
    eval₂_at_apply] at h
  intro a
  have ha0 : a = 0 := Subsingleton.elim _ _
  subst ha0
  apply Subtype.val_injective
  have e1 : (respG rv 0 : B32[X]) = respB rv := rfl
  rw [e1]
  exact h

/-! ## P17b, step 3: `Found` gives `GammaGood`; the counts -/

attribute [local instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin

set_option maxRecDepth 8000 in
/-- **`Found` at the encoded projection gives `GammaGood`.** -/
theorem gammaGood_of_found (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2)
    (hg : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs)
    (hF : Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
      ((shortD b).psi (coinD b s)) (ansD b s v) (psD b bo) (vD bo) hg.choose
      (genc b (coinD b s) bo γ)) :
    GammaGood (N2 b) g s v bo γ := by
  intro rv S hS hc
  have hS' : S ⊆ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ) :=
    hS
  obtain ⟨φ, hφ, ⟨hn, hm⟩, hd, hne, hmul⟩ := hF (respG rv) S
    (fun p _ q _ h ↦ domB_injective 22 (by norm_num) h) hc
    (fun p hp ↦ agrees_of_agreeSet b g s v bo γ rv p (hS' hp))
  have hφs : hg.choose = some φ := Option.mem_def.1 hφ
  have hcand := hg.choose_spec.1 φ hφ
  have hnm : nmD b g s v = some (liftV b φ) := by
    rw [nmD, dif_pos hg, hφs]
    simp only [Option.filter, Option.map]
    rw [if_pos (by simpa using hn)]
  refine ⟨(liftV b φ).1, (liftV b φ).2, hnm, ?_, ⟨φ, rfl, hd⟩, ?_, ?_⟩
  · classical
    refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (le_trans (Nat.le_add_left _ _) hm)
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, fun hfit ↦ hx.2 (fitsAt_of_fits b g φ hcand.1.1 hn x hfit)⟩
  · obtain ⟨χ, hχ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨liftV b χ, ?_, fun h ↦ h0 (liftV_injective b (h.trans (liftV_zero b).symm))⟩
    show liftV b χ ∈ kerD b g s v bo γ S
    exact ⟨χ, hχ, rfl⟩
  · intro χ hχ
    have hχ' : χ ∈ kerD b g s v bo γ S := hχ
    obtain ⟨χ', hχ', rfl⟩ := hχ'
    obtain ⟨f, rfl⟩ := hmul χ' hχ'
    exact ⟨f.map (algebraMap B32 E2), liftV_smul b f φ⟩

open Classical in
/-- **Count through a map that is injective on the counted set.** -/
theorem card_le_of_injOn {A C : Type} [Fintype A] [Fintype C] (P : A → Prop) (enc : A → C)
    (hinj : Set.InjOn enc {a | P a}) (bad : C → Prop) {ε : ℝ} (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ}
    (hc : Fintype.card C ≤ M) :
    ((Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  have h1 : (Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha.2)
      (fun a ha a' ha' h ↦ hinj (by simp at ha; exact ha.1) (by simp at ha'; exact ha'.1) h)
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card = 0 by omega, Nat.cast_zero]
    exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : ((Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key

/-! ## P17b, step 4: the coin encoding and `SmpCount` -/

theorem coinD_fst {s : Fin (159 + 1) → E2} (hs : smpOKD s = true) (l : Fin 80) :
    ((coinD b s l).1 : E2) = s (ixi l) := by
  have hall : ∀ l : Fin 80, (s (ixi l)).im ≠ 0 := by
    unfold smpOKD at hs; exact of_decide_eq_true hs
  show ((if h : (s (ixi l)).im ≠ 0 then (⟨s (ixi l), mem_GensD.2 h⟩ : (GensD : Finset E2)) else gen0 :
    (GensD : Finset E2)) : E2) = s (ixi l)
  rw [dif_pos (hall l)]

/-- **The coin encoding is injective on the accepted samples** (each fibre has one element). -/
theorem coinD_injOn : Set.InjOn (coinD b) {s | smpOKD s = true} := by
  intro s hs s' hs' h
  funext k
  have hl : (k : ℕ) / 2 < 80 := by omega
  have h1 := congrArg (fun c ↦ ((c ⟨k / 2, hl⟩).1 : E2)) h
  have h2 := congrArg (fun c ↦ (c ⟨k / 2, hl⟩).2) h
  rw [coinD_fst b hs, coinD_fst b hs'] at h1
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have e : ixi ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixi]; omega)
    rwa [e] at h1
  · have e : ixa ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixa]; omega)
    rw [← e]; exact h2

theorem card_coins_le : Fintype.card (shortD b).Coins ≤ Fintype.card E2 ^ (159 + 1) := by
  rw [Fintype.card_pi]
  have : ∀ l : Fin 80, Fintype.card (((shortD b).A l : Finset E2) × E2) ≤ Fintype.card E2 ^ 2 :=
    fun l ↦ by
      rw [Fintype.card_prod, Fintype.card_coe, sq]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  calc ∏ l : Fin 80, Fintype.card (((shortD b).A l : Finset E2) × E2)
      ≤ ∏ _l : Fin 80, Fintype.card E2 ^ 2 := Finset.prod_le_prod' fun l _ ↦ this l
    _ = Fintype.card E2 ^ (159 + 1) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

/-- **Count a set through a map injective on it into a set of small probability.** -/
theorem card_le_of_injOn' {A C : Type} [Fintype A] [Fintype C] (T : Finset A) (enc : A → C)
    (hinj : Set.InjOn enc T) (bad : C → Prop) (hbad : ∀ a ∈ T, bad (enc a)) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ} (hc : Fintype.card C ≤ M) :
    (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  classical
  have h1 : T.card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp; exact hbad a ha) hinj
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show T.card = 0 by omega, Nat.cast_zero]
    exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : (T.card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key

/-- Membership in a filter, with the decidability instance unified rather than synthesized. -/
theorem of_mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst s) : p a :=
  ((@Finset.mem_filter α p inst s a).1 h).2

open Classical in
/-- **A good coin gives a good sample.** -/
theorem smpGood_of (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (159 + 1) → E2)
    (hgood : ∀ v : (shortD b).Mod (coinD b s), ∃ φs, GoodPhi b g (coinD b s) v φs) :
    SmpGood (N2 b) g s := by
  intro v bo ha
  have hg := hgood (ansD b s v)
  have hP := hg.choose_spec.2 (FoldMod splitD (zeta' bo)) (P18.bf_gap splitD (zeta'_im ha)) (psD b bo) (vD bo)
  have hc : Fintype.card (((shortD b).Mod (coinD b s) × FoldMod splitD (zeta' bo)) ×
      ((∅ : Finset Row64) → B32) →ₗ[B32] Fin 1 → B32) ≤ Fintype.card E2 ^ (95 + 1) :=
    (card_hom_le b (coinD b s) bo ha).trans (by rw [Fintype.card_fun, Fintype.card_fin])
  refine (card_le_of_injOn' _ (fun γ ↦ genc b (coinD b s) bo γ) (fun γ _ γ' _ h ↦ genc_inj b _ bo ha h) _
    (fun γ hγ hF ↦ (of_mem_filter' hγ) (gammaGood_of_found b g s v bo γ hg hF)) hP hc).trans
    (le_of_eq ?_)
  push_cast
  rfl

open Classical in
/-- `Names` at the deployed row, in the form of `GoodPhi`. -/
theorem names_D (g : Wd E2 (2 ^ 22) (0 + 4)) :
    PolyMultLevels.Pr (fun o : (shortD b).Coins ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs) ≤
      dy rowD.t₁ :=
  p17a_D b ∅ g

theorem smpOK_N2 : (N2 b).smpOK = smpOKD := rfl

open Classical in
/-- **P17b: the sample count of the deployed named array.** -/
theorem smpCount_V2 : SmpCount (N2 b) := by
  intro g
  refine (card_le_of_injOn' _ (coinD b)
    (fun s hs s' hs' h ↦ coinD_injOn b (smpOK_N2 b ▸ (of_mem_filter' hs).1) (smpOK_N2 b ▸ (of_mem_filter' hs').1) h)
    (fun o ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs)
    (fun s hs h ↦ (of_mem_filter' hs).2 (smpGood_of b g s h)) (names_D b g) (card_coins_le b)).trans
    (le_of_eq ?_)
  push_cast
  rfl

/-- **P17b as the interface's `NamesBridge`** for the deployed objects (its conclusion holds outright). -/
theorem namesBridge_V2 : NamesBridge b (shortD b) rowD ∅ (N2 b) (coinD b) (ansD b) (fcD b) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ smpCount_V2 b

/-! ## The cheap `FinOKPQ` fields at `V2` -/

theorem pvD_eq (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (wd0 : ℕ)
    (Wc : LeanVM.Protocol.Compile.Word) (hcs : cs[2]? = some (22, wd0, Wc)) (s : Fin (159 + 1) → E2)
    (v : List E2) (bo : OutD) (γ : Fin (95 + 1) → E2) (ps : Fin 9 → Fin (2 ^ 22)) (rows : List (List K))
    (r : Fin 9) (hrow : rows.getD r.val [] = Wc (ps r).val) :
    pvD b s v bo γ ps rows r = qwD b (Lvm6.Subfield32.Deployed.wordE false 2 (0 + 4) 22 cs) s v bo γ (ps r) := by
  refine Eq.trans ?_ (qwD_col b _ s v bo γ (ps r)).symm
  unfold pvD
  congr 1
  funext u _
  simp only [Lvm6.Subfield32.Deployed.wordE, hcs, Lvm6.Subfield32.Deployed.rowAt, hrow,
    Nat.mod_eq_of_lt (ps r).isLt]

set_option maxRecDepth 8000 in
/-- `FinOKPQ.hcom` at `V2`: `pv` reads `qw` of the committed word at the opened column. -/
theorem hcom_V2 : ∀ cs wd0 Wc, cs.length = (V2 b).i + 1 → cs[(V2 b).i]? = some (22, wd0, Wc) →
    ∀ s v bo γ ps rows (r : Fin (V2 b).t), rows.length = (V2 b).t → rows.getD r.val [] = Wc (ps r).val →
      (V2 b).pv s v bo γ ps rows r = (V2 b).N.qw ((V2 b).word cs) s v bo γ (ps r) :=
  fun cs wd0 Wc _ hcs s v bo γ ps rows r _ hrow ↦ pvD_eq b cs wd0 Wc hcs s v bo γ ps rows r hrow

/-- `FinOKPQ.hdom` at `V2`. -/
theorem hdom_V2 : ∀ j, (V2 b).N.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j) := fun _ ↦ rfl

theorem hc_V2 : 0 < Lvm6.Params17BS.mchgDrawC (V2 b).i := by show 0 < Lvm6.Params17BS.mchgDrawC 2; decide
theorem hch_V2 : Lvm6.Params17BS.mchgDrawC (V2 b).i * 22 ≤ 128 := by
  show Lvm6.Params17BS.mchgDrawC 2 * 22 ≤ 128; decide
theorem ht_V2 : (V2 b).t ≤ ((V2 b).kq + 1) * Lvm6.Params17BS.mchgDrawC (V2 b).i := by
  show 9 ≤ (1 + 1) * Lvm6.Params17BS.mchgDrawC 2; decide
theorem hpos_V2 : (V2 b).pos = posE2 22 (Lvm6.Params17BS.mchgDrawC (V2 b).i) ((V2 b).kq + 1) (V2 b).t
    (hc_V2 b) (ht_V2 b) := rfl
theorem hA_V2 : 2 ≤ (V2 b).N.Θ := by show 2 ≤ 696; norm_num
theorem hTγ_V2 : (V2 b).Tγ ≤ 2 ^ 64 := by show (2 : ℕ) ^ 60 ≤ 2 ^ 64; norm_num
theorem hTq_V2 : (V2 b).Tq ≤ 2 ^ 64 := by show (2 : ℕ) ^ 49 ≤ 2 ^ 64; norm_num

/-! ## P18, gap (b): what the weight reads of the named fraction -/

/-- `lowMsgF κ` reads only `P mod W_κ`. -/
theorem lowMsgF_mod (κ : ℕ) (hκ : κ ≤ 64) (P : E2[X]) :
    Lvm6.Subfield32.Deployed.lowMsgF κ (P %ₘ Lvm6.Subfield32.Deployed.vanF κ) =
      Lvm6.Subfield32.Deployed.lowMsgF κ P := by
  apply Lvm6.Subfield32.Deployed.msgPolyF_injective hκ
  rw [Lvm6.Subfield32.Deployed.msgPolyF_lowMsgF hκ, Lvm6.Subfield32.Deployed.msgPolyF_lowMsgF hκ]
  exact (modByMonic_eq_self_iff (Lvm6.Subfield32.Deployed.vanF_monic κ)).2
    (degree_modByMonic_lt _ (Lvm6.Subfield32.Deployed.vanF_monic κ))

/-- **The weight reads only the novel low part** `U_u mod W_κ` of each lane (gap (b): `den ∘ readT` consumes
`(P/D) mod W_8`, whatever the reading's higher part). -/
theorem den_mod (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (hκ : w.1 ≤ 64) (U : Tup E2 (0 + 4)) :
    Lvm6.Subfield32.Deployed.WtE.den w U =
      Lvm6.Subfield32.Deployed.WtE.den w (fun u ↦ U u %ₘ Lvm6.Subfield32.Deployed.vanF w.1) := by
  show Lvm6.Subfield32.Deployed.denE w.1 w.2 U = Lvm6.Subfield32.Deployed.denE w.1 w.2 _
  simp only [Lvm6.Subfield32.Deployed.denE, LinearMap.coe_mk, AddHom.coe_mk, lowMsgF_mod _ hκ]

/-- **The reading of a lifted fraction** at `V2` (`post = id`): `rd (liftV φ) = liftT (P/ₘD)` lane-wise. -/
theorem rd_liftV (φ : Vec B32 Row64) (hm : φ.1.Monic) (hn : nrm 255 φ ≤ 3) :
    (N2 b).rd (liftV b φ).1 (liftV b φ).2 = liftT b (fun u ↦ φ.2 u /ₘ φ.1) := by
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 255) ≤ 3 := hn
  have hb : φ.1.natDegree ≤ 3 ∧ ∀ u, (φ.2 u).natDegree ≤ 255 + 3 := ⟨(le_max_left _ _).trans hn', fun u ↦ by
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 255) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  exact (Lvm6.Whir.PQ.p16 b (fun _ _ ↦ (0 : E2)) (∅ : Finset (Fin (2 ^ 22))) φ.1 φ.2 255 3 hm
    (fun _ hx ↦ absurd hx (Finset.notMem_empty _)) hb).2.2

/-- **Gap (b), at `V2`**: the weight of the named fraction's reading is the weight of the novel low part
`(P/ₘD) mod W_κ` of the lifted `B32` quotients (`post = id`; crypto-notes' `(P̃/Δ) %ₘ X^H` is not what `den`
consumes). -/
theorem den_rd_liftV (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (hκ : w.1 ≤ 64) (φ : Vec B32 Row64)
    (hm : φ.1.Monic) (hn : nrm 255 φ ≤ 3) :
    Lvm6.Subfield32.Deployed.WtE.den w ((N2 b).rd (liftV b φ).1 (liftV b φ).2) =
      Lvm6.Subfield32.Deployed.WtE.den w
        (fun u ↦ liftT b (fun u ↦ φ.2 u /ₘ φ.1) u %ₘ Lvm6.Subfield32.Deployed.vanF w.1) := by
  rw [rd_liftV b φ hm hn, den_mod w hκ]

end Lvm6.Whir.PQ.CNPD2

end

-- ===== module PQM1 =====
section

/-!
# CN-M1: the deployed level 1 `M1` (`MidLvPQ`), the deployed ladder, and P19's ladder hypotheses

FORMAT-HPQ2 §1 `6.6L1`, §2.1, §2.2, §7. Level 1 keeps the leader's `midB1` fold rounds, code interface
(`tailE2 11 4 24 8 4 22 3 18 5`), thresholds (`foldT[1]`, `queryT[1]`), commitment (index 1, next tree `h = 22`,
row width 32), word and admitted weights; its tail is H-PQ2's `tailPQ`: the sample `G(0) D(159)` at `Ts = 2^64`,
the answer `E(116)`, the queries and the list-free glue `glued0` (`wGlueE0`: the running weight plus
`Σ_k λ^(k+1) col_k`, no OOD terms).

* `wGlueE0`, `den_wGlueE0` (its weight is `glued0`), `hglue_E0` (it is admitted by `wokE 8 4`).
* **`M1`**, **`ladH b = .mid midB0 (.last2 M1 (V2 b))`** and the structural facts `ladOK_D` needs
  (`M1_i`, `M1_dom`, `M1_d`, `M1_WOK`, `M1_hn`).
* **`midOK_M1`**: `MidOKPQ εIB M1 (V2 b) (270139 − 4)`, given only the `hX` row of the MCHG ledger.
* **`finOK_V2`**: `FinOKPQ εIB (V2 b)`, given the N2 shapes `InnerASpec`/`InnerASpecU` and the `hX` row.
* **`midHX_holds`**, **`finHX_holds`**: the two ledger rows at the dev tree's tree-1/tree-2 parameters.
* **`ladOK_last2`**: `LadOKPQ εIB (.last2 M1 (V2 b)) 22 (270139 − 4)`; **`ladOK_ladD`** at `23`, `1498785 − 6`;
  the seams `seamDoom_ladD`, `seamGood_ladD`.
-/

set_option autoImplicit false

namespace Lvm6.PQM1

open Polynomial Finset Lvm6.PQFields LeanVM.Parameters Lvm6.Whir.PQ Lvm6.Subfield32.Deployed
open scoped ENNReal

/-! ## The list-free glue -/

/-- **The verifier's list-free glue** at level 1 (FORMAT §2.2): the running weight and the queries'
`λ^(k+1) col_k`; no OOD term. -/
noncomputable def wGlueE0 (κ' ℓ' ko t h ks : ℕ) (w : WtE.Wt 0) (o : TailOutPQ E2 ks t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + ∑ k : Fin t, o.lam ^ ((k : ℕ) + 1) * colL (ko + 1) (o.ps k) y)

/-- **The list-free glue means `glued0`** for a weight of the level's `κ = ko + 1`. -/
theorem den_wGlueE0 (ko ℓ h κ' ℓ' h' kq t c ks : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOutPQ E2 ks t (2 ^ h)) :
    WtE.den (wGlueE0 κ' ℓ' ko t h ks w o) =
      glued0 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 1) * Lvm6.Whir.evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE0, add_mul, Finset.sum_mul]
  ring_nf

/-- **`MidOKPQ.hglue`** for the list-free glue. -/
theorem hglue_E0 {ko ℓ κ' ℓ' t h ks : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Lvm6.Whir.Rnd E2)) (o : TailOutPQ E2 ks t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE0 κ' ℓ' ko t h ks (Lvm6.Whir.wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : Lvm6.Whir.MA (ko + 1) (Lvm6.Whir.wFolds (m := 0) WtE ℓ rs w).2 := MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add hΦ (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))

/-! ## Level 1 -/

/-- **The deployed level 1** (FORMAT §1 `6.6L1`, §2.1, §2.2, §7): the leader's `midB1` interface
(`tailE2`, index 1, `ko = 11`, 4 fold rounds at `foldT[1]`, need `3199`, `2^22` positions, next `κ' = 8`, 4
lanes, on `2^22`, `kq = 4`, 21 openings of 5 positions a draw, queries at `queryT[1]`, next tree `h = 22`, row
width 32, word of tree 1, weights `wokE 12 4`), with H-PQ2's tail: the sample at `Ts = 2^64` (no grinding) and
the list-free glue `wGlueE0`. -/
noncomputable def M1 : MidLvPQ WtE (2 ^ 24) 4 (2 ^ 22) 4 159 where
  L := tailE2 11 4 24 8 4 22 3 18 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  Tf := 5696018784726798
  Ts := 2 ^ 64
  TQ := 10002691074226
  ht := 22
  wd := 32
  i := 1
  t₀ := 1
  par := Lvm6.Whir.parOfB 3199 Lvm6.Params17BS.levels 1
  vals := valsE false 24 4 12 (by norm_num)
  wGlue := wGlueE0 8 4 11 18 24 159
  word := wordE false 1 (0 + 4) 24
  WOK := wokE 12 4

variable (b : Module.Basis (Fin 4) B32 E2)

/-- **The deployed H-PQ2 ladder**: the leader's level 0, `M1`, the named level 2 `V2 b`. -/
noncomputable abbrev ladH : LadPQ E2 WtE (2 ^ 25) (0 + 6) := Lvm6.Whir.PQ.Int.ladPQD M1 (Lvm6.Whir.PQ.CNPD2.V2 b)

theorem ladH_eq : ladH b = .mid Lvm6.Subfield32.XB.midB0 (.last2 M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) := rfl

theorem M1_i : M1.i = 1 := rfl
theorem M1_dom : M1.L.dom = domE 24 (by norm_num) := rfl
theorem M1_d : M1.L.d = 2 ^ 12 - 1 + 4 := rfl
theorem M1_WOK : M1.WOK = wokE 12 4 := rfl
theorem M1_hn : 2 ^ 22 = 2 ^ M1.ht := rfl
theorem M1_dom1 : ∀ j, M1.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j) := fun j ↦ by
  rw [M1_dom]; rfl
theorem M1_d1 : 1 ≤ M1.L.d := by show 1 ≤ 2 ^ 12 - 1 + 4; norm_num

/-! ## Level 1's hypotheses -/

open Lvm6.Whir (aOut eQry2T eQry2Tθ mchgX mchgM Amb) in
/-- **The level-1 row of the MCHG query ledger, list-free** (`MidOKPQ.hX` at `M1`, `A = 270139`, `Lst = 1`):
the query escape at ambiguity `(x, y)` is at most the canonical row plus level 1's part of `mchgX`. -/
def MidHX : Prop :=
  ∀ x y, eQry2Tθ M1.L M1.TQ 1 270139 x y ≤
    eQry2Tθ M1.L M1.TQ 1 270139 0 0 + mchgX (Function.update (fun _ => (0, 0)) M1.i (x, y))

open Lvm6.Whir (aOut eQry2T eQry2Tθ mchgX mchgM Amb treeA treeW treeH lvOf levelCheckB) in
/-- **`MidOKPQ` at the deployed level 1** (`εIB = 2023·2^-139`, start agreement `270139 − 4`): the leader's
level-1 fold rounds (`slackChecks`), the sample escape at `rowD` (`midSmp_D`), the list-free query escape at
`queryT[1]`, the list-free glue into `V2 b`, the leader's MCHG positions and ratio laws at tree 1 (`hM1_at`,
`hM2_at`); the ledger row `hX` is the premise `MidHX`. -/
theorem midOK_M1 (hX : MidHX) :
    MidOKPQ Lvm6.Params17BS.εIB_enn M1 (Lvm6.Whir.PQ.CNPD2.V2 b) (270139 - 4) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  have hc1' : levelCheckB Lvm6.Params17BS.levels 1 3199 = true := hc1
  have ha1' : Lvm6.Params17BS.admitsT 3199 5696018784726798 = true := ha1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Lvm6.Whir.levelRounds_okOfB (F := E2) card_E2 hc1' ha1'
  have hN : LeanVM.Protocol.Whir.AffineCombiner.roundN (lvOf Lvm6.Params17BS.levels 1).1 (lvOf Lvm6.Params17BS.levels 1).2.1 = 2 ^ 24 := by
    decide +kernel
  have hD : LeanVM.Protocol.Whir.AffineCombiner.roundD (lvOf Lvm6.Params17BS.levels 1).1 (lvOf Lvm6.Params17BS.levels 1).2.2.1 =
      2 ^ 12 - 1 + 4 := by decide +kernel
  have hk : (lvOf Lvm6.Params17BS.levels 1).2.2.1 = 4 := by decide +kernel
  have hA : (lvOf Lvm6.Params17BS.levels 1).2.2.2.1 = 270139 := by decide +kernel
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  rw [hA] at h5 h6
  have hA' : aOut (fun s ↦ (M1.par s).A) (270139 - 4) M1.t₀ 4 = 270139 := h6
  have hq : eQry2T M1.L M1.TQ 1 270139 ≤ Lvm6.Params17BS.εIB_enn :=
    eQry2T_tailE2_le (ko := 11) (ℓ := 4) (h := 24) (κ' := 8) (ℓ' := 4) (h' := 22) (kq := 3) (t := 18)
      (c := 5) (hκ := by norm_num) (hko := by norm_num) (hℓ := by norm_num) (hℓ' := by norm_num)
      (hh := by norm_num) (hh' := by norm_num) (hc := by norm_num) (hch := by norm_num) (ht := by norm_num)
      _ _ _ (by
      show 2048 * 10002691074226 * ((270139 - 1) ^ 18 * 2 ^ 128 + (18 + 2) * 1 * (2 ^ 24) ^ 18) ≤
        Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ 24) ^ 18
      decide +kernel)
  have hS := Lvm6.Whir.PQ.Int.midSmp_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) rfl rfl
  have eA1 : treeA 1 = 270139 := by decide
  have eW1 : treeW 1 = 18 := by decide
  have eH1 : treeH 1 = 24 := by decide
  have hM1 := Lvm6.Whir.hM1_at (i := 1) (by norm_num)
  have hM2 := Lvm6.Whir.hM2_at (i := 1) (by norm_num)
  rw [eA1, eW1] at hM1
  rw [eH1, eW1] at hM2
  exact {
    hTf := by norm_num [M1]
    hTs := le_rfl
    hTQ := by norm_num [M1]
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hstab := fun cs c hl ↦ wordE_append false 1 (0 + 4) 24 cs c hl
    heS := hS.1
    heST := hS.2
    heQ := by rw [hA']; exact hq.trans_lt Lvm6.Params17BS.εIB_lt_one
    heQT := by rw [hA']; exact hq
    hi' := rfl
    hdom' := rfl
    hd' := by show 258 ≤ 2 ^ 8 - 1 + 4; norm_num
    hWH := fun w hw rs hi ↦ hWH_E (ko := 11) (by norm_num) w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E0 (ko := 11) (by norm_num) w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE0 11 4 24 8 4 22 3 18 5 159 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Lvm6.Whir.wFolds WtE 4 rs w) (by rw [wFolds_fst]; exact hw.1) o
    hc := by decide
    hch := by decide
    ht := by decide
    hpos_eq := rfl
    hA := by rw [hA']; norm_num
    hX := by rw [hA']; exact hX
    hM1 := by rw [hA']; exact hM1
    hM2 := hM2
    hcom := fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE false 1 24 4 12 (by norm_num) rs cs wd0 Wc hc0 hi ps rows r heq }

/-! ## Level 2's hypotheses -/

open Lvm6.Whir (mchgX) in
/-- **The level-2 row of the MCHG query ledger** (`FinOKPQ.hX` at `V2 b`: `T = 2^53`, `t = 9`, `n = 2^22`,
`Θ = 696`, tree 2): the query escape at `x` ambiguous positions is at most the canonical row plus tree 2's part
of `mchgX`. -/
def FinHX : Prop :=
  ∀ x, eTermθ (2 ^ 49) 9 (2 ^ 22) 696 x ≤
    eTermθ (2 ^ 49) 9 (2 ^ 22) 696 0 + mchgX (Function.update (fun _ => (0, 0)) 2 (x, 0))

open Lvm6.Whir.PQ.CNPD2 in
open Lvm6.Whir (treeA treeW) in
/-- **`FinOKPQ` at the deployed level 2** (`εIB = 2023·2^-139`): CN-PD2's cheap fields and `SmpCount`
(P17b), the projection escape (`finGam_D`) and the query escape (`finQry_D`) at `rowD`, the ratio law at tree 2
(`hM1_at`, `treeA 2 = 696`, `treeW 2 = 9`); the N2 shapes and the ledger row `hX` are premises. -/
theorem finOK_V2 (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (V2 b) 22) (hX : FinHX) :
    FinOKPQ Lvm6.Params17BS.εIB_enn (V2 b) := by
  have hγ := Lvm6.Whir.PQ.Int.finGam_D (V2 b) rfl rfl rfl
  have hq := Lvm6.Whir.PQ.Int.finQry_D (V2 b) rfl rfl rfl
  have eA2 : treeA 2 = 696 := by decide
  have eW2 : treeW 2 = 9 := by decide
  have hM1 := Lvm6.Whir.hM1_at (i := 2) (by norm_num)
  rw [eA2, eW2] at hM1
  exact {
    hTγ := hTγ_V2 b
    hTq := hTq_V2 b
    hsmp := smpCount_V2 b
    heγ := hγ.1
    heγT := hγ.2
    hinner := hinner
    hinnerU := hinnerU
    hc := hc_V2 b
    hch := hch_V2 b
    ht := ht_V2 b
    hpos_eq := hpos_V2 b
    hA := hA_V2 b
    heq := hq.1
    heqT := hq.2
    hX := hX
    hM1 := hM1
    hcom := hcom_V2 b
    hdom := hdom_V2 b }

/-! ## The ladder -/

/-- **P19's last two levels**: `LadOKPQ εIB (.last2 M1 (V2 b)) 22 (270139 − 4)`. -/
theorem ladOK_last2 (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm : MidHX) (hXf : FinHX) :
    LadOKPQ Lvm6.Params17BS.εIB_enn
      (LadPQ.last2 M1 (Lvm6.Whir.PQ.CNPD2.V2 b) : LadPQ E2 WtE (2 ^ 24) (0 + 4)) 24 (270139 - 4) :=
  ⟨⟨rfl, fun _ ↦ midOK_M1 b hXm⟩, ⟨rfl, fun _ ↦ finOK_V2 b hinner hinnerU hXf⟩⟩

/-- **P19**: `LadOKPQ εIB ladH 23 (1498785 − 6)` for the deployed ladder `.mid midB0 (.last2 M1 (V2 b))`. -/
theorem ladOK_ladH (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm : MidHX) (hXf : FinHX) :
    LadOKPQ Lvm6.Params17BS.εIB_enn (ladH b) 25 (1498785 - 6) :=
  Lvm6.Whir.PQ.Int.ladOK_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) M1_i M1_dom M1_d M1_WOK
    (ladOK_last2 b hinner hinnerU hXm hXf)

/-- **The doom seam for the deployed PQ opening** `whirPQ (ladH b)`. -/
theorem seamDoom_ladH (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm : MidHX) (hXf : FinHX) :
    SeamDoom (whirPQ (ladH b)) :=
  Lvm6.Whir.PQ.Int.seamDoom_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) M1_hn (ladOK_ladH b hinner hinnerU hXm hXf)

/-- **The good-history seam for the deployed PQ opening** `whirPQ (ladH b)`. -/
theorem seamGood_ladH (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm : MidHX) (hXf : FinHX) :
    SeamGood (whirPQ (ladH b)) (GWPQ (ladH b)) :=
  Lvm6.Whir.PQ.Int.seamGood_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) M1_hn (ladOK_ladH b hinner hinnerU hXm hXf)

/-! ## The two MCHG ledger rows at the dev tree's tree-1 and tree-2 parameters -/

open Lvm6.Whir (eQry2Tθ mchgX mchgEps1 mchgEps2 mchgW1 mchgP2 treeA treeW treeH thrP) in
open Lvm6.Params17BS (nextList) in
/-- **`MidHX` holds** at the dev tree's MCHG ledger (`treeA 1 = 270139`, `treeW 1 = 18`, `treeH 1 = 24`,
`mchgQT[1] = queryT[1]`, `1 ≤ nextList 1`): the list-free row is the leader's row at `Lst = 1 ≤ nextList 1`. -/
theorem midHX_holds : MidHX := by
  intro x y
  have eA : treeA 1 = 270139 := by decide
  have eW : treeW 1 = 18 := by decide
  have eH : treeH 1 = 24 := by decide
  have eT : Lvm6.Params17BS.mchgQT.getD 1 0 = 10002691074226 := by decide
  have hL : 1 ≤ nextList 1 := by decide +kernel
  have key : ∀ x, thrP 10002691074226 * (((270139 - 1 + x : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)) ^ 18 =
      mchgEps1 1 * mchgW1 1 x := by
    intro x
    have hne : ((treeA 1 - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Lvm6.Whir.treeA_cast_ne_zero (by norm_num)
    unfold mchgEps1 mchgW1
    rw [eA] at hne ⊢
    rw [eW, eH, eT, mul_assoc, ← mul_pow]
    congr 2
    simp only [div_eq_mul_inv]
    rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = c * b * (a * d) by intros; ring,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), mul_one]
  have eP : ∀ y, (((2 ^ 24 + y : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)) ^ 18 = mchgP2 1 y := by
    intro y; unfold mchgP2; rw [eH, eW]
  have ha : thrP 10002691074226 * ((((18 + 2) * 1 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) ≤ mchgEps2 1 := by
    unfold mchgEps2
    rw [eW, eT, card_E2, ← mul_div_assoc]
    push_cast
    gcongr
    · exact_mod_cast (show (20 : ℕ) ≤ 20 * nextList 1 by omega)
    · norm_num
  show thrP 10002691074226 * ((((18 + 2) * 1 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) *
      (((2 ^ 24 + y : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)) ^ 18 +
      (((270139 - 1 + x : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)) ^ 18) ≤
    thrP 10002691074226 * ((((18 + 2) * 1 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) *
      (((2 ^ 24 + 0 : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)) ^ 18 +
      (((270139 - 1 + 0 : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)) ^ 18) +
    mchgX (Function.update (fun _ => (0, 0)) 1 (x, y))
  rw [Lvm6.Whir.mchgX_update (by norm_num), mul_add, mul_add, key, key, eP, eP, Lvm6.Whir.mchgP2_zero,
    Lvm6.Whir.mchgW1_zero (by norm_num), ← mul_assoc, ← mul_assoc, mul_one, mul_one]
  generalize thrP 10002691074226 * ((((18 + 2) * 1 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) = a at ha ⊢
  have hp := Lvm6.Whir.one_le_mchgP2 1 y
  have hw := Lvm6.Whir.one_le_mchgW1 (i := 1) (by norm_num) x
  generalize mchgP2 1 y = p at hp ⊢
  generalize mchgW1 1 x = w at hw ⊢
  rw [mul_one]
  calc a * p + mchgEps1 1 * w = a + mchgEps1 1 + mchgEps1 1 * (w - 1) + a * (p - 1) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hp, ← add_tsub_cancel_of_le hw]
        ring
    _ ≤ a + mchgEps1 1 + (mchgEps1 1 * (w - 1) + mchgEps2 1 * (p - 1)) := by
        rw [add_assoc (a + mchgEps1 1)]
        gcongr

open Lvm6.Whir (mchgX mchgEps1 mchgW1 treeA treeW treeH thrP) in
/-- **`FinHX` holds** at the dev tree's MCHG ledger (`treeA 2 = 696`, `treeW 2 = 9`, `treeH 2 = 22`,
`mchgQT[2] = 2^53`): the level-2 row is the tree-2 term of `mchgX` (as `hyps_deployed_fin`). -/
theorem finHX_holds : FinHX := by
  intro x
  have eA : treeA 2 = 696 := by decide
  have eW : treeW 2 = 9 := by decide
  have eH : treeH 2 = 22 := by decide
  have eT : Lvm6.Params17BS.mchgQT.getD 2 0 = 2 ^ 49 := by decide
  have key : ∀ x, eTermθ (2 ^ 49) 9 (2 ^ 22) 696 x = mchgEps1 2 * mchgW1 2 x := by
    intro x
    have hne : ((treeA 2 - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Lvm6.Whir.treeA_cast_ne_zero (by norm_num)
    unfold eTermθ mchgEps1 mchgW1
    rw [eA] at hne ⊢
    rw [eW, eH, eT, mul_assoc, ← mul_pow]
    congr 2
    simp only [div_eq_mul_inv]
    rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = c * b * (a * d) by intros; ring,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), mul_one]
  refine le_of_eq ?_
  rw [key, key, Lvm6.Whir.mchgW1_zero (by norm_num), Lvm6.Whir.mchgX_update (by norm_num),
    Lvm6.Whir.mchgP2_zero, tsub_self, mul_zero, add_zero]
  conv_lhs => rw [← add_tsub_cancel_of_le (Lvm6.Whir.one_le_mchgW1 (i := 2) (by norm_num) x)]
  ring

/-- **P19 with only the N2 shapes as premises**: `LadOKPQ εIB ladH 23 (1498785 − 6)`. -/
theorem ladOK_ladH' (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    LadOKPQ Lvm6.Params17BS.εIB_enn (ladH b) 25 (1498785 - 6) :=
  ladOK_ladH b hinner hinnerU midHX_holds finHX_holds

/-- **The deployed seams with only the N2 shapes as premises.** -/
theorem seams_ladH (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    SeamDoom (whirPQ (ladH b)) ∧ SeamGood (whirPQ (ladH b)) (GWPQ (ladH b)) :=
  ⟨seamDoom_ladH b hinner hinnerU midHX_holds finHX_holds, seamGood_ladH b hinner hinnerU midHX_holds finHX_holds⟩

end Lvm6.PQM1



end

-- ===== module PQSubOK =====
section
/-
H-PQ2 item 5 (CN-FMT): the MCHG structural invariant `MchgSubOK` of the PQ opening `whirPQ (ladPQD M1 V2)` at
commitment index `1` (`whirPB_subOK`'s analogue), from the shape facts `SubPQ M1 V2` of the last two levels
(level 1's commitment `(22, 32)` at tree 2, its query group at tree 1; level 2's query group at tree 2; the inner
protocol opens nothing). Level 0 is the leader's `midB0L`, proved as in `whirPB_subOK`.
-/

set_option autoImplicit false

namespace Lvm6.BipBridge.PQ

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Params17BS (mchgDrawC mchgDrawKq queryT mchgQT)
open Lvm6.Whir (drawDig)
open Lvm6.BipBridge

/-- A program that commits and opens nothing meets the invariant at any index. -/
theorem mchgSubOK_of_noCapOpn {α : Type} {p : VerifierProgram α} {n0 : ℕ} (hp : NoCapOpn p) :
    MchgSubOK p n0 :=
  ⟨fun _ l ht w k _ ha => absurd ha (hp.noCommit l ht w k), fun _ l i ps k _ ha => absurd ha (hp.noQuery l i ps k),
    fun l i ps k ha => absurd ha (hp.noQuery l i ps k)⟩

theorem noCapOpn_ite (c : Prop) [Decidable c] {α : Type} (a : α) :
    NoCapOpn (if c then VerifierProgram.ret a else (VerifierProgram.fail : VerifierProgram α)) := by
  split
  · exact noCapOpn_ret a
  · exact noCapOpn_fail

/-- **A query group followed by its openings**: the group `grpT TQ k` at tree `i`, the openings at positions
`pos qv` read from the group's draws, then `afterQ`. -/
theorem mchgSubOK_grpQuery {β : Type} (TQ k i n0 : ℕ) (pos : List E2 → List ℕ)
    (afterQ : List E2 → List (List K) → VerifierProgram β)
    (hi3 : i < 3) (hin : i < n0) (hk : mchgDrawKq i ≤ k) (hTQ : TQ = mchgQT.getD i 0)
    (hlenP : ∀ qv, (pos qv).length ≤ (mchgDrawKq i + 1) * mchgDrawC i)
    (hpos : ∀ qv r (hr : r < (pos qv).length), (pos qv)[r] % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (r / mchgDrawC i) 0) (r % mchgDrawC i)).val)
    (hAfterSub : ∀ qv rows, MchgSubOK (afterQ qv rows) n0)
    (hshape : ∀ qv rows, (∃ k', afterQ qv rows = .read k') ∨ (∃ b, afterQ qv rows = .ret b) ∨
      afterQ qv rows = .fail)
    (hdet : ∀ qv rows₁ rows₂ e, (afterQ qv rows₁).after [Ev.read e] ≠ some .fail →
      (afterQ qv rows₂).after [Ev.read e] ≠ some .fail →
      (afterQ qv rows₁).after [Ev.read e] = (afterQ qv rows₂).after [Ev.read e]) :
    MchgSubOK (Lvm6.Whir.chalE2T.grpT TQ k >>= fun qv =>
      VerifierProgram.queryOpenings i (pos qv) >>= afterQ qv) n0 := by
  let cont : List E2 → VerifierProgram β := fun qv => VerifierProgram.queryOpenings i (pos qv) >>= afterQ qv
  change MchgSubOK (Lvm6.Whir.chalE2T.grpT TQ k >>= cont) n0
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k' hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv => simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = n0 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using
            (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k' hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro h_pre l i' ps k' hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret TQ k hq
        simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨hi', rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0, hi']
        refine ⟨hi3, hin, hlenP _, by simp only [List.length_cons, hlen]; omega, by rwa [← hTQ], ?_⟩
        intro r hr
        rw [hpos _ r hr]
        have hdiv : r / mchgDrawC i < mchgDrawKq i + 1 := by
          have hcpos : 0 < mchgDrawC i := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr (hlenP _))
        have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0 =
            e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0) := by
          cases hq' : r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm : m < cs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = n0 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using
            (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k' hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i' ps k' ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        exact ⟨fun rows => hshape qv rows, fun rows₁ rows₂ e => hdet qv rows₁ rows₂ e⟩
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k' h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2

/-- **The shape facts of H-PQ2's last two levels** for the MCHG invariant: level 1 commits `(22, 32)` (tree 2) and
queries tree 1 with the leader's level-1 group; level 2 queries tree 2 with `mchgDrawKq 2 + 1` draws; the inner
protocol commits and opens nothing. -/
structure SubPQ {n ℓ n' ℓ' ks : ℕ} (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) : Prop where
  ht1 : M1.ht = 22
  wd1 : M1.wd = 32
  i1 : M1.i = 1
  TQ1 : M1.TQ = mchgQT.getD 1 0
  kq1 : mchgDrawKq 1 ≤ M1.L.kq + 1
  t1 : M1.L.t ≤ (mchgDrawKq 1 + 1) * mchgDrawC 1
  pos1 : ∀ (qv : List E2) (k : Fin M1.L.t), (Lvm6.Whir.qPos M1.L qv k : ℕ) % 2 ^ mchgTreeHt 1 =
    (drawDig (mchgTreeHt 1) (qv.getD (k.val / mchgDrawC 1) 0) (k.val % mchgDrawC 1)).val
  i2 : V2.i = 2
  Tq2 : V2.Tq = mchgQT.getD 2 0
  kq2 : mchgDrawKq 2 ≤ V2.kq
  t2 : V2.t ≤ (mchgDrawKq 2 + 1) * mchgDrawC 2
  pos2 : ∀ (qv : List E2) (k : Fin V2.t), (V2.pos (Lvm6.Whir.gv qv) k : ℕ) % 2 ^ mchgTreeHt 2 =
    (drawDig (mchgTreeHt 2) (qv.getD (k.val / mchgDrawC 2) 0) (k.val % mchgDrawC 2)).val
  inner : ∀ w σ s v, NoCapOpn (V2.inner w σ s v)

/-- The tree-2 commitment `(22, 32)` meets the MCHG shape at index `2` (`256 B` leaves, no cap). -/
theorem shape_22_32 : (2 < 3 ∧ 22 = mchgTreeHt 2 ∧ V.capOfL Cert.levs3 22 32 = 0 ∧
    8 * min (V.occL Cert.levs3 22 32) 32 = mchgLeafBytes 2) := by
  decide +kernel

/-- **Level 2's terminal** meets the invariant at index `3`. -/
theorem termPQ_subOK {n' ℓ' ks : ℕ} (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks)
    (hi : V2.i = 2) (hTq : V2.Tq = mchgQT.getD 2 0) (hkq : mchgDrawKq 2 ≤ V2.kq)
    (ht : V2.t ≤ (mchgDrawKq 2 + 1) * mchgDrawC 2)
    (hpos : ∀ (qv : List E2) (k : Fin V2.t), (V2.pos (Lvm6.Whir.gv qv) k : ℕ) % 2 ^ mchgTreeHt 2 =
      (drawDig (mchgTreeHt 2) (qv.getD (k.val / mchgDrawC 2) 0) (k.val % mchgDrawC 2)).val)
    (s : Fin (ks + 1) → E2) (v : List E2) (b : V2.β) :
    MchgSubOK (Lvm6.Whir.PQ.termPQ Lvm6.Whir.chalE2T V2 s v b) 3 := by
  rw [Lvm6.Whir.PQ.termPQ, hi]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun γv =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun rv =>
      mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
        mchgSubOK_grpQuery V2.Tq V2.kq 2 3 _ _ (by decide) (by decide) hkq hTq ?_ ?_ ?_ ?_ ?_
  · intro qv; simpa [List.length_ofFn] using ht
  · intro qv r hr
    simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn]
    exact hpos qv ⟨r, hr⟩
  · intro qv rows
    exact mchgSubOK_of_noCapOpn (noCapOpn_ite _ _)
  · intro qv rows
    split_ifs
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr rfl)
  · intro qv rows₁ rows₂ e _ _
    split_ifs <;> rfl

/-- **The last two levels** (`tailPQ`, the inner protocol, the terminal) meet the invariant at index `2`. -/
theorem last2_subOK {n ℓ n' ℓ' ks : ℕ} (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (hS : SubPQ M1 V2)
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    MchgSubOK (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.last2 M1 V2) w σ) 2 := by
  rw [Lvm6.Whir.PQ.ladPQP]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs => ?_
  have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
      VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
  unfold Lvm6.Whir.PQ.tailPQ
  simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
  rw [hS.ht1, hS.wd1, hS.i1]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun hi =>
    mchgSubOK_commit_sep 22 32 2 _ shape_22_32 fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun sv =>
        mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
          mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun v =>
          mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
            mchgSubOK_grpQuery M1.TQ (M1.L.kq + 1) 1 3 _ _ (by decide) (by decide) hS.kq1 hS.TQ1 ?_ ?_ ?_ ?_ ?_
  · intro qv; simpa [List.length_ofFn] using hS.t1
  · intro qv r hr
    simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn]
    exact hS.pos1 qv ⟨r, hr⟩
  · intro qv rows
    refine mchgSubOK_bind_noCapOpn noCapOpn_readF fun cSum =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ => ?_
    unfold Lvm6.Whir.PQ.finPQP
    exact mchgSubOK_bind_noCapOpn (hS.inner _ _ _ _) fun b =>
      termPQ_subOK V2 hS.i2 hS.Tq2 hS.kq2 hS.t2 hS.pos2 _ _ b
  · intro qv rows
    exact .inl ⟨_, rfl⟩
  · intro qv rows₁ rows₂ e hne1 hne2
    simp only [Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, VerifierProgram.readScalar,
      Bind.bind, Pure.pure, VerifierProgram.bind, VerifierProgram.after, VerifierProgram.require] at hne1 hne2 ⊢
    split_ifs at hne1 hne2 ⊢
    · rfl
    · exact absurd rfl hne2
    · exact absurd rfl hne1
    · exact absurd rfl hne1

theorem midPQ_subOK {n ℓ n' ℓ' : ℕ}
    (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE n' ℓ')
    (i : ℕ) (hi_eq : M.i = i) (hi3 : i < 3) (hi1 : i + 1 < 3)
    (hsh : M.ht = mchgTreeHt (i + 1) ∧ V.capOfL Cert.levs3 M.ht M.wd = 0 ∧
      8 * min (V.occL Cert.levs3 M.ht M.wd) M.wd = mchgLeafBytes (i + 1))
    (hTQ : M.TQ = mchgQT.getD i 0) (hkq : M.L.kq = mchgDrawKq i)
    (htle : M.L.t ≤ (mchgDrawKq i + 1) * mchgDrawC i)
    (hpos : ∀ (qv : List E2) (k : Fin M.L.t),
      (Lvm6.Whir.qPos M.L qv k : ℕ) % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (k.val / mchgDrawC i) 0) (k.val % mchgDrawC i)).val)
    (hrest : ∀ w' σ', MchgSubOK (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w' σ') (i + 2))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    MchgSubOK (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) (i + 1) := by
  rw [Lvm6.Whir.PQ.ladPQP]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs => ?_
  -- Expand `tailP2 >>= fun o => ladPQP rest ...` using `VerifierProgram.bind_assoc`
  have hAssoc : (Lvm6.Whir.tailP2 M.L Lvm6.Whir.chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs) >>= fun o =>
        Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)) =
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.L.nh >>= fun hi =>
        VerifierProgram.readCommitment M.ht M.wd >>= fun _ =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        Lvm6.Whir.chalE2T.grpT M.TO ((M.L.ko + 1) + M.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2T.grpT M.TQ (M.L.kq + 1) >>= fun qv =>
        VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k : ℕ)) >>= fun rows =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun cSum =>
        VerifierProgram.require (cSum = ∑ k : Fin M.L.t, (Lvm6.Whir.qLam M.L qv) ^ ((k : ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k) >>= fun _ =>
        Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
            ⟨hi, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
              y, y', Lvm6.Whir.qPos M.L qv, Lvm6.Whir.qLam M.L qv, cSum⟩)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' (Lvm6.Whir.qLam M.L qv) cSum)) := by
    unfold Lvm6.Whir.tailP2
    have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
        VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
    simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
  rw [hAssoc]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun hi =>
    mchgSubOK_commit_sep M.ht M.wd (i + 1) _ ⟨hi1, hsh⟩ fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun zv =>
        mchgSubOK_bind_noCapOpn noCapOpn_readF fun y =>
          mchgSubOK_bind_noCapOpn noCapOpn_readF fun y' => ?_
  let mkNext : List E2 → E2 → VerifierProgram Bool := fun qv cSum =>
    Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
      (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
        ⟨hi, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
          y, y', Lvm6.Whir.qPos M.L qv, Lvm6.Whir.qLam M.L qv, cSum⟩)
      (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' (Lvm6.Whir.qLam M.L qv) cSum)
  let afterQ : List E2 → List (List K) → VerifierProgram Bool := fun qv rows =>
    Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun cSum =>
    VerifierProgram.require (cSum = ∑ k : Fin M.L.t, (Lvm6.Whir.qLam M.L qv) ^ ((k : ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k) >>= fun _ =>
    mkNext qv cSum
  let cont : List E2 → VerifierProgram Bool := fun qv =>
    VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k : ℕ)) >>= afterQ qv
  have hAfterSub : ∀ qv rows, MchgSubOK (afterQ qv rows) (i + 2) := fun qv rows =>
    mchgSubOK_bind_noCapOpn noCapOpn_readF fun cSum =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ => hrest _ _
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv => simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = i + 2 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro h_pre l i' ps k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret M.TQ (M.L.kq + 1) hq
        simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0, hi_eq]
        refine ⟨hi3, by omega, by simpa using htle, by simp [hlen, hkq], by rwa [← hTQ], ?_⟩
        intro r hr
        simp only [List.length_ofFn] at hr
        simp only [List.getElem_ofFn]
        rw [hpos (e2OfE c0 :: cs.map e2OfE) ⟨r, hr⟩]
        have hdiv : r / mchgDrawC i < mchgDrawKq i + 1 := by
          have hcpos : 0 < mchgDrawC i := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr htle)
        have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0 = e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0) := by
          cases hq' : r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm : m < cs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = i + 2 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i' ps k ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        refine ⟨fun rows => .inl ⟨_, rfl⟩, fun rows₁ rows₂ e hne1 hne2 => ?_⟩
        simp only [afterQ, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, VerifierProgram.readScalar,
          Bind.bind, Pure.pure, VerifierProgram.bind, VerifierProgram.after, VerifierProgram.require] at hne1 hne2 ⊢
        split_ifs at hne1 hne2 ⊢
        · rfl
        · exact absurd rfl hne2
        · exact absurd rfl hne1
        · exact absurd rfl hne1
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2


/-- **Item 5: the PQ opening's MCHG invariant** (`whirPB_subOK`'s analogue) at the deployed ladder
`ladPQD M1 V2 = .mid midB0 (.last2 M1 V2)`, from the last two levels' shape facts. -/
theorem whirPQ_subOK {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) (hS : SubPQ M1 V2) (cl : StackClaim6) :
    MchgSubOK (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl) 1 := by
  unfold Lvm6.Whir.PQ.whirPQ Lvm6.Whir.PQ.Int.ladPQD
  refine midPQ_subOK Lvm6.Subfield32.XB.midB0 _ 0 rfl (by decide) (by decide)
    ⟨rfl, by decide +kernel, by decide +kernel⟩ rfl rfl (by decide) ?_ (fun w σ => last2_subOK M1 V2 hS w σ) _ _
  intro qv k
  simp only [Lvm6.Whir.qPos, Lvm6.Subfield32.XB.midB0, Lvm6.Subfield32.Deployed.midB0L,
    Lvm6.Subfield32.Deployed.midEOfWS, Lvm6.Subfield32.Deployed.tailE2, Lvm6.Whir.posE2, mchgTreeHt, mchgDrawC,
    drawDig]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))

end Lvm6.BipBridge.PQ


end

-- ===== module SeamConv =====
section

/-!
# Adaptive to non-adaptive specifications (CN-SEAM)

An adaptive MCHG specification `ASpecAt θ p Pre Post ε` covers an adversary who, before every challenge, picks a
multi-valued row snapshot within the ambiguity budget `θ`, and opens rows from it. The non-adaptive `Spec` answers
every opening canonically from the committed words (`answer`). The canonical answer is the adversary who always
picks the *canonical snapshot* (`canon`: the committed row, a singleton), which is within every budget. So a
non-adaptive run is an adaptive run, as soon as every committed word is well-shaped (a snapshot row must have the
committed width, the canonical answer need not).

* `WSc h`: every commitment of `h` is well-shaped (every commitment made inside a run is, by `Reach.commit`).
* `Spec.ofASpecAt`: `ASpecAt θ p Pre Post ε` and `Pre ⇒ WSc` give `Spec p Pre Post ε 0 0`, at the same `ε`.
* `Spec.ofASpecFam`: the family's member at the zero budget (`mchgX_zero`) gives `Spec p Pre Post ε 0 0`.
* `Spec.ofASpecFamNil`: at `Pre h := h = []` (whole programs) the `WSc` premise is automatic.
-/

set_option autoImplicit false

namespace Lvm6.Whir.Conv

open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram Finset
open scoped ENNReal

/-- **Every commitment of the history `h` is well-shaped** (each row has the committed width). -/
def WSc (h : List Ev) : Prop := ∀ c ∈ commits h, WellShaped c.2.1 c.2.2

/-- The empty history has no commitment. -/
theorem wsc_nil : WSc [] := fun c hc ↦ by simp [commits] at hc

/-- **The canonical snapshot** of `h`: at commitment `i` and position `p`, the committed row (if it has the
committed width), and nothing else. -/
noncomputable def canon (h : List Ev) : Snap := fun i p ↦
  match (commits h)[i]? with
  | some (_, wd, W) => if (W p).length = wd then {W p} else ∅
  | none => ∅

/-- The number of challenges drawn since the last prover move, on a reversed history. -/
def nTr : List Ev → ℕ
  | [] => 0
  | Ev.sample _ :: es => nTr es + 1
  | Ev.query _ :: es => nTr es
  | _ :: _ => 0

/-- **The canonical snapshot list** of the run `l` after `h₀`: one canonical snapshot per challenge of the current
group. -/
noncomputable def cσ (h₀ l : List Ev) : List Snap := List.replicate (nTr l.reverse) (canon (h₀ ++ l))

theorem commits_snoc (h : List Ev) (e : Ev) : commits (h ++ [e]) = commits h ++ commits [e] :=
  VerifierProgram.commits_app h [e]

theorem canon_sample (h : List Ev) (c : E) : canon (h ++ [Ev.sample c]) = canon h := by
  unfold canon; rw [commits_snoc]; simp [commits]

theorem canon_query (h : List Ev) (rows : List (List K)) : canon (h ++ [Ev.query rows]) = canon h := by
  unfold canon; rw [commits_snoc]; simp [commits]

theorem cσ_nil (h₀ : List Ev) : cσ h₀ [] = [] := rfl

theorem cσ_read (h₀ l : List Ev) (x : E) : cσ h₀ (l ++ [Ev.read x]) = [] := by simp [cσ, nTr]

theorem cσ_grind (h₀ l : List Ev) (b : ℕ) : cσ h₀ (l ++ [Ev.grind b]) = [] := by simp [cσ, nTr]

theorem cσ_commit (h₀ l : List Ev) (ht w : ℕ) (word : LeanVM.Protocol.Compile.Word) :
    cσ h₀ (l ++ [Ev.commit ht w word]) = [] := by simp [cσ, nTr]

theorem cσ_sample (h₀ l : List Ev) (c : E) :
    cσ h₀ (l ++ [Ev.sample c]) = cσ h₀ l ++ [canon (h₀ ++ l)] := by
  unfold cσ
  rw [← List.append_assoc, canon_sample]
  simp [nTr, List.replicate_succ']

theorem cσ_query (h₀ l : List Ev) (rows : List (List K)) : cσ h₀ (l ++ [Ev.query rows]) = cσ h₀ l := by
  unfold cσ
  rw [← List.append_assoc, canon_query]
  simp [nTr]

/-- At a boundary (the run ends with a prover move) the canonical snapshot list is empty. -/
theorem cσ_endsMove (h₀ : List Ev) {l : List Ev} (hne : l ≠ []) (hm : EndsMove l) : cσ h₀ l = [] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append]
    cases b with
    | read x => exact cσ_read h₀ L x
    | grind b => exact cσ_grind h₀ L b
    | commit ht w word => exact cσ_commit h₀ L ht w word
    | sample c => simp [EndsMove] at hm
    | query rows => simp [EndsMove] at hm

/-- **The canonical snapshot is within every budget** (no non-canonical position, at most one row per position). -/
theorem snapOK_canon (θ : Amb) (h : List Ev) : SnapOKθ θ h (canon h) := by
  intro i ht wd W hc
  have hσ : ∀ p, canon h i p = if (W p).length = wd then {W p} else ∅ := fun p ↦ by simp only [canon, hc]
  refine ⟨fun p r hr ↦ ?_, ?_, ?_⟩
  · rw [hσ] at hr
    split_ifs at hr with hw
    · rw [Finset.mem_singleton] at hr; subst hr; exact hw
    · simp at hr
  · refine le_trans (le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))) (Nat.zero_le _)
    rintro p - ⟨r, hr, hne⟩
    rw [hσ] at hr
    split_ifs at hr
    · rw [Finset.mem_singleton] at hr; exact hne hr
    · simp at hr
  · calc (∑ p ∈ Finset.range (2 ^ ht), (canon h i p).card) ≤ ∑ _p ∈ Finset.range (2 ^ ht), 1 :=
          Finset.sum_le_sum fun p _ ↦ by rw [hσ]; split_ifs <;> simp
      _ = 2 ^ ht := by simp
      _ ≤ 2 ^ ht + (θ i).2 := Nat.le_add_right _ _

/-- **The canonical answer is a multi-valued answer** against canonical snapshots, on well-shaped commitments. -/
theorem ansOK_canon {h : List Ev} (hw : WSc h) (n : ℕ) {i : ℕ} {ps : List ℕ} {rows : List (List K)}
    (ha : answer h i ps = some rows) : AnsOK h (List.replicate n (canon h)) i ps rows := by
  unfold answer at ha
  cases hc : (commits h)[i]? with
  | none => rw [hc] at ha; cases ha
  | some c =>
    obtain ⟨ht, wd, W⟩ := c
    rw [hc] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    have hW : WellShaped wd W := hw _ (List.mem_of_getElem? hc)
    refine ⟨ht, wd, W, hc, by simp, fun r hr ↦ ?_⟩
    have hrow : (ps.map fun p ↦ W (p % 2 ^ ht)).getD r [] = W (ps[r] % 2 ^ ht) := by
      simp [List.getD_eq_getElem?_getD, hr]
    rw [hrow]
    split
    · rename_i σ hσ
      rw [List.getElem?_replicate] at hσ
      split_ifs at hσ
      · cases hσ
        simp [canon, hc, hW (ps[r] % 2 ^ ht)]
    · rfl

/-- Runs keep commitments well-shaped. -/
theorem wsc_reach {α : Type} {p : VerifierProgram α} {h₀ l : List Ev} (hw : WSc h₀) (hr : p.Reach h₀ l) :
    WSc (h₀ ++ l) := by
  induction hr with
  | nil => simpa using hw
  | read x _ _ ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c hc
  | sample c _ _ ih =>
    intro c' hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c' hc
  | grind _ _ ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c hc
  | commit word _ _ hws ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc
    simp only [commits, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact hws
  | query _ _ _ ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c hc

/-- **A non-adaptive run is an adaptive run** with the canonical snapshots, at every budget. -/
theorem areach_canon (θ : Amb) {α : Type} {p : VerifierProgram α} {h₀ l : List Ev} (hw : WSc h₀)
    (hr : p.Reach h₀ l) : AReachθ θ p h₀ [] l (cσ h₀ l) := by
  induction hr with
  | nil => exact .nil
  | read x _ ha ih => rw [cσ_read]; exact ih.read x ha
  | sample c hr' ha ih =>
    rw [cσ_sample]; exact ih.sample _ c ha (snapOK_canon θ _)
  | grind _ ha ih => rw [cσ_grind]; exact ih.grind ha
  | commit word _ ha hws ih => rw [cσ_commit]; exact ih.commit word ha hws
  | query hr' ha hans ih =>
    rw [cσ_query]; exact ih.query ha (ansOK_canon (wsc_reach hw hr') _ hans)

end Lvm6.Whir.Conv

namespace LeanVM.Protocol.Compile.Spec

open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram Lvm6.Whir Lvm6.Whir.Conv
open scoped ENNReal

open Classical in
/-- **Adaptive ⇒ non-adaptive, at the same escape**: an adaptive specification at any budget `θ`, from a
precondition under which every commitment is well-shaped, is a non-adaptive specification at lead `0`, tail `0`.
Doom and potential are the adaptive ones at the canonical snapshots (`cσ`); where `h₀` has an ill-shaped
commitment, doom fails and the potential is `1`. -/
noncomputable def ofASpecAt {α : Type} {θ : Amb} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {ε : ℝ≥0∞} (A : ASpecAt θ p Pre Post ε) (hPre : ∀ h, Pre h → WSc h) :
    Spec p Pre Post ε 0 0 where
  D h₀ l := WSc h₀ ∧ A.D h₀ l (cσ h₀ l)
  V h₀ l := if WSc h₀ then A.V h₀ l (cσ h₀ l) else 1
  le_one h₀ l := by split_ifs; exacts [A.le_one _ _ _, le_rfl]
  start_D h₀ hp := ⟨hPre h₀ hp, A.start_D h₀ [] hp⟩
  start_V h₀ hp := by rw [ite_eq_left (hPre h₀ hp)]; exact (A.start_V h₀ [] hp).le
  read x hr ha hD := ⟨hD.1, by rw [cσ_read]; exact A.read x (areach_canon θ hD.1 hr) ha hD.2⟩
  grind hr ha hD := ⟨hD.1, by rw [cσ_grind]; exact A.grind (areach_canon θ hD.1 hr) ha hD.2⟩
  commit word hr ha hw hD := ⟨hD.1, by rw [cσ_commit]; exact A.commit word (areach_canon θ hD.1 hr) ha hw hD.2⟩
  sample {h₀ l _} hr ha := by
    by_cases hw : WSc h₀
    · simp only [ite_eq_left hw, cσ_sample]
      exact A.sample (canon (h₀ ++ l)) (areach_canon θ hw hr) ha (snapOK_canon θ _)
    · simp only [ite_eq_right hw]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query {h₀ l _ _ _ _} hr ha hans := by
    by_cases hw : WSc h₀
    · simp only [ite_eq_left hw, cσ_query]
      exact A.query (areach_canon θ hw hr) ha (ansOK_canon (wsc_reach hw hr) _ hans)
    · simp only [ite_eq_right hw, le_refl]
  moveEnd {h₀ _ _} hr ha hm hD := by
    by_cases hw : WSc h₀
    · rw [ite_eq_left hw]; exact A.moveEnd (areach_canon θ hw hr) ha hm fun h ↦ hD ⟨hw, h⟩
    · rw [ite_eq_right hw]
  retEnd {h₀ _ _} hr ha hD := by
    by_cases hw : WSc h₀
    · rw [ite_eq_left hw]; exact A.retEnd (areach_canon θ hw hr) ha fun h ↦ hD ⟨hw, h⟩
    · rw [ite_eq_right hw]
  retDoom _ _ _ := by simp
  post hr ha hD := A.post (areach_canon θ hD.1 hr) ha hD.2
  bound {h₀ l} hr hne hm hD := by
    rw [ite_eq_left hD.1]
    have hc : cσ h₀ l = [] := cσ_endsMove h₀ hne hm
    have hr' := areach_canon θ hD.1 hr
    rw [hc] at hr'
    have hb := A.bound hr' hne hm (hc ▸ hD.2)
    rw [hc]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))).trans hb

/-- **Adaptive family ⇒ non-adaptive, at the same escape** (the zero-budget member, `mchgX_zero`). -/
noncomputable def ofASpecFam {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {ε : ℝ≥0∞} (A : ASpecFam p Pre Post ε) (hPre : ∀ h, Pre h → WSc h) :
    Spec p Pre Post ε 0 0 :=
  ofASpecAt ((A.S fun _ ↦ (0, 0)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) (by rw [mchgX_zero, add_zero])) hPre

/-- **Whole programs**: from the empty history, the adaptive family gives the non-adaptive specification. -/
noncomputable def ofASpecFamNil {α : Type} {p : VerifierProgram α} {Post : α → List Ev → Prop} {ε : ℝ≥0∞}
    (A : ASpecFam p (fun h ↦ h = []) Post ε) : Spec p (fun h ↦ h = []) Post ε 0 0 :=
  ofASpecFam A fun _ hh ↦ hh ▸ wsc_nil

end LeanVM.Protocol.Compile.Spec

namespace Lvm6.Whir.Conv

open LeanVM.Protocol.Compile

/-- Control (`WSc` is not trivial): a history whose one commitment has a row of the wrong width. -/
theorem not_wsc_bad : ¬ WSc [Ev.commit 0 1 fun _ ↦ []] := fun h ↦ by
  have := h (0, 1, fun _ ↦ []) (by simp [commits]) 0
  simp at this

/-- Control (`WSc` holds on well-shaped commitments). -/
theorem wsc_good : WSc [Ev.commit 0 0 fun _ ↦ []] := fun c hc p ↦ by
  simp [commits] at hc; subst hc; rfl

end Lvm6.Whir.Conv


end

-- ===== module SeamTop =====
section

/-!
# H-PQ2 top theorem without the non-adaptive seams (CN-SEAM)

`certifiedHPQ2N`: `certifiedHPQ2` with `hDmS`/`hGdS` dropped; the non-adaptive spec that `KBcompactPQ` (the B branch's
`KCert` inside `K3`) needs is derived from the adaptive one by `Spec.ofASpecFamNil`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Int.Top

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
/-- **Control**: the leader's certificate through `certifiedPQG` with the non-adaptive spec derived from the adaptive
one (`Spec.ofASpecFamNil (SIBMchg hL …)` in place of `SIB`). -/
theorem certifiedCompact_ofPQG_conv (hL : Lvm6.Subfield32.Deployed.LadBOkMchg) (hFS : Lvm6.BipBridge.FinBSubOK)
    (hO : Lvm6.Subfield32.Deployed.OpsDBEq) (hT : Lvm6.KBB.Four.LadBtB)
    (hR : Lvm6.CompactB.RegionsB) (hN0 : Lvm6.Subfield32.XB.NDBEq) (hFk : Lvm6.XB.FillOKB) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  certifiedPQG _ Lvm6.CombinedWire.VSBcompact (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) Lvm6.Subfield32.Snd.RGB
    P₂ Lvm6.CombinedCert.submissionCompact_eq
    (Lvm6.CombinedCert.computesU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact))) Lvm6.CombinedCert.sizeU2C
    Lvm6.CombinedWire.queries_VSBcompact Lvm6.CombinedWire.VSBcompact_off
    (fun hB x ↦ LeanVM.Protocol.Compile.Spec.ofASpecFamNil (SIBMchg hL hB x)) (SIBMchg hL) (followsP₂ hO)
    (fun hB vk ↦ mchgProgOK_scheme3 hFS hO (V.Φ6 V.base6 hB) vk (ok₂ vk)) (repB_leader hO hT hR hN0 hFk)

set_option maxRecDepth 4000 in
/-- **`certifiedHPQ2` without the non-adaptive seams** (CN-SEAM). `certifiedHPQ2`'s hypotheses minus `hDmS`, `hGdS`:
`certifiedPQG`'s non-adaptive spec `hSIB` is the adaptive one (`adaptivePQ`) through `Spec.ofASpecFamNil`
(adaptive soundness gives non-adaptive soundness at the same escape; `SeamConv`). -/
theorem certifiedHPQ2N {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (S : Submission) (VS : SProg) (decB : XIR)
    (hS : S = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp : Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize : (extXU2C DD decB).body.size ≤ progCap)
    (hqVS : ∀ H vk c π, ((VS vk c π).queries H).length ≤ qVlvm)
    (VS_off : ¬ V.guard6 = true → VS = W.VSoff)
    (hn : n'' = 2 ^ M1.ht) (hi : M1.i = 1)
    (hdom : M1.L.dom = Lvm6.Subfield32.Deployed.domE 24 (by norm_num))
    (hd : M1.L.d = 2 ^ 12 - 1 + 4) (hW : M1.WOK = Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2 : Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn
      (Lvm6.Whir.PQ.LadPQ.last2 M1 V2 : Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) (0 + 4))
      24 (270139 - 4))
    (hF : ∀ x, Follows (P₂PQ M1 V2 x) (opsOf (levsB P17B) (sched6B P17B)))
    (hsub : ∀ cl, Lvm6.BipBridge.MchgSubOK (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl) 1)
    (hRepB : ReplayB VS decB (GPQ M1 V2) (P₂PQ M1 V2)) :
    CertificateR XB.declared6B S
  := by
  have hok := Lvm6.Whir.PQ.Int.ladOK_D M1 V2 hi hdom hd hW h2
  have hA : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      ASpecFam (P₂PQ M1 V2 x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ GPQ M1 V2 h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := fun hB x ↦
    (Lvm6.KBB.Four.adaptivePQ M1 V2 hn hok V.base6.Ti (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge
  exact certifiedPQG S VS decB (GPQ M1 V2) (P₂PQ M1 V2) hS hComp hSize hqVS VS_off
    (fun hB x ↦ LeanVM.Protocol.Compile.Spec.ofASpecFamNil (hA hB x)) hA
    hF (fun hB vk ↦ Lvm6.BipBridge.mchgProgOK_scheme3G (V.Φ6 V.base6 hB) vk (P₂PQ M1 V2) (ok₂ vk) hF
      fun x ↦ Lvm6.BipBridge.progW_subOK _ hsub x) hRepB

end Lvm6.Whir.PQ.Int.Top


end

-- ===== module PQTopF =====
section

/-!
# H-PQ2 top theorem without the non-adaptive seams (CN-SEAM)

`certifiedHPQ2N`: `certifiedHPQ2` with `hDmS`/`hGdS` dropped; the non-adaptive spec that `KBcompactPQ` (the B branch's
`KCert` inside `K3`) needs is derived from the adaptive one by `Spec.ofASpecFamNil`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Int.Top

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal

set_option maxRecDepth 4000 in
/-- **`certifiedHPQ2N` with the schedule obligations discharged** (CN-FMT): `hF` from the format facts
`FmtPQ M1 V2` (`follows_P₂PQ`, FORMAT-HPQ2 §1) and `hsub` from the shape facts `SubPQ M1 V2` (`whirPQ_subOK`). -/
theorem certifiedHPQ2F {n'' ℓ'' ks : ℕ}
    (M1 : Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' ℓ'' ks)
    (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (S : Submission) (VS : SProg) (decB : XIR)
    (hS : S = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp : Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize : (extXU2C DD decB).body.size ≤ progCap)
    (hqVS : ∀ H vk c π, ((VS vk c π).queries H).length ≤ qVlvm)
    (VS_off : ¬ V.guard6 = true → VS = W.VSoff)
    (hn : n'' = 2 ^ M1.ht) (hi : M1.i = 1)
    (hdom : M1.L.dom = Lvm6.Subfield32.Deployed.domE 24 (by norm_num))
    (hd : M1.L.d = 2 ^ 12 - 1 + 4) (hW : M1.WOK = Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2 : Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn
      (Lvm6.Whir.PQ.LadPQ.last2 M1 V2 : Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) (0 + 4))
      24 (270139 - 4))
    (hf : Lvm6.Whir.PQ.Int.Fmt.FmtPQ M1 V2) (hSub : Lvm6.BipBridge.PQ.SubPQ M1 V2)
    (hRepB : ReplayB VS decB (GPQ M1 V2) (P₂PQ M1 V2)) :
    CertificateR XB.declared6B S :=
  certifiedHPQ2N M1 V2 S VS decB hS hComp hSize hqVS VS_off hn hi hdom hd hW h2
    (Lvm6.Whir.PQ.Int.Fmt.follows_P₂PQ M1 V2 hf) (Lvm6.BipBridge.PQ.whirPQ_subOK M1 V2 hSub) hRepB

end Lvm6.Whir.PQ.Int.Top


end

-- ===== module PQInstH =====
section
/-
CN-FMT: items 4 and 5 at the deployed objects: `FmtPQ` and `SubPQ` at CN-M1's `M1` and CN-PD2's `V2 b`, so
`certifiedHPQ2F` at `(M1, V2 b)` needs no schedule or MCHG-shape hypothesis.
-/

set_option autoImplicit false

namespace Lvm6.PQM1.Inst

open Lvm6.PQFields LeanVM.Parameters Lvm6.Whir.PQ Lvm6.Subfield32.Deployed
open Lvm6.Params17BS (mchgDrawC mchgDrawKq mchgQT)
open Lvm6.Whir (drawDig)

variable (b : Module.Basis (Fin 4) B32 E2)

/-- **Item 4 at the deployed objects**: `M1`, `V2 b` meet FORMAT-HPQ2 §1's schedule facts. -/
theorem fmt_H : Lvm6.Whir.PQ.Int.Fmt.FmtPQ M1 (Lvm6.Whir.PQ.CNPD2.V2 b) where
  nh := rfl
  ht := rfl
  wd := rfl
  i1 := rfl
  ks := rfl
  na := rfl
  kq1 := rfl
  kg := rfl
  nr := rfl
  kq2 := rfl
  i2 := rfl
  inner := fun w σ s v ↦ Lvm6.Whir.PQ.Int.Fmt.follows_innerD w σ s v

/-- **Item 5 at the deployed objects**: `M1`, `V2 b` meet the MCHG shape facts. -/
theorem sub_H : Lvm6.BipBridge.PQ.SubPQ M1 (Lvm6.Whir.PQ.CNPD2.V2 b) where
  ht1 := rfl
  wd1 := rfl
  i1 := rfl
  TQ1 := by decide
  kq1 := by decide
  t1 := by decide
  pos1 := by
    intro qv k
    simp only [Lvm6.Whir.qPos, M1, tailE2, Lvm6.Whir.posE2, Lvm.Bip.mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  i2 := rfl
  Tq2 := show (2 : ℕ) ^ 49 = mchgQT.getD 2 0 by decide
  kq2 := show mchgDrawKq 2 ≤ 1 by decide
  t2 := show 9 ≤ (mchgDrawKq 2 + 1) * mchgDrawC 2 by decide
  pos2 := by
    intro qv k
    simp only [Lvm6.Whir.PQ.CNPD2.V2, Lvm6.Whir.posE2, Lvm6.Whir.gv, Lvm.Bip.mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  inner := fun w σ s v ↦ Lvm6.BipBridge.noCapOpn_of_follows (Lvm6.Whir.PQ.Int.Fmt.follows_innerD w σ s v)
    (by decide +kernel)

end Lvm6.PQM1.Inst


end

-- ===== module PQTopH =====
section

/-!
# H-PQ2 top theorem without the non-adaptive seams (CN-SEAM)

`certifiedHPQ2N`: `certifiedHPQ2` with `hDmS`/`hGdS` dropped; the non-adaptive spec that `KBcompactPQ` (the B branch's
`KCert` inside `K3`) needs is derived from the adaptive one by `Spec.ofASpecFamNil`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Int.Top

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal


set_option maxRecDepth 4000 in
/-- **H-PQ2's certificate at the deployed ladder** `ladPQD M1 (V2 b)` (CN-FMT, from CN-M1's `M1` and P19 assembly
and CN-PD2's `V2`): `certifiedHPQ2F` with the ladder, schedule and MCHG-shape facts discharged. Left: P18's inner
specs `hinner`/`hinnerU` and the deployed shape-B objects and replay (`hS`, `hComp`, `hSize`, `hqVS`, `VS_off`,
`hRepB`). -/
theorem certifiedHPQ2H (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (hinner : Lvm6.Whir.PQ.InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : Lvm6.Whir.PQ.InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (S : Submission) (VS : SProg) (decB : XIR)
    (hS : S = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp : Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize : (extXU2C DD decB).body.size ≤ progCap)
    (hqVS : ∀ H vk c π, ((VS vk c π).queries H).length ≤ qVlvm)
    (VS_off : ¬ V.guard6 = true → VS = W.VSoff)
    (hRepB : ReplayB VS decB (GPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) (P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))) :
    CertificateR XB.declared6B S :=
  certifiedHPQ2F Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b) S VS decB hS hComp hSize hqVS VS_off Lvm6.PQM1.M1_hn
    Lvm6.PQM1.M1_i Lvm6.PQM1.M1_dom Lvm6.PQM1.M1_d Lvm6.PQM1.M1_WOK
    (Lvm6.PQM1.ladOK_last2 b hinner hinnerU Lvm6.PQM1.midHX_holds Lvm6.PQM1.finHX_holds)
    (Lvm6.PQM1.Inst.fmt_H b) (Lvm6.PQM1.Inst.sub_H b) hRepB

end Lvm6.Whir.PQ.Int.Top


end

-- ===== module PQX2D =====
section

/-!
# H-PQ2 integration (CN-INT): the level-2 chain at CN-X13's machine step `x2P`

`chain_D` at the deployed machine step `x2PD = x2P (layEx 2^19) 696 32 259 sB₀` (CN-X13's P13, `x2StepF_x2P`, at
the working layout `layEx` with `layOK_layEx`): `ChainPQF` for `.mid midB0 (.last2 M1 V2)` with machine facts
`MachPQ … x2PD (layEx 2^19) 259`, from the ladder hypotheses, `M1`'s domain and degree, and three facts of the
deployed named array (`post = id`, `dc + r₀ ≤ 259`, `Θ = 696`). `layEx` meets `MachOfPQ`'s layout premises
(`L2 = LvB FDep 2`, `lo = bDep`), and its fuel is P15's `x2Fuel_x2P` (`dD = 256`, `nr = 2^19`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Int

open Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters

/-- The scratch base of the deployed machine step (`layOK_layEx`'s). -/
def sBD : ℕ := 8300000000

/-- **The deployed level-2 layout** (CN-X13's `layEx` at `nr = 2^19`). -/
def layD : X2Lay := X13.layEx 512

/-- **The deployed level-2 machine step**: CN-X13's `x2P` at `Θ = 696`, `nC = 32`, `d2 = 259`. -/
def x2PD : Lvm.X.XIR := X13.x2P layD 696 32 259 sBD

/-- `layD` meets `MachOfPQ`'s layout premises. -/
theorem layD_premises : layD.L2 = Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2 ∧ Lvm6.XGB.bDep ≤ layD.lo ∧ layD.dD = 440 :=
  ⟨rfl, le_rfl, rfl⟩

/-- P15 at the deployed machine step. -/
theorem x2Fuel_D : X2Fuel x2PD Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) :=
  X13.x2Fuel_x2P layD sBD rfl le_rfl

variable {n'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 n'' 4 ks)
  (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' 4 ks)

/-- P13 at the deployed machine step, for a named array with `post = id`, `dc + r₀ ≤ 259` and `Θ = 696`. -/
theorem x2StepF_D (hpost : V2.N.post = id) (hdc : V2.N.dc + V2.N.r₀ ≤ 259) (hΘ : V2.N.Θ = 696)
    (I : Array RecursionFast.Word) :
    X2StepF I x2PD layD.L2 259 (2 * 2 ^ 4) layD.lo V2 (In2PQ V2 layD) := by
  have hL : X13.LayOK layD V2.N.Θ (2 * 2 ^ (0 + 4)) 259 sBD := by rw [hΘ]; exact X13.layOK_layEx
  have h := X13.x2StepF_x2P I layD 259 (2 * 2 ^ 4) sBD V2 hpost hdc hL
  rw [hΘ] at h
  exact h

/-- **The level-2 chain at the deployed machine step** (`chain_D` with `x2StepF_D`). -/
theorem chain_D_x2P (hok : LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 25 (1498785 - 6))
    (hdom1 : ∀ j, M1.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (hd1 : 1 ≤ M1.L.d)
    (hpost : V2.N.post = id) (hdc : V2.N.dc + V2.N.r₀ ≤ 259) (hΘ : V2.N.Θ = 696) :
    ChainPQF (ladPQD M1 V2) x2PD (MachPQ M1 V2 x2PD layD 259) :=
  chain_D M1 V2 x2PD layD 259 hok hdom1 hd1 (x2StepF_D V2 hpost hdc hΘ)

end Lvm6.Whir.PQ.Int


end

-- ===== module ProofsP18 =====
section

/-!
# CN-P18: `InnerASpec` and `InnerASpecU` for `innerD` at `N2`/`V2`

Proved: `innerASpec_V2 b : InnerASpec εIB_enn (V2 b) 22` and `innerASpecU_V2 b : InnerASpecU εIB_enn (V2 b) 22`
(and the `_le` forms at any `εmax ≥ εIB_enn` and any height `h2`). Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

Route: a doom invariant through the 12 sumcheck rounds (`RInv`, at most 2 bad challenges per round,
`round_esc_le`); `X'_{c'}(W_4) = X_{16c'}` (`XE_comp`, the subspace polynomial `S_k` with `S_k ∘ W_4 =
W_{4+k}`); `Ψ = 0 ⇒ h = Σ_j y_j cmp(P_i /ₘ D)_u` (`psi_zero`) and so `Σ_{c'} eq(r_9..12; c') h_{c'} = f̃(r)`
(`core_psi`); the `ζ` group (at most 18 bad `ζ`, `zeta_esc_le`); P1's `block_fold_defect` with the implied
`V_15` (`not_ClFD`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD

/-! ## Sumcheck algebra -/

theorem two_E2 : (2 : E2) = 0 := CharP.cast_eq_zero E2 2

theorem add_self_E2 (x : E2) : x + x = 0 := by rw [← two_mul, two_E2, zero_mul]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ m : ℕ, ∑ x ∈ range (2 * m), g x = ∑ x ∈ range m, (g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_two_mul g m, sum_range_succ, add_assoc]

theorem eqAt_cons (r : E2) (rs : List E2) (a : ℕ) :
    eqAt (r :: rs) a = (if a.testBit 0 then r else 1 + r) * eqAt rs (a / 2) := by
  unfold eqAt
  rw [List.length_cons, prod_range_succ', mul_comm]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp [Nat.testBit_succ]

/-- One fold of a table by `r` (binds bit 0). -/
def fold1 (r : E2) (t : ℕ → E2) (b : ℕ) : E2 := (1 + r) * t (2 * b) + r * t (2 * b + 1)

/-- The table folded by `r_1, …, r_k` in order. -/
def ftab : List E2 → (ℕ → E2) → ℕ → E2
  | [], t => t
  | r :: rs, t => ftab rs (fold1 r t)

theorem ftab_append (rs : List E2) (r : E2) : ∀ t, ftab (rs ++ [r]) t = fold1 r (ftab rs t) := by
  induction rs with
  | nil => intro t; rfl
  | cons r' rs ih => intro t; exact ih _

theorem ftab_eq (rs : List E2) : ∀ (t : ℕ → E2) (b : ℕ),
    ftab rs t b = ∑ a ∈ range (2 ^ rs.length), eqAt rs a * t (a + 2 ^ rs.length * b) := by
  induction rs with
  | nil => intro t b; simp [ftab, eqAt]
  | cons r rs ih =>
    intro t b
    rw [ftab, ih, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2, sum_range_two_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [eqAt_cons, eqAt_cons]
    have h0 : (2 * a).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * a + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    rw [h0, h1, show 2 * a / 2 = a by omega, show (2 * a + 1) / 2 = a by omega, fold1]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show 2 * (a + 2 ^ rs.length * b) = 2 * a + 2 * 2 ^ rs.length * b by ring,
      show 2 * a + 1 + 2 * 2 ^ rs.length * b = 2 * a + 2 * 2 ^ rs.length * b + 1 by ring]
    ring

/-- The true sum after the folds `rs`, over the remaining `12 − |rs|` variables. -/
def tsum (rs : List E2) (f w : ℕ → E2) : E2 :=
  ∑ b ∈ range (2 ^ (12 - rs.length)), ftab rs f b * ftab rs w b

/-- The round polynomial of the true sum. -/
noncomputable def qpoly (rs : List E2) (f w : ℕ → E2) : E2[X] :=
  ∑ b ∈ range (2 ^ (11 - rs.length)),
    (C (ftab rs f (2 * b)) + C (ftab rs f (2 * b) + ftab rs f (2 * b + 1)) * X) *
      (C (ftab rs w (2 * b)) + C (ftab rs w (2 * b) + ftab rs w (2 * b + 1)) * X)

theorem qpoly_eval (rs : List E2) (f w : ℕ → E2) (r : E2) (hl : rs.length < 12) :
    (qpoly rs f w).eval r = tsum (rs ++ [r]) f w := by
  rw [tsum, qpoly, eval_finsetSum, List.length_append, List.length_singleton,
    show 12 - (rs.length + 1) = 11 - rs.length by omega]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [ftab_append, ftab_append, fold1, fold1]
  simp only [eval_mul, eval_add, eval_C, eval_X]
  ring

theorem qpoly_sum (rs : List E2) (f w : ℕ → E2) (hl : rs.length < 12) :
    (qpoly rs f w).eval 0 + (qpoly rs f w).eval 1 = tsum rs f w := by
  rw [tsum, show 12 - rs.length = 11 - rs.length + 1 by omega, pow_succ, mul_comm,
    sum_range_two_mul, qpoly, eval_finsetSum, eval_finsetSum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [eval_mul, eval_add, eval_C, eval_X, mul_zero, add_zero, mul_one]
  have e : ∀ x y : E2, x + (x + y) = y := fun x y ↦ by rw [← add_assoc, add_self_E2, zero_add]
  rw [e, e]

theorem natDegree_qpoly (rs : List E2) (f w : ℕ → E2) : (qpoly rs f w).natDegree ≤ 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ ↦ (natDegree_mul_le).trans ?_
  have h : ∀ a c : E2, (C a + C c * X).natDegree ≤ 1 := fun a c ↦
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have := h (ftab rs f (2 * b)) (ftab rs f (2 * b) + ftab rs f (2 * b + 1))
  have := h (ftab rs w (2 * b)) (ftab rs w (2 * b) + ftab rs w (2 * b + 1))
  omega

/-- **A sumcheck round has at most 2 bad challenges.** -/
theorem card_round_bad (σ c0 c2 : E2) (q : E2[X]) (hq : q.natDegree ≤ 2)
    (hσ : σ ≠ q.eval 0 + q.eval 1) :
    (univ.filter fun r : E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2 = q.eval r).card ≤ 2 := by
  classical
  set p : E2[X] := C c0 + C (σ + c2) * X + C c2 * X ^ 2
  have hpe : ∀ r, p.eval r = c0 + r * (σ + c2) + r ^ 2 * c2 := fun r ↦ by
    simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
  have hne : p - q ≠ 0 := by
    intro h0
    have := sub_eq_zero.1 h0
    apply hσ
    rw [← this, hpe, hpe]
    have e := add_self_E2 c0
    have e2 := add_self_E2 c2
    linear_combination -e - e2
  have hdeg : (p - q).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hq)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))))) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc (univ.filter fun r : E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2 = q.eval r).card
      ≤ (p - q).roots.toFinset.card := by
        refine card_le_card fun r hr ↦ ?_
        rw [mem_filter] at hr
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, hpe, hr.2, sub_self]
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ 2 := hdeg

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir

/-! ## The subspace polynomials of the high nibble -/

theorem testBit_16mul_add (c a j : ℕ) (ha : a < 16) :
    (16 * c + a).testBit j = if j < 4 then a.testBit j else c.testBit (j - 4) := by
  have := Nat.testBit_two_pow_mul_add c (b := a) (i := 4) (by norm_num; omega) j
  rwa [show (2 : ℕ) ^ 4 = 16 by norm_num] at this

theorem testBit_16mul (c j : ℕ) : (16 * c).testBit j = if j < 4 then false else c.testBit (j - 4) := by
  have := testBit_16mul_add c 0 j (by norm_num)
  simpa using this

theorem point_add16 (v a : ℕ) (ha : a < 16) :
    Lvm6.Subfield32.point (16 * v + a) = Lvm6.Subfield32.point (16 * v) + Lvm6.Subfield32.point a := by
  have e : 16 * v + a = (16 * v) ^^^ a := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_16mul_add v a j ha, testBit_16mul]
    split_ifs with hj
    · simp
    · have : a.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
          calc (16 : ℕ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  rw [e, ofBits_xor]

theorem prod_range_mul' {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∀ n, ∏ x ∈ range (n * m), f x = ∏ v ∈ range n, ∏ a ∈ range m, f (m * v + a)
  | 0 => by simp
  | n + 1 => by
    rw [add_mul, one_mul, prod_range_add, prod_range_mul' f m n, prod_range_succ, mul_comm m n]

/-- `S_k(Y) = Π_{v < 2^k} (Y + W_4(x_{16v}))`: the subspace polynomial of `W_4(span(β_4..β_{4+k-1}))`. -/
noncomputable def SK (k : ℕ) : K[X] := ∏ v ∈ range (2 ^ k), (X + C (vanishingAt 4 (Lvm6.Subfield32.point (16 * v))))

theorem SK_comp (k : ℕ) : (SK k).comp (vanishing 4) = vanishing (4 + k) := by
  conv_rhs => rw [vanishing, show 2 ^ (4 + k) = 2 ^ k * 16 by rw [pow_add]; ring, prod_range_mul']
  rw [SK, Polynomial.prod_comp]
  refine prod_congr rfl fun v _ ↦ ?_
  have : ∏ a ∈ range 16, (X + C (Lvm6.Subfield32.point (16 * v + a))) =
      (vanishing 4).comp (X + C (Lvm6.Subfield32.point (16 * v))) := by
    rw [vanishing, Polynomial.prod_comp]
    refine prod_congr rfl fun a ha ↦ ?_
    rw [point_add16 v a (mem_range.1 ha)]
    simp only [add_comp, X_comp, C_comp, C_add]
    ring
  rw [this, vanishing_comp_add]
  simp only [add_comp, X_comp, C_comp]

theorem SK_monic (k : ℕ) : (SK k).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem natDegree_SK (k : ℕ) : (SK k).natDegree = 2 ^ k := by
  rw [SK, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp

/-- `W_{4+k}(β_{4+k})`. -/
noncomputable def PKc (k : ℕ) : K := vanishingAt (4 + k) (basisVec (4 + k))

theorem SK_eval_beta (k : ℕ) : (SK k).eval (vanishingAt 4 (basisVec (4 + k))) = PKc k := by
  have := congrArg (eval (basisVec (4 + k))) (SK_comp k)
  rwa [eval_comp, eval_vanishing, eval_vanishing] at this

theorem PKc_ne_zero {k : ℕ} (hk : k < 60) : PKc k ≠ 0 := vanishingAt_basisVec_ne_zero (by omega)

/-- `P_k = S_k / S_k(W_4(β_{4+k}))`, so `P_k ∘ W_4 = Ŵ_{4+k}`. -/
noncomputable def PK (k : ℕ) : K[X] := C (PKc k)⁻¹ * SK k

theorem PK_comp (k : ℕ) : (PK k).comp (vanishing 4) = normVanishing (4 + k) := by
  rw [PK, mul_comp, C_comp, SK_comp, normVanishing, PKc]

theorem natDegree_PK {k : ℕ} (hk : k < 60) : (PK k).natDegree = 2 ^ k := by
  rw [PK, natDegree_C_mul (inv_ne_zero (PKc_ne_zero hk)), natDegree_SK]

theorem PK_ne_zero {k : ℕ} (hk : k < 60) : PK k ≠ 0 := by
  intro h
  have := natDegree_PK hk
  rw [h, natDegree_zero] at this
  exact (Nat.two_pow_pos k).ne this

/-- `X'_{c'} = Π_{k ∈ bits c'} P_k` over `K`. -/
noncomputable def XK (c : ℕ) : K[X] := ∏ k ∈ range 4, if c.testBit k then PK k else 1

theorem testBit_16mul_lo (c : ℕ) {j : ℕ} (hj : j < 4) : (16 * c).testBit j = false := by
  rw [testBit_16mul, if_pos hj]

theorem testBit_16mul_hi (c j : ℕ) : (16 * c).testBit (4 + j) = c.testBit j := by
  rw [testBit_16mul, if_neg (by omega), show 4 + j - 4 = j by omega]

theorem testBit_lt16 {c : ℕ} (hc : c < 16) {j : ℕ} (hj : 4 ≤ j) : c.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))

theorem XK_comp {c : ℕ} (hc : c < 16) : (XK c).comp (vanishing 4) = novel (16 * c) := by
  rw [XK, Polynomial.prod_comp, novel, show 64 = 4 + 60 from rfl, prod_range_add]
  have h1 : ∏ x ∈ range 4, (if (16 * c).testBit x then normVanishing x else 1) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    rw [testBit_16mul_lo c (mem_range.1 hi)]; rfl
  rw [h1, one_mul, show 60 = 4 + 56 from rfl, prod_range_add]
  have h2 : ∏ x ∈ range 56, (if (16 * c).testBit (4 + (4 + x)) then normVanishing (4 + (4 + x))
      else 1) = 1 := by
    refine prod_eq_one fun i _ ↦ ?_
    rw [testBit_16mul_hi, testBit_lt16 hc (by omega)]; rfl
  rw [h2, mul_one]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [testBit_16mul_hi]
  split_ifs
  · exact PK_comp k
  · exact one_comp

theorem novel_16add (c u : ℕ) (hu : u < 16) : novel (16 * c + u) = novel u * novel (16 * c) := by
  rw [novel, novel, novel, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [testBit_16mul_add c u i hu, testBit_16mul]
  by_cases hi : i < 4
  · rw [if_pos hi, if_pos hi]; simp
  · rw [if_neg hi, if_neg hi, testBit_lt16 hu (by omega)]
    simp

theorem XK_ne_zero (c : ℕ) : XK c ≠ 0 := by
  rw [XK, prod_ne_zero_iff]
  intro k hk
  split_ifs
  · exact PK_ne_zero (by simp at hk; omega)
  · exact one_ne_zero

theorem natDegree_XK {c : ℕ} (hc : c < 16) : (XK c).natDegree = c := by
  rw [XK, natDegree_prod _ _ fun k hk ↦ by
    split_ifs
    · exact PK_ne_zero (by simp at hk; omega)
    · exact one_ne_zero]
  have : ∀ k ∈ range 4, (if c.testBit k then PK k else 1).natDegree = if c.testBit k then 2 ^ k else 0 :=
    fun k hk ↦ by
      split_ifs
      · exact natDegree_PK (by simp at hk; omega)
      · exact natDegree_one
  rw [sum_congr rfl this]
  exact Lvm6.Whir.PQ.CNPD2.sum_testBit 4 c hc

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.Subfield32.Deployed
  Lvm6.PQFields

/-! ## Over `E2`: `X'_{c'}(W_4) = X_{16c'}` and `X'_{c'}(cζ) = FORMAT's X'_{c'}(ζ)` -/

/-- `X'_{c'}` for the monic split (`X'_{c'}(c⁻¹ Y)` in FORMAT's normalisation), over `E2`. -/
noncomputable def XE (c : ℕ) : E2[X] := (XK c).map (algebraMap K E2)

/-- The subspace polynomial `S_4` with `S_4(W_4) = W_8`, over `E2`. -/
noncomputable def ZE : E2[X] := (SK 4).map (algebraMap K E2)

theorem XE_comp {c : ℕ} (hc : c < 16) : (XE c).comp (Lvm6.Subfield32.Deployed.vanF 4) = (Lvm6.Subfield32.Deployed.novelF (16 * c) : E2[X]) := by
  rw [XE, Lvm6.Subfield32.Deployed.vanF, ← Polynomial.map_comp, XK_comp hc]

theorem ZE_comp : ZE.comp (Lvm6.Subfield32.Deployed.vanF 4) = (Lvm6.Subfield32.Deployed.vanF 8 : E2[X]) := by
  rw [ZE, Lvm6.Subfield32.Deployed.vanF, Lvm6.Subfield32.Deployed.vanF, ← Polynomial.map_comp, SK_comp]

theorem natDegree_XE {c : ℕ} (hc : c < 16) : (XE c).natDegree = c := by
  rw [XE, natDegree_map, natDegree_XK hc]

theorem natDegree_ZE : ZE.natDegree = 16 := by rw [ZE, natDegree_map, natDegree_SK]; norm_num

theorem XE_ne_zero (c : ℕ) : XE c ≠ 0 := by
  rw [XE, Ne, Polynomial.map_eq_zero_iff (algebraMap K E2).injective]; exact XK_ne_zero c

theorem ZE_ne_zero : ZE ≠ 0 := by
  intro h; have := natDegree_ZE; rw [h, natDegree_zero] at this; exact absurd this (by norm_num)

/-- `c = W_4(β_4)` in `K`. -/
noncomputable def c4 : K := vanishingAt 4 (basisVec 4)

theorem c4_ne_zero : c4 ≠ 0 := vanishingAt_basisVec_ne_zero (by norm_num)

theorem cE_eq : cE = algebraMap K E2 c4 := cB_coe (le_refl 4)

/-- `W_4` as an additive map of `K`. -/
noncomputable def W4A : K →+ K where
  toFun := vanishingAt 4
  map_zero' := vanishingAt_zero 4
  map_add' := vanishingAt_add 4

theorem point_16mul {k v : ℕ} (hv : v < 2 ^ k) :
    Lvm6.Subfield32.point (16 * v) = ∑ j ∈ range k, if v.testBit j then basisVec (4 + j) else 0 := by
  rw [ofBits_eq_sum (i := 4 + k) (by rw [pow_add]; norm_num; omega), sum_range_add,
    sum_eq_zero (fun i hi ↦ by rw [testBit_16mul_lo _ (mem_range.1 hi)]; rfl), zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [testBit_16mul_hi]

theorem spanPt_eq {k v : ℕ} (hv : v < 2 ^ k) :
    spanPt k v = c4⁻¹ * vanishingAt 4 (Lvm6.Subfield32.point (16 * v)) := by
  rw [spanPt, point_16mul hv, show vanishingAt 4 (∑ j ∈ range k, if v.testBit j then basisVec (4 + j) else 0) =
    W4A (∑ j ∈ range k, if v.testBit j then basisVec (4 + j) else 0) from rfl, map_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [gam', normVanishingAt, c4]; show _ = _ * vanishingAt 4 _; ring
  · simp

theorem PK_map_eval (k : ℕ) (y : E2) : ((PK k).map (algebraMap K E2)).eval y =
    (algebraMap K E2 (PKc k))⁻¹ * ∏ v ∈ range (2 ^ k),
      (y + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))) := by
  simp [PK, SK, Polynomial.map_prod, eval_prod, map_inv₀]

theorem Pk_eq {k : ℕ} (hk : k < 4) (ζ : E2) : Pk k ζ = ((PK k).map (algebraMap K E2)).eval (cE * ζ) := by
  have ha : algebraMap K E2 c4 ≠ 0 := (_root_.map_ne_zero _).2 c4_ne_zero
  have hnum : ∏ v ∈ range (2 ^ k), (ζ + algebraMap K E2 (spanPt k v)) =
      (algebraMap K E2 c4⁻¹) ^ (2 ^ k) * ∏ v ∈ range (2 ^ k),
        (cE * ζ + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))) := by
    rw [← card_range (2 ^ k), ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv), map_mul, cE_eq, map_inv₀]
    field_simp
  have hden : ∏ v ∈ range (2 ^ k), (gam' k + spanPt k v) = c4⁻¹ ^ (2 ^ k) * PKc k := by
    rw [← SK_eval_beta, SK, eval_prod, ← card_range (2 ^ k), ← prod_const, card_range,
      ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv), gam', normVanishingAt]
    simp only [eval_add, eval_X, eval_C]
    rw [c4]; ring
  rw [PK_map_eval, Pk, hnum, hden, map_mul, map_pow]
  have hP : algebraMap K E2 (PKc k) ≠ 0 := (_root_.map_ne_zero _).2 (PKc_ne_zero (by omega))
  have hb : algebraMap K E2 c4⁻¹ ≠ 0 := (_root_.map_ne_zero _).2 (inv_ne_zero c4_ne_zero)
  field_simp

theorem XE_eval {c : ℕ} (ζ : E2) : (XE c).eval (cE * ζ) = Xp c ζ := by
  rw [XE, XK, Polynomial.map_prod, eval_prod, Xp]
  refine prod_congr rfl fun k hk ↦ ?_
  split_ifs
  · rw [Pk_eq (mem_range.1 hk)]
  · simp

/-- The response polynomial of `h` in the `X'` basis: `h'(Y) = Σ_{c'} h_{c'} X'_{c'}`. -/
noncomputable def hP (hv : List E2) : E2[X] := ∑ c ∈ range 16, C (hv.getD c 0) * XE c

theorem hP_eval (hv : List E2) (ζ : E2) : (hP hv).eval (cE * ζ) = hAt hv ζ := by
  rw [hP, eval_finsetSum, hAt]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [eval_mul, eval_C, XE_eval]

theorem natDegree_hP (hv : List E2) : (hP hv).natDegree ≤ 15 :=
  natDegree_sum_le_of_forall_le _ _ fun c hc ↦ (natDegree_C_mul_le _ _).trans
    ((natDegree_XE (mem_range.1 hc)).le.trans (by simp at hc; omega))

/-! ## The `B32` objects mapped to `E2` -/

theorem map_vanB {i : ℕ} (hi : i ≤ 32) : (vanB i).map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.vanF i : E2[X]) := by
  rw [vanB, Lvm6.Subfield32.Deployed.vanF, Lvm6.Subfield32.Whir.vanishing, Polynomial.map_prod, Polynomial.map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  have hv' : v < 2 ^ 32 := lt_of_lt_of_le (mem_range.1 hv) (Nat.pow_le_pow_right (by norm_num) hi)
  simp only [Polynomial.map_add, map_X, map_C]
  rw [show algebraMap B32 E2 (ptB v) = ((ptB v : B32) : E2) from rfl, ptB_coe hv']

theorem map_W4B : W4B.map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.vanF 4 : E2[X]) := map_vanB (by norm_num)

theorem map_WhB {i : ℕ} (hi : i ≤ 4) :
    (WhB i).map (algebraMap B32 E2) = (normVanishing i).map (algebraMap K E2) := by
  rw [WhB, normVanishing, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_vanB (by omega),
    Lvm6.Subfield32.Deployed.vanF, map_inv₀ (algebraMap B32 E2), map_inv₀ (algebraMap K E2), show algebraMap B32 E2 (cB i) = ((cB i : B32) : E2) from rfl, cB_coe hi]

theorem map_novelB {u : ℕ} (hu : u < 16) : (novelB u).map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.novelF u : E2[X]) := by
  rw [novelB, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Whir.novel, Polynomial.map_prod, Polynomial.map_prod, show 64 = 4 + 60 from rfl,
    prod_range_add]
  have h1 : ∏ x ∈ range 60, ((if u.testBit (4 + x) then normVanishing (4 + x) else 1).map
      (algebraMap K E2)) = 1 :=
    prod_eq_one fun i _ ↦ by rw [testBit_lt16 hu (by omega)]; simp
  rw [h1, mul_one]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs
  · exact map_WhB (by simp at hi; omega)
  · simp

theorem splitD_b (u : Fin 16) : ((splitD.b u : degreeLT B32 16) : B32[X]) = novelB u := by
  show ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u
  rw [basisNovel, Module.Basis.mk_apply]

/-- **The components mapped to `E2`**: `Q = Σ_u X_u · cmp(Q)_u(W_4)`. -/
theorem map_asm (Q : B32[X]) : Q.map (algebraMap B32 E2) =
    ∑ u : Fin 16, (Lvm6.Subfield32.Deployed.novelF u : E2[X]) * ((splitD.cmp Q u).map (algebraMap B32 E2)).comp (Lvm6.Subfield32.Deployed.vanF 4) := by
  conv_lhs => rw [← splitD.asm_cmp Q]
  rw [PolyMultLevels.Split.asm, Polynomial.map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Polynomial.map_mul, ← comp_eq_aeval, Polynomial.map_comp, show splitD.sg = W4B from rfl, map_W4B,
    splitD_b, map_novelB u.isLt]

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields

/-! ## `Ψ = 0` forces `h = Σ_j y_j · cmp(P_i /ₘ D)_u` -/

section Psi

variable {I W : Type} [Fintype I] [Fintype W] {μ : ℕ} (σ : PolyMultLevels.Split B32 B32 I μ)

theorem cmp_add' (p q : B32[X]) (u : I) : σ.cmp (p + q) u = σ.cmp p u + σ.cmp q u := by
  obtain ⟨l, hl⟩ := σ.cmp_eq u
  rw [hl, hl, hl, σ.lamOf_add]

theorem cmp_semi' (f : B32[X]) (p : B32[X]) (u : I) : σ.cmp (aeval σ.sg f * p) u = f * σ.cmp p u := by
  obtain ⟨l, hl⟩ := σ.cmp_eq u
  rw [hl, hl, σ.lamOf_semi]

/-- **`Ψ = 0 ⇒ h = Σ_j y_j · cmp(P_i /ₘ D)_u`** (constant weights `y`). -/
theorem psi_zero {φ : ProjQuotientTest.Vec B32 W} (hD : φ.1.Monic) (h : E2[X]) (y : W × I → E2)
    (hΨ : ProjQuotientTest.Psi σ hD h (fun j ↦ C (y j)) = 0) :
    h = ∑ j, C (y j) * (σ.cmp (φ.2 j.1 /ₘ φ.1) j.2).map (algebraMap B32 E2) := by
  classical
  obtain ⟨hΔm, -, hdvd⟩ := ProjQuotientTest.Delta_spec σ hD
  set Δ := ProjQuotientTest.Delta σ hD with hΔ
  obtain ⟨K, hK⟩ := hdvd
  have hA0 : aeval σ.sg Δ ≠ 0 := σ.aeval_ne hΔm.ne_zero
  have hK0 : K ≠ 0 := by rintro rfl; rw [mul_zero] at hK; exact hA0 hK
  set e : W × I → B32[X] := fun j ↦ σ.cmp (K * (φ.2 j.1 %ₘ φ.1)) j.2 with he
  set q : W × I → B32[X] := fun j ↦ σ.cmp (φ.2 j.1 /ₘ φ.1) j.2 with hq
  have hP : ∀ j, ProjQuotientTest.Ptil σ hD j = Δ * q j + e j := by
    intro j
    rw [ProjQuotientTest.Ptil, ← hΔ, hK, mul_assoc, mul_divByMonic_cancel_left _ hD]
    conv_lhs => rw [← modByMonic_add_div (φ.2 j.1) φ.1]
    rw [mul_add, ← mul_assoc, mul_comm K φ.1, ← hK, cmp_add', cmp_semi', add_comm]
  have hdeg : ∀ j, (e j).degree < Δ.degree := by
    intro j
    rw [degree_eq_natDegree hΔm.ne_zero]
    refine σ.cmp_deg ?_ j.2
    have h1 : (K * (φ.2 j.1 %ₘ φ.1)).degree < (aeval σ.sg Δ).degree := by
      by_cases hR : φ.2 j.1 %ₘ φ.1 = 0
      · rw [hR, mul_zero, degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hA0
      · rw [hK, degree_mul, degree_mul, add_comm φ.1.degree]
        have h2 : (φ.2 j.1 %ₘ φ.1).degree < φ.1.degree := degree_modByMonic_lt _ hD
        have h3 : K.degree ≠ ⊥ := by rwa [Ne, degree_eq_bot]
        exact WithBot.add_lt_add_left h3 h2
    rw [degree_eq_natDegree hA0, PolyMultLevels.natDegree_aeval, σ.deg, mul_comm Δ.natDegree μ] at h1
    exact h1
  set ΔE := Δ.map (algebraMap B32 E2)
  set X' := h - ∑ j, C (y j) * (q j).map (algebraMap B32 E2)
  set EE := ∑ j, C (y j) * (e j).map (algebraMap B32 E2)
  have hEq : ΔE * X' = EE := by
    have : ProjQuotientTest.Psi σ hD h (fun j ↦ C (y j)) = ΔE * X' - EE := by
      rw [ProjQuotientTest.Psi]
      simp only [hP, Polynomial.map_add, Polynomial.map_mul, mul_add, sum_add_distrib]
      simp only [X', EE, ΔE, mul_sub, mul_sum]
      rw [← hΔ]
      have : ∀ j, C (y j) * (Δ.map (algebraMap B32 E2) * (q j).map (algebraMap B32 E2)) =
          Δ.map (algebraMap B32 E2) * (C (y j) * (q j).map (algebraMap B32 E2)) := fun j ↦ by ring
      simp only [this]
      ring
    rw [this] at hΨ
    exact (sub_eq_zero.1 hΨ)
  have hΔE : ΔE.degree = Δ.degree := degree_map _ _
  have hEE : EE.degree < ΔE.degree := by
    rw [hΔE]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact hΔm.ne_zero))]
    intro j _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_map_le)) ?_
    rw [zero_add]; exact hdeg j
  by_contra hne
  have hX : X' ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 h0)
  have : ΔE.degree ≤ (ΔE * X').degree := by
    rw [degree_mul]; exact le_add_of_nonneg_right (zero_le_degree_iff.2 hX)
  rw [hEq] at this
  exact absurd hEE (not_lt.2 this)

end Psi

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields

/-! ## The `X'` basis of `E2[X]_{<16}` and the coefficient maps `κ_{c'}` (remainder mod `S_4`) -/

theorem XE_mem (c : Fin 16) : XE c ∈ degreeLT E2 16 := by
  rw [mem_degreeLT, degree_eq_natDegree (XE_ne_zero c), natDegree_XE c.isLt]; exact_mod_cast c.isLt

theorem linIndep_XE : LinearIndependent E2 fun c : Fin 16 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 16) :=
  LinearIndependent.of_comp (degreeLT E2 16).subtype
    (CNPD.linIndep_of_natDegree (fun c : Fin 16 ↦ XE c) (fun c ↦ XE_ne_zero c) (fun c ↦ natDegree_XE c.isLt))

theorem finrank_degreeLT16E : Module.finrank E2 (degreeLT E2 16) = 16 := by
  rw [(degreeLTEquiv E2 16).finrank_eq, Module.finrank_fin_fun]

theorem span_XE_eq : Submodule.span E2
    (Set.range fun c : Fin 16 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 16)) = ⊤ :=
  LinearIndependent.span_eq_top_of_card_eq_finrank (K := E2) (V := degreeLT E2 16) linIndep_XE
    (by rw [Fintype.card_fin, finrank_degreeLT16E])

theorem span_XE : ⊤ ≤ Submodule.span E2
    (Set.range fun c : Fin 16 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 16)) := span_XE_eq.ge

/-- The basis `(X'_{c'})_{c' < 16}` of `E2[X]_{<16}`. -/
noncomputable def basisXE : Module.Basis (Fin 16) E2 (degreeLT E2 16) :=
  Module.Basis.mk linIndep_XE span_XE

theorem basisXE_apply (c : Fin 16) : (basisXE c : E2[X]) = XE c := by
  rw [basisXE, Module.Basis.mk_apply]

theorem ZE_monic : ZE.Monic := (SK_monic 4).map _

theorem degree_ZE : ZE.degree = 16 := by rw [degree_eq_natDegree ZE_ne_zero, natDegree_ZE]; rfl

theorem rem_mem (p : E2[X]) : p %ₘ ZE ∈ degreeLT E2 16 := by
  rw [mem_degreeLT]
  have := degree_modByMonic_lt p ZE_monic
  rwa [degree_ZE] at this

/-- `p ↦ p mod S_4` into `E2[X]_{<16}`. -/
noncomputable def rem16 : E2[X] →ₗ[E2] degreeLT E2 16 :=
  (modByMonicHom ZE).codRestrict (degreeLT E2 16) rem_mem

/-- `κ_{c'}(p)`: the `X'_{c'}`-coordinate of `p mod S_4`. -/
noncomputable def kap (c : Fin 16) : E2[X] →ₗ[E2] E2 := basisXE.coord c ∘ₗ rem16

theorem rem_eq (p : E2[X]) : p %ₘ ZE = ∑ c : Fin 16, C (kap c p) * XE c := by
  have := congrArg Subtype.val (basisXE.sum_repr (rem16 p))
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, basisXE_apply, smul_eq_C_mul] at this
  exact this.symm

theorem kap_sum (a : Fin 16 → E2) (c : Fin 16) : kap c (∑ c' : Fin 16, C (a c') * XE c') = a c := by
  have hm : (∑ c' : Fin 16, C (a c') * XE c') ∈ degreeLT E2 16 :=
    Submodule.sum_mem _ fun c' _ ↦ by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (XE_mem c')
  have h : rem16 (∑ c' : Fin 16, C (a c') * XE c') = ∑ c', a c' • basisXE c' := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, basisXE_apply, smul_eq_C_mul]
    show _ %ₘ ZE = _
    rw [(modByMonic_eq_self_iff ZE_monic).2 (by rw [degree_ZE]; exact mem_degreeLT.1 hm)]
  simp only [kap, LinearMap.comp_apply, h, Module.Basis.coord_apply, Module.Basis.repr_sum_self]

theorem kap_hP (hv : List E2) (c : Fin 16) : kap c (hP hv) = hv.getD c 0 := by
  have : hP hv = ∑ c' : Fin 16, C (hv.getD c' 0) * XE c' := by
    rw [hP]; exact (Fin.sum_univ_eq_sum_range (fun c ↦ C (hv.getD c 0) * XE c) 16).symm
  rw [this, kap_sum]

/-! ## `g(W_4) = Σ_{c'} κ_{c'}(g) X_{16c'} + W_8·R` and the low part of `Q` -/

theorem comp_vanF4 (g : E2[X]) : g.comp (Lvm6.Subfield32.Deployed.vanF 4) =
    ∑ c : Fin 16, C (kap c g) * (Lvm6.Subfield32.Deployed.novelF (16 * c) : E2[X]) +
      Lvm6.Subfield32.Deployed.vanF 8 * (g /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4) := by
  conv_lhs => rw [← modByMonic_add_div g ZE]
  rw [add_comp, mul_comp, ZE_comp, rem_eq, Polynomial.sum_comp]
  congr 1
  refine sum_congr rfl fun c _ ↦ ?_
  rw [mul_comp, C_comp, XE_comp c.isLt]

theorem novelF_mul16 (u c : ℕ) (hu : u < 16) :
    (Lvm6.Subfield32.Deployed.novelF u : E2[X]) * Lvm6.Subfield32.Deployed.novelF (16 * c) =
      Lvm6.Subfield32.Deployed.novelF (16 * c + u) := by
  simp only [Lvm6.Subfield32.Deployed.novelF]
  rw [← Polynomial.map_mul, novel_16add c u hu]

/-- The 8 bits of `n`. -/
def bv8 (n : ℕ) : Fin 8 → Bool := fun i ↦ n.testBit i

theorem bitsToNat_bv8 {n : ℕ} (hn : n < 256) : bitsToNat (bv8 n) = n := bitsToNat_testBit (κ := 8) hn

theorem lowMsgF_novelF {n : ℕ} (hn : n < 256) :
    Lvm6.Subfield32.Deployed.lowMsgF 8 (Lvm6.Subfield32.Deployed.novelF n : E2[X]) = Pi.single (bv8 n) 1 := by
  have := Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add (F := E2) (κ := 8) (by norm_num)
    (Pi.single (bv8 n) 1) 0
  rwa [mul_zero, add_zero, Lvm6.Subfield32.Deployed.msgPolyF_single, bitsToNat_bv8 hn] at this

theorem bv8_inj {n m : ℕ} (hn : n < 256) (hm : m < 256) (h : bv8 n = bv8 m) : n = m := by
  rw [← bitsToNat_bv8 hn, ← bitsToNat_bv8 hm, h]

/-- **The low part of a component's source**: `lowMsgF_8(Q)` at `16c' + u` is `κ_{c'}(cmp(Q)_u)`. -/
theorem low_mapQ (Q : B32[X]) (u c : Fin 16) :
    Lvm6.Subfield32.Deployed.lowMsgF 8 (Q.map (algebraMap B32 E2)) (bv8 (16 * c + u)) =
      kap c ((splitD.cmp Q u).map (algebraMap B32 E2)) := by
  rw [map_asm, Finset.sum_congr rfl (fun u' _ ↦ by rw [comp_vanF4])]
  simp only [mul_add, mul_sum, sum_add_distrib, map_add, map_sum]
  have h2 : ∀ u' : Fin 16, Lvm6.Subfield32.Deployed.lowMsgF 8
      ((Lvm6.Subfield32.Deployed.novelF u' : E2[X]) * (Lvm6.Subfield32.Deployed.vanF 8 *
        (((splitD.cmp Q u').map (algebraMap B32 E2)) /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4))) = 0 :=
    fun u' ↦ by
      rw [mul_left_comm]; exact Lvm6.Subfield32.Deployed.lowMsgF_vanF_mul (by norm_num) _
  simp only [h2, sum_const_zero, add_zero]
  have h1 : ∀ u' c' : Fin 16, Lvm6.Subfield32.Deployed.lowMsgF 8
      ((Lvm6.Subfield32.Deployed.novelF u' : E2[X]) * (C (kap c' ((splitD.cmp Q u').map (algebraMap B32 E2))) *
        Lvm6.Subfield32.Deployed.novelF (16 * c'))) =
      kap c' ((splitD.cmp Q u').map (algebraMap B32 E2)) • Pi.single (bv8 (16 * c' + u')) 1 := fun u' c' ↦ by
    rw [mul_left_comm, novelF_mul16 _ _ u'.isLt, ← smul_eq_C_mul, map_smul,
      lowMsgF_novelF (by omega)]
  simp only [h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single c]
  · rw [if_pos rfl, mul_one]
  · intro c' _ hc'
    rw [if_neg, mul_zero]
    intro h
    exact hc' (Fin.ext (by have := bv8_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ c) h
  · intro u' _ hu'
    refine sum_eq_zero fun c' _ ↦ ?_
    rw [if_neg, mul_zero]
    intro h
    exact hu' (Fin.ext (by have := bv8_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ u) h

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields

/-! ## The table of a reading and the multilinear evaluation `f̃(r)` -/

theorem sum_range_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∀ n, ∑ x ∈ range (n * m), f x = ∑ v ∈ range n, ∑ a ∈ range m, f (m * v + a)
  | 0 => by simp
  | n + 1 => by
    rw [add_mul, one_mul, sum_range_add, sum_range_mul' f m n, sum_range_succ, mul_comm m n]

theorem eqAt_append (r1 r2 : List E2) {a : ℕ} (a' : ℕ) (ha : a < 2 ^ r1.length) :
    eqAt (r1 ++ r2) (2 ^ r1.length * a' + a) = eqAt r1 a * eqAt r2 a' := by
  unfold eqAt
  rw [List.length_append, prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [Nat.testBit_two_pow_mul_add a' ha i, if_pos hi', List.getD_append _ _ _ _ hi']
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [Nat.testBit_two_pow_mul_add a' ha (r1.length + i),
      if_neg (show ¬ (r1.length + i < r1.length) by omega),
      List.getD_append_right _ _ _ _ (by omega), show r1.length + i - r1.length = i by omega]

/-- The weight table `w[b] = Φ(bits b)`. -/
noncomputable def wtE (Φ : List E2 → E2) (b : ℕ) : E2 := Φ (bitsE b)

/-- The lane bits of `b`. -/
def lane4 (b : ℕ) : Fin 4 → Bool := fun i ↦ b.testBit i

/-- The table of a reading `U`: `t[b] = lowMsgF_8(U_{lane b})(bits(b / 16))`. -/
noncomputable def tabU (U : Lvm6.Whir.Tup E2 (0 + 4)) (b : ℕ) : E2 :=
  Lvm6.Subfield32.Deployed.lowMsgF 8 (U (lane4 b)) (bv8 (b / 16))

theorem testBit_lt_of {n i : ℕ} (k : ℕ) (hn : n < 2 ^ k) (hi : k ≤ i) : n.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hi))

theorem bitsE_eq (u : Fin 4 → Bool) (c : Fin 8 → Bool) :
    Lvm6.Subfield32.Deployed.bl u ++ Lvm6.Subfield32.Deployed.bl c = bitsE (16 * bitsToNat c + bitsToNat u) := by
  have hu := bitsToNat_lt u
  apply List.ext_getElem
  · simp [Lvm6.Subfield32.Deployed.bl, bitsE]
  · intro i h1 h2
    have hi : i < 12 := by simpa [bitsE] using h2
    simp only [bitsE, List.getElem_map, List.getElem_range]
    rw [testBit_16mul_add _ _ _ (by simpa using hu)]
    by_cases h4 : i < 4
    · rw [List.getElem_append_left (by simpa [Lvm6.Subfield32.Deployed.bl] using h4), if_pos h4]
      simp only [Lvm6.Subfield32.Deployed.bl, List.getElem_ofFn]
      rw [show (bitsToNat u).testBit i = u ⟨i, h4⟩ from testBit_bitsToNat u ⟨i, h4⟩]
    · rw [List.getElem_append_right (by simpa [Lvm6.Subfield32.Deployed.bl] using h4), if_neg h4]
      simp only [Lvm6.Subfield32.Deployed.bl, List.getElem_ofFn, List.length_ofFn]
      rw [show (bitsToNat c).testBit (i - 4) = c ⟨i - 4, by omega⟩ from testBit_bitsToNat c ⟨i - 4, by omega⟩]

/-- **The density as a table sum**: `W U = Σ_{b < 2^12} w[b]·t[b]` at `κ = 8`. -/
theorem denE_tab (Φ : List E2 → E2) (U : Lvm6.Whir.Tup E2 (0 + 4)) :
    Lvm6.Subfield32.Deployed.denE 8 Φ U = ∑ b ∈ range (2 ^ 12), wtE Φ b * tabU U b := by
  unfold Lvm6.Subfield32.Deployed.denE
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ 16 * bitsToNat x.2 + bitsToNat x.1) (fun b ↦ (lane4 b, bv8 (b / 16)))
    (fun x _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun x _ ↦ ?_) (fun b hb ↦ ?_) (fun x _ ↦ ?_)
  · have := bitsToNat_lt x.1; have := bitsToNat_lt x.2
    simp only [mem_range]; norm_num at *; omega
  · have hu := bitsToNat_lt x.1
    have hu' : bitsToNat x.1 < 16 := by simpa using hu
    ext i
    · simp only [lane4]
      rw [testBit_16mul_add _ _ _ hu', if_pos (by omega), testBit_bitsToNat]
    · simp only [bv8]
      rw [show (16 * bitsToNat x.2 + bitsToNat x.1) / 16 = bitsToNat x.2 by omega, testBit_bitsToNat]
  · have hb' := mem_range.1 hb
    rw [bitsToNat_bv8 (by omega), show bitsToNat (lane4 b) = b % 16 from
      (bitsToNat_testBit (κ := 4) (j := b % 16) (by omega)).symm ▸ by
        congr 1; funext i; simp only [lane4]
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]]
    omega
  · have hu := bitsToNat_lt x.1
    have hu' : bitsToNat x.1 < 16 := by simpa using hu
    simp only [wtE, tabU]
    rw [← bitsE_eq]
    have e1 : lane4 (16 * bitsToNat x.2 + bitsToNat x.1) = x.1 := by
      funext i; simp only [lane4]
      rw [testBit_16mul_add _ _ _ hu', if_pos (by omega), testBit_bitsToNat]
    have e2 : bv8 ((16 * bitsToNat x.2 + bitsToNat x.1) / 16) = x.2 := by
      funext i; simp only [bv8]
      rw [show (16 * bitsToNat x.2 + bitsToNat x.1) / 16 = bitsToNat x.2 by omega, testBit_bitsToNat]
    rw [e1, e2]

theorem bitsToNat_lane4 {l : ℕ} (hl : l < 16) : bitsToNat (lane4 l) = l := bitsToNat_testBit (κ := 4) hl

theorem laneN_eq (u : Fin 4 → Bool) : laneN u = bitsToNat u := by
  unfold laneN bitsToNat
  refine sum_congr rfl fun i _ ↦ ?_
  cases u i <;> simp

theorem lane4_16mul_add (v : ℕ) {l : ℕ} (hl : l < 16) : lane4 (16 * v + l) = lane4 l := by
  funext i; simp only [lane4]; rw [testBit_16mul_add _ _ _ hl, if_pos (by omega)]

theorem sum_lane {M : Type*} [AddCommMonoid M] (G : (Fin (0 + 4) → Bool) → M) :
    ∑ u, G u = ∑ l ∈ range 16, G (lane4 l) := by
  refine Finset.sum_nbij' (fun u ↦ bitsToNat u) lane4 (fun u _ ↦ ?_) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ ?_) (fun l hl ↦ bitsToNat_lane4 (mem_range.1 hl)) (fun u _ ↦ ?_)
  · have := bitsToNat_lt u; simp only [mem_range]; simpa using this
  · funext i; simp only [lane4]; exact testBit_bitsToNat u i
  · congr 1; funext i; simp only [lane4]; exact (testBit_bitsToNat u i).symm

/-- The fold weights `y_{(i,u)} = eq(r_1..4; ℓ_i)·b_{t_i}·eq(r_5..8; u)`. -/
noncomputable def yv (bas : Module.Basis (Fin 4) B32 E2) (rs : List E2) (j : Row64 × Fin 16) : E2 :=
  eqAt (rs.take 4) (laneN j.1.1) * bas j.1.2 * eqAt ((rs.drop 4).take 4) j.2

theorem eqAt_split (rs : List E2) (hl : rs.length = 12) {l u : ℕ} (c : ℕ) (hl' : l < 16) (hu : u < 16) :
    eqAt rs (16 * (16 * c + u) + l) =
      eqAt (rs.take 4) l * eqAt ((rs.drop 4).take 4) u * eqAt (rs.drop 8) c := by
  have h4 : (rs.take 4).length = 4 := by rw [List.length_take]; omega
  have h4' : ((rs.drop 4).take 4).length = 4 := by rw [List.length_take, List.length_drop]; omega
  conv_lhs => rw [← List.take_append_drop 4 rs]
  rw [show (16 : ℕ) = 2 ^ (rs.take 4).length by rw [h4]; norm_num]
  rw [eqAt_append _ _ _ (by rw [h4]; omega)]
  conv_lhs => rw [← List.take_append_drop 4 (rs.drop 4)]
  rw [show 2 ^ (rs.take 4).length = 2 ^ ((rs.drop 4).take 4).length by rw [h4, h4'],
    eqAt_append _ _ _ (by rw [h4']; omega), List.drop_drop, mul_assoc]

/-- **`f̃(r)` of a lifted reading**, regrouped by the high nibble `c'`. -/
theorem ftil_eq (bas : Module.Basis (Fin 4) B32 E2) (Q : Row64 → B32[X]) (rs : List E2) (hl : rs.length = 12) :
    ∑ b ∈ range (2 ^ 12), eqAt rs b * tabU (liftT bas Q) b =
      ∑ c ∈ range 16, eqAt (rs.drop 8) c * ∑ j : Row64 × Fin 16, yv bas rs j *
        Lvm6.Subfield32.Deployed.lowMsgF 8 ((Q j.1).map (algebraMap B32 E2)) (bv8 (16 * c + j.2)) := by
  rw [show 2 ^ 12 = (16 * 16) * 16 by norm_num, sum_range_mul' _ 16 (16 * 16)]
  rw [sum_range_mul' _ 16 16]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_lane]
  simp only [mul_sum]
  conv_rhs => enter [2, l]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun u ↦ ∑ l ∈ range 16, eqAt rs (16 * (16 * c + u) + l) *
    tabU (liftT bas Q) (16 * (16 * c + u) + l)) 16]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun l hl' ↦ ?_
  have hl'' := mem_range.1 hl'
  rw [eqAt_split rs hl c hl'' u.isLt, tabU, lane4_16mul_add _ hl'',
    show (16 * (16 * c + u) + l) / 16 = 16 * c + u by omega, liftT]
  simp only [map_sum, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul, yv, laneN_eq, bitsToNat_lane4 hl'']
  ring

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18

/-! ## The core: `Ψ = 0` forces the response to match `f̃(r)` -/

/-- **`Ψ = 0 ⇒ Σ_{c'} eq(r_9..12; c') h_{c'} = f̃(r)`**, for the lifted reading of a monic `φ`. -/
theorem core_psi (bas : Module.Basis (Fin 4) B32 E2) (φ : Vec B32 Row64) (hD : φ.1.Monic) (hv : List E2)
    (rs : List E2) (hl : rs.length = 12)
    (hΨ : Psi splitD hD (hP hv) (fun j ↦ C (yv bas rs j)) = 0) :
    ∑ c ∈ range 16, eqAt (rs.drop 8) c * hv.getD c 0 =
      ∑ b ∈ range (2 ^ 12), eqAt rs b * tabU (liftT bas fun i ↦ φ.2 i /ₘ φ.1) b := by
  rw [ftil_eq bas _ rs hl]
  have hh := psi_zero splitD hD (hP hv) (yv bas rs) hΨ
  refine sum_congr rfl fun c hc ↦ ?_
  have hc' := mem_range.1 hc
  have key := kap_hP hv ⟨c, hc'⟩
  rw [hh, map_sum] at key
  have key2 : hv.getD c 0 = ∑ j : Row64 × Fin 16, yv bas rs j *
      Lvm6.Subfield32.Deployed.lowMsgF 8 (((fun i ↦ φ.2 i /ₘ φ.1) j.1).map (algebraMap B32 E2))
        (bv8 (16 * c + j.2)) := by
    rw [← key]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul, low_mapQ _ j.2 ⟨c, hc'⟩]
  rw [key2]

theorem gPre_spec {z t : E2} (hz : z.im ≠ 0) : aeval z (gPre z t) = t := by
  have h := mem_range_aeval (e := t) hz
  unfold gPre
  rw [dif_pos h]
  exact h.choose_spec

theorem eqAt_15 (rs : List E2) (hl : rs.length = 12) : eqAt ((rs.drop 4).take 4) 15 = r58 rs := by
  have h4 : ((rs.drop 4).take 4).length = 4 := by rw [List.length_take, List.length_drop]; omega
  have hb : ∀ i ∈ range 4, Nat.testBit 15 i = true := by decide
  rw [eqAt, h4, prod_congr rfl (fun i hi ↦ by rw [if_pos (hb i hi)])]
  simp only [prod_range_succ, prod_range_zero, one_mul, r58]
  simp [List.getD_eq_getElem?_getD]

/-- `Σ_{u < 16} eq(r_5..8; u) V'_u = h(ζ)` with `V'_15` implied. -/
theorem sum_V' (rs h V : List E2) (ζ : E2) (hl : rs.length = 12) (hV : V.length = 15) (hr : r58 rs ≠ 0) :
    ∑ u : Fin 16, eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0 = hAt h ζ := by
  rw [Fin.sum_univ_eq_sum_range (fun u ↦ eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0) 16,
    sum_range_succ, eqAt_15 rs hl, List.getD_append_right _ _ _ _ (by omega), hV]
  have e : ∀ u ∈ range 15, eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0 =
      eqAt ((rs.drop 4).take 4) u * V.getD u 0 := fun u hu ↦ by
    rw [List.getD_append _ _ _ _ (by rw [hV]; exact mem_range.1 hu)]
  rw [sum_congr rfl e, Nat.sub_self, v15]
  simp only [List.getD_cons_zero]
  rw [mul_div_cancel₀ _ hr, ← add_assoc, add_right_comm, add_self_E2, zero_add]

/-- **The block fold's doom** for the deployed final claim: a good `ζ` (not a root of `Ψ` at `cζ`) and the
implied `V_15` make `∂'φ ≠ 0`, so the lift of `φ` does not satisfy the final claim. -/
theorem not_ClFD (bas : Module.Basis (Fin 4) B32 E2) (φ : Vec B32 Row64) (hD : φ.1.Monic)
    (rs h V : List E2) (ζ : E2) (hl : rs.length = 12) (hV : V.length = 15) (hr : r58 rs ≠ 0) (hζ : ζ.im ≠ 0)
    (hΨ : (Psi splitD hD (hP h) (fun j ↦ C (yv bas rs j))).eval (cE * ζ) ≠ 0) :
    ¬ ClFD bas ⟨rs, h, ζ, V ++ [v15 rs h V ζ]⟩ (liftV bas φ).1 (liftV bas φ).2 := by
  rintro ⟨χ, hχ, hd⟩
  have hχφ : χ = φ := liftV_injective bas hχ
  subst hχφ
  set o : OutD := ⟨rs, h, ζ, V ++ [v15 rs h V ζ]⟩ with ho
  have hz : (zeta' o).im ≠ 0 := zeta'_im (o := o) hζ
  have hF : Folding splitD (zeta' o) (fun j ↦ C (yv bas rs j)) (PhiD o) (MuD bas o) :=
    folding_product (σ := splitD) (f := fun i ↦ gPre (zeta' o) (y1 bas o i)) (y'' := y2 o) fun i u ↦ by
      rw [eval_C, gPre_spec hz]; rfl
  refine bf_defect_ne (σ := splitD) hF hD (h := hP h) hΨ
    (g := ∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) * aeval W4B (gPre (zeta' o) (o.V.getD u 0)))
    ?_ hd
  have hasm : (∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) *
      aeval W4B (gPre (zeta' o) (o.V.getD u 0))) = splitD.asm fun u ↦ gPre (zeta' o) (o.V.getD u 0) := rfl
  rw [hasm, PhiD]
  simp only [splitD.cmp_asm, gPre_spec hz]
  rw [show zeta' o = cE * ζ from rfl, hP_eval]
  exact sum_V' rs h V ζ hl hV hr

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal

/-! ## The doom invariants of `innerD` -/

/-- The parameters of one run of the inner protocol. -/
structure Ctx where
  bas : Module.Basis (Fin 4) B32 E2
  w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)
  σ : E2
  s : Fin (159 + 1) → E2
  v : List E2

variable (X : Ctx)

/-- The reading of a `B32` vector, lifted: `U = liftT b (P_i /ₘ D)`. -/
noncomputable def Ctx.U (φ : Vec B32 Row64) : Lvm6.Whir.Tup E2 (0 + 4) := liftT X.bas fun i ↦ φ.2 i /ₘ φ.1

/-- `φ` is the named vector of the commitments `cs` and its reading violates the claim. -/
def Ctx.Bad (cs : List (ℕ × ℕ × Word)) (φ : Vec B32 Row64) : Prop :=
  φ.1.Monic ∧ nrm 255 φ ≤ 3 ∧ (N2 X.bas).nm ((V2 X.bas).word cs) X.s X.v = some (liftV X.bas φ) ∧
    X.w.1 = 8 ∧ Lvm6.Subfield32.Deployed.denE 8 X.w.2 (X.U φ) ≠ X.σ

open Classical in
/-- The doomed named vector, if any (unique by `liftV_injective`). -/
noncomputable def Ctx.nphi (cs : List (ℕ × ℕ × Word)) : Option (Vec B32 Row64) :=
  if h : ∃ φ, X.Bad cs φ then some h.choose else none

variable {X}

theorem Ctx.nphi_bad {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 Row64} (h : X.nphi cs = some φ) : X.Bad cs φ := by
  unfold Ctx.nphi at h
  split_ifs at h with hb
  · cases h; exact hb.choose_spec

theorem Ctx.nphi_of_bad {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 Row64} (h : X.Bad cs φ) : X.nphi cs = some φ := by
  have hb : ∃ φ, X.Bad cs φ := ⟨φ, h⟩
  unfold Ctx.nphi
  rw [dif_pos hb]
  congr 1
  have h1 := hb.choose_spec.2.2.1
  rw [h.2.2.1, Option.some.injEq] at h1
  exact liftV_injective X.bas h1.symm

theorem Ctx.nphi_monic {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 Row64} (h : X.nphi cs = some φ) : φ.1.Monic :=
  (X.nphi_bad h).1

variable (X)

/-- The table of the doomed vector's reading. -/
noncomputable def Ctx.tab (φ : Vec B32 Row64) : ℕ → E2 := tabU (X.U φ)

/-- The weight table. -/
noncomputable def Ctx.wt : ℕ → E2 := wtE X.w.2

/-- **The sumcheck doom**: the claim `σ_k` is not the true sum after `r_1..r_k`. -/
def RInv (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ ∀ φ, X.nphi cs = some φ → st.1 ≠ tsum st.2 (X.tab φ) X.wt

/-- The round's new claim. -/
def newS (m : List E2) (st : E2 × List E2) (r : E2) : E2 := m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0

/-- The good round challenges. -/
def GoodR (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (m : List E2) (u : Fin (0 + 1) → E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ ∀ φ, X.nphi cs = some φ → newS m st (u 0) ≠ tsum (st.2 ++ [u 0]) (X.tab φ) X.wt

theorem fin1_ext {u u' : Fin (0 + 1) → E2} (h : u 0 = u' 0) : u = u' := by
  funext i; rw [show i = 0 from Fin.ext (by omega)]; exact h

open Classical in
theorem round_esc (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (m : List E2) (hl : st.2.length < 12)
    (cs : List (ℕ × ℕ × Word)) (hI : RInv X J st cs) :
    grpTE E2 (2 ^ 62) 0 (fun u ↦ ¬ GoodR X J st m u cs) ≤ thrP (2 ^ 62) * ((2 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpTE_eq, show (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1) = Fintype.card E2 from pow_one _]
  gcongr
  obtain ⟨hJ, hR⟩ := hI
  rcases hφ : X.nphi cs with _ | φ
  · have : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodR X J st m u cs) = ∅ := by
      refine filter_false_of_mem fun u _ ↦ ?_
      exact not_not.2 ⟨hJ, fun φ h ↦ by rw [hφ] at h; cases h⟩
    rw [this, card_empty]; norm_num
  · set q := qpoly st.2 (X.tab φ) X.wt
    have hσ : st.1 ≠ q.eval 0 + q.eval 1 := by rw [qpoly_sum _ _ _ hl]; exact hR φ hφ
    have hb := card_round_bad st.1 (m.getD 0 0) (m.getD 1 0) q (natDegree_qpoly _ _ _) hσ
    have hle : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodR X J st m u cs).card ≤
        (univ.filter fun r : E2 ↦ m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0 = q.eval r).card := by
      refine card_le_card_of_injOn (fun u ↦ u 0) (fun u hu ↦ ?_) (fun u _ u' _ h ↦ fin1_ext h)
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, GoodR, not_and, not_forall,
        not_not] at hu ⊢
      obtain ⟨φ', hφ', he⟩ := hu hJ
      rw [hφ, Option.some.injEq] at hφ'
      subst hφ'
      rw [qpoly_eval _ _ _ _ hl]
      exact he
    exact_mod_cast hle.trans hb

/-! ## The leaves -/

/-- Reads keep an invariant of the commitments. -/
noncomputable def readsA (Inv : List (ℕ × ℕ × Word) → Prop) (k : ℕ) :
    ASpecFam (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εIB_enn :=
  ASpecFam.ofNoQuery (noQuery_readFs_chalE2 k) (reach_noGrind_zero (noGrind_readFs_chalE2 k))
    ((readFsSpec chalE2 (Inv := Inv) (T := 0) bot_le bot_le k).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by split_ifs <;> simp) le_rfl)

/-- Reads keep an invariant of the commitments, and return `k` values. -/
noncomputable def readsL (Inv : List (ℕ × ℕ × Word) → Prop) : (k : ℕ) →
    ASpecFam (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun xs h ↦ Inv (commits h) ∧ xs.length = k) εIB_enn
  | 0 => (ASpecFam.ret (Post := fun (xs : List E2) h ↦ Inv (commits h) ∧ xs.length = 0) []).mono
      (fun _ hp ↦ ⟨hp, rfl⟩) (fun _ _ h ↦ h) le_rfl
  | k + 1 => (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
      (readFSpec chalE2 (Inv := Inv) (T := 0) bot_le)).bind' fun x ↦
      (readsL Inv k).bind' fun xs ↦
        (ASpecFam.ret (Post := fun (ys : List E2) h ↦ Inv (commits h) ∧ ys.length = k + 1) (x :: xs)).mono
          (fun _ hp ↦ ⟨hp.1, by simp [hp.2]⟩) (fun _ _ h ↦ h) le_rfl

/-- A threshold group at escape `e ≤ εIB`. -/
noncomputable def grpA (T : ℕ) (hT : T ≤ 2 ^ 64) (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (0 + 1) → E2) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞) (he : e ≤ εIB_enn)
    (hesc : ∀ cs, Inv cs → grpTE E2 T 0 (fun u ↦ ¬ Good u cs) ≤ e) :
    ASpecFam (chalE2T.grpT T 0) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) εIB_enn :=
  (ASpecFam.ofNoQuery (noQuery_grp6T T 0) (reach_noGrind_zero (noGrind_grp6T T 0))
    (chalE2T.grpSpecT T 0 hT Inv Good e (lt_of_le_of_lt he εIB_lt_one) hesc)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) he

/-! ## The rounds -/

noncomputable def roundA (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hl : st.2.length < 12) :
    ASpecFam (roundD st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = st.2.length + 1) εIB_enn := by
  unfold roundD
  refine (readsA (RInv X J st) 2).bind' fun m ↦ ?_
  refine (grpA (2 ^ 62) (by norm_num) (RInv X J st) (GoodR X J st m) _ round_esc_le
    (round_esc X J st m hl)).bind' fun rv ↦ ?_
  exact (ASpecFam.ret (Post := fun (st' : E2 × List E2) h ↦ RInv X J st' (commits h) ∧
      st'.2.length = st.2.length + 1) _).mono
    (fun _ hp ↦ ⟨⟨hp.1, fun φ hφ ↦ hp.2 φ hφ⟩, by simp⟩) (fun _ _ h ↦ h) le_rfl

noncomputable def roundsA (J : List (ℕ × ℕ × Word) → Prop) : (k : ℕ) → (st : E2 × List E2) →
    st.2.length + k = 12 →
    ASpecFam (roundsD k st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = 12) εIB_enn
  | 0, st, hl => (ASpecFam.ret (Post := fun (st' : E2 × List E2) h ↦ RInv X J st' (commits h) ∧
      st'.2.length = 12) st).mono (fun _ hp ↦ ⟨hp, by omega⟩) (fun _ _ h ↦ h) le_rfl
  | k + 1, st, hl => (roundA X J st (by omega)).bind' fun st' ↦
      if hst : st'.2.length = st.2.length + 1 then
        (roundsA J k st' (by omega)).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ (hst hp.2).elim) (fun _ _ h ↦ h) le_rfl

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal

variable (X : Ctx)

theorem tsum_nil (f w : ℕ → E2) : tsum [] f w = ∑ b ∈ range (2 ^ 12), f b * w b := rfl

theorem tsum_full (rs : List E2) (hl : rs.length = 12) (f w : ℕ → E2) :
    tsum rs f w = (∑ b ∈ range (2 ^ 12), eqAt rs b * f b) * (∑ b ∈ range (2 ^ 12), eqAt rs b * w b) := by
  rw [tsum, hl, Nat.sub_self, pow_zero, sum_range_one, ftab_eq, ftab_eq, hl]
  simp

/-- After the response `h`: `Ψ ≠ 0` for the doomed vector. -/
def Inv2 (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (cs : List (ℕ × ℕ × Word)) :
    Prop :=
  J cs ∧ st.2.length = 12 ∧ ∀ φ (hφ : X.nphi cs = some φ),
    Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv X.bas st.2 j)) ≠ 0

/-- The good block-fold challenges. -/
def GoodZ (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (u : Fin (0 + 1) → E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 12 ∧ ∀ φ (hφ : X.nphi cs = some φ), (u 0).im ≠ 0 →
    (Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv X.bas st.2 j))).eval (cE * u 0) ≠ 0

/-- After `ζ` is accepted. -/
def Inv3 (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (ζ : E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 12 ∧ ζ.im ≠ 0 ∧ ∀ φ (hφ : X.nphi cs = some φ),
    (Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv X.bas st.2 j))).eval (cE * ζ) ≠ 0

/-- **The core post**: no doomed named fraction meets the final claim, and the output is admissible. -/
def CorePost (J : List (ℕ × ℕ × Word) → Prop) (o : OutD) (h₀ : List Ev) : Prop :=
  J (commits h₀) ∧ admD o ∧ ∀ D P, (N2 X.bas).nm ((V2 X.bas).word (commits h₀)) X.s X.v = some (D, P) →
    X.w.1 = 8 → Lvm6.Subfield32.Deployed.WtE.den X.w ((N2 X.bas).rd D P) ≠ X.σ → ¬ ClFD X.bas o D P

theorem check_step (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2)
    (cs : List (ℕ × ℕ × Word)) (hI : RInv X J st cs ∧ st.2.length = 12)
    (hc : st.1 = wTil X.w.2 st.2 * ∑ c ∈ range 16, eqAt (st.2.drop 8) c * hv.getD c 0) : Inv2 X J st hv cs := by
  obtain ⟨⟨hJ, hR⟩, hl⟩ := hI
  refine ⟨hJ, hl, fun φ hφ hΨ ↦ hR φ hφ ?_⟩
  rw [tsum_full _ hl, hc, core_psi X.bas φ _ hv st.2 hl hΨ, mul_comm]
  rfl

open Classical in
theorem zeta_esc (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2)
    (cs : List (ℕ × ℕ × Word)) (hI : Inv2 X J st hv cs) :
    grpTE E2 (2 ^ 59) 0 (fun u ↦ ¬ GoodZ X J st hv u cs) ≤
      thrP (2 ^ 59) * ((18 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpTE_eq, show (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1) = Fintype.card E2 from pow_one _]
  gcongr
  obtain ⟨hJ, hl, hΨ⟩ := hI
  rcases hφ : X.nphi cs with _ | φ
  · have : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodZ X J st hv u cs) = ∅ := by
      refine filter_false_of_mem fun u _ ↦ ?_
      exact not_not.2 ⟨hJ, hl, fun φ h ↦ by rw [hφ] at h; cases h⟩
    rw [this, card_empty]; norm_num
  · have hm := Ctx.nphi_monic hφ
    have hn := (X.nphi_bad hφ).2.1
    have hle : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodZ X J st hv u cs).card ≤
        (bfBad splitD hm (hP hv) (fun j ↦ C (yv X.bas st.2 j))).card := by
      refine card_le_card_of_injOn (fun u ↦ cE * u 0) (fun u hu ↦ ?_)
        (fun u _ u' _ h ↦ fin1_ext (mul_left_cancel₀ cE_ne_zero h))
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, GoodZ, not_and, not_forall,
        not_not] at hu
      obtain ⟨φ', hφ', hζ, he⟩ := hu hJ hl
      rw [hφ, Option.some.injEq] at hφ'
      subst hφ'
      simp only [bfBad, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨zeta'_im (o := ⟨[], [], u 0, []⟩) hζ, he⟩
    have hb := card_bfBad_le (d := 255) (r₀ := 3) (e := 0) splitD hm hn (h := hP hv)
      (y := fun j ↦ C (yv X.bas st.2 j)) (fun j ↦ by simp) (hΨ φ hφ)
    have h15 := natDegree_hP hv
    have : 3 + max (hP hv).natDegree (0 + 255 / 16) ≤ 18 := by
      rw [show 0 + 255 / 16 = 15 by norm_num, max_eq_right h15]
    exact_mod_cast hle.trans (hb.trans this)

theorem final_step (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (ζ : E2) (V : List E2)
    (h₀ : List Ev) (h3 : Inv3 X J st hv ζ (commits h₀)) (hV : V.length = 15) (hr : r58 st.2 ≠ 0) :
    CorePost X J ⟨st.2, hv, ζ, V ++ [v15 st.2 hv V ζ]⟩ h₀ := by
  obtain ⟨hJ, hl, hζ, hΨ⟩ := h3
  refine ⟨hJ, hζ, fun D P hnm hw hden ↦ ?_⟩
  obtain ⟨φs, φ, hG, rfl, hn, hlift⟩ := nmD_some X.bas hnm
  have hm : φ.1.Monic := (hG.1 φ rfl).1.1
  have hD' : D = (liftV X.bas φ).1 := by rw [hlift]
  have hP' : P = (liftV X.bas φ).2 := by rw [hlift]
  subst hD' hP'
  have hbad : X.Bad (commits h₀) φ := by
    refine ⟨hm, hn, hnm, hw, ?_⟩
    have e : Lvm6.Subfield32.Deployed.WtE.den X.w ((N2 X.bas).rd (liftV X.bas φ).1 (liftV X.bas φ).2) =
        Lvm6.Subfield32.Deployed.denE 8 X.w.2 (X.U φ) := by
      rw [rd_liftV X.bas φ hm hn]
      show Lvm6.Subfield32.Deployed.denE X.w.1 X.w.2 _ = _
      rw [hw]; rfl
    rw [← e]; exact hden
  have hφ := Ctx.nphi_of_bad hbad
  exact not_ClFD X.bas φ hm st.2 hv V ζ hl hV hr hζ (hΨ φ hφ)

/-- **The inner protocol's doom spec**: from the sumcheck doom at `(σ, [])`, every return is `CorePost`. -/
noncomputable def innerCore (J : List (ℕ × ℕ × Word) → Prop) :
    ASpecFam (innerD X.w X.σ X.s X.v) (fun h ↦ RInv X J (X.σ, []) (commits h)) (CorePost X J) εIB_enn := by
  unfold innerD
  refine (roundsA X J 12 (X.σ, []) rfl).bind' fun st ↦ ?_
  refine (readsA (fun cs ↦ RInv X J st cs ∧ st.2.length = 12) 16).bind' fun hv ↦ ?_
  refine (ASpecFam.require (Post := fun _ h ↦ Inv2 X J st hv (commits h))
    fun h₀ hp hc ↦ check_step X J st hv _ hp hc).bind' fun _ ↦ ?_
  refine (grpA (2 ^ 59) (by norm_num) (Inv2 X J st hv) (GoodZ X J st hv) _ zeta_esc_le
    (zeta_esc X J st hv)).bind' fun zv ↦ ?_
  refine (ASpecFam.require (Post := fun _ h ↦ Inv3 X J st hv (gv (k := 1) zv 0) (commits h))
    fun h₀ hp hc ↦ ⟨hp.1, hp.2.1, hc, fun φ hφ ↦ hp.2.2 φ hφ hc⟩).bind' fun _ ↦ ?_
  refine (readsL (Inv3 X J st hv (gv (k := 1) zv 0)) 15).bind' fun V ↦ ?_
  refine (ASpecFam.require (Post := fun _ h ↦ Inv3 X J st hv (gv (k := 1) zv 0) (commits h) ∧ V.length = 15 ∧
    r58 st.2 ≠ 0) fun h₀ hp hc ↦ ⟨hp.1, hp.2, hc⟩).bind' fun _ ↦ ?_
  exact (ASpecFam.ret (Post := CorePost X J) _).mono
    (fun h₀ hp ↦ final_step X J st hv _ V h₀ hp.1 hp.2.1 hp.2.2) (fun _ _ h ↦ h) le_rfl

theorem start_inv (J : List (ℕ × ℕ × Word) → Prop) (cs : List (ℕ × ℕ × Word)) (hJ : J cs) :
    RInv X J (X.σ, []) cs := by
  refine ⟨hJ, fun φ hφ ↦ ?_⟩
  have hb := X.nphi_bad hφ
  intro he
  apply hb.2.2.2.2
  rw [denE_tab]
  simp only at he
  rw [he, tsum_nil]
  exact sum_congr rfl fun b _ ↦ mul_comm _ _

end Lvm6.Whir.PQ.CNP18

set_option autoImplicit false

namespace Lvm6.Whir.PQ.CNP18

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal

/-- **P18, `InnerASpec` at `V2`** (any `εmax ≥ εIB`, any commitment height `h2`). -/
theorem innerASpec_V2_le (b : Module.Basis (Fin 4) B32 E2) {εmax : ℝ≥0∞} (hε : εIB_enn ≤ εmax) (h2 : ℕ) :
    InnerASpec εmax (V2 b) h2 := by
  intro w σ s v hw
  let X : Ctx := ⟨b, w, σ, s, v⟩
  let J : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = (V2 b).i + 1 ∧
    (∃ wd0 Wc, cs[(V2 b).i]? = some (h2, wd0, Wc)) ∧ SmpGood (V2 b).N ((V2 b).word cs) s ∧
    PinViol (V2 b).N ((V2 b).word cs) s v (Lvm6.Subfield32.Deployed.WtE.den w) σ
  exact ⟨(innerCore X J).mono (fun h hp ↦ start_inv X J (commits h) hp)
    (fun o h hp ↦ ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.2.1,
      fun D P hnm ↦ hp.2.2 D P hnm hw.1 (hp.1.2.2.2 D P hnm)⟩) hε⟩

/-- **P18, `InnerASpecU` at `V2`** (any `εmax ≥ εIB`, any commitment height `h2`). -/
theorem innerASpecU_V2_le (b : Module.Basis (Fin 4) B32 E2) {εmax : ℝ≥0∞} (hε : εIB_enn ≤ εmax) (h2 : ℕ) :
    InnerASpecU εmax (V2 b) h2 := by
  intro w σ s v Nl
  let X : Ctx := ⟨b, w, σ, s, v⟩
  let J : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = (V2 b).i + 1 ∧
    (∃ wd0 Wc, cs[(V2 b).i]? = some (h2, wd0, Wc))
  exact ⟨((innerCore X J).frameAll (fun h ↦ Nl ≤ h.length)
    (fun h l hh ↦ le_trans hh (by simp))).mono
    (fun h hp ↦ ⟨start_inv X J (commits h) ⟨hp.1, hp.2.1⟩, hp.2.2.ge⟩)
    (fun o h hp ↦ ⟨hp.1.1.1, hp.1.1.2, hp.2, hp.1.2.1, fun hw D P hnm hcl ↦ by
      by_contra hne
      exact hp.1.2.2 D P hnm hw.1 hne hcl⟩) hε⟩

/-- **P18 (deployed)**: `InnerASpec εIB (V2 b) 22`. -/
theorem innerASpec_V2 (b : Module.Basis (Fin 4) B32 E2) : InnerASpec εIB_enn (V2 b) 22 :=
  innerASpec_V2_le b le_rfl 22

/-- **P18 (deployed)**: `InnerASpecU εIB (V2 b) 22`. -/
theorem innerASpecU_V2 (b : Module.Basis (Fin 4) B32 E2) : InnerASpecU εIB_enn (V2 b) 22 :=
  innerASpecU_V2_le b le_rfl 22

end Lvm6.Whir.PQ.CNP18


end

