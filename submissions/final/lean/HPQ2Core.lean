-- Modified by the submitting authors to specialize the projected-quotient bounds and solver for the wider terminal.
import HPQ2P1
import Subfield32Code
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Subfield32GlueXBInd
import CombinedBudget
import Subfield32Inverse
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
    cost (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) 0 ≤ 245000000000000 ∧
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
    OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (1500066 - 6) (commits h) (h.drop N₀)

/-- **The deployed ladder's level 0 is the leader's**: index, domain, degree, word and admitted weights. -/
def SameTop (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : Prop :=
  lad.i = ladB.i ∧ lad.dom = ladB.dom ∧ lad.d = ladB.d ∧ lad.word = ladB.word ∧ lad.WOK = ladB.WOK

/-- **The doom composition at the top** (statement; `openASpecDB`'s proof, `openASpecLS` + `hholdDB`, with
`ladPQP`): the ladder's doom spec and hypotheses at `(23, 1500066 − 6)` and the leader's level 0 give the doom
seam for `whirPQ`. -/
def ComposeDoom (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : Prop :=
  LadASpecPQ εIB_enn lad 25 (1500066 - 6) → LadOKPQ εIB_enn lad 25 (1500066 - 6) → SameTop lad →
    SeamDoom (whirPQ lad)

/-- **The good-history composition at the top** (statement; `openGoodA_B`'s proof with `ladPQP`). -/
def ComposeGood (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) : Prop :=
  LadASpecUPQ εIB_enn lad 25 (1500066 - 6) → LadOKPQ εIB_enn lad 25 (1500066 - 6) → SameTop lad →
    SeamGood (whirPQ lad) (GWPQ lad)

/-- **The chain seam** (statement; `chainDB` for `OpenSemPQ`, machine facts `Mach` (N5's `MachB`), and the PQ
descent's state): the extractor reaches a level-0 tuple of the leader's ball meeting the claim, laid out by
level 0, `Inv` kept, output untouched. -/
def ChainPQ (lad : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) (x2 : XIR)
    (Mach : Array RecursionFast.Word → (ℕ → LevelX) → ℕ → ℕ → St → List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → List Ev → Prop) : Prop :=
  ∀ (I : Array RecursionFast.Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6), cl.Multiaffine 22 →
    ∀ cs l, OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (1500066 - 6) cs l → Mach I Lv n₀ b s₀ cs l →
      ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 16 - 1 + 6) U ∧
        1500066 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card ∧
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
def MachPQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR)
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
structure FrontHeapPQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks)
    (lay : X2Lay) (F : Lvm6.X.FrontA) (s₀ : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2))
    (o0 : TailOut2 E2 Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.t (2 ^ 25))
    (rs1 : List (Rnd E2)) (o1 : TailOutPQ E2 ks M1.L.t (2 ^ 22)) (l2 : List Ev) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
    (∀ p < 2 ^ 25, c.2.2 p = List.replicate 21 0 ++ row p) ∧
    Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
    ∀ p < 2 ^ 25, ∀ t < 43, rdK s₀.M (Lvm6.XGB.wB6 0 + 43 * p + t) = (row p).getD t 0
  w1 : HoldsW s₀.M (Lvm6.XGB.wB6 1) 22 (0 + 4) (M1.word (cs.take (M1.i + 1)))
  ch0 : Lvm6.XGB.ChOK s₀.M (F.ch 0) 6 rs0
  ch1 : Lvm6.XGB.ChOK s₀.M (F.ch 1) 4 rs1
  hi0 : SclOK s₀.M (F.hi 0) 6 o0.hi
  hi1 : SclOK s₀.M (F.hi 1) 4 o1.hi
  sys : SysOKPQ V2 lay s₀ cs o1.s o1.v l2

/-- **`mach_ofPQ`** (statement; `mach_ofB` for the PQ descent, levels `LvB F`): the front heap gives the machine
facts, with `x2`'s output laid out as the leader's level 2 (`LvB F 2`, degree `2^8 − 1 + 4`) and written above
`bDep`. -/
def MachOfPQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR)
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
    ∀ cs l, OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (1500066 - 6) cs l → Mach I Lv n₀ b s₀ cs l →
      ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 16 - 1 + 6) U ∧
        1500066 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U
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
def ChainComposePQ {n' ℓ' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2 : XIR)
    (lay : X2Lay) (d2 : ℕ) : Prop :=
  LadOKPQ εIB_enn (LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2) : LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) (0 + 6)) 23 (1500066 - 6) →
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
`x < 1024`, by the doubling recursion, then the row), and `buildIR_sem'`: what it computes.

`buildIR_sem'` is `BuildStmt.lean`'s `buildIR_sem` plus one hypothesis `hRr`: the input cells
(`Dk`'s coefficients, `X`, `Y`) are heap cells (`regs ≤ x`). Without it the inputs may sit in the
registers the program writes (`4 … 11`, `100 … 139`), and the statement fails for this program.

Registers written: `4 … 11` (the compiler's `cTmp` and the field routines' scratch), `100 … 126`.
Heap written: the rows `[a2B, a2B + N2·Θ)` and the table `[tabB, tabB + 1024)`. -/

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

/-- The table `tab[x] = X_x(y)`, `x < 1024`. -/
def tabIR (tabB : ℕ) : XIR :=
  .seq (.blk [.const rV 1, .const rQ (toWord tabB)]) (.seq (.store rQ rV) (stages tabB 10))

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
  refine ⟨?_, ?_, wf_stages tabB 10⟩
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
theorem fillIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {v tabB : ℕ} (hv : v < 10)
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ s.M.size) (hT2 : tabB + 1024 < 2 ^ 64) :
    (∀ x < 2 ^ v, rdK (semXIR I (fillIR v tabB) s).M (tabB + 2 ^ v + x) =
      rdK s.M (tabB + x) * rdK s.M rH) ∧
    (∀ i, regs ≤ i → (i < tabB + 2 ^ v ∨ tabB + 2 ^ v + 2 ^ v ≤ i) →
      rd (semXIR I (fillIR v tabB) s).M i = rd s.M i) ∧
    Inv (semXIR I (fillIR v tabB) s).M := by
  have hs := hM.1
  have hv2 : 2 ^ v ≤ 512 := by
    calc 2 ^ v ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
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
theorem stage_sem (I : Array Word) (s : St) (hM : Inv s.M) {v tabB : ℕ} (hv : v < 10)
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ s.M.size) (hT2 : tabB + 1024 < 2 ^ 64)
    (htab : ∀ x < 2 ^ v, rdK s.M (tabB + x) = (nov x).eval (rdK s.M rY)) :
    (∀ x < 2 ^ (v + 1), rdK (semXIR I (stage tabB v) s).M (tabB + x) = (nov x).eval (rdK s.M rY)) ∧
    (∀ i, regs ≤ i → (i < tabB ∨ tabB + 1024 ≤ i) → rd (semXIR I (stage tabB v) s).M i = rd s.M i) ∧
    rd (semXIR I (stage tabB v) s).M rY = rd s.M rY ∧ Inv (semXIR I (stage tabB v) s).M := by
  have hv2 : 2 ^ v ≤ 512 := by
    calc 2 ^ v ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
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
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ s.M.size) (hT2 : tabB + 1024 < 2 ^ 64)
    (h0 : rdK s.M tabB = 1) : ∀ v ≤ 10,
    (∀ x < 2 ^ v, rdK (semXIR I (stages tabB v) s).M (tabB + x) = (nov x).eval (rdK s.M rY)) ∧
    (∀ i, regs ≤ i → (i < tabB ∨ tabB + 1024 ≤ i) → rd (semXIR I (stages tabB v) s).M i = rd s.M i) ∧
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


/-- **The table** `tab[x] = X_x(y)`, `x < 1024`. -/
theorem tabIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {tabB : ℕ}
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ s.M.size) (hT2 : tabB + 1024 < 2 ^ 64) :
    (∀ x < 1024, rdK (semXIR I (tabIR tabB) s).M (tabB + x) = (nov x).eval (rdK s.M rY)) ∧
    (∀ i, regs ≤ i → (i < tabB ∨ tabB + 1024 ≤ i) → rd (semXIR I (tabIR tabB) s).M i = rd s.M i) ∧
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
  obtain ⟨a1, a2, a3, hM2⟩ := stages_sem I s1 hM1 hT (by omega) hT2 (by rw [rdK, c1, v0.1]; rfl) 10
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
    (hδ2 : δ < 2 ^ 10) (hΘ2 : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 10)
    (hb : regs ≤ b) (hbe : b + d2 + 1 ≤ s.M.size) (hb2 : b + d2 + 2 < 2 ^ 64)
    (hT : regs ≤ tabB) (hT2 : tabB + 1024 < 2 ^ 64) (hdis : b + d2 + 1 ≤ tabB ∨ tabB + 1024 ≤ b) :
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
    (hδ2 : δ < 2 ^ 10) (hdD : dD < 2 ^ 10)
    (hb : regs ≤ b) (hbe : b + dD ≤ s.M.size) (hb2 : b + dD + 1 < 2 ^ 64)
    (hT : regs ≤ tabB) (hT2 : tabB + 1024 < 2 ^ 64) (hdis : b + dD ≤ tabB ∨ tabB + 1024 ≤ b) :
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
    (hΘs : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 10) (hdD : dD < 2 ^ 10) (hnC : nC ≤ 2 ^ 6)
    (hb : regs ≤ b) (hbe : b + (d2 + 1 + dD + nC) ≤ 2 ^ 34)
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ 2 ^ 34)
    (hdis : b + (d2 + 1 + dD + nC) ≤ tabB ∨ tabB + 1024 ≤ b)
    (hdB : regs ≤ dB) (hdB2 : dB + dD < 2 ^ 34)
    (hRy : ∀ c < nC, regs ≤ mY + Θ * c + k ∧ mY + Θ * c + k < 2 ^ 34 ∧
      (mY + Θ * c + k < b ∨ b + (d2 + 1 + dD + nC) ≤ mY + Θ * c + k) ∧
      (mY + Θ * c + k < tabB ∨ tabB + 1024 ≤ mY + Θ * c + k))
    (hD : ∀ j ≤ dD, rdK s.M (dB + j) = Dk.coeff j) (hDdeg : Dk.natDegree ≤ dD)
    (hδ : rd s.M rDelta = toWord Dk.natDegree)
    (hX : rdK s.M (mX + k) = X k) (hX2 : mX + k < 2 ^ 34)
    (hYm : ∀ c < nC, rdK s.M (mY + Θ * c + k) = Y c k)
    (hPX : rd s.M rPX = toWord (mX + k)) (hPY : rd s.M rPY = toWord (mY + k))
    (hDr : rd s.M rD = toWord b) (hTh : rd s.M rTh = toWord Θ) :
    (∀ j < d2 + 1 + dD + nC, rdK (semXIR I (nodeIR d2 dD nC dB tabB) s).M (b + j) =
      A2f Θ d2 dD X Dk Y k j) ∧
    (∀ i, regs ≤ i → (i < b ∨ b + (d2 + 1 + dD + nC) ≤ i) → (i < tabB ∨ tabB + 1024 ≤ i) →
      rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M i = rd s.M i) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rPX = toWord (mX + k + 1) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rPY = toWord (mY + k + 1) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rD = toWord (b + (d2 + 1 + dD + nC)) ∧
    Inv (semXIR I (nodeIR d2 dD nC dB tabB) s).M := by
  have hδ9 : Dk.natDegree < 2 ^ 10 := by omega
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
  have h3 : ∀ i, regs ≤ i → (i < tabB ∨ tabB + 1024 ≤ i) → rd s3.M i = rd s.M i := fun i hi h =>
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
  have h5 : ∀ i, regs ≤ i → (i < b ∨ b + (d2 + 1 + dD) ≤ i) → (i < tabB ∨ tabB + 1024 ≤ i) →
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
    (hΘ : dD < Θ) (hΘs : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 10) (hdD : dD < 2 ^ 10) (hnC : nC ≤ 2 ^ 6)
    (hA2 : regs ≤ a2B) (hA2e : a2B + (d2 + 1 + dD + nC) * Θ ≤ 2 ^ 34)
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ 2 ^ 34)
    (hdisjAT : a2B + (d2 + 1 + dD + nC) * Θ ≤ tabB ∨ tabB + 1024 ≤ a2B)
    (hRd : ∀ x, (dB ≤ x ∧ x ≤ dB + dD) ∨ (mX ≤ x ∧ x < mX + Θ) ∨ (mY ≤ x ∧ x < mY + Θ * nC) →
      x < 2 ^ 34 ∧ (x < a2B ∨ a2B + (d2 + 1 + dD + nC) * Θ ≤ x) ∧ (x < tabB ∨ tabB + 1024 ≤ x))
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
      (x < tabB ∨ tabB + 1024 ≤ x) →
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
      (∀ i, regs ≤ i → (i < a2B ∨ a2B + N * Θ ≤ i) → (i < tabB ∨ tabB + 1024 ≤ i) →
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
      (∀ i, regs ≤ i → (i < a2B ∨ a2B + N * k ≤ i) → (i < tabB ∨ tabB + 1024 ≤ i) → rd M i = rd s.M i)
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
def g2B (Θ dD N2 sB : ℕ) : ℕ := tabBB Θ dD N2 sB + 1024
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
  hd2 : d2 < 2 ^ 10
  hdD : lay.dD < 2 ^ 10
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
  have hN1s : (lay.dD + 1) * (lay.dD + 1) ≤ 2 ^ 10 * 2 ^ 10 := Nat.mul_le_mul (by omega) (by omega)
  have hN2s : (d2 + 1 + lay.dD + nC) * (d2 + 1 + lay.dD + nC) ≤ 2 ^ 12 * 2 ^ 12 := Nat.mul_le_mul (by omega) (by omega)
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

/-! CN-X13 (P15). The ten-stage solver handles both the legacy layout and
the larger coefficient tables. Closed XIR costs below include the extra stage. -/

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
    cost (buildIR 696 259 440 32 0 0 0 0 0) 0 = 1424542194 ∧ cost (gaussIR 732 0 0 0) 0 = 24145051 ∧
    cost (rowIR 732 732 0) 0 = 48357066 ∧
    cost (outIR 732 0 700 259 32 0 0) 0 = 258798 ∧
    sizeIR (gaussIR 441 0 0 0) = 1506 ∧ sizeIR (kerIR 441 0 0) = 103 ∧
    sizeIR (buildIR 696 259 440 32 0 0 0 0 0) = 49198 ∧ sizeIR (gaussIR 732 0 0 0) = 1506 ∧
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

theorem size_x2P (lay : X2Lay) (sB : ℕ) (hdD : lay.dD = 440) : sizeIR (x2P lay 696 32 259 sB) = 52390 := by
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
  ⟨1900000000, nr, 440, 2000000000, 3000000000, Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2, Lvm6.XGB.bDep⟩

/-- Positive control: `LayOK` holds at the deployed sizes (`Θ = 512`, `nC = 32`, `d2 = 259`, `nr = 2^19`), so
`solveSpecK_x2P` and `x2StepF_x2P` are not vacuous there. -/
theorem layOK_layEx : LayOK (layEx 512) 696 32 259 8300000000 := by
  constructor <;> decide +kernel

/-- Negative control: `LayOK` fails when the scratch starts below `lo`. -/
theorem not_layOK_low : ¬ LayOK (layEx 512) 696 32 259 1000 := fun h => by
  have := h.hlo; revert this; decide +kernel


-- Keep the 64 output columns disjoint from solver scratch.
def wideLay (dD : ℕ) : X2Lay := {layEx 1024 with dD := dD}
def wideScratch : ℕ := 8400000000

theorem wideFuel (lay : X2Lay) (A d sB : ℕ)
    (hc : cost (x2P lay A 64 d sB) 0 ≤ 500000000000)
    (hs : sizeIR (x2P lay A 64 d sB) = 52390) :
    X2Fuel (x2P lay A 64 d sB) Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) := by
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
  refine ⟨⟨d1.1, wellFormed_x2P .., d1.2.2⟩, ⟨d2.1, fixed_x2P .., d2.2.2⟩, ⟨d3.1, hasOutF_x2P .., d3.2.2⟩,
    by omega, by omega⟩

theorem layoutP1 : LayOK (wideLay 742) 1288 64 549 wideScratch := by
  constructor <;> decide +kernel

theorem solverP1 : SolveSpecK (x2P (wideLay 742) 1288 64 549 wideScratch) (wideLay 742) 1288 64 549 :=
  solveSpecK_x2P _ _ _ _ _ layoutP1

theorem priceP1 : cost (x2P (wideLay 742) 1288 64 549 wideScratch) 0 = 267256940971 ∧ sizeIR (x2P (wideLay 742) 1288 64 549 wideScratch) = 52390 := by decide +kernel

theorem fuelP1 : X2Fuel (x2P (wideLay 742) 1288 64 549 wideScratch) Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) :=
  wideFuel _ _ _ _ (le_trans priceP1.1.le (by decide)) priceP1.2

theorem layoutP2 : LayOK (wideLay 769) 1361 64 595 wideScratch := by
  constructor <;> decide +kernel

theorem solverP2 : SolveSpecK (x2P (wideLay 769) 1361 64 595 wideScratch) (wideLay 769) 1361 64 595 :=
  solveSpecK_x2P _ _ _ _ _ layoutP2

theorem priceP2 : cost (x2P (wideLay 769) 1361 64 595 wideScratch) 0 = 308212439517 ∧ sizeIR (x2P (wideLay 769) 1361 64 595 wideScratch) = 52390 := by decide +kernel

theorem fuelP2 : X2Fuel (x2P (wideLay 769) 1361 64 595 wideScratch) Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) :=
  wideFuel _ _ _ _ (le_trans priceP2.1.le (by decide)) priceP2.2
end Lvm6.Whir.PQ.X13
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
end Lvm6.Whir.PQ.CNPD

end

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

/-! ## Two-level terminal sample certificates and query bounds -/

namespace Lvm6.Whir.PQ.Wide
open LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile Finset
open scoped ENNReal Classical
open ProjQuotientTest Lvm6.PQFields CNPD Lvm6.Params17BS
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

abbrev Row128 : Type := (Fin (0 + 5) → Bool) × Fin 4
variable {ℓ w' : ℕ}

def NamesAll (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row128 ℓ w') (ρ : Row) (O : Finset Row128) :
    Prop :=
  ∀ g : Wd E2 (2 ^ 22) (0 + 5), Names ρ.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) 𝒮.psi ρ.s ρ.A ρ.r
    ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ)
theorem namesAll_of_row_one {ℓ w' : ℕ} (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row128 ℓ w')
    {ρ : Row} (O : Finset Row128) (h : ρ.Holds) (hQ : ρ.Q = 2 ^ 32) (hn : 2 ^ 22 ≤ ρ.n) (hK : ρ.c = 4)
    {a₀ a : ℕ} (hl : ρ.law = .one ℓ w' a₀) (hw : 0 < w') (ha : ∀ l, (𝒮.A l).card = a) (h1 : a₀ ≤ a) :
    NamesAll b 𝒮 ρ O := fun _ ↦
  row_one_set h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw
    ha h1

def idx (u : Fin 5 → Bool) : ℕ := LeanVM.Protocol.Whir.bitsToNat u
theorem idx_lt (u : Fin 5 → Bool) : idx u < 32 := Lvm6.Subfield32.Whir.bitsToNat_lt u

theorem idx_injective : Function.Injective idx := by
  intro u v h
  funext i
  exact (Lvm6.Subfield32.Whir.testBit_bitsToNat u i).symm.trans
    ((congrArg (fun n : ℕ => n.testBit i) h).trans (Lvm6.Subfield32.Whir.testBit_bitsToNat v i))

noncomputable def shortD (ℓ : ℕ) (b : Module.Basis (Fin 4) B32 E2) : Short B32 E2 Row128 ℓ 32 where
  A _ := GensD
  gen _ _ h := (isGen_B32_iff _).2 (mem_GensD.1 h)
  ne _ := card_pos.1 (by rw [card_GensD]; norm_num)
  a i := idx i.1
  lt i := idx_lt i.1
  lam i := b i.2
  ind t := by
    have hinj : Function.Injective fun i : {i : Row128 // idx i.1 = t} ↦ i.1.2 := by
      intro i j e
      exact Subtype.ext (Prod.ext (idx_injective (i.2.trans j.2.symm)) e)
    exact b.linearIndependent.comp _ hinj

-- The 12 auxiliary points are used only by Row.sound. The physical query
-- count is the separate parameter of the eTermθ bound.
def rowD (d A r ell J₁ J₂ : ℕ) : Row :=
  ⟨4194304,d,32,1,A,4,3,4,r,.one ell 32 (2^128-2^65),.independent 4194304 12,
   (2023,139),(1,125),(1,129),(1,140),(1,127),1,2*r+1,J₁,J₂⟩
def p1 := rowD 545 1288 369 152 743 743
def p2 := rowD 591 1361 387 161 770 770
def p1b := rowD 559 1680 349 135 723 721
theorem p1_check : p1.check = true := by decide +kernel
theorem p2_check : p2.check = true := by decide +kernel
theorem p1b_check : p1b.check = true := by decide +kernel

theorem p17a {d A r l i j : ℕ} (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row128)
    (h : (rowD d A r l i j).check = true) : NamesAll b (shortD l b) (rowD d A r l i j) O :=
  namesAll_of_row_one b (shortD l b) O (Row.sound h) rfl (by change 2^22 ≤ 4194304; decide) rfl rfl (by norm_num)
    (fun _ ↦ card_GensD) (by norm_num)

theorem p1_names (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row128) :
    NamesAll b (shortD 152 b) p1 O := p17a b O p1_check

theorem p2_names (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row128) :
    NamesAll b (shortD 161 b) p2 O := p17a b O p2_check

theorem p1b_names (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row128) :
    NamesAll b (shortD 135 b) p1b O := p17a b O p1b_check
theorem smp_esc_le (k : ℕ) : eSmpT E2 (2 ^ 64) k
    (ENNReal.ofReal (dy p1.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (k + 1)) ≤ εIB_enn := by
  rw [eSmpT_ofReal, show p1.t₁ = (2023, 139) from rfl, ofReal_dy, thrP_eq, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

theorem gam_esc_le (k : ℕ) : eSmpT E2 (2 ^ 60) k
    (ENNReal.ofReal (dy p1.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (k + 1)) ≤ εIB_enn := by
  rw [eSmpT_ofReal, show p1.tγ = (1, 125) from rfl, ofReal_dy, thrP_eq]
  have : ((2 ^ 60 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 64 * ((1 : ℕ) * 2⁻¹ ^ 125) = ((2 ^ 60 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (64 + 125) := by
    rw [pow_add]; push_cast; ring
  rw [this]; exact ennreal_le_εIB (by norm_num)


end Lvm6.Whir.PQ.Wide

namespace Lvm6.Whir.PQ.RFA
open LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile Lvm6.Params17BS CNPD X13
open scoped ENNReal
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
-- Exact integer cap. The next integer fails the same comparison.
def valid (h A t T : ℕ) : Prop :=
  (A-1)^t * T * 2^139 ≤ εIBU * 2^(64+h*t)
instance (h A t T : ℕ) : Decidable (valid h A t T) := by unfold valid; infer_instance
theorem escape {h A t T : ℕ} (hn : valid h A t T) :
    eTermθ T t (2^h) A 0 ≤ εIB_enn := by
  have he : eTermθ T t (2^h) A 0 =
      (((A-1)^t * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (64+h*t) := by
    rw [eTermθ, thrP_eq, div_eq_mul_inv, mul_pow, Nat.add_zero]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
    rw [ENNReal.inv_pow, ← pow_mul, pow_add]
    ring
  rw [he]
  exact ennreal_le_εIB hn
theorem p1_0_cap : valid 23 787000 31 3871983698132 ∧ ¬ valid 23 787000 31 3871983698133 := by decide +kernel
theorem p1_0 : eTermθ 3871983698132 31 (2^23) 787000 0 ≤ εIB_enn := escape p1_0_cap.1
theorem p2_0_cap : valid 23 808000 31 1711581543375 ∧ ¬ valid 23 808000 31 1711581543376 := by decide +kernel
theorem p2_0 : eTermθ 1711581543375 31 (2^23) 808000 0 ≤ εIB_enn := escape p2_0_cap.1
theorem p1_1_cap : valid 22 1288 9 2220641374847 ∧ ¬ valid 22 1288 9 2220641374848 := by decide +kernel
theorem p1_1 : eTermθ 2220641374847 9 (2^22) 1288 0 ≤ εIB_enn := escape p1_1_cap.1
theorem p2_1_cap : valid 22 1361 9 1351559514352 ∧ ¬ valid 22 1361 9 1351559514353 := by decide +kernel
theorem p2_1 : eTermθ 1351559514352 9 (2^22) 1361 0 ≤ εIB_enn := escape p2_1_cap.1
theorem p1b_1_cap : valid 22 1680 10 506801968014078 ∧ ¬ valid 22 1680 10 506801968014079 := by decide +kernel
theorem p1b_1 : eTermθ 506801968014078 10 (2^22) 1680 0 ≤ εIB_enn := escape p1b_1_cap.1

theorem zeta_six {a : ℕ} (ha : a = 37 ∨ a = 39) :
    thrP (2^58) * ((a : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εIB_enn := by
  rw [thrP_mul_div_card]
  apply ennreal_le_εIB
  rcases ha with rfl | rfl <;> decide +kernel

theorem zeta_five {a : ℕ} (ha : a = 37 ∨ a = 39) :
    ¬ thrP (2^59) * ((a : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εIB_enn := by
  rw [thrP_mul_div_card]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by unfold εIB_enn; finiteness)]
  rcases ha with rfl | rfl <;> norm_num [εIB_enn, εIBU, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
end Lvm6.Whir.PQ.RFA

namespace Lvm6.Whir.PQ.CNPD2
open LeanVM.Parameters Lvm6.PQFields
variable (b : Module.Basis (Fin 4) B32 E2)
noncomputable def tau : E2 →ₗ[B32] B32 := b.coord 0
theorem tau_nondeg {δ : E2} (h : ∀ e, tau b (δ * e) = 0) : δ = 0 := by
  by_contra hδ
  have := h (δ⁻¹ * b 0)
  rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, tau, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  exact one_ne_zero this
end Lvm6.Whir.PQ.CNPD2
section
namespace Lvm6.Whir.PQ
open Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Polynomial Finset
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
namespace P17a
theorem natDegree_minpoly_of_gen {ξ : E2} (h : PolyMultLevels.IsGenerator B32 ξ) :
    (minpoly B32 ξ).natDegree = 4 := by
  have hx : IsIntegral B32 ξ := IsIntegral.of_finite B32 ξ
  have := IntermediateField.adjoin.finrank hx
  rw [show IntermediateField.adjoin B32 {ξ} = ⊤ from h, IntermediateField.finrank_top', finrank_B32] at this
  exact this.symm

end P17a
end Lvm6.Whir.PQ

end
