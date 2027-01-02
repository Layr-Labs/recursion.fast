/-
  EV-HPQ2 Submodule 2E: `HPQ2Core` — ported cleanly from `stage_cand2_ship` to `every` (`M = 22`)
  Level 2 `H-PQ2` (`m = 9`, `COEFS = 512`, `d = 511`, `R = 8`, `ht = 17`, `n = 2^17 = 131,072`,
  `lanes = 16` (`Row64`), `A = Θ = 1024`, `r = 170`, `r₀ = 3`, `ℓ = 80`, `w' = 16`, `w2 = 17`,
  `g_smp = 1`, `g_sc = 2`, `g_zeta = 6`, `g_gamma = 4`, `g_query = 17`, `εW = 25·2^-133`,
  `Trim228` 252-bit Merkle untouched, standard `chalE2`/`grp6` grind groups, `mem6 = 2^31`,
  pure `K`-word `g` response `kReads 256` with `g_511 = 0`).
-/
import HPQ2P1
import HPQ2B32
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Lvm6WhirProg
import Lvm6WhirBack
import Lvm6WhirOpen
import Lvm6KProg
import Lvm6XLv18
import Lvm6XFill18
import Lvm6XInd18
import Lvm6PQ2Params17

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

-- ===== module Gauss & PQFields (verbatim) =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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

end

-- ===== module PQInterface (ported to every L2: chalE2, grp6, kReads, WtE -> WtEB32, mem6 = 2^31) =====
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal

/-! ## Part I. Field-generic mathematics -/
section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def Pinned {n m : ℕ} (dom : Fin n ↪ F) (Q : Wd F n m) (S : Finset (Fin n)) (D : F[X]) (P : Tup F m) : Prop :=
  D.Monic ∧ ∀ x ∈ S, ∀ u, D.eval (dom x) * Q u x = (P u).eval (dom x)

noncomputable def readT {m : ℕ} (D : F[X]) (P : Tup F m) : Tup F m := fun u ↦ P u /ₘ D

def PinBounds {m : ℕ} (d r₀ : ℕ) (D : F[X]) (P : Tup F m) : Prop :=
  D.natDegree ≤ r₀ ∧ ∀ u, (P u).natDegree ≤ d + r₀

def FitsAt {n m : ℕ} (dom : Fin n ↪ F) (Q : Wd F n m) (D : F[X]) (P : Tup F m) (x : Fin n) : Prop :=
  ∀ u, D.eval (dom x) * Q u x = (P u).eval (dom x)

def IsMul {m : ℕ} (χ : F[X] × Tup F m) (D : F[X]) (P : Tup F m) : Prop :=
  ∃ f : F[X], χ = (f * D, fun u ↦ f * P u)

def agreeSet {n : ℕ} (dom : Fin n ↪ F) (R : F[X]) (q : Fin n → F) : Finset (Fin n) :=
  univ.filter fun x ↦ R.eval (dom x) = q x

/-- **A named array** at a last level (`n` columns, `m` lane variables, a sample of `ks + 1` field values,
an inner-protocol output `β`), with `K`-word wire response (`kReads nr`, `respOK` enforcing `g_511 = 0`). -/
structure NamedIface (F : Type) [Field F] [Fintype F] [DecidableEq F] (n m ks : ℕ) (β : Type) where
  dom : Fin n ↪ F
  dc : ℕ
  r₀ : ℕ
  ms : ℕ
  Θ : ℕ
  d : ℕ
  na : ℕ
  kg : ℕ
  nr : ℕ
  post : Tup F m → Tup F m
  rd_deg : ∀ D P, PinBounds dc r₀ D P → DegLE d (post (readT D P))
  smpOK : (Fin (ks + 1) → F) → Bool
  adm : β → Prop
  ClF : β → F[X] → Tup F m → Prop
  nm : Wd F n m → (Fin (ks + 1) → F) → List F → Option (F[X] × Tup F m)
  nm_bd : ∀ g s v D P, nm g s v = some (D, P) → D.Monic ∧ PinBounds dc r₀ D P
  respOK : List K → Bool
  Resp : List K → F[X]
  qw : Wd F n m → (Fin (ks + 1) → F) → List F → β → (Fin (kg + 1) → F) → Fin n → F
  ker : Wd F n m → (Fin (ks + 1) → F) → List F → β → (Fin (kg + 1) → F) → Finset (Fin n) →
    Set (F[X] × Tup F m)
  N₁ : ℝ≥0∞
  Nγ : ℝ≥0∞

noncomputable def NamedIface.rd {n m ks : ℕ} {β : Type} (N : NamedIface F n m ks β)
    (D : F[X]) (P : Tup F m) : Tup F m := N.post (readT D P)

open Classical in
def GammaGood {n m ks : ℕ} {β : Type} (N : NamedIface F n m ks β) (g : Wd F n m)
    (s : Fin (ks + 1) → F) (v : List F) (b : β) (γ : Fin (N.kg + 1) → F) : Prop :=
  ∀ rv, N.respOK rv = true → ∀ S : Finset (Fin n),
    S ⊆ agreeSet N.dom (N.Resp rv) (N.qw g s v b γ) → S.card = N.Θ →
    ∃ D P, N.nm g s v = some (D, P) ∧ N.ClF b D P ∧
      S.card - N.ms ≤ (S.filter (FitsAt N.dom g D P)).card ∧
      (∃ χ ∈ N.ker g s v b γ S, χ ≠ 0) ∧ ∀ χ ∈ N.ker g s v b γ S, IsMul χ D P

open Classical in
def SmpGood {n m ks : ℕ} {β : Type} (N : NamedIface F n m ks β) (g : Wd F n m)
    (s : Fin (ks + 1) → F) : Prop :=
  ∀ v b, N.adm b →
    ((univ.filter fun γ : Fin (N.kg + 1) → F ↦ ¬ GammaGood N g s v b γ).card : ℝ≥0∞) ≤ N.Nγ

open Classical in
def SmpCount {n m ks : ℕ} {β : Type} (N : NamedIface F n m ks β) : Prop :=
  ∀ g : Wd F n m,
    ((univ.filter fun s : Fin (ks + 1) → F ↦ N.smpOK s = true ∧ ¬ SmpGood N g s).card : ℝ≥0∞) ≤ N.N₁

def PinViol {n m ks : ℕ} {β : Type} (N : NamedIface F n m ks β) (g : Wd F n m)
    (s : Fin (ks + 1) → F) (v : List F) (W : Tup F m →ₗ[F] F) (σ : F) : Prop :=
  ∀ D P, N.nm g s v = some (D, P) → W (N.rd D P) ≠ σ

noncomputable def eSmp (F : Type) [Fintype F] (g k : ℕ) (Nb : ℝ≥0∞) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * (Nb / (Fintype.card F : ℝ≥0∞) ^ (k + 1))

noncomputable def eTerm (g t n Θ : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * (((Θ - 1 : ℕ) : ℝ≥0∞) / n) ^ t

section Trans
variable {n n' m' : ℕ} (L : TailIface F n n' m')

noncomputable def glued0 (W : Tup F 0 →ₗ[F] F) (lam : F) (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 1) • (evx L.dom (ps k) ∘ₗ L.φ)

def gluedC0 {t : ℕ} (σ lam : F) (c : Fin t → F) : F :=
  σ + ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * c k

def TailBackPQ (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ) (hi : List F) (U : Tup F m')
    (ps : Fin L.t → Fin n) (lam : F) (c : Fin L.t → F) : Prop :=
  glued0 L W lam ps U = gluedC0 σ lam c → W (L.φ U) = σ ∧ A ≤ (agree L.dom (L.cand hi U) f).card

noncomputable def qPoly0 (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F) (U : Tup F m')
    (ps : Fin L.t → Fin n) : F[X] :=
  C (W (L.φ U) - σ) +
    ∑ k : Fin L.t, C (evx L.dom (ps k) (L.φ U) - qVals L f hi ps k) * X ^ ((k : ℕ) + 1)

theorem eval_qPoly0 (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F) (U : Tup F m')
    (ps : Fin L.t → Fin n) (lam : F) :
    (qPoly0 L f W σ hi U ps).eval lam =
      glued0 L W lam ps U - gluedC0 σ lam (qVals L f hi ps) := by
  simp only [qPoly0, glued0, gluedC0, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs : ∑ x : Fin L.t, (evx L.dom (ps x) (L.φ U) - qVals L f hi ps x) * lam ^ ((x : ℕ) + 1) =
      ∑ x : Fin L.t, lam ^ ((x : ℕ) + 1) * evx L.dom (ps x) (L.φ U) -
      ∑ x : Fin L.t, lam ^ ((x : ℕ) + 1) * qVals L f hi ps x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]; ring

theorem natDegree_qPoly0_le (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F) (U : Tup F m')
    (ps : Fin L.t → Fin n) : (qPoly0 L f W σ hi U ps).natDegree ≤ L.t := by
  unfold qPoly0
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact k.isLt

theorem qPoly0_ne_zero_of_ne_claim (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F)
    (U : Tup F m') (ps : Fin L.t → Fin n) (h : W (L.φ U) ≠ σ) : qPoly0 L f W σ hi U ps ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : F[X] ↦ p.coeff 0) h0
  simp only [qPoly0, coeff_add, coeff_C_zero, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    Nat.zero_ne_add_one, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, coeff_zero] at hc
  exact h (sub_eq_zero.1 hc)

theorem qPoly0_ne_zero_of_disagree (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (hi : List F)
    (U : Tup F m') (ps : Fin L.t → Fin n) (k : Fin L.t)
    (hk : ps k ∉ agree L.dom (L.cand hi U) f) : qPoly0 L f W σ hi U ps ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : F[X] ↦ p.coeff ((k : ℕ) + 1)) h0
  simp only [qPoly0, coeff_add, coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add,
    finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      have : (k : ℕ) + 1 ≠ (j : ℕ) + 1 := fun e ↦ hj (Fin.ext (Nat.succ.inj e.symm))
      rw [if_neg this, mul_zero]) (fun h ↦ absurd (mem_univ k) h)] at hc
  simp only [↓reduceIte, mul_one] at hc
  have heq : evx L.dom (ps k) (L.φ U) = qVals L f hi ps k := sub_eq_zero.1 hc
  refine hk ((mem_agree _ _ _ _).2 fun r ↦ ?_)
  have hr : r = lane0 := Subsingleton.elim r lane0
  subst hr
  simp only [TailIface.cand, Pi.add_apply, eval_add]
  have hq : qVals L f hi ps k = f lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)) := rfl
  rw [hq] at heq
  have h1 : (L.φ U lane0).eval (L.dom (ps k)) = evx L.dom (ps k) (L.φ U) := rfl
  rw [h1, heq, sub_add_cancel]

open Classical in
theorem card_tbadPQ_le (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ)
    (hi : List F) (U : Tup F m') :
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBackPQ L f W σ A hi U (L.pos (Fin.init u)) (u (Fin.last _))
          (qVals L f hi (L.pos (Fin.init u)))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (L.t : ℝ≥0∞) +
        (Fintype.card F : ℝ≥0∞) *
          ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
  let S := agree L.dom (L.cand hi U) f
  let e : (Fin (L.kq + 2) → F) ≃ (Fin (L.kq + 1) → F) × F :=
    ⟨fun u ↦ (Fin.init u, u (Fin.last _)), fun p ↦ Fin.snoc p.1 p.2,
     fun u ↦ Fin.snoc_init_self u, fun ⟨v, lam⟩ ↦ Prod.ext (by simp) (by simp)⟩
  have hcard :
      (univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBackPQ L f W σ A hi U (L.pos (Fin.init u)) (u (Fin.last _))
          (qVals L f hi (L.pos (Fin.init u)))).card =
      (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
        ¬ TailBackPQ L f W σ A hi U (L.pos p.1) p.2 (qVals L f hi (L.pos p.1))).card := by
    refine Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ e.injective h) (fun p hp ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk] at hu ⊢; exact hu
    · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      have he1 : Fin.init (e.symm p) = p.1 := by simp [e]
      have he2 : (e.symm p) (Fin.last _) = p.2 := by simp [e]
      rwa [he1, he2]
  rw [hcard]
  by_cases hA : A ≤ S.card
  · by_cases hW : W (L.φ U) = σ
    · have hemp : (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
          ¬ TailBackPQ L f W σ A hi U (L.pos p.1) p.2 (qVals L f hi (L.pos p.1))) = ∅ := by
        ext p; simp [TailBackPQ, hW, hA, S]
      rw [hemp, card_empty, Nat.cast_zero]; exact bot_le
    · have hle : (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
          ¬ TailBackPQ L f W σ A hi U (L.pos p.1) p.2 (qVals L f hi (L.pos p.1))).card ≤
          ∑ v : Fin (L.kq + 1) → F, (univ.filter fun lam : F ↦
            (qPoly0 L f W σ hi U (L.pos v)).eval lam = 0).card := by
        rw [← card_sigma]
        refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_sigma] at hp ⊢
          rw [eval_qPoly0, sub_eq_zero]
          by_contra hne
          exact hp (fun heq ↦ absurd heq hne)
        · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2
      have hroot : ∀ v : Fin (L.kq + 1) → F,
          (univ.filter fun lam : F ↦ (qPoly0 L f W σ hi U (L.pos v)).eval lam = 0).card ≤ L.t := fun v ↦ by
        have hne := qPoly0_ne_zero_of_ne_claim L f W σ hi U (L.pos v) hW
        calc _ ≤ (qPoly0 L f W σ hi U (L.pos v)).roots.toFinset.card := by
                refine card_le_card fun lam hlam ↦ ?_
                simp only [mem_filter, mem_univ, true_and] at hlam
                exact Multiset.mem_toFinset.2 ((mem_roots hne).2 hlam)
          _ ≤ (qPoly0 L f W σ hi U (L.pos v)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (qPoly0 L f W σ hi U (L.pos v)).natDegree := card_roots' _
          _ ≤ L.t := natDegree_qPoly0_le L f W σ hi U (L.pos v)
      calc _ ≤ ((∑ v : Fin (L.kq + 1) → F, L.t : ℕ) : ℝ≥0∞) :=
              Nat.cast_le.2 (hle.trans (Finset.sum_le_sum fun v _ ↦ hroot v))
        _ = (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (L.t : ℝ≥0∞) := by
              rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
                Nat.cast_mul, Nat.cast_pow]
        _ ≤ _ := le_self_add
  · have hS : S.card ≤ A - 1 := by omega
    let B1 := univ.filter fun v : Fin (L.kq + 1) → F ↦ ∀ k, L.pos v k ∈ S
    have hsplit : (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
        ¬ TailBackPQ L f W σ A hi U (L.pos p.1) p.2 (qVals L f hi (L.pos p.1))).card ≤
        (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
          p.1 ∉ B1 ∧ (qPoly0 L f W σ hi U (L.pos p.1)).eval p.2 = 0).card +
        (B1.card * Fintype.card F) := by
      have hsub : (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
          ¬ TailBackPQ L f W σ A hi U (L.pos p.1) p.2 (qVals L f hi (L.pos p.1))) ⊆
          (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
            p.1 ∉ B1 ∧ (qPoly0 L f W σ hi U (L.pos p.1)).eval p.2 = 0) ∪
          (B1 ×ˢ (univ : Finset F)) := by
        intro p hp
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, and_true] at hp ⊢
        by_cases hv : p.1 ∈ B1
        · exact Or.inr hv
        · refine Or.inl ⟨hv, ?_⟩
          rw [eval_qPoly0, sub_eq_zero]
          by_contra hne
          exact hp (fun heq ↦ absurd heq hne)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_product, card_univ]))
    have hpart1 : ((univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
        p.1 ∉ B1 ∧ (qPoly0 L f W σ hi U (L.pos p.1)).eval p.2 = 0).card : ℝ≥0∞) ≤
        (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (L.t : ℝ≥0∞) := by
      have hle : (univ.filter fun p : (Fin (L.kq + 1) → F) × F ↦
          p.1 ∉ B1 ∧ (qPoly0 L f W σ hi U (L.pos p.1)).eval p.2 = 0).card ≤
          ∑ v ∈ univ.filter (fun v ↦ v ∉ B1), (univ.filter fun lam : F ↦
            (qPoly0 L f W σ hi U (L.pos v)).eval lam = 0).card := by
        rw [← card_sigma]
        refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_sigma] at hp ⊢
          exact hp
        · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2
      have hroot : ∀ v ∈ univ.filter (fun v ↦ v ∉ B1),
          (univ.filter fun lam : F ↦ (qPoly0 L f W σ hi U (L.pos v)).eval lam = 0).card ≤ L.t := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and, B1, not_forall] at hv
        obtain ⟨k, hk⟩ := hv
        have hne := qPoly0_ne_zero_of_disagree L f W σ hi U (L.pos v) k hk
        calc _ ≤ (qPoly0 L f W σ hi U (L.pos v)).roots.toFinset.card := by
                refine card_le_card fun lam hlam ↦ ?_
                simp only [mem_filter, mem_univ, true_and] at hlam
                exact Multiset.mem_toFinset.2 ((mem_roots hne).2 hlam)
          _ ≤ (qPoly0 L f W σ hi U (L.pos v)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (qPoly0 L f W σ hi U (L.pos v)).natDegree := card_roots' _
          _ ≤ L.t := natDegree_qPoly0_le L f W σ hi U (L.pos v)
      have hle2 : (∑ v ∈ univ.filter (fun v ↦ v ∉ B1), L.t) ≤ Fintype.card F ^ (L.kq + 1) * L.t := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        calc (univ.filter (fun v ↦ v ∉ B1)).card ≤ (univ : Finset (Fin (L.kq + 1) → F)).card :=
              card_le_card (filter_subset _ _)
          _ = Fintype.card F ^ (L.kq + 1) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast (hle.trans (Finset.sum_le_sum hroot)).trans hle2
    have hpart2 : ((B1.card * Fintype.card F : ℕ) : ℝ≥0∞) ≤
        (Fintype.card F : ℝ≥0∞) *
          ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
      rw [Nat.cast_mul, mul_comm]
      gcongr
      exact (L.card_pos S).trans (by gcongr)
    exact (Nat.cast_le.2 hsplit).trans (by rw [Nat.cast_add]; exact add_le_add hpart1 hpart2)

open Classical in
theorem grpE_tbadPQ_le (gQ : ℕ) (f : Wd F n 0) (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ)
    (hi : List F) (U : Tup F m') :
    grpE F gQ (L.kq + 1) (fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBackPQ L f W σ A hi U (L.pos (Fin.init u)) (u (Fin.last _))
          (qVals L f hi (L.pos (Fin.init u)))) ≤
      eQry L gQ 1 A := by
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  have hq0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp [hq]
  have hqt : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := by simp
  have hp0 : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) ≠ 0 := pow_ne_zero _ hq0
  have hpt : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top hqt
  rw [grpE, eQry, mul_div_assoc]
  gcongr
  have hpow : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1 + 1) =
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞) := by rw [pow_succ]
  rw [hpow]
  refine le_trans (b := ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (L.t : ℝ≥0∞) +
            (Fintype.card F : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
              (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)) /
            ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞))) ?_ ?_
  · convert ENNReal.div_le_div_right (card_tbadPQ_le L f W σ A hi U)
      ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞))
  calc ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (L.t : ℝ≥0∞) +
            (Fintype.card F : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
              (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)) /
            ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞))
    _ = ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (L.t : ℝ≥0∞)) /
          ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞)) +
        ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞) *
          (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) /
          ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞)) := by
          rw [ENNReal.add_div]; congr 2; ring
    _ = (L.t : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
          rw [ENNReal.mul_div_mul_left _ _ hp0 hpt,
            mul_comm ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (Fintype.card F : ℝ≥0∞)),
            ENNReal.mul_div_cancel_right (mul_ne_zero hp0 hq0) (ENNReal.mul_ne_top hpt hqt)]
    _ ≤ (((L.t + 1) * 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
          gcongr; omega

end Trans
end Generic

/-! ## Part II. The ladder with a named last level -/
section Lad
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

structure TailOutPQ (F : Type) (ks t n : ℕ) where
  hi : List F
  s : Fin (ks + 1) → F
  v : List F
  ps : Fin t → Fin n
  lam : F
  c : Fin t → F

def tailPQ {n n' m' : ℕ} (L : TailIface F n n' m') (I : ChalIface F) (ks na ht wd i gs gQ : ℕ)
    (ok : (Fin (ks + 1) → F) → Bool) (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOutPQ F ks L.t n) :=
  readFs I L.nh >>= fun hi ↦ I.sep >>= fun _ ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grp gs ks >>= fun sv ↦ VerifierProgram.require (ok (gv sv) = true) >>= fun _ ↦
  readFs I na >>= fun v ↦ I.sep >>= fun _ ↦
  I.grp gQ (L.kq + 1) >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦
  pure ⟨hi, gv sv, v, qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩

structure FinPQ (WI : WtIface F) (n ℓ ks : ℕ) where
  β : Type
  N : NamedIface F n (0 + ℓ) ks β
  gγ : ℕ
  gq : ℕ
  i : ℕ
  kq : ℕ
  t : ℕ
  pos : (Fin (kq + 1) → F) → Fin t → Fin n
  card_pos : ∀ S : Finset (Fin n), ((univ.filter fun v ↦ ∀ k, pos v k ∈ S).card : ℝ≥0∞) ≤
    (Fintype.card F : ℝ≥0∞) ^ (kq + 1) * ((S.card : ℝ≥0∞) / n) ^ t
  inner : WI.Wt (0 + ℓ) → F → (Fin (ks + 1) → F) → List F → VerifierProgram β
  pv : (Fin (ks + 1) → F) → List F → β → (Fin (N.kg + 1) → F) →
    (Fin t → Fin n) → List (List K) → Fin t → F
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop

def termPQ (I : ChalIface F) {WI : WtIface F} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks)
    (s : Fin (ks + 1) → F) (v : List F) (b : V.β) : VerifierProgram Bool :=
  I.grp V.gγ V.N.kg >>= fun γv ↦ Lvm6.K.kReads V.N.nr >>= fun rv ↦
  VerifierProgram.require (V.N.respOK rv = true) >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grp V.gq V.kq >>= fun qv ↦
  queryOpenings V.i (List.ofFn fun k ↦ (V.pos (gv qv) k : ℕ)) >>= fun rows ↦
  if ∀ k, V.pv s v b (gv γv) (V.pos (gv qv)) rows k = (V.N.Resp rv).eval (V.N.dom (V.pos (gv qv) k)) then
    pure true
  else VerifierProgram.fail

def finPQP (I : ChalIface F) {WI : WtIface F} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks)
    (w : WI.Wt (0 + ℓ)) (σ : F) (s : Fin (ks + 1) → F) (v : List F) : VerifierProgram Bool :=
  V.inner w σ s v >>= fun b ↦ termPQ I V s v b

structure MidLvPQ (WI1 WI2 : WtIface F) (n ℓ n' ℓ' ks : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  g : ℕ
  gs : ℕ
  gQ : ℕ
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  wGlue : WI1.Wt 0 → TailOutPQ F ks L.t n → WI2.Wt (0 + ℓ')
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI1.Wt (0 + ℓ) → Prop

inductive LadPQ (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI1 WI2 : WtIface F) : ℕ → ℕ → Type 1 where
  | last2 {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI1 WI2 n ℓ n' ℓ' ks) (V : FinPQ WI2 n' ℓ' ks) :
      LadPQ F WI1 WI2 n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLv F WI1 n ℓ n' ℓ') (rest : LadPQ F WI1 WI2 n' ℓ') :
      LadPQ F WI1 WI2 n ℓ

namespace LadPQ
variable {WI1 WI2 : WtIface F} {n ℓ : ℕ}
def dom : LadPQ F WI1 WI2 n ℓ → (Fin n ↪ F)
  | .last2 M _ => M.L.dom
  | .mid M _ => M.L.dom
def d : LadPQ F WI1 WI2 n ℓ → ℕ
  | .last2 M _ => M.L.d
  | .mid M _ => M.L.d
def i : LadPQ F WI1 WI2 n ℓ → ℕ
  | .last2 M _ => M.i
  | .mid M _ => M.i
def word : LadPQ F WI1 WI2 n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .last2 M _ => M.word
  | .mid M _ => M.word
def WOK : LadPQ F WI1 WI2 n ℓ → WI1.Wt (0 + ℓ) → Prop
  | .last2 M _ => M.WOK
  | .mid M _ => M.WOK
end LadPQ

def ladPQP {WI1 WI2 : WtIface F} (I : ChalIface F) :
    {n ℓ : ℕ} → LadPQ F WI1 WI2 n ℓ → WI1.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, ℓ, .last2 M V, w, σ =>
    roundsP I M.g ℓ >>= fun rs ↦
    tailPQ M.L I _ V.N.na M.ht M.wd M.i M.gs M.gQ V.N.smpOK (M.vals rs) >>= fun o ↦
    finPQP I V (M.wGlue (wFolds WI1 ℓ rs w) o) (gluedC0 (foldsC ℓ rs σ) o.lam o.c) o.s o.v
  | _, ℓ, .mid M rest, w, σ =>
    roundsP I M.g ℓ >>= fun rs ↦
    tailP M.L I M.ht M.wd M.i M.gO M.gQ (M.vals rs) >>= fun o ↦
    ladPQP I rest (M.wGlue (wFolds WI1 ℓ rs w) o) (gluedC (foldsC ℓ rs σ) o.y o.lam o.c)

end Lad

/-! ## Part III. Hypotheses, `Spec` proofs, and backward extraction over `E2` -/
section Sound
open scoped NNReal
variable {WI1 WI2 : WtIface E2} (εmax : ℝ≥0∞)

noncomputable def kReadSpec {Inv : List (ℕ × ℕ × Word) → Prop} {T : ℝ≥0∞} (hT : T ≤ εmax) :
    Spec Lvm6.K.kRead (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax 0 T :=
  (Spec.readE (Post := fun _ h ↦ Inv (commits h))
      (fun h₀ x hI ↦ by rwa [commits_append_read]) hT).bind' fun x ↦
    Spec.ret (Post := fun (_ : K) h ↦ Inv (commits h)) (x.limb 0)

noncomputable def kReadsSpec {Inv : List (ℕ × ℕ × Word) → Prop} {T : ℝ≥0∞} (hT : T ≤ εmax)
    (h0 : (0 : ℝ≥0∞) ≤ εmax) :
    (k : ℕ) → Spec (Lvm6.K.kReads k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax
      (if k = 0 then T else 0) T
  | 0 => Spec.ret (Post := fun (_ : List K) h ↦ Inv (commits h)) []
  | k + 1 => by
    refine ((kReadSpec εmax (Inv := Inv) (T := if k = 0 then T else 0) ?_).bind' fun x ↦
      (kReadsSpec hT h0 k).bind' fun xs ↦
        Spec.ret (Post := fun (_ : List K) h ↦ Inv (commits h)) (x :: xs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
    split_ifs
    · exact hT
    · exact h0

noncomputable def requireSpec {Inv : List (ℕ × ℕ × Word) → Prop} (c : Prop) [Decidable c] :
    Spec (VerifierProgram.require c) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h) ∧ c) εmax 0 0 := by
  by_cases hc : c
  · rw [VerifierProgram.require, if_pos hc]
    exact (Spec.ret (Post := fun _ h ↦ Inv (commits h) ∧ c) ()).mono
      (fun h hI ↦ ⟨hI, hc⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · rw [VerifierProgram.require, if_neg hc]
    exact Spec.fail

def InnerSpec {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) : Prop :=
  ∀ w σ s v, V.WOK w → Nonempty (Spec (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ SmpGood V.N (V.word (commits h₀)) s ∧
      PinViol V.N (V.word (commits h₀)) s v (WI2.den w) σ)
    (fun b h₀ ↦ (commits h₀).length = V.i + 1 ∧ SmpGood V.N (V.word (commits h₀)) s ∧
      V.N.adm b ∧ ∀ D P, V.N.nm (V.word (commits h₀)) s v = some (D, P) → ¬ V.N.ClF b D P)
    εmax 0 0)

def InnerSpecU {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) : Prop :=
  ∀ w σ s v, Nonempty (Spec (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1)
    (fun b h₀ ↦ (commits h₀).length = V.i + 1 ∧ V.N.adm b ∧
      (V.WOK w → ∀ D P, V.N.nm (V.word (commits h₀)) s v = some (D, P) →
        V.N.ClF b D P → WI2.den w (V.N.rd D P) = σ))
    εmax 0 0)

structure FinOKPQ {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) : Prop where
  hgγ : V.gγ ≤ 64
  hgq : V.gq ≤ 64
  hsmp : SmpCount V.N
  heγ : eSmp E2 V.gγ V.N.kg V.N.Nγ < 1
  heγT : eSmp E2 V.gγ V.N.kg V.N.Nγ ≤ εmax
  hinner : InnerSpec εmax V
  hinnerU : InnerSpecU εmax V
  heq : eTerm V.gq V.t n V.N.Θ < 1
  heqT : eTerm V.gq V.t n V.N.Θ ≤ εmax
  hread : ∀ h, (commits h).length = V.i + 1 → ∀ s v b γ ps rows,
    answer h V.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      V.pv s v b γ ps rows = fun k ↦ V.N.qw (V.word (commits h)) s v b γ (ps k)

structure MidOKPQ {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI1 WI2 n ℓ n' ℓ' ks)
    (V : FinPQ WI2 n' ℓ' ks) (a : ℕ) : Prop where
  hg : M.g ≤ 64
  hgs : M.gs ≤ 64
  hgQ : M.gQ ≤ 64
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card E2) n M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRound E2 M.g (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRound E2 M.g (M.par s) ≤ εmax
  hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1
  hread : ∀ h, (commits h).length = M.i + 2 → ∀ rs hi ps rows,
    answer h M.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      M.vals rs hi ps rows = qVals M.L (foldsQ M.L.dom ℓ rs (M.word (commits h))) hi ps
  hstab : ∀ cs c, cs.length = M.i + 1 → M.word (cs ++ [c]) = M.word cs
  hes : eSmp E2 M.gs ks V.N.N₁ < 1
  hesT : eSmp E2 M.gs ks V.N.N₁ ≤ εmax
  heQ : eQry M.L M.gQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  heQT : eQry M.L M.gQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  hi' : V.i = M.i + 1
  hdom' : V.N.dom = M.L.dom'
  hd' : V.N.d ≤ M.L.d'
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI1.den (wFolds WI1 ℓ rs w) (M.L.hp hi) = 0
  hglue : ∀ w, M.WOK w → ∀ rs o, V.WOK (M.wGlue (wFolds WI1 ℓ rs w) o)
  den_wGlue : ∀ w, M.WOK w → ∀ rs o,
    WI2.den (M.wGlue (wFolds WI1 ℓ rs w) o) = glued0 M.L (WI1.den (wFolds WI1 ℓ rs w)) o.lam o.ps

def LadOKPQ : {n ℓ : ℕ} → LadPQ E2 WI1 WI2 n ℓ → ℕ → Prop
  | _, _, .last2 M V, a => MidOKPQ εmax M V a ∧ FinOKPQ εmax V
  | _, _, .mid M rest, a =>
      MidOK chalE2 εmax M a rest.i rest.dom rest.d rest.WOK ∧ LadOKPQ rest M.A'

def FinSemPQ {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) (w : WI2.Wt (0 + ℓ)) (σ : E2)
    (s : Fin (ks + 1) → E2) (v : List E2) (cs : List (ℕ × ℕ × Word)) (l : List Ev) : Prop :=
  ∃ b l₁ l₂, l = l₁ ++ l₂ ∧ (V.inner w σ s v).after l₁ = some (.ret b) ∧ V.N.adm b ∧
    (V.WOK w → ∀ D P, V.N.nm (V.word (cs.take (V.i + 1))) s v = some (D, P) →
      V.N.ClF b D P → WI2.den w (V.N.rd D P) = σ) ∧
    ∃ γv l₃ l₄, l₂ = l₃ ++ l₄ ∧ (chalE2.grp V.gγ V.N.kg).after l₃ = some (.ret γv) ∧
      (SmpGood V.N (V.word (cs.take (V.i + 1))) s →
        GammaGood V.N (V.word (cs.take (V.i + 1))) s v b (gv γv)) ∧
      ∃ rv l₅ l₆, l₄ = l₅ ++ l₆ ∧ (Lvm6.K.kReads V.N.nr).after l₅ = some (.ret rv) ∧
        V.N.respOK rv = true ∧
        V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv)
          (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card

def TailFactsPQ {n n' ℓ' ks : ℕ} (L : TailIface E2 n n' (0 + ℓ')) (V : FinPQ WI2 n' ℓ' ks)
    (f : Wd E2 n 0) (g : Wd E2 n' (0 + ℓ')) (W : Tup E2 0 →ₗ[E2] E2) (σ : E2) (A : ℕ)
    (o : TailOutPQ E2 ks L.t n) : Prop :=
  SmpGood V.N g o.s ∧
    ∀ D P, V.N.nm g o.s o.v = some (D, P) → TailBackPQ L f W σ A o.hi (V.N.rd D P) o.ps o.lam o.c

def OpenSemPQ : {n ℓ : ℕ} → LadPQ E2 WI1 WI2 n ℓ → WI1.Wt (0 + ℓ) → E2 → ℕ →
    List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .last2 M V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsP chalE2 M.g ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI1.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧
        (tailPQ M.L chalE2 _ V.N.na M.ht M.wd M.i M.gs M.gQ V.N.smpOK (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (V.word (cs.take (V.i + 1)))
          (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) o ∧
        FinSemPQ V (M.wGlue (wFolds WI1 ℓ rs w) o) (gluedC0 (foldsC ℓ rs σ) o.lam o.c) o.s o.v cs l₄
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsP chalE2 M.g ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI1.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧
        (tailP M.L chalE2 M.ht M.wd M.i M.gO M.gQ (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (rest.i + 1)))
          (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemPQ rest (M.wGlue (wFolds WI1 ℓ rs w) o) (gluedC (foldsC ℓ rs σ) o.y o.lam o.c) M.A' cs l₄

theorem finSemRead {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) {w : WI2.Wt (0 + ℓ)} {σ : E2}
    {s : Fin (ks + 1) → E2} {v : List E2} {cs : List (ℕ × ℕ × Word)} {l : List Ev}
    (hw : V.WOK w) (hsmp : SmpGood V.N (V.word (cs.take (V.i + 1))) s)
    (hf : FinSemPQ V w σ s v cs l) :
    ∃ b γv rv, V.N.respOK rv = true ∧
      V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card ∧
      ∀ S, S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv)) →
      S.card = V.N.Θ → ∃ D P, V.N.nm (V.word (cs.take (V.i + 1))) s v = some (D, P) ∧ D.Monic ∧
        PinBounds V.N.dc V.N.r₀ D P ∧ WI2.den w (V.N.rd D P) = σ ∧
        (∃ χ ∈ V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S, χ ≠ 0) ∧
        ∀ χ ∈ V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S, IsMul χ D P := by
  obtain ⟨b, -, -, -, -, -, hcl, γv, -, -, -, -, hgam, rv, -, -, -, -, hok, hcard⟩ := hf
  refine ⟨b, γv, rv, hok, hcard, fun S hsub hSc ↦ ?_⟩
  obtain ⟨D, P, hnm, hclf, -, hnz, hmul⟩ := hgam hsmp rv hok S hsub hSc
  obtain ⟨hD, hPB⟩ := V.N.nm_bd _ _ _ _ _ hnm
  exact ⟨D, P, hnm, hD, hPB, hcl hw D P hnm hclf, hnz, hmul⟩

private theorem list_split_last {α : Type*} (l : List α) (k : ℕ) (h : l.length = k + 1) :
    ∃ c, l = l.take k ++ [c] := by
  have hdl : (l.drop k).length = 1 := by simp [h]
  cases hd : l.drop k with
  | nil => simp [hd] at hdl
  | cons c cs =>
    cases cs with
    | nil => exact ⟨c, by rw [← hd, List.take_append_drop]⟩
    | cons _ _ => simp [hd] at hdl

theorem openBackPQ : ∀ {n ℓ : ℕ} (lad : LadPQ E2 WI1 WI2 n ℓ) (a : ℕ), LadOKPQ εmax lad a →
    ∀ (w : WI1.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × Word)) (l : List Ev), lad.WOK w →
      OpenSemPQ lad w σ a cs l →
      ∃ U : Tup E2 (0 + ℓ), DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (cs.take (lad.i + 1)))).card ∧
        WI1.den w U = σ
  | _, ℓ, .last2 M V, a, hok, w, σ, cs, l, hw, hs => by
    obtain ⟨hM, _⟩ := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, o, l₃, l₄, -, -, htf, hfin⟩ := hs
    obtain ⟨hsmp, htb⟩ := htf
    have hw2 : V.WOK (M.wGlue (wFolds WI1 ℓ rs w) o) := hM.hglue w hw rs o
    obtain ⟨b, γv, rv, -, hcard, hS⟩ := finSemRead V hw2 hsmp hfin
    obtain ⟨S, hsub, hSc⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨D, P, hnm, -, hPB, hcl, -, -⟩ := hS S hsub hSc
    have hdegU : DegLE M.L.d' (V.N.rd D P) := fun r ↦ (V.N.rd_deg D P hPB r).trans hM.hd'
    rw [hM.den_wGlue w hw rs o] at hcl
    obtain ⟨hW, hA⟩ := htb D P hnm hcl
    have hWc : WI1.den (wFolds WI1 ℓ rs w) (M.L.cand o.hi (V.N.rd D P)) = foldsC ℓ rs σ := by
      simp only [TailIface.cand, map_add, hM.hWH w hw rs o.hi, add_zero, hW]
    rw [den_wFolds] at hWc
    exact roundsBack M.L.dom ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI1.den w) σ a hG
      hM.hchain hM.ha (M.L.cand o.hi (V.N.rd D P)) (M.L.cand_deg (V.N.rd D P) o.hi hdegU) hA hWc
  | _, ℓ, .mid M rest, a, hok, w, σ, cs, l, hw, hs => by
    obtain ⟨h, hrest⟩ := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, o, l₃, l₄, -, -, htf, hs'⟩ := hs
    obtain ⟨-, htb, hc⟩ := htf
    obtain ⟨U, hU, hUa, hUw⟩ := openBackPQ rest M.A' hrest _ _ cs l₄ (h.hglue w hw rs o) hs'
    rw [h.den_wGlue w hw rs o, hc] at hUw
    rw [h.hdom'] at hUa
    rw [h.hd'] at hU
    obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
    have hq0 := congrFun hq 0
    simp only [coefQ, Fin.cons_zero, Pi.zero_apply] at hq0
    have hWc : WI1.den (wFolds WI1 ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
      rw [TailIface.cand, map_add, h.hWH w hw rs o.hi, add_zero]
      exact sub_eq_zero.mp hq0
    rw [den_wFolds] at hWc
    exact roundsBack M.L.dom ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI1.den w) σ a hG
      h.hchain h.ha (M.L.cand o.hi U) (M.L.cand_deg U o.hi hU) hA hWc

open Classical in
theorem grpE_le_eSmp {k : ℕ} (g : ℕ) (P : (Fin (k + 1) → E2) → Prop) {Nb : ℝ≥0∞}
    (hcard : ((univ.filter P).card : ℝ≥0∞) ≤ Nb) :
    grpE E2 g k P ≤ eSmp E2 g k Nb := by
  rw [grpE, eSmp, mul_div_assoc]
  gcongr

/-- **PROVED (N3 doom)**: `finSpecPQ` — from a good sample and a doomed named fraction, `finPQP` rejects. -/
noncomputable def finSpecPQ {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) (hok : FinOKPQ εmax V)
    (w : WI2.Wt (0 + ℓ)) (hw : V.WOK w) (σ : E2) (s : Fin (ks + 1) → E2) (v : List E2) :
    Spec (finPQP chalE2 V w σ s v)
      (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ SmpGood V.N (V.word (commits h₀)) s ∧
        PinViol V.N (V.word (commits h₀)) s v (WI2.den w) σ)
      (fun b _ ↦ b = false) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  unfold finPQP termPQ
  refine (Classical.choice (hok.hinner w σ s v hw)).bind' fun b ↦ ?_
  let Inv : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = V.i + 1 ∧ SmpGood V.N (V.word cs) s ∧ V.N.adm b ∧
      ∀ D P, V.N.nm (V.word cs) s v = some (D, P) → ¬ V.N.ClF b D P
  refine ((chalE2.grpSpec V.gγ V.N.kg hok.hgγ Inv
    (fun γ cs ↦ Inv cs ∧ GammaGood V.N (V.word cs) s v b γ)
    (eSmp E2 V.gγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heγT le_rfl le_rfl).bind' fun γv ↦ ?_
  · refine grpE_le_eSmp V.gγ _ ?_
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun γ hγ ↦ ?_)) (hI.2.1 v b hI.2.2.1)
    simp only [mem_filter, mem_univ, true_and] at hγ ⊢
    exact fun hg ↦ hγ ⟨hI, hg⟩
  let Inv2 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ Inv cs ∧ GammaGood V.N (V.word cs) s v b (gv γv)
  refine ((kReadsSpec εmax (Inv := Inv2) (T := 0) h0 h0 V.N.nr).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun rv ↦ ?_
  refine (requireSpec εmax (Inv := Inv2) (V.N.respOK rv = true)).bind' fun _ ↦ ?_
  let Inv3 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ Inv2 cs ∧ V.N.respOK rv = true
  refine (chalE2.sepSpec Inv3 εmax 0).bind' fun _ ↦ ?_
  have hlt : ∀ cs, Inv3 cs →
      (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv))).card ≤ V.N.Θ - 1 := by
    intro cs ⟨⟨hI, hgam⟩, hok_rv⟩
    by_contra hge
    have hge' : V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv))).card := by omega
    obtain ⟨S, hsub, hSc⟩ := Finset.exists_subset_card_eq hge'
    obtain ⟨D, P, hnm, hclf, -⟩ := hgam rv hok_rv S hsub hSc
    exact hI.2.2.2 D P hnm hclf
  let GoodQ : (Fin (V.kq + 1) → E2) → List (ℕ × ℕ × Word) → Prop := fun u cs ↦
    Inv3 cs ∧ ∃ k, V.pos u k ∉ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv))
  refine ((chalE2.grpSpec V.gq V.kq hok.hgq Inv3 GoodQ (eTerm V.gq V.t n V.N.Θ) hok.heq
    fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heqT le_rfl le_rfl).bind' fun qv ↦ ?_
  · rw [grpE, eTerm]
    set S := agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv))
    have hq0 : (Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) ≠ 0 := pow_ne_zero _ (by simp)
    have hqt : (Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ V.gq * ((Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) *
              (((V.N.Θ - 1 : ℕ) : ℝ≥0∞) / n) ^ V.t) / (Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) := by
            gcongr
            refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := univ.filter fun u ↦ ∀ k, V.pos u k ∈ S)
              fun u hu ↦ ?_)) ((V.card_pos S).trans (by gcongr; exact hlt cs hI))
            simp only [mem_filter, mem_univ, true_and] at hu ⊢
            intro k; by_contra hk; exact hu ⟨hI, k, hk⟩
      _ = (2 : ℝ≥0∞)⁻¹ ^ V.gq * (((V.N.Θ - 1 : ℕ) : ℝ≥0∞) / n) ^ V.t := by
            rw [mul_comm ((Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1)), ← mul_assoc,
              ENNReal.mul_div_cancel_right hq0 hqt]
  set ps := V.pos (gv qv)
  let PostQ : List (List K) → List Ev → Prop := fun rows h ↦
    GoodQ (gv qv) (commits h) ∧
      V.pv s v b (gv γv) ps rows = fun k ↦ V.N.qw (V.word (commits h)) s v b (gv γv) (ps k)
  refine ((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ GoodQ (gv qv) (commits h)) (Post := PostQ) (T := 0) (noMv_queryP _ _).noMove
    (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind'
    fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hok.hread h₀ hP.1.1.1.1 s v b (gv γv) ps rows hans
      have hpost : PostQ rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [PostQ, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite
    (fun hc ↦ (Spec.ret (Post := fun _ _ ↦ False) true).mono (fun h hp ↦ by
      obtain ⟨⟨-, k, hk⟩, hread⟩ := hp
      have hck := hc k
      rw [hread] at hck
      exact absurd (mem_filter.2 ⟨mem_univ (ps k), hck.symm⟩) hk) (fun _ _ h ↦ h.elim) le_rfl le_rfl le_rfl)
    (fun _ ↦ Spec.fail)

/-- **PROVED (N3 unconditional)**: `finSpecUPQ` — on acceptance, `FinSemPQ` holds on `h.drop N`. -/
noncomputable def finSpecUPQ {n ℓ ks : ℕ} (V : FinPQ WI2 n ℓ ks) (hok : FinOKPQ εmax V)
    (w : WI2.Wt (0 + ℓ)) (σ : E2) (s : Fin (ks + 1) → E2) (v : List E2) (N : ℕ) :
    Spec (finPQP chalE2 V w σ s v)
      (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ h₀.length = N)
      (fun b h ↦ b = true → FinSemPQ V w σ s v (commits h) (h.drop N)) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  unfold finPQP termPQ
  refine ((Classical.choice (hok.hinnerU w σ s v)).runRec N).bind' fun b ↦ Spec.atLen fun N₁ ↦ ?_
  let J1 : List Ev → Prop := fun h ↦
    V.i + 1 ≤ (commits h).length ∧ V.N.adm b ∧
      (V.WOK w → ∀ D P, V.N.nm (V.word ((commits h).take (V.i + 1))) s v = some (D, P) →
        V.N.ClF b D P → WI2.den w (V.N.rd D P) = σ) ∧
      RunAt (V.inner w σ s v) N N₁ b h
  have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, hj.2.1, by
    rw [take_commits_append hj.1 l]; exact hj.2.2.1, hj.2.2.2.append l⟩
  let Inv1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧ V.N.adm b
  let GoodG : (Fin (V.N.kg + 1) → E2) → List (ℕ × ℕ × Word) → Prop := fun γ cs ↦
    Inv1 cs ∧ (SmpGood V.N (V.word cs) s → GammaGood V.N (V.word cs) s v b γ)
  refine ((((chalE2.grpSpec V.gγ V.N.kg hok.hgγ Inv1 GoodG (eSmp E2 V.gγ V.N.kg V.N.Nγ) hok.heγ
    fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heγT le_rfl le_rfl).runRec N₁).frameAll
    J1 hJ1 |>.mono (fun h hp ↦ ⟨⟨⟨hp.1.1.1, hp.1.1.2.1⟩, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.1, by
      rw [List.take_of_length_le (le_of_eq hp.1.1.1)]; exact hp.1.1.2.2, by
      rw [← hp.2]; exact hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γv ↦ Spec.atLen fun N₂ ↦ ?_
  · refine grpE_le_eSmp V.gγ _ ?_
    by_cases hsmp : SmpGood V.N (V.word cs) s
    · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun γ hγ ↦ ?_)) (hsmp v b hI.2)
      simp only [mem_filter, mem_univ, true_and] at hγ ⊢
      exact fun hg ↦ hγ ⟨hI, fun _ ↦ hg⟩
    · have hc0 : ∀ inst, (@Finset.filter _ (fun u ↦ ¬ GoodG u cs) inst univ).card = 0 := fun _ ↦
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ ↦ by simp [GoodG, hI, hsmp])
      rw [hc0 _, Nat.cast_zero]; exact bot_le
  let J2 : List Ev → Prop := fun h ↦
    J1 h ∧ RunAt (chalE2.grp V.gγ V.N.kg) N₁ N₂ γv h ∧
      (SmpGood V.N (V.word ((commits h).take (V.i + 1))) s →
        GammaGood V.N (V.word ((commits h).take (V.i + 1))) s v b (gv γv))
  have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.1.append l, by
    rw [take_commits_append hj.1.1 l]; exact hj.2.2⟩
  refine (((((kReadsSpec εmax (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.N.nr).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₂).frameAll
    J2 hJ2).mono (fun h hp ↦ ⟨⟨hp.1.1.1.1.1, hp.2⟩, hp.1.2, by rw [← hp.2]; exact hp.1.1.2, by
      rw [List.take_of_length_le (le_of_eq hp.1.1.1.1.1)]; exact hp.1.1.1.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦ Spec.atLen fun N₃ ↦ ?_
  let J3 : List Ev → Prop := fun h ↦ J2 h ∧ RunAt (Lvm6.K.kReads V.N.nr) N₂ N₃ rv h
  have hJ3 : ∀ h l, J3 h → J3 (h ++ l) := fun h l hj ↦ ⟨hJ2 h l hj.1, hj.2.append l⟩
  refine (((requireSpec εmax (Inv := fun cs ↦ cs.length = V.i + 1) (V.N.respOK rv = true)).frameAll
    J3 hJ3).mono (fun h hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  let Inv3 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧ V.N.respOK rv = true
  refine ((chalE2.sepSpec Inv3 εmax 0).frameAll J3 hJ3).bind' fun _ ↦ ?_
  let GoodQ : (Fin (V.kq + 1) → E2) → List (ℕ × ℕ × Word) → Prop := fun u cs ↦
    Inv3 cs ∧ (V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv))).card ∨
      ∃ k, V.pos u k ∉ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv)))
  refine (((chalE2.grpSpec V.gq V.kq hok.hgq Inv3 GoodQ (eTerm V.gq V.t n V.N.Θ) hok.heq
    fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heqT le_rfl le_rfl).frameAll
    J3 hJ3).bind' fun qv ↦ ?_
  · rw [grpE, eTerm]
    set S := agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word cs) s v b (gv γv))
    by_cases hge : V.N.Θ ≤ S.card
    · have hc0 : ∀ inst, (@Finset.filter _ (fun u ↦ ¬ GoodQ u cs) inst univ).card = 0 := fun _ ↦
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ ↦ by simp [GoodQ, hI, S, hge])
      rw [hc0 _, Nat.cast_zero, mul_zero, ENNReal.zero_div]; exact bot_le
    · have hlt : S.card ≤ V.N.Θ - 1 := by omega
      have hq0 : (Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) ≠ 0 := pow_ne_zero _ (by simp)
      have hqt : (Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ V.gq * ((Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) *
                (((V.N.Θ - 1 : ℕ) : ℝ≥0∞) / n) ^ V.t) / (Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1) := by
              gcongr
              refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := univ.filter fun u ↦ ∀ k, V.pos u k ∈ S)
                fun u hu ↦ ?_)) ((V.card_pos S).trans (by gcongr))
              simp only [mem_filter, mem_univ, true_and] at hu ⊢
              intro k; by_contra hk; exact hu ⟨hI, Or.inr ⟨k, hk⟩⟩
        _ = (2 : ℝ≥0∞)⁻¹ ^ V.gq * (((V.N.Θ - 1 : ℕ) : ℝ≥0∞) / n) ^ V.t := by
              rw [mul_comm ((Fintype.card E2 : ℝ≥0∞) ^ (V.kq + 1)), ← mul_assoc,
                ENNReal.mul_div_cancel_right hq0 hqt]
  set ps := V.pos (gv qv)
  let PostQ : List (List K) → List Ev → Prop := fun rows h ↦
    GoodQ (gv qv) (commits h) ∧
      V.pv s v b (gv γv) ps rows = fun k ↦ V.N.qw (V.word (commits h)) s v b (gv γv) (ps k)
  refine (((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ GoodQ (gv qv) (commits h)) (Post := PostQ) (T := 0) (noMv_queryP _ _).noMove
    (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).frameAll
    J3 hJ3).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hok.hread h₀ hP.1.1 s v b (gv γv) ps rows hans
      have hpost : PostQ rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [PostQ, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite
    (fun hc ↦ (Spec.ret true).mono (fun h hp _ ↦ by
      obtain ⟨⟨⟨hI3, hdisj⟩, hread⟩, ⟨⟨⟨hIlen, hadm, hcl, hr1⟩, hr2, hgam⟩, hr3⟩⟩ := hp
      have hcard : V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv)
          (V.N.qw (V.word ((commits h).take (V.i + 1))) s v b (gv γv))).card := by
        rw [List.take_of_length_le (le_of_eq hI3.1)]
        rcases hdisj with hge | ⟨k, hk⟩
        · exact hge
        · have hck := hc k
          rw [hread] at hck
          exact absurd (mem_filter.2 ⟨mem_univ (ps k), hck.symm⟩) hk
      obtain ⟨hs1, ha1⟩ := split_runs hr1
      obtain ⟨hs2, ha2⟩ := split_runs hr2
      obtain ⟨hs3, ha3⟩ := split_runs hr3
      exact ⟨b, _, _, hs1, ha1, hadm, hcl, γv, _, _, hs2, ha2, hgam, rv, _, _, hs3, ha3, hI3.2, hcard⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
    (fun _ ↦ Spec.fail)

/-- **PROVED (N0 unconditional)**: `tailSpecUPQ` — `tailPQ` establishes `TailFactsPQ` unconditionally. -/
noncomputable def tailSpecUPQ {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI1 WI2 n ℓ n' ℓ' ks)
    (V : FinPQ WI2 n' ℓ' ks) (a : ℕ) (hM : MidOKPQ εmax M V a) (hsmp : SmpCount V.N)
    (w : WI1.Wt (0 + ℓ)) (rs : List (Rnd E2)) (σ : E2) :
    Spec (tailPQ M.L chalE2 ks V.N.na M.ht M.wd M.i M.gs M.gQ V.N.smpOK (M.vals rs))
      (fun h ↦ (commits h).length = M.i + 1)
      (fun o h ↦ (commits h).length = M.i + 2 ∧
        TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word (commits h))) (V.word (commits h))
          (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) o)
      εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  let A := aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = M.i + 2
  unfold tailPQ
  refine ((readFsSpec chalE2 (Inv := fun cs ↦ cs.length = M.i + 1) (T := 0) h0 h0 M.L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (chalE2.sepSpec (fun cs ↦ cs.length = M.i + 1) εmax 0).bind' fun _ ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) M.ht M.wd
    (fun h₀ word hP _ ↦ by rw [commits_append_commit]; simp [D1, hP]) h0).bind' fun _ ↦ ?_
  refine (chalE2.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
  let GoodS : (Fin (ks + 1) → E2) → List (ℕ × ℕ × Word) → Prop := fun s cs ↦
    D1 cs ∧ (V.N.smpOK s = true → SmpGood V.N (V.word cs) s)
  refine ((chalE2.grpSpec M.gs ks hM.hgs D1 GoodS (eSmp E2 M.gs ks V.N.N₁) hM.hes
    fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hM.hesT le_rfl le_rfl).bind' fun sv ↦ ?_
  · refine grpE_le_eSmp M.gs _ ?_
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun s hs ↦ ?_)) (hsmp (V.word cs))
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    by_contra h
    exact hs ⟨hI, fun hok ↦ by by_contra hng; exact h ⟨hok, hng⟩⟩
  refine (requireSpec εmax (Inv := GoodS (gv sv)) (V.N.smpOK (gv sv) = true)).bind' fun _ ↦ ?_
  let InvS : List (ℕ × ℕ × Word) → Prop := fun cs ↦ D1 cs ∧ SmpGood V.N (V.word cs) (gv sv)
  refine ((readFsSpec chalE2 (Inv := InvS) (T := 0) h0 h0 V.N.na).mono
    (fun h hp ↦ ⟨hp.1.1, hp.1.2 hp.2⟩) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind'
    fun v ↦ ?_
  refine (chalE2.sepSpec InvS εmax 0).bind' fun _ ↦ ?_
  let cur := fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)
  let GoodQ : (Fin (M.L.kq + 2) → E2) → List (ℕ × ℕ × Word) → Prop := fun u cs ↦
    InvS cs ∧ ∀ D P, V.N.nm (V.word cs) (gv sv) v = some (D, P) →
      TailBackPQ M.L (cur cs) (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) A hi
        (V.N.rd D P) (M.L.pos (Fin.init u)) (u (Fin.last _)) (qVals M.L (cur cs) hi (M.L.pos (Fin.init u)))
  refine ((chalE2.grpSpec M.gQ (M.L.kq + 1) hM.hgQ InvS GoodQ (eQry M.L M.gQ 1 A) hM.heQ
    fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hM.heQT le_rfl le_rfl).bind' fun qv ↦ ?_
  · cases hnm : V.N.nm (V.word cs) (gv sv) v with
    | none =>
      rw [grpE]
      have hc0 : ∀ inst, (@Finset.filter _ (fun u ↦ ¬ GoodQ u cs) inst univ).card = 0 := fun _ ↦
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ ↦ by simp [GoodQ, hI, hnm])
      rw [hc0 _, Nat.cast_zero, mul_zero, ENNReal.zero_div]; exact bot_le
    | some DP =>
      rcases DP with ⟨D, P⟩
      refine le_trans ?_ (grpE_tbadPQ_le M.L M.gQ (cur cs) (WI1.den (wFolds WI1 ℓ rs w))
        (foldsC ℓ rs σ) A hi (V.N.rd D P))
      rw [grpE, grpE]
      refine ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun u hu ↦ ?_)) bot_le) _
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      intro htb
      refine hu ⟨hI, fun D' P' h' ↦ ?_⟩
      rw [hnm] at h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact htb
  have hpos_eq : qPos M.L qv = M.L.pos (Fin.init (gv (k := M.L.kq + 2) qv)) := rfl
  have hlam_eq : qLam M.L qv = gv (k := M.L.kq + 2) qv (Fin.last _) := rfl
  let PostR : List (List K) → List Ev → Prop := fun rows h ↦
    GoodQ (gv qv) (commits h) ∧
      M.vals rs hi (qPos M.L qv) rows = qVals M.L (cur (commits h)) hi (qPos M.L qv)
  refine ((Spec.ofNoMove (p := queryOpenings M.i (List.ofFn fun k ↦ (qPos M.L qv k : ℕ)))
    (Pre := fun h ↦ GoodQ (gv qv) (commits h)) (Post := PostR) (T := 0) (noMv_queryP _ _).noMove
    (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind'
    fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hM.hread h₀ hP.1.1 rs hi (qPos M.L qv) rows hans
      have hpost : PostR rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [PostR, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine (Spec.ret _).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨⟨⟨hD1, hsmp'⟩, htb⟩, hval⟩ := hp
  refine ⟨hD1, hsmp', fun D P hnm ↦ ?_⟩
  have h1 := htb D P hnm
  rwa [← hpos_eq, ← hlam_eq, ← hval] at h1

/-- **PROVED (N0 doom)**: `tailSpecPQ` — from `TViol` at level 1, `tailPQ` yields `SmpGood ∧ PinViol`. -/
noncomputable def tailSpecPQ {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ WI1 WI2 n ℓ n' ℓ' ks)
    (V : FinPQ WI2 n' ℓ' ks) (a : ℕ) (hM : MidOKPQ εmax M V a) (hsmp : SmpCount V.N)
    (w : WI1.Wt (0 + ℓ)) (hw : M.WOK w) (rs : List (Rnd E2)) (σ : E2) :
    Spec (tailPQ M.L chalE2 ks V.N.na M.ht M.wd M.i M.gs M.gQ V.N.smpOK (M.vals rs))
      (fun h ↦ (commits h).length = M.i + 1 ∧
        TViol M.L.dom (foldsQ M.L.dom ℓ rs (M.word (commits h))) (WI1.den (wFolds WI1 ℓ rs w))
          (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.L.d (fun _ ↦ True))
      (fun o h ↦ (commits h).length = V.i + 1 ∧
        SmpGood V.N (V.word (commits h)) o.s ∧
        PinViol V.N (V.word (commits h)) o.s o.v (WI2.den (M.wGlue (wFolds WI1 ℓ rs w) o))
          (gluedC0 (foldsC ℓ rs σ) o.lam o.c)) εmax 0 0 := by
  let A := aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  let J : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧
    TViol M.L.dom (foldsQ M.L.dom ℓ rs (M.word ((commits h).take (M.i + 1))))
      (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) A M.L.d (fun _ ↦ True)
  have hJ : ∀ h l, J h → J (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
    rw [take_commits_append hj.1 l]; exact hj.2⟩
  refine ((tailSpecUPQ εmax M V a hM hsmp w rs σ).frameAll J hJ).mono
    (fun h hp ↦ ⟨hp.1, le_of_eq hp.1.symm, by rw [List.take_of_length_le (le_of_eq hp.1)]; exact hp.2⟩)
    (fun o h hp ↦ ?_) le_rfl le_rfl le_rfl
  obtain ⟨⟨hD1, hsmp', htb⟩, -, hviol⟩ := hp
  have hword : M.word (commits h) = M.word ((commits h).take (M.i + 1)) := by
    obtain ⟨c, hc⟩ := list_split_last (commits h) (M.i + 1) hD1
    conv_lhs => rw [hc]
    exact hM.hstab _ c (by simp [hD1])
  refine ⟨by rw [hM.hi', hD1], hsmp', fun D P hnm hcl ↦ ?_⟩
  rw [hM.den_wGlue w hw rs o] at hcl
  obtain ⟨hW, hA⟩ := htb D P hnm hcl
  obtain ⟨-, hPB⟩ := V.N.nm_bd _ _ _ _ _ hnm
  have hdeg : DegLE M.L.d (M.L.cand o.hi (V.N.rd D P)) :=
    M.L.cand_deg _ _ (fun r ↦ (V.N.rd_deg D P hPB r).trans hM.hd')
  have hWc : WI1.den (wFolds WI1 ℓ rs w) (M.L.cand o.hi (V.N.rd D P)) = foldsC ℓ rs σ := by
    simp only [TailIface.cand, map_add, hM.hWH w hw rs o.hi, add_zero, hW]
  rw [hword] at hA
  exact hviol (M.L.cand o.hi (V.N.rd D P)) hdeg hA trivial hWc

/-- **PROVED**: `ladSpecPQ` (doom spec for the full `LadPQ` ladder). -/
noncomputable def ladSpecPQ : {n ℓ : ℕ} → (lad : LadPQ E2 WI1 WI2 n ℓ) → (a : ℕ) → LadOKPQ εmax lad a →
    (w : WI1.Wt (0 + ℓ)) → lad.WOK w → (σ : E2) →
    Spec (ladPQP chalE2 lad w σ)
      (fun h ↦ (commits h).length = lad.i + 1 ∧
        TViol lad.dom (lad.word (commits h)) (WI1.den w) σ a lad.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0
  | _, ℓ, .last2 M V, a, hok, w, hw, σ => by
    obtain ⟨hM, hV⟩ := hok
    unfold ladPQP
    refine ((roundsSpecJ chalE2 M.L.dom (fun cs ↦ cs.length = M.i + 1) M.g hM.hg M.par ℓ M.t₀
      hM.hpar hM.he hM.heT hM.hchain M.word (WI1.den w) σ a hM.ha (fun _ _ ↦ True)).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
    refine ((tailSpecPQ εmax M V a hM hV.hsmp w hw rs σ).mono (fun _ hp ↦ ⟨hp.1, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
    exact finSpecPQ εmax V hV (M.wGlue (wFolds WI1 ℓ rs w) o) (hM.hglue w hw rs o)
      (gluedC0 (foldsC ℓ rs σ) o.lam o.c) o.s o.v
  | _, ℓ, .mid M rest, a, hok, w, hw, σ => by
    obtain ⟨h, hrest⟩ := hok
    unfold ladPQP
    refine ((roundsSpecJ chalE2 M.L.dom (fun cs ↦ cs.length = M.i + 1) M.g h.hg M.par ℓ M.t₀
      h.hpar h.he h.heT h.hchain M.word (WI1.den w) σ a h.ha (fun _ _ ↦ True)).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
    refine ((tailSpecJ M.L chalE2 M.ht M.wd M.i M.gO M.gQ h.hgO h.hgQ (M.vals rs) (fun _ ↦ True)
      (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI1.den (wFolds WI1 ℓ rs w))
      (h.hWH w hw rs) (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' (fun _ _ ↦ True)
      (fun cs c hl _ ↦ ⟨by rw [h.hstab cs c hl], rfl, trivial⟩)
      (fun h' hl _ ps rows hans hi ↦ h.hread rs h' hl ps rows hans hi) h.hgap h.heO h.heOT h.heQ
      h.heQT).mono (fun _ hp ↦ ⟨hp.1, trivial, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
    refine (ladSpecPQ rest M.A' hrest (M.wGlue (wFolds WI1 ℓ rs w) o) (h.hglue w hw rs o)
      (gluedC (foldsC ℓ rs σ) o.y o.lam o.c)).mono (fun hh hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    obtain ⟨⟨hl, -⟩, hT⟩ := hp
    refine ⟨by rw [hl, h.hi'], ?_⟩
    rw [h.den_wGlue w hw rs o, h.hdom', h.hd']
    exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial

/-- **PROVED**: `ladSpecUPQ` (unconditional spec for the full `LadPQ` ladder: acceptance gives `OpenSemPQ`). -/
noncomputable def ladSpecUPQ : {n ℓ : ℕ} → (lad : LadPQ E2 WI1 WI2 n ℓ) → (a : ℕ) → LadOKPQ εmax lad a →
    (w : WI1.Wt (0 + ℓ)) → (σ : E2) → (N : ℕ) →
    Spec (ladPQP chalE2 lad w σ)
      (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemPQ lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .last2 M V, a, hok, w, σ, N => by
    obtain ⟨hM, hV⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI1.den w) σ
    unfold ladPQP
    refine (((roundsSpecU chalE2 M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.g hM.hg M.par ℓ M.t₀
      hM.hpar hM.he hM.heT hM.hchain Qf (WI1.den w) σ a hM.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsP chalE2 M.g ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine ((((tailSpecUPQ εmax M V a hM hV.hsmp w rs σ).runRec N₁).frameAll J1 hJ1).mono
      (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦ Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun h ↦
      J1 h ∧ M.i + 2 ≤ (commits h).length ∧
        RunAt (tailPQ M.L chalE2 _ V.N.na M.ht M.wd M.i M.gs M.gQ V.N.smpOK (M.vals rs)) N₁ N₂ o h ∧
        TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word ((commits h).take (M.i + 1))))
          (V.word ((commits h).take (V.i + 1))) (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ)
          (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) o
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, le_commits_append hj.2.1 l,
      hj.2.2.1.append l, by
        rw [take_commits_append hj.1.1 l, take_commits_append (by rw [hM.hi']; exact hj.2.1) l]
        exact hj.2.2.2⟩
    refine ((finSpecUPQ εmax V hV (M.wGlue (wFolds WI1 ℓ rs w) o) (gluedC0 (foldsC ℓ rs σ) o.lam o.c)
      o.s o.v N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ?_) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    · have hlen : (commits hh).length = M.i + 2 := hp.1.1.1.1
      refine ⟨⟨by rw [hM.hi', hlen], hp.2⟩, hp.1.2, le_of_eq hlen.symm,
        by rw [← hp.2]; exact hp.1.1.2, ?_⟩
      have hw1 : M.word ((commits hh).take (M.i + 1)) = M.word (commits hh) := by
        obtain ⟨c, hc⟩ := list_split_last (commits hh) (M.i + 1) hlen
        conv_rhs => rw [hc]
        exact (hM.hstab _ c (by simp [hlen])).symm
      rw [hw1, List.take_of_length_le (by rw [hM.hi', hlen])]
      exact hp.1.1.1.2
    · obtain ⟨hfin, ⟨⟨-, hgd, hr1⟩, -, hr2, htf⟩⟩ := hp
      obtain ⟨hs1, ha1⟩ := split_runs hr1
      obtain ⟨hs2, ha2⟩ := split_runs hr2
      exact ⟨rs, _, _, hs1, ha1, hgd, o, _, _, hs2, ha2, htf, hfin hb⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, N => by
    obtain ⟨h, hrest⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI1.den w) σ
    unfold ladPQP
    refine (((roundsSpecU chalE2 M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.g h.hg M.par ℓ M.t₀
      h.hpar h.he h.heT h.hchain Qf (WI1.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun hh ↦ M.i + 1 ≤ (commits hh).length ∧ Gd rs (commits hh) ∧
      RunAt (roundsP chalE2 M.g ℓ) N N₁ rs hh
    have hJ1 : ∀ hh l, J1 hh → J1 (hh ++ l) := fun hh l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      obtain ⟨x, hx⟩ := list_split_last cs (M.i + 1) hl
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      conv_lhs => rw [hx]
      rw [h.hstab _ x hl1]
    refine ((((tailSpecU M.L chalE2 M.ht M.wd M.i M.gO M.gQ h.hgO h.hgQ (M.vals rs) cur nxt
      (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heQ h.heQT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts M.L (cur (commits hh)) (nxt (commits hh)) (WI1.den (wFolds WI1 ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP M.L chalE2 M.ht M.wd M.i M.gO M.gQ (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecUPQ rest M.A' hrest (M.wGlue (wFolds WI1 ℓ rs w) o)
      (gluedC (foldsC ℓ rs σ) o.y o.lam o.c) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hopen, ⟨⟨-, hgd, hr1⟩, -, htf, hr2⟩⟩ := hp
    obtain ⟨hs1, ha1⟩ := split_runs hr1
    obtain ⟨hs2, ha2⟩ := split_runs hr2
    have hi' : rest.i + 1 = M.i + 2 := by rw [h.hi']
    dsimp only [cur, nxt, Qf, A] at htf
    rw [← hi'] at htf
    exact ⟨rs, _, _, hs1, ha1, hgd, o, _, _, hs2, ha2, htf, hopen hb⟩

end Sound

/-! ## Part IV. `B32` Extractor Representation & Machine Layout (`mem6 = 2^31`) -/
section Machine
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X

/-- Novel-basis representation of a Level-2 tuple in `Subfield32.point` (`B32` novel basis). -/
def RepT_B32 {m : ℕ} (d : ℕ) (Tc : CT E2 m) (T : Tup E2 m) : Prop :=
  ∀ u, T u = ∑ x : Fin (d + 1), C (Tc u x) * novM Lvm6.Subfield32.point x

/-- Heap layout of `RepT_B32` at `L.colB` with stride `L.str`. -/
def RepAt_B32 {m : ℕ} (M : Mem) (L : LevelX) (d nO : ℕ) (T : Tup E2 m) : Prop :=
  ∃ Tc : CT E2 m, RepT_B32 d Tc T ∧
    ∀ u (i : Fin 2), 2 * LeanVM.Protocol.Whir.bitsToNat u + (i : ℕ) < nO → ∀ x < d + 1,
      rdK M (L.colB + L.str * (2 * LeanVM.Protocol.Whir.bitsToNat u + (i : ℕ)) + x) =
        basisE2.coord i (Tc u x)

/-- **Key L2→L1 extractor bridge**: from `RepAt_B32 M L2 d nO U` (`d = 514 < 1024`, `κ = 9`, `2^9 = 512`),
the first `512` `E2` coefficients stored in each of `L2`'s `16` lanes are `Subfield32.Deployed.lowMsgF 9 (U u)`,
which is literally `keyE 9 4 12 rfl U` (the input that `L1`'s `trM` copies into `L1`'s `ptK` novel basis!). -/
theorem lowMsgF_of_repAt_B32 {M : Mem} {L : LevelX} {d nO : ℕ} {U : Tup E2 (0 + 4)}
    (hd1 : 512 ≤ d + 1) (hd2 : d + 1 ≤ 1024) (hnO : 32 ≤ nO) (hR : RepAt_B32 M L d nO U) :
    ∀ (u : Fin (0 + 4) → Bool) (c : Fin 9 → Bool) (i : Fin 2),
      rdK M (L.colB + L.str * (2 * LeanVM.Protocol.Whir.bitsToNat u + (i : ℕ)) +
        Lvm6.Subfield32.Whir.bitsToNat c) =
      basisE2.coord i (Lvm6.Subfield32.Deployed.lowMsgF 9 (U u) c) := by
  obtain ⟨Tc, hTc, hM⟩ := hR
  intro u c i
  have hu : 2 * LeanVM.Protocol.Whir.bitsToNat u + (i : ℕ) < nO := by
    have := LeanVM.Protocol.Whir.bitsToNat_lt u; have := i.isLt; omega
  have hc : Lvm6.Subfield32.Whir.bitsToNat c < 512 := Lvm6.Subfield32.Whir.bitsToNat_lt c
  rw [hM u i hu _ (by omega)]
  congr 1
  have hU : U u = ∑ x ∈ range (2 ^ 9 + (d + 1 - 512)),
      C (Tc u x) * Lvm6.Subfield32.Deployed.novelF (F := E2) x := by
    rw [hTc u, Fin.sum_univ_eq_sum_range (fun x ↦ C (Tc u x) * novM Lvm6.Subfield32.point x) (d + 1),
      show 2 ^ 9 + (d + 1 - 512) = d + 1 by omega]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    refine congrArg (C (Tc u x) * ·) ?_
    have hx64 : x < 2 ^ 64 := lt_of_lt_of_le (mem_range.1 hx) (hd2.trans (by norm_num))
    exact congrArg (Polynomial.map (algebraMap K E2)) (Lvm6.Subfield32.Deployed.novelX_point hx64)
  have hlow := Lvm6.Subfield32.Deployed.lowMsgF_sum_novelF_b32 (F := E2) (κ := 9) (m := d + 1 - 512)
    (by norm_num) (by omega) (Tc u) c
  rw [← hU] at hlow
  exact hlow.symm

structure X2Lay where
  mA : ℕ
  nr : ℕ
  dD : ℕ
  mX : ℕ
  mY : ℕ
  L2 : LevelX
  lo : ℕ

def SysSet {n m : ℕ} (dom : Fin n ↪ E2) (g : Wd E2 n m) (S : Finset (Fin n)) (nr dD : ℕ) (A : ℕ → ℕ → E2) :
    Set (Polynomial E2 × Tup E2 m) :=
  {χ | χ.1.natDegree ≤ dD ∧ (∀ i < nr, ∑ j ∈ range (dD + 1), A i j * χ.1.coeff j = 0) ∧
    ∀ u, (χ.2 u).degree < S.card ∧ ∀ x ∈ S, (χ.2 u).eval (dom x) = χ.1.eval (dom x) * g u x}

variable {WI : WtIface E2}

/-- **N5's layout** `In2PQ` (tightened to `every`'s `mem6 = 2^31`). -/
def In2PQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (lay : X2Lay) (s : St) (g : Wd E2 n (0 + ℓ))
    (S : Finset (Fin n)) (K : Set (Polynomial E2 × Tup E2 (0 + ℓ))) : Prop :=
  Inv s.M ∧ 2 ^ 31 ≤ s.M.size ∧
    ∃ (A : ℕ → ℕ → BF64) (xs : ℕ → Fin n),
      (∀ i < lay.nr, ∀ j ≤ lay.dD, rdK s.M (lay.mA + (lay.dD + 1) * i + j) = A i j) ∧
      S = (range V.N.Θ).image xs ∧
      (∀ k < V.N.Θ, algebraMap BF64 E2 (rdK s.M (lay.mX + k)) = V.N.dom (xs k)) ∧
      (∀ k < V.N.Θ, ∀ u (i : Fin 2),
        rdK s.M (lay.mY + V.N.Θ * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k) =
          basisE2.coord i (g u (xs k))) ∧
      ((Submodule.span E2 K : Set (Polynomial E2 × Tup E2 (0 + ℓ))) =
        SysSet V.N.dom g S lay.nr lay.dD (fun i j ↦ algebraMap BF64 E2 (A i j)))

/-- **N5, the level-2 machine step**: outputs `RepAt_B32` of `V.N.post (readT D P)`. -/
def X2StepF {n ℓ ks : ℕ} (I : Array RecursionFast.Word) (x2 : XIR) (L : LevelX) (d nO lo : ℕ)
    (V : FinPQ WI n ℓ ks)
    (In2 : St → Wd E2 n (0 + ℓ) → Finset (Fin n) → Set (Polynomial E2 × Tup E2 (0 + ℓ)) → Prop) : Prop :=
  ∀ s g S K, In2 s g S K → Inv s.M → S.card = V.N.Θ → (∃ χ ∈ K, χ ≠ 0) →
    ∀ D P, D.Monic → PinBounds V.N.dc V.N.r₀ D P → (∀ χ ∈ K, IsMul χ D P) →
      RepAt_B32 (semXIR I x2 s).M L d nO (V.N.post (readT D P)) ∧ Inv (semXIR I x2 s).M ∧
      (semXIR I x2 s).o = s.o ∧ ∀ x, regs ≤ x → x < lo → rd (semXIR I x2 s).M x = rd s.M x

/-- **The crossing from `B32` pins to `E2` lanes** (`h = 17` for `every` L2). -/
def BridgePin : Prop :=
  ∀ {m : ℕ} (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (g : Wd E2 (2 ^ 17) m)
    (S : Finset (Fin (2 ^ 17))) (D : Polynomial Lvm6.PQFields.B32)
    (P : (Fin m → Bool) × Fin 4 → Polynomial Lvm6.PQFields.B32) (dc r₀ : ℕ),
    D.Monic → (∀ x ∈ S, ∀ i, D.eval (Lvm6.PQFields.domB 17 (by norm_num) x) *
      Lvm6.PQFields.rereadU b g x i = (P i).eval (Lvm6.PQFields.domB 17 (by norm_num) x)) →
    (D.natDegree ≤ r₀ ∧ ∀ i, (P i).natDegree ≤ dc + r₀) →
    Pinned (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) g S
      (D.map (algebraMap Lvm6.PQFields.B32 E2)) (Lvm6.PQFields.liftT b P) ∧
    PinBounds dc r₀ (D.map (algebraMap Lvm6.PQFields.B32 E2)) (Lvm6.PQFields.liftT b P) ∧
    readT (D.map (algebraMap Lvm6.PQFields.B32 E2)) (Lvm6.PQFields.liftT b P) =
      Lvm6.PQFields.liftT b (fun i ↦ P i /ₘ D)

end Machine

/-! ## Part V. Crossing from `ProjQuotientTest.Names` at `n = 2^17`, `Row64` (16 lanes × 4 B32) -/
section Crossing
open ProjQuotientTest Lvm6.PQFields

abbrev Row64 : Type := (Fin (0 + 4) → Bool) × Fin 4

variable {ℓ w' : ℕ}

def NamesAll (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w') (ρ : Row) (O : Finset Row64) :
    Prop :=
  ∀ g : Wd E2 (2 ^ 17) (0 + 4), Names ρ.d (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) 𝒮.psi ρ.s ρ.A ρ.r
    ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ)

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

noncomputable def liftV (b : Module.Basis (Fin 4) B32 E2) (χ : Vec B32 Row64) :
    Polynomial E2 × Tup E2 (0 + 4) :=
  (χ.1.map (algebraMap B32 E2), liftT b χ.2)

end Crossing

end Lvm6.Whir.PQ
end

-- ===== modules P13Alg..GX9 (ported to mem6 = 2^31) =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
    Inv s.M → 2 ^ 31 ≤ s.M.size →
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
theorem nodeIR_sem (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 31 ≤ s.M.size)
    {Θ d2 dD nC dB mX mY tabB k b : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64}
    (hΘs : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 10) (hdD : dD < 2 ^ 10) (hnC : nC ≤ 2 ^ 6)
    (hb : regs ≤ b) (hbe : b + (d2 + 1 + dD + nC) ≤ 2 ^ 31)
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ 2 ^ 31)
    (hdis : b + (d2 + 1 + dD + nC) ≤ tabB ∨ tabB + 1024 ≤ b)
    (hdB : regs ≤ dB) (hdB2 : dB + dD < 2 ^ 31)
    (hRy : ∀ c < nC, regs ≤ mY + Θ * c + k ∧ mY + Θ * c + k < 2 ^ 31 ∧
      (mY + Θ * c + k < b ∨ b + (d2 + 1 + dD + nC) ≤ mY + Θ * c + k) ∧
      (mY + Θ * c + k < tabB ∨ tabB + 1024 ≤ mY + Θ * c + k))
    (hD : ∀ j ≤ dD, rdK s.M (dB + j) = Dk.coeff j) (hDdeg : Dk.natDegree ≤ dD)
    (hδ : rd s.M rDelta = toWord Dk.natDegree)
    (hX : rdK s.M (mX + k) = X k) (hX2 : mX + k < 2 ^ 31)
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
theorem buildIR_sem' (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 31 ≤ s.M.size)
    {Θ d2 dD nC dB mX mY a2B tabB : ℕ} {X : ℕ → BF64} {Dk : BF64[X]} {Y : ℕ → ℕ → BF64}
    (hΘ : dD < Θ) (hΘs : Θ ≤ 2 ^ 12) (hd2 : d2 < 2 ^ 10) (hdD : dD < 2 ^ 10) (hnC : nC ≤ 2 ^ 6)
    (hA2 : regs ≤ a2B) (hA2e : a2B + (d2 + 1 + dD + nC) * Θ ≤ 2 ^ 31)
    (hT : regs ≤ tabB) (hTe : tabB + 1024 ≤ 2 ^ 31)
    (hdisjAT : a2B + (d2 + 1 + dD + nC) * Θ ≤ tabB ∨ tabB + 1024 ≤ a2B)
    (hRd : ∀ x, (dB ≤ x ∧ x ≤ dB + dD) ∨ (mX ≤ x ∧ x < mX + Θ) ∨ (mY ≤ x ∧ x < mY + Θ * nC) →
      x < 2 ^ 31 ∧ (x < a2B ∨ a2B + (d2 + 1 + dD + nC) * Θ ≤ x) ∧ (x < tabB ∨ tabB + 1024 ≤ x))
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
  have hdB2 : dB + dD < 2 ^ 31 := (hRd (dB + dD) (Or.inl ⟨by omega, le_refl _⟩)).1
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
    (hsz : 2 ^ 31 ≤ t.M.size)
    (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 31) (hpB : 256 ≤ pB) (hpe : pB + p < 2 ^ 31)
    (hra : 256 ≤ ra + p) (hrae : ra + p < 2 ^ 31) (htb : 256 ≤ tB + N * p) (hte : tB + N * p + N ≤ 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20)
    (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 31) (hpB : 256 ≤ pB) (hpe : pB + N ≤ 2 ^ 31)
    (hra : 256 ≤ ra) (hrae : ra + N ≤ 2 ^ 31) (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 31)
    (hra : 256 ≤ ra) (hrae : ra + N ≤ 2 ^ 31) (hdisA : ra + N ≤ wB ∨ wB + N ≤ ra)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 31) :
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
    (hsz : 2 ^ 31 ≤ t.M.size) (hN : N < 2 ^ 20) (hp : p < N) (hj : j < N)
    (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20) (hj : j < N)
    (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 31) (hJ : rd s.M gJ = toWord j) :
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20) (hj : j < N)
    (htb : 256 ≤ tB) (hte : tB + N * N ≤ 2 ^ 31) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 31)
    (hpB : 256 ≤ pB + j) (hpe : pB + j < 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20) (hg : 256 ≤ gB) (hge : gB + N * N + 2 * N ≤ 2 ^ 31)
    (hra : 256 ≤ ra) (hrae : ra + N ≤ 2 ^ 31) (hdis : ra + N ≤ gB ∨ gB + N * N + 2 * N ≤ ra)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20) (hrows : rows < 2 ^ 20) (hg : 256 ≤ gB)
    (hge : gB + N * N + 2 * N ≤ 2 ^ 31) (hm : 256 ≤ mA) (hme : mA + N * rows ≤ 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 20) (hw : 256 ≤ wB) (hwe : wB + N ≤ 2 ^ 31) :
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
    (hsz : 2 ^ 31 ≤ s.M.size) (ha : 256 ≤ a) (hae : a < 2 ^ 31) (hb : 256 ≤ b) (hbe : b < 2 ^ 31)
    (hd : 256 ≤ d) (hde : d < 2 ^ 31) (hst : st < 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hn : n < 2 ^ 20) (hst : st < 2 ^ 12)
    (ha : 256 ≤ a0) (hae : a0 + n ≤ 2 ^ 31) (hb : 256 ≤ b0) (hbe : b0 + st * n < 2 ^ 31)
    (hd : 256 ≤ d0) (hde : d0 + n ≤ 2 ^ 31)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 12) (hg : 256 ≤ gB) (hge : gB + N * N + 2 * N ≤ 2 ^ 31)
    (hd : 256 ≤ dB) (hde : dB + N ≤ 2 ^ 31) (hdis : dB + N ≤ gB ∨ gB + N * N + 2 * N ≤ dB)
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
    (hsz : 2 ^ 31 ≤ s.M.size) (hN : N < 2 ^ 12) (hg : 256 ≤ gB) (hge : gB + N * N + 2 * N ≤ 2 ^ 31)
    (hd2 : d2 < N) (hf : f0 + nC ≤ N) (hnC : nC < 2 ^ 12) (hstr : d2 + 1 ≤ str) (hstr' : str < 2 ^ 31)
    (hc : 256 ≤ colB) (hce : colB + str * nC ≤ 2 ^ 31)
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
  hend : endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ 2 ^ 31
  hmA : 256 ≤ lay.mA
  hmAe : lay.mA + (lay.dD + 1) * lay.nr ≤ 2 ^ 31
  hmAd : lay.mA + (lay.dD + 1) * lay.nr ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.mA
  hmX : 256 ≤ lay.mX
  hmXe : lay.mX + Θ ≤ 2 ^ 31
  hmXd : lay.mX + Θ ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.mX
  hmY : 256 ≤ lay.mY
  hmYe : lay.mY + Θ * nC ≤ 2 ^ 31
  hmYd : lay.mY + Θ * nC ≤ sB ∨ endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB ≤ lay.mY
  hstr : d2 + 1 ≤ lay.L2.str
  hstr' : lay.L2.str < 2 ^ 31
  hcol : lay.lo ≤ lay.L2.colB
  hcol' : 256 ≤ lay.L2.colB
  hcole : lay.L2.colB + lay.L2.str * nC ≤ 2 ^ 31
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

end

-- ===== module GX10 (ported to every L2: Θ = 1024, nC = 32, d2 = 514, dD = 512, nr = 384, mem6 = 2^31) =====
section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Lvm6.Subfield32.Static LeanVM.Parameters Lvm6.Whir

theorem cost_seq0 (p q : XIR) : cost (.seq p q) 0 = cost p 0 + cost q 0 + 1 := rfl
theorem size_seq (p q : XIR) : sizeIR (.seq p q) = sizeIR p + sizeIR q + 1 := rfl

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

theorem x2StepF_x2P {WI : WtIface E2} {n ℓ ks : ℕ} (I : Array RecursionFast.Word) (lay : X2Lay) (d2 nO sB : ℕ)
    (V : FinPQ WI n ℓ ks) (hpost : V.N.post = id) (hd : V.N.dc + V.N.r₀ ≤ d2)
    (hL : LayOK lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2 sB) :
    X2StepF I (x2P lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2 sB) lay.L2 d2 nO lay.lo V (In2PQ V lay) :=
  x2StepF_of_solveK I _ lay d2 nO V hpost hd (solveSpecK_x2P lay _ _ d2 sB hL)

/-- **Deployed `every` L2 solver layout** inside `mem6 = 2^31`:
- `mA` (`384 × 513 = 196,992` words) at `1,700,000,000`
- `mX` (`1,024` words) at `1,705,000,000`
- `mY` (`1,024 × 32 = 32,768` words) at `1,706,000,000`
- scratch `sBPQ2_17` (`~2.48M` words) at `1,800,000,000` (`endB = 1,802,473,747 < 2^31`)
- output columns `L2 = Lvm6.X.LvD Lvm6.X.FDep 2` (`colBD 2 = 429,400,192`, `strD 2 = 131,072`,
  directly consumed by Level 1's `trM`!). -/
def layPQ2_17 : X2Lay :=
  ⟨1700000000, 384, 512, 1705000000, 1706000000, Lvm6.X.LvD Lvm6.X.FDep 2, Lvm6.X.bDep⟩

def sBPQ2_17 : ℕ := 1800000000

/-- **Deployed `every` L2 solver program**: `Θ = 1024`, `nC = 32` (16 `E2` lanes), `d2 = 514` (`511 + 3`). -/
def x2PQ2_17 : XIR := x2P layPQ2_17 1024 32 514 sBPQ2_17

/-- Kernel-certified `LayOK` at `every` L2 inside `mem6 = 2^31`. -/
theorem layoutPQ2_17 : LayOK layPQ2_17 1024 32 514 sBPQ2_17 := by
  constructor <;> decide +kernel

/-- Negative control: scratch below `lo = bDep` is rejected. -/
theorem not_layoutPQ2_17_low : ¬ LayOK layPQ2_17 1024 32 514 1000 := fun h ↦ by
  have := h.hlo; revert this; decide +kernel

/-- Machine specification of `x2PQ2_17` over `K = BF64`. -/
theorem solverPQ2_17 : SolveSpecK x2PQ2_17 layPQ2_17 1024 32 514 :=
  solveSpecK_x2P layPQ2_17 1024 32 514 sBPQ2_17 layoutPQ2_17

/-- Kernel-certified cost and IR size bounds of `x2PQ2_17` (`N1 = 513`, `N2 = 1059`, `f0 = 1027`). -/
theorem x2PQ2_17_numbers :
    cost (gaussIR 513 0 0 0) 0 ≤ 20000000 ∧
    cost (rowIR 513 513 0) 0 ≤ 30000000 ∧
    cost (kerIR 513 0 0) 0 ≤ 50000 ∧
    cost (buildIR 1024 514 512 32 0 0 0 0 0) 0 ≤ 10000000000 ∧
    cost (gaussIR 1059 0 0 0) 0 ≤ 100000000 ∧
    cost (rowIR 1059 1059 0) 0 ≤ 200000000 ∧
    cost (outIR 1059 0 1027 514 32 0 0) 0 ≤ 2000000 ∧
    sizeIR (gaussIR 513 0 0 0) ≤ 2000 ∧
    sizeIR (kerIR 513 0 0) ≤ 200 ∧
    sizeIR (buildIR 1024 514 512 32 0 0 0 0 0) ≤ 55000 ∧
    sizeIR (gaussIR 1059 0 0 0) ≤ 2000 ∧
    sizeIR (outIR 1059 0 1027 514 32 0 0) ≤ 200 := by
  decide +kernel

theorem pricePQ2_17 : cost x2PQ2_17 0 ≤ 300000000000 ∧ sizeIR x2PQ2_17 ≤ 60000 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, s1, s2, s3, s4, s5⟩ := x2PQ2_17_numbers
  constructor
  · rw [x2PQ2_17, x2P, cost_seq0, cost_seq0, cost_seq0, cost_seq0]
    dsimp only [layPQ2_17]
    norm_num only
    rw [cost_gaussIR 513 384 _ _ (by norm_num), cost_kerIR, cost_buildIR,
      cost_gaussIR 1059 1024 _ _ (by norm_num), cost_outIR]
    omega
  · rw [x2PQ2_17, x2P, size_seq, size_seq, size_seq, size_seq]
    dsimp only [layPQ2_17]
    norm_num only
    rw [size_gaussIR 513, size_kerIR, size_buildIR, size_gaussIR 1059, size_outIR]
    omega

theorem wellFormed_x2PQ2_17 : wellFormed x2PQ2_17 = true := wellFormed_x2P ..
theorem fixed_x2PQ2_17 : fixed x2PQ2_17 = true := fixed_x2P ..
theorem hasOutF_x2PQ2_17 : Lvm6.FD.hasOutF x2PQ2_17 = false := hasOutF_x2P ..

end Lvm6.Whir.PQ.X13
end

-- ===== module ProofsD (ported to every L2: m=9, 13 sc rounds 4+4+5, h len 32, rowPQ2_17, εW=25·2^-133) =====
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536
set_option exponentiation.threshold 65536
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.CNPD
open LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile Finset
open scoped ENNReal

/-- `eq(r; b) = Π_{i < |r|} (bit i of b ? r_i : 1 + r_i)`, LSB first. -/
def eqAt (r : List E2) (b : ℕ) : E2 :=
  ∏ i ∈ range r.length, if b.testBit i then r.getD i 0 else 1 + r.getD i 0

/-- The 13 bits of a level-2 index `b = 16c + ℓ` (`4` lane + `9` coef = `13` bits), LSB first. -/
def bitsE (b : ℕ) : List E2 := (List.range 13).map fun i ↦ if b.testBit i then 1 else 0

/-- `w̃(r) = Σ_{b < 2^13} eq(r; b)·w[b]`, multilinear extension of the 13-variable weight table. -/
noncomputable def wTil (Φ : List E2 → E2) (r : List E2) : E2 :=
  ∑ b ∈ range (2 ^ 13), eqAt r b * Φ (bitsE b)

/-- `γ'_j = Ŵ_4(β_{4+j})` in `K`. -/
noncomputable def gam' (j : ℕ) : K :=
  Lvm6.Subfield32.Whir.normVanishingAt 4 (Lvm6.Subfield32.Whir.basisVec (4 + j))

/-- The point `Σ_{j < k, bit j of v} γ'_j` of `span(γ'_0..γ'_{k-1})`. -/
noncomputable def spanPt (k v : ℕ) : K := ∑ j ∈ range k, if v.testBit j then gam' j else 0

/-- `P_k(y) = Π_{v < 2^k} (y + s_v) / Π_{v < 2^k} (γ'_k + s_v)`. -/
noncomputable def Pk (k : ℕ) (y : E2) : E2 :=
  (∏ v ∈ range (2 ^ k), (y + algebraMap K E2 (spanPt k v))) /
    algebraMap K E2 (∏ v ∈ range (2 ^ k), (gam' k + spanPt k v))

/-- `X'_{c'}(y) = Π_{k < 5, bit k of c'} P_k(y)` (`5` hi bits for `m = 9`: `c' < 32`). -/
noncomputable def Xp (c : ℕ) (y : E2) : E2 := ∏ k ∈ range 5, if c.testBit k then Pk k y else 1

/-- One sumcheck round (`E(2) G(2)` under `chalE2`): read `(c0, c2)`, draw `r` with `g_sc = 2`,
update claim to `c0 + r(σ + c2) + r²c2`. -/
noncomputable def roundD (st : E2 × List E2) : VerifierProgram (E2 × List E2) :=
  readFs chalE2 2 >>= fun m ↦ chalE2.grp 2 0 >>= fun rv ↦
    pure (m.getD 0 0 + gv (k := 1) rv 0 * (st.1 + m.getD 1 0) + gv (k := 1) rv 0 ^ 2 * m.getD 1 0,
      st.2 ++ [gv (k := 1) rv 0])

/-- `k` sumcheck rounds. -/
noncomputable def roundsD : ℕ → E2 × List E2 → VerifierProgram (E2 × List E2)
  | 0, st => pure st
  | k + 1, st => roundD st >>= roundsD k

/-- Inner protocol output: 13 sumcheck challenges (`4` lane + `4` mid + `5` hi), `h` (`32` scalars), `ζ`, `V` (`16`). -/
structure OutD where
  rs : List E2
  h : List E2
  ζ : E2
  V : List E2

/-- `r_4 r_5 r_6 r_7` (the 4 mid-variable challenges, `eq_mid[15]`). -/
def r58 (rs : List E2) : E2 := rs.getD 4 0 * rs.getD 5 0 * rs.getD 6 0 * rs.getD 7 0

/-- `h(ζ) = Σ_{c' < 32} h_{c'} X'_{c'}(ζ)`. -/
noncomputable def hAt (h : List E2) (ζ : E2) : E2 := ∑ c ∈ range 32, h.getD c 0 * Xp c ζ

/-- `V_15 = (h(ζ) + Σ_{u < 15} eq(r_4..7; u) V_u) / (r_4 r_5 r_6 r_7)`. -/
noncomputable def v15 (rs h V : List E2) (ζ : E2) : E2 :=
  (hAt h ζ + ∑ u ∈ range 15, eqAt ((rs.drop 4).take 4) u * V.getD u 0) / r58 rs

/-- **The deployed `every` L2 inner protocol** (`s66PQ2`: 13 rounds `E(2) G(2)`, `E(32)` for `h`,
sumcheck terminal check, `G(6)` for `ζ` with `ζ.im ≠ 0`, `E(15)` for `V_0..V_14`, `r58 ≠ 0`, `V_15` derived). -/
noncomputable def innerD (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)) (σ : E2)
    (_s : Fin (159 + 1) → E2) (_v : List E2) : VerifierProgram OutD :=
  roundsD 13 (σ, []) >>= fun st ↦
  readFs chalE2 32 >>= fun hv ↦
  VerifierProgram.require (st.1 = wTil w.2 st.2 * ∑ c ∈ range 32, eqAt (st.2.drop 8) c * hv.getD c 0) >>= fun _ ↦
  chalE2.grp 6 0 >>= fun zv ↦
  let ζ := gv (k := 1) zv 0
  VerifierProgram.require (ζ.im ≠ 0) >>= fun _ ↦
  readFs chalE2 15 >>= fun vv ↦
  VerifierProgram.require (r58 st.2 ≠ 0) >>= fun _ ↦
  pure ⟨st.2, hv, ζ, vv ++ [v15 st.2 hv vv ζ]⟩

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

def laneN (u : Fin 4 → Bool) : ℕ := ∑ i : Fin 4, if u i then 2 ^ (i : ℕ) else 0
noncomputable def cE : E2 := algebraMap B32 E2 (cB 4)
noncomputable def zeta' (o : OutD) : E2 := cE * o.ζ
noncomputable def y1 (o : OutD) (i : Row64) : E2 := eqAt (o.rs.take 4) (laneN i.1) * b i.2
noncomputable def y2 (o : OutD) (u : Fin 16) : E2 := eqAt ((o.rs.drop 4).take 4) u
open Classical in
noncomputable def polyOf (z t : E2) : B32[X] :=
  if h : ∃ G : B32[X], aeval z G = t then h.choose else 0
noncomputable def MuD (o : OutD) (i : Row64) : B32[X] := aeval W4B (polyOf (zeta' o) (y1 b o i))
noncomputable def vD (o : OutD) : FoldMod splitD (zeta' o) :=
  Ideal.Quotient.mk _ (∑ u : Fin 16, aeval W4B (polyOf (zeta' o) (o.V.getD u 0)) * novelB u)
noncomputable def PhiD (o : OutD) (p : E2[X]) : E2 :=
  ∑ u : Fin 16, y2 o u * (p.comp (W4B.map (algebraMap B32 E2))).eval (zeta' o)
def admD (o : OutD) : Prop := o.ζ.im ≠ 0
def ClFD (o : OutD) (D : E2[X]) (P : Tup E2 (0 + 4)) : Prop :=
  ∃ χ : Vec B32 Row64, liftV b χ = (D, P) ∧
    defect (R := FoldMod splitD (zeta' o)) (fun i ↦ Ideal.Quotient.mk _ (MuD b o i)) (vD o) χ = 0
end Fold

/-! ## Load-bearing: every escape is within `εW = 25 · 2^-133` -/
section Num
open Lvm6.Whir

private theorem enn_le_of_mul_le {x y c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (h : x * c ≤ y * c) :
    x ≤ y := by
  simpa [ENNReal.mul_div_cancel_right hc0 hct] using ENNReal.div_le_div_right h c

theorem ennreal_le_εW {a p : ℕ} (h : a * 2 ^ 133 ≤ 25 * 2 ^ p) :
    (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ p ≤ εW := by
  rw [εW]
  have h2p0 : ((2 : ℝ≥0∞) ^ p) ≠ 0 := by positivity
  have h2pt : ((2 : ℝ≥0∞) ^ p) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2q0 : ((2 : ℝ≥0∞) ^ 133) ≠ 0 := by positivity
  have h2qt : ((2 : ℝ≥0∞) ^ 133) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  refine enn_le_of_mul_le (mul_ne_zero h2p0 h2q0) (ENNReal.mul_ne_top h2pt h2qt) ?_
  have lhs : (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ p * (2 ^ p * 2 ^ 133) = ((a * 2 ^ 133 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ p * (2 ^ p * 2 ^ 133)
        = (a : ℝ≥0∞) * (((2 : ℝ≥0∞)⁻¹ * 2) ^ p) * 2 ^ 133 := by rw [mul_pow]; ring
      _ = (a : ℝ≥0∞) * 2 ^ 133 := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]
  have rhs : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 * (2 ^ p * 2 ^ 133) = ((25 * 2 ^ p : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    calc (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 * (2 ^ p * 2 ^ 133)
        = (25 : ℝ≥0∞) * 2 ^ p * (((2 : ℝ≥0∞)⁻¹ * 2) ^ 133) := by rw [mul_pow]; ring
      _ = (25 : ℝ≥0∞) * 2 ^ p := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]
  rw [lhs, rhs]
  exact_mod_cast h

theorem card_E2_enn : (Fintype.card E2 : ℝ≥0∞) = 2 ^ 128 := by rw [card_E2]; norm_num

theorem inv2_mul_div_card (g a : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((a : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) = (a : ℝ≥0∞) * 2⁻¹ ^ (g + 128) := by
  rw [card_E2_enn, div_eq_mul_inv, ENNReal.inv_pow, pow_add]; ring

/-- **Sumcheck round escape** (`g_sc = 2`, 2 roots): `2^-2 · 2 / 2^128 = 16 · 2^-133 ≤ 25 · 2^-133 = εW`. -/
theorem round_esc_le : (2 : ℝ≥0∞)⁻¹ ^ 2 * ((2 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εW := by
  rw [inv2_mul_div_card]; exact ennreal_le_εW (by decide)

/-- **`ζ` group escape** (`g_zeta = 6`, up to `39` bad `ζ`, deployed `r₀ + 31 = 34 ≤ 39`):
`2^-6 · 39 / 2^128 = 19.5 · 2^-133 ≤ 25 · 2^-133 = εW`. -/
theorem zeta_esc_le {a : ℕ} (ha : a ≤ 39) :
    (2 : ℝ≥0∞)⁻¹ ^ 6 * ((a : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) ≤ εW := by
  rw [inv2_mul_div_card]; exact ennreal_le_εW (by omega)

/-- **Level-2 query escape** (`g_query = 17`, `w2 = 17`, `n = 2^17`, `Θ = 1024`):
`2^-17 · (1023 / 2^17)^17 ≤ 2^-136 ≤ 25 · 2^-133 = εW`. -/
theorem query_esc_le : eTerm 17 17 (2 ^ 17) 1024 ≤ εW := by
  have h1 : eTerm 17 17 (2 ^ 17) 1024 = ((1023 ^ 17 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (17 + 17 * 17) := by
    rw [eTerm, div_eq_mul_inv, mul_pow, show 1024 - 1 = 1023 from rfl]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.inv_pow, ← pow_mul, pow_add]
    ring
  rw [h1]
  exact ennreal_le_εW (by decide +kernel)

end Num

/-! ## Load-bearing: deployed `every` L2 row (`rowPQ2_17`) and short sample (`ℓ = 80`, `w' = 16`) -/
section RowD
open ProjQuotientTest Lvm6.PQFields Polynomial
open scoped Classical

theorem namesAll_of_row_one {ℓ w' : ℕ} (b : Module.Basis (Fin 4) B32 E2) (𝒮 : Short B32 E2 Row64 ℓ w')
    {ρ : Row} (O : Finset Row64) (h : ρ.Holds) (hQ : ρ.Q = 2 ^ 32) (hn : 2 ^ 17 ≤ ρ.n) (hK : ρ.c = 4)
    {a₀ a : ℕ} (hl : ρ.law = .one ℓ w' a₀) (hw : 0 < w') (ha : ∀ l, (𝒮.A l).card = a) (h1 : a₀ ≤ a) :
    NamesAll b 𝒮 ρ O := fun _ ↦
  row_one_set h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw
    ha h1

/-- **Deployed `every` Level-2 `H-PQ2` row** (`ProjQuotientTest.Row` twin of `Lvm6.PQ2Params17.rowPQ2_17`):
`n = 2^17 = 131,072`, `d = 511`, `L = 32` (`Q = 2^32`), `s = 1`, `A = 1024`, `c = 4`, `r₀ = 3`, `c' = 4`,
`r = 170`, `.one 80 16 (2^128 - 2^65)`, `.independent 131072 17`, `t₁ = (25, 133)`, `tγ = (1, 125)`,
`tq = (1, 119)`, `e₁ = (1, 140)`, `e₂ = (1, 127)`, `m₀ = 1`, `m₁ = 341`, `J₁ = 513`, `J₂ = 513`. -/
def rowPQ2_17 : Row :=
  ⟨131072, 511, 32, 1, 1024, 4, 3, 4, 170,
   .one 80 16 (2 ^ 128 - 2 ^ 65),
   .independent 131072 17,
   (25, 133), (1, 125), (1, 119), (1, 140), (1, 127), 1, 341, 513, 513⟩

/-- **Kernel-certified `H-PQ2` soundness row** (`decide +kernel`). -/
theorem rowPQ2_17_check : rowPQ2_17.check = true := by decide +kernel

/-- Soundness certificate `rowPQ2_17.Holds` via `HPQ2P1`'s `Row.sound`. -/
theorem rowPQ2_17_holds : rowPQ2_17.Holds := Row.sound rowPQ2_17_check

/-- Negative control 1: `ℓ = 75` samples is rejected. -/
theorem rowPQ2_17_ell75_rejected :
    ({ rowPQ2_17 with law := .one 75 16 (2 ^ 128 - 2 ^ 65) } : Row).check = false := by
  decide +kernel

/-- Negative control 2: `w2 = 16` queries is rejected. -/
theorem rowPQ2_17_w16_rejected :
    ({ rowPQ2_17 with pts := .independent 131072 16 } : Row).check = false := by
  decide +kernel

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

/-- **Deployed one-set short sample** (`ℓ = 80`, `w' = 16`, `Row64 = 16 lanes × 4 B32`). -/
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

/-- **P17a at `every` L2 (`rowPQ2_17`, `shortD`)**: `NamesAll` holds for every `B32`-basis `b` and every `O`. -/
theorem p17a_PQ2_17 (b : Module.Basis (Fin 4) B32 E2) (O : Finset Row64) :
    NamesAll b (shortD b) rowPQ2_17 O :=
  namesAll_of_row_one b (shortD b) O rowPQ2_17_holds rfl (by decide) rfl rfl (by norm_num)
    (fun _ ↦ card_GensD) (by norm_num)

end RowD

section NumRow
open ProjQuotientTest Lvm6.Whir

theorem eSmp_ofReal (g k : ℕ) (q : ℝ) :
    eSmp E2 g k (ENNReal.ofReal q * (Fintype.card E2 : ℝ≥0∞) ^ (k + 1)) =
      (2 : ℝ≥0∞)⁻¹ ^ g * ENNReal.ofReal q := by
  rw [eSmp, ENNReal.mul_div_cancel_right (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top (by simp))]

theorem ofReal_dy (m e : ℕ) : ENNReal.ofReal (dy (m, e) : ℝ) = (m : ℝ≥0∞) * 2⁻¹ ^ e := by
  rw [dy]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- **Sample group escape** (`g_smp = 1`, `ks = 159`, `ε₁ = 25·2^-133`): `2^-1 · 25·2^-133 ≤ εW`. -/
theorem smp_esc_le : eSmp E2 1 159
    (ENNReal.ofReal (dy rowPQ2_17.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (159 + 1)) ≤ εW := by
  rw [eSmp_ofReal, show rowPQ2_17.t₁ = (25, 133) from rfl, ofReal_dy]
  simp only [Nat.cast_ofNat]
  have h : (2 : ℝ≥0∞)⁻¹ ^ 1 * ((25 : ℝ≥0∞) * 2⁻¹ ^ 133) = ((25 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 134 := by
    simp only [Nat.cast_ofNat]
    rw [show (134 : ℕ) = 1 + 133 from rfl, pow_add]; ring
  rw [h]
  exact ennreal_le_εW (by decide)

/-- **Projection group escape** (`g_gamma = 4`, `kg = 95`, `εγ = 2^-125`): `2^-4 · 2^-125 = 16·2^-133 ≤ εW`. -/
theorem gam_esc_le : eSmp E2 4 95
    (ENNReal.ofReal (dy rowPQ2_17.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (95 + 1)) ≤ εW := by
  rw [eSmp_ofReal, show rowPQ2_17.tγ = (1, 125) from rfl, ofReal_dy]
  simp only [Nat.cast_one]
  have h : (2 : ℝ≥0∞)⁻¹ ^ 4 * ((1 : ℝ≥0∞) * 2⁻¹ ^ 125) = ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 129 := by
    simp only [Nat.cast_one]
    rw [show (129 : ℕ) = 4 + 125 from rfl, pow_add]; ring
  rw [h]
  exact ennreal_le_εW (by decide)

private theorem enn_pow_le {a b p q : ℕ} (h : a * 2 ^ q ≤ b * 2 ^ p) :
    (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ p ≤ (b : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ q := by
  have h2p0 : ((2 : ℝ≥0∞) ^ p) ≠ 0 := by positivity
  have h2pt : ((2 : ℝ≥0∞) ^ p) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2q0 : ((2 : ℝ≥0∞) ^ q) ≠ 0 := by positivity
  have h2qt : ((2 : ℝ≥0∞) ^ q) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  refine enn_le_of_mul_le (mul_ne_zero h2p0 h2q0) (ENNReal.mul_ne_top h2pt h2qt) ?_
  have lhs : (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ p * (2 ^ p * 2 ^ q) = ((a * 2 ^ q : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ p * (2 ^ p * 2 ^ q)
        = (a : ℝ≥0∞) * (((2 : ℝ≥0∞)⁻¹ * 2) ^ p) * 2 ^ q := by rw [mul_pow]; ring
      _ = (a : ℝ≥0∞) * 2 ^ q := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]
  have rhs : (b : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ q * (2 ^ p * 2 ^ q) = ((b * 2 ^ p : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (b : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ q * (2 ^ p * 2 ^ q)
        = (b : ℝ≥0∞) * 2 ^ p * (((2 : ℝ≥0∞)⁻¹ * 2) ^ q) := by rw [mul_pow]; ring
      _ = (b : ℝ≥0∞) * 2 ^ p := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]
  rw [lhs, rhs]
  exact_mod_cast h

/-- **Level-1 query escape** (`gQ = 16`, `t = 46`, `n = 2^18`, `A = 47,749`, `Lst = 1`): `eQry ≤ εW`. -/
theorem l1_qry_esc_le :
    (2 : ℝ≥0∞)⁻¹ ^ 16 * ((((46 + 1) * 1 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) +
      (((47749 - 1 : ℕ) : ℝ≥0∞) / (2 ^ 18 : ℕ)) ^ 46) ≤ εW := by
  have hq : (Fintype.card E2 : ℝ≥0∞) = 2 ^ 128 := card_E2_enn
  rw [hq]
  rw [mul_add]
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ 16 * (((46 + 1) * 1 : ℕ) : ℝ≥0∞) / 2 ^ 128 = ((47 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 144 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, show (144 : ℕ) = 16 + 128 from rfl, pow_add]; norm_num; ring
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ 16 * (((47749 - 1 : ℕ) : ℝ≥0∞) / (2 ^ 18 : ℕ)) ^ 46 =
      ((47748 ^ 46 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (16 + 18 * 46) := by
    rw [show 47749 - 1 = 47748 from rfl, div_eq_mul_inv, mul_pow]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.inv_pow, ← pow_mul, pow_add]; ring
  rw [← mul_div_assoc, h1, h2]
  have ha : ((47 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 144 ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 133 :=
    enn_pow_le (by decide)
  have hb : ((47748 ^ 46 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (16 + 18 * 46) ≤ ((24 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 133 :=
    enn_pow_le (by decide +kernel)
  calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 133 + ((24 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 133 := add_le_add ha hb
    _ = εW := by rw [εW, ← add_mul]; norm_num

end NumRow
end Lvm6.Whir.PQ.CNPD
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ

namespace P18
open Polynomial ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Finset
open scoped Classical ENNReal
variable {I W : Type} [Fintype I] [Fintype W] {μ d r₀ e : ℕ} (σ : PolyMultLevels.Split B32 B32 I μ)

/-- The bad accepted block-fold challenges: generators `ζ` (`ζ.im ≠ 0`) that are roots of `Ψ`. -/
noncomputable def bfBad {φ : Vec B32 W} (hD : φ.1.Monic) (h : E2[X]) (y : W × I → E2[X]) : Finset E2 :=
  univ.filter fun ζ : E2 ↦ ζ.im ≠ 0 ∧ (Psi σ hD h y).eval ζ = 0

/-- **The count of bad accepted `ζ`**, from P1's `block_fold_error` over the generators (`Zs = GensD`). -/
theorem card_bfBad_le {φ : Vec B32 W} (hD : φ.1.Monic) (hn : nrm d φ ≤ r₀) {h : E2[X]}
    {y : W × I → E2[X]} (hy : ∀ j, (y j).natDegree ≤ e) (hΨ : Psi σ hD h y ≠ 0) :
    (bfBad σ hD h y).card ≤ r₀ + max h.natDegree (e + d / μ) := by
  have hE := block_fold_error (σ := σ) hD hn hy hΨ CNPD.GensD
  have hpos : (0 : ℝ) < (CNPD.GensD.card : ℝ) := by
    rw [CNPD.card_GensD]; norm_num
  rw [PolyMultLevels.Pr, Fintype.card_coe, Module.finrank_self, one_mul,
    div_le_div_iff_of_pos_right hpos] at hE
  have e1 : (univ.filter fun ζ : CNPD.GensD ↦ (Psi σ hD h y).eval ζ.1 = 0).card =
      (bfBad σ hD h y).card := by
    refine Finset.card_bij (fun ζ _ ↦ ζ.1) (fun ζ hζ ↦ ?_) (fun _ _ _ _ e ↦ Subtype.ext e) (fun ζ hζ ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hζ
      simp only [bfBad, mem_filter, mem_univ, true_and]
      exact ⟨CNPD.mem_GensD.1 ζ.2, hζ⟩
    · simp only [bfBad, mem_filter, mem_univ, true_and] at hζ
      exact ⟨⟨ζ, CNPD.mem_GensD.2 hζ.1⟩, by simp [hζ.2], rfl⟩
  have hE' : ((univ.filter fun ζ : CNPD.GensD ↦ (Psi σ hD h y).eval ζ.1 = 0).card : ℝ) ≤
      ((r₀ + max h.natDegree (e + d / μ) : ℕ) : ℝ) := by convert hE
  rw [← e1]
  exact_mod_cast hE'

/-- **The `ζ` group's escape** under `chalE2.grp g 0`: `grpE ≤ 2^-g · (r₀ + max(deg h, e + ⌊d/μ⌋)) / |E2|`. -/
theorem grpE_bf_le (g : ℕ) {φ : Vec B32 W} (hD : φ.1.Monic) (hn : nrm d φ ≤ r₀) {h : E2[X]}
    {y : W × I → E2[X]} (hy : ∀ j, (y j).natDegree ≤ e) (hΨ : Psi σ hD h y ≠ 0) :
    grpE E2 g 0 (fun u ↦ ¬ ((u 0).im ≠ 0 → (Psi σ hD h y).eval (u 0) ≠ 0)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (((r₀ + max h.natDegree (e + d / μ) : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpE, pow_one, mul_div_assoc]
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

/-- **The `ζ` group spec** under `chalE2.grp g 0`. -/
noncomputable def bfGrpSpec (g : ℕ) (hg : g ≤ 64) (Inv : List (ℕ × ℕ × Word) → Prop)
    (φ : List (ℕ × ℕ × Word) → Vec B32 W) (hD : ∀ cs, (φ cs).1.Monic) (h : List (ℕ × ℕ × Word) → E2[X])
    (y : List (ℕ × ℕ × Word) → W × I → E2[X]) (k : ℕ)
    (hgood : ∀ cs, Inv cs → nrm d (φ cs) ≤ r₀ ∧ (∀ j, (y cs j).natDegree ≤ e) ∧
      Psi σ (hD cs) (h cs) (y cs) ≠ 0 ∧ r₀ + max (h cs).natDegree (e + d / μ) ≤ k)
    (he : (2 : ℝ≥0∞)⁻¹ ^ g * ((k : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)) < 1) :
    Spec (chalE2.grp g 0) (fun h₀ ↦ Inv (commits h₀))
      (fun zv h₀ ↦ Inv (commits h₀) ∧
        ((gv (k := 1) zv 0).im ≠ 0 → (Psi σ (hD (commits h₀)) (h (commits h₀)) (y (commits h₀))).eval
          (gv (k := 1) zv 0) ≠ 0))
      ((2 : ℝ≥0∞)⁻¹ ^ g * ((k : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞))) 0 0 :=
  chalE2.grpSpec g 0 hg Inv
    (fun u cs ↦ Inv cs ∧ ((u 0).im ≠ 0 → (Psi σ (hD cs) (h cs) (y cs)).eval (u 0) ≠ 0))
    _ he fun cs hI ↦ by
      obtain ⟨hn, hy, hΨ, hk⟩ := hgood cs hI
      refine le_trans ?_ ((grpE_bf_le σ g (hD cs) hn hy hΨ).trans (by gcongr))
      rw [grpE, grpE]
      refine ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun u hu ↦ ?_)) bot_le) _
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact fun hok ↦ hu ⟨hI, hok⟩

theorem bf_defect_ne {y : W × I → E2[X]} {Φ : B32[X] → E2} {Mu : W → B32[X]} {ζ : E2}
    (hF : Folding σ ζ y Φ Mu) {φ : Vec B32 W} (hD : φ.1.Monic) {h : E2[X]} (hΨ : (Psi σ hD h y).eval ζ ≠ 0)
    {g : B32[X]} (hg : Φ g = h.eval ζ) :
    defect (R := FoldMod σ ζ) (fun i ↦ Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ ≠ 0 :=
  block_fold_defect (σ := σ) hF hD hΨ hg

theorem bf_gap {ζ : E2} (hζ : ζ.im ≠ 0) : Gap B32 (FoldMod σ ζ) 4 := by
  have := block_fold_gap (L := E2) (σ := σ) (by simp) ((isGen_B32_iff ζ).2 hζ)
  rwa [finrank_B32] at this
end P18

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

section
set_option autoImplicit false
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
end

section
set_option autoImplicit false
namespace Lvm6.Whir.PQ
open Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Polynomial Finset
section P16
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

/-- **P16.** The pin crossing from crypto-notes' `B32` side to the `E2` lanes at `h = 17` (`n = 2^17`). -/
theorem p16 : BridgePin := by
  intro m b g S D P dc r₀ hD hfit hbd
  refine ⟨⟨hD.map _, fun x hxS u ↦ ?_⟩, ⟨natDegree_map_le.trans hbd.1, fun u ↦ ?_⟩, ?_⟩
  · rw [domE_eq_domB 17 (by norm_num), eval_map, eval₂_at_apply, liftT, eval_finsetSum]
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
