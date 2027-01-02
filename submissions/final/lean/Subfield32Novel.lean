import LvmLog
import LvmRS
import LvmKeccakRmfeLit
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Basic
set_option maxRecDepth 6000
section
namespace Lvm6.Subfield32.Whir
open LeanVM.Protocol.Whir (rsCode evalOnPoints)
open LeanVM.Parameters Polynomial
section
def basisVec (c : ℕ) : K := Lvm6.Subfield32.point (2 ^ c)
def subspace (i : ℕ) : Finset K := (Finset.range (2 ^ i)).image Lvm6.Subfield32.point
@[simp] theorem ofBits_zero : Lvm6.Subfield32.point 0 = 0 := Lvm6.Subfield32.point_zero
theorem ofBits_injOn : Set.InjOn Lvm6.Subfield32.point {n | n < 2 ^ 64} := Lvm6.Subfield32.point_injOn
theorem ofBits_eq_zero_iff {n : ℕ} (hn : n < 2 ^ 64) : Lvm6.Subfield32.point n = 0 ↔ n = 0 :=
  ⟨fun h ↦ ofBits_injOn (show n < 2 ^ 64 from hn) (show 0 < 2 ^ 64 by norm_num) (h.trans ofBits_zero.symm),
    fun h ↦ h ▸ ofBits_zero⟩
theorem two_pow_add_eq_xor {i v : ℕ} (hv : v < 2 ^ i) : 2 ^ i + v = 2 ^ i ^^^ v := by
  have h := Nat.two_pow_add_eq_or_of_lt hv 1
  rw [mul_one] at h
  rw [h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : i = j
  · subst hj
    simp [Nat.testBit_lt_two_pow hv]
  · simp [hj]
theorem ofBits_xor (a b : ℕ) : Lvm6.Subfield32.point (a ^^^ b) = Lvm6.Subfield32.point a + Lvm6.Subfield32.point b := Lvm6.Subfield32.point_xor _ _
theorem ofBits_two_pow_add {i v : ℕ} (hv : v < 2 ^ i) :
    Lvm6.Subfield32.point (2 ^ i + v) = basisVec i + Lvm6.Subfield32.point v := by
  rw [two_pow_add_eq_xor hv, ofBits_xor, basisVec]
theorem ofBits_eq_sum {i v : ℕ} (hv : v < 2 ^ i) :
    Lvm6.Subfield32.point v = ∑ c ∈ Finset.range i, if v.testBit c then basisVec c else 0 := by
  induction i generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    by_cases hb : v.testBit i
    · have hlt : v - 2 ^ i < 2 ^ i := by
        have := Nat.ge_two_pow_of_testBit hb
        rw [pow_succ] at hv
        (clear * - v i hv this; omega)
      have hv' : v = 2 ^ i + (v - 2 ^ i) := by
        have := Nat.ge_two_pow_of_testBit hb
        (clear * - v i this; omega)
      have hbits : ∀ c < i, v.testBit c = (v - 2 ^ i).testBit c := by
        intro c hc
        conv_lhs => rw [hv']
        exact Nat.testBit_two_pow_add_gt hc _
      have hb' : (2 ^ i + (v - 2 ^ i)).testBit i = true := by rw [← hv']; exact hb
      rw [hv', ofBits_two_pow_add hlt, ih hlt, hb']
      simp only [ite_true]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← hv', hbits c (Finset.mem_range.mp hc)]
    · have hlt : v < 2 ^ i := by
        by_contra h
        have h1 : 2 ^ i ≤ v := not_lt.mp h
        have : v.testBit i = true := by
          have hv2 : v - 2 ^ i < 2 ^ i := by rw [pow_succ] at hv; (clear * - v i hv h; omega)
          have := Nat.testBit_two_pow_add_eq (v - 2 ^ i) i
          rw [Nat.add_sub_cancel' h1, Nat.testBit_lt_two_pow hv2] at this
          simpa using this
        exact hb this
      simp only [Bool.not_eq_true] at hb
      rw [ih hlt, hb]
      simp
noncomputable def vanishing (i : ℕ) : K[X] := ∏ v ∈ Finset.range (2 ^ i), (X + C (Lvm6.Subfield32.point v))
def vanishingAt (i : ℕ) (a : K) : K := ∏ v ∈ Finset.range (2 ^ i), (a + Lvm6.Subfield32.point v)
@[simp] theorem eval_vanishing (i : ℕ) (a : K) : (vanishing i).eval a = vanishingAt i a := by
  simp [vanishing, vanishingAt, eval_prod]
theorem natDegree_vanishing (i : ℕ) : (vanishing i).natDegree = 2 ^ i := by
  rw [vanishing, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp
theorem vanishing_zero : vanishing 0 = X := by simp [vanishing]
theorem vanishingAt_eq_zero_iff (i : ℕ) (a : K) : vanishingAt i a = 0 ↔ a ∈ subspace i := by
  simp only [vanishingAt, Finset.prod_eq_zero_iff, subspace, Finset.mem_image]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_comm]
private theorem vanishing_succ_split (i : ℕ) :
    vanishing (i + 1) = vanishing i * (vanishing i).comp (X + C (basisVec i)) := by
  rw [vanishing, pow_succ, mul_two, Finset.prod_range_add, vanishing, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [ofBits_two_pow_add (Finset.mem_range.mp hv)]
  simp only [add_comp, X_comp, C_comp, C_add]
  ring
private theorem char_two_cross (A B c : K[X]) :
    (A + B) * (A + B + c) = A * (A + c) + B * (B + c) := by
  linear_combination (A * B) * (CharTwo.two_eq_zero : (2 : K[X]) = 0)
private theorem vanishing_comp_add_and_succ (i : ℕ) :
    (∀ a : K, (vanishing i).comp (X + C a) = vanishing i + C (vanishingAt i a)) ∧
      vanishing (i + 1) =
        vanishing i * (vanishing i + C (vanishingAt i (basisVec i))) := by
  have step : ∀ i, (∀ a : K, (vanishing i).comp (X + C a) = vanishing i + C (vanishingAt i a)) →
      vanishing (i + 1) = vanishing i * (vanishing i + C (vanishingAt i (basisVec i))) := by
    intro i h
    rw [vanishing_succ_split, h]
  induction i with
  | zero =>
    refine ⟨fun a ↦ ?_, step 0 fun a ↦ ?_⟩ <;>
    · simp [vanishing_zero, vanishingAt]
  | succ i ih =>
    have hadd : ∀ a : K,
        (vanishing (i + 1)).comp (X + C a) = vanishing (i + 1) + C (vanishingAt (i + 1) a) := by
      intro a
      rw [← eval_vanishing (i + 1) a, ih.2, mul_comp, add_comp, C_comp, ih.1 a, eval_mul,
        eval_add, eval_C, eval_vanishing, C_mul, C_add]
      exact char_two_cross _ _ _
    exact ⟨hadd, step _ hadd⟩
theorem vanishing_succ (i : ℕ) :
    vanishing (i + 1) = vanishing i * (vanishing i + C (vanishingAt i (basisVec i))) :=
  (vanishing_comp_add_and_succ i).2
theorem vanishingAt_succ (i : ℕ) (a : K) :
    vanishingAt (i + 1) a = vanishingAt i a ^ 2 + vanishingAt i (basisVec i) * vanishingAt i a := by
  rw [← eval_vanishing, vanishing_succ, eval_mul, eval_add, eval_C, eval_vanishing]
  ring
theorem vanishingAt_basisVec_ne_zero {i : ℕ} (hi : i < 64) : vanishingAt i (basisVec i) ≠ 0 := by
  rw [vanishingAt]
  refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ ?_
  have hv' := Finset.mem_range.mp hv
  rw [← ofBits_two_pow_add hv']
  have hlt : 2 ^ i + v < 2 ^ 64 := by
    have : 2 ^ (i + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hi
    rw [pow_succ] at this
    (clear * - i v hv' this; omega)
  rw [Ne, ofBits_eq_zero_iff hlt]
  have := Nat.two_pow_pos i
  (clear * - i v hv'; omega)
noncomputable def normVanishing (i : ℕ) : K[X] := C (vanishingAt i (basisVec i))⁻¹ * vanishing i
def normVanishingAt (i : ℕ) (a : K) : K := vanishingAt i a * (vanishingAt i (basisVec i))⁻¹
@[simp] theorem eval_normVanishing (i : ℕ) (a : K) :
    (normVanishing i).eval a = normVanishingAt i a := by
  rw [normVanishing, normVanishingAt, eval_mul, eval_C, eval_vanishing, mul_comm]
theorem natDegree_normVanishing {i : ℕ} (hi : i < 64) :
    (normVanishing i).natDegree = 2 ^ i := by
  rw [normVanishing, natDegree_C_mul (inv_ne_zero (vanishingAt_basisVec_ne_zero hi)),
    natDegree_vanishing]
theorem normVanishing_ne_zero {i : ℕ} (hi : i < 64) : normVanishing i ≠ 0 := by
  intro h
  have := natDegree_normVanishing hi
  rw [h, natDegree_zero] at this
  exact (Nat.two_pow_pos i).ne this
end
end Lvm6.Subfield32.Whir
end
namespace Lvm6.Subfield32.Whir
open LeanVM.Protocol.Whir (rsCode evalOnPoints)
open LeanVM.Parameters Polynomial
section
def bitsToNat {κ : ℕ} (u : Fin κ → Bool) : ℕ := ∑ i, (u i).toNat * 2 ^ (i : ℕ)
def bitsEquiv (κ : ℕ) : (Fin κ → Bool) ≃ Fin (2 ^ κ) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv
theorem bitsEquiv_val {κ : ℕ} (u : Fin κ → Bool) : (bitsEquiv κ u : ℕ) = bitsToNat u := by
  rw [bitsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, bitsToNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
  cases u i <;> rfl
theorem bitsEquiv_symm_apply {κ : ℕ} (j : Fin (2 ^ κ)) (i : Fin κ) :
    (bitsEquiv κ).symm j i = (j : ℕ).testBit i := by
  rw [bitsEquiv, Equiv.symm_trans_apply, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id_eq]
  have h := finFunctionFinEquiv_symm_apply_val j i
  rcases Nat.mod_two_eq_zero_or_one ((j : ℕ) / 2 ^ (i : ℕ)) with h2 | h2
  · have : finFunctionFinEquiv.symm j i = 0 := Fin.ext (by rw [h, h2]; rfl)
    rw [this, h2]
    rfl
  · have : finFunctionFinEquiv.symm j i = 1 := Fin.ext (by rw [h, h2]; rfl)
    rw [this, h2]
    rfl
theorem bitsToNat_lt {κ : ℕ} (u : Fin κ → Bool) : bitsToNat u < 2 ^ κ := by
  rw [← bitsEquiv_val]
  exact (bitsEquiv κ u).isLt
theorem testBit_bitsToNat {κ : ℕ} (u : Fin κ → Bool) (i : Fin κ) :
    (bitsToNat u).testBit i = u i := by
  rw [← bitsEquiv_val, ← bitsEquiv_symm_apply, Equiv.symm_apply_apply]
theorem bitsToNat_testBit {κ j : ℕ} (hj : j < 2 ^ κ) :
    bitsToNat (fun i : Fin κ ↦ j.testBit i) = j := by
  have h := bitsEquiv_val ((bitsEquiv κ).symm ⟨j, hj⟩)
  rw [Equiv.apply_symm_apply, show (bitsEquiv κ).symm ⟨j, hj⟩ = fun i : Fin κ ↦ j.testBit i from
    funext fun i ↦ bitsEquiv_symm_apply _ i] at h
  exact h.symm
noncomputable def novel (j : ℕ) : K[X] :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishing i else 1
def novelAt (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishingAt i a else 1
@[simp] theorem eval_novel (j : ℕ) (a : K) : (novel j).eval a = novelAt j a := by
  rw [novel, novelAt, eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split <;> simp
private theorem prod_range_testBit {M : Type*} [CommMonoid M] {κ : ℕ} (hκ : κ ≤ 64)
    (u : Fin κ → Bool) (f : ℕ → M) :
    ∏ i ∈ Finset.range 64, (if (bitsToNat u).testBit i then f i else 1) =
      ∏ i : Fin κ, if u i then f i else 1 := by
  rw [← Finset.prod_subset (Finset.range_subset_range.mpr hκ), Finset.prod_range]
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [testBit_bitsToNat]
  · intro i _ hi
    have hi' : κ ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt u)
      (Nat.pow_le_pow_right (by norm_num) hi'))]
    rfl
theorem novelAt_bitsToNat {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) (a : K) :
    novelAt (bitsToNat u) a = ∏ i : Fin κ, if u i then normVanishingAt i a else 1 :=
  prod_range_testBit hκ u _
theorem novel_ne_zero (j : ℕ) : novel j ≠ 0 := by
  rw [novel, Finset.prod_ne_zero_iff]
  intro i hi
  split
  · exact normVanishing_ne_zero (Finset.mem_range.mp hi)
  · exact one_ne_zero
theorem natDegree_novel {j : ℕ} (hj : j < 2 ^ 64) : (novel j).natDegree = j := by
  rw [novel, natDegree_prod _ _ fun i hi ↦ by
    split
    · exact normVanishing_ne_zero (Finset.mem_range.mp hi)
    · exact one_ne_zero]
  conv_rhs => rw [← bitsToNat_testBit hj]
  rw [bitsToNat, ← Finset.sum_range (fun i ↦ (j.testBit i).toNat * 2 ^ i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  split
  · rename_i h
    rw [natDegree_normVanishing (Finset.mem_range.mp hi), h]
    simp
  · rename_i h
    simp [h]
end
end Lvm6.Subfield32.Whir
