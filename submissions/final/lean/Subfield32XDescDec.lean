import Lvm6XDescDec
import Subfield32FDCorrect
import Subfield32Wok
import Subfield32Lanes
import Subfield32XDesc
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Polynomial Finset Lvm.Nb Lvm.X LeanVM.Parameters LeanVM.Protocol.Whir

/-! ## The two Lvm6.Subfield32.Whir.novel bases -/

theorem subW_ptK (v : ℕ) : subW Lvm6.Subfield32.point v = Lvm6.Subfield32.Whir.vanishing v := by
  rw [subW, Lvm6.Subfield32.Whir.vanishing]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]
  all_goals rfl

theorem normW_ptK (v : ℕ) : Lvm.Nb.normW Lvm6.Subfield32.point v = Lvm6.Subfield32.Whir.normVanishing v := by
  rw [Lvm.Nb.normW, Lvm6.Subfield32.Whir.normVanishing, subW_ptK]
  congr 3
  rw [Lvm6.Subfield32.Whir.vanishing, eval_prod, Lvm6.Subfield32.Whir.vanishingAt]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  all_goals rfl

/-- **X's Lvm6.Subfield32.Whir.novel basis at `Lvm6.Subfield32.point` is leanVM's.** -/
theorem novelX_ptK {x : ℕ} (hx : x < 2 ^ 64) : novelX Lvm6.Subfield32.point x = Lvm6.Subfield32.Whir.novel x := by
  rw [novelX_eq_bitProd Lvm6.Subfield32.point hx, bitProd, bitSel, Lvm6.Subfield32.Whir.novel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact normW_ptK i
  · rfl

/-- **X4's `novM Lvm6.Subfield32.point` is W1's `Lvm6.Subfield32.Deployed.novelF`.** -/
theorem novM_eq_novelF {F : Type} [Field F] [Algebra K F] {x : ℕ} (hx : x < 2 ^ 64) :
    (novM Lvm6.Subfield32.point x : F[X]) = Lvm6.Subfield32.Deployed.novelF x := by
  rw [novM, novelX_ptK hx]

theorem novel_two_pow_add {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    Lvm6.Subfield32.Whir.novel (2 ^ κ + y) = Lvm6.Subfield32.Whir.novel y * Lvm6.Subfield32.Whir.normVanishing κ := by
  have hyκ : y.testBit κ = false := Nat.testBit_lt_two_pow hy
  have hb : ∀ i, i ≠ κ → (2 ^ κ + y).testBit i = y.testBit i := by
    intro i hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact Nat.testBit_two_pow_add_gt h y
    · have h2 : 2 ^ (κ + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at h2
      have h3 : y < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow (show 2 ^ κ + y < 2 ^ i by omega), Nat.testBit_lt_two_pow h3]
  have hk : (2 ^ κ + y).testBit κ = true := by rw [Nat.testBit_two_pow_add_eq, hyκ]; rfl
  rw [Lvm6.Subfield32.Whir.novel, Lvm6.Subfield32.Whir.novel, ← Finset.mul_prod_erase _ _ (mem_range.2 hκ),
    ← Finset.mul_prod_erase (range 64) _ (mem_range.2 hκ), if_pos hk, hyκ, if_neg Bool.false_ne_true, one_mul,
    mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hb i (Finset.ne_of_mem_erase hi)]

section Msg

variable {F : Type} [Field F] [Algebra K F]

theorem novelF_two_pow_add {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    (Lvm6.Subfield32.Deployed.novelF (2 ^ κ + y) : F[X]) =
      Lvm6.Subfield32.Deployed.vanF κ * (C (algebraMap K F (Lvm6.Subfield32.Whir.vanishingAt κ (Lvm6.Subfield32.Whir.basisVec κ))⁻¹) * Lvm6.Subfield32.Deployed.novelF y) := by
  simp only [Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Deployed.vanF, novel_two_pow_add hκ hy, Lvm6.Subfield32.Whir.normVanishing, Polynomial.map_mul,
    Polynomial.map_C]
  ring

/-- **The low message of a polynomial in the Lvm6.Subfield32.Whir.novel basis**: its coefficients below `2^κ`. -/
theorem lowMsgF_sum_novelF {κ m : ℕ} (hκ : κ < 64) (hm : m ≤ 2 ^ κ) (c : ℕ → F) (u : Fin κ → Bool) :
    Lvm6.Subfield32.Deployed.lowMsgF κ (∑ x ∈ range (2 ^ κ + m), C (c x) * Lvm6.Subfield32.Deployed.novelF x) u = c (bitsToNat u) := by
  rw [Finset.sum_range_add]
  have hlow : ∑ x ∈ range (2 ^ κ), C (c x) * (Lvm6.Subfield32.Deployed.novelF x : F[X]) =
      Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ c (bitsToNat v)) := by
    show _ = ∑ v, c (bitsToNat v) • Lvm6.Subfield32.Deployed.novelF (bitsToNat v)
    rw [← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * (Lvm6.Subfield32.Deployed.novelF x : F[X])),
      ← (bitsEquiv κ).sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [bitsEquiv_val, Polynomial.smul_eq_C_mul]
  have hhigh : ∑ x ∈ range m, C (c (2 ^ κ + x)) * (Lvm6.Subfield32.Deployed.novelF (2 ^ κ + x) : F[X]) =
      Lvm6.Subfield32.Deployed.vanF κ * ∑ x ∈ range m, C (c (2 ^ κ + x)) *
        (C (algebraMap K F (Lvm6.Subfield32.Whir.vanishingAt κ (Lvm6.Subfield32.Whir.basisVec κ))⁻¹) * Lvm6.Subfield32.Deployed.novelF x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [novelF_two_pow_add hκ (lt_of_lt_of_le (mem_range.1 hx) hm)]
    ring
  rw [hlow, hhigh, Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add hκ.le]

end Msg
end Lvm6.Subfield32.X
