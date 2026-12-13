import LvmXDec
set_option autoImplicit false
namespace Wide.Lookup
open Lvm.Nb Finset

/-- The bits covered by a single nine-bit lookup, shifted back to their original positions. -/
def slice (j b : ℕ) := ((j / 2^b) % 2^9) * 2^b

theorem bit (j b i : ℕ) :
    (slice j b).testBit i = (decide (b ≤ i ∧ i < b + 9) && j.testBit i) := by
  unfold slice
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : b ≤ i
  · have ha : (i-b < 9) = (i < b+9) := propext (by omega)
    simp [h,ha, Nat.sub_add_cancel h]
  · simp [h]

theorem exact_lookup {K : Type*} [Field K] (pt : ℕ → K) (N v j : ℕ) (hn : N ≤ 27) :
    wAt pt N v (slice j 0) + wAt pt N v (slice j 9) + wAt pt N v (slice j 18) =
      wAt pt N v j := by
  unfold wAt
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have ht : i < 18+9 := by omega
  by_cases h : i < 9
  · simp [bit,h,show ¬ 9 ≤ i by omega,show ¬ 18 ≤ i by omega]
  by_cases k : i < 18
  · simp [bit,h,show 9 ≤ i by omega,show ¬ 18 ≤ i by omega,show i < 9+9 by omega]
  · simp [bit,h,show 18 ≤ i by omega,show ¬ i < 9+9 by omega,ht]

theorem addresses (N v b j : ℕ) (hn : N ≤ 27) (hv : v < N) (hb : b < 3) (hj : j < 512) :
    262144 + v * 1536 + b * 512 + j < 303616 ∧
    N*v + (1536-N)*v = v*1536 := by
  rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : N ≤ 1536), Nat.mul_comm 1536 v]
  omega
end Wide.Lookup
