import LvmKeccakRmfeLit
import LvmBits
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.NormNum.Prime
namespace LeanVM.Parameters
theorem card_sub_one_factorization :
    (2 : ℕ) ^ 64 - 1 = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 := by norm_num
theorem g_ne_zero : g ≠ 0 := by decide
theorem g_pow_card_sub_one : g ^ (2 ^ 64 - 1) = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one g g_ne_zero
  simp only [BF64.card_bf64] at h
  exact h
private def pc3 : Lvm.FK := Lvm.FK.frob 1 Lvm.FK.x * Lvm.FK.x
private def pc15 : Lvm.FK := Lvm.FK.frob 2 pc3 * pc3
private def pc255 : Lvm.FK := Lvm.FK.frob 4 pc15 * pc15
private def pc65535 : Lvm.FK := Lvm.FK.frob 8 pc255 * pc255
private def pcG : Lvm.FK := Lvm.FK.frob 16 pc65535 * pc65535
private def pa2 : Lvm.FK := Lvm.FK.frob 2 Lvm.FK.x * Lvm.FK.x
private def pa4 : Lvm.FK := Lvm.FK.frob 4 pa2 * pa2
private def pa8 : Lvm.FK := Lvm.FK.frob 8 pa4 * pa4
private def pa16 : Lvm.FK := Lvm.FK.frob 16 pa8 * pa8
private def pb2 : Lvm.FK := Lvm.FK.frob 4 pc3 * pc3
private def pb4 : Lvm.FK := Lvm.FK.frob 8 pb2 * pb2
private def pb8 : Lvm.FK := Lvm.FK.frob 16 pb4 * pb4
private def pd2 : Lvm.FK := Lvm.FK.frob 8 pc15 * pc15
private def pd4 : Lvm.FK := Lvm.FK.frob 16 pd2 * pd2
private def pe2 : Lvm.FK := Lvm.FK.frob 16 pc255 * pc255
open Lvm.FK in
private theorem FKx_pow_checks : Lvm.FK.x ^ ((2 ^ 64 - 1) / 3) ≠ 1 ∧
    Lvm.FK.x ^ ((2 ^ 64 - 1) / 5) ≠ 1 ∧ Lvm.FK.x ^ ((2 ^ 64 - 1) / 17) ≠ 1 ∧
    Lvm.FK.x ^ ((2 ^ 64 - 1) / 257) ≠ 1 ∧ Lvm.FK.x ^ ((2 ^ 64 - 1) / 641) ≠ 1 ∧
    Lvm.FK.x ^ ((2 ^ 64 - 1) / 65537) ≠ 1 ∧ Lvm.FK.x ^ ((2 ^ 64 - 1) / 6700417) ≠ 1 := by
  have e3 : x ^ ((2 ^ 64 - 1) / 3) = frob 32 pa16 * pa16 := by
    simp only [pa16, pa8, pa4, pa2, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  have e5 : x ^ ((2 ^ 64 - 1) / 5) = frob 32 pb8 * pb8 := by
    simp only [pb8, pb4, pb2, pc3, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  have e17 : x ^ ((2 ^ 64 - 1) / 17) = frob 32 pd4 * pd4 := by
    simp only [pd4, pd2, pc15, pc3, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  have e257 : x ^ ((2 ^ 64 - 1) / 257) = frob 32 pe2 * pe2 := by
    simp only [pe2, pc255, pc15, pc3, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  have e641 : x ^ ((2 ^ 64 - 1) / 641) = pcG ^ 6700417 := by
    simp only [pcG, pc65535, pc255, pc15, pc3, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  have e65537 : x ^ ((2 ^ 64 - 1) / 65537) = frob 32 pc65535 * pc65535 := by
    simp only [pc65535, pc255, pc15, pc3, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  have e6700417 : x ^ ((2 ^ 64 - 1) / 6700417) = pcG ^ 641 := by
    simp only [pcG, pc65535, pc255, pc15, pc3, frob_eq_pow, ← pow_mul, ← pow_add, ← pow_succ]; norm_num
  rw [e3, e5, e17, e257, e641, e65537, e6700417]
  simp only [ne_eq, eq_iff_toNat, mul_toNat, frob_toNat, pow_toNat, pa16, pa8, pa4, pa2, pb8, pb4, pb2, pc3,
    pc15, pc255, pc65535, pcG, pd4, pd2, pe2]
  decide +kernel
private theorem toBF64_FKx : Lvm.FK.toBF64 Lvm.FK.x = g := by decide
private theorem g_pow_ne_one_of {n : ℕ} (h : Lvm.FK.x ^ n ≠ 1) : g ^ n ≠ 1 := by
  rw [← toBF64_FKx, ← Lvm.FK.toBF64_npow, ← Lvm.FK.toBF64_one]
  exact fun e ↦ h (Lvm.FK.toBF64_injective e)
theorem g_pow_div_three_ne_one : g ^ ((2 ^ 64 - 1) / 3) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.1
theorem g_pow_div_five_ne_one : g ^ ((2 ^ 64 - 1) / 5) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.2.1
theorem g_pow_div_seventeen_ne_one : g ^ ((2 ^ 64 - 1) / 17) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.2.2.1
theorem g_pow_div_257_ne_one : g ^ ((2 ^ 64 - 1) / 257) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.2.2.2.1
theorem g_pow_div_641_ne_one : g ^ ((2 ^ 64 - 1) / 641) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.2.2.2.2.1
theorem g_pow_div_65537_ne_one : g ^ ((2 ^ 64 - 1) / 65537) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.2.2.2.2.2.1
theorem g_pow_div_6700417_ne_one : g ^ ((2 ^ 64 - 1) / 6700417) ≠ 1 :=
  g_pow_ne_one_of FKx_pow_checks.2.2.2.2.2.2
theorem orderOf_g : orderOf g = 2 ^ 64 - 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime g_pow_card_sub_one
    fun p hp hdvd ↦ ?_
  rw [card_sub_one_factorization] at hdvd
  simp only [Nat.Prime.dvd_mul hp, or_assoc] at hdvd
  rcases hdvd with h | h | h | h | h | h | h <;>
    rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]
  exacts [g_pow_div_three_ne_one, g_pow_div_five_ne_one, g_pow_div_seventeen_ne_one,
    g_pow_div_257_ne_one, g_pow_div_641_ne_one, g_pow_div_65537_ne_one,
    g_pow_div_6700417_ne_one]
end LeanVM.Parameters
namespace Lvm.FK
open LeanVM.Parameters
theorem toBF64_x : toBF64 x = g := by decide
theorem orderOf_FKx : orderOf x = 2 ^ 64 - 1 := by
  rw [← orderOf_g, ← toBF64_x]
  exact (orderOf_injective ringEquivBF64.toMonoidHom ringEquivBF64.injective x).symm
theorem FKx_pow_inj {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1)
    (h : x ^ a = x ^ b) : a = b := by
  rw [← orderOf_FKx] at ha hb
  exact pow_injOn_Iio_orderOf ha hb h
end Lvm.FK
namespace LeanVM.Arithmetization
open LeanVM.Parameters
end LeanVM.Arithmetization
