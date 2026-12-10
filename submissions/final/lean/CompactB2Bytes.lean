-- Compact Shape-B v2: little-endian byte facts for the nonce table (`ofLE`, shifts and masks of a packed word).
import RecursionFast.Contract
import LvmXChainNQ

set_option autoImplicit false

namespace Lvm6.CompactB2

open RecursionFast

theorem ofLE_cons (d : UInt8) (l : List UInt8) : ofLE (d :: l) = d.toNat + 256 * ofLE l := rfl

theorem ofLE_nil : ofLE [] = 0 := rfl

theorem ofLE_append : ∀ (a b : List UInt8), ofLE (a ++ b) = ofLE a + 256 ^ a.length * ofLE b
  | [], b => by simp [ofLE_nil]
  | d :: a, b => by
    rw [List.cons_append, ofLE_cons, ofLE_cons, ofLE_append a b, List.length_cons, pow_succ]
    ring

theorem ofLE_lt : ∀ (a : List UInt8), ofLE a < 256 ^ a.length
  | [] => by simp [ofLE_nil]
  | d :: a => by
    rw [ofLE_cons, List.length_cons, pow_succ]
    have h1 := ofLE_lt a
    have h2 : d.toNat < 256 := UInt8.toNat_lt d
    nlinarith

theorem ofLE_replicate_zero : ∀ (k : ℕ), ofLE (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, ofLE_cons, ofLE_replicate_zero k]; rfl

theorem ofLE_append_zeros (a : List UInt8) (k : ℕ) : ofLE (a ++ List.replicate k 0) = ofLE a := by
  rw [ofLE_append, ofLE_replicate_zero]; simp

theorem ofLE_take (l : List UInt8) (w : ℕ) : ofLE (l.take w) = ofLE l % 256 ^ w := by
  conv_rhs => rw [← List.take_append_drop w l, ofLE_append]
  have h := ofLE_lt (l.take w)
  have hl : (l.take w).length ≤ w := by simp
  by_cases hw : w ≤ l.length
  · rw [List.length_take, min_eq_left hw]
    rw [List.length_take, min_eq_left hw] at h
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [List.drop_of_length_le (by omega), ofLE_nil, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hl))]

theorem ofLE_drop (l : List UInt8) (o : ℕ) (ho : o ≤ l.length) : ofLE (l.drop o) = ofLE l / 256 ^ o := by
  conv_rhs => rw [← List.take_append_drop o l, ofLE_append]
  have h := ofLE_lt (l.take o)
  rw [List.length_take, min_eq_left ho] at h ⊢
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]

/-- **A sub-slice of a packed word**: bytes `[o, o + w)` of an 8-byte little-endian word. -/
theorem ofLE_sub (l : List UInt8) (o w : ℕ) (ho : o ≤ l.length) :
    ofLE ((l.drop o).take w) = ofLE l / 256 ^ o % 256 ^ w := by
  rw [ofLE_take, ofLE_drop l o ho]

theorem pow256 (n : ℕ) : (256 : ℕ) ^ n = 2 ^ (8 * n) := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

/-- **The nonce word**: `(toWord x >>> ni) &&& (ni >>> 6)` with `ni = 8o + 64(2^(8w) − 1)` is the `w` bytes of `x`
from byte `o`. -/
theorem nonce_word (x o w : ℕ) (hx : x < 2 ^ 64) (ho : o < 8) (hw : w ≤ 2) :
    XOp.and.eval (XOp.shr.eval (toWord x) (toWord (8 * o + 64 * (2 ^ (8 * w) - 1))))
        (XOp.shr.eval (toWord (8 * o + 64 * (2 ^ (8 * w) - 1))) 6) =
      toWord (x / 256 ^ o % 256 ^ w) := by
  have hw' : 2 ^ (8 * w) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hni : 8 * o + 64 * (2 ^ (8 * w) - 1) < 2 ^ 64 := by
    have : 64 * (2 ^ (8 * w) - 1) ≤ 64 * 2 ^ 16 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hlt : x / 2 ^ (8 * o) % 2 ^ (8 * w) < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (le_trans hw' (by norm_num))
  generalize hm : 2 ^ (8 * w) - 1 = m at hni
  have hpos : 0 < 2 ^ (8 * w) := by positivity
  have hm' : 2 ^ (8 * w) = m + 1 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval, toWord, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hni, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e1 : (8 * o + 64 * m) % 64 = 8 * o := by omega
  have e2 : (BitVec.toNat (6 : Word)) % 64 = 6 := rfl
  have e3 : (8 * o + 64 * m) / 2 ^ 6 = m := by norm_num; omega
  rw [e1, e2, e3, show m = 2 ^ (8 * w) - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, pow256, pow256,
    Nat.mod_eq_of_lt hlt]

end Lvm6.CompactB2
