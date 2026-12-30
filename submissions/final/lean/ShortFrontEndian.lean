import Lvm6XTop

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X

theorem ofLE_concat (a b : List UInt8) : ofLE (a ++ b) = ofLE a + 256 ^ a.length * ofLE b := by
  induction a with
  | nil => simp [ofLE]
  | cons x a ih =>
    rw [List.cons_append, ofLE_cons, ih, ofLE_cons, List.length_cons, Nat.pow_succ]
    ring

private theorem bound4 (a : List UInt8) (h : a.length = 4) : ofLE a < 4294967296 := by
  have hh := ofLE_lt a
  rwa [h] at hh

private theorem bound8 (a b : List UInt8) (ha : a.length = 4) (hb : b.length = 4) :
    ofLE (a ++ b) < 2^64 := by
  have fit := ofLE_lt (a ++ b)
  rw [List.length_append, ha, hb] at fit
  norm_num at fit ⊢
  exact fit

theorem low_four (a b : List UInt8) (ha : a.length = 4) (hb : b.length = 4) :
    toWord (ofLE (a ++ b)) &&& 0xffffffff = toWord (ofLE a) := by
  apply BitVec.eq_of_toNat_eq
  have fit := bound4 a ha
  rw [BitVec.toNat_and, toNat_toWord (bound8 a b ha hb), toNat_toWord (by omega),
    ofLE_concat, ha]
  change (ofLE a + 4294967296 * ofLE b) &&& (2^32 - 1) = ofLE a
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem high_four (a b : List UInt8) (ha : a.length = 4) (hb : b.length = 4) :
    toWord (ofLE (a ++ b)) >>> 32 = toWord (ofLE b) := by
  apply BitVec.eq_of_toNat_eq
  have fit := bound4 a ha
  have fitB := bound4 b hb
  rw [BitVec.toNat_ushiftRight, toNat_toWord (bound8 a b ha hb), toNat_toWord (by omega),
    Nat.shiftRight_eq_div_pow, ofLE_concat, ha]
  change (ofLE a + 4294967296 * ofLE b) / 4294967296 = ofLE b
  omega

theorem shifted_low_four (a b : List UInt8) (ha : a.length = 4) (hb : b.length = 4) :
    toWord (ofLE (a ++ b)) <<< 32 = toWord (4294967296 * ofLE a) := by
  apply BitVec.eq_of_toNat_eq
  have fit := bound4 a ha
  have fitB := bound4 b hb
  rw [BitVec.toNat_shiftLeft, toNat_toWord (bound8 a b ha hb), toNat_toWord (by omega),
    Nat.shiftLeft_eq, ofLE_concat, ha]
  change ((ofLE a + 4294967296 * ofLE b) * 4294967296) % 18446744073709551616 =
    4294967296 * ofLE a
  omega

theorem joined_at_half (a b c d : List UInt8) (ha : a.length = 4) (hb : b.length = 4)
    (hc : c.length = 4) (hd : d.length = 4) :
    (toWord (ofLE (a ++ b)) >>> 32) + (toWord (ofLE (c ++ d)) <<< 32) = toWord (ofLE (b ++ c)) := by
  rw [high_four a b ha hb, shifted_low_four c d hc hd, ofLE_concat, hb]
  change XOp.add.eval (toWord (ofLE b)) (toWord (4294967296 * ofLE c)) = _
  rw [add_toWord]
  rfl

end ShortFrontAligned
