import ShortFrontEndian

namespace CompactEndian
open RecursionFast ShortFrontAligned Lvm.X

theorem ofLE_split (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs = ofLE (xs.take n) + 256 ^ n * ofLE (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [ofLE_concat, List.length_take, Nat.min_eq_left h]

theorem ofLE_take_mod (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs % 256 ^ n = ofLE (xs.take n) := by
  have small := ofLE_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left h] at small
  rw [ofLE_split xs n h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

theorem ofLE_drop_div (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs / 256 ^ n = ofLE (xs.drop n) := by
  have small := ofLE_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left h] at small
  rw [ofLE_split xs n h, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small, Nat.zero_add]

private theorem pow_split (off : Nat) (ho : off ≤ 8) :
    256 ^ 8 = 256 ^ off * 256 ^ (8 - off) := by
  rw [← Nat.pow_add, Nat.add_sub_of_le ho]

theorem concat_div (a b : List UInt8) (ha : a.length = 8) (off : Nat) (ho : off ≤ 8) :
    ofLE (a ++ b) / 256 ^ off = ofLE a / 256 ^ off + 256 ^ (8 - off) * ofLE b := by
  rw [ofLE_concat, ha, pow_split off ho, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]

theorem unaligned_word (a b : List UInt8) (ha : a.length = 8) (hb : b.length = 8)
    (off : Nat) (ho : off ≤ 8) :
    (toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off)) =
      toWord (ofLE ((a ++ b).drop off)) := by
  apply BitVec.eq_of_toNat_eq
  have ba : ofLE a < 2 ^ 64 := by simpa [ha] using ofLE_lt a
  have bb : ofLE b < 2 ^ 64 := by simpa [hb] using ofLE_lt b
  have f : off ≤ (a ++ b).length := by simp [ha, hb]; omega
  have h1 : 2 ^ (8 * off) = 256 ^ off := by rw [Nat.pow_mul]
  have h2 : 2 ^ (64 - 8 * off) = 256 ^ (8 - off) := by
    rw [show 64 - 8 * off = 8 * (8 - off) by omega, Nat.pow_mul]
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, toNat_toWord ba, toNat_toWord bb]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, h1, h2, ← ofLE_drop_div _ _ f, concat_div a b ha off ho]
  simp [toWord, Nat.add_mod_mod, Nat.mul_comm]

theorem extract_bytes (a b : List UInt8) (ha : a.length = 8) (hb : b.length = 8)
    (off width : Nat) (ho : off ≤ 8) (hw : width ≤ 8) :
    ((toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off))) &&&
        toWord (256 ^ width - 1) =
      toWord (ofLE (((a ++ b).drop off).take width)) := by
  rw [unaligned_word a b ha hb off ho]
  apply BitVec.eq_of_toNat_eq
  have f : width ≤ ((a ++ b).drop off).length := by simp [ha, hb]; omega
  have hpow : 256 ^ width ≤ 2 ^ 64 := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 256) hw).trans (by decide)
  have wpos : 0 < 256 ^ width := by positivity
  have hm : 256 ^ width ∣ 2 ^ 64 := ⟨256 ^ (8 - width), pow_split width hw⟩
  have hbits : 256 ^ width = 2 ^ (8 * width) := by rw [Nat.pow_mul]
  have small := ofLE_lt (((a ++ b).drop off).take width)
  rw [List.length_take, Nat.min_eq_left f] at small
  rw [BitVec.toNat_and, toNat_toWord (by omega : 256 ^ width - 1 < 2 ^ 64),
    toNat_toWord (by omega : ofLE (((a ++ b).drop off).take width) < 2 ^ 64),
    hbits, Nat.and_two_pow_sub_one_eq_mod, ← hbits]
  simp only [toWord, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ hm, ofLE_take_mod _ _ f]

private theorem pow2_split (off : Nat) (ho : off ≤ 64) :
    2 ^ 64 = 2 ^ off * 2 ^ (64 - off) := by
  rw [← Nat.pow_add, Nat.add_sub_of_le ho]

theorem concat_div_bits (a b : List UInt8) (ha : a.length = 8) (off : Nat) (ho : off ≤ 64) :
    ofLE (a ++ b) / 2 ^ off = ofLE a / 2 ^ off + 2 ^ (64 - off) * ofLE b := by
  rw [ofLE_concat, ha, show 256 ^ 8 = 2 ^ 64 by decide, pow2_split off ho, Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity)]

theorem unaligned_bits (a b : List UInt8) (ha : a.length = 8) (hb : b.length = 8)
    (off : Nat) (ho : 0 < off) (hm : off < 64) :
    (toWord (ofLE a) >>> off) + (toWord (ofLE b) <<< (64 - off)) =
      toWord (ofLE (a ++ b) / 2 ^ off) := by
  apply BitVec.eq_of_toNat_eq
  have ba : ofLE a < 2 ^ 64 := by simpa [ha] using ofLE_lt a
  have bb : ofLE b < 2 ^ 64 := by simpa [hb] using ofLE_lt b
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, toNat_toWord ba, toNat_toWord bb]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, concat_div_bits a b ha off (by omega)]
  simp [toWord, Nat.add_mod_mod, Nat.mul_comm]

theorem extract_bits_ite (a b : List UInt8) (ha : a.length = 8) (hb : b.length = 8)
    (off bw : Nat) (ho : off < 64) (hw : bw ≤ 64) :
    (if off = 0 then toWord (ofLE a)
     else (toWord (ofLE a) >>> off) + (toWord (ofLE b) <<< (64 - off))) &&&
        toWord (2 ^ bw - 1) =
      toWord ((ofLE (a ++ b) / 2 ^ off) % 2 ^ bw) := by
  have ba : ofLE a < 2 ^ 64 := by simpa [ha] using ofLE_lt a
  have hpow : 2 ^ bw ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have wpos : 0 < 2 ^ bw := by positivity
  have hm : 2 ^ bw ∣ 2 ^ 64 := ⟨2 ^ (64 - bw), pow2_split bw hw⟩
  have hval : (if off = 0 then toWord (ofLE a)
      else (toWord (ofLE a) >>> off) + (toWord (ofLE b) <<< (64 - off))) =
      toWord (ofLE (a ++ b) / 2 ^ off) := by
    by_cases hz : off = 0
    · subst hz
      simp only [↓reduceIte, Nat.pow_zero, Nat.div_one]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_toWord ba, ofLE_concat, ha]
      simp [toWord, show 256 ^ 8 = 2 ^ 64 by decide]; omega
    · rw [if_neg hz, unaligned_bits a b ha hb off (Nat.pos_of_ne_zero hz) ho]
  rw [hval]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_toWord (by omega : 2 ^ bw - 1 < 2 ^ 64),
    toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ wpos) hpow),
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [toWord, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ hm]

end CompactEndian

