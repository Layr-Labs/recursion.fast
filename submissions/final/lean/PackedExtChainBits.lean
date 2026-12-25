import ShortFrontBMachine
import Lvm6XFront

section ScopePackedExtChainBits


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

theorem ofLE_drop (xs : List UInt8) (n : Nat) :
    ofLE (xs.drop n) = ofLE xs / 256 ^ n := by
  by_cases h : n ≤ xs.length
  · exact (ofLE_drop_div xs n h).symm
  have sm := lt_of_lt_of_le (ofLE_lt xs) (Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ n))
  rw [List.drop_eq_nil_of_le (by omega), Nat.div_eq_of_lt sm]
  rfl

theorem ofLE_low (xs : List UInt8) (n : Nat) :
    ofLE (xs.take n) = ofLE xs % 256 ^ n := by
  by_cases h : n ≤ xs.length
  · exact (ofLE_take_mod xs n h).symm
  have sm := lt_of_lt_of_le (ofLE_lt xs) (Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ n))
  rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt sm]

theorem getLE64_total (p : Proof) (off : Nat) :
    getLE64Nat p off = ofLE p.data.toList / 256 ^ off % 2 ^ 64 := by
  have he (k : Nat) : ((p.data.toList.drop off).getD k 0).toNat = byteNatD p (off+k) := by
    unfold byteNatD
    split
    next h =>
      rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_drop]
      rfl
    next h => rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
  rw [← ofLE_drop,show 2^64 = (256:Nat)^8 by decide,← ofLE_low,ofLE_take]
  norm_num only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.add_zero,he,getLE64Nat]
  omega

theorem div_low (x bit width top : Nat) (fit : bit + width ≤ top) :
    (x % 2 ^ top / 2 ^ bit) % 2 ^ width = (x / 2 ^ bit) % 2 ^ width := by
  have h : top = bit + (top-bit) := by omega
  rw [show 2 ^ top = 2 ^ bit * 2 ^ (top-bit) by rw [← Nat.pow_add,← h],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

theorem join_limbs (x sh width : Nat) (hs : sh < 64) (hw : width ≤ 64) :
    (x % 2 ^ 64 / 2 ^ sh + 2 ^ (64-sh) * (x / 2 ^ 64 % 2 ^ 64)) % 2 ^ 64 % 2 ^ width =
      x / 2 ^ sh % 2 ^ width := by
  have h : x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64 % 2 ^ 64) = x % 2 ^ 128 := by
    have e := Nat.mod_add_div (x % (2^64 * 2^64)) (2^64)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at e
    exact e
  have h' := congrArg (· / 2 ^ sh) h
  have eq (z : Nat) : 2 ^ 64 * z = 2 ^ sh * (2 ^ (64-sh) * z) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  simp only [eq,Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ sh)] at h'
  rw [h',Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hw),div_low _ _ _ _ (by omega)]

theorem extract_all (p : Proof) (bit width : Nat) (hw : width ≤ 64) :
    extractBitsNat p bit width = ofLE p.data.toList / 2 ^ bit % 2 ^ width := by
  let k := bit / 64
  have pow (i : Nat) : (256 : Nat) ^ (8*i) = 2 ^ (64*i) := by
    rw [Nat.pow_mul, Nat.pow_mul]
  have next : (256 : Nat) ^ (8*(k+1)) = 256^(8*k) * 2^64 := by
    rw [Nat.mul_add,Nat.pow_add]; rfl
  change ((getLE64Nat p (8*k) / 2 ^ (bit%64) + 2 ^ (64-bit%64) * getLE64Nat p (8*(k+1))) %
    2^64) % 2^width = _
  rw [getLE64_total,getLE64_total,next,← Nat.div_div_eq_div_mul,
    join_limbs _ _ _ (Nat.mod_lt _ (by decide)) hw,pow,Nat.div_div_eq_div_mul,← Nat.pow_add,
    Nat.div_add_mod bit 64]

theorem extract_slice (p : Proof) (a b bit width : Nat) (hw : width ≤ 64) (fit : bit + width ≤ 8*(b-a)) :
    extractBitsNat (p.extract a b) bit width = extractBitsNat p (8*a+bit) width := by
  rw [extract_all _ _ _ hw,extract_all _ _ _ hw]
  simp only [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,ofLE_low,ofLE_drop]
  have pow (i : Nat) : (256 : Nat)^i = 2^(8*i) := by rw [Nat.pow_mul]
  rw [pow,pow,div_low _ _ _ _ fit,Nat.div_div_eq_div_mul,← Nat.pow_add]

def stream (π : Proof) := π.extract 1 7 ++ π.extract 6088 6208

theorem extract_stream (π : Proof) (hp : 6208 ≤ π.size)
    (bit width : Nat) (hw : width ≤ 64) (fit : bit + width ≤ 1008)
    (aligned : bit + width ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ width = 7) :
    extractBitsNat (stream π) bit width =
      if bit + width ≤ 48 then extractBitsNat π (8+bit) width
      else if 48 ≤ bit then extractBitsNat π (8*6088+(bit-48)) width
      else extractBitsNat π 54 2 + 4 * extractBitsNat π (8*6088) 5 := by
  let a := π.extract 1 7
  let b := π.extract 6088 6208
  have ha : a.data.toList.length = 6 := by simp [a]; omega
  have high : ofLE (stream π).data.toList / 2^48 = ofLE b.data.toList := by
    change ofLE (a ++ b).data.toList / 2^48 = _
    simp only [ByteArray.data_append,Array.toList_append]
    rw [show (2:Nat)^48 = 256^a.data.toList.length by rw [ha]; decide,
      ofLE_drop_div _ _ (by simp),List.drop_left]
  have low : ofLE (stream π).data.toList % 2^48 = ofLE a.data.toList := by
    change ofLE (a ++ b).data.toList % 2^48 = _
    simp only [ByteArray.data_append,Array.toList_append]
    rw [show (2:Nat)^48 = 256^a.data.toList.length by rw [ha]; decide,
      ofLE_take_mod _ _ (by simp),List.take_left]
  split
  next h =>
    rw [← extract_slice π 1 7 bit width hw h,extract_all _ _ _ hw,extract_all _ _ _ hw,
      ← low, div_low _ _ _ _ h]
  next h =>
    split
    next h' =>
      rw [← extract_slice π 6088 6208 (bit-48) width hw (by omega),extract_all _ _ _ hw,
        extract_all _ _ _ hw,← high,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le h']
    next h' =>
      obtain ⟨rfl,rfl⟩ : bit = 46 ∧ width = 7 := by omega
      change extractBitsNat (stream π) 46 7 =
        extractBitsNat π (8*1+46) 2 + 4 * extractBitsNat π (8*6088+0) 5
      rw [← extract_slice π 1 7 46 2 (by decide) (by decide),
        ← extract_slice π 6088 6208 0 5 (by decide) (by decide),
        extract_all _ _ _ (by decide),extract_all _ _ _ (by decide),extract_all _ _ _ (by decide),
        ← low,← high]
      omega

end Packed674.Machine.Chain

end ScopePackedExtChainBits
