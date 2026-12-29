import Lvm6XTop

-- ShortFrontEndian.lean
section
namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X
theorem ofLE_concat (a b:List UInt8):ofLE (a ++ b)=ofLE a + 256 ^ a.length * ofLE b:=by
  induction a with
  | nil => simp [ofLE]
  | cons x a ih =>
    rw [List.cons_append,ofLE_cons,ih,ofLE_cons,List.length_cons,Nat.pow_succ]
    ring
private theorem bound4 (a:List UInt8) (h:a.length=4):ofLE a < 4294967296:=by
  have hh:=ofLE_lt a
  rwa [h] at hh
private theorem bound8 (a b:List UInt8) (ha:a.length=4) (hb:b.length=4) :
    ofLE (a ++ b) < 2^64:=by
  have fit:=ofLE_lt (a ++ b)
  rw [List.length_append,ha,hb] at fit
  norm_num at fit ⊢
  exact fit
theorem low_four (a b:List UInt8) (ha:a.length=4) (hb:b.length=4) :
    toWord (ofLE (a ++ b)) &&& 0xffffffff=toWord (ofLE a):=by
  apply BitVec.eq_of_toNat_eq
  have fit:=bound4 a ha
  rw [BitVec.toNat_and,toNat_toWord (bound8 a b ha hb),toNat_toWord (by omega),
    ofLE_concat,ha]
  change (ofLE a + 4294967296 * ofLE b) &&& (2^32 - 1)=ofLE a
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem high_four (a b:List UInt8) (ha:a.length=4) (hb:b.length=4) :
    toWord (ofLE (a ++ b)) >>> 32=toWord (ofLE b):=by
  apply BitVec.eq_of_toNat_eq
  have fit:=bound4 a ha
  have fitB:=bound4 b hb
  rw [BitVec.toNat_ushiftRight,toNat_toWord (bound8 a b ha hb),toNat_toWord (by omega),
    Nat.shiftRight_eq_div_pow,ofLE_concat,ha]
  change (ofLE a + 4294967296 * ofLE b) / 4294967296=ofLE b
  omega
theorem shifted_low_four (a b:List UInt8) (ha:a.length=4) (hb:b.length=4) :
    toWord (ofLE (a ++ b)) <<< 32=toWord (4294967296 * ofLE a):=by
  apply BitVec.eq_of_toNat_eq
  have fit:=bound4 a ha
  have fitB:=bound4 b hb
  rw [BitVec.toNat_shiftLeft,toNat_toWord (bound8 a b ha hb),toNat_toWord (by omega),
    Nat.shiftLeft_eq,ofLE_concat,ha]
  change ((ofLE a + 4294967296 * ofLE b) * 4294967296) % 18446744073709551616 =
    4294967296 * ofLE a
  omega
theorem joined_at_half (a b c d:List UInt8) (ha:a.length=4) (hb:b.length=4)
    (hc:c.length=4) (hd:d.length=4) :
    (toWord (ofLE (a ++ b)) >>> 32) + (toWord (ofLE (c ++ d)) <<< 32)=toWord (ofLE (b ++ c)):=by
  rw [high_four a b ha hb,shifted_low_four c d hc hd,ofLE_concat,hb]
  change XOp.add.eval (toWord (ofLE b)) (toWord (4294967296 * ofLE c))=_
  rw [add_toWord]
  rfl
end ShortFrontAligned
end

-- CompactEndian.lean
section
namespace CompactEndian
open RecursionFast ShortFrontAligned Lvm.X
theorem ofLE_split (xs:List UInt8) (n:Nat) (h:n≤xs.length) :
    ofLE xs=ofLE (xs.take n) + 256 ^ n * ofLE (xs.drop n):=by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [ofLE_concat,List.length_take,Nat.min_eq_left h]
theorem ofLE_take_mod (xs:List UInt8) (n:Nat) (h:n≤xs.length) :
    ofLE xs % 256 ^ n=ofLE (xs.take n):=by
  have small:=ofLE_lt (xs.take n)
  rw [List.length_take,Nat.min_eq_left h] at small
  rw [ofLE_split xs n h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
theorem ofLE_drop_div (xs:List UInt8) (n:Nat) (h:n≤xs.length) :
    ofLE xs / 256 ^ n=ofLE (xs.drop n):=by
  have small:=ofLE_lt (xs.take n)
  rw [List.length_take,Nat.min_eq_left h] at small
  rw [ofLE_split xs n h,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small,Nat.zero_add]
private theorem pow_split (off:Nat) (ho:off≤8) :
    256 ^ 8=256 ^ off * 256 ^ (8 - off):=by
  rw [← Nat.pow_add,Nat.add_sub_of_le ho]
theorem concat_div (a b:List UInt8) (ha:a.length=8) (off:Nat) (ho:off≤8) :
    ofLE (a ++ b) / 256 ^ off=ofLE a / 256 ^ off + 256 ^ (8 - off) * ofLE b:=by
  rw [ofLE_concat,ha,pow_split off ho,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by positivity)]
theorem unaligned_word (a b:List UInt8) (ha:a.length=8) (hb:b.length=8)
    (off:Nat) (ho:off≤8) :
    (toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off)) =
      toWord (ofLE ((a ++ b).drop off)):=by
  apply BitVec.eq_of_toNat_eq
  have ba:ofLE a < 2 ^ 64:=by simpa [ha] using ofLE_lt a
  have bb:ofLE b < 2 ^ 64:=by simpa [hb] using ofLE_lt b
  have f:off≤(a ++ b).length:=by simp [ha,hb]; omega
  have h1:2 ^ (8 * off)=256 ^ off:=by rw [Nat.pow_mul]
  have h2:2 ^ (64 - 8 * off)=256 ^ (8 - off):=by
    rw [show 64 - 8 * off=8 * (8 - off) by omega,Nat.pow_mul]
  rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,toNat_toWord ba,toNat_toWord bb]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,h1,h2,← ofLE_drop_div _ _ f,concat_div a b ha off ho]
  simp [toWord,Nat.add_mod_mod,Nat.mul_comm]
theorem extract_bytes (a b:List UInt8) (ha:a.length=8) (hb:b.length=8)
    (off width:Nat) (ho:off≤8) (hw:width≤8) :
    ((toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off))) &&&
        toWord (256 ^ width - 1) =
      toWord (ofLE (((a ++ b).drop off).take width)):=by
  rw [unaligned_word a b ha hb off ho]
  apply BitVec.eq_of_toNat_eq
  have f:width≤((a ++ b).drop off).length:=by simp [ha,hb]; omega
  have hpow:256 ^ width≤2 ^ 64:=by
    exact (Nat.pow_le_pow_right (by decide:0 < 256) hw).trans (by decide)
  have wpos:0 < 256 ^ width:=by positivity
  have hm:256 ^ width∣2 ^ 64:=⟨256 ^ (8 - width),pow_split width hw⟩
  have hbits:256 ^ width=2 ^ (8 * width):=by rw [Nat.pow_mul]
  have small:=ofLE_lt (((a ++ b).drop off).take width)
  rw [List.length_take,Nat.min_eq_left f] at small
  rw [BitVec.toNat_and,toNat_toWord (by omega:256 ^ width - 1 < 2 ^ 64),
    toNat_toWord (by omega:ofLE (((a ++ b).drop off).take width) < 2 ^ 64),
    hbits,Nat.and_two_pow_sub_one_eq_mod,← hbits]
  simp only [toWord,BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ hm,ofLE_take_mod _ _ f]
end CompactEndian
end

-- ShortFrontReadValue.lean
section
namespace ShortFrontAligned
open RecursionFast Lvm.X
private theorem pack_word_at (bytes:List UInt8) {w:Nat} (hw:w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0=toWord (ofLE ((bytes.drop (8 * w)).take 8)):=by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]
def eight (p:Proof) (offset:Nat):List UInt8:=(p.data.toList.drop offset).take 8
theorem eight_len (p:Proof) (offset:Nat) (h:offset + 8≤p.size) :
    (eight p offset).length=8:=by
  unfold eight
  rw [List.length_take,List.length_drop,Array.length_toList,ByteArray.size_data,Nat.min_eq_left (by omega)]
theorem physical_word_bits (c:Digest) (p:Proof) (L:Log) (index:Nat)
    (h:index < (p.size + 7) / 8) :
    (extractorInput c p L).toArray.getD (5 + index) 0 =
      toWord (ofLE (eight p (8 * index))):=by
  rw [getD_toArray,tape_getD_proof c p L h,← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList,ByteArray.size_data]; exact h)]
  rfl
theorem mask_word_eight (w:Word):w &&& toWord (256 ^ 8 - 1)=w:=by
  rw [show toWord (256 ^ 8 - 1)=BitVec.allOnes 64 by decide]
  exact BitVec.and_allOnes
def restoredValue (I:Array Word) (pos width:Nat):Word :=
  let first:=I.getD (5 + pos / 8) 0
  let off:=pos % 8
  let joined:=if off=0 then first
    else (first >>> (8 * off)) + (I.getD (5 + pos / 8 + 1) 0 <<< (64 - 8 * off))
  joined &&& toWord (256 ^ width - 1)
end ShortFrontAligned
end
