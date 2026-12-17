import SmallCapsFrontWords
import ShortFrontReadValue

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm.X ShortFrontAligned

private theorem u64ToLE_ofLE (w : UInt64) :
    ofLE (u64ToLE w).data.toList = w.toNat := by
  have hw : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hsh : ∀ (k : UInt64), k.toNat < 64 → (w >>> k).toNat = w.toNat / 2 ^ k.toNat := by
    intro k hk
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  simp only [u64ToLE, ofLE, List.foldr_cons, List.foldr_nil, UInt64.toNat_toUInt8]
  rw [hsh 8 (by decide), hsh 16 (by decide), hsh 24 (by decide),
    hsh 32 (by decide), hsh 40 (by decide), hsh 48 (by decide), hsh 56 (by decide)]
  change w.toNat % 256 + 256 * (w.toNat / 256 % 256 + 256 * (w.toNat / 65536 % 256 +
    256 * (w.toNat / 16777216 % 256 + 256 * (w.toNat / 4294967296 % 256 +
    256 * (w.toNat / 1099511627776 % 256 + 256 * (w.toNat / 281474976710656 % 256 +
    256 * (w.toNat / 72057594037927936 % 256 + 256 * 0))))))) = w.toNat
  omega

private theorem eight_eq_list (p : Proof) (o : Nat) (h : o + 8 ≤ p.size) :
    eight p o = [p[o]'(by omega), p[o+1]'(by omega), p[o+2]'(by omega), p[o+3]'(by omega),
                 p[o+4]'(by omega), p[o+5]'(by omega), p[o+6]'(by omega), p[o+7]'(by omega)] := by
  have hlen := eight_len p o h
  apply List.ext_getElem (by rw [hlen]; rfl)
  intro i hi1 _
  have hi8 : i < 8 := by omega
  simp only [eight, List.getElem_take, List.getElem_drop]
  have hget : p.data.toList[o + i]'(by simp; omega) = p[o + i]'(by omega) := rfl
  rw [hget]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem u8_shl_toNat (b : UInt8) (k : UInt64) (hk : k.toNat ≤ 56) :
    (b.toUInt64 <<< k).toNat = b.toNat * 2 ^ k.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hpow : 2 ^ k.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : k.toNat < 64),
    UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by
    calc b.toNat * 2 ^ k.toNat < 256 * 2 ^ 56 := by nlinarith
      _ = 2 ^ 64 := by decide)

private theorem readU64LEFast_eq (p : Proof) (o : Nat) (h : o + 8 ≤ p.size) :
    (readU64LEFast p o).toBitVec = toWord (ofLE (eight p o)) := by
  rw [eight_eq_list p o h]
  apply BitVec.eq_of_toNat_eq
  unfold readU64LEFast
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
    dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  have b0 := (p[o]'(by omega)).toBitVec.isLt
  have b1 := (p[o+1]'(by omega)).toBitVec.isLt
  have b2 := (p[o+2]'(by omega)).toBitVec.isLt
  have b3 := (p[o+3]'(by omega)).toBitVec.isLt
  have b4 := (p[o+4]'(by omega)).toBitVec.isLt
  have b5 := (p[o+5]'(by omega)).toBitVec.isLt
  have b6 := (p[o+6]'(by omega)).toBitVec.isLt
  have b7 := (p[o+7]'(by omega)).toBitVec.isLt
  change (p[o].toUInt64 + (p[o+1].toUInt64 <<< 8) + (p[o+2].toUInt64 <<< 16) +
    (p[o+3].toUInt64 <<< 24) + (p[o+4].toUInt64 <<< 32) + (p[o+5].toUInt64 <<< 40) +
    (p[o+6].toUInt64 <<< 48) + (p[o+7].toUInt64 <<< 56)).toNat = (toWord (ofLE _)).toNat
  simp only [UInt64.toNat_add, UInt8.toNat_toUInt64,
    u8_shl_toNat _ 8 (by decide), u8_shl_toNat _ 16 (by decide), u8_shl_toNat _ 24 (by decide),
    u8_shl_toNat _ 32 (by decide), u8_shl_toNat _ 40 (by decide), u8_shl_toNat _ 48 (by decide),
    u8_shl_toNat _ 56 (by decide), ofLE, List.foldr_cons, List.foldr_nil, toWord, BitVec.toNat_ofNat]
  norm_num only [UInt64.toNat_ofNat]
  change (((((((_ + _ * 256) % 2^64 + _ * 65536) % 2^64 + _ * 16777216) % 2^64 + _ * 4294967296) % 2^64 + _ * 1099511627776) % 2^64 + _ * 281474976710656) % 2^64 + _ * 72057594037927936) % 2^64 = _
  omega

private theorem readBitU64_eq (c : Digest) (p : Proof) (L : Log) (size : p.size = packedBytes)
    (bitPos bw : Nat) (fit : bitPos + bw ≤ 8 * shortFrontBytes) (hw : bw ≤ 64) :
    (readBitU64 p bitPos bw).toBitVec =
      restoredValue (extractorInput c p L).toArray bitPos bw := by
  let idx := bitPos / 64
  let off := bitPos % 64
  have hFit : 8 * idx + 16 ≤ p.size := by
    change bitPos + bw ≤ 8 * 64048 at fit
    change p.size = 145824 at size
    dsimp only [idx]
    omega
  have low : idx < (p.size + 7) / 8 := by omega
  have high : idx + 1 < (p.size + 7) / 8 := by omega
  have hw0 : (readU64LEFast p (8 * idx)).toBitVec = (extractorInput c p L).toArray.getD (5 + idx) 0 := by
    rw [readU64LEFast_eq p (8 * idx) (by omega), physical_word_bits c p L idx low]
  have hw1 : (readU64LEFast p (8 * (idx + 1))).toBitVec =
      (extractorInput c p L).toArray.getD (5 + idx + 1) 0 := by
    rw [readU64LEFast_eq p (8 * (idx + 1)) (by omega),
      show 5 + idx + 1 = 5 + (idx + 1) by omega, physical_word_bits c p L (idx + 1) high]
  have hoff : off < 64 := Nat.mod_lt bitPos (by decide : 0 < 64)
  have hjoin :
      (if off = 0 then readU64LEFast p (8 * idx)
       else (readU64LEFast p (8 * idx) >>> off.toUInt64) +
         (readU64LEFast p (8 * (idx + 1)) <<< (64 - off).toUInt64)).toBitVec =
      (if off = 0 then (extractorInput c p L).toArray.getD (5 + idx) 0
       else ((extractorInput c p L).toArray.getD (5 + idx) 0 >>> off) +
         ((extractorInput c p L).toArray.getD (5 + idx + 1) 0 <<< (64 - off))) := by
    by_cases hz : off = 0
    · rw [if_pos hz, if_pos hz, hw0]
    · rw [if_neg hz, if_neg hz]
      apply BitVec.eq_of_toNat_eq
      have h0n : (readU64LEFast p (8 * idx)).toNat = ((extractorInput c p L).toArray.getD (5 + idx) 0).toNat :=
        congrArg BitVec.toNat hw0
      have h1n : (readU64LEFast p (8 * (idx + 1))).toNat = ((extractorInput c p L).toArray.getD (5 + idx + 1) 0).toNat :=
        congrArg BitVec.toNat hw1
      have ho1 : off.toUInt64.toNat % 64 = off := by
        change (off % 2 ^ 64) % 64 = off; omega
      have ho2 : (64 - off).toUInt64.toNat % 64 = 64 - off := by
        change ((64 - off) % 2 ^ 64) % 64 = 64 - off; omega
      change ((readU64LEFast p (8 * idx) >>> off.toUInt64) +
        (readU64LEFast p (8 * (idx + 1)) <<< (64 - off).toUInt64)).toNat = _
      rw [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
        BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        ho1, ho2, h0n, h1n]
  unfold readBitU64 restoredValue
  dsimp only [idx, off] at hjoin ⊢
  by_cases hb : bw = 64
  · rw [if_pos hb, hb, mask_word_eight, hjoin]
  · rw [if_neg hb, UInt64.toBitVec_and, hjoin]
    have hmask : (((1 : UInt64) <<< bw.toUInt64) - 1).toBitVec = toWord (2 ^ bw - 1) := by
      apply BitVec.eq_of_toNat_eq
      have hbw : bw < 64 := by omega
      have h1 : ((1 : UInt64) <<< bw.toUInt64).toNat = 2 ^ bw := by
        rw [UInt64.toNat_shiftLeft]
        have hmod : bw.toUInt64.toNat % 64 = bw := by
          change (bw % 2 ^ 64) % 64 = bw; omega
        rw [hmod, UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hbw)
      have hpow : 1 ≤ 2 ^ bw := Nat.one_le_two_pow
      have hlt : 2 ^ bw < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hbw
      change (((1 : UInt64) <<< bw.toUInt64) - 1).toNat = (toWord (2 ^ bw - 1)).toNat
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact hpow),
        h1, UInt64.toNat_one, toNat_toWord (by omega)]
    rw [hmask]

theorem restored_slot_bits (c : Digest) (p : Proof) (L : Log) (size : p.size = packedBytes)
    (bitPos bw : Nat) (fit : bitPos + bw ≤ 8 * shortFrontBytes)
    (hw : bw ≤ 64) :
    restoredValue (extractorInput c p L).toArray bitPos bw =
      toWord (ofLE (inflateWord p (bitPos, bw)).data.toList) := by
  unfold inflateWord
  dsimp only
  by_cases h64 : bw = 64 ∧ bitPos % 64 = 0
  · rw [if_pos h64]
    rcases h64 with ⟨rfl, hmod⟩
    have hidx : bitPos / 8 = 8 * (bitPos / 64) := by omega
    have hFit : 8 * (bitPos / 64) + 8 ≤ p.size := by
      change bitPos + 64 ≤ 8 * 64048 at fit
      change p.size = 145824 at size
      omega
    have low : bitPos / 64 < (p.size + 7) / 8 := by omega
    unfold restoredValue
    dsimp only
    rw [if_pos hmod, mask_word_eight, physical_word_bits c p L (bitPos / 64) low, hidx]
    congr 2
    simp [eight, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left]
  · rw [if_neg h64, u64ToLE_ofLE, ← readBitU64_eq c p L size bitPos bw fit hw]
    apply BitVec.eq_of_toNat_eq
    have hlt : (readBitU64 p bitPos bw).toNat < 2 ^ 64 := (readBitU64 p bitPos bw).toBitVec.isLt
    rw [toNat_toWord hlt]
    rfl

end Multiproof.SmallCaps
