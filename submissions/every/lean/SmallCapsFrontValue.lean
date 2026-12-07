import SmallCapsFrontWords
import ShortFrontReadValue

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm.X ShortFrontAligned

theorem inflateWord_bits (p : Proof) (off width : Nat) :
    ofLE (inflateWord p (off,width)).data.toList =
      ofLE ((p.data.toList.drop off).take width) := by
  simp only [inflateWord, ByteArray.data_append, Array.toList_append, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left, Array.toList_replicate]
  rw [ofLE_concat]
  have zero (n : Nat) : ofLE (List.replicate n (0 : UInt8)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.replicate n (0 : UInt8)).foldr (fun d a => d.toNat + 256*a) 0 = 0 at ih
      simp [List.replicate_succ, ofLE, ih]
  rw [zero]
  simp

theorem restored_slot_bits (c : Digest) (p : Proof) (L : Log) (size : p.size = packedBytes)
    (pos width : Nat) (fit : pos + width ≤ shortFrontBytes)
    (hw : width ≤ 8) :
    restoredValue (extractorInput c p L).toArray pos width =
      toWord (ofLE (inflateWord p (pos,width)).data.toList) := by
  let index := pos / 8
  let off := pos % 8
  have hFit : 8 * index + 16 ≤ p.size := by
    change pos + width ≤ 63616 at fit
    change p.size = 174400 at size
    dsimp only [index]
    omega
  have low : index < (p.size + 7) / 8 := by omega
  have high : index + 1 < (p.size + 7) / 8 := by omega
  let a := eight p (8 * index)
  let b := eight p (8 * (index + 1))
  have ha : a.length = 8 := eight_len p _ (by omega)
  have hb : b.length = 8 := eight_len p _ (by omega)
  have ho : off < 8 := Nat.mod_lt pos (by decide)
  have joined : a ++ b = (p.data.toList.drop (8 * index)).take 16 := by
    have split := List.take_append_drop 8 ((p.data.toList.drop (8 * index)).take 16)
    simpa only [a, b, eight, List.take_take, List.drop_take, List.drop_drop,
      Nat.min_eq_left (by decide : 8 ≤ 16), Nat.reduceSub,
      show 8 * index + 8 = 8 * (index + 1) by omega] using split
  have cut : ((a ++ b).drop off).take width = (p.data.toList.drop pos).take width := by
    have hpos : 8 * index + off = pos := by
      dsimp only [index, off]
      omega
    rw [joined, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, hpos]
  unfold restoredValue
  dsimp only
  rw [show (5 + pos / 8 + 1) = 5 + (pos / 8 + 1) by omega,
    physical_word_bits c p L index low, physical_word_bits c p L (index + 1) high]
  change (if off = 0 then toWord (ofLE a)
      else (toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off))) &&&
      toWord (256 ^ width - 1) = _
  have select :
      (if off = 0 then toWord (ofLE a)
        else (toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off))) =
        (toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off)) := by
    by_cases zero : off = 0
    · simp [zero, BitVec.shiftLeft_eq_zero]
    · rw [if_neg zero]
  rw [select, CompactEndian.extract_bytes a b ha hb off width (by omega) hw, cut,
    inflateWord_bits p pos width]

end Multiproof.SmallCaps
