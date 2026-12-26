import SmallCapsExtractLayout
import SmallCapsFrontMachine
import ShortFrontReadValue
import ShortFrontDenseIO

section
-- SmallCapsFrontValue
section
-- SmallCapsFrontWords
set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast

def inflateWord (packed : Proof) (field : Nat × Nat) : ByteArray :=
  packed.extract field.1 (field.1+field.2) ++ ⟨Array.replicate (8-field.2) 0⟩

def wordRun (off width : Nat) (count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => (off+i*width, width)

theorem wordRun_cons (off width count : Nat) :
    wordRun off width (count+1) = (off,width)::wordRun (off+width) width count := by
  simp only [wordRun, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, Nat.succ_mul, Nat.add_assoc]
  rw [Nat.add_comm (x*width) width]

theorem concat_append (a b : List ByteArray) : concat (a++b) = concat a ++ concat b := by
  induction a with
  | nil => simp [concat]
  | cons x xs ih =>
    change x ++ concat (xs++b) = (x ++ concat xs) ++ concat b
    rw [ih, ByteArray.append_assoc]

theorem expandRun_eq (packed : Proof) (width off count : Nat) (pref : ByteArray) :
    expandRun packed width count off pref =
      pref ++ concat ((wordRun off width count).map (inflateWord packed)) := by
  induction count generalizing off pref with
  | zero => simp [expandRun, wordRun, concat]
  | succ count ih =>
    rw [expandRun, ih, wordRun_cons, List.map_cons]
    simp [concat, inflateWord, ByteArray.append_assoc]

theorem width8_eq (packed : Proof) (off count : Nat) :
    concat ((wordRun off 8 count).map (inflateWord packed)) =
      packed.extract off (off+count*8) := by
  induction count generalizing off with
  | zero => simp [wordRun, concat]
  | succ count ih =>
    rw [wordRun_cons, List.map_cons]
    change inflateWord packed (off,8) ++ concat ((wordRun (off+8) 8 count).map (inflateWord packed)) = _
    rw [ih]
    simp only [inflateWord, Nat.sub_self, Array.replicate_zero]
    rw [show (⟨#[]⟩ : ByteArray) = ByteArray.empty from rfl, ByteArray.append_empty,
      ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1
    omega

theorem expandFields_eq (packed : Proof) (fields : List (Nat × Nat)) (off : Nat) (pref : ByteArray) :
    (expandFields packed fields off pref).1 =
      pref ++ concat ((packedSlots fields off).map (inflateWord packed)) := by
  induction fields generalizing off pref with
  | nil => simp [expandFields, packedSlots, concat]
  | cons field fields ih =>
    obtain ⟨count,width⟩ := field
    rw [expandFields, ih, packedSlots, List.map_append, concat_append]
    split
    · rename_i fixed
      subst width
      rw [show (List.range count).map (fun i => (off+i*8,8)) = wordRun off 8 count from rfl,
        width8_eq, ByteArray.append_assoc]
    · rw [expandRun_eq, ByteArray.append_assoc]
      rfl

theorem expandedFront_words {packed front : Proof} (h : expandFront packed = some front) :
    front = concat (frontSlots.map (inflateWord packed)) := by
  unfold expandFront at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · have same := Option.some.inj h
      rw [← same]
      change (expandFields packed frontWidths.toList 0 ByteArray.empty).1 = concat (frontSlots.map (inflateWord packed))
      rw [expandFields_eq, ByteArray.empty_append]
      rfl
    · contradiction

end Multiproof.SmallCaps

end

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
    change pos + width ≤ 65320 at fit
    change p.size = 151200 at size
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

end

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords SlotFits restoredValue)

theorem packedSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ frontSlots.zipIdx, SlotFits size e := by
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have valid := of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ (List.mem_of_getElem? he))
  rw [frontSlots_length] at hi
  change 5+e.1.1/8+1 < 2^64 ∧ denseBase+e.2 < 2^64 ∧ denseBase+e.2 < size
  change 1 ≤ e.1.2 ∧ e.1.2 ≤ 8 ∧ e.1.1+e.1.2 ≤ 65320 at valid
  change 33488896+9553 ≤ size at h
  change 5+e.1.1/8+1 < 2^64 ∧ 33488896+e.2 < 2^64 ∧ 33488896+e.2 < size
  exact ⟨by omega, by omega, by omega⟩

theorem packedSlots_unique : (frontSlots.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem packedSlot (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : frontSlots[j]? = some f) :
    rd (semXIR I recoverPacked s).M (denseBase+j) = restoredValue I f.1 f.2 :=
  ShortFrontAligned.recoverList_hit I frontSlots.zipIdx s inv
    (packedSlots_fits _ room) packedSlots_unique (f,j) (List.mem_zipIdx_iff_getElem?.mpr slot)

theorem fallbackSlots_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ fallbackSlots, SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ := List.mem_range.mp hj
  have hL := frontWords_range j hJ
  simp only [SlotFits]
  change 33488896+9553 ≤ size at h
  change 5+8*layoutWord j/8+1 < 2^64 ∧ 33488896+j < 2^64 ∧ 33488896+j < size
  exact ⟨by omega, by omega, by omega⟩

theorem fallbackSlots_unique : (fallbackSlots.map Prod.snd).Nodup := by
  simpa [fallbackSlots, List.map_map, Function.comp_def] using List.nodup_range (n := 8937)

theorem fallbackSlot (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} (hj : j < 8937) :
    rd (semXIR I recoverFallback s).M (denseBase+j) = I.getD (5+layoutWord j) 0 := by
  have included : ((8*layoutWord j, 8), j) ∈ fallbackSlots :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  rw [show recoverFallback = recoverList fallbackSlots from rfl,
    ShortFrontAligned.recoverList_hit I fallbackSlots s inv
      (fallbackSlots_fits _ room) fallbackSlots_unique _ included]
  simpa [restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5+layoutWord j) 0)

end Multiproof.SmallCaps
