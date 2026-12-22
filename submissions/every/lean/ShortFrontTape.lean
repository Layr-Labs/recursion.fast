import ShortFrontDenseShape
import ShortFrontRecoverFold

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

attribute [local irreducible] layout expandFront
private theorem pack_word_at (bytes : List UInt8) {w : Nat} (hw : w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0 = toWord (ofLE ((bytes.drop (8 * w)).take 8)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]

private theorem probe_shared_suffix (c : Digest) (p v : Proof) (L : Log)
    (hs : v.size = p.size) (tail : v.data.toList.drop logicalFront = p.data.toList.drop logicalFront)
    (j : Nat) (hstart : denseWords ≤ j) (hstop : j < (p.size + 7) / 8) :
    (extractorInput c v L).getD (5 + j) 0 = (extractorInput c p L).getD (5 + j) 0 := by
  have hvirt : j < (v.size + 7) / 8 := by rw [hs]; exact hstop
  have ha := tape_getD_proof c v L hvirt
  have hr := tape_getD_proof c p L hstop
  rw [ha, hr, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hvirt),
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hstop)]
  have cut : logicalFront + (8 * j - logicalFront) = 8 * j := by
    change 11819 ≤ j at hstart
    change 94552 + (8 * j - 94552) = 8 * j
    omega
  rw [← cut, ← List.drop_drop, tail, List.drop_drop]

theorem tape_length_eq (c : Digest) (p v : Proof) (L : Log) (hs : v.size = p.size) :
    (extractorInput c v L).length = (extractorInput c p L).length := by
  rw [tape_eq c v L, tape_eq c p L]
  simp only [List.length_append, packBytes_length, Array.length_toList, ByteArray.size_data, hs]

theorem tape_outside_prefix (c : Digest) (p v : Proof) (L : Log)
    (hv : v.size = p.size) (tail : v.data.toList.drop logicalFront = p.data.toList.drop logicalFront)
    (index : Nat) (hout : ¬ (5 ≤ index ∧ index < 5 + denseWords)) :
    (extractorInput c v L).toArray.getD index 0 =
      (extractorInput c p L).toArray.getD index 0 := by
  rw [getD_toArray, getD_toArray]
  by_cases low : index < 5
  · have headV := tape_len5 c v
    have headP := tape_len5 c p
    rw [tape_eq c v L, tape_eq c p L,
      List.append_assoc (packBytes c.toList ++ [toWord v.size])
        (packBytes v.data.toList) (logWords L),
      List.append_assoc (packBytes c.toList ++ [toWord p.size]) (packBytes p.data.toList) (logWords L)]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord v.size]).length by rwa [headV]),
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord p.size]).length by rwa [headP]), hv]
  · let j := index - 5
    have eq : index = 5 + j := by dsimp [j]; omega
    by_cases beforeLog : j < (p.size + 7) / 8
    · rw [eq]
      exact probe_shared_suffix c p v L hv tail j (by omega) beforeLog
    · have hLarge : 5 + (p.size + 7) / 8 ≤ index := by omega
      let pv := (packBytes c.toList ++ [toWord v.size]) ++ packBytes v.data.toList
      let pp := (packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList
      have hV : pv.length = 5 + (p.size + 7) / 8 := by
        unfold pv
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data, hv]
      have hP : pp.length = 5 + (p.size + 7) / 8 := by
        unfold pp
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data]
      have left : extractorInput c v L = pv ++ logWords L := by
        exact tape_eq c v L
      have right : extractorInput c p L = pp ++ logWords L := by
        exact tape_eq c p L
      rw [left, right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rwa [hV] : pv.length ≤ index),
        List.getElem?_append_right (by rwa [hP] : pp.length ≤ index), hV, hP]



/-- Reconstruct only the logical prefix. Keep the physical proof length and hence
the log offset unchanged, even on malformed compact inputs of the right size. -/
def virtualTape (p : Proof) : Proof := expandFront p ++ p.extract logicalFront p.size

theorem virtualTape_size (p : Proof) (h : p.size = proofBytes) :
    (virtualTape p).size = proofBytes := by
  rw [virtualTape, ByteArray.size_append, expandFront_size p (by rw [h]; decide),
    ByteArray.size_extract, Nat.min_self, h]
  rfl

theorem virtualTape_tail (p : Proof) (h : p.size = proofBytes) :
    (virtualTape p).data.toList.drop logicalFront = p.data.toList.drop logicalFront := by
  have hfront : (expandFront p).data.toList.length = logicalFront := by
    rw [Array.length_toList, ByteArray.size_data, expandFront_size p (by rw [h]; decide)]
  simp only [virtualTape, ByteArray.data_append, Array.toList_append,
    List.drop_left' hfront, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.take_of_length_le (by simp [ByteArray.size_data])]

theorem layout_ok (e : Nat × Nat) (he : e ∈ layout) :
    e.1 + e.2 ≤ physicalFront ∧ (e.2 = 1 ∨ e.2 = 2 ∨ e.2 = 4 ∨ e.2 = 8) := by
  let q : ByteArray := ⟨Array.replicate physicalFront 0⟩
  have h : q.size = physicalFront := by simp only [q, ByteArray.size, Array.size_replicate]
  simpa only [h] using layout_valid q (le_of_eq h.symm) e he

theorem inflateWord_bits (p : Proof) (pos width : Nat) :
    ofLE (expandWord p pos width).data.toList =
      ofLE ((p.data.toList.drop pos).take width) := by
  unfold expandWord
  split_ifs <;> simp only [ByteArray.data_append, Array.toList_append, ofLE_concat,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  all_goals first | rfl | (change _ + _ * 0 = _; simp)

theorem restored_slot_bits (c : Digest) (p : Proof) (L : Log) (size : p.size = proofBytes)
    (pos width : Nat) (fit : pos + width ≤ physicalFront)
    (hw : width ≤ 8) :
    restoredValue (extractorInput c p L).toArray pos width =
      toWord (ofLE (expandWord p pos width).data.toList) := by
  let index := pos / 8
  let off := pos % 8
  have hFit : 8 * index + 16 ≤ p.size := by
    change pos + width ≤ 87016 at fit
    change p.size = 307968 at size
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


def assembleFields (p : Proof) (fields : List (Nat × Nat)) : ByteArray :=
  fields.foldr (fun f acc => expandWord p f.1 f.2 ++ acc) ByteArray.empty

theorem assembleFields_eq (p : Proof) (fields : List (Nat × Nat)) (acc : ByteArray) :
    fields.foldl (fun data (pos,width) => data ++ expandWord p pos width) acc =
      acc ++ assembleFields p fields := by
  induction fields generalizing acc with
  | nil => simp [assembleFields]
  | cons f fs ih =>
    rw [List.foldl_cons, ih, ByteArray.append_assoc]
    rfl

theorem assembleFields_at (p : Proof) (fields : List (Nat × Nat))
    (fit : ∀ f ∈ fields, (expandWord p f.1 f.2).size = 8) {j : Nat} {f : Nat × Nat}
    (hit : fields[j]? = some f) :
    (packBytes (assembleFields p fields).data.toList).getD j 0 =
      toWord (ofLE (expandWord p f.1 f.2).data.toList) := by
  induction fields generalizing j with
  | nil => simp at hit
  | cons x xs ih =>
    have hx : (expandWord p x.1 x.2).data.toList.length = 8 := by
      rw [Array.length_toList, ByteArray.size_data, fit x List.mem_cons_self]
    rw [show assembleFields p (x :: xs) = expandWord p x.1 x.2 ++ assembleFields p xs from rfl,
      ByteArray.data_append, Array.toList_append, packBytes_appendK _ _ (k:=1) hx]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst f
      rw [if_pos (by decide), pack_word_at _ (by rw [hx]; decide), List.drop_zero, List.take_of_length_le (le_of_eq hx)]
    | succ j =>
      rw [if_neg (by omega), Nat.succ_sub_one]
      exact ih (fun x h => fit x (List.mem_cons_of_mem _ h)) hit

theorem virtualTape_slot (p : Proof) (hp : p.size = proofBytes) {j : Nat} {f : Nat × Nat}
    (hit : layout[j]? = some f) :
    (packBytes (virtualTape p).data.toList).getD j 0 =
      toWord (ofLE (expandWord p f.1 f.2).data.toList) := by
  have hf : physicalFront ≤ p.size := by rw [hp]; decide
  have hlen : (expandFront p).data.toList.length = 8*denseWords := by
    rw [Array.length_toList, ByteArray.size_data, expandFront_size p hf]
    rfl
  have hj : j < denseWords := by
    have h := (List.getElem?_eq_some_iff.mp hit).1
    rw [layout_length] at h
    exact h
  have eq : expandFront p = assembleFields p layout := by
    unfold expandFront
    rw [assembleFields_eq, ByteArray.empty_append]
  rw [virtualTape, ByteArray.data_append, Array.toList_append, packBytes_appendK _ _ hlen, if_pos hj, eq]
  exact assembleFields_at _ _ (fun f he => expandWord_size p _ _ (layout_valid p hf f he).1
    (layout_valid p hf f he).2) hit

end ShortFrontAligned
