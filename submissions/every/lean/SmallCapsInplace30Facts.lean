import SmallCapsReaderL

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 600000

namespace Multiproof.SmallCaps.Inplace30
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X

private theorem viaList (p : Proof) (i : Nat) :
    p.data.getD i 0 = p.data.toList.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem at_append (a b : Proof) (i : Nat) :
    (a ++ b).data.getD i 0 =
      if i < a.size then a.data.getD i 0 else b.data.getD (i - a.size) 0 := by
  rw [viaList, ByteArray.data_append, Array.toList_append]
  split
  · rename_i h
    rw [List.getD_append _ _ _ _ (by simpa using h)]
    exact (viaList a i).symm
  · rename_i h
    rw [List.getD_append_right _ _ _ _ (by simpa using (Nat.le_of_not_lt h))]
    rw [Array.length_toList, ByteArray.size_data]
    exact (viaList b _).symm

theorem at_extract (p : Proof) (a b i : Nat) :
    (p.extract a b).data.getD i 0 =
      if a + i < b then p.data.getD (a + i) 0 else 0 := by
  rw [viaList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  split
  · rename_i h
    rw [viaList]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left (show i < b-a by omega), List.getElem?_drop]
  · rename_i h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_right (show ¬i < b-a by omega), Option.getD_none]

theorem at_oob (p : Proof) (i : Nat) (h : p.size ≤ i) : p.data.getD i 0 = 0 := by
  rw [viaList, List.getD_eq_default _ _ (by simpa using h)]

theorem at_in (p : Proof) (i : Nat) (h : i < p.size) : p.data.getD i 0 = p[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < p.data.size from h)]
  rfl

theorem tag_eq (p : Proof) (h : 2 ≤ p.size) :
    tag p = toWord (p.data.getD 1 0).toNat := by
  rw [tag, ByteArray.extract_add_one (i := 1) h, at_in p 1 (by omega)]
  rw [List.toList_data_toByteArray]
  simp [ofLE]

theorem tag_iff (p : Proof) (h : 2 ≤ p.size) :
    tag p < (2 : Word) ↔ p.data.getD 1 0 = 0 ∨ p.data.getD 1 0 = 1 := by
  rw [tag_eq p h, BitVec.lt_def, toNat_toWord (Nat.lt_trans (p.data.getD 1 0).toNat_lt (by decide))]
  simp only [← UInt8.toNat_inj]
  change (p.data.getD 1 0).toNat < 2 ↔ (p.data.getD 1 0).toNat = 0 ∨ (p.data.getD 1 0).toNat = 1
  omega

theorem head_size (b : UInt8) : (head24 b).size = 24 := rfl
theorem zero_size : zero8.size = 8 := rfl

private theorem first_size (p : Proof) (h : 1072 ≤ p.size) :
    (head24 (p.data.getD 1 0) ++ p.extract 24 1064).size = 1064 := by
  rw [ByteArray.size_append, head_size, ByteArray.size_extract]; omega

private theorem front_size (p : Proof) (h : 1072 ≤ p.size) :
    (head24 (p.data.getD 1 0) ++ p.extract 24 1064 ++ zero8).size = 1072 := by
  rw [ByteArray.size_append, first_size p h, zero_size]

theorem restoreHead_size (p : Proof) (h : 1072 ≤ p.size) :
    (restoreHead p).size = p.size := by
  unfold restoreHead
  split
  · rw [ByteArray.size_append, front_size p h, ByteArray.size_extract]; omega
  · rfl

theorem restoreHead_size_all (p : Proof) : (restoreHead p).size = p.size := by
  by_cases h : 1072 ≤ p.size
  · exact restoreHead_size p h
  · rw [restoreHead, ite_eq_right (fun hz => h hz.1)]

theorem restoreHead_compact (y : Layout) (p : Proof) (h : isCompactSizeH y p.size) :
    isCompactSizeH y (restoreHead p).size := by
  rwa [restoreHead_size_all]

theorem restoreHead_getD (p : Proof) (h : 1072 ≤ p.size) (i : Nat) :
    (restoreHead p).data.getD i 0 =
      if tag p < (2 : Word) then
        if i < 24 then (head24 (p.data.getD 1 0)).data.getD i 0
        else if i < 1064 then p.data.getD i 0
        else if i < 1072 then 0 else p.data.getD i 0
      else p.data.getD i 0 := by
  by_cases ht : tag p < (2 : Word)
  · rw [restoreHead, ite_eq_left ⟨h, ht⟩, ite_eq_left ht, at_append, front_size p h]
    by_cases hi : i < 1072
    · rw [ite_eq_left hi, at_append, first_size p h]
      by_cases hi' : i < 1064
      · rw [ite_eq_left hi', at_append, head_size, ite_eq_left hi']
        by_cases hi'' : i < 24
        · rw [ite_eq_left hi'', ite_eq_left hi'']
        · rw [ite_eq_right hi'', ite_eq_right hi'', at_extract, show 24 + (i - 24) = i by omega, ite_eq_left hi']
      · rw [ite_eq_right hi', ite_eq_right (show ¬i < 24 by omega), ite_eq_right hi', ite_eq_left hi]
        have hz : ∀ j : Fin 8, zero8.data.getD j.val 0 = 0 := by decide
        exact hz ⟨i-1064, by omega⟩
    · rw [ite_eq_right hi, ite_eq_right (show ¬i < 24 by omega), ite_eq_right (show ¬i < 1064 by omega),
        ite_eq_right hi, at_extract, show 1072 + (i-1072) = i by omega]
      split
      · rfl
      · exact (at_oob p i (by omega)).symm
  · rw [restoreHead, ite_eq_right (fun hz => ht hz.2), ite_eq_right ht]

theorem restoreHead_getD_same (p : Proof) (h : 1072 ≤ p.size) (i : Nat)
    (hr : (24 ≤ i ∧ i < 1064) ∨ 1072 ≤ i) : (restoreHead p).data.getD i 0 = p.data.getD i 0 := by
  rw [restoreHead_getD p h]
  split_ifs <;> first | rfl | omega

theorem restoreHead_extract (p : Proof) (h : 1072 ≤ p.size) {a b : Nat}
    (hr : (24 ≤ a ∧ b ≤ 1064) ∨ 1072 ≤ a) :
    (restoreHead p).extract a b = p.extract a b := by
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract, ByteArray.size_extract, restoreHead_size p h]
  · intro i hi hj
    rw [← at_in _ _ hi, ← at_in _ _ hj, at_extract, at_extract]
    split
    · exact restoreHead_getD_same p h _ (by omega)
    · rfl

theorem restoreHead_isS (p : Proof) (hs : isS p = true) : isS (restoreHead p) = true := by
  by_cases h : 1072 ≤ p.size
  · unfold isS at *
    rw [restoreHead_getD p h]
    split
    · rfl
    · exact hs
  · rw [restoreHead, ite_eq_right (fun ht => h ht.1)]
    exact hs

theorem restoreHead_key (p : Proof) : digestAt (restoreHead p) 88 = digestAt p 88 := by
  by_cases h : 1072 ≤ p.size
  · apply Vector.ext
    intro i hi
    have hx := restoreHead_getD_same p h (88+i) (by omega)
    have ha : 88 + i < (restoreHead p).size := by rw [restoreHead_size p h]; omega
    have hb : 88 + i < p.size := by omega
    rw [at_in _ _ ha, at_in _ _ hb] at hx
    simp only [digestAt, Vector.getElem_ofFn]
    change (restoreHead p).data[88+i]! = p.data[88+i]!
    rw [getElem!_pos (restoreHead p).data _ ha, getElem!_pos p.data _ hb]
    exact hx
  · rw [restoreHead, ite_eq_right (fun ht => h ht.1)]

theorem restoreHead_ordinary (p : Proof) (h : p.data.getD 1 0 = 0x6c) :
    restoreHead p = p := by
  unfold restoreHead
  refine ite_eq_right ?_
  rintro ⟨hs,ht⟩
  rw [tag_iff p (by omega), h] at ht
  revert ht
  decide

private theorem left_prefix (x y : Proof) {a b : Nat} (ha : a ≤ x.size) (hb : b ≤ x.size) :
    (x ++ y).extract a b = x.extract a b := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb,
    ByteArray.extract_same, ByteArray.append_empty]

theorem restoreHead_first (p : Proof) (h : 1072 ≤ p.size) (ht : tag p < (2 : Word)) :
    (restoreHead p).extract 0 24 = head24 (p.data.getD 1 0) := by
  rw [restoreHead, ite_eq_left ⟨h,ht⟩,
    left_prefix _ _ (by omega) (by rw [front_size p h]; omega),
    left_prefix _ _ (by omega) (by rw [first_size p h]; omega)]
  exact ByteArray.extract_append_eq_left (head_size _).symm

theorem restoreHead_slot (p : Proof) (h : 1072 ≤ p.size) (ht : tag p < (2 : Word)) :
    (restoreHead p).extract 1064 1072 = zero8 := by
  rw [restoreHead, ite_eq_left ⟨h,ht⟩,
    left_prefix _ _ (by rw [front_size p h]; omega) (by rw [front_size p h])]
  exact ByteArray.extract_append_eq_right (first_size p h).symm (by rw [first_size p h, zero_size])

private theorem header0 (b : UInt8) : readWord (head24 b) 0 = toWord 72057827802639443 := by
  have e : ((head24 b).extract 0 (0+8)).data.toList = [0x53,0x6c,0x76,0x6d,0x36,0,0,1] := by
    simp [head24, ByteArray.data_extract, List.extract_eq_take_drop]
  rw [readWord, e]
  decide

private theorem header8 (b : UInt8) : readWord (head24 b) 8 = toWord b.toNat := by
  have e : ((head24 b).extract 8 (8+8)).data.toList = [b,0,0,0,0,0,0,0] := by
    simp [head24, ByteArray.data_extract, List.extract_eq_take_drop]
  rw [readWord, e]
  simp [ofLE]

private theorem header16 (b : UInt8) : readWord (head24 b) 16 = toWord 131072 := by
  have e : ((head24 b).extract 16 (16+8)).data.toList = [0,0,2,0,0,0,0,0] := by
    simp [head24, ByteArray.data_extract, List.extract_eq_take_drop]
  rw [readWord, e]
  decide

theorem restoreHead_word (p : Proof) (h : 1072 ≤ p.size) (off : Nat) (ha : off % 8 = 0) :
    readWord (restoreHead p) off =
      if tag p < (2 : Word) then
        (if off = 0 then toWord 72057827802639443 else if off = 8 then tag p
          else if off = 16 then toWord 131072 else if off = 1064 then 0 else readWord p off)
      else readWord p off := by
  by_cases ht : tag p < (2 : Word)
  · rw [ite_eq_left ht]
    have eh (i : Nat) (hi : i + 8 ≤ 24) :
        readWord (restoreHead p) i = readWord (head24 (p.data.getD 1 0)) i := by
      rw [← restoreHead_first p h ht, readWord, readWord, ByteArray.extract_extract]
      simp only [Nat.zero_add, Nat.min_eq_left hi]
    split_ifs with h0 h8 h16 hslot
    · subst off; rw [eh 0 (by decide), header0]
    · subst off; rw [eh 8 (by decide), header8, tag_eq p (by omega)]
    · subst off; rw [eh 16 (by decide), header16]
    · subst off
      rw [readWord, show 1064 + 8 = 1072 by rfl, restoreHead_slot p h ht]
      decide
    · rw [readWord, readWord, restoreHead_extract p h (by omega)]
  · rw [restoreHead, ite_eq_right (fun hz => ht hz.2), ite_eq_right ht]

end Multiproof.SmallCaps.Inplace30
