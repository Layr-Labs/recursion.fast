import SmallCapsRecover
import ShortFrontChain

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape DenseScratchZero denseBase denseWords logicalFront)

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
    change 10240 ≤ j at hstart
    change 81920 + (8 * j - 81920) = 8 * j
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


def prefixWords (s : St) : List Word :=
  (List.range denseWords).map fun j => rd s.M (denseBase+j)

def virtualOf (p : Proof) (s : St) : Proof :=
  bArr (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFront)

theorem prefixWords_length (s : St) : (prefixWords s).length = denseWords := by
  simp [prefixWords]

theorem virtualOf_size {p : Proof} (s : St) (h : logicalFront ≤ p.size) :
    (virtualOf p s).size = p.size := by
  simp only [virtualOf, bArr, ByteArray.size, List.size_toArray, List.length_append,
    wordsBytes_length, prefixWords_length, List.length_drop, Array.length_toList]
  change 8*10240+(p.size-81920) = p.size
  change 81920 ≤ p.size at h
  omega

theorem virtualOf_tail (p : Proof) (s : St) :
    (virtualOf p s).data.toList.drop logicalFront = p.data.toList.drop logicalFront := by
  simp only [virtualOf, bArr, List.toList_toArray]
  have h : (wordsBytes (prefixWords s)).length = logicalFront := by
    rw [wordsBytes_length, prefixWords_length]
    decide
  rw [← h, List.drop_append_of_le_length (by omega)]
  simp [h]

theorem virtualOf_word {p : Proof} {s : St} (h : logicalFront ≤ p.size) {j : Nat} (hj : j < denseWords) :
    (packBytes (virtualOf p s).data.toList).getD j 0 = rd s.M (denseBase+j) := by
  change (packBytes (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFront)).getD j 0 = _
  rw [packBytes_appendK _ _ (k := denseWords) (by rw [wordsBytes_length,prefixWords_length]),
    packBytes_wordsBytes, if_pos hj]
  simp only [prefixWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

theorem virtualOf_model (c : Digest) (p : Proof) (L : Log) (s : St)
    (h : logicalFront ≤ p.size) (inv : Inv s.M) (scratch : DenseScratchZero s) :
    DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s := by
  refine ⟨inv, ?_, scratch⟩
  intro a
  split
  · rename_i inside
    let j := a.toNat-5
    have eq : a.toNat = 5+j := by unfold j; omega
    have hj : j < denseWords := by unfold j; omega
    have hw : j < ((virtualOf p s).size+7)/8 := by
      rw [virtualOf_size s h]
      change j < 10240 at hj
      change 81920 ≤ p.size at h
      omega
    rw [eq, getD_toArray, tape_getD_proof c (virtualOf p s) L hw,
      ← List.getD_eq_getElem _ 0, virtualOf_word h hj]
    rw [Nat.add_sub_cancel_left]
  · exact tape_outside_prefix c p _ L (virtualOf_size s h) (virtualOf_tail p s) _ (by assumption)

end Multiproof.SmallCaps
