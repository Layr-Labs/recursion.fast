import SmallCapsExtractWords
import SmallCapsFallback
import Lvm6XCorrect

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

theorem header_slots : (frontSlots.take 15).zipIdx.all
    (fun (f,j) => decide (f = (8*j,8))) = true := by decide +kernel

theorem compactHeaderWord (c : Digest) (p front0 front raw : Proof) (L : Log) (hs : p.size = packedBytes)
    (expanded : expandFront p = some front0) (filled : Filled front0 front)
    {op : List ByteArray} (restored : Restored front raw op)
    {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0 := by
  obtain ⟨slot, entry, -, value⟩ := filled_read hs expanded filled (by omega : j < 9384)
    (Or.inl (Nat.le_trans (by omega : 8*j+8 ≤ 120) (by decide : 120 ≤ fillLo)))
  have hKept : (frontSlots.take 15)[j]? = some slot := by
    rw [List.getElem?_take,if_pos hj]
    exact entry
  have matchSlot := of_decide_eq_true (List.all_eq_true.mp header_slots (slot,j)
    (List.mem_zipIdx_iff_getElem?.mpr hKept))
  change slot = (8*j,8) at matchSlot
  subst slot
  have rawEq := rawFrontSlice restored (by omega : j < 9384)
  have identity : layoutWord j = j := by simp [layoutWord,show j < 8190 by omega]
  rw [identity,value] at rawEq
  have hp : 8*j+8 ≤ p.size := by rw [hs]; change _ ≤ 156712; omega
  have hraw : 8*j+8 ≤ raw.size := by rw [restored_size restored]; change _ ≤ 178272; omega
  have e (b : Proof) (bound : 8*j+8 ≤ b.size) :
      (extractorInput c b L).toArray.getD (5+j) 0 =
        toWord (ofLE (b.extract (8*j) (8*j+8)).data.toList) := by
    rw [getD_toArray,tape_getD_proof c b L (by omega),← List.getD_eq_getElem _ 0,alignedWord b bound]
  rw [e p hp,e raw hraw,rawEq]
  simp [frontPiece, inflateWord]

theorem fallbackHeaderWord (c : Digest) (p : Proof) (L : Log) (hs : p.size = answerFallbackBytes)
    {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c (p.extract 0 rawBytes) L).toArray.getD (5+j) 0 := by
  have len : 8*j+8 ≤ rawBytes := by change _ ≤ 178272; omega
  have ht : (p.extract 0 rawBytes).size = rawBytes := by rw [ByteArray.size_extract,hs]; decide
  have e (b : Proof) (bound : 8*j+8 ≤ b.size) :
      (extractorInput c b L).toArray.getD (5+j) 0 =
        toWord (ofLE (b.extract (8*j) (8*j+8)).data.toList) := by
    rw [getD_toArray,tape_getD_proof c b L (by omega),← List.getD_eq_getElem _ 0,alignedWord b bound]
  rw [e p (by rw [hs]; exact len.trans (by decide)),e _ (ht.symm ▸ len),ByteArray.extract_extract]
  simp only [Nat.zero_add,Nat.min_eq_left len]

theorem headerTape_transfer {I J : Array Word} {x : Hdr} (h : HdrTape J x)
    (r : ∀ j < 15, I.getD (5+j) 0 = J.getD (5+j) 0) : HdrTape I x := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨(r 1 (by decide)).trans a,(r 2 (by decide)).trans b, ?_, ?_⟩
  · intro j hj
    rw [show 8+j = 5+(3+j) by omega,r _ (by omega),← show 8+j = 5+(3+j) by omega]
    exact c j hj
  · rw [← d]
    apply List.map_congr_left
    intro j hj
    have hJ := List.mem_range.mp hj
    rw [show 12+j = 5+(7+j) by omega,r _ (by omega)]

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T

theorem headerByte_eq (c : Digest) (p raw : Proof) (L : Log)
    (h : ∀ j < 15, (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0)
    (ps : 120 ≤ p.size) (rs : 120 ≤ raw.size) {i : Nat} (hi : i < 120) :
    p.data.getD i 0 = raw.data.getD i 0 := by
  let j := i/8
  have hw := h j (by dsimp [j]; omega)
  rw [getD_toArray,getD_toArray,tape_getD_proof c p L (by dsimp [j]; omega),
    tape_getD_proof c raw L (by dsimp [j]; omega),← List.getD_eq_getElem _ 0,← List.getD_eq_getElem _ 0] at hw
  have a : p.data.getD i 0 = p.data.toList.getD i 0 := by
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have b : raw.data.getD i 0 = raw.data.toList.getD i 0 := by
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [a,b,← wordByte_packBytes,← wordByte_packBytes]
  unfold wordByte
  rw [hw]

theorem kind_transfer (c : Digest) (p raw : Proof) (L : Log)
    (h : ∀ j < 15, (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0)
    (ps : 120 ≤ p.size) (rs : 120 ≤ raw.size) : isS p = isS raw := by
  unfold isS
  rw [headerByte_eq c p raw L h ps rs (by decide : 0 < 120)]

theorem headerKey_transfer (c : Digest) (p raw : Proof) (L : Log)
    (h : ∀ j < 15, (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0)
    (ps : 120 ≤ p.size) (rs : 120 ≤ raw.size) : digestAt p 88 = digestAt raw 88 := by
  apply Vector.ext
  intro i hi
  have ht : 88+i < 120 := by omega
  have a := headerByte_eq c p raw L h ps rs ht
  have pSize : 88+i < p.data.size := by change 88+i < p.size; omega
  have rSize : 88+i < raw.data.size := by change 88+i < raw.size; omega
  simp only [digestAt,Vector.getElem_ofFn]
  rw [Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem pSize,
    Array.getElem?_eq_getElem rSize,Option.getD_some,Option.getD_some] at a
  rcases p with ⟨pd⟩
  rcases raw with ⟨rd'⟩
  change pd[88+i]! = rd'[88+i]!
  rw [getElem!_pos pd _ pSize,getElem!_pos rd' _ rSize]
  exact a

end Multiproof.SmallCaps
