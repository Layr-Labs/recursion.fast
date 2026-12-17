import SmallCapsExtractProgram
import SmallCapsExtractWords

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (physical_word_bits restoredValue mask_word_eight)

theorem capGeometry {i : Nat} (hi : i < 3) :
    5 ≤ capW6 i ∧ 5 ≤ compactCapBase i ∧
    8*(capW6 i-5)+32*2^lv6 i ≤ 176496 ∧
    8*(compactCapBase i-5)+32*2^lv6 i ≤ 65320 ∧
    localOffset (8*(capW6 i-5)) / 8 + 4*2^lv6 i ≤ 8937 := by
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide +kernel

/-- No cap word is a derived word: cap 0 lies below `fillLo`, caps 1 and 2 from `fillHi` on and
below `tailLo`. -/
theorem capOutside {i : Nat} (hi : i < 3) :
    8*(localOffset (8*(capW6 i-5)) / 8 + 4*2^lv6 i) ≤ fillLo ∨
      (fillHi ≤ 8*(localOffset (8*(capW6 i-5)) / 8) ∧
        8*(localOffset (8*(capW6 i-5)) / 8 + 4*2^lv6 i) ≤ tailLo) := by
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide +kernel

theorem capLayout {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    layoutWord (localOffset (8*(capW6 i-5))/8+k) = capW6 i-5+k := by
  have agree : ∀ i < 3, ∀ k < 4*2^lv6 i,
      layoutWord (localOffset (8*(capW6 i-5))/8+k) = capW6 i-5+k := by
    intro i hi k hk
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;>
      norm_num [capW6, lv6, localOffset, layoutWord] at hk ⊢ <;> split_ifs <;> omega
  exact agree i hi k hk

theorem capSlot {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    frontSlots[localOffset (8*(capW6 i-5))/8+k]? = some (8*(compactCapBase i-5+k),8) := by
  have check := List.all_eq_true.mp caps_kept i (List.mem_range.mpr hi)
  unfold capsKept at check
  have hit := List.all_eq_true.mp check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have bound : localOffset (8*(capW6 i-5))/8+k < frontSlots.length := by
    rw [frontSlots_length]
    have := (capGeometry hi).2.2.2.2
    omega
  rw [List.getElem?_eq_getElem bound]
  apply congrArg some
  apply Prod.ext
  · rw [← List.getD_eq_getElem _ (0,0) bound]
    exact hit.2
  · rw [← List.getD_eq_getElem _ (0,0) bound]
    exact hit.1

theorem compactCapWords (c : Digest) (p front0 front raw : Proof) (L : Log) (hs : p.size = packedBytes)
    (expanded : expandFront p = some front0) (filled : Filled front0 front)
    {op : List ByteArray} (restored : Restored front raw op)
    {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    (extractorInput c p L).toArray.getD (compactCapBase i+k) 0 =
      (extractorInput c raw L).toArray.getD (capW6 i+k) 0 := by
  obtain ⟨r0,p0,rfit,pfit,span⟩ := capGeometry hi
  let j := localOffset (8*(capW6 i-5))/8+k
  have hj : j < 8937 := by unfold j; omega
  have outside : 8*j+8 ≤ fillLo ∨ (fillHi ≤ 8*j ∧ 8*j+8 ≤ tailLo) := by
    rcases capOutside hi with lo | high
    · left; unfold j; omega
    · right; unfold j; omega
  obtain ⟨slot, hit, -, hfield⟩ := filled_read hs expanded filled hj outside
  have fixed : slot = (8*(compactCapBase i-5+k),8) :=
    Option.some.inj (hit.symm.trans (capSlot hi hk))
  subst slot
  have wordEq := rawFrontSlice restored hj
  rw [show layoutWord j = capW6 i-5+k from capLayout hi hk, hfield] at wordEq
  have source : 8*(compactCapBase i-5+k)+8 ≤ p.size := by
    rw [hs]
    change _ ≤ 145824
    omega
  have target : 8*(capW6 i-5+k)+8 ≤ raw.size := by
    rw [restored_size restored]
    change _ ≤ 176496
    omega
  have es (q : Proof) {w : Nat} (hw : 8*w+8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5+w) 0 =
        toWord (ofLE (q.extract (8*w) (8*w+8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show compactCapBase i+k = 5+(compactCapBase i-5+k) by omega,
    show capW6 i+k = 5+(capW6 i-5+k) by omega, es _ source, es _ target, wordEq]
  simp [frontPiece, inflateWord]

theorem fallbackCapWords (c : Digest) (p : Proof) (L : Log) (hs : p.size = answerFallbackBytes)
    {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    (extractorInput c p L).toArray.getD (capW6 i+k) 0 =
      (extractorInput c (p.extract 0 rawBytes) L).toArray.getD (capW6 i+k) 0 := by
  have ⟨r0,_,rfit,_,_⟩ := capGeometry hi
  let w := capW6 i-5+k
  have len : 8*w+8 ≤ rawBytes := by
    change _ ≤ 176496
    unfold w
    omega
  have ht : (p.extract 0 rawBytes).size = rawBytes := by
    rw [ByteArray.size_extract, hs]
    decide
  have es (q : Proof) (hw : 8*w+8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5+w) 0 =
        toWord (ofLE (q.extract (8*w) (8*w+8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show capW6 i+k = 5+w by unfold w; omega, es p (by rw [hs]; exact len.trans (by decide)),
    es _ (ht.symm ▸ len), ByteArray.extract_extract]
  simp only [Nat.zero_add,Nat.min_eq_left len]

end Multiproof.SmallCaps
