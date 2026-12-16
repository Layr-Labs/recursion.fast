import SmallCapsVirtualTape

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1270000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

theorem alignedWord (p : Proof) {j : Nat} (h : 8*j+8 ≤ p.size) :
    (packBytes p.data.toList).getD j 0 =
      toWord (ofLE (p.extract (8*j) (8*j+8)).data.toList) := by
  have a := ShortFrontAligned.physical_word_bits (default : Digest) p [] j (by omega)
  rw [getD_toArray, tape_getD_proof _ _ _ (by omega), ← List.getD_eq_getElem _ 0] at a
  rw [a]
  simp only [ShortFrontAligned.eight, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left]

theorem rawFrontSlice {front raw : Proof} {op : List ByteArray} (h : Restored front raw op)
    {j : Nat} (hj : j < 8809) :
    raw.extract (8*layoutWord j) (8*layoutWord j+8) = front.extract (8*j) (8*j+8) := by
  unfold layoutWord
  split_ifs with a b c
  · have hit := field_restored_at h (i := 0) (start := 0) (stop := 61048) (dest := 0)
      (off := 8*j) (len := 8) (by decide) (by omega) (by omega)
    simpa using hit
  · have hit := field_restored_at h (i := 2) (start := 114920) (stop := 115432) (dest := 61048)
      (off := 8*(j+6734)) (len := 8) (by decide) (by omega) (by omega)
    rwa [show 61048+8*(j+6734)-114920 = 8*j by omega] at hit
  · have hit := field_restored_at h (i := 4) (start := 145832) (stop := 154384) (dest := 61560)
      (off := 8*(j+10534)) (len := 8) (by decide) (by omega) (by omega)
    rwa [show 61560+8*(j+10534)-145832 = 8*j by omega] at hit
  · have hit := field_restored_at h (i := 6) (start := 174352) (stop := rawBytes) (dest := 70112)
      (off := 8*(j+13030)) (len := 8) (by decide) (by omega) (by change _ ≤ 174712; omega)
    rwa [show 70112+8*(j+13030)-174352 = 8*j by omega] at hit

theorem inflateWord_length (p : Proof) (f : Nat × Nat) (halign : f.2 = 64 → f.1 % 64 = 0)
    (fit : f.1 + f.2 ≤ 8 * p.size) :
    (inflateWord p f).size = 8 := by
  unfold inflateWord
  split_ifs with h
  · rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]
    omega
  · rfl

theorem extractInflated (p : Proof) (slots : List (Nat × Nat)) {j : Nat} (hj : j < slots.length)
    (size : ∀ f ∈ slots, (inflateWord p f).size = 8) :
    (concat (slots.map (inflateWord p))).extract (8*j) (8*j+8) = inflateWord p slots[j] := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons head tail ih =>
    have headSize := size head (List.mem_cons_self ..)
    change (inflateWord p head ++ concat (tail.map (inflateWord p))).extract (8*j) (8*j+8) = _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [← headSize, ByteArray.extract_append]
      simp
    | succ j =>
      rw [show 8*(j+1) = (inflateWord p head).size+8*j by omega,
        show (inflateWord p head).size+8*j+8 =
          (inflateWord p head).size+(8*j+8) by omega, ByteArray.extract_append_size_add]
      exact ih (by simpa using hj) (fun f hf => size f (List.mem_cons_of_mem _ hf))

attribute [local irreducible] frontSlots expandFront

theorem expanded_read {p front : Proof} (hs : p.size = packedBytes)
    (h : expandFront p = some front) {j : Nat} (hj : j < 8809) :
    ∃ f, frontSlots[j]? = some f ∧ front.extract (8*j) (8*j+8) = inflateWord p f := by
  have ix : j < frontSlots.length := by rwa [frontSlots_length]
  let slot := frontSlots[j]
  have record : frontSlots[j]? = some slot := List.getElem?_eq_getElem ix
  have each : ∀ f ∈ frontSlots, (inflateWord p f).size = 8 := by
    intro f hf
    have hF := of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ hf)
    change 1 ≤ f.2 ∧ f.2 ≤ 64 ∧ f.1+f.2 ≤ 8*64048 ∧ (f.2 = 64 → f.1 % 64 = 0) at hF
    change p.size = 145824 at hs
    exact inflateWord_length p f hF.2.2.2 (by omega)
  have e := extractInflated p frontSlots ix each
  rw [← expandedFront_words h] at e
  exact ⟨slot, record, e⟩

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase denseWords)

theorem recoveredPacked_raw (c : Digest) (p front raw : Proof) (L : Log) (s : St)
    (hs : p.size = packedBytes) (expanded : expandFront p = some front) {op : List ByteArray}
    (restored : Restored front raw op) (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 8809) :
    rd (semXIR (extractorInput c p L).toArray recoverPacked s).M (denseBase+j) =
      (packBytes raw.data.toList).getD (layoutWord j) 0 := by
  obtain ⟨f, entry, word⟩ := expanded_read hs expanded hj
  have hF := of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ (List.mem_of_getElem? entry))
  rw [packedSlot _ s inv room entry,
    restored_slot_bits c p L hs _ _ hF.2.2.1 hF.2.1, ← word, alignedWord raw,
    rawFrontSlice restored hj]
  have bound := frontWords_range j hj
  rw [restored_size restored]
  change _ ≤ 174712
  omega

theorem recoveredFallback_raw (c : Digest) (p : Proof) (L : Log) (s : St)
    (hs : p.size = 284440) (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 8809) :
    rd (semXIR (extractorInput c p L).toArray recoverFallback s).M (denseBase+j) =
      (packBytes (p.extract 0 rawBytes).data.toList).getD (layoutWord j) 0 := by
  have hi := frontWords_range j hj
  have hRaw : (p.extract 0 rawBytes).size = rawBytes := by
    rw [ByteArray.size_extract, hs]
    decide
  rw [fallbackSlot _ s inv room hj, getD_toArray, tape_getD_proof c p L (by omega),
    ← List.getD_eq_getElem _ 0, alignedWord p (by omega), alignedWord (p.extract 0 rawBytes)]
  · rw [ByteArray.extract_extract]
    simp only [Nat.zero_add]
    rw [Nat.min_eq_left]
    change _ ≤ 174712
    omega
  · rw [hRaw]
    change _ ≤ 174712
    omega

end Multiproof.SmallCaps
