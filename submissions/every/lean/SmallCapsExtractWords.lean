import SmallCapsVirtualTape

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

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
    {j : Nat} (hj : j < 8937) :
    raw.extract (8*layoutWord j) (8*layoutWord j+8) = front.extract (8*j) (8*j+8) := by
  unfold layoutWord
  split_ifs with a b c
  · have hit := field_restored_at h (i := 0) (start := 0) (stop := 61944) (dest := 0)
      (off := 8*j) (len := 8) (by decide) (by omega) (by omega)
    simpa using hit
  · have hit := field_restored_at h (i := 2) (start := 114144) (stop := 114784) (dest := 61944)
      (off := 8*(j+6525)) (len := 8) (by decide) (by omega) (by omega)
    rwa [show 61944+8*(j+6525)-114144 = 8*j by omega] at hit
  · have hit := field_restored_at h (i := 4) (start := 147168) (stop := 155720) (dest := 62584)
      (off := 8*(j+10573)) (len := 8) (by decide) (by omega) (by omega)
    rwa [show 62584+8*(j+10573)-147168 = 8*j by omega] at hit
  · have hit := field_restored_at h (i := 6) (start := 176136) (stop := rawBytes) (dest := 71136)
      (off := 8*(j+13125)) (len := 8) (by decide) (by omega) (by change _ ≤ 176496; omega)
    rwa [show 71136+8*(j+13125)-176136 = 8*j by omega] at hit

theorem inflateWord_length (p : Proof) (f : Nat × Nat) (hw : f.2 ≤ 8) (fit : f.1+f.2 ≤ p.size) :
    (inflateWord p f).size = 8 := by
  unfold inflateWord
  rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left fit]
  simp [ByteArray.size]
  omega

theorem extractPieces (g : Nat × Nat → ByteArray) (slots : List (Nat × Nat)) {j : Nat}
    (hj : j < slots.length) (size : ∀ f ∈ slots, (g f).size = 8) :
    (concat (slots.map g)).extract (8*j) (8*j+8) = g slots[j] := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons head tail ih =>
    have headSize := size head (List.mem_cons_self ..)
    change (g head ++ concat (tail.map g)).extract (8*j) (8*j+8) = _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [← headSize, ByteArray.extract_append]
      simp
    | succ j =>
      rw [show 8*(j+1) = (g head).size+8*j by omega,
        show (g head).size+8*j+8 = (g head).size+(8*j+8) by omega, ByteArray.extract_append_size_add]
      exact ih (by simpa using hj) (fun f hf => size f (List.mem_cons_of_mem _ hf))

theorem frontPiece_size (p : Proof) (vals : List Word) (hs : p.size = packedBytes) {f : Nat × Nat}
    (kind : (f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1+8 ≤ 62648) ∨ (f.2 = 0 ∧ f.1 < 892) ∨ f.2 = 9) :
    (frontPiece p vals f).size = 8 := by
  unfold frontPiece
  rcases kind with ⟨w, -, fit⟩ | ⟨w, -⟩ | w
  · rw [if_neg (by omega), if_neg (by omega)]
    exact inflateWord_length p f (by omega) (by rw [hs]; change _ ≤ 148464; omega)
  · rw [if_pos w]
    change (wordBytes _).toArray.size = 8
    simp [wordBytes_length]
  · rw [if_neg (by omega), if_pos w]
    rfl

attribute [local irreducible] frontSlots expandFront

theorem expanded_read {p front : Proof} (hs : p.size = packedBytes)
    (h : expandFront p = some front) {j : Nat} (hj : j < 8937) :
    ∃ f, frontSlots[j]? = some f ∧ front.extract (8*j) (8*j+8) = frontPiece p (codedValues p) f := by
  have ix : j < frontSlots.length := by rwa [frontSlots_length]
  have each : ∀ f ∈ frontSlots, (frontPiece p (codedValues p) f).size = 8 := fun f hf =>
    frontPiece_size p _ hs (of_decide_eq_true (List.all_eq_true.mp frontSlots_kind _ hf))
  have e := extractPieces (frontPiece p (codedValues p)) frontSlots ix each
  rw [← expandedFront_words h] at e
  exact ⟨frontSlots[j], List.getElem?_eq_getElem ix, e⟩

/-- A word of the filled front outside `[fillLo, fillHi)` and below `tailLo` is the expanded
front's word, and its slot is stored or coded (every derived slot lies inside that range or from
`tailLo` on). -/
theorem filled_read {p front0 front : Proof} (hs : p.size = packedBytes)
    (h : expandFront p = some front0) (filled : Filled front0 front) {j : Nat} (hj : j < 8937)
    (out : 8*j+8 ≤ fillLo ∨ (fillHi ≤ 8*j ∧ 8*j+8 ≤ tailLo)) :
    ∃ f, frontSlots[j]? = some f ∧ f.2 ≠ 9 ∧
      front.extract (8*j) (8*j+8) = frontPiece p (codedValues p) f := by
  obtain ⟨f, entry, word⟩ := expanded_read hs h hj
  refine ⟨f, entry, fun derived => ?_, ?_⟩
  · have chk := List.all_eq_true.mp derived_in_range (f, j) (List.mem_zipIdx_iff_getElem?.mpr entry)
    simp only [derived, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at chk
    have order : fillLo ≤ tailLo := by decide
    omega
  · rw [← word]
    rcases out with lo | hi
    · exact filled.2.1 _ _ lo
    · exact filled.2.2 _ _ hi.1 hi.2

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase denseWords)

theorem get_bytes (p : Proof) (o : Nat) (h : o + 8 ≤ p.size) :
    (List.range 8).map (fun i => p.get! (o+i)) = ShortFrontAligned.eight p o := by
  apply List.ext_getElem
  · simp [ShortFrontAligned.eight, ByteArray.size_data] at *; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, ShortFrontAligned.eight, List.getElem_take,
      List.getElem_drop, Array.getElem_toList]
    simp at h1
    have : o + i < p.size := by omega
    simp [ByteArray.get!, this, ByteArray.getElem_eq_getElem_data]

/-- The extractor's tape words over the stream are the verifier's. -/
theorem tape_stream (c : Digest) (p : Proof) (L : Log) (hs : p.size = packedBytes) :
    ∀ x < 1025, (extractorInput c p L).toArray.getD (streamBase + x) 0 = tapeWord p (streamBase + x) := by
  intro x hx
  have hp : p.size = 148464 := hs
  have idx : 7835 + x < (p.size + 7) / 8 := by omega
  rw [show streamBase + x = 5 + (7835 + x) from by change 5 + 62680/8 + x = _; omega,
    ShortFrontAligned.physical_word_bits c p L _ idx]
  unfold tapeWord
  rw [show 5 + (7835 + x) - 5 = 7835 + x by omega, get_bytes p _ (by omega)]

theorem coded_values_tape (c : Digest) (p : Proof) (L : Log) (hs : p.size = packedBytes) :
    NonceCode.decodeAll (fun t => (extractorInput c p L).toArray.getD t 0) streamBase codedSpecs 0 =
      codedValues p :=
  NonceCode.decodeAll_congr _ _ streamBase (by decide) (tape_stream c p L hs) codedSpecs 0

theorem word_roundtrip (w : Word) : toWord (ofLE (wordBytes w)) = w := by
  rw [ofLE_wordBytes]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord w.isLt]

/-- A stored or coded word of the front, recovered: every word outside `[fillLo, fillHi)` and
below `tailLo`. The derived words in between and in the tail are not on the wire, and their dense
cells are not written. -/
theorem recoveredPacked_raw (c : Digest) (p front0 front raw : Proof) (L : Log) (s : St)
    (hs : p.size = packedBytes) (expanded : expandFront p = some front0)
    (filled : Filled front0 front) {op : List ByteArray}
    (restored : Restored front raw op) (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 8937) (out : 8*j+8 ≤ fillLo ∨ (fillHi ≤ 8*j ∧ 8*j+8 ≤ tailLo)) :
    rd (semXIR (extractorInput c p L).toArray recoverPacked s).M (denseBase+j) =
      (packBytes raw.data.toList).getD (layoutWord j) 0 := by
  obtain ⟨f, entry, stored, word⟩ := filled_read hs expanded filled hj out
  obtain ⟨-, kind⟩ := slot_kind entry
  have bound := frontWords_range j hj
  have target : 8*layoutWord j+8 ≤ raw.size := by
    rw [restored_size restored]
    change _ ≤ 176496
    omega
  rw [alignedWord raw target, rawFrontSlice restored hj, word]
  rcases kind with ⟨w, -, fit⟩ | ⟨w, small⟩ | w
  · rw [packedStatic _ s inv room entry w,
      restored_slot_bits c p L hs _ _ (by change _ ≤ 63160; omega) (by omega)]
    unfold frontPiece
    rw [if_neg (by omega), if_neg (by omega)]
  · obtain ⟨i, z⟩ := f
    simp only at w
    subst w
    rw [packedCoded _ s inv room entry, coded_values_tape c p L hs]
    unfold frontPiece
    rw [if_pos rfl]
    exact (word_roundtrip _).symm
  · exact absurd w stored

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase denseWords)

theorem recoveredFallback_raw (c : Digest) (p : Proof) (L : Log) (s : St)
    (hs : p.size = 284368) (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 8937) :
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
    change _ ≤ 176496
    omega
  · rw [hRaw]
    change _ ≤ 176496
    omega

end Multiproof.SmallCaps
