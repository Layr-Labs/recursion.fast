import EVReadFront
import SmallCapsMachineFacts
import SmallCapsFrontValue

set_option autoImplicit false
set_option maxRecDepth 200000

namespace EVFullFill.Recovery
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof.SmallCaps Multiproof.SmallCaps2
open ShortFrontAligned (recoverList denseBase denseWords SlotFits restoredValue)

def recoverPacked2 : XIR := .seq (recoverList staticSlots2) (NonceCode.decodeFront streamBase2 codedSlots2)

theorem frontSlots2_kinds :
    frontSlots2.all (fun w => decide ((w.2 = 8 ∧ w.1 % 8 = 0 ∧ w.1+8 ≤ 47912) ∨ (w.2 = 0 ∧ w.1 < 748) ∨
      w.2 = 9)) = true := by
  rw [Multiproof.SmallCaps2.frontSlots2_eq]; decide +kernel

theorem frontWords2_eq : frontWords2 = 6851 := rfl

theorem slot_kind2 {j : Nat} {f : Nat × Nat} (slot : frontSlots2[j]? = some f) :
    j < 6851 ∧ ((f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1+8 ≤ 47912) ∨ (f.2 = 0 ∧ f.1 < 748) ∨ f.2 = 9) := by
  have hj := (List.getElem?_eq_some_iff.mp slot).1
  rw [frontSlots2_length.1, frontWords2_eq] at hj
  exact ⟨hj, of_decide_eq_true (List.all_eq_true.mp frontSlots2_kinds _ (List.mem_of_getElem? slot))⟩

theorem mem_staticSlots2 {e : (Nat × Nat) × Nat} (he : e ∈ staticSlots2) :
    frontSlots2[e.2]? = some e.1 ∧ e.1.2 = 8 := by
  obtain ⟨m, w⟩ := List.mem_filter.mp he
  exact ⟨List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem mem_codedSlots2 {e : NonceCode.Spec × Nat} (he : e ∈ codedSlots2) :
    ∃ f, frontSlots2[e.2]? = some f ∧ f.2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨m, w⟩ := List.mem_filter.mp hx
  exact ⟨x.1, List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem staticSlots2_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ staticSlots2, SlotFits size e := by
  intro e he
  obtain ⟨slot, _⟩ := mem_staticSlots2 he
  obtain ⟨hj, kind⟩ := slot_kind2 slot
  have hf : e.1.1+8 ≤ 47912 := by rcases kind with k | k | k <;> omega
  change 5+e.1.1/8+1 < 2^64 ∧ denseBase+e.2 < 2^64 ∧ denseBase+e.2 < size
  change 33488896+9553 ≤ size at h
  change 5+e.1.1/8+1 < 2^64 ∧ 33488896+e.2 < 2^64 ∧ 33488896+e.2 < size
  exact ⟨by omega, by omega, by omega⟩

theorem zipIdx_snd_nodup2 : (frontSlots2.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem staticSlots2_unique : (staticSlots2.map Prod.snd).Nodup :=
  zipIdx_snd_nodup2.sublist ((List.filter_sublist).map _)

theorem codedSlots2_unique : (codedSlots2.map Prod.snd).Nodup := by
  have e : codedSlots2.map Prod.snd = (frontSlots2.zipIdx.filter fun x => x.1.2 == 0).map Prod.snd := by
    simp [codedSlots2, List.map_map, Function.comp_def]
  rw [e]
  exact zipIdx_snd_nodup2.sublist ((List.filter_sublist).map _)

theorem codedSlots2_fits (size : Nat) (h : denseBase+denseWords ≤ size) :
    ∀ e ∈ codedSlots2, denseBase + e.2 < size ∧ denseBase + e.2 < 2 ^ 64 := by
  intro e he
  obtain ⟨f, slot, _⟩ := mem_codedSlots2 he
  have hj := (slot_kind2 slot).1
  change 33488896+9553 ≤ size at h
  change 33488896+e.2 < size ∧ 33488896+e.2 < 2^64
  exact ⟨by omega, by omega⟩

/-- `prefix_fold_wf` stated on `recoverList` (on a variable list, so the elaborator never evaluates a slot table). -/
theorem wf_recoverList (l : List ((Nat × Nat) × Nat)) : WF (recoverList l) := ShortFrontAligned.prefix_fold_wf l

theorem afterList_inv (l : List ((Nat × Nat) × Nat)) (I : Array Word) (s : St) (inv : Inv s.M) :
    Inv (semXIR I (recoverList l) s).M :=
  inv_sem I (wf_recoverList l) inv

set_option maxRecDepth 200000 in
theorem afterStatic2_inv (I : Array Word) (s : St) (inv : Inv s.M) :
    Inv (semXIR I (recoverList staticSlots2) s).M :=
  afterList_inv staticSlots2 I s inv

-- M-c11: the run of `recoverPacked2` as one equation, and the room after the stored words as a rewrite (the `let`,
-- `unfold` and `simpa` steps the three theorems below had cost about 5 s of kernel time each).
theorem recoverPacked2_run (I : Array Word) (s : St) :
    semXIR I recoverPacked2 s = semXIR I (NonceCode.decodeFront streamBase2 codedSlots2)
      (semXIR I (recoverList staticSlots2) s) := by
  rw [recoverPacked2, semXIR_seq]

theorem afterStatic2_room (I : Array Word) (s : St) (room : denseBase+denseWords ≤ s.M.size) :
    denseBase+denseWords ≤ (semXIR I (recoverList staticSlots2) s).M.size := by
  rw [size_sem]; exact room

/-- A stored word of the stage-2 front, restored. -/
theorem packedStatic2 (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : frontSlots2[j]? = some f) (w : f.2 = 8) :
    rd (semXIR I recoverPacked2 s).M (denseBase+j) = restoredValue I f.1 f.2 := by
  have heap : regs ≤ denseBase + j := by unfold regs denseBase; omega
  have away : ∀ e ∈ codedSlots2, denseBase + j ≠ denseBase + e.2 := by
    intro e he same
    obtain ⟨g, gslot, gw⟩ := mem_codedSlots2 he
    rw [show e.2 = j by omega, slot] at gslot
    cases gslot
    omega
  rw [recoverPacked2_run, (NonceCode.decodeFront_sem I streamBase2 codedSlots2 _ (afterStatic2_inv I s inv)
    (codedSlots2_fits _ (afterStatic2_room I s room)) codedSlots2_unique).2 _ heap away]
  exact ShortFrontAligned.recoverList_hit I staticSlots2 s inv (staticSlots2_fits _ room)
    staticSlots2_unique (f, j) (List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr slot, by simp [w]⟩)

/-- A coded field of the stage-2 front, decoded. -/
private theorem packedAtIdx (I : Array Word) (s : St) (base : Nat)
    (xs : List (NonceCode.Spec × Nat)) (specs : List NonceCode.Spec)
    (hs : xs.map Prod.fst = specs) (hlen : xs.length = 748)
    (decode : ∀ i (hi : i < xs.length),
        rd (semXIR I (NonceCode.decodeFront base xs) s).M (denseBase + xs[i].2) =
        (NonceCode.decodeAll (fun t => I.getD t 0) base (xs.map Prod.fst) 0).getD i 0)
    {j i : Nat} (hi : i < 748)
    (idx : (xs.map Prod.snd).getD i frontWords2 = j) :
    rd (semXIR I (NonceCode.decodeFront base xs) s).M (denseBase+j) =
      (NonceCode.decodeAll (fun t => I.getD t 0) base specs 0).getD i 0 := by
  have len : i < xs.length := by rw [hlen]; exact hi
  rw [List.getD_eq_getElem _ _ (by simpa using len), List.getElem_map] at idx
  have hit := decode i len
  rw [idx, hs] at hit
  exact hit

theorem packedCoded2 (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase+denseWords ≤ s.M.size) {j i : Nat}
    (slot : frontSlots2[j]? = some (i, 0)) :
    rd (semXIR I recoverPacked2 s).M (denseBase+j) =
      (NonceCode.decodeAll (fun t => I.getD t 0) streamBase2 codedSpecs2 0).getD i 0 := by
  obtain ⟨hj, kind⟩ := slot_kind2 slot
  have hi : i < 748 := by rcases kind with k | k | k <;> simp at k; omega
  have idx := List.all_eq_true.mp codedSlots2_index ((i, 0), j)
    (List.mem_zipIdx_iff_getElem?.mpr slot)
  have index : (codedSlots2.map Prod.snd).getD i frontWords2 = j := by
    exact beq_iff_eq.mp idx
  rw [recoverPacked2_run]
  exact packedAtIdx I _ streamBase2 codedSlots2 codedSpecs2 codedSlots2_specs codedSlots2_length
    (NonceCode.decodeFront_sem I streamBase2 codedSlots2 _ (afterStatic2_inv I s inv)
      (codedSlots2_fits _ (afterStatic2_room I s room)) codedSlots2_unique).1 hi index

theorem frontSlots2_kind : frontSlots2.all
    (fun f => decide ((f.2 = 8 ∧ f.1 + 8 ≤ 47912) ∨ f.2 = 0 ∨ f.2 = 9)) = true := by
  rw [Multiproof.SmallCaps2.frontSlots2_eq]; decide +kernel

theorem frontPiece_size2 (p : Proof) (vals : List Word) (hs : isCompactSize2 p.size) {f : Nat × Nat}
    (kind : (f.2 = 8 ∧ f.1 + 8 ≤ 47912) ∨ f.2 = 0 ∨ f.2 = 9) :
    (frontPiece p vals f).size = 8 := by
  unfold frontPiece
  rcases kind with ⟨w, fit⟩ | w | w
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hmin : 76424 ≤ p.size := hs.1
    exact inflateWord_length p f (by omega) (by omega)
  · rw [ite_eq_left w]
    change (wordBytes _).toArray.size = 8
    simp [wordBytes_length]
  · rw [ite_eq_right (by omega), ite_eq_left w]
    rfl


open ShortFrontAligned (physical_word_bits eight eight_len)
theorem expandedFront_words2 {packed front : Proof} (h : expandFront2 packed = some front) :
    front = concat (frontSlots2.map (frontPiece packed (codedValues2 packed))) := by
  unfold expandFront2 at h
  split at h
  · contradiction
  · rw [← assemble_eq]
    exact (Option.some.inj h).symm
theorem restored_slot_bits2 (c : Digest) (p : Proof) (L : Log) (size : isCompactSize2 p.size)
    (pos width : Nat) (fit : pos + width ≤ shortFrontBytes2)
    (hw : width ≤ 8) :
    restoredValue (extractorInput c p L).toArray pos width =
      toWord (ofLE (inflateWord p (pos,width)).data.toList) := by
  let index := pos / 8
  let off := pos % 8
  have hFit : 8 * index + 16 ≤ p.size := by
    change pos + width ≤ 48440 at fit
    have hmin : 76424 ≤ p.size := size.1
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
    · rw [ite_eq_right zero]
  rw [select, CompactEndian.extract_bytes a b ha hb off width (by omega) hw, cut,
    inflateWord_bits p pos width]


attribute [local irreducible] frontSlots2 expandFront2
theorem expanded_read2 {p front : Proof} (hs : isCompactSize2 p.size)
    (h : expandFront2 p = some front) {j : Nat} (hj : j < 6851) :
    ∃ f, frontSlots2[j]? = some f ∧ front.extract (8*j) (8*j+8) = frontPiece p (codedValues2 p) f := by
  have ix : j < frontSlots2.length := by rw [frontSlots2_length.1, frontWords2_eq]; exact hj
  have each : ∀ f ∈ frontSlots2, (frontPiece p (codedValues2 p) f).size = 8 := fun f hf =>
    frontPiece_size2 p _ hs (of_decide_eq_true (List.all_eq_true.mp frontSlots2_kind _ hf))
  have e := extractPieces (frontPiece p (codedValues2 p)) frontSlots2 ix each
  rw [← expandedFront_words2 h] at e
  exact ⟨frontSlots2[j], List.getElem?_eq_getElem ix, e⟩

theorem tape_stream2 (c : Digest) (p : Proof) (L : Log) (hs : isCompactSize2 p.size) :
    ∀ x < 1025, (extractorInput c p L).toArray.getD (streamBase2 + x) 0 = tapeWord p (streamBase2 + x) := by
  intro x hx
  have hmin : 76424 ≤ p.size := hs.1
  have idx : 5993 + x < (p.size + 7) / 8 := by omega
  rw [show streamBase2 + x = 5 + (5993 + x) from by change 5 + 47944/8 + x = _; omega,
    ShortFrontAligned.physical_word_bits c p L _ idx]
  unfold tapeWord
  rw [show 5 + (5993 + x) - 5 = 5993 + x by omega, get_bytes p _ (by omega)]

theorem coded_values_tape2 (c : Digest) (p : Proof) (L : Log) (hs : isCompactSize2 p.size) :
    NonceCode.decodeAll (fun t => (extractorInput c p L).toArray.getD t 0) streamBase2 codedSpecs2 0 =
      codedValues2 p :=
  NonceCode.decodeAll_congr _ _ streamBase2 (by decide) (tape_stream2 c p L hs) codedSpecs2 0


theorem mid_word (c : Digest) (p front0 : Proof) (L : Log) (s : St)
    (hs : isCompactSize2 p.size) (expanded : expandFront2 p = some front0)
    (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size) {j : Nat} (lo : 5954 ≤ j) (hi : j < 6851) :
    rd (semXIR (extractorInput c p L).toArray recoverPacked2 s).M (denseBase+j) =
      (packBytes front0.data.toList).getD j 0 := by
  obtain ⟨f, entry, word⟩ := expanded_read2 hs expanded hi
  obtain ⟨-, kind⟩ := slot_kind2 entry
  have stored : f.2 ≠ 9 := by
    intro derived
    have chk := List.all_eq_true.mp derived_in_range2 (f, j) (List.mem_zipIdx_iff_getElem?.mpr entry)
    change ((f.2 != 9 || (decide (1280 ≤ 8*j) && decide (8*j+8 ≤ 47632))) ||
        decide (54808 ≤ 8*j)) = true at chk
    have high : decide (54808 ≤ 8*j) = false := decide_eq_false (by omega)
    have low : decide (8*j+8 ≤ 47632) = false := decide_eq_false (by omega)
    rw [high, low, derived] at chk
    simp at chk
  have bound : 8*j+8 ≤ front0.size := by
    have hit := congrArg ByteArray.size word
    rw [ByteArray.size_extract,frontPiece_size2 p _ hs
      (of_decide_eq_true (List.all_eq_true.mp frontSlots2_kind _ (List.mem_of_getElem? entry)))] at hit
    omega
  rw [alignedWord front0 bound, word]
  rcases kind with ⟨w, -, fit⟩ | ⟨w, small⟩ | w
  · rw [packedStatic2 _ s inv room entry w,
      restored_slot_bits2 c p L hs _ _ (by change _ ≤ 48440; omega) (by omega)]
    unfold frontPiece
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨i, z⟩ := f
    simp only at w
    subst w
    rw [packedCoded2 _ s inv room entry, coded_values_tape2 c p L hs]
    unfold frontPiece
    rw [ite_eq_left rfl]
    exact (word_roundtrip _).symm
  · exact absurd w stored


theorem recovered (c : Digest) (p front0 : Proof) (L : Log) (s : St)
    (hs : isCompactSize2 p.size) (expanded : expandFront2 p = some front0)
    (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size) :
    RecoveredMid (semXIR (extractorInput c p L).toArray recoverPacked2 s).M front0 :=
  fun _ lo hi => mid_word c p front0 L s hs expanded inv room lo hi

theorem ready (c : Digest) (p front0 front raw : Proof) (L : Log) (s : St)
    (hs : isCompactSize2 p.size) (expanded : expandFront2 p = some front0)
    (inv : Inv s.M) (room : denseBase+denseWords ≤ s.M.size)
    (f : Filled2 front0 front) {op : List ByteArray}
    (rest : Multiproof.SmallCapsS2.Restored front raw op) :
    FrontWordsReady (semXIR (extractorInput c p L).toArray recoverPacked2 s).M raw :=
  ready_from_mid f rest (recovered c p front0 L s hs expanded inv room)

end EVFullFill.Recovery
