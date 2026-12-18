-- New for every H(0) (Δ6 step 6): the H(0) front (`frontOfRawH`, ← `frontOfRaw`): the compact and fallback fronts
-- `compactFrontH`/`fallbackFrontH` restore the H(0) front words, replay the H(0) chain and read the H(0) caps, so
-- the front is ready (`FrontReadyH`) for the raw proof of a wire proof at `layoutH` (`RawOfAt layoutH`).
import SmallCapsFrontDataH
import SmallCapsInput
import SmallCapsCertPfH

/-!
# The H(0) front

The leader's front proofs (`SmallCapsRecover`, `SmallCapsExtractWords`, `SmallCapsExtractChain`, `SmallCapsCaps`,
`SmallCapsReadRows`, `SmallCapsFrontSem`, `SmallCapsInput`) at the H(0) layout:

* **The expanded front** (`expandFrontWL_words`, `expanded_readH`): the fast decoder at a layout is the slot-wise
  front (`assembleW_eq`, `decodeW_eq`), and `rawFrontSliceH` places the front's words in the raw proof
  (`restoredAt_region`).
* **The restorations** (`packed_frontH`, `fallback_frontH`, `recoveredPacked_rawH`, `recoveredFallback_rawH`).
* **The chain** (`table_matchesH`, `chain_recoveredH`) at the H(0) schedule map.
* **The caps** (`compactCapWordsH`, `fallbackCapWordsH`) and the reads at cap words `capW`
  (`layeredRead_stepAt`, `layeredReads_semAt`).
* **`front_semH`**, **`frontOfRawH`**; the size facts `rawOfAtH_bounds`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords SlotFits restoredValue)

/-! ## The H(0) layout's regions -/

/-- The H(0) regions, written out. -/
theorem regsOf_H : regsOf layoutH = ⟨57896, 109400, 110040, 57896, 141720, 150272, 58536, 170688, 171048, 67088⟩ :=
  rfl

/-- **The H(0) front word map**, written out. -/
theorem wordAt_H (j : Nat) : wordAt layoutH j =
    if j < 7237 then j else if j < 7317 then j + 6438 else if j < 8386 then j + 10398 else j + 12950 := by
  unfold wordAt
  rw [regsOf_H]
  rfl

/-- **The H(0) front offset map**, written out. -/
theorem localOffAt_H (off : Nat) : localOffAt layoutH off =
    if off < 57896 then off else if off < 110040 then off - 51504 else if off < 150272 then off - 83184
    else off - 103600 := by
  unfold localOffAt
  rw [regsOf_H]
  rfl

/-- The H(0) front words map into the raw proof. -/
theorem wordAtH_range (i : Nat) (hi : i < 8431) : wordAt layoutH i < 21381 := by
  rw [wordAt_H]
  split_ifs <;> omega

/-! ## The expanded front at a layout -/

/-- The coded fields' values at `y` (`codedValues` at `y`). -/
def codedValuesAt (y : Layout) (packed : Proof) : List Word :=
  NonceCode.decodeAll (tapeWord packed) (streamBaseAt y) (codedSpecsAt y) 0

theorem codedValuesWL_get (y : Layout) (p : ByteArray) (i : Nat) :
    (codedValuesWL y p)[i]! = UInt64.ofBitVec ((codedValuesAt y p).getD i 0) := by
  have h : (codedValuesWL y p).toList = (codedValuesAt y p).map UInt64.ofBitVec := by
    show (decodeW (tapeWordW p) (.ofBitVec (toWord (5 + y.streamByte / 8))) ((codedSpecsAt y).map SpecW.of) 0
      #[]).toList = _
    rw [decodeW_eq (tapeWordW p) (tapeWord p) (fun n => rd64_eq p _) (5 + y.streamByte / 8) (codedSpecsAt y) 0 #[]]
    rfl
  rw [getElem!_def, ← Array.getElem?_toList, h, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (codedValuesAt y p)[i]? <;> rfl

/-- **The fast decoder's front at a layout is the slot-wise front** (`expandedFront_words` at `y`). -/
theorem expandFrontWL_words {y : Layout} {packed front : Proof} (h : expandFrontWL y packed = some front) :
    front = concat ((frontSlotsAt y).map (frontPiece packed (codedValuesAt y packed))) := by
  unfold expandFrontWL at h
  split at h
  · contradiction
  · rw [← Option.some.inj h, assembleW_eq packed _ (codedValuesAt y packed) (codedValuesWL_get y packed),
      foldl_concat, show ByteArray.emptyWithCapacity 53360 = ByteArray.empty from rfl, ByteArray.empty_append]
    rfl

theorem frontPiece_sizeH (p : Proof) (vals : List Word) (hs : p.size = layoutH.packed) {f : Nat × Nat}
    (kind : (f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1 + 8 ≤ 60176) ∨ (f.2 = 0 ∧ f.1 < 846)) :
    (frontPiece p vals f).size = 8 := by
  unfold frontPiece
  rcases kind with ⟨w, -, fit⟩ | ⟨w, -⟩
  · rw [if_neg (by omega)]
    exact inflateWord_length p f (by omega) (by rw [hs]; change _ ≤ 146776; omega)
  · rw [if_pos w]
    change (wordBytes _).toArray.size = 8
    simp [wordBytes_length]

theorem slot_kindH {j : Nat} {f : Nat × Nat} (slot : (frontSlotsAt layoutH)[j]? = some f) :
    j < 8431 ∧ ((f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1 + 8 ≤ 60176) ∨ (f.2 = 0 ∧ f.1 < 846)) := by
  have hj := (List.getElem?_eq_some_iff.mp slot).1
  rw [frontSlotsH_length] at hj
  exact ⟨hj, of_decide_eq_true (List.all_eq_true.mp frontSlotsH_kind _ (List.mem_of_getElem? slot))⟩

attribute [local irreducible] frontSlotsAt expandFrontWL

theorem expanded_readH {p front : Proof} (hs : p.size = layoutH.packed)
    (h : expandFrontWL layoutH p = some front) {j : Nat} (hj : j < 8431) :
    ∃ f, (frontSlotsAt layoutH)[j]? = some f ∧
      front.extract (8 * j) (8 * j + 8) = frontPiece p (codedValuesAt layoutH p) f := by
  have ix : j < (frontSlotsAt layoutH).length := by rwa [frontSlotsH_length]
  have each : ∀ f ∈ frontSlotsAt layoutH, (frontPiece p (codedValuesAt layoutH p) f).size = 8 := fun f hf =>
    frontPiece_sizeH p _ hs (of_decide_eq_true (List.all_eq_true.mp frontSlotsH_kind _ hf))
  have e := extractPieces (frontPiece p (codedValuesAt layoutH p)) (frontSlotsAt layoutH) ix each
  rw [← expandFrontWL_words h] at e
  exact ⟨(frontSlotsAt layoutH)[j], List.getElem?_eq_getElem ix, e⟩

/-- **A front word sits in the raw proof at its raw word** (`rawFrontSlice` at H(0)). -/
theorem rawFrontSliceH {front raw : Proof} {op : List ByteArray} (h : RestoredAt layoutH front raw op)
    {j : Nat} (hj : j < 8431) :
    raw.extract (8 * wordAt layoutH j) (8 * wordAt layoutH j + 8) = front.extract (8 * j) (8 * j + 8) := by
  rw [wordAt_H]
  split_ifs with a b c
  · have hit := (restoredAt_region rawOk_H h (start := 0) (stop := 57896) (dest := 0)
      (off := 8 * j) (len := 8) (by decide) (by omega) (by omega)).1
    simpa using hit
  · have hit := (restoredAt_region rawOk_H h (start := 109400) (stop := 110040) (dest := 57896)
      (off := 8 * (j + 6438)) (len := 8) (by decide) (by omega) (by omega)).1
    rwa [show 57896 + 8 * (j + 6438) - 109400 = 8 * j by omega] at hit
  · have hit := (restoredAt_region rawOk_H h (start := 141720) (stop := 150272) (dest := 58536)
      (off := 8 * (j + 10398)) (len := 8) (by decide) (by omega) (by omega)).1
    rwa [show 58536 + 8 * (j + 10398) - 141720 = 8 * j by omega] at hit
  · have hit := (restoredAt_region rawOk_H h (start := 170688) (stop := 171048) (dest := 67088)
      (off := 8 * (j + 12950)) (len := 8) (by decide) (by omega) (by omega)).1
    rwa [show 67088 + 8 * (j + 12950) - 170688 = 8 * j by omega] at hit

/-- **A stored field read off the tape** (`restored_slot_bits` for any proof with `16` bytes past the field). -/
theorem restored_slot_bitsG (c : Digest) (p : Proof) (L : Log) (pos width : Nat) (fit : pos + 16 ≤ p.size)
    (hw : width ≤ 8) :
    restoredValue (extractorInput c p L).toArray pos width =
      toWord (ofLE (inflateWord p (pos, width)).data.toList) := by
  let index := pos / 8
  let off := pos % 8
  have hFit : 8 * index + 16 ≤ p.size := by dsimp only [index]; omega
  have low : index < (p.size + 7) / 8 := by omega
  have high : index + 1 < (p.size + 7) / 8 := by omega
  let a := ShortFrontAligned.eight p (8 * index)
  let b := ShortFrontAligned.eight p (8 * (index + 1))
  have ha : a.length = 8 := ShortFrontAligned.eight_len p _ (by omega)
  have hb : b.length = 8 := ShortFrontAligned.eight_len p _ (by omega)
  have ho : off < 8 := Nat.mod_lt pos (by decide)
  have joined : a ++ b = (p.data.toList.drop (8 * index)).take 16 := by
    have split := List.take_append_drop 8 ((p.data.toList.drop (8 * index)).take 16)
    simpa only [a, b, ShortFrontAligned.eight, List.take_take, List.drop_take, List.drop_drop,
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
    ShortFrontAligned.physical_word_bits c p L index low, ShortFrontAligned.physical_word_bits c p L (index + 1) high]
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

/-! ## The restorations -/

theorem mem_staticSlotsAt {y : Layout} {e : (Nat × Nat) × Nat} (he : e ∈ staticSlotsAt y) :
    (frontSlotsAt y)[e.2]? = some e.1 ∧ e.1.2 = 8 := by
  obtain ⟨m, w⟩ := List.mem_filter.mp he
  exact ⟨List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem mem_codedSlotsAt {y : Layout} {e : NonceCode.Spec × Nat} (he : e ∈ codedSlotsAt y) :
    ∃ f, (frontSlotsAt y)[e.2]? = some f ∧ f.2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨m, w⟩ := List.mem_filter.mp hx
  exact ⟨x.1, List.mem_zipIdx_iff_getElem?.mp m, by simpa using w⟩

theorem zipIdx_snd_nodupAt (y : Layout) : ((frontSlotsAt y).zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem staticSlotsAt_unique (y : Layout) : ((staticSlotsAt y).map Prod.snd).Nodup :=
  (zipIdx_snd_nodupAt y).sublist ((List.filter_sublist).map _)

theorem codedSlotsAt_unique (y : Layout) : ((codedSlotsAt y).map Prod.snd).Nodup := by
  have e : (codedSlotsAt y).map Prod.snd = ((frontSlotsAt y).zipIdx.filter fun x => x.1.2 == 0).map Prod.snd := by
    simp [codedSlotsAt, List.map_map, Function.comp_def]
  rw [e]
  exact (zipIdx_snd_nodupAt y).sublist ((List.filter_sublist).map _)

theorem staticSlotsH_fits (size : Nat) (h : denseBase + denseWords ≤ size) :
    ∀ e ∈ staticSlotsAt layoutH, SlotFits size e := by
  intro e he
  obtain ⟨slot, _⟩ := mem_staticSlotsAt he
  obtain ⟨hj, kind⟩ := slot_kindH slot
  have hf : e.1.1 + 8 ≤ 60176 := by rcases kind with k | k <;> omega
  change 33488896 + 9553 ≤ size at h
  change 5 + e.1.1 / 8 + 1 < 2 ^ 64 ∧ 33488896 + e.2 < 2 ^ 64 ∧ 33488896 + e.2 < size
  exact ⟨by omega, by omega, by omega⟩

theorem codedSlotsH_fits (size : Nat) (h : denseBase + denseWords ≤ size) :
    ∀ e ∈ codedSlotsAt layoutH, denseBase + e.2 < size ∧ denseBase + e.2 < 2 ^ 64 := by
  intro e he
  obtain ⟨f, slot, _⟩ := mem_codedSlotsAt he
  have hj := (slot_kindH slot).1
  change 33488896 + 9553 ≤ size at h
  change 33488896 + e.2 < size ∧ 33488896 + e.2 < 2 ^ 64
  exact ⟨by omega, by omega⟩

theorem afterStatic_invAt (y : Layout) (I : Array Word) (s : St) (inv : Inv s.M) :
    Inv (semXIR I (recoverList (staticSlotsAt y)) s).M :=
  inv_sem I (ShortFrontAligned.prefix_fold_wf _) inv

theorem staticSlotsH_length : (staticSlotsAt layoutH).length ≤ 8431 := by
  have := (List.filter_sublist (p := fun x : (Nat × Nat) × Nat => x.1.2 == 8)
    (l := (frontSlotsAt layoutH).zipIdx)).length_le
  rw [List.length_zipIdx, frontSlotsH_length] at this
  exact this

/-- **The H(0) compact restoration meets the shared front proofs' needs** (`packed_front` at H(0)). -/
theorem packed_frontH : FrontRecover recoverPackedH where
  wf := ⟨ShortFrontAligned.prefix_fold_wf _, NonceCode.decodeFront_wf _ _⟩
  noLoop := ⟨noLoop_recover _, NonceCode.decodeFront_noLoop _ _⟩
  noOut := by
    change (hasOut (recoverList (staticSlotsAt layoutH)) ||
      hasOut (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH))) = false
    rw [recover_noOut, decodeFront_noOut]
    rfl
  cost := fun t => by
    have a : cost (recoverList (staticSlotsAt layoutH)) t ≤ 41 * (staticSlotsAt layoutH).length + 1 :=
      ShortFrontAligned.prefix_fold_cost _ t
    have b := NonceCode.decodeFront_cost (streamBaseAt layoutH) t (codedSlotsAt layoutH)
    have l := staticSlotsH_length
    rw [codedSlotsH_length] at b
    change cost (recoverList (staticSlotsAt layoutH)) t +
      cost (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) t + 1 ≤ _
    omega
  keep := fun I s inv room j heap high => by
    let mid := semXIR I (recoverList (staticSlotsAt layoutH)) s
    have inv' : Inv mid.M := afterStatic_invAt layoutH I s inv
    have room' : denseBase + denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
    have run : semXIR I recoverPackedH s =
        semXIR I (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) mid := by
      unfold recoverPackedH recoverPackedAt
      rw [semXIR_seq]
    rw [run, (NonceCode.decodeFront_sem I _ (codedSlotsAt layoutH) mid inv' (codedSlotsH_fits _ room')
      (codedSlotsAt_unique layoutH)).2 j heap (fun e he => by
        obtain ⟨f, slot, _⟩ := mem_codedSlotsAt he
        have := (slot_kindH slot).1
        change ¬ j = 33488896 + e.2
        change 33488896 + 9553 ≤ j at high
        omega)]
    exact ShortFrontAligned.recoverList_other I (staticSlotsAt layoutH) s inv (staticSlotsH_fits _ room) j heap
      (fun e he => by
        obtain ⟨slot, _⟩ := mem_staticSlotsAt he
        have := (slot_kindH slot).1
        change ¬ j = 33488896 + e.2
        change 33488896 + 9553 ≤ j at high
        omega)

theorem fallbackSlotsH_fits (size : Nat) (h : denseBase + denseWords ≤ size) :
    ∀ e ∈ fallbackSlotsAt layoutH, SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ : j < 8431 := List.mem_range.mp hj
  have hL := wordAtH_range j hJ
  simp only [SlotFits]
  change 33488896 + 9553 ≤ size at h
  change 5 + 8 * wordAt layoutH j / 8 + 1 < 2 ^ 64 ∧ 33488896 + j < 2 ^ 64 ∧ 33488896 + j < size
  exact ⟨by omega, by omega, by omega⟩

theorem fallbackSlotsAt_unique (y : Layout) : ((fallbackSlotsAt y).map Prod.snd).Nodup := by
  simpa [fallbackSlotsAt, List.map_map, Function.comp_def] using List.nodup_range (n := y.frontBytes / 8)

/-- **The H(0) fallback restoration meets the shared front proofs' needs** (`fallback_front` at H(0)). -/
theorem fallback_frontH : FrontRecover recoverFallbackH :=
  recoverList_front (fallbackSlotsAt layoutH) (by simp [fallbackSlotsAt]; decide)
    (fun e he => by
      obtain ⟨j, h, rfl⟩ := List.mem_map.mp he
      have : j < 8431 := List.mem_range.mp h
      dsimp only
      omega)
    fallbackSlotsH_fits

/-- A stored word of the H(0) front, restored (`packedStatic` at H(0)). -/
theorem packedStaticH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : (frontSlotsAt layoutH)[j]? = some f) (w : f.2 = 8) :
    rd (semXIR I recoverPackedH s).M (denseBase + j) = restoredValue I f.1 f.2 := by
  let mid := semXIR I (recoverList (staticSlotsAt layoutH)) s
  have inv' : Inv mid.M := afterStatic_invAt layoutH I s inv
  have room' : denseBase + denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
  have run : semXIR I recoverPackedH s =
      semXIR I (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) mid := by
    unfold recoverPackedH recoverPackedAt
    rw [semXIR_seq]
  have heap : regs ≤ denseBase + j := by unfold regs denseBase; omega
  have away : ∀ e ∈ codedSlotsAt layoutH, denseBase + j ≠ denseBase + e.2 := by
    intro e he same
    obtain ⟨g, gslot, gw⟩ := mem_codedSlotsAt he
    rw [show e.2 = j by omega, slot] at gslot
    cases gslot
    omega
  rw [run, (NonceCode.decodeFront_sem I _ (codedSlotsAt layoutH) mid inv' (codedSlotsH_fits _ room')
    (codedSlotsAt_unique layoutH)).2 _ heap away]
  exact ShortFrontAligned.recoverList_hit I (staticSlotsAt layoutH) s inv (staticSlotsH_fits _ room)
    (staticSlotsAt_unique layoutH) (f, j)
    (List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr slot, by simp [w]⟩)

/-- A coded field of the H(0) front, decoded (`packedCoded` at H(0)). -/
theorem packedCodedH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j i : Nat}
    (slot : (frontSlotsAt layoutH)[j]? = some (i, 0)) :
    rd (semXIR I recoverPackedH s).M (denseBase + j) =
      (NonceCode.decodeAll (fun t => I.getD t 0) (streamBaseAt layoutH) (codedSpecsAt layoutH) 0).getD i 0 := by
  let mid := semXIR I (recoverList (staticSlotsAt layoutH)) s
  have inv' : Inv mid.M := afterStatic_invAt layoutH I s inv
  have room' : denseBase + denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
  have run : semXIR I recoverPackedH s =
      semXIR I (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) mid := by
    unfold recoverPackedH recoverPackedAt
    rw [semXIR_seq]
  obtain ⟨hj, kind⟩ := slot_kindH slot
  have hi : i < 846 := by rcases kind with k | k <;> simp at k; omega
  have idx := List.all_eq_true.mp codedSlotsH_index ((i, 0), j) (List.mem_zipIdx_iff_getElem?.mpr slot)
  have len : i < (codedSlotsAt layoutH).length := by rw [codedSlotsH_length]; exact hi
  rw [List.getD_eq_getElem _ _ (by simpa using len), List.getElem_map] at idx
  have idx' : (codedSlotsAt layoutH)[i].2 = j := by simpa using idx
  have hit := (NonceCode.decodeFront_sem I (streamBaseAt layoutH) (codedSlotsAt layoutH) mid inv'
    (codedSlotsH_fits _ room') (codedSlotsAt_unique layoutH)).1 i len
  rw [idx', codedSlotsH_specs] at hit
  rw [run, hit]

theorem fallbackSlotH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j : Nat} (hj : j < 8431) :
    rd (semXIR I recoverFallbackH s).M (denseBase + j) = I.getD (5 + wordAt layoutH j) 0 := by
  have included : ((8 * wordAt layoutH j, 8), j) ∈ fallbackSlotsAt layoutH :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (by change j < 8431; exact hj), rfl⟩
  rw [show recoverFallbackH = recoverList (fallbackSlotsAt layoutH) from rfl,
    ShortFrontAligned.recoverList_hit I (fallbackSlotsAt layoutH) s inv
      (fallbackSlotsH_fits _ room) (fallbackSlotsAt_unique layoutH) _ included]
  simpa [restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5 + wordAt layoutH j) 0)

/-! ## The restored front words are the raw proof's -/

/-- The extractor's tape words over the H(0) stream are the verifier's (`tape_stream` at H(0)). -/
theorem tape_streamH (c : Digest) (p : Proof) (L : Log) (hs : p.size = layoutH.packed) :
    ∀ x < 1025, (extractorInput c p L).toArray.getD (streamBaseAt layoutH + x) 0 =
      tapeWord p (streamBaseAt layoutH + x) := by
  intro x hx
  have hp : p.size = 146776 := hs
  have idx : 7522 + x < (p.size + 7) / 8 := by omega
  rw [show streamBaseAt layoutH + x = 5 + (7522 + x) from by change 5 + 60176 / 8 + x = _; omega,
    ShortFrontAligned.physical_word_bits c p L _ idx]
  unfold tapeWord
  rw [show 5 + (7522 + x) - 5 = 7522 + x by omega, get_bytes p _ (by omega)]

theorem coded_values_tapeH (c : Digest) (p : Proof) (L : Log) (hs : p.size = layoutH.packed) :
    NonceCode.decodeAll (fun t => (extractorInput c p L).toArray.getD t 0) (streamBaseAt layoutH)
      (codedSpecsAt layoutH) 0 = codedValuesAt layoutH p :=
  NonceCode.decodeAll_congr _ _ _ (by decide) (tape_streamH c p L hs) _ 0

/-- **The restored H(0) compact front is the raw proof's front** (`recoveredPacked_raw` at H(0)). -/
theorem recoveredPacked_rawH (c : Digest) (p front raw : Proof) (L : Log) (s : St)
    (hs : p.size = layoutH.packed) (expanded : expandFrontWL layoutH p = some front) {op : List ByteArray}
    (restored : RestoredAt layoutH front raw op) (inv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 8431) :
    rd (semXIR (extractorInput c p L).toArray recoverPackedH s).M (denseBase + j) =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0 := by
  obtain ⟨f, entry, word⟩ := expanded_readH hs expanded hj
  obtain ⟨-, kind⟩ := slot_kindH entry
  have bound := wordAtH_range j hj
  have target : 8 * wordAt layoutH j + 8 ≤ raw.size := by
    rw [restoredAt_size rawOk_H restored]
    change _ ≤ 171048
    omega
  rw [alignedWord raw target, rawFrontSliceH restored hj, word]
  rcases kind with ⟨w, -, fit⟩ | ⟨w, small⟩
  · rw [packedStaticH _ s inv room entry w,
      restored_slot_bitsG c p L _ _ (by rw [hs]; change _ ≤ 146776; omega) (by omega)]
    unfold frontPiece
    rw [if_neg (by omega)]
  · obtain ⟨i, z⟩ := f
    simp only at w
    subst w
    rw [packedCodedH _ s inv room entry, coded_values_tapeH c p L hs]
    unfold frontPiece
    rw [if_pos rfl]
    exact (word_roundtrip _).symm

/-- **The restored H(0) fallback front is the raw proof's front** (`recoveredFallback_raw` at H(0)). -/
theorem recoveredFallback_rawH (c : Digest) (p : Proof) (L : Log) (s : St)
    (hs : p.size = layoutH.fallbackBytes) (inv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 8431) :
    rd (semXIR (extractorInput c p L).toArray recoverFallbackH s).M (denseBase + j) =
      (packBytes (p.extract 0 layoutH.rawBytes).data.toList).getD (wordAt layoutH j) 0 := by
  have hi := wordAtH_range j hj
  have hp : p.size = 276456 := hs
  have hRaw : (p.extract 0 layoutH.rawBytes).size = 171048 := by
    rw [ByteArray.size_extract, hp]
    rfl
  rw [fallbackSlotH _ s inv room hj, getD_toArray, tape_getD_proof c p L (by omega),
    ← List.getD_eq_getElem _ 0, alignedWord p (by omega), alignedWord (p.extract 0 layoutH.rawBytes)]
  · rw [ByteArray.extract_extract]
    simp only [Nat.zero_add]
    rw [Nat.min_eq_left]
    change _ ≤ 171048
    omega
  · rw [hRaw]
    omega

/-! ## The H(0) chain -/

theorem chainEntryAt_length (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) (p : Nat) :
    (chainEntryAt y schedOf sh p).length = 4 := by
  unfold chainEntryAt
  split <;> rfl

theorem chainTableAt_length (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) :
    (chainTableAt y schedOf sh).length = 4 * (nChAt schedOf sh + 1) := by
  rw [chainTableAt, List.length_flatMap]
  simp only [chainEntryAt_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  ring

theorem chainEntryAt_getD {y : Layout} {schedOf : Shape → List V.Item} {sh : Shape} {p k : Nat}
    (hp : p ≤ nChAt schedOf sh) (hk : k < 4) :
    (chainTableAt y schedOf sh).getD (4 * p + k) 0 = (chainEntryAt y schedOf sh p).getD k 0 :=
  getD_flatMap4 _ (chainEntryAt_length y schedOf sh) _ p k (by omega) hk

/-- Every H(0) chain message is readable from the H(0) front (`msgKept` at H(0)). -/
theorem msgKeptH {p : Nat} (hp0 : 0 < p) (hpN : p < nChAt sched6H P17H) :
    allowedAt layoutH (msgAt sched6H P17H p) := by
  apply of_decide_eq_true (List.all_eq_true.mp msgsKept_H _ _)
  have h : p - 1 < (msgsAt sched6H P17H).length := by simp only [nChAt] at hpN; omega
  rw [msgAt, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem compactMsgH_small {p : Nat} (hp0 : 0 < p) :
    (compactMsgH p).1 ≤ 67448 := by
  unfold compactMsgH compactMsgAt
  dsimp only
  split
  · omega
  · rename_i nonzero
    have hp' : p < nChAt sched6H P17H := by
      by_contra! h
      have out : (msgsAt sched6H P17H).length ≤ p - 1 := by simp only [nChAt] at h; omega
      exact nonzero (by rw [msgAt, List.getD_eq_default _ _ out])
    have kept := msgKeptH hp0 hp'
    have m8 : (msgAt sched6H P17H p).2 % 8 = 0 := (kept.resolve_left nonzero).2.1
    obtain ⟨al, lt, -⟩ := wordAt_local layoutH regsOk_H kept nonzero (j := 0) (by omega)
    have fb : layoutH.frontBytes = 67448 := rfl
    rw [fb] at lt
    omega

/-- **The H(0) compact chain's table realises the H(0) chain's targets** (`table_matches` at H(0)) on a tape whose
first front words are the raw proof's front. -/
theorem table_matchesH (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = layoutH.rawBytes)
    (read : ∀ j < 8431, (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0)
    (enough : 67448 ≤ p.size) :
    TabW (extractorInput c p L).toArray (fsQAt sched6H P17H raw) (nChAt sched6H P17H) chainTableH := by
  have tab : chainTableH = chainTableAt layoutH sched6H P17H := rfl
  refine ⟨chainTableAt_length _ _ _, fun i hi0 hiN => ⟨?_, fun hiN' d => ?_⟩⟩
  · rw [tab, chainEntryAt_getD hiN (by norm_num), chainEntryAt, if_neg (by omega)]
    show (toWord (5 + (compactMsgH i).1 / 8)).toNat < 2 ^ 62
    have h := compactMsgH_small hi0
    rw [toNat_toWord (by omega)]
    omega
  · have h := compactMsgH_small hi0
    obtain ⟨ho, hl, hol, _⟩ := msgAt_ok chainOKAt_H hi0 hiN'
    have e0 := chainEntryAt_getD (y := layoutH) hiN (k := 0) (by norm_num)
    have e1 := chainEntryAt_getD (y := layoutH) hiN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [tab, e0, e1, chainEntryAt, if_neg (by omega)]
    have hz : (fsQAt sched6H P17H raw i d).size = 32 + (msgAt sched6H P17H i).2 := by
      rw [fsQAt, if_neg (by omega), ByteArray.size_append, extract_size raw (by omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; have h := chainOKAt_H.pz; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQAt_data i hi0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c p L).toArray.getD
      ((toWord (5 + (compactMsgH i).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · have nonzero : (msgAt sched6H P17H i).2 ≠ 0 := by omega
      have j' : j - 4 < (msgAt sched6H P17H i).2 / 8 := by omega
      obtain ⟨_, bound, addr⟩ := wordAt_local layoutH regsOk_H (msgKeptH hi0 hiN') nonzero j'
      have fb : layoutH.frontBytes / 8 = 8431 := rfl
      rw [fb] at bound
      have off : (compactMsgH i).1 = localOffAt layoutH (msgAt sched6H P17H i).1 := by
        simp [compactMsgH, compactMsgAt, nonzero]
      rw [toNat_toWord (by omega), Nat.add_assoc, off, getD_toArray,
        tape_getD_proof c p L (by omega), ← List.getD_eq_getElem _ 0, read _ bound, addr]
      generalize msgAt sched6H P17H i = m at ho hl hol j' ⊢
      obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at j'
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      exact extract_words raw (by omega) (by omega)

/-- **The H(0) chain's answers** (`chain_recovered` at H(0)): on a heap whose dense front holds the raw proof's
front, the dense chain over `chainTableH` writes the H(0) first-match chain's answers and keeps the heap outside the
chain's area. -/
theorem chain_recoveredH (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hraw : raw.size = layoutH.rawBytes) (enough : ShortFrontAligned.logicalFront ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (hSt : ¬ StateHit L) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (size : chEnd ≤ s.M.size)
    (dense : ∀ j < 8431, rd s.M (denseBase + j) = (packBytes raw.data.toList).getD (wordAt layoutH j) 0) :
    let I := (extractorInput c p L).toArray
    let final := semXIR I (ShortFrontAligned.denseChain (posL p.size) (nChAt sched6H P17H) chainTableH sd6) s
    (∀ i < nChAt sched6H P17H, ∀ a,
      fmAns (fsQAt sched6H P17H raw) zeroDL L i = some a → ∀ m < 4,
      rd final.M (ansB + 4 * i + m) = (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd final.M y = rd s.M y) := by
  dsimp only
  let v := virtualOf p s
  have sz : v.size = p.size := virtualOf_size s enough
  have read : ∀ j < 8431, (packBytes v.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0 := by
    intro j hj
    rw [virtualOf_word enough (by change j < 9553; omega), dense j hj]
  have table := table_matchesH c v raw L hraw read (by rw [sz]; exact le_trans (by decide) enough)
  have hV : (extractorInput c v L).length ≤ 2 ^ 64 := (tape_length_eq c p v L sz).trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have len : chainTableH.length ≤ 8192 := by
    rw [show chainTableH = chainTableAt layoutH sched6H P17H from rfl, chainTableAt_length, nChAt_H]
    norm_num
  rw [ShortFrontAligned.denseChain_exact _ _ s _ _ _ chainOKAt_H.nCh len model size]
  have eqPos : 5 + (v.size + 7) / 8 = posL p.size := by rw [sz]; rfl
  obtain ⟨-, hans, hheap⟩ := chainIR_sem c v L eqPos hq hV
    chainOKAt_H.nCh table (seedOK_sd6 _) (st₀ := zeroDL) (by rw [fsQAt, if_pos rfl]; rfl) s inv size
  refine ⟨fun i hi a ha m hm => ?_, hheap⟩
  have hs : ∀ i d, 0 < i → stateIn (fsQAt sched6H P17H raw i d) = some d :=
    fun i d hi => stateIn_fsQAt chainOKAt_H raw hi d
  have hsc := scanC_answers (N := nChAt sched6H P17H) (st₀ := zeroDL) hs hSt hi
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChAt sched6H P17H) (st₀ := zeroDL) (L := L) (T := fsQAt sched6H P17H raw)
    hs hSt).1
  have good : i < (scanC (fsQAt sched6H P17H raw) (nChAt sched6H P17H) zeroDL L).1 := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hsc).1
  have answer : (scanC (fsQAt sched6H P17H raw) (nChAt sched6H P17H) zeroDL L).2.2.getD i default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans i good m hm, answer]

/-! ## The H(0) caps -/

theorem capLayoutH {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    wordAt layoutH (localOffAt layoutH (8 * (capWH i - 5)) / 8 + k) = capWH i - 5 + k := by
  rw [localOffAt_H, wordAt_H]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    norm_num [capWH, lv6] at hk ⊢ <;> split_ifs <;> omega

theorem capSlotH {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    (frontSlotsAt layoutH)[localOffAt layoutH (8 * (capWH i - 5)) / 8 + k]? =
      some (8 * (compactCapBaseH i - 5 + k), 8) := by
  have check := List.all_eq_true.mp capsKeptH i (List.mem_range.mpr hi)
  unfold capsKeptAt at check
  have hit := List.all_eq_true.mp check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have bound : localOffAt layoutH (8 * (capWH i - 5)) / 8 + k < (frontSlotsAt layoutH).length := by
    rw [frontSlotsH_length]
    have := (capGeometryH hi).2.2.2.2
    omega
  rw [List.getElem?_eq_getElem bound]
  apply congrArg some
  apply Prod.ext
  · rw [← List.getD_eq_getElem _ (0, 0) bound]
    exact hit.2
  · rw [← List.getD_eq_getElem _ (0, 0) bound]
    exact hit.1

/-- **The compact proof's cap words are the raw proof's** (`compactCapWords` at H(0)). -/
theorem compactCapWordsH (c : Digest) (p front raw : Proof) (L : Log) (hs : p.size = layoutH.packed)
    (expanded : expandFrontWL layoutH p = some front) {op : List ByteArray}
    (restored : RestoredAt layoutH front raw op) {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    (extractorInput c p L).toArray.getD (compactCapBaseH i + k) 0 =
      (extractorInput c raw L).toArray.getD (capWH i + k) 0 := by
  obtain ⟨r0, p0, rfit, pfit, span⟩ := capGeometryH hi
  let j := localOffAt layoutH (8 * (capWH i - 5)) / 8 + k
  have hj : j < 8431 := by unfold j; omega
  obtain ⟨slot, hit, hfield⟩ := expanded_readH hs expanded hj
  have fixed : slot = (8 * (compactCapBaseH i - 5 + k), 8) :=
    Option.some.inj (hit.symm.trans (capSlotH hi hk))
  subst slot
  have wordEq := rawFrontSliceH restored hj
  rw [show wordAt layoutH j = capWH i - 5 + k from capLayoutH hi hk, hfield] at wordEq
  have source : 8 * (compactCapBaseH i - 5 + k) + 8 ≤ p.size := by
    rw [hs]
    change _ ≤ 146776
    omega
  have target : 8 * (capWH i - 5 + k) + 8 ≤ raw.size := by
    rw [restoredAt_size rawOk_H restored]
    change _ ≤ 171048
    omega
  have es (q : Proof) {w : Nat} (hw : 8 * w + 8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5 + w) 0 =
        toWord (ofLE (q.extract (8 * w) (8 * w + 8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show compactCapBaseH i + k = 5 + (compactCapBaseH i - 5 + k) by omega,
    show capWH i + k = 5 + (capWH i - 5 + k) by omega, es _ source, es _ target, wordEq]
  simp [frontPiece, inflateWord]

/-- **The fallback proof's cap words are its raw prefix's** (`fallbackCapWords` at H(0)). -/
theorem fallbackCapWordsH (c : Digest) (p : Proof) (L : Log) (hs : p.size = layoutH.fallbackBytes)
    {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    (extractorInput c p L).toArray.getD (capWH i + k) 0 =
      (extractorInput c (p.extract 0 layoutH.rawBytes) L).toArray.getD (capWH i + k) 0 := by
  have ⟨r0, _, rfit, _, _⟩ := capGeometryH hi
  let w := capWH i - 5 + k
  have len : 8 * w + 8 ≤ layoutH.rawBytes := by
    change _ ≤ 171048
    unfold w
    omega
  have ht : (p.extract 0 layoutH.rawBytes).size = layoutH.rawBytes := by
    rw [ByteArray.size_extract, hs]
    decide
  have es (q : Proof) (hw : 8 * w + 8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5 + w) 0 =
        toWord (ofLE (q.extract (8 * w) (8 * w + 8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show capWH i + k = 5 + w by unfold w; omega, es p (by rw [hs]; exact len.trans (by decide)),
    es _ (ht.symm ▸ len), ByteArray.extract_extract]
  simp only [Nat.zero_add, Nat.min_eq_left len]

/-! ## The reads at cap words `capW` -/

/-- **One level's reads at the raw cap words `capW`** (`layeredRead_step` at `capW`). -/
theorem layeredRead_stepAt {c : Digest} {p raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup) (hp : p.size ≤ 281976) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (s0 before : St) (inv0 : Inv s0.M) (room : bX6 + L.length + L.length ≤ s0.M.size)
    (inv : Inv before.M) (size : before.M.size = s0.M.size)
    {i : Nat} (hi : i < 3) (capW : Nat → Nat) (rlo : 5 ≤ capW i)
    (rfit : 8 * (capW i - 5) + 32 * 2 ^ lv6 i ≤ raw.size) (capPos : Nat) (capPosFit : capPos + 4 * 2 ^ lv6 i < 2 ^ 62)
    (capWords : ∀ k < 4 * 2 ^ lv6 i, (extractorInput c p L).toArray.getD (capPos + k) 0 =
      (extractorInput c raw L).toArray.getD (capW i + k) 0)
    (idx : ∀ a < L.length, rd before.M (bX6 + a) =
      rd (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s0).M (bX6 + a)) :
    let final := semXIR (extractorInput c p L).toArray (read6IR i bX6 (posL p.size) capPos (wB6 i)) before
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK final.M (wB6 i + occ6 i * p + t) = (rows6 i L (capOf6 raw (8 * (capW i - 5)) (lv6 i)) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i + occ6 i * 2 ^ ht6 i ≤ y) → rd final.M y = rd before.M y) ∧
    (∀ a < L.length, rd final.M (bX6 + a) =
      rd (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s0).M (bX6 + a)) ∧
    Inv final.M ∧ final.M.size = s0.M.size := by
  have stats : regs ≤ wB6 i ∧ wB6 i + occ6 i * 2 ^ ht6 i ≤ bX6 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have values : ∀ e (he : e < (capOf6 raw (8 * (capW i - 5)) (lv6 i)).length), ∀ m < 4,
      (extractorInput c p L).toArray.getD (capPos + 4 * e + m) 0 =
        (packBytes (capOf6 raw (8 * (capW i - 5)) (lv6 i))[e].toList).getD m 0 := by
    intro e he m hm
    have eN : e < 2 ^ lv6 i := by simpa only [capOf6_length] using he
    rw [Nat.add_assoc, capWords (4 * e + m) (by omega), ← Nat.add_assoc]
    have tape := capOf6_tape c raw L (a := capW i - 5) (lv := lv6 i) rfit e he m hm
    rwa [show 5 + (capW i - 5) = capW i by omega] at tape
  obtain ⟨a, b, c', d⟩ := read6IR_sem (i := i) (bX := bX6) (pL := posL p.size)
    (by decide) (by decide) (by unfold posL; omega) c p L hlabels rfl hq ht s0 inv0 room before inv
    (by rw [size]; omega) idx (capOf6_length _ _ _) capPosFit values stats.1 stats.2
  exact ⟨a, b, fun j hj => (c' j hj).trans (idx j hj), d, by rw [size_sem, size]⟩

/-- **The three levels' reads at the raw cap words `capW`** (`layeredReads_sem` at `capW`, any chain length
`nCh < 2^11` and queries `T`, any dense front of `F ≤ denseWords` words): the reads fill the rows and keep the
chain's answers and the dense front. -/
theorem layeredReads_semAt {c : Digest} {π raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup) (hs : π.size ≤ 281976)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s₀ s₂ : St) (hM₀ : Inv s₀.M) (hsz : bX6 + L.length + L.length ≤ s₀.M.size)
    (hM₂ : Inv s₂.M) (hz₂ : s₂.M.size = s₀.M.size) (capW : Nat → Nat)
    (hW : ∀ i < 3, 5 ≤ capW i ∧ 8 * (capW i - 5) + 32 * 2 ^ lv6 i ≤ raw.size) (cap : Nat → Nat)
    (hcap : ∀ i < 3, cap i + 4 * 2 ^ lv6 i < 2 ^ 62)
    (hread : ∀ i < 3, ∀ k < 4 * 2 ^ lv6 i, (extractorInput c π L).toArray.getD (cap i + k) 0 =
      (extractorInput c raw L).toArray.getD (capW i + k) 0)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 (posL π.size)) s₀).M (bX6 + a))
    {nCh : Nat} (hn : nCh < 2 ^ 11) (T : ℕ → Digest → ByteArray)
    (cA : ∀ p < nCh, ∀ a, fmAns T zeroDL L p = some a → ∀ m < 4,
      rd s₂.M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {F : Nat} (hF : F ≤ denseWords) (v : Nat → Word)
    (hDense : ∀ j < F, rd s₂.M (denseBase + j) = v j) :
    let final := semXIR (extractorInput c π L).toArray (layeredReads (posL π.size) cap) s₂
    Inv final.M ∧
    (∀ i < 3, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK final.M (wB6 i + occ6 i * p + t) = (rows6 i L (capOf6 raw (8 * (capW i - 5)) (lv6 i)) p).getD t 0) ∧
    (∀ p < nCh, ∀ a, fmAns T zeroDL L p = some a → ∀ m < 4,
      rd final.M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < F, rd final.M (denseBase + j) = v j) := by
  simp only [layeredReads, semXIR_seq]
  obtain ⟨a0, f0, x0, m0, z0⟩ := layeredRead_stepAt hlabels hs hq ht s₀ s₂ hM₀ hsz hM₂ hz₂
    (i := 0) (by decide) capW (hW 0 (by decide)).1 (hW 0 (by decide)).2 (cap 0) (hcap 0 (by decide))
    (hread 0 (by decide)) hX₂
  generalize semXIR (extractorInput c π L).toArray (read6IR 0 bX6 (posL π.size) (cap 0) (wB6 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := layeredRead_stepAt hlabels hs hq ht s₀ t0 hM₀ hsz m0 z0
    (i := 1) (by decide) capW (hW 1 (by decide)).1 (hW 1 (by decide)).2 (cap 1) (hcap 1 (by decide))
    (hread 1 (by decide)) x0
  generalize semXIR (extractorInput c π L).toArray (read6IR 1 bX6 (posL π.size) (cap 1) (wB6 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := layeredRead_stepAt hlabels hs hq ht s₀ t1 hM₀ hsz m1 z1
    (i := 2) (by decide) capW (hW 2 (by decide)).1 (hW 2 (by decide)).2 (cap 2) (hcap 2 (by decide))
    (hread 2 (by decide)) x1
  generalize semXIR (extractorInput c π L).toArray (read6IR 2 bX6 (posL π.size) (cap 2) (wB6 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  have k1 : ∀ y, regs ≤ y → y < wB6 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wB6 2 → rd t2.M y = rd t1.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl hy')]
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_, ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wB6 i + occ6 i * p + t < wB6 k := by
      intro k hik hk
      have hpt : occ6 i * p + t < occ6 i * 2 ^ ht6 i := by
        calc occ6 i * p + t < occ6 i * p + occ6 i := by omega
          _ = occ6 i * (p + 1) := by ring
          _ ≤ occ6 i * 2 ^ ht6 i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp only [wB6, occ6, ht6] at hpt ⊢ <;> omega
    have hr : regs ≤ wB6 i + occ6 i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [wB6, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
  · have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm
  · intro j hj
    have hF' : F ≤ 9553 := hF
    have high : regs ≤ denseBase + j := by change 256 ≤ 33488896 + j; omega
    have low : denseBase + j < wB6 0 := by change 33488896 + j < 134217728; omega
    rw [k1 _ high (by simp only [wB6] at low ⊢; omega), f0 _ high (Or.inl low)]
    exact hDense j hj

/-! ## The front -/

attribute [local irreducible] semXIR

/-- **The H(0) front's semantics** (`front_sem` at H(0)): a restoration `R` that writes the raw proof's front words,
then the H(0) chain and the reads from cap words `cap` holding the raw proof's caps, make the front ready. -/
theorem front_semH (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hRaw : raw.size = layoutH.rawBytes) (hLow : 76424 ≤ p.size) (hHigh : p.size ≤ 281976)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M)
    (room : bX6 + L.length + L.length ≤ s.M.size)
    (R : XIR) (ok : FrontRecover R)
    (read : ∀ j < 8431, rd (semXIR (extractorInput c p L).toArray R
      (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s)).M (denseBase + j) =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0)
    (cap : Nat → Nat) (hcap : ∀ i < 3, cap i + 4 * 2 ^ lv6 i < 2 ^ 62)
    (capWord : ∀ i < 3, ∀ j < 4 * 2 ^ lv6 i, (extractorInput c p L).toArray.getD (cap i + j) 0 =
      (extractorInput c raw L).toArray.getD (capWH i + j) 0) :
    let after := semXIR (extractorInput c p L).toArray
      (layeredFrontWith (posL p.size) R (nChAt sched6H P17H) chainTableH cap) s
    Inv after.M ∧ FrontReadyH after.M raw L := by
  let I := (extractorInput c p L).toArray
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I R indexed
  let reset := semXIR I resetDense recovered
  let chain := ShortFrontAligned.denseChain (posL p.size) (nChAt sched6H P17H) chainTableH sd6
  let ready := semXIR I chain reset
  have idxInv : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have recInv : Inv recovered.M := inv_sem I ok.wf idxInv
  have resetInv : Inv reset.M := inv_sem I wf_reset recInv
  have readyInv : Inv ready.M := inv_sem I (ShortFrontAligned.wf_denseChain ..) resetInv
  have zi : indexed.M.size = s.M.size := size_sem ..
  have zr : recovered.M.size = s.M.size := (size_sem ..).trans zi
  have zz : reset.M.size = s.M.size := (size_sem ..).trans zr
  have zf : ready.M.size = s.M.size := (size_sem ..).trans zz
  have chainRoom : chEnd ≤ reset.M.size := by rw [zz]; exact (show chEnd ≤ bX6 by decide).trans (by omega)
  have data : ∀ j < 8431, rd reset.M (denseBase + j) =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0 := by
    intro j hj
    rw [show rd reset.M (denseBase + j) = rd recovered.M (denseBase + j) from
      resetHeap I recovered _ (by change 256 ≤ 33488896 + j; omega)]
    exact read j hj
  obtain ⟨answers, keeps⟩ := chain_recoveredH c p raw L reset hRaw
    (by change 76424 ≤ p.size; exact hLow) hq ht hSt resetInv (resetScratch I recovered recInv) chainRoom data
  have idxRoom : denseBase + denseWords ≤ indexed.M.size := by
    rw [zi]
    change 33488896 + 9553 ≤ s.M.size
    change 2147483648 + L.length + L.length ≤ s.M.size at room
    omega
  have same (j : Nat) (hj : regs ≤ j) (high : chEnd ≤ j) (outside : denseBase + denseWords ≤ j) :
      rd ready.M j = rd indexed.M j := by
    rw [keeps j hj (Or.inr high), resetHeap I recovered j hj]
    exact ok.keep I indexed idxInv idxRoom j hj outside
  have indexRead : ∀ j < L.length, rd ready.M (bX6 + j) = rd indexed.M (bX6 + j) := by
    intro j _
    apply same
    · change 256 ≤ 2147483648 + j; omega
    · change 16801792 ≤ 2147483648 + j; omega
    · change 33488896 + 9553 ≤ 2147483648 + j
      omega
  have wordRead : ∀ j < 8431, rd ready.M (denseBase + j) =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0 := by
    intro j hj
    rw [keeps _ (by change 256 ≤ 33488896 + j; omega) (Or.inr (by change 16801792 ≤ 33488896 + j; omega))]
    exact data j hj
  have hW : ∀ i < 3, 5 ≤ capWH i ∧ 8 * (capWH i - 5) + 32 * 2 ^ lv6 i ≤ raw.size := fun i hi => by
    obtain ⟨a, -, b, -, -⟩ := capGeometryH hi
    exact ⟨a, by rw [hRaw]; exact b⟩
  simp only [layeredFrontWith, semXIR_seq]
  obtain ⟨a, b, c', d⟩ := layeredReads_semAt hlabels hHigh hq ht s ready inv room readyInv zf capWH hW cap hcap
    capWord indexRead chainOKAt_H.nCh _ answers (F := 8431) (by decide) _ wordRead
  exact ⟨a, b, c', d⟩

/-- **The H(0) wire proof's sizes** (`RawOf.sizes` at H(0)). -/
theorem rawOfAtH_bounds {π raw : Proof} (h : RawOfAt layoutH π raw) : 76424 ≤ π.size ∧ π.size ≤ 276456 := by
  rcases rawOfAtH_sizes h with a | a <;> rw [a] <;> decide

theorem noOut_layeredFrontWith (pos : Nat) (R : XIR) (ok : FrontRecover R) (nCh : Nat) (tab : List Word)
    (cap : Nat → Nat) : hasOut (layeredFrontWith pos R nCh tab cap) = false := by
  simp only [layeredFrontWith, layeredReads, hasOut, ok.noOut, ShortFrontAligned.hasOut_denseChain, read6IR,
    hasOut_projectedReadIR]
  rfl

/-- **The H(0) front** (`frontOfRaw` at H(0)): on the raw proof of a wire proof at `layoutH`, the front its size
selects keeps the invariant and the output and leaves the front ready (`FrontReadyH`). -/
theorem frontOfRawH {p raw : Proof} (h : RawOfAt layoutH p raw) (c : Digest) (L : Log) (s : St)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M)
    (room : bX6+L.length+L.length ≤ s.M.size) (sel : rd s.M rIsSz ≠ 0 ↔ p.size = layoutH.packed) :
    let I := (extractorInput c p L).toArray
    let after := semXIR I (.ite rIsSz compactFrontH fallbackFrontH) s
    Inv after.M ∧ after.o = s.o ∧ FrontReadyH after.M raw L := by
  let I := (extractorInput c p L).toArray
  dsimp only
  have space : denseBase + denseWords ≤ s.M.size := by
    change 33488896 + 9553 ≤ s.M.size
    change 2147483648 + L.length + L.length ≤ s.M.size at room
    omega
  have low := (rawOfAtH_bounds h).1
  have high : p.size ≤ 281976 := (rawOfAtH_bounds h).2.trans (by decide)
  have hRaw := rawOfAtH_size h
  cases h with
  | compact size expanded restored =>
    rw [semXIR_ite, if_neg (sel.mpr size), compactFrontH, ← size]
    let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
    have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
    have space' : denseBase + denseWords ≤ indexed.M.size := by simpa only [indexed, size_sem] using space
    obtain ⟨a, b⟩ := front_semH c p _ L s hRaw low high hq ht hSt hlabels inv room
      recoverPackedH packed_frontH
      (fun j hj => recoveredPacked_rawH c p _ _ L indexed size expanded restored inv' space' hj)
      compactCapBaseH
      (fun i hi => by obtain ⟨-, h5, -, hf, -⟩ := capGeometryH hi; omega)
      (fun i hi j hj => compactCapWordsH c p _ _ L size expanded restored hi hj)
    exact ⟨a, sem_o _ _ _ (noOut_layeredFrontWith _ _ packed_frontH _ _ _), b⟩
  | fallback size =>
    have no : rd s.M rIsSz = 0 := by
      by_contra hk
      have bad := sel.mp hk
      rw [size] at bad
      exact absurd bad (by decide)
    rw [semXIR_ite, if_pos no, fallbackFrontH, ← size]
    let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
    have inv' : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
    have space' : denseBase + denseWords ≤ indexed.M.size := by simpa only [indexed, size_sem] using space
    obtain ⟨a, b⟩ := front_semH c p _ L s hRaw low high hq ht hSt hlabels inv room
      recoverFallbackH fallback_frontH
      (fun j hj => recoveredFallback_rawH c p L indexed size inv' space' hj)
      capWH (fun i hi => by obtain ⟨h5, -, hf, -, -⟩ := capGeometryH hi; omega)
      (fun i hi j hj => fallbackCapWordsH c p L size hi hj)
    exact ⟨a, sem_o _ _ _ (noOut_layeredFrontWith _ _ fallback_frontH _ _ _), b⟩

end Multiproof.SmallCaps
