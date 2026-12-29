-- New for every H(0) (Δ6 step 6): the H(0) front (`frontOfRawH`, ← `frontOfRaw`): the compact and fallback fronts
-- `compactFrontH`/`fallbackFrontH` restore the H(0) front words, replay the H(0) chain and read the H(0) caps, so
-- the front is ready (`FrontReadyH`) for the raw proof of a wire proof at `layoutH` (`RawOfAt layoutH`).
import SmallCapsFrontDataH
import SmallCapsInplace30Facts
import SmallCapsInput
import SmallCapsCertPfH
import SmallCapsRunPrelude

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
theorem regsOf_H : regsOf layoutH = ⟨41928, 70248, 70696, 41928, 90536, 95080, 42376, 113320, 113640, 46920⟩ :=
  rfl

/-- **The H(0) front word map**, written out. -/
theorem wordAt_H (j : Nat) : wordAt layoutH j =
    if j < 5241 then j else if j < 5297 then j + 3540 else if j < 5865 then j + 6020 else j + 8300 := by
  unfold wordAt
  rw [regsOf_H]
  rfl

/-- **The H(0) front offset map**, written out. -/
theorem localOffAt_H (off : Nat) : localOffAt layoutH off =
    if off < 41928 then off else if off < 70696 then off - 28320 else if off < 95080 then off - 48160
    else off - 66400 := by
  unfold localOffAt
  rw [regsOf_H]
  rfl

/-- The H(0) front words map into the raw proof. -/
theorem wordAtH_range (i : Nat) (hi : i < 5905) : wordAt layoutH i < 14205 := by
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

theorem frontPiece_sizeH (p : Proof) (vals : List Word) (hs : isCompactSizeH layoutH p.size) {f : Nat × Nat}
    (kind : (f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1 + 8 ≤ 39424) ∨ (f.2 = 0 ∧ f.1 < 914)) :
    (frontPiece p vals f).size = 8 := by
  have hmin : 76424 ≤ p.size := hs.1
  unfold frontPiece
  rcases kind with ⟨w, -, fit⟩ | ⟨w, -⟩
  · rw [if_neg (by omega)]
    exact inflateWord_length p f (by omega) (by omega)
  · rw [if_pos w]
    change (wordBytes _).toArray.size = 8
    simp [wordBytes_length]

theorem slot_kindH {j : Nat} {f : Nat × Nat} (slot : (frontSlotsAt layoutH)[j]? = some f) :
    j < 5905 ∧ ((f.2 = 8 ∧ f.1 % 8 = 0 ∧ f.1 + 8 ≤ 39424) ∨ (f.2 = 0 ∧ f.1 < 914)) := by
  have hj := (List.getElem?_eq_some_iff.mp slot).1
  rw [frontSlotsH_length] at hj
  exact ⟨hj, of_decide_eq_true (List.all_eq_true.mp frontSlotsH_kind _ (List.mem_of_getElem? slot))⟩

attribute [local irreducible] frontSlotsAt expandFrontWL

theorem expanded_readH {p front : Proof} (hs : isCompactSizeH layoutH p.size)
    (h : expandFrontWL layoutH p = some front) {j : Nat} (hj : j < 5905) :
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
    {j : Nat} (hj : j < 5905) :
    raw.extract (8 * wordAt layoutH j) (8 * wordAt layoutH j + 8) = front.extract (8 * j) (8 * j + 8) := by
  rw [wordAt_H]
  split_ifs with a b c
  · have hit := (restoredAt_region rawOk_H h (start := 0) (stop := 41928) (dest := 0)
      (off := 8 * j) (len := 8) (by decide) (by omega) (by omega)).1
    simpa using hit
  · have hit := (restoredAt_region rawOk_H h (start := 70248) (stop := 70696) (dest := 41928)
      (off := 8 * (j + 3540)) (len := 8) (by decide) (by omega) (by omega)).1
    rwa [show 41928 + 8 * (j + 3540) - 70248 = 8 * j by omega] at hit
  · have hit := (restoredAt_region rawOk_H h (start := 90536) (stop := 95080) (dest := 42376)
      (off := 8 * (j + 6020)) (len := 8) (by decide) (by omega) (by omega)).1
    rwa [show 42376 + 8 * (j + 6020) - 90536 = 8 * j by omega] at hit
  · have hit := (restoredAt_region rawOk_H h (start := 113320) (stop := 113640) (dest := 46920)
      (off := 8 * (j + 8300)) (len := 8) (by decide) (by omega) (by omega)).1
    rwa [show 46920 + 8 * (j + 8300) - 113320 = 8 * j by omega] at hit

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
  have hf : e.1.1 + 8 ≤ 39424 := by rcases kind with k | k <;> omega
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

theorem staticSlotsH_length : (staticSlotsAt layoutH).length ≤ 5905 := by
  have := (List.filter_sublist (p := fun x : (Nat × Nat) × Nat => x.1.2 == 8)
    (l := (frontSlotsAt layoutH).zipIdx)).length_le
  rw [List.length_zipIdx, frontSlotsH_length] at this
  exact this

namespace PackedHead
open ShortFrontAligned (recoverWord rDenseTmp)

/-- Convert an alias classification to the dense word read by the machine. -/
def corrected (tag : Word) (kind : Nat) (old : Word) : Word :=
  if tag < 2 then
    if kind = 0 then toWord 72057827802639443
    else if kind = 1 then tag
    else if kind = 2 then toWord 131072
    else if kind = 4 then 0
    else old
  else old

private theorem cmp_regs (I : Array Word) (s : St) (inv : Inv s.M) :
    let t := semXIR I (.blk [.const rDenseTmp 2, .op .ltu rDenseTmp rE rDenseTmp]) s
    rd t.M rE = rd s.M rE ∧ rd t.M rDenseTmp = if rd s.M rE < 2 then 1 else 0 := by
  have bound : 256 ≤ s.M.size := inv.1
  simp only [semXIR,runPrims_cons,runPrims_nil,Prim.run]
  simp (disch := first | decide | (simp only [size_set,rDenseTmp,rE]; omega)) only
    [rd_set_self,rd_set_ne,XOp.eval,and_self]

private theorem pre_regs (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I readTag s).M rE = restoredValue I 1 1 ∧
    rd (semXIR I readTag s).M rDenseTmp = if restoredValue I 1 1 < 2 then 1 else 0 := by
  have regs' := cmp_regs I (semXIR I (recoverWord 1 1 rE) s)
    (inv_sem I (ShortFrontAligned.recoverWord_wf 1 1 rE (by decide)) inv)
  dsimp only at regs'
  rw [ShortFrontAligned.recoverWord_reads I s 1 1 inv (by decide)] at regs'
  rw [readTag,semXIR_seq]
  exact regs'

private theorem pre_heap (I : Array Word) (s : St) (j : Nat) :
    rd (semXIR I readTag s).M (denseBase + j) = rd s.M (denseBase + j) := by
  apply hframeK I readTag s
  · exact ⟨ShortFrontAligned.recoverWord_lo .., by simp +decide [LoK]⟩
  · unfold denseBase regs; omega

private theorem head_read (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) (flag : Word) (j : Nat) :
    rd (semXIR I (writeHead flag) s).M (denseBase + j) =
      if j = 0 then toWord 72057827802639443 else if j = 1 then flag
      else if j = 2 then toWord 131072 else rd s.M (denseBase+j) := by
  have h := storesIR_sem I [toWord 72057827802639443,flag,toWord 131072] denseBase s inv
    (by decide) (le_trans (by change denseBase+3 ≤ denseBase+denseWords; decide) room)
    (by change denseBase+3 < 2^64; decide)
  by_cases hj : j < 3
  · rw [writeHead,h.1 j hj]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
  · rw [ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
      ite_eq_right (show j ≠ 2 by omega)]
    rw [writeHead]
    refine h.2.1 _ ?_ ?_ ?_ ?_
    · unfold cTmp denseBase; omega
    · unfold rAd4 denseBase; omega
    · unfold rKd denseBase; omega
    · right; simp only [List.length_cons,List.length_nil]; omega

private theorem clear_read (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) (j b n : Nat) (fits : b+n ≤ denseWords) :
    rd (semXIR I (clearRun b n) s).M (denseBase+j) =
      if b ≤ j ∧ j < b+n then 0 else rd s.M (denseBase+j) := by
  have top : denseBase + denseWords < 2^64 := by decide
  have h := storesIR_sem I (List.replicate n 0) (denseBase+b) s inv
    (by unfold regs denseBase; omega) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega)
  split
  · rename_i inside
    have valid : j-b < (List.replicate n (0 : Word)).length := by rw [List.length_replicate]; omega
    have v := h.1 (j-b) valid
    rw [show denseBase+b+(j-b) = denseBase+j by omega, List.getD_eq_getElem _ _ valid,
      List.getElem_replicate] at v
    exact v
  · rw [clearRun]
    refine h.2.1 _ ?_ ?_ ?_ ?_
    · unfold cTmp denseBase; omega
    · unfold rAd4 denseBase; omega
    · unfold rKd denseBase; omega
    · rw [List.length_replicate]; omega

private theorem clearAll_read (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) (j : Nat) :
    rd (semXIR I clearAll s).M (denseBase+j) =
      if aliases j then 0 else rd s.M (denseBase+j) := by
  let a := semXIR I (clearRun 136 42) s
  let b := semXIR I (clearRun 325 6) a
  let c := semXIR I (clearRun 332 6) b
  have va : Inv a.M := inv_sem I (wf_storesIR ..) inv
  have vb : Inv b.M := inv_sem I (wf_storesIR ..) va
  have vc : Inv c.M := inv_sem I (wf_storesIR ..) vb
  have ra : denseBase + denseWords ≤ a.M.size := by simpa only [a,size_sem] using room
  have rb : denseBase + denseWords ≤ b.M.size := by simpa only [b,size_sem] using ra
  have rc : denseBase + denseWords ≤ c.M.size := by simpa only [c,size_sem] using rb
  rw [clearAll,semXIR_seq,semXIR_seq,semXIR_seq]
  change rd (semXIR I (clearRun 339 6) c).M _ = _
  rw [clear_read I c vc rc j 339 6 (by decide)]
  dsimp only [c]
  rw [clear_read I b vb rb j 332 6 (by decide)]
  dsimp only [b]
  rw [clear_read I a va ra j 325 6 (by decide)]
  dsimp only [a]
  rw [clear_read I s inv room j 136 42 (by decide)]
  unfold aliases
  split_ifs <;> first | rfl | omega

private theorem denseValue (tag old : Word) (j : Nat) (go : tag < 2) :
    (if aliases j then (0 : Word) else
      if j = 0 then toWord 72057827802639443 else if j = 1 then tag else
      if j = 2 then toWord 131072 else old) = corrected tag (denseRole j) old := by
  rw [corrected,ite_eq_left go]
  by_cases ha : aliases j
  · have far : 2 < j := by unfold aliases at ha; omega
    simp [ha,denseRole,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]
  · by_cases h0 : j = 0
    · subst j; simp [ha,denseRole]
    by_cases h1 : j = 1
    · subst j; simp [ha,denseRole]
    by_cases h2 : j = 2
    · subst j; simp [ha,denseRole]
    simp [ha,denseRole,h0,h1,h2]

theorem patch_read (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) (j : Nat) :
    rd (semXIR I patch s).M (denseBase+j) =
      corrected (restoredValue I 1 1) (denseRole j) (rd s.M (denseBase+j)) := by
  let a := semXIR I readTag s
  have va : Inv a.M := inv_sem I pre_wf inv
  have ra : denseBase + denseWords ≤ a.M.size := by simpa only [a,size_sem] using room
  obtain ⟨tag,gate⟩ := pre_regs I s inv
  rw [patch,semXIR_seq,semXIR_ite,gate]
  by_cases go : restoredValue I 1 1 < 2
  · rw [ite_eq_left go, ite_eq_right (show (1 : Word) ≠ 0 by decide),
      semXIR_seq, semXIR_ite, tag]
    have choose : (if restoredValue I 1 1 = 0 then semXIR I (writeHead 0) a else semXIR I (writeHead 1) a) =
        semXIR I (writeHead (restoredValue I 1 1)) a := by
      generalize restoredValue I 1 1 = z at go ⊢
      have hz : z = 0 ∨ z = 1 := by
        rw [BitVec.lt_def] at go
        change z.toNat < 2 at go
        rw [← BitVec.toNat_inj,← BitVec.toNat_inj]
        change z.toNat = 0 ∨ z.toNat = 1
        omega
      rcases hz with rfl | rfl <;> rfl
    rw [choose]
    have hw : WF (writeHead (restoredValue I 1 1)) := wf_storesIR ..
    rw [clearAll_read I _ (inv_sem _ hw va) (by simpa only [size_sem] using ra),
      head_read I a va ra]
    have frame : rd a.M (denseBase+j) = rd s.M (denseBase+j) := pre_heap I s j
    rw [frame]
    exact denseValue _ _ j go
  · have skip (x : St) : semXIR I (.blk []) x = x := rfl
    rw [ite_eq_right go, ite_eq_left rfl, skip,corrected,ite_eq_right go]
    exact pre_heap I s j

theorem patch_keep (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) (i : Nat) (high : denseBase+denseWords ≤ i) :
    rd (semXIR I patch s).M i = rd s.M i := by
  have same : denseRole (i-denseBase) = 3 := by
    change 33488896 + 9553 ≤ i at high
    unfold denseRole aliases denseBase
    split_ifs <;> first | rfl | omega
  have h := patch_read I s inv room (i-denseBase)
  rw [show denseBase + (i-denseBase) = i by omega, same] at h
  simpa [corrected] using h

end PackedHead

/-- **The H(0) compact restoration meets the shared front proofs' needs** (`packed_front` at H(0)). -/
theorem packed_front_baseH : FrontRecover (recoverPackedAt layoutH) where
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
    have run : semXIR I (recoverPackedAt layoutH) s =
        semXIR I (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) mid := by
      unfold recoverPackedAt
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

theorem packed_frontH : FrontRecover recoverPackedH where
  wf := ⟨packed_front_baseH.wf, PackedHead.patch_wf⟩
  noLoop := ⟨packed_front_baseH.noLoop, PackedHead.patch_noLoop⟩
  noOut := by
    change (hasOut (recoverPackedAt layoutH) || hasOut PackedHead.patch) = false
    rw [packed_front_baseH.noOut,PackedHead.patch_out]
    rfl
  cost := fun t => by
    have a : cost (recoverList (staticSlotsAt layoutH)) t ≤ 41 * (staticSlotsAt layoutH).length + 1 :=
      ShortFrontAligned.prefix_fold_cost _ t
    have b := NonceCode.decodeFront_cost (streamBaseAt layoutH) t (codedSlotsAt layoutH)
    have l := staticSlotsH_length
    rw [codedSlotsH_length] at b
    change cost (recoverList (staticSlotsAt layoutH)) t +
      cost (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) t + 1 +
      cost PackedHead.patch t + 1 ≤ _
    rw [PackedHead.patch_cost]
    omega
  keep := fun I s inv room i heap high => by
    rw [recoverPackedH,semXIR_seq,
      PackedHead.patch_keep I _ (inv_sem I packed_front_baseH.wf inv) (by simpa only [size_sem] using room) i high]
    exact packed_front_baseH.keep I s inv room i heap high

theorem packed_slotH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : (frontSlotsAt layoutH)[j]? = some f) :
    rd (semXIR I recoverPackedH s).M (denseBase + j) =
      PackedHead.corrected (restoredValue I 1 1) (PackedHead.slotRole f)
        (rd (semXIR I (recoverPackedAt layoutH) s).M (denseBase+j)) := by
  rw [recoverPackedH,semXIR_seq,
    PackedHead.patch_read I _ (inv_sem I packed_front_baseH.wf inv) (by simpa only [size_sem] using room),
    PackedHead.role_of_slot slot]

theorem fallbackSlotsH_fits (size : Nat) (h : denseBase + denseWords ≤ size) :
    ∀ e ∈ fallbackSlotsAt layoutH, SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ : j < 5905 := List.mem_range.mp hj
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
      have : j < 5905 := List.mem_range.mp h
      dsimp only
      omega)
    fallbackSlotsH_fits

/-- A stored word of the H(0) front, restored (`packedStatic` at H(0)). -/
theorem packedStaticBaseH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j : Nat} {f : Nat × Nat}
    (slot : (frontSlotsAt layoutH)[j]? = some f) (w : f.2 = 8) :
    rd (semXIR I (recoverPackedAt layoutH) s).M (denseBase + j) = restoredValue I f.1 f.2 := by
  let mid := semXIR I (recoverList (staticSlotsAt layoutH)) s
  have inv' : Inv mid.M := afterStatic_invAt layoutH I s inv
  have room' : denseBase + denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
  have run : semXIR I (recoverPackedAt layoutH) s =
      semXIR I (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) mid := by
    unfold recoverPackedAt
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
theorem packedCodedBaseH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j i : Nat}
    (slot : (frontSlotsAt layoutH)[j]? = some (i, 0)) :
    rd (semXIR I (recoverPackedAt layoutH) s).M (denseBase + j) =
      (NonceCode.decodeAll (fun t => I.getD t 0) (streamBaseAt layoutH) (codedSpecsAt layoutH) 0).getD i 0 := by
  let mid := semXIR I (recoverList (staticSlotsAt layoutH)) s
  have inv' : Inv mid.M := afterStatic_invAt layoutH I s inv
  have room' : denseBase + denseWords ≤ mid.M.size := by simpa only [mid, size_sem] using room
  have run : semXIR I (recoverPackedAt layoutH) s =
      semXIR I (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) mid := by
    unfold recoverPackedAt
    rw [semXIR_seq]
  obtain ⟨hj, kind⟩ := slot_kindH slot
  have hi : i < 914 := by rcases kind with k | k <;> simp at k; omega
  have idx := List.all_eq_true.mp codedSlotsH_index ((i, 0), j) (List.mem_zipIdx_iff_getElem?.mpr slot)
  have len : i < (codedSlotsAt layoutH).length := by rw [codedSlotsH_length]; exact hi
  rw [List.getD_eq_getElem _ _ (by simpa using len), List.getElem_map] at idx
  have idx' : (codedSlotsAt layoutH)[i].2 = j := by simpa using idx
  have hit := (NonceCode.decodeFront_sem I (streamBaseAt layoutH) (codedSlotsAt layoutH) mid inv'
    (codedSlotsH_fits _ room') (codedSlotsAt_unique layoutH)).1 i len
  rw [idx', codedSlotsH_specs] at hit
  rw [run, hit]

theorem fallbackSlotH (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) {j : Nat} (hj : j < 5905) :
    rd (semXIR I recoverFallbackH s).M (denseBase + j) = I.getD (5 + wordAt layoutH j) 0 := by
  have included : ((8 * wordAt layoutH j, 8), j) ∈ fallbackSlotsAt layoutH :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (by change j < 5905; exact hj), rfl⟩
  rw [show recoverFallbackH = recoverList (fallbackSlotsAt layoutH) from rfl,
    ShortFrontAligned.recoverList_hit I (fallbackSlotsAt layoutH) s inv
      (fallbackSlotsH_fits _ room) (fallbackSlotsAt_unique layoutH) _ included]
  simpa [restoredValue] using ShortFrontAligned.mask_word_eight (I.getD (5 + wordAt layoutH j) 0)

/-! ## The restored front words are the raw proof's -/

/-- The extractor's tape words over the H(0) stream are the verifier's (`tape_stream` at H(0)). -/
theorem tape_streamH (c : Digest) (p : Proof) (L : Log) (hs : isCompactSizeH layoutH p.size) :
    ∀ x < 1025, (extractorInput c p L).toArray.getD (streamBaseAt layoutH + x) 0 =
      tapeWord p (streamBaseAt layoutH + x) := by
  intro x hx
  have hmin : 76424 ≤ p.size := hs.1
  have idx : 4928 + x < (p.size + 7) / 8 := by omega
  rw [show streamBaseAt layoutH + x = 5 + (4928 + x) from by change 5 + 39424 / 8 + x = _; omega,
    ShortFrontAligned.physical_word_bits c p L _ idx]
  unfold tapeWord
  rw [show 5 + (4928 + x) - 5 = 4928 + x by omega, get_bytes p _ (by omega)]

theorem coded_values_tapeH (c : Digest) (p : Proof) (L : Log) (hs : isCompactSizeH layoutH p.size) :
    NonceCode.decodeAll (fun t => (extractorInput c p L).toArray.getD t 0) (streamBaseAt layoutH)
      (codedSpecsAt layoutH) 0 = codedValuesAt layoutH p :=
  NonceCode.decodeAll_congr _ _ _ (by decide) (tape_streamH c p L hs) _ 0

namespace PackedHead
open Inplace30

theorem restore_size (p : Proof) (hs : isCompactSizeH layoutH p.size) :
    isCompactSizeH layoutH (restoreHead p).size := by
  rw [restoreHead_size p (le_trans (by decide) hs.1)]
  exact hs

theorem flag_read_of_size (c : Digest) (p : Proof) (L : Log) (hs : 17 ≤ p.size) :
    restoredValue (extractorInput c p L).toArray 1 1 = tag p := by
  rw [restored_slot_bitsG c p L 1 1 hs (by decide),inflateWord_bits]
  simp [tag, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem flag_read (c : Digest) (p : Proof) (L : Log) (hs : isCompactSizeH layoutH p.size) :
    restoredValue (extractorInput c p L).toArray 1 1 = tag p :=
  flag_read_of_size c p L (le_trans (by decide) hs.1)

private theorem corrected_read (p : Proof) (hs : isCompactSizeH layoutH p.size)
    (off : Nat) (ha : off % 8 = 0) :
    corrected (tag p) (slotRole (off,8)) (readWord p off) = readWord (restoreHead p) off := by
  rw [restoreHead_word p (le_trans (by decide) hs.1) off ha]
  by_cases h0 : off = 0
  · subst off; rfl
  by_cases h1 : off = 8
  · subst off; rfl
  by_cases h2 : off = 16
  · subst off; rfl
  by_cases h3 : off = 1064
  · subst off; rfl
  simp only [slotRole,↓reduceIte,h0,h1,h2,h3]
  rfl

theorem packed_static (c : Digest) (p : Proof) (L : Log) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWords ≤ s.M.size) (hs : isCompactSizeH layoutH p.size)
    {j : Nat} {f : Nat × Nat} (slot : (frontSlotsAt layoutH)[j]? = some f)
    (w : f.2 = 8) (ha : f.1 % 8 = 0) (fit : f.1 + 8 ≤ 39424) :
    rd (semXIR (extractorInput c p L).toArray recoverPackedH s).M (denseBase+j) =
      toWord (ofLE (frontPiece (restoreHead p) (codedValuesAt layoutH (restoreHead p)) f).data.toList) := by
  have hmin : 76424 ≤ p.size := hs.1
  rw [packed_slotH _ s inv room slot, packedStaticBaseH _ s inv room slot w,flag_read c p L hs,
      restored_slot_bitsG c p L _ _ (by omega) (by omega)]
  obtain ⟨off,width⟩ := f
  dsimp only at w ha
  subst width
  simpa [frontPiece,inflateWord,readWord] using corrected_read p hs off ha

private theorem tapeWord_eq (p : Proof) (hs : isCompactSizeH layoutH p.size)
    (x : Nat) (hx : x < 1025) :
    tapeWord p (streamBaseAt layoutH + x) = tapeWord (restoreHead p) (streamBaseAt layoutH + x) := by
  let off := 8 * (streamBaseAt layoutH + x - 5)
  have hmin : 76424 ≤ p.size := hs.1
  have base : streamBaseAt layoutH = 4933 := rfl
  have far : 1072 ≤ off := by unfold off; omega
  have fit : off + 8 ≤ p.size := by unfold off; omega
  have same := restoreHead_extract p (by omega) (a := off) (b := off+8) (Or.inr far)
  have fit' : off + 8 ≤ (restoreHead p).size := by rw [restoreHead_size p (by omega)]; exact fit
  change toWord (ofLE ((List.range 8).map fun i => p.get! (off+i))) =
    toWord (ofLE ((List.range 8).map fun i => (restoreHead p).get! (off+i)))
  apply congrArg toWord
  apply congrArg ofLE
  rw [get_bytes p off fit,get_bytes (restoreHead p) off fit']
  simpa only [ShortFrontAligned.eight,ByteArray.data_extract,Array.toList_extract,
    List.extract_eq_take_drop,Nat.add_sub_cancel_left] using
    congrArg (fun a : ByteArray => a.data.toList) same.symm

theorem coded_same (p : Proof) (hs : isCompactSizeH layoutH p.size) :
    codedValuesAt layoutH p = codedValuesAt layoutH (restoreHead p) :=
  NonceCode.decodeAll_congr _ _ _ (by decide) (tapeWord_eq p hs) _ 0

theorem cap_source_far {i : Nat} (hi : i < 3) :
    (24 ≤ 8 * (compactCapBaseH i - 5) ∧
      8 * (compactCapBaseH i - 5) + 32 * 2 ^ lv6 i ≤ 1064) ∨
    1072 ≤ 8 * (compactCapBaseH i - 5) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

end PackedHead

/-- **The restored H(0) compact front is the raw proof's front** (`recoveredPacked_raw` at H(0)). -/
theorem recoveredPacked_rawH (c : Digest) (p front raw : Proof) (L : Log) (s : St)
    (hs : isCompactSizeH layoutH p.size) (expanded : expandFrontWL layoutH (Inplace30.restoreHead p) = some front) {op : List ByteArray}
    (restored : RestoredAt layoutH front raw op) (inv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 5905) :
    rd (semXIR (extractorInput c p L).toArray recoverPackedH s).M (denseBase + j) =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0 := by
  obtain ⟨f, entry, word⟩ := expanded_readH (PackedHead.restore_size p hs) expanded hj
  obtain ⟨-, kind⟩ := slot_kindH entry
  have bound := wordAtH_range j hj
  have target : 8 * wordAt layoutH j + 8 ≤ raw.size := by
    rw [restoredAt_size rawOk_H restored]
    change _ ≤ 113640
    omega
  rw [alignedWord raw target, rawFrontSliceH restored hj, word]
  rcases kind with ⟨w, ha, fit⟩ | ⟨w, small⟩
  · exact PackedHead.packed_static c p L s inv room hs entry w ha fit
  · obtain ⟨i, z⟩ := f
    simp only at w
    subst w
    rw [packed_slotH _ s inv room entry,packedCodedBaseH _ s inv room entry,
      coded_values_tapeH c p L hs, PackedHead.coded_same p hs]
    simp only [PackedHead.slotRole,PackedHead.corrected,show (0:Nat) ≠ 8 by decide,↓reduceIte,
      show (3:Nat) ≠ 0 by decide,show (3:Nat) ≠ 1 by decide,show (3:Nat) ≠ 2 by decide,
      show (3:Nat) ≠ 4 by decide,ite_self]
    unfold frontPiece
    rw [if_pos rfl]
    exact (word_roundtrip _).symm

/-- **The restored H(0) fallback front is the raw proof's front** (`recoveredFallback_raw` at H(0)). -/
theorem recoveredFallback_rawH (c : Digest) (p : Proof) (L : Log) (s : St)
    (hs : p.size = layoutH.fallbackBytes) (inv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size)
    {j : Nat} (hj : j < 5905) :
    rd (semXIR (extractorInput c p L).toArray recoverFallbackH s).M (denseBase + j) =
      (packBytes (p.extract 0 layoutH.rawBytes).data.toList).getD (wordAt layoutH j) 0 := by
  have hi := wordAtH_range j hj
  have hp : p.size = 196904 := hs
  have hRaw : (p.extract 0 layoutH.rawBytes).size = 113640 := by
    rw [ByteArray.size_extract, hp]
    rfl
  rw [fallbackSlotH _ s inv room hj, getD_toArray, tape_getD_proof c p L (by omega),
    ← List.getD_eq_getElem _ 0, alignedWord p (by omega), alignedWord (p.extract 0 layoutH.rawBytes)]
  · rw [ByteArray.extract_extract]
    simp only [Nat.zero_add]
    rw [Nat.min_eq_left]
    change _ ≤ 113640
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
    (compactMsgH p).1 ≤ 47240 := by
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
    have fb : layoutH.frontBytes = 47240 := rfl
    rw [fb] at lt
    omega

/-- **The H(0) compact chain's table realises the H(0) chain's targets** (`table_matches` at H(0)) on a tape whose
first front words are the raw proof's front. -/
theorem table_matchesH (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = layoutH.rawBytes)
    (read : ∀ j < 5905, (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0)
    (enough : 47240 ≤ p.size) :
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
      have fb : layoutH.frontBytes / 8 = 5905 := rfl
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
    (dense : ∀ j < 5905, rd s.M (denseBase + j) = (packBytes raw.data.toList).getD (wordAt layoutH j) 0) :
    let I := (extractorInput c p L).toArray
    let final := semXIR I (ShortFrontAligned.denseChain (posL p.size) (nChAt sched6H P17H) chainTableH sd6) s
    (∀ i < nChAt sched6H P17H, ∀ a,
      fmAns (fsQAt sched6H P17H raw) zeroDL L i = some a → ∀ m < 4,
      rd final.M (ansB + 4 * i + m) = (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd final.M y = rd s.M y) := by
  dsimp only
  let v := virtualOf p s
  have sz : v.size = p.size := virtualOf_size s enough
  have read : ∀ j < 5905, (packBytes v.data.toList).getD j 0 =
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
theorem compactCapWordsH (c : Digest) (p front raw : Proof) (L : Log) (hs : isCompactSizeH layoutH p.size)
    (expanded : expandFrontWL layoutH (Inplace30.restoreHead p) = some front) {op : List ByteArray}
    (restored : RestoredAt layoutH front raw op) {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    (extractorInput c p L).toArray.getD (compactCapBaseH i + k) 0 =
      (extractorInput c raw L).toArray.getD (capWH i + k) 0 := by
  have hmin : 76424 ≤ p.size := hs.1
  obtain ⟨r0, p0, rfit, pfit, span⟩ := capGeometryH hi
  let j := localOffAt layoutH (8 * (capWH i - 5)) / 8 + k
  have hj : j < 5905 := by unfold j; omega
  obtain ⟨slot, hit, hfield⟩ := expanded_readH (PackedHead.restore_size p hs) expanded hj
  have fixed : slot = (8 * (compactCapBaseH i - 5 + k), 8) :=
    Option.some.inj (hit.symm.trans (capSlotH hi hk))
  subst slot
  have wordEq := rawFrontSliceH restored hj
  rw [show wordAt layoutH j = capWH i - 5 + k from capLayoutH hi hk, hfield] at wordEq
  have source : 8 * (compactCapBaseH i - 5 + k) + 8 ≤ p.size := by
    omega
  have target : 8 * (capWH i - 5 + k) + 8 ≤ raw.size := by
    rw [restoredAt_size rawOk_H restored]
    change _ ≤ 113640
    omega
  have es (q : Proof) {w : Nat} (hw : 8 * w + 8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5 + w) 0 =
        toWord (ofLE (q.extract (8 * w) (8 * w + 8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show compactCapBaseH i + k = 5 + (compactCapBaseH i - 5 + k) by omega,
    show capWH i + k = 5 + (capWH i - 5 + k) by omega, es _ source, es _ target, wordEq]
  have far := PackedHead.cap_source_far hi
  have hp := Inplace30.restoreHead_extract p (by omega)
    (a := 8 * (compactCapBaseH i - 5 + k)) (b := 8 * (compactCapBaseH i - 5 + k) + 8) (by omega)
  simp [frontPiece, inflateWord, hp]

/-- **The fallback proof's cap words are its raw prefix's** (`fallbackCapWords` at H(0)). -/
theorem fallbackCapWordsH (c : Digest) (p : Proof) (L : Log) (hs : p.size = layoutH.fallbackBytes)
    {i k : Nat} (hi : i < 3) (hk : k < 4 * 2 ^ lv6 i) :
    (extractorInput c p L).toArray.getD (capWH i + k) 0 =
      (extractorInput c (p.extract 0 layoutH.rawBytes) L).toArray.getD (capWH i + k) 0 := by
  have ⟨r0, _, rfit, _, _⟩ := capGeometryH hi
  let w := capWH i - 5 + k
  have len : 8 * w + 8 ≤ layoutH.rawBytes := by
    change _ ≤ 113640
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
    (hlabels : (L.map logicalAnswer).Nodup) (hp : p.size ≤ 202424) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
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
    (hlabels : (L.map logicalAnswer).Nodup) (hs : π.size ≤ 202424)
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
    have low : denseBase + j < wB6 0 := by change 33488896 + j < 2147483648; omega
    rw [k1 _ high (by simp only [wB6] at low ⊢; omega), f0 _ high (Or.inl low)]
    exact hDense j hj

/-! ## The front -/

attribute [local irreducible] semXIR

/-- **The H(0) front's semantics** (`front_sem` at H(0)): a restoration `R` that writes the raw proof's front words,
then the H(0) chain and the reads from cap words `cap` holding the raw proof's caps, make the front ready. -/
theorem front_semH (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hRaw : raw.size = layoutH.rawBytes) (hLow : 76424 ≤ p.size) (hHigh : p.size ≤ 202424)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M)
    (room : bX6 + L.length + L.length ≤ s.M.size)
    (R : XIR) (ok : FrontRecover R)
    (read : ∀ j < 5905, rd (semXIR (extractorInput c p L).toArray R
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
  have data : ∀ j < 5905, rd reset.M (denseBase + j) =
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
    change 34359738368 + L.length + L.length ≤ s.M.size at room
    omega
  have same (j : Nat) (hj : regs ≤ j) (high : chEnd ≤ j) (outside : denseBase + denseWords ≤ j) :
      rd ready.M j = rd indexed.M j := by
    rw [keeps j hj (Or.inr high), resetHeap I recovered j hj]
    exact ok.keep I indexed idxInv idxRoom j hj outside
  have indexRead : ∀ j < L.length, rd ready.M (bX6 + j) = rd indexed.M (bX6 + j) := by
    intro j _
    apply same
    · change 256 ≤ 34359738368 + j; omega
    · change 16801792 ≤ 34359738368 + j; omega
    · change 33488896 + 9553 ≤ 34359738368 + j
      omega
  have wordRead : ∀ j < 5905, rd ready.M (denseBase + j) =
      (packBytes raw.data.toList).getD (wordAt layoutH j) 0 := by
    intro j hj
    rw [keeps _ (by change 256 ≤ 33488896 + j; omega) (Or.inr (by change 16801792 ≤ 33488896 + j; omega))]
    exact data j hj
  have hW : ∀ i < 3, 5 ≤ capWH i ∧ 8 * (capWH i - 5) + 32 * 2 ^ lv6 i ≤ raw.size := fun i hi => by
    obtain ⟨a, -, b, -, -⟩ := capGeometryH hi
    exact ⟨a, by rw [hRaw]; exact b⟩
  simp only [layeredFrontWith, semXIR_seq]
  obtain ⟨a, b, c', d⟩ := layeredReads_semAt hlabels hHigh hq ht s ready inv room readyInv zf capWH hW cap hcap
    capWord indexRead chainOKAt_H.nCh _ answers (F := 5905) (by decide) _ wordRead
  exact ⟨a, b, c', d⟩

/-- **The H(0) wire proof's sizes** (`RawOf.sizes` at H(0)). -/
theorem rawOfAtH_bounds {π raw : Proof} (h : RawOfAt layoutH π raw) : 76424 ≤ π.size ∧ π.size ≤ 196904 := by
  rcases rawOfAtH_sizes h with ⟨h1, h2⟩ | a
  · exact ⟨h1, h2.trans (by decide)⟩
  · rw [a]; decide

theorem wf_layeredFrontWith (pos : Nat) (R : XIR) (ok : FrontRecover R) (nCh : Nat) (tab : List Word)
    (cap : Nat → Nat) : WF (layeredFrontWith pos R nCh tab cap) :=
  ⟨wf_idxIR4 .., ok.wf, wf_reset, ShortFrontAligned.wf_denseChain .., wf_layeredReads pos cap⟩

theorem noOut_layeredFrontWith (pos : Nat) (R : XIR) (ok : FrontRecover R) (nCh : Nat) (tab : List Word)
    (cap : Nat → Nat) : hasOut (layeredFrontWith pos R nCh tab cap) = false := by
  simp only [layeredFrontWith, layeredReads, hasOut, ok.noOut, ShortFrontAligned.hasOut_denseChain, read6IR,
    hasOut_projectedReadIR]
  rfl

theorem wf_compactFrontHAt (pL : Nat) : WF (compactFrontHAt pL) :=
  wf_layeredFrontWith pL recoverPackedH packed_frontH (nChAt sched6H P17H) chainTableH compactCapBaseH

theorem wf_compactFrontH : WF compactFrontH :=
  (subst_compactFrontH (posL layoutH.packed)).wf_iff.mpr (wf_compactFrontHAt (posL layoutH.packed))

theorem noOut_compactFrontH : hasOut compactFrontH = false :=
  ((subst_compactFrontH (posL layoutH.packed)).hasOut_eq).trans
    (noOut_layeredFrontWith (posL layoutH.packed) recoverPackedH packed_frontH
      (nChAt sched6H P17H) chainTableH compactCapBaseH)

theorem outs_compactFrontH_zero (t : Nat) : outs compactFrontH t = 0 :=
  noOut_outs _ t noOut_compactFrontH

theorem semXIR_compactFrontH_eq (I : Array Word) (s : St) (pL : Nat) (inv : Inv s.M)
    (h0 : rd s.M rPosL = toWord pL) (h1 : rd s.M rPosL1 = toWord (pL + 1)) :
    semXIR I compactFrontH s = semXIR I (compactFrontHAt pL) s :=
  ((subst_compactFrontH pL).sem_bounds (by decide : rPosL < regs) (by decide : rPosL1 < regs) I 0
    (wf_compactFrontHAt pL) (not_writes_compactFrontHAt pL rPosL (Or.inl rfl))
    (not_writes_compactFrontHAt pL rPosL1 (Or.inr rfl)) s inv h0 h1).1

theorem boundsOk_compactFrontH_iff (I : Array Word) (t : Nat) (s : St) (pL : Nat) (inv : Inv s.M)
    (h0 : rd s.M rPosL = toWord pL) (h1 : rd s.M rPosL1 = toWord (pL + 1)) :
    BoundsOk I t compactFrontH s ↔ BoundsOk I t (compactFrontHAt pL) s :=
  ((subst_compactFrontH pL).sem_bounds (by decide : rPosL < regs) (by decide : rPosL1 < regs) I t
    (wf_compactFrontHAt pL) (not_writes_compactFrontHAt pL rPosL (Or.inl rfl))
    (not_writes_compactFrontHAt pL rPosL1 (Or.inr rfl)) s inv h0 h1).2

/-- **The H(0) front** (`frontOfRaw` at H(0)): on the raw proof of a wire proof at `layoutH`, the front its size
selects keeps the invariant and the output and leaves the front ready (`FrontReadyH`). -/
theorem frontOfRawH {p raw : Proof} (h : RawOfAt layoutH p raw) (c : Digest) (L : Log) (s : St)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M)
    (room : bX6+L.length+L.length ≤ s.M.size)
    (sel : rd s.M rIsSz ≠ 0 ↔ isCompactSizeH layoutH p.size)
    (hpos : isCompactSizeH layoutH p.size → rd s.M rPosL = toWord (posL p.size) ∧
      rd s.M rPosL1 = toWord (posL p.size + 1)) :
    let I := (extractorInput c p L).toArray
    let after := semXIR I (.ite rIsSz compactFrontH fallbackFrontH) s
    Inv after.M ∧ after.o = s.o ∧ FrontReadyH after.M raw L := by
  let I := (extractorInput c p L).toArray
  dsimp only
  have space : denseBase + denseWords ≤ s.M.size := by
    change 33488896 + 9553 ≤ s.M.size
    change 34359738368 + L.length + L.length ≤ s.M.size at room
    omega
  have low := (rawOfAtH_bounds h).1
  have high : p.size ≤ 202424 := (rawOfAtH_bounds h).2.trans (by decide)
  have hRaw := rawOfAtH_size h
  cases h with
  | compact size expanded restored =>
    rw [semXIR_ite, if_neg (sel.mpr size),
      semXIR_compactFrontH_eq I s (posL p.size) inv (hpos size).1 (hpos size).2, compactFrontHAt]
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

/-! ## Range dispatch for unpadded H(0) compact proofs (`[minPackedH, layoutH.packed] ∪ {layoutH.fallbackBytes}`) -/

section DispatchRangeH
open Lvm.T

theorem parsed_lengthAtH (pz : Nat) (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (parseIR pz) s).M rLen = I.getD 4 0 := by
  have size := inv.1
  simp only [regs] at size
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
  rw [rd_set_self (by omega : 64 < s.M.size)]
  rfl

theorem wf_checkSizeRangeH : WF (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) := by
  simp +decide [checkSizeRangeAt, wCntPs, WF, Prim.dst, rK, rCnt, rT, rPos, rB0, rIsSz, rPosL, rPosL1]

def isCompactWordH (w : Word) : Word :=
  if ((if w < toWord minPackedH then (1 : Word) else 0) |||
      (if toWord layoutH.packed < w then (1 : Word) else 0)) = 0 then 1 else 0

private def checkRangePsH : List Prim :=
  [.const rK (toWord minPackedH), .op .ltu rT rLen rK,
   .const rK (toWord layoutH.packed), .op .ltu rK rK rLen,
   .op .or rT rT rK, .const rK 0, .op .eq rIsSz rT rK,
   .const rK (toWord layoutH.fallbackBytes), .op .eq rK rLen rK,
   .op .or rB0 rIsSz rK]

private def checkAddPsH : List Prim :=
  [.op .add rPosL rPos rCnt, .op .add rPosL1 rPosL cOne]

private theorem checkRangePsH_sem (M : Mem) (hs : regs ≤ M.size) :
    (runPrims checkRangePsH M).size = M.size ∧
    rd (runPrims checkRangePsH M) 0 = rd M 0 ∧
    rd (runPrims checkRangePsH M) rLen = rd M rLen ∧
    rd (runPrims checkRangePsH M) rIsSz = isCompactWordH (rd M rLen) ∧
    rd (runPrims checkRangePsH M) rB0 =
      isCompactWordH (rd M rLen) ||| (if rd M rLen = toWord layoutH.fallbackBytes then 1 else 0) := by
  simp only [regs] at hs
  simp only [checkRangePsH, runPrims, List.foldl, Prim.run, rLen, rK, rT, rB0, rIsSz]
  refine ⟨by simp only [size_set], ?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
       BitVec.ofNat_eq_ofNat, XOp.eval, isCompactWordH]; try rfl)

private theorem checkWCntPsH_sem (M : Mem) (hs : regs ≤ M.size) :
    (runPrims wCntPs M).size = M.size ∧
    rd (runPrims wCntPs M) 0 = rd M 0 ∧
    rd (runPrims wCntPs M) rIsSz = rd M rIsSz ∧
    rd (runPrims wCntPs M) rB0 = rd M rB0 ∧
    rd (runPrims wCntPs M) rCnt = ceil8 (rd M rLen) ∧
    rd (runPrims wCntPs M) rPos = 5 := by
  simp only [regs] at hs
  simp only [wCntPs, runPrims, List.foldl, Prim.run, rLen, rK, rCnt, rT, rPos, rB0, rIsSz]
  refine ⟨by simp only [size_set], ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
       BitVec.ofNat_eq_ofNat, XOp.eval, ceil8]; try rfl)

private theorem checkAddPsH_sem (M : Mem) (hs : regs ≤ M.size) (h1 : rd M 0 = 1) :
    rd (runPrims checkAddPsH M) rIsSz = rd M rIsSz ∧
    rd (runPrims checkAddPsH M) rB0 = rd M rB0 ∧
    rd (runPrims checkAddPsH M) rPosL = rd M rPos + rd M rCnt ∧
    rd (runPrims checkAddPsH M) rPosL1 = (rd M rPos + rd M rCnt) + 1 := by
  simp only [regs] at hs
  simp only [checkAddPsH, runPrims, List.foldl, Prim.run, cOne, rCnt, rPos, rB0, rIsSz, rPosL, rPosL1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp (disch := first | decide | (clear * - M hs; omega) | (simp only [size_set]; (clear * - M hs; omega))) only
      [rd_set_self, rd_set_ne, XOp.eval, h1]; try rfl)

private theorem checkSizeRangeH_split (I : Array Word) (s : St) :
    (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).M =
      runPrims checkAddPsH (runPrims wCntPs (runPrims checkRangePsH s.M)) ∧
    (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).o = s.o := by
  simp only [checkSizeRangeAt, checkRangePsH, checkAddPsH, semXIR, runPrims, List.foldl_append, and_self]

section CheckSizeSemH
attribute [local irreducible] runPrims

theorem checkSizeRangeH_sem (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).M rIsSz = isCompactWordH (rd s.M rLen) ∧
    rd (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).M rB0 =
      isCompactWordH (rd s.M rLen) ||| (if rd s.M rLen = toWord layoutH.fallbackBytes then 1 else 0) ∧
    rd (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).M rPosL = (5 : Word) + ceil8 (rd s.M rLen) ∧
    rd (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).M rPosL1 = ((5 : Word) + ceil8 (rd s.M rLen)) + 1 ∧
    (semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) s).o = s.o := by
  have h1 : rd s.M 0 = 1 := inv.2 0 (by decide)
  have ⟨hsplit, ho⟩ := checkSizeRangeH_split I s
  have ⟨hsz1, h01, hlen1, his1, hb01⟩ := checkRangePsH_sem s.M inv.1
  have hs1 : regs ≤ (runPrims checkRangePsH s.M).size := by rw [hsz1]; exact inv.1
  have ⟨hsz2, h02, his2, hb02, hcnt2, hpos2⟩ := checkWCntPsH_sem (runPrims checkRangePsH s.M) hs1
  have hs2 : regs ≤ (runPrims wCntPs (runPrims checkRangePsH s.M)).size := by rw [hsz2]; exact hs1
  have ⟨his3, hb03, hpl0, hpl1⟩ :=
    checkAddPsH_sem (runPrims wCntPs (runPrims checkRangePsH s.M)) hs2 (h02.trans (h01.trans h1))
  rw [hsplit, ho, his3, hb03, hpl0, hpl1, his2, hb02, hpos2, hcnt2, hlen1, his1, hb01]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CheckSizeSemH

private theorem isCompactWordH_val {n : Nat} (hn : n < 2^64) :
    isCompactWordH (toWord n) = if isCompactSizeH layoutH n then 1 else 0 := by
  have hlo : (toWord n < toWord minPackedH) ↔ n < minPackedH := by
    rw [BitVec.lt_def, toNat_toWord hn, toNat_toWord (by decide : minPackedH < 2^64)]
  have hhi : (toWord layoutH.packed < toWord n) ↔ layoutH.packed < n := by
    rw [BitVec.lt_def, toNat_toWord (by decide : layoutH.packed < 2^64), toNat_toWord hn]
  unfold isCompactWordH
  by_cases a : n < minPackedH <;> by_cases b : layoutH.packed < n
  · have hc : ¬ isCompactSizeH layoutH n := fun ⟨h1, _⟩ => by omega
    rw [if_pos (hlo.mpr a), if_pos (hhi.mpr b), if_neg hc]; decide
  · have hc : ¬ isCompactSizeH layoutH n := fun ⟨h1, _⟩ => by omega
    rw [if_pos (hlo.mpr a), if_neg (mt hhi.mp b), if_neg hc]; decide
  · have hc : ¬ isCompactSizeH layoutH n := fun ⟨_, h2⟩ => by omega
    rw [if_neg (mt hlo.mp a), if_pos (hhi.mpr b), if_neg hc]; decide
  · have hc : isCompactSizeH layoutH n := ⟨by omega, by omega⟩
    rw [if_neg (mt hlo.mp a), if_neg (mt hhi.mp b), if_pos hc]; decide

private theorem posL_words_of_compactH {n : Nat} (hc : isCompactSizeH layoutH n) :
    (5 : Word) + ceil8 (toWord n) = toWord (posL n) ∧
    ((5 : Word) + ceil8 (toWord n)) + 1 = toWord (posL n + 1) := by
  have hmax : n ≤ 96928 := hc.2
  have hn64 : n < 2^64 := by omega
  have hc8 : (ceil8 (toWord n)).toNat = (n + 7) / 8 := toNat_ceil8 hn64
  have hp0 : (5 : Word) + ceil8 (toWord n) = toWord (posL n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (5 : Word).toNat = 5 from rfl, hc8,
      toNat_toWord (by unfold posL; omega)]
    unfold posL
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hp0, ?_⟩
  rw [hp0]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_toWord (by unfold posL; omega),
    show (1 : Word).toNat = 1 from rfl, toNat_toWord (by unfold posL; omega)]
  unfold posL
  exact Nat.mod_eq_of_lt (by omega)

theorem dispatchSizesRangeH (c : Digest) (π : Proof) (L : Log) (s : St) (inv : Inv s.M) (size : π.size < 2^64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR layoutH.packed) s
    let u := semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) t
    (rd u.M rIsSz ≠ 0 ↔ isCompactSizeH layoutH π.size) ∧
    (rd u.M rB0 ≠ 0 ↔ isCompactSizeH layoutH π.size ∨ π.size = layoutH.fallbackBytes) ∧
    (isCompactSizeH layoutH π.size → rd u.M rPosL = toWord (posL π.size) ∧
      rd u.M rPosL1 = toWord (posL π.size + 1)) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  let t := semXIR I (parseIR layoutH.packed) s
  have hw : WF (parseIR layoutH.packed) :=
    (wf_extIRWith (pz := layoutH.packed) (dec := .blk []) (by simp [WF])).1
  have invt : Inv t.M := inv_sem I hw inv
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have fall : toWord π.size = toWord layoutH.fallbackBytes ↔ π.size = layoutH.fallbackBytes := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : layoutH.fallbackBytes < 2^64)] using z
    · intro h; rw [h]
  have ⟨szFlag, b0Flag, p0Eq, p1Eq, _⟩ := checkSizeRangeH_sem I t invt
  rw [szFlag, b0Flag, p0Eq, p1Eq, parsed_lengthAtH _ I s inv, length, isCompactWordH_val size]
  refine ⟨?_, ?_, fun hc => posL_words_of_compactH hc⟩
  · by_cases a : isCompactSizeH layoutH π.size <;> simp [a]
  · by_cases a : isCompactSizeH layoutH π.size <;> by_cases b : π.size = layoutH.fallbackBytes
    · simp [if_pos (fall.mpr b), a, b] <;> decide
    · simp [if_neg (fun h => b (fall.mp h)), a, b]
    · simp [if_pos (fall.mpr b), a, b] <;> decide
    · simp [if_neg (fun h => b (fall.mp h)), a, b]

end DispatchRangeH

end Multiproof.SmallCaps
