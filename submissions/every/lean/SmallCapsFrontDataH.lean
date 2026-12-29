-- New for every H(0) (Δ6 step 6): the front's data at a layout (`frontSlotsAt` … `compactCapBaseAt`; the leader's
-- data are their instances at `layoutP17`, controls in `Lvm6ControlsRCH`), the H(0) fronts `compactFrontH` and
-- `fallbackFrontH`, the chain's static facts at a schedule map (`ChainOKAt`, ← `ChainOK6`) and the kernel facts of
-- the H(0) data (schedule facts through the memo `sched6H_P17H_eq`).
import SmallCapsIRH

/-!
# The H(0) front's data

* **Templates at a layout `y`**: `frontSlotsAt` (the word slots `buildSlots y.segs`), `staticSlotsAt`,
  `codedSpecsAt`, `codedSlotsAt`, `streamBaseAt`, `recoverPackedAt` (← `recoverPacked`), `fallbackSlotsAt`,
  `recoverFallbackAt` (← `recoverFallback`, over `wordAt y`), the chain table `compactMsgAt`, `chainEntryAt`,
  `chainTableAt` (← `compactMsg`, `chainEntry`, `chainTable`, at a schedule map) and `compactCapBaseAt`.
* **H(0)**: `recoverPackedH`, `recoverFallbackH`, `compactMsgH`, `chainEntryH`, `chainTableH`, `compactCapBaseH`,
  `compactFrontH`, `fallbackFrontH`.
* **Chain facts at a schedule map**: `ChainOKAt`, `msgAt_ok`, `msgAt_cap`, `fsQAt_data`, `stateIn_fsQAt`
  (copies of `Lvm6XChain`'s, which read `sched6`), `chainOKAt_H`, `msgsKept_H`, `nChAt_H`.
* **Kernel facts of the H(0) front**: `frontSlotsH_length`, `frontSlotsH_kind`, `codedSlotsH_*`, `capsKeptH`,
  `capGeometryH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList)

/-! ## The front's data at a layout -/

/-- **The front's word slots at the layout `y`** (`frontSlots` at `y`): `(o, 8)` the stored word at packed byte `o`,
`(i, 0)` the `i`-th coded field. -/
def frontSlotsAt (y : Layout) : List (Nat × Nat) := buildSlots y.segs 0 0

/-- The stored words of the front at `y`, with their front word index (`staticSlots` at `y`). -/
def staticSlotsAt (y : Layout) : List ((Nat × Nat) × Nat) := (frontSlotsAt y).zipIdx.filter fun x => x.1.2 == 8

/-- The codes of the coded fields at `y`, in stream order (`codedSpecs` at `y`). -/
def codedSpecsAt (y : Layout) : List NonceCode.Spec :=
  y.runs.flatMap fun (n, a, b, c) => List.replicate n ⟨a, b, c⟩

/-- The coded fields at `y`, in stream order: code and front word index (`codedSlots` at `y`). -/
def codedSlotsAt (y : Layout) : List (NonceCode.Spec × Nat) :=
  ((frontSlotsAt y).zipIdx.filter fun x => x.1.2 == 0).map fun x => ((codedSpecsAt y).getD x.1.1 ⟨0, 0, 0⟩, x.2)

/-- The tape word of the coded stream's first word at `y` (`streamBase` at `y`). -/
def streamBaseAt (y : Layout) : Nat := 5 + y.streamByte / 8

/-- **The compact front's restoration at `y`** (`recoverPacked` at `y`): restore the stored words, then decode the
coded fields. -/
def recoverPackedAt (y : Layout) : XIR :=
  .seq (recoverList (staticSlotsAt y)) (NonceCode.decodeFront (streamBaseAt y) (codedSlotsAt y))

/-- The fallback front's slots at `y` (`fallbackSlots` at `y`): front word `i` is raw word `wordAt y i`. -/
def fallbackSlotsAt (y : Layout) : List ((Nat × Nat) × Nat) :=
  (List.range (y.frontBytes / 8)).map fun i => ((8 * wordAt y i, 8), i)

/-- **The fallback front's restoration at `y`** (`recoverFallback` at `y`). -/
def recoverFallbackAt (y : Layout) : XIR := recoverList (fallbackSlotsAt y)

/-- **The compact chain's message of position `p`** at `y` and the schedule map `schedOf` at `sh` (`compactMsg`
at them): the message's front offset (`localOffAt y`) and length. -/
def compactMsgAt (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) (p : Nat) : Nat × Nat :=
  let m := msgAt schedOf sh p
  (if m.2 = 0 then 0 else localOffAt y m.1, m.2)

/-- One entry of the compact chain's table (`chainEntry` at `y`, `schedOf`, `sh`): the query length and the tape
word of the message in the front. -/
def chainEntryAt (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32 + (compactMsgAt y schedOf sh p).2), toWord (5 + (compactMsgAt y schedOf sh p).1 / 8), 0, 0]

/-- **The compact chain's table** at `y`, `schedOf`, `sh` (`chainTable` at them): entries `0 … nChAt`. -/
def chainTableAt (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) : List Word :=
  (List.range (nChAt schedOf sh + 1)).flatMap (chainEntryAt y schedOf sh)

/-- **The compact proof's cap words** at `y` (`compactCapBase` at `y`, the raw cap words `capW`): the packed word
the front slot of level `i`'s first cap word copies. -/
def compactCapBaseAt (y : Layout) (capW : Nat → Nat) (i : Nat) : Nat :=
  let j := localOffAt y (8 * (capW i - 5)) / 8
  5 + ((frontSlotsAt y).getD j (0, 0)).1 / 8

/-! ## The H(0) fronts -/

/-! ## Restoration of the four reused physical words

The first three dense words hold the magic, node flag and step count. The
four runs below are all 60 dense words sourced from byte 1064. The guards
and ranges are checked independently of the output and the transcript. -/

namespace PackedHead
open ShortFrontAligned (denseBase denseWords recoverWord restoredValue rDenseTmp)

def readTag : XIR :=
  .seq (recoverWord 1 1 rE)
    (.blk [.const rDenseTmp 2, .op .ltu rDenseTmp rE rDenseTmp])

def writeHead (flag : Word) : XIR :=
  storesIR denseBase [toWord 72057827802639443, flag, toWord 131072]

def clearRun (j n : Nat) : XIR :=
  storesIR (denseBase + j) (List.replicate n 0)

def clearAll : XIR :=
  .seq (clearRun 136 42) (.seq (clearRun 325 6) (.seq (clearRun 332 6) (clearRun 339 6)))

def patch : XIR :=
  .seq readTag (.ite rDenseTmp (.seq (.ite rE (writeHead 1) (writeHead 0)) clearAll) (.blk []))

theorem patch_size : sizeIR patch = 699 := by
  simp only [patch, writeHead, clearAll, clearRun, sizeIR, size_storesIR, List.length_replicate]
  rfl

theorem patch_cost (t : Nat) : cost patch t = 604 := by
  simp only [patch, writeHead, clearAll, clearRun, cost, cost_storesIR, List.length_replicate]
  rfl

theorem patch_out : hasOut patch = false := by
  simp only [patch, writeHead, clearAll, clearRun, hasOut, hasOut_storesIR]
  rfl

theorem pre_wf : WF readTag := by
  refine ⟨ShortFrontAligned.recoverWord_wf _ _ _ (by decide), ?_⟩
  simp +decide [WF]

theorem clearAll_wf : WF clearAll := by
  exact ⟨wf_storesIR .., wf_storesIR .., wf_storesIR .., wf_storesIR ..⟩

theorem patch_wf : WF patch :=
  ⟨pre_wf, ⟨⟨⟨wf_storesIR .., wf_storesIR ..⟩, clearAll_wf⟩,
    by simp [WF]⟩⟩

theorem patch_noLoop : NoLoopT patch := by
  simp only [patch, writeHead, clearAll, clearRun, NoLoopT, noLoopT_storesIR]
  repeat' constructor

end PackedHead

/-- Decode the complete stored and coded front, then repair only the reused slots. -/
def recoverPackedH : XIR := .seq (recoverPackedAt layoutH) PackedHead.patch

theorem recoverPackedH_size_delta :
    sizeIR recoverPackedH = sizeIR (recoverPackedAt layoutH) + 700 := by
  change sizeIR (recoverPackedAt layoutH) + sizeIR PackedHead.patch + 1 = _
  rw [PackedHead.patch_size,Nat.add_assoc]

theorem recoverPackedH_cost_delta (t : Nat) :
    cost recoverPackedH t = cost (recoverPackedAt layoutH) t + 605 := by
  change cost (recoverPackedAt layoutH) t + cost PackedHead.patch t + 1 = _
  rw [PackedHead.patch_cost,Nat.add_assoc]

/-- **The H(0) fallback restoration** (`recoverFallbackAt layoutH`). -/
def recoverFallbackH : XIR := recoverFallbackAt layoutH

/-- **The H(0) compact chain's messages** (`compactMsgAt` at the H(0) layout, schedule map and shape). -/
def compactMsgH : Nat → Nat × Nat := compactMsgAt layoutH sched6H P17H

/-- **The H(0) compact chain's table entries** (`chainEntryAt` at H(0)). -/
def chainEntryH : Nat → List Word := chainEntryAt layoutH sched6H P17H

/-- **The H(0) compact chain's table** (`chainTableAt` at H(0)). -/
def chainTableH : List Word := chainTableAt layoutH sched6H P17H

/-- **The H(0) compact proof's cap words** (`compactCapBaseAt layoutH capWH`). -/
def compactCapBaseH : Nat → Nat := compactCapBaseAt layoutH capWH

/-- **The H(0) compact front** at concrete `pL`, and its register-indirect form (`compactFrontH`). -/
def compactFrontHAt (pL : Nat) : XIR :=
  layeredFrontWith pL recoverPackedH (nChAt sched6H P17H) chainTableH compactCapBaseH

def compactFrontH : XIR :=
  layeredFrontWithReg recoverPackedH (nChAt sched6H P17H) chainTableH compactCapBaseH

theorem subst_compactFrontH (pL : Nat) : SubstPosL pL compactFrontH (compactFrontHAt pL) :=
  subst_layeredFrontWith pL recoverPackedH (nChAt sched6H P17H) chainTableH compactCapBaseH

private theorem writesB_recoverListH (i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ xs : List ((Nat × Nat) × Nat), writesB (recoverList xs) i = false
  | [] => by rcases hi with rfl | rfl <;> rfl
  | x :: xs => by
    have hslot : writesB (ShortFrontAligned.recoverSlot x.2 x.1) i = false := by
      unfold ShortFrontAligned.recoverSlot ShortFrontAligned.recoverWord ShortFrontAligned.joinedWord
      dsimp only
      rcases hi with rfl | rfl <;> (split <;> split <;> rfl)
    change (writesB (ShortFrontAligned.recoverSlot x.2 x.1) i || writesB (recoverList xs) i) = false
    rw [hslot, writesB_recoverListH i hi xs]; rfl

private theorem writesB_decodeListH (base i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ xs : List (NonceCode.Spec × Nat), writesB (NonceCode.decodeList base xs) i = false
  | [] => by rcases hi with rfl | rfl <;> rfl
  | x :: xs => by
    have hslot : writesB (NonceCode.decodeSlot base x.1 x.2) i = false := by
      rcases hi with rfl | rfl <;> rfl
    change (writesB (NonceCode.decodeSlot base x.1 x.2) i || writesB (NonceCode.decodeList base xs) i) = false
    rw [hslot, writesB_decodeListH base i hi xs]; rfl

private theorem writesB_storesIRH (i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ (b : Nat) (ws : List Word), writesB (storesIR b ws) i = false
  | _, [] => by rcases hi with rfl | rfl <;> rfl
  | b, _ :: ws => by
    change (writesB (.seq (.blk [.const rAd4 (toWord b), .const rKd _]) (.store rAd4 rKd)) i ||
      writesB (storesIR (b + 1) ws) i) = false
    rw [show writesB (.seq (.blk [.const rAd4 (toWord b), .const rKd _]) (.store rAd4 rKd)) i = false by
      rcases hi with rfl | rfl <;> rfl, writesB_storesIRH i hi (b + 1) ws]; rfl

theorem not_writes_compactChainHAt (pL i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ¬ Writes (ShortFrontAligned.denseChain pL (nChAt sched6H P17H) chainTableH sd6) i := by
  apply not_writes_of_writesB
  have hs := writesB_storesIRH i hi chB chainTableH
  rcases hi with rfl | rfl
  · change (writesB (ShortFrontAligned.denseCnt pL) rPosL ||
      (writesB (storesIR chB chainTableH) rPosL ||
        (writesB sd6 rPosL || writesB (.blk (startPs pL)) rPosL)) ||
      writesB (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (ShortFrontAligned.denseWord (nChAt sched6H P17H))) rPosL) = false
    rw [hs]; rfl
  · change (writesB (ShortFrontAligned.denseCnt pL) rPosL1 ||
      (writesB (storesIR chB chainTableH) rPosL1 ||
        (writesB sd6 rPosL1 || writesB (.blk (startPs pL)) rPosL1)) ||
      writesB (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (ShortFrontAligned.denseWord (nChAt sched6H P17H))) rPosL1) = false
    rw [hs]; rfl

theorem not_writes_compactFrontHAt (pL i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ¬ Writes (compactFrontHAt pL) i := by
  have hr : writesB recoverPackedH i = false := by
    change (writesB (recoverPackedAt layoutH) i || writesB PackedHead.patch i) = false
    have hp : writesB PackedHead.patch i = false := by
      rcases hi with rfl | rfl <;> rfl
    rw [hp, Bool.or_false]
    have h1 := writesB_recoverListH i hi (staticSlotsAt layoutH)
    have h2 := writesB_decodeListH (streamBaseAt layoutH) i hi (codedSlotsAt layoutH)
    rcases hi with rfl | rfl
    · change (writesB (recoverList (staticSlotsAt layoutH)) rPosL ||
        (writesB (.blk [.const NonceCode.rP 0]) rPosL ||
          writesB (NonceCode.decodeList (streamBaseAt layoutH) (codedSlotsAt layoutH)) rPosL)) = false
      rw [h1, h2]; rfl
    · change (writesB (recoverList (staticSlotsAt layoutH)) rPosL1 ||
        (writesB (.blk [.const NonceCode.rP 0]) rPosL1 ||
          writesB (NonceCode.decodeList (streamBaseAt layoutH) (codedSlotsAt layoutH)) rPosL1)) = false
      rw [h1, h2]; rfl
  have hc := not_writes_compactChainHAt pL i hi
  have hi_idx : ¬ Writes (idxIR4 bX6 pL) i :=
    not_writes_of_writesB (by rcases hi with rfl | rfl <;> rfl)
  have hi_rst : ¬ Writes resetDense i :=
    not_writes_of_writesB (by rcases hi with rfl | rfl <;> rfl)
  have hi_rds : ¬ Writes (layeredReads pL compactCapBaseH) i :=
    not_writes_of_writesB (by rcases hi with rfl | rfl <;> rfl)
  simp only [compactFrontHAt, layeredFrontWith, Writes, not_or]
  exact ⟨hi_idx, not_writes_of_writesB hr, hi_rst, hc, hi_rds⟩

/-- **The H(0) fallback front** (`fallbackFront` at H(0)): as `compactFrontH`, at the fallback size, restoring the
front from the raw proof the fallback carries and reading the caps at the raw cap words `capWH`. -/
def fallbackFrontH : XIR :=
  layeredFrontWith (posL layoutH.fallbackBytes) recoverFallbackH (nChAt sched6H P17H) chainTableH capWH

/-! ## The chain's static facts at a schedule map -/

/-- A chain message is lane-aligned, inside a raw proof of `pz` bytes, and its query within `queryCap`
(`msgOk6` at the raw size `pz`). -/
def msgOkAt (pz : ℕ) (m : ℕ × ℕ) : Bool :=
  m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pz && 32 + m.2 ≤ queryCap

/-- **The chain's static facts** at the schedule map `schedOf`, the shape `sh` and the raw size `pz`
(`ChainOK6` at them). -/
structure ChainOKAt (schedOf : Shape → List V.Item) (sh : Shape) (pz : ℕ) : Prop where
  msgs : (msgsAt schedOf sh).all (msgOkAt pz) = true
  nCh : nChAt schedOf sh < 2 ^ 11
  pz : pz < 2 ^ 32

section Chain

variable {schedOf : Shape → List V.Item} {sh : Shape} {pz : ℕ}

theorem msgAt_ok (hok : ChainOKAt schedOf sh pz) {p : ℕ} (hp0 : 0 < p) (hpN : p < nChAt schedOf sh) :
    (msgAt schedOf sh p).1 % 8 = 0 ∧ (msgAt schedOf sh p).2 % 8 = 0 ∧ (msgAt schedOf sh p).1 +
      (msgAt schedOf sh p).2 ≤ pz ∧ 32 + (msgAt schedOf sh p).2 ≤ queryCap := by
  have hl : p - 1 < (msgsAt schedOf sh).length := by simp only [nChAt] at hpN; omega
  have h := List.all_eq_true.mp hok.msgs _ (List.getElem_mem hl)
  rw [msgAt, List.getD_eq_getElem _ _ hl]
  simp only [msgOkAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgAt_cap (hok : ChainOKAt schedOf sh pz) (p : ℕ) : 32 + (msgAt schedOf sh p).2 ≤ queryCap := by
  rw [msgAt]
  by_cases h : p - 1 < (msgsAt schedOf sh).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.msgs _ (List.getElem_mem h)
    simp only [msgOkAt, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQAt_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQAt schedOf sh π p d).data.toList =
      d.toList ++ (π.extract (msgAt schedOf sh p).1 ((msgAt schedOf sh p).1 + (msgAt schedOf sh p).2)).data.toList := by
  rw [fsQAt, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

/-- Every query after `q₀` carries its state (`stateIn_fsQ6` at `schedOf`). -/
theorem stateIn_fsQAt (hok : ChainOKAt schedOf sh pz) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQAt schedOf sh π p d) = some d := by
  have hc := msgAt_cap hok p
  have hd := fsQAt_data (schedOf := schedOf) (sh := sh) (π := π) p hp0 d
  have hz : (fsQAt schedOf sh π p d).size =
      32 + (π.extract (msgAt schedOf sh p).1 ((msgAt schedOf sh p).1 + (msgAt schedOf sh p).2)).size := by
    rw [fsQAt, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgAt schedOf sh p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQAt schedOf sh π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

end Chain

/-! ## The H(0) chain's facts (through the memo) -/

/-- **The H(0) chain's static facts** at the H(0) raw size. -/
theorem chainOKAt_H : ChainOKAt sched6H P17H layoutH.rawBytes := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsAt; rw [sched6H_P17H_eq]; decide +kernel
  · unfold nChAt msgsAt; rw [sched6H_P17H_eq]; decide +kernel

/-- The H(0) chain has `1000` positions. -/
theorem nChAt_H : nChAt sched6H P17H = 1057 := by
  unfold nChAt msgsAt; rw [sched6H_P17H_eq]; decide +kernel

/-- **Every H(0) chain message is readable from the H(0) front** (`msgs_kept` at H(0)). -/
theorem msgsKept_H : (msgsAt sched6H P17H).all (fun m => decide (allowedAt layoutH m)) = true := by
  unfold msgsAt; rw [sched6H_P17H_eq]; decide +kernel

/-! ## The H(0) front's kernel facts -/

/-- The H(0) front has `5905` word slots (`layoutH.frontBytes / 8`). -/
theorem frontSlotsH_length : (frontSlotsAt layoutH).length = 5905 := by decide +kernel

/-- Every H(0) front slot is a stored aligned word before the stream, or one of the `914` coded fields. -/
theorem frontSlotsH_kind : (frontSlotsAt layoutH).all (fun w =>
    decide ((w.2 = 8 ∧ w.1 % 8 = 0 ∧ w.1 + 8 ≤ 39424) ∨ (w.2 = 0 ∧ w.1 < 914))) = true := by
  decide +kernel

/-- The H(0) coded slots carry the H(0) codes, in order. -/
theorem codedSlotsH_specs : (codedSlotsAt layoutH).map Prod.fst = codedSpecsAt layoutH := by decide +kernel

/-- The `i`-th H(0) coded field is the front word that names it. -/
theorem codedSlotsH_index : (frontSlotsAt layoutH).zipIdx.all
    (fun x => x.1.2 != 0 || ((codedSlotsAt layoutH).map Prod.snd).getD x.1.1 5905 == x.2) = true := by
  decide +kernel

/-- There are `914` H(0) coded fields. -/
theorem codedSlotsH_length : (codedSlotsAt layoutH).length = 914 := by decide +kernel

namespace PackedHead

def aliases (j : Nat) : Prop :=
  (136 ≤ j ∧ j < 178) ∨ (325 ≤ j ∧ j < 331) ∨
    (332 ≤ j ∧ j < 338) ∨ (339 ≤ j ∧ j < 345)

instance (j : Nat) : Decidable (aliases j) := by unfold aliases; infer_instance

/-- A compact designation for each rewritten word. 3 denotes an unmodified slot. -/
def denseRole (j : Nat) : Nat :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if aliases j then 4 else 3

def slotRole (f : Nat × Nat) : Nat :=
  if f.2 = 8 then
    if f.1 = 0 then 0 else if f.1 = 8 then 1 else if f.1 = 16 then 2 else if f.1 = 1064 then 4 else 3
  else 3

set_option maxHeartbeats 2400000 in
theorem roles_ok : (frontSlotsAt layoutH).zipIdx.all
    (fun x => denseRole x.2 == slotRole x.1) = true := by decide +kernel

theorem role_of_slot {j : Nat} {f : Nat × Nat} (slot : (frontSlotsAt layoutH)[j]? = some f) :
    denseRole j = slotRole f := by
  have mem : (f,j) ∈ (frontSlotsAt layoutH).zipIdx := List.mem_zipIdx_iff_getElem?.mpr slot
  exact beq_iff_eq.mp (List.all_eq_true.mp roles_ok _ mem)

end PackedHead

/-- **Level `i`'s cap is stored at the compact cap words** at `y`, `capW` (`capsKept` at them): its front slots are
`4·2^lv6 i` consecutive stored words from `compactCapBaseAt y capW i`. -/
def capsKeptAt (y : Layout) (capW : Nat → Nat) (i : Nat) : Bool :=
  let j := localOffAt y (8 * (capW i - 5)) / 8
  (List.range (4 * 2 ^ lv6 i)).all fun k =>
    let f := (frontSlotsAt y).getD (j + k) (0, 0)
    f.2 == 8 && f.1 == 8 * (compactCapBaseAt y capW i - 5 + k)

/-- Consecutive stored words from byte `off` (a copy of `SmallCapsExtractProgram`'s private `checkRun8`). -/
def checkRun8H : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | off, f :: fs => f.2 == 8 && f.1 == off && checkRun8H (off + 8) fs

theorem checkRun8H_getD : ∀ (off : Nat) (xs : List (Nat × Nat)),
    checkRun8H off xs = true → ∀ k < xs.length,
      (xs.getD k (0, 0)).2 = 8 ∧ (xs.getD k (0, 0)).1 = off + 8 * k
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | off, f :: fs, h, 0, _ => by
    simp only [checkRun8H, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, by simpa using h.1.2⟩
  | off, f :: fs, h, k + 1, hk => by
    simp only [checkRun8H, Bool.and_eq_true, beq_iff_eq] at h
    have ih := checkRun8H_getD (off + 8) fs h.2 k (by simpa using hk)
    exact ⟨ih.1, by simp only [List.getD_cons_succ]; rw [ih.2]; omega⟩

/-- `capsKeptAt` by one slice of the slots (the fast check). -/
def capsKeptFastAt (y : Layout) (capW : Nat → Nat) (i : Nat) : Bool :=
  let j := localOffAt y (8 * (capW i - 5)) / 8
  let n := 4 * 2 ^ lv6 i
  let sl := ((frontSlotsAt y).drop j).take n
  sl.length == n && checkRun8H (8 * (compactCapBaseAt y capW i - 5)) sl

theorem capsKeptAt_of_fast (y : Layout) (capW : Nat → Nat) (i : Nat) (h : capsKeptFastAt y capW i = true) :
    capsKeptAt y capW i = true := by
  simp only [capsKeptFastAt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hrun⟩ := h
  unfold capsKeptAt
  rw [List.all_eq_true]
  intro k hk
  have hk' : k < 4 * 2 ^ lv6 i := List.mem_range.mp hk
  have h1 := checkRun8H_getD _ _ hrun k (by rw [hlen]; exact hk')
  have hget : (((frontSlotsAt y).drop (localOffAt y (8 * (capW i - 5)) / 8)).take (4 * 2 ^ lv6 i)).getD k (0, 0) =
      (frontSlotsAt y).getD (localOffAt y (8 * (capW i - 5)) / 8 + k) (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos hk', List.getElem?_drop]
  rw [hget] at h1
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1.1, by rw [h1.2, Nat.mul_add]⟩

/-- **The H(0) caps are stored at the H(0) compact cap words.** -/
theorem capsKeptH : (List.range 3).all (capsKeptAt layoutH capWH) = true := by
  have h : (List.range 3).all (capsKeptFastAt layoutH capWH) = true := by decide +kernel
  rw [List.all_eq_true]
  intro i hi
  exact capsKeptAt_of_fast _ _ i (List.all_eq_true.mp h i hi)

/-- **The H(0) caps' geometry**: the raw and compact cap words are tape words, the raw caps lie in the raw proof,
the compact caps before the stream, and the caps' front words in the front. -/
theorem capGeometryH {i : Nat} (hi : i < 3) :
    5 ≤ capWH i ∧ 5 ≤ compactCapBaseH i ∧ 8 * (capWH i - 5) + 32 * 2 ^ lv6 i ≤ 113640 ∧
    8 * (compactCapBaseH i - 5) + 32 * 2 ^ lv6 i ≤ 39424 ∧
    localOffAt layoutH (8 * (capWH i - 5)) / 8 + 4 * 2 ^ lv6 i ≤ 5905 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide +kernel

end Multiproof.SmallCaps
