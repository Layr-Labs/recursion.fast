-- New for every H(0) (Δ6 step 6): `IrOkH irH` (`irH_ok`): its size (← `SmallCapsResourceSize`, per component)
-- and its `computes` (← `SmallCapsComputes` and its run chain at H(0): dispatch at `layoutH`, loop bounds over the
-- H(0) chain, costs and outputs of the H(0) fronts, fill and output), all symbolic.
-- Δ6 swap: the leader modules named here as sources (`SmallCapsComputes`) were removed in the swap.
import SmallCapsOutH
import SmallCapsFrontH
import SmallCapsResourceSize
import SmallCapsRunBounds

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

/-! ## The size, component by component -/

/-- A front's size from its restoration's (`size_layeredFront` at any chain of at most `1120` positions). -/
theorem size_layeredFrontWith (pos nCh : Nat) (table : List Word) (caps : Nat → Nat) (R : XIR)
    (hn : nCh ≤ 1120) (ht : table.length = 4 * (nCh + 1)) :
    sizeIR (layeredFrontWith pos R nCh table caps) ≤ sizeIR R + 66487 := by
  have hchain := ShortFrontAligned.size_denseChain_le pos nCh table
  rw [ht] at hchain
  have index : sizeIR (idxIR4 bX6 pos) = 294 := by
    rw [show sizeIR (idxIR4 bX6 pos) = sizeIR (idxIR4 bX6 pL6) from rfl]
    exact sizeIR_idxIR6
  simp only [layeredFrontWith, layeredReads, sizeIR_seq, sizeIR_read6IR, readSize6, index]
  have reset : sizeIR resetDense = 5 := rfl
  rw [reset]
  omega

theorem chainTableH_length : chainTableH.length = 4 * (nChAt sched6H P17H + 1) :=
  chainTableAt_length layoutH sched6H P17H

theorem size_recoverPackedH : sizeIR recoverPackedH ≤ 268200 := by
  have h := sum_recovery_le (staticSlotsAt layoutH) 12 (fun x hx => by
    obtain ⟨slot, w⟩ := mem_staticSlotsAt hx
    obtain ⟨-, kind⟩ := slot_kindH slot
    have al : x.1.1 % 8 = 0 := by rcases kind with k | k <;> omega
    unfold recoveryCount
    simp [al, w])
  have l := staticSlotsH_length
  have d := NonceCode.decodeFront_size (streamBaseAt layoutH) (codedSlotsAt layoutH)
  rw [codedSlotsH_length] at d
  have s := size_recover (staticSlotsAt layoutH)
  change sizeIR (recoverList (staticSlotsAt layoutH)) +
    sizeIR (NonceCode.decodeFront (streamBaseAt layoutH) (codedSlotsAt layoutH)) + 1 ≤ _
  omega

theorem size_recoverFallbackH : sizeIR recoverFallbackH ≤ 101200 := by
  have s := size_recover (fallbackSlotsAt layoutH)
  have h := sum_recovery_le (fallbackSlotsAt layoutH) 12 (fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp [recoveryCount])
  have l : (fallbackSlotsAt layoutH).length = 8431 := by simp [fallbackSlotsAt]; rfl
  rw [l] at h
  change sizeIR (recoverList (fallbackSlotsAt layoutH)) ≤ _
  omega

section Bounds

attribute [local irreducible] layeredFillTabH fillTabH recoverPackedH recoverFallbackH layeredFrontWith
attribute [local irreducible] sizeIR

theorem compactFrontH_bound : sizeIR compactFrontH ≤ 335000 := by
  have a := size_layeredFrontWith (posL layoutH.packed) (nChAt sched6H P17H) chainTableH compactCapBaseH
    recoverPackedH (by rw [nChAt_H]; decide) chainTableH_length
  have b := size_recoverPackedH
  unfold compactFrontH
  omega

theorem fallbackFrontH_bound : sizeIR fallbackFrontH ≤ 174000 := by
  have a := size_layeredFrontWith (posL layoutH.fallbackBytes) (nChAt sched6H P17H) chainTableH capWH
    recoverFallbackH (by rw [nChAt_H]; decide) chainTableH_length
  have b := size_recoverFallbackH
  unfold fallbackFrontH
  omega

theorem layeredFillH_bound : sizeIR layeredFillH ≤ 23146 := by
  have n : layeredFillTabH.length = 1102 := by
    rw [layeredFillTabH, List.length_map]
    exact fill_okH.2.2.2.2.2.2
  have f := sizeIR_cpsIR layeredFillTabH
  rw [n] at f
  unfold layeredFillH
  exact f

end Bounds

theorem childCopiesH_count : childCopiesH.length = 1537 := by decide +kernel

theorem size_emitLeftH : sizeIR emitLeftChildH ≤ 120000 := by
  have h := copySpans_size childCopiesH
  rw [childCopiesH_count] at h
  have x : segSize (proofSegmentOf blocksDH) + segSize (traceSegmentOf blocksDH) ≤ 25000 := by decide +kernel
  simp only [emitLeftChildH, emitLeftChildWith, emitSegment, sizeIR_seq, sizeIR_segIR, sizeIR_outCpIR]
  have eq (b : Nat) : sizeIR (leftPre b) = 5 := rfl
  simp only [eq]
  omega

theorem size_layeredOutH : sizeIR layeredOutH ≤ 145000 := by
  have h := size_emitLeftH
  simp only [layeredOutH, layeredOutWith, sizeIR_seq, sizeIR_ite]
  change sizeIR (readAt rB6 6) +
    (sizeIR (emit6IR (toWord 1)) + (sizeIR (tcp6IR 12 4) + (sizeIR (leafStmtIR 8 7) +
      (sizeIR emitLeftChildH + sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) + 1) + 1) + 1) + 1 +
      sizeIR (leafOutIR nD treeColB6 treeStride6) + 1) + 1 ≤ 145000
  have h₀ : sizeIR (readAt rB6 6) = 3 := rfl
  have h₁ : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h₂ : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h₃ : sizeIR (leafStmtIR 8 7) ≤ 12000 := by rw [sizeIR_leafStmtIR]; decide
  have h₄ : sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) ≤ 1000 := by decide
  have h₅ : sizeIR (leafOutIR nD treeColB6 treeStride6) ≤ 1000 := by decide
  omega

theorem parseH_size_bound : sizeIR (parseIR layoutH.packed) ≤ 40 := by decide

theorem checkSizeAt_size (fb : Nat) : sizeIR (checkSizeAt fb) = 5 := rfl

section Size

attribute [local irreducible] compactFrontH fallbackFrontH layeredFillH layeredOutH descentBody sizeIR

theorem irH_eq : irH =
    .seq (parseIR layoutH.packed) (.ite rIsK
      (.seq (checkSizeAt layoutH.fallbackBytes) (.ite rB0
        (.seq (.ite rIsSz compactFrontH fallbackFrontH) (.seq layeredFillH (.seq descentBody layeredOutH)))
        (.blk []))) wIR) := rfl

/-- **The H(0) program fits `progCap`** (`IrOk.size` at `irH`; ← `layeredExt_size`), per component. -/
theorem irH_size : (toProg mem6 mpwX irH).body.size ≤ progCap := by
  apply toProg_size_bound
  rw [irH_eq]
  exact assembly_size compactFrontH fallbackFrontH layeredFillH descentBody layeredOutH wIR
    (parseIR layoutH.packed) (checkSizeAt layoutH.fallbackBytes) compactFrontH_bound fallbackFrontH_bound
    layeredFillH_bound descentBody_bound size_layeredOutH witness_size_bound parseH_size_bound
    (checkSizeAt_size _).le

end Size

/-! ## The dispatch at H(0) -/

open Lvm.T

theorem layoutH_packed : layoutH.packed = 119616 := rfl

theorem layoutH_fallbackBytes : layoutH.fallbackBytes = 213720 := rfl

theorem wf_parseH : WF (parseIR layoutH.packed) :=
  (wf_extIRWith (pz := layoutH.packed) (dec := .blk []) (by simp [WF])).1

theorem wf_wIRH : WF wIR :=
  (wf_extIRWith (pz := layoutH.packed) (dec := .blk []) (by simp [WF])).2.2

theorem wf_checkSizeAt (fb : Nat) : WF (checkSizeAt fb) := by
  simp [checkSizeAt, WF, Prim.dst, rK, rB0]

theorem parsed_lengthAt (pz : Nat) (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (parseIR pz) s).M rLen = I.getD 4 0 := by
  have size := inv.1
  simp only [regs] at size
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
  rw [rd_set_self (by omega : 64 < s.M.size)]
  rfl

theorem checkSizeAt_sem (fb : Nat) (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (checkSizeAt fb) s).M rB0 =
      rd s.M rIsSz ||| (if rd s.M rLen = toWord fb then 1 else 0) ∧
    rd (semXIR I (checkSizeAt fb) s).M rIsSz = rd s.M rIsSz ∧
    (semXIR I (checkSizeAt fb) s).o = s.o := by
  have size := inv.1
  simp only [regs] at size
  simp only [checkSizeAt, semXIR, runPrims, List.foldl, Prim.run, rLen, rK, rB0, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne, XOp.eval]
  rw [rd_set_self (by omega : 66 < s.M.size)]
  exact ⟨rfl, trivial, trivial⟩

/-- **The H(0) dispatch** (`dispatchSizes` at `layoutH`): the parse flags the compact size, the size test flags
either size. -/
theorem dispatchSizesH (c : Digest) (π : Proof) (L : Log) (s : St) (inv : Inv s.M) (size : π.size < 2^64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR layoutH.packed) s
    let u := semXIR I (checkSizeAt layoutH.fallbackBytes) t
    (rd u.M rIsSz ≠ 0 ↔ π.size = layoutH.packed) ∧
    (rd u.M rB0 ≠ 0 ↔ π.size = layoutH.packed ∨ π.size = layoutH.fallbackBytes) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  let t := semXIR I (parseIR layoutH.packed) s
  have invt : Inv t.M := inv_sem I wf_parseH inv
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have base := parse_regs layoutH.packed I s inv
  have ⟨flag,kept,_⟩ := checkSizeAt_sem layoutH.fallbackBytes I t invt
  rw [flag,kept,base,parsed_lengthAt _ I s inv,length,layoutH_packed,layoutH_fallbackBytes]
  have pack : toWord π.size = toWord 119616 ↔ π.size = 119616 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : 119616 < 2^64)] using z
    · intro h; rw [h]
  have fall : toWord π.size = toWord 213720 ↔ π.size = 213720 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : 213720 < 2^64)] using z
    · intro h; rw [h]
  change ((if toWord π.size = toWord 119616 then (1:Word) else 0) ≠ 0 ↔ _) ∧ _
  by_cases a : π.size = 119616 <;> by_cases b : π.size = 213720
  · simp [if_pos (pack.mpr a), if_pos (fall.mpr b), a,b] <;> decide
  · simp [if_neg (fun h => b (fall.mp h)), a,b] <;> decide
  · simp [if_neg (fun h => a (pack.mp h)), if_pos (fall.mpr b), a,b] <;> decide
  · simp [if_neg (fun h => a (pack.mp h)), if_neg (fun h => b (fall.mp h)), a,b]
    exact fun h => a (pack.mp h)

theorem parser_flagW_or_emptyAt (pz : Nat) (c : Digest) (p : Proof) (L : Log) (hW : isS p = false)
    (s : St) (inv : Inv s.M) :
    rd (semXIR (extractorInput c p L).toArray (parseIR pz) s).M rIsK = 0 ∨ p.size = 0 := by
  rcases h : p.data[0]? with _ | b
  · rw [Array.getElem?_eq_none_iff] at h
    exact Or.inr (by change p.data.size = 0; omega)
  · left
    have hne : (extractorInput c p L).toArray.getD 5 0 &&& 0xFF ≠ kindS := by
      intro eq
      have y := congrArg BitVec.toNat eq
      rw [W.lowByte,getD_toArray,W.tape_byte0 c p L h] at y
      have hb : b = sByte := UInt8.toNat_inj.mp y
      have g : p.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?,h]; rfl
      simp [isS,g,hb] at hW
    rw [W.parse_isK _ _ _ inv,if_neg hne]

/-! ## Well-formedness at H(0) -/

theorem wf_layeredFrontWith (pos : Nat) (R : XIR) (ok : FrontRecover R) (nCh : Nat) (tab : List Word)
    (cap : Nat → Nat) : WF (layeredFrontWith pos R nCh tab cap) :=
  ⟨wf_idxIR4 .., ok.wf, wf_reset, ShortFrontAligned.wf_denseChain .., wf_layeredReads pos cap⟩

theorem signed_segmentsH :
    okX (proofSegmentOf blocksDH) = true ∧ okX (traceSegmentOf blocksDH) = true ∧
    depthSeg (proofSegmentOf blocksDH) ≤ 9 ∧ depthSeg (traceSegmentOf blocksDH) ≤ 9 ∧
    segCost (proofSegmentOf blocksDH) + segCost (traceSegmentOf blocksDH) ≤ 10000000 ∧
    segOuts (proofSegmentOf blocksDH) + segOuts (traceSegmentOf blocksDH) ≤ 67348 := by
  decide +kernel

theorem wf_emitLeftH : WF emitLeftChildH :=
  ⟨wf_copySpans _, wf_emitSegment _ _ signed_segmentsH.2.2.1,
    wf_emitSegment _ _ signed_segmentsH.2.2.2.1, wf_outCpIR ..⟩

theorem noLoop_emitLeftH : NoLoopT emitLeftChildH :=
  ⟨noLoopT_copySpans _, ⟨trivial,noLoopT_segIR ..⟩,
    ⟨trivial,noLoopT_segIR ..⟩, noLoopT_outCpIR ..⟩

theorem wf_layeredOutH : WF layeredOutH :=
  ⟨by simp [readAt, WF, Prim.dst, rB6, rA], ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_emitLeftH,
    wf_rightOutIR _ _ _ _⟩, wf_leafOutIR _ _ _⟩

theorem noLoop_layeredOutH : NoLoopT layeredOutH :=
  ⟨⟨trivial,trivial⟩, ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT],
    noLoopT_leafStmtIR .., noLoop_emitLeftH,noLoopT_rightOutIR ..⟩, noLoopT_leafOutIR ..⟩

theorem wf_decH : WF (.seq (.ite rIsSz compactFrontH fallbackFrontH)
    (.seq layeredFillH (.seq descentBody layeredOutH))) :=
  ⟨⟨wf_layeredFrontWith _ _ packed_frontH _ _ _, wf_layeredFrontWith _ _ fallback_frontH _ _ _⟩, wf_cpsIR _,
    descent_ok.wf, wf_layeredOutH⟩

theorem wf_irH : WF irH := by
  rw [irH_eq]
  exact ⟨wf_parseH, ⟨wf_checkSizeAt _, ⟨wf_decH, by simp [WF]⟩⟩, wf_wIRH⟩

/-! ## The loop bounds at H(0) -/

theorem between_tapes_loop_boundH (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) : BoundsOk I t (.loopT c n cap p) s :=
  ⟨loopBound.1, fun _ _ => boundsOk_of_noLoopT h _⟩

open ShortFrontAligned (DenseState logicalFront) in
/-- The dense chain's loop bounds at any chain length `N` and table `tab` (`bounds_layeredChain`). -/
theorem bounds_denseChainAt (c : Digest) (p : Proof) (L : Log) (hs : logicalFront ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64) (N : Nat) (tab : List Word)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (denseChain (posL p.size) N tab sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by
    rw [show v.size = p.size from virtualOf_size s hs]
    rfl
  have top : (extractorInput c v L).length ≤ 2^64 := vt.trans_le ht
  have safe := safe_chainIR c v L loc hq top N tab (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe (wf_chainIR pos N tab wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)))
    s h.inv
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let last : XIR := .blk [.const rKd (toWord (pos + 1)), .op .sub rCn5 rP rKd]
  let tail : XIR := .seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, ShortFrontAligned.separate, rP, regs, ShortFrontAligned.rDensePos,
      ShortFrontAligned.rDenseTmp, ShortFrontAligned.rDenseAux])
  have eqStart :
      semXIR I (.seq start (ShortFrontAligned.denseReadAt rN pos)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    rw [semXIR_seq, semXIR_seq, ShortFrontAligned.sem_other_tape I J start trivial]
    exact ShortFrontAligned.denseReadAt_exact I J _ _ _ startState (by unfold ShortFrontAligned.separate; decide)
  have eqPre :
      semXIR I (.seq (ShortFrontAligned.denseCnt pos) tail) s = semXIR J (.seq (cntIR pos) tail) s := by
    have nt : ShortFrontAligned.noTape tail :=
      ⟨ShortFrontAligned.noTape_stores chB tab, ⟨trivial, trivial⟩, trivial⟩
    calc
      _ = semXIR I tail (semXIR I (ShortFrontAligned.denseCnt pos) s) := semXIR_seq ..
      _ = semXIR I tail (semXIR J (cntIR pos) s) :=
        congrArg (semXIR I tail) (ShortFrontAligned.denseCnt_model I J s pos h size).1
      _ = semXIR J tail (semXIR J (cntIR pos) s) := congrFun (ShortFrontAligned.sem_other_tape I J tail nt) _
      _ = _ := (semXIR_seq ..).symm
  change BoundsOk J t (.seq (.seq (cntIR pos) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0,1,1⟩ (wordIR N))) s at ref
  change BoundsOk I t (.seq (.seq (ShortFrontAligned.denseCnt pos) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0,1,1⟩ (ShortFrontAligned.denseWord N))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_boundH I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT
    (show NoLoopT tail from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, trivial⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq start (ShortFrontAligned.denseReadAt rN pos))
      (.loopT rCW rN ⟨0,1,5⟩ ShortFrontAligned.denseCntBody)) last) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT (show NoLoopT (.seq start (ShortFrontAligned.denseReadAt rN pos)) from
    ⟨trivial, noLoop_denseReadAt ..⟩) _, between_tapes_loop_boundH I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody⟩, trivial⟩

theorem bounds_layeredFrontWith (c : Digest) (p : Proof) (L : Log) (s : St)
    (hLow : 76424 ≤ p.size) (hHigh : p.size ≤ 219240) (inv : Inv s.M)
    (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (R : XIR) (ok : FrontRecover R) (N : Nat) (tab : List Word) (cap : Nat → Nat) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (layeredFrontWith (posL p.size) R N tab cap) s := by
  let I := (extractorInput c p L).toArray
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I R indexed
  let ready := semXIR I resetDense recovered
  have v1 : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have v2 : Inv recovered.M := inv_sem I ok.wf v1
  have v3 : Inv ready.M := inv_sem I wf_reset v2
  have size : chEnd ≤ ready.M.size := by
    simp only [ready,recovered,indexed,size_sem]
    exact (show chEnd ≤ mem6 by decide).trans room
  rw [layeredFrontWith]
  refine ⟨?_,boundsOk_of_noLoopT ok.noLoop _,boundsOk_of_noLoopT (show NoLoopT resetDense from trivial) _,?_,
    boundsOk_of_noLoopT (noLoop_layeredReads _ _) _⟩
  · apply boundsOk_of_safe _ (wf_idxIR4 ..) s inv
    exact safe_idxIR4 _ _ (by unfold posL; omega) (tape_count_le4 c p L rfl ht)
  · exact bounds_denseChainAt c p L hLow hq ht N tab ready
      (virtualOf_model c p L ready hLow v3 (resetScratch I recovered v2)) size

theorem bounds_decH (c : Digest) (p : Proof) (L : Log) (s : St)
    (inv : Inv s.M) (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (packed : rd s.M rIsSz ≠ 0 ↔ p.size = layoutH.packed)
    (kind : p.size = layoutH.packed ∨ p.size = layoutH.fallbackBytes) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (.seq (.ite rIsSz compactFrontH fallbackFrontH) (.seq layeredFillH (.seq descentBody layeredOutH))) s := by
  rw [boundsOk_seq]
  refine ⟨?_,boundsOk_of_noLoopT (show NoLoopT (.seq layeredFillH (.seq descentBody layeredOutH)) from
    ⟨noLoopT_cpsIR _,descent_ok.noLoopT,noLoop_layeredOutH⟩) _⟩
  rw [boundsOk_ite]
  by_cases pSize : p.size = layoutH.packed
  · rw [if_neg (packed.mpr pSize),compactFrontH,← pSize]
    exact bounds_layeredFrontWith c p L s (by rw [pSize]; decide)
      (by rw [pSize]; decide) inv room hq ht _ packed_frontH _ _ _
  · have fSize := kind.resolve_left pSize
    have zero : rd s.M rIsSz = 0 := by by_contra hz; exact pSize (packed.mp hz)
    rw [if_pos zero,fallbackFrontH,← fSize]
    exact bounds_layeredFrontWith c p L s (by rw [fSize]; decide)
      (by rw [fSize]; decide) inv room hq ht _ fallback_frontH _ _ _

section Bounds

attribute [local irreducible] semXIR BoundsOk

theorem runBoundsH (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    let inp := extractorInput c p L
    BoundsOk inp.toArray inp.length irH (initSt (mem6+mpwX*inp.length)) := by
  obtain ⟨hp,hq,ht⟩ := hdom
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR layoutH.packed) s
  let u := semXIR I (checkSizeAt layoutH.fallbackBytes) v
  have h0 := startInv inp
  have iv : Inv v.M := inv_sem I wf_parseH h0
  have iu : Inv u.M := inv_sem I (wf_checkSizeAt _) iv
  have room : mem6 ≤ u.M.size := by
    simp only [u,v,s,size_sem,initSt_M,size_runPrims,Array.size_replicate]
    omega
  have p64 : p.size < 2^64 := by have z := hp; simp only [outCap] at z; omega
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have ⟨pack,flag⟩ := dispatchSizesH c p L s h0 p64
  dsimp only
  rw [irH_eq,boundsOk_seq]
  refine ⟨boundsOk_of_safe (safe_parseIR _ _ _) wf_parseH _ h0,?_⟩
  change BoundsOk I inp.length (.ite rIsK (.seq (checkSizeAt layoutH.fallbackBytes)
    (.ite rB0 (.seq (.ite rIsSz compactFrontH fallbackFrontH) (.seq layeredFillH (.seq descentBody layeredOutH)))
      (.blk []))) wIR) v
  rw [boundsOk_ite]
  by_cases kind : rd v.M rIsK = 0
  · rw [if_pos kind]
    exact boundsOk_of_safe (safe_wIR p64 h4 ((Nat.le_trans (Nat.le_add_right _ _) (tape_length c p L)))) wf_wIRH v iv
  · rw [if_neg kind,boundsOk_seq]
    refine ⟨by simp [checkSizeAt,BoundsOk],?_⟩
    change BoundsOk I inp.length (.ite rB0 (.seq (.ite rIsSz compactFrontH fallbackFrontH)
      (.seq layeredFillH (.seq descentBody layeredOutH))) (.blk [])) u
    rw [boundsOk_ite]
    by_cases sz : rd u.M rB0 = 0
    · rw [if_pos sz]; simp [BoundsOk]
    · rw [if_neg sz]
      exact bounds_decH c p L u iu room hq ht pack (flag.mp sz)

end Bounds

/-! ## The costs and outputs at H(0) -/

theorem front_cost_leWith (pos : Nat) (R : XIR) (ok : FrontRecover R) (N : Nat) (tab : List Word)
    (hN : N < 2048) (hl : tab.length = 4 * (N + 1)) (cap : Nat → Nat) (t : Nat) :
    cost (layeredFrontWith pos R N tab cap) t ≤ 3500000000000+2700*t := by
  have c := ShortFrontAligned.cost_denseChain_le pos N tab t
  rw [hl] at c
  have r : cost (layeredReads pos cap) t = 2994852593708 := by
    simp only [layeredReads,cost,cost_read6IR]
    norm_num [readCost6]
  have recCost : cost R t ≤ 457000 := ok.cost t
  have reset : cost resetDense t = 5 := rfl
  simp only [layeredFrontWith,cost,reset,r,cost_idxIR4]
  omega

theorem front_outs_zeroWith (pos : Nat) (R : XIR) (ok : FrontRecover R) (N : Nat) (tab : List Word)
    (cap : Nat → Nat) (t : Nat) : outs (layeredFrontWith pos R N tab cap) t = 0 :=
  noOut_outs _ t (noOut_layeredFrontWith pos R ok N tab cap)

theorem childCopiesH_words : (childCopiesH.map fun c => c.len).sum = 39021 := by decide +kernel

theorem cost_emitLeftH_le (t : Nat) : cost emitLeftChildH t ≤ 12000000 := by
  have cp := cost_copySpans childCopiesH t
  rw [childCopiesH_count,childCopiesH_words] at cp
  have a := cost_segIR_okX apC t (proofSegmentOf blocksDH) 0 signed_segmentsH.1
  have b := cost_segIR_okX apC t (traceSegmentOf blocksDH) 0 signed_segmentsH.2.1
  have total := signed_segmentsH.2.2.2.2.1
  have pre (base : Nat) : cost (leftPre base) t = 5 := rfl
  simp only [emitLeftChildH,emitLeftChildWith,emitSegment,cost,pre,a,b,cost_outCpIR sB6 597 t (by decide)]
  omega

theorem outs_emitLeftH_le (t : Nat) : outs emitLeftChildH t ≤ 102114 := by
  have a := outs_segIR apC (proofSegmentOf blocksDH) 0 t
  have b := outs_segIR apC (traceSegmentOf blocksDH) 0 t
  have c := signed_segmentsH.2.2.2.2.2
  have z : outs (copySpans childCopiesH) t = 0 := noOut_outs _ _ (noOut_copySpans _)
  simp only [emitLeftChildH,emitLeftChildWith,emitSegment,leftPre,outs,z,outs_outCpIR sB6 597 t (by decide)]
  omega

theorem layered_out_boundsH (t : Nat) :
    cost layeredOutH t ≤ 25000000 ∧ outs layeredOutH t ≤ 630000 := by
  have ca := cost_emitLeftH_le t
  have oa := outs_emitLeftH_le t
  have ee : cost (emit6IR (toWord 1)) t = 3 := rfl
  have et : cost (tcp6IR 12 4) t ≤ 100 := by
    rw [noLoop_cost _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]
    decide
  have ea : cost (leafStmtIR 8 7) t ≤ 1000000 := by
    rw [noLoop_cost _ (noLoopT_leafStmtIR ..) t]
    decide
  have er : cost (rightOutIR nD treeColB6 treeStride6 sLB6) t ≤ 6000000 := by
    rw [noLoop_cost _ (noLoopT_rightOutIR ..) t]
    decide
  have el : cost (leafOutIR nD treeColB6 treeStride6) t ≤ 6000000 := by
    rw [noLoop_cost _ (noLoopT_leafOutIR ..) t]
    decide
  have or' : outs (rightOutIR nD treeColB6 treeStride6 sLB6) t ≤ 524900 := by
    rw [noLoop_outs _ (noLoopT_rightOutIR ..) t]
    decide
  have ol : outs (leafOutIR nD treeColB6 treeStride6) t ≤ 524290 := by
    rw [noLoop_outs _ (noLoopT_leafOutIR ..) t]
    decide
  have oe : outs (emit6IR (toWord 1)) t = 1 := rfl
  have ot : outs (tcp6IR 12 4) t = 4 := by
    rw [noLoop_outs _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]
    decide
  have oh : outs (leafStmtIR 8 7) t = 4 := by
    rw [noLoop_outs _ (noLoopT_leafStmtIR ..) t]
    decide
  constructor
  · simp only [layeredOutH,layeredOutWith,cost,readAt,blkSteps,List.length_cons,List.length_nil,ee]
    change 3 + (max
      (3 + (cost (tcp6IR 12 4) t + (cost (leafStmtIR 8 7) t +
        (cost emitLeftChildH t + cost (rightOutIR nD treeColB6 treeStride6 sLB6) t + 1) + 1) + 1) + 1)
      (cost (leafOutIR nD treeColB6 treeStride6) t) + 1) + 1 ≤ 25000000
    have m : max
      (3 + (cost (tcp6IR 12 4) t + (cost (leafStmtIR 8 7) t +
        (cost emitLeftChildH t + cost (rightOutIR nD treeColB6 treeStride6 sLB6) t + 1) + 1) + 1) + 1)
      (cost (leafOutIR nD treeColB6 treeStride6) t) ≤ 24999995 := max_le (by omega) (by omega)
    omega
  · simp only [layeredOutH,layeredOutWith,outs,readAt,oe,ot,oh,Nat.zero_add]
    exact max_le (by omega) (ol.trans (by decide))

theorem outsDecH (t : Nat) :
    outs (.seq (.ite rIsSz compactFrontH fallbackFrontH) (.seq layeredFillH (.seq descentBody layeredOutH))) t ≤
      outCap := by
  have p := front_outs_zeroWith (posL layoutH.packed) recoverPackedH packed_frontH (nChAt sched6H P17H)
    chainTableH compactCapBaseH t
  have f := front_outs_zeroWith (posL layoutH.fallbackBytes) recoverFallbackH fallback_frontH
    (nChAt sched6H P17H) chainTableH capWH t
  have j : outs layeredFillH t = 0 := outs_cpsIR t _
  have d := descent_ok.outs t
  have o := (layered_out_boundsH t).2
  change max (outs compactFrontH t) (outs fallbackFrontH t)+
    (outs layeredFillH t+(outs descentBody t+outs layeredOutH t)) ≤ outCap
  rw [show outs compactFrontH t = 0 from p,show outs fallbackFrontH t = 0 from f,j,d]
  simp only [max_self,Nat.zero_add]
  exact o.trans (by decide)

section Cost

attribute [local irreducible] cost compactFrontH fallbackFrontH layeredFillH layeredOutH descentBody

theorem costH (t : Nat) : mem6+mpwX*t+cost irH t+8 ≤ fuel6 t := by
  have hN : nChAt sched6H P17H < 2048 := by rw [nChAt_H]; decide
  have hp := front_cost_leWith (posL layoutH.packed) recoverPackedH packed_frontH _ chainTableH hN
    chainTableH_length compactCapBaseH t
  have hf := front_cost_leWith (posL layoutH.fallbackBytes) recoverFallbackH fallback_frontH _ chainTableH hN
    chainTableH_length capWH t
  have hn : layeredFillTabH.length = 1102 := by rw [layeredFillTabH,List.length_map]; exact fill_okH.2.2.2.2.2.2
  have ff := cost_cpsIR t layeredFillTabH
  rw [hn] at ff
  have hd : cost descentBody t ≤ descCost6+70368744177664 := descent_ok.cost t
  have dc : descCost6 ≤ 185000000000000 := descCost6_le
  have out := (layered_out_boundsH t).1
  have hp' : cost (parseIR layoutH.packed) t ≤ 40 := by simp [parseIR,readAt,kindPs,cost,blkSteps]
  have hc : cost (checkSizeAt layoutH.fallbackBytes) t = 5 := by simp [checkSizeAt,cost,blkSteps]
  have hw : cost wIR t ≤ 30 + 8*t := by simp [wIR,wPre,wBody,wCntPs,readAt,cost,blkSteps,Aff.eval]; omega
  have d : cost descentBody t ≤ 255368744177664 :=
    hd.trans (Nat.add_le_add_right dc 70368744177664)
  rw [irH_eq]
  exact boundedAssembly compactFrontH fallbackFrontH layeredFillH descentBody layeredOutH
    (parseIR layoutH.packed) (checkSizeAt layoutH.fallbackBytes) wIR t (by unfold compactFrontH; exact hp)
    (by unfold fallbackFrontH; exact hf) (by unfold layeredFillH; exact ff) d out hp' hc hw

end Cost

/-! ## The run at H(0) -/

section Run

attribute [local irreducible] semXIR BoundsOk

theorem irH_run_split (I : Array Word) (s : St) :
    let v := semXIR I (parseIR layoutH.packed) s
    let u := semXIR I (checkSizeAt layoutH.fallbackBytes) v
    semXIR I irH s =
      if rd v.M rIsK = 0 then semXIR I wIR v
      else if rd u.M rB0 = 0 then u else semXIR I (.seq (.ite rIsSz compactFrontH fallbackFrontH)
        (.seq layeredFillH (.seq descentBody layeredOutH))) u := by
  rw [irH_eq]
  exact dispatched_sem I s _ _ _ wIR

/-- **The H(0) program halts within `fuel6`** (`haltsLayered` at `irH`) with at most `outCap` words. -/
theorem haltsH (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    ∃ o, (toProg mem6 mpwX irH).run (extractorInput c p L) (fuel6 (extractorInput c p L).length) = some o ∧
      o.length ≤ outCap := by
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR layoutH.packed) s
  let u := semXIR I (checkSizeAt layoutH.fallbackBytes) v
  have h0 := startInv inp
  have hv : Inv v.M := inv_sem I wf_parseH h0
  have hu : Inv u.M := inv_sem I (wf_checkSizeAt _) hv
  have vo : v.o = #[] := (parse_o ..).trans (initSt_o _)
  have uo : u.o = #[] := (checkSizeAt_sem _ I v hv).2.2.trans vo
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have hp := hdom.1
  have p64 : p.size < 2^64 := by simp only [outCap] at hp; omega
  have hB := runBoundsH c p L hdom
  have hw := run_toProg (P := irH) (input := inp) (f := fuel6 inp.length)
    (show regs ≤ mem6 by decide) wf_irH hB (costH inp.length)
  refine ⟨_,hw,?_⟩
  change (semXIR I irH s).o.toList.length ≤ outCap
  rw [irH_run_split]
  change (if rd v.M rIsK = 0 then semXIR I wIR v
    else if rd u.M rB0 = 0 then u else semXIR I (.seq (.ite rIsSz compactFrontH fallbackFrontH)
        (.seq layeredFillH (.seq descentBody layeredOutH))) u).o.toList.length ≤ outCap
  split
  · have c8 : (ceil8 (I.getD 4 0)).toNat = (p.size+7)/8 := by rw [h4,toNat_ceil8 p64]
    rw [wIR_sem I v hv (by rw [c8]; clear * - p64; omega),vo,Array.toList_empty,List.nil_append,
      List.length_map,List.length_range,c8]
    clear * - hp
    omega
  · split
    · rw [uo,Array.toList_empty,List.length_nil]
      exact Nat.zero_le _
    · have branch : BoundsOk I inp.length (.seq (.ite rIsSz compactFrontH fallbackFrontH)
          (.seq layeredFillH (.seq descentBody layeredOutH))) u := by
        have room : mem6 ≤ u.M.size := by
          simp only [u,v,s,size_sem,initSt_M,size_runPrims,Array.size_replicate]; omega
        obtain ⟨pack,flag⟩ := dispatchSizesH c p L s h0 p64
        exact bounds_decH c p L u hu room hdom.2.1 hdom.2.2 pack (flag.mp (by assumption))
      have b := outs_le (I := I) inp.length _ u wf_decH hu branch
      rw [uo,Array.size_empty,Nat.zero_add] at b
      rw [Array.length_toList]
      exact b.trans (outsDecH inp.length)

theorem edenH_W (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2^64) (hW : isS π = false) :
    Eden mem6 mpwX irH c π L = WitnessSending.decode π := by
  let inp := extractorInput c π L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR layoutH.packed) s
  let u := semXIR I (checkSizeAt layoutH.fallbackBytes) v
  have inv := startInv inp
  have h1 : Inv v.M := inv_sem I wf_parseH inv
  have hpo : v.o = #[] := (parse_o ..).trans (initSt_o _)
  have eLen : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have ceil : (ceil8 (I.getD 4 0)).toNat = (π.size+7)/8 := by rw [eLen,toNat_ceil8 hπ]
  change decodeWit (semXIR I irH s).o.toList = WitnessSending.decode π
  rw [irH_run_split]
  change decodeWit (if rd v.M rIsK = 0 then semXIR I wIR v
    else if rd u.M rB0 = 0 then u else semXIR I (.seq (.ite rIsSz compactFrontH fallbackFrontH)
        (.seq layeredFillH (.seq descentBody layeredOutH))) u).o.toList =
    WitnessSending.decode π
  by_cases zero : rd v.M rIsK = 0
  · rw [if_pos zero,wIR_sem _ _ h1 (by rw [ceil]; omega),hpo,ceil,WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append,List.getElem_map,List.getElem_range]
    rw [show I = (extractorInput c π L).toArray from rfl, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length,← WitnessSending.size_eq_length] at h2)
  · have eq : π.size = 0 := (parser_flagW_or_emptyAt _ c π L hW s inv).resolve_left zero
    have ⟨_,flag⟩ := dispatchSizesH c π L s inv hπ
    have flag0 : rd u.M rB0 = 0 := by
      by_contra nonzero
      have bad := flag.mp nonzero
      rw [eq, layoutH_packed, layoutH_fallbackBytes] at bad
      exact (by decide : ¬ (0 = 119616 ∨ 0 = 213720)) bad
    have uo : u.o = #[] := (checkSizeAt_sem _ I v h1).2.2.trans hpo
    have empty : π.data.toList = [] :=
      List.eq_nil_of_length_eq_zero ((WitnessSending.size_eq_length π).symm.trans eq)
    rw [if_neg zero,if_pos flag0,uo,WitnessSending.decode,empty]
    rfl

/-- **The H(0) program computes its extractor within `fuel6`** (`IrOk.computes` at `irH`; ← `layeredComputes`). -/
theorem irH_computes :
    Computes (toProg mem6 mpwX irH) (extractLayeredWith fastVerifierH (Eden mem6 mpwX irH)) fuel6 := by
  intro c π L hp hq ht
  let dom : W.InDomW c π L := ⟨hp,hq,ht⟩
  obtain ⟨o,run,length⟩ := haltsH c π L dom
  refine ⟨o,run,length,?_⟩
  change decodeWit o = extractLayeredWith fastVerifierH (Eden mem6 mpwX irH) c π L
  have sem : decodeWit o = Eden mem6 mpwX irH c π L :=
    congrArg decodeWit (den_of_run (show regs ≤ mem6 by decide) wf_irH run)
  by_cases kind : isS π = true
  · rw [extractLayeredWith,if_pos kind,if_pos dom]
    exact sem
  · rw [extractLayeredWith,if_neg kind]
    exact sem.trans (edenH_W c π L (by simp only [outCap] at hp; omega) (Bool.eq_false_iff.mpr kind))

end Run

/-- **`IrOkH irH`**: the H(0) IR dispatches at `layoutH.packed`, fits `progCap` and computes its extractor within
`fuel6`. -/
theorem irH_ok : IrOkH irH := ⟨⟨_, rfl⟩, irH_size, irH_computes⟩

end Multiproof.SmallCaps
