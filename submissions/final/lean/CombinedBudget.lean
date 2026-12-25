-- Extractor obligations (`decOkBC_main`), `progCap` size bound (`sizeU2C`), and computation proof
-- (`computesU2C`) for the 2-branch compact extractor (`P17` fallback + `EV544-C5-232221` compact Shape B).
import Subfield32Budget
import CompactBCert

set_option autoImplicit false
set_option maxRecDepth 500000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (idxIR4TDyn wf_idxIR4TDyn idxIR4TDyn_eq_and_bounds)
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (DD)
open scoped NNReal ENNReal

abbrev descBcC := Lvm6.Subfield32.Desc.descBcC

theorem descOkGBcC : XB.DescOkGB Lvm6.CombinedCert.descBcC := Lvm6.Subfield32.descent_ok

theorem decOkBC_main : DecOkBC (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) where
  wf := ⟨wf_frontAllBC, Lvm6.CombinedCert.descOkGBcC.wf, wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem := by
    have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I := (extractorInput c π L).toArray
    have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
    obtain ⟨hMc, hzc, -, -, hFlag⟩ := sizeCheckBC_sem I s hInv hπ64 hI4
    have hMemC : XB.mem6B + mpwX * (extractorInput c π L).length ≤ (semXIR I sizeCheckBC s).M.size := by
      rw [hzc]; exact hMem
    have hbFront : BoundsOk I (extractorInput c π L).length frontAllBC s := by
      rw [frontAllBC, boundsOk_seq]
      refine ⟨boundsOk_of_noLoopT' noLoop_sizeCheckBC _, ?_⟩
      rw [boundsOk_ite]
      generalize semXIR I sizeCheckBC s = sC at hMc hMemC hFlag ⊢
      by_cases hsz : isSizeBC π.size = true
      · have hFlag' : rd sC.M rIsSz ≠ 0 := by rw [hFlag, if_pos hsz]; decide
        rw [if_neg hFlag']
        have hSz : SizeBC π.size := (isSizeBC_iff _).mp hsz
        have hπ7 : π.size + 7 < 2 ^ 64 := by
          have := hSz.2; unfold pzBC shortFrontBytes payloadBytes at this; omega
        have hpL60 : posL π.size ≤ 2 ^ 60 := by
          have := hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
        have hpLRoom : pLSlot < sC.M.size := by
          have : pLSlot < XB.mem6B := by unfold pLSlot denseBase XB.mem6B; decide
          omega
        obtain ⟨hM0, hz0, -, hPL0⟩ := dynPLIR_sem I sC hMc hpLRoom hπ7 hI4
        have hPL0v : rd (semXIR I dynPLIR sC).M pLSlot = toWord (posL π.size) := by
          simpa using hPL0 pLSlot (by decide)
        let s0 := semXIR I dynPLIR sC
        have hlog := log_le_input c π L
        have hszB : bXB + L.length + L.length ≤ s0.M.size := by
          change bXB + L.length + L.length ≤ (semXIR I dynPLIR sC).M.size
          rw [hz0]; simp only [XB.mem6B, bXB, mpwX] at hMemC ⊢; omega
        obtain ⟨-, hbIdx⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
          (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
          c π L rfl hq ht s0 hM0 hszB hPL0v
        let s1 := semXIR I (idxIR4TDyn bXB pLSlot) s0
        have hM1 : Inv s1.M := inv_sem I (wf_idxIR4TDyn bXB pLSlot) hM0
        have hz1 : s1.M.size = sC.M.size := (size_sem ..).trans hz0
        let s2 := semXIR I recoverPrefixB s1
        have hM2 : Inv s2.M := inv_sem I wf_recoverPrefixB hM1
        have hz2 : s2.M.size = sC.M.size := (size_sem ..).trans hz1
        obtain ⟨hM3, hz3, -, hPL3⟩ := dynPLIR_sem I s2 hM2 (by rw [hz2]; exact hpLRoom) hπ7 hI4
        let s3 := semXIR I dynPLIR s2
        have hPL3v : rd s3.M pLSlot = toWord (posL π.size) := by simpa [s3] using hPL3 pLSlot (by decide)
        let s4 := semXIR I resetDenseB s3
        have hM4 : Inv s4.M := inv_sem I wf_resetDenseB hM3
        have hsz4 : chEnd ≤ s4.M.size := by
          have : chEnd ≤ XB.mem6B := by decide
          have hz4 : s4.M.size = sC.M.size := (size_sem ..).trans (hz3.trans hz2)
          omega
        have hPL4 : rd s4.M pLSlot = toWord (posL π.size) :=
          (resetHeapB I s3 pLSlot (by decide)).trans hPL3v
        have hmodel := virtualOf_model c π L s4 hSz.1 hM4 (resetScratchB I s3 hM3)
        have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
        have hcb := bounds_denseChainDyn c π L nChB tabBC htabLen hSz.1 hq ht s4 hmodel hsz4 hPL4
        rw [frontBodyBC]
        exact ⟨boundsOk_of_noLoopT' noLoop_dynPLIR _, hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _,
          boundsOk_of_noLoopT' noLoop_dynPLIR _, boundsOk_of_noLoopT' noLoop_resetDenseB _,
          hcb, boundsOk_of_noLoopT' noLoopT_readsIRBCDyn _⟩
      · rw [if_pos (by rw [hFlag, if_neg hsz])]; trivial
    rw [decBOfC]
    exact ⟨hbFront,
      boundsOk_of_noLoopT' Lvm6.CombinedCert.descOkGBcC.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBC_le t
    have hd := Lvm6.CombinedCert.descOkGBcC.cost t
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) t =
        cost frontAllBC t + (cost Lvm6.CombinedCert.descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 36 = 281406257233920 := by norm_num
    rw [h48]
    generalize cost frontAllBC t = cf at hf ⊢
    generalize cost Lvm6.CombinedCert.descBcC t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBC t = 0 := outs_frontAllBC t
    simp only [decBOfC, outs, h0, Lvm6.CombinedCert.descOkGBcC.outs, outCap]
    omega

open Multiproof.SmallCaps in
/-- `kfix_`: the size of an `emitLeftChild`-shaped program, over variables (the kernel evaluates no size). -/
theorem kfix_size_emitLeft_gen (r : XIR) (cb tb : Nat) (ps ts : Seg) (hr : sizeIR r ≤ 71239)
    (hs : segSize ps + segSize ts ≤ 13941) :
    sizeIR (.seq r (.seq (emitSegment cb ps) (.seq (emitSegment tb ts) (outCpIR sB6 597)))) ≤ 85215 := by
  simp only [emitSegment, sizeIR_seq, sizeIR_segIR, sizeIR_outCpIR]
  have eq (b : Nat) : sizeIR (leftPre b) = 5 := rfl
  simp only [eq]
  omega

open Multiproof.SmallCaps in
/-- `kfix_`: `emitLeftChild`'s size from `reorderChild_size` and the two segment sizes (85,215 exactly). -/
theorem kfix_size_emitLeft_tight : sizeIR emitLeftChild ≤ 85215 :=
  kfix_size_emitLeft_gen reorderChild canonicalBase tB6 proofSegment traceSegment reorderChild_size
    (by decide +kernel)

open Multiproof.SmallCaps in
/-- `kfix_`: the size of a `layeredOut`-shaped program with its left child a variable `E`. -/
theorem kfix_size_layeredOut_gen (E : XIR) (hE : sizeIR E ≤ 85215) :
    sizeIR (.seq (readAt rB6 6) (.ite rB6 (.seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4)
      (.seq (leafStmtIR 8 7) (.seq E (rightOutIR nD treeColB6 treeStride6 sLB6)))))
      (leafOutIR nD treeColB6 treeStride6))) ≤ 100000 := by
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h3 := sizeIR_leafStmtIR 8 7
  have h6 : sizeIR (readAt rB6 6) ≤ 5 := by decide
  have h7 : sizeIR (leafOutIR nD treeColB6 treeStride6) ≤ 100 := by decide
  have h8 : sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) ≤ 100 := by decide
  simp only [sizeIR]
  omega

set_option maxHeartbeats 3000000 in
theorem sizeIR_nodeOutIRBC_tight : sizeIR nodeOutIRBC ≤ 100000 :=
  XB.kfix_size_seq4 (emit6IR (toWord 1)) (tcp6IR 10 4) (leafStmtIRConst 6 (toWord 131072)) XB.bothChildrenB
    (na := 5) (nb := 100) (by decide) (by decide) ((sizeIR_leafStmtIRConst 6 _).trans (sizeIR_leafStmtIR 6 0).le)
    (XB.kfix_size_bothChildren.trans (Nat.add_le_add_right kfix_size_emitLeft_tight 120)) (by norm_num)

theorem sizeIR_decBC : sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) ≤ 716000 := by
  have h1 := sizeIR_frontAllBC
  have h2 : sizeIR Lvm6.CombinedCert.descBcC ≤ 345000 := Lvm6.Subfield32.descent_checked.2.2.2.2
  have h3 := sizeIR_nodeOutIRBC_tight
  rw [decBOfC, sizeIR_seq, sizeIR_seq]
  generalize sizeIR frontAllBC = a at h1 ⊢
  generalize sizeIR Lvm6.CombinedCert.descBcC = b at h2 ⊢
  generalize sizeIR nodeOutIRBC = c at h3 ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem sizeIR_descX6D_tight : sizeIR (descX6 (LvD FDep) finX) ≤ 143000 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sizeIR_layeredOut_tight : sizeIR Multiproof.SmallCaps.layeredOut ≤ 100000 :=
  kfix_size_layeredOut_gen _ kfix_size_emitLeft_tight

theorem sizeIR_dec6F_DD_tight : sizeIR (dec6F DD) ≤ 326000 := by
  have hn : nCh6 P17 = 1046 := nCh6_P17
  have hc : sizeIR (chain6At P17 pL6F) ≤ 42700 := by
    rw [chain6At, sizeIR_chainIR, tab6_length, hn]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    generalize sizeIR sd6 = D at hs ⊢
    omega
  have h2 : sizeIR DD = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 := sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b := sizeIR_descX6D_tight
  have ho := sizeIR_layeredOut_tight
  rw [dec6F, frontIR6F, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIR6F, sizeIR_idxIR6F]
  generalize sizeIR (chain6At P17 pL6F) = C at hc ⊢
  generalize sizeIR DD = b at h2 ⊢
  generalize sizeIR fillIR = fl at h2 h2a
  generalize sizeIR (descX6 (LvD FDep) finX) = dx at h2 h2b
  generalize sizeIR Multiproof.SmallCaps.layeredOut = lo at ho ⊢
  omega

theorem sizeU2C :
    (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)).body.size ≤ progCap := by
  refine sizeU2C_gen ?_
  have h1 := sizeIR_dec6F_DD_tight
  have h5 := Lvm6.CombinedCert.sizeIR_decBC
  generalize sizeIR (dec6F DD) = a at h1 ⊢
  generalize sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) = decb at h5 ⊢
  omega

theorem computesU2C (A : Digest → Digest → Signed → Bool) :
    Computes (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (EXU2C A DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU2C X.descOk6_FDep Lvm6.CombinedCert.decOkBC_main c π L h1 h2 h3
  have hwf := wf_extIRU2C (wf_dec6F X.descOk6_FDep) Lvm6.CombinedCert.decOkBC_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU2C, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU2C, if_neg hS, ← edenU2C_W _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

end Lvm6.CombinedCert
