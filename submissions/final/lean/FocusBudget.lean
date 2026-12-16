-- Extractor obligations (`decOkBC_main`), `progCap` size bound (`sizeU4C`), and computation proof
-- (`computesU4C`) for the 3-branch compact extractor (`P17` fallback + `Pure-Leaf_16` + Dynamic-`pL` MCHG `A3b` Shape B).
import Subfield32Budget
import FocusCompact

set_option autoImplicit false
set_option maxRecDepth 500000

namespace Lvm6.CombinedCert

open Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (idxIR4TDyn wf_idxIR4TDyn idxIR4TDyn_eq_and_bounds)
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (capWB htB lvB occB zpB wBB bXB frontDB witOfB RowsDB HeapHoldsB)
open Lvm6.Cert (DD)
open scoped NNReal ENNReal

abbrev descBcC := Lvm6.Subfield32.Desc.descBcC

theorem descOkGBcC : XB.DescOkGB Lvm6.CombinedCert.descBcC := Lvm6.Subfield32.descent_ok

theorem decOkBC_main : DecOkBC (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) where
  wf := ⟨wf_frontAllBCDyn, Lvm6.CombinedCert.descOkGBcC.wf, wf_nodeOutIRBC⟩
  bounds c π L s hSz hq ht hInv hMem := by
    have hπ7 : π.size + 7 < 2 ^ 64 := sizeBC_lt hSz
    have hpL60 : posL π.size ≤ 2 ^ 60 := by
      have := hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
    let I := (extractorInput c π L).toArray
    have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
    have hpLRoom : pLSlot < s.M.size := by
      have : pLSlot < XB.mem6B := by unfold pLSlot denseBase XB.mem6B; decide
      omega
    obtain ⟨hM0, hz0, -, hPL0⟩ := dynPLIR_sem I s hInv hpLRoom hπ7 hI4
    let s0 := semXIR I dynPLIR s
    have hPL0v : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
    have hlog := log_le_input c π L
    have hszB : bXB + L.length + L.length ≤ s0.M.size := by
      change bXB + L.length + L.length ≤ (semXIR I dynPLIR s).M.size
      rw [hz0]; simp only [XB.mem6B, bXB, mpwX] at hMem ⊢; omega
    obtain ⟨-, hbIdx⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
      (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
      c π L rfl hq ht s0 hM0 hszB hPL0v
    let s1 := semXIR I (idxIR4TDyn bXB pLSlot) s0
    have hM1 : Inv s1.M := inv_sem I (wf_idxIR4TDyn bXB pLSlot) hM0
    have hz1 : s1.M.size = s.M.size := (size_sem ..).trans hz0
    let s2 := semXIR I recoverPrefixB s1
    have hM2 : Inv s2.M := inv_sem I wf_recoverPrefixB hM1
    have hz2 : s2.M.size = s.M.size := (size_sem ..).trans hz1
    obtain ⟨hM3, hz3, -, hPL3⟩ := dynPLIR_sem I s2 hM2 (by rw [hz2]; exact hpLRoom) hπ7 hI4
    let s3 := semXIR I dynPLIR s2
    have hPL3v : rd s3.M pLSlot = toWord (posL π.size) := by simpa [s3] using hPL3 pLSlot (by decide)
    let s4 := semXIR I resetDenseB s3
    have hM4 : Inv s4.M := inv_sem I wf_resetDenseB hM3
    have hsz4 : chEnd ≤ s4.M.size := by
      have : chEnd ≤ XB.mem6B := by decide
      have hz4 : s4.M.size = s.M.size := (size_sem ..).trans (hz3.trans hz2)
      omega
    have hPL4 : rd s4.M pLSlot = toWord (posL π.size) :=
      (resetHeapB I s3 pLSlot (by decide)).trans hPL3v
    have hmodel := virtualOf_model c π L s4 hSz.1 hM4 (resetScratchB I s3 hM3)
    have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
    have hcb := bounds_denseChainDyn c π L nChB tabBC htabLen hSz.1 hq ht s4 hmodel hsz4 hPL4
    rw [decBOfC, frontAllBCDyn, bodyIRBCDyn]
    exact ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _, hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _,
        boundsOk_of_noLoopT' noLoop_dynPLIR _, boundsOk_of_noLoopT' noLoop_resetDenseB _,
        hcb, boundsOk_of_noLoopT' noLoopT_readsIRBCDyn _⟩,
      boundsOk_of_noLoopT' Lvm6.CombinedCert.descOkGBcC.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBCDyn_le t
    have hd : cost Lvm6.CombinedCert.descBcC t ≤ 238000000000000 := by
      rw [Lvm6.Subfield32.Static.cost_fixed _ _
        ((Lvm6.Subfield32.Static.fixed_iff _).mp Lvm6.Subfield32.descent_checked.2.1)]
      exact Lvm6.Subfield32.descent_checked.2.2.2.1
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) t =
        cost frontAllBCDyn t + (cost Lvm6.CombinedCert.descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
    rw [h48]
    generalize cost frontAllBCDyn t = cf at hf ⊢
    generalize cost Lvm6.CombinedCert.descBcC t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBCDyn t = 0 := outs_frontAllBCDyn t
    simp only [decBOfC, outs, h0, Lvm6.CombinedCert.descOkGBcC.outs, outCap]
    omega

theorem sizeIR_nodeOutIRBC_tight : sizeIR nodeOutIRBC ≤ 100000 := by
  have hl := Multiproof.SmallCaps.size_emitLeft_tight
  have hlf := sizeIR_leftOutIR XB.leftSegLeaf tB6 XB.sBLeaf
  rw [XB.segSize_leftLeaf] at hlf
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 10 4) ≤ 100 := by decide
  have h3 : sizeIR (leafStmtIRConst 6 (toWord 131072)) ≤ 10500 := by
    refine (sizeIR_leafStmtIRConst 6 (toWord 131072)).trans ?_
    rw [sizeIR_leafStmtIR]; decide
  have hu1 := XB.sizeIR_unpackIR XB.tBA tB6
  have hu2 := XB.sizeIR_unpackIR XB.tBB tB6
  simp only [nodeOutIRBC, sizeIR, hu1, hu2, hlf]
  generalize sizeIR (emit6IR (toWord 1)) = a1 at h1 ⊢
  generalize sizeIR (tcp6IR 10 4) = a2 at h2 ⊢
  generalize sizeIR (leafStmtIRConst 6 (toWord 131072)) = a3 at h3 ⊢
  generalize sizeIR Multiproof.SmallCaps.emitLeftChild = al at hl ⊢
  omega

theorem sizeIR_decLeaf_tight : sizeIR Lvm6.Leaf.X.decLeaf ≤ 152000 := Lvm6.Leaf.X.sizeIR_decLeaf_le

theorem sizeIR_decBC : sizeIR (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) ≤ 571000 := by
  have h1 := sizeIR_frontAllBCDyn
  have h2 : sizeIR Lvm6.CombinedCert.descBcC ≤ 373000 := Lvm6.Subfield32.descent_checked.2.2.2.2
  have h3 := sizeIR_nodeOutIRBC_tight
  rw [decBOfC, sizeIR_seq, sizeIR_seq]
  generalize sizeIR frontAllBCDyn = a at h1 ⊢
  generalize sizeIR Lvm6.CombinedCert.descBcC = b at h2 ⊢
  generalize sizeIR nodeOutIRBC = c at h3 ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem sizeIR_descX6D_tight : sizeIR (descX6 (LvD FDep) finX) ≤ 143000 := by decide +kernel

theorem sizeIR_layeredOut_tight : sizeIR Multiproof.SmallCaps.layeredOut ≤ 95000 := by
  have hl := Multiproof.SmallCaps.size_emitLeft_tight
  simp only [Multiproof.SmallCaps.layeredOut, Multiproof.SmallCaps.layeredNodeOut, sizeIR_seq]
  change sizeIR (readAt rB6 6) +
    (sizeIR (emit6IR (toWord 1)) + (sizeIR (tcp6IR 12 4) + (sizeIR (leafStmtIR 8 7) +
      (sizeIR Multiproof.SmallCaps.emitLeftChild + sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) + 1) + 1) + 1) + 1 +
      sizeIR (leafOutIR nD treeColB6 treeStride6) + 1) + 1 ≤ 95000
  have h₀ : sizeIR (readAt rB6 6) = 3 := rfl
  have h₁ : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h₂ : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h₃ : sizeIR (leafStmtIR 8 7) ≤ 10500 := by rw [sizeIR_leafStmtIR]; decide
  have h₄ : sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) ≤ 100 := by decide
  have h₅ : sizeIR (leafOutIR nD treeColB6 treeStride6) ≤ 100 := by decide
  omega

theorem sizeIR_dec6F_DD_tight : sizeIR (dec6F DD) ≤ 312800 := by
  have hn : nCh6 P17 = 1043 := nCh6_P17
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

theorem sizeU4C :
    (extXU4C DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)).body.size ≤ progCap := by
  refine sizeU4C_gen ?_
  have h1 := sizeIR_dec6F_DD_tight
  have hL := sizeIR_decLeaf_tight
  have h5 := Lvm6.CombinedCert.sizeIR_decBC
  generalize sizeIR (dec6F DD) = a at h1 ⊢
  generalize sizeIR Lvm6.Leaf.X.decLeaf = dl at hL ⊢
  generalize sizeIR (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) = decb at h5 ⊢
  omega

theorem computesU4C (A : Digest → Digest → Signed → Bool) :
    Computes (extXU4C DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC))
      (EXU4C A DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU4C X.descOk6_FDep Lvm6.CombinedCert.decOkBC_main c π L h1 h2 h3
  have hwf := wf_extIRU4C (wf_dec6F X.descOk6_FDep) Lvm6.CombinedCert.decOkBC_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU4C, ite_eq_left hS, ite_eq_left ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU4C, ite_eq_right hS, ← edenU4C_W _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

end Lvm6.CombinedCert
#print axioms Lvm6.CombinedCert.computesU4C
#print axioms Lvm6.CombinedCert.sizeU4C
