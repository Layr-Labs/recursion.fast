-- Extractor obligations (`decOkBC_main`), `progCap` size bound (`sizeU2C`), and computation proof
-- (`computesU2C`) for the 2-branch compact extractor (`P17` fallback + `CONV-CROWN-24` compact Shape B).
import Subfield32Budget
import CompactBCert

set_option autoImplicit false
set_option maxRecDepth 500000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB HeapHoldsB NDB)
open Lvm6.Cert (DD)
open scoped NNReal ENNReal

abbrev descBcC := Lvm6.Subfield32.Desc.descBcC

theorem descOkGBcC : XB.DescOkGB Lvm6.CombinedCert.descBcC := Lvm6.Subfield32.descent_ok

theorem decOkBC_main : DecOkBC (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) where
  wf := ⟨wf_frontAllBC, Lvm6.CombinedCert.descOkGBcC.wf, wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem := by
    have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I := (extractorInput c π L).toArray
    have hbIdx : BoundsOk I (extractorInput c π L).length (selBC (idxIR4 bXB) sizesBC) s :=
      bounds_selBC (idxIR4 bXB) c π L hπ64 sizesBC (fun n hn => (sizesBC_ok n hn).1)
        (fun pz hpz hsz s' hI' _ => by
          have hpzlt := sizeBC_lt hpz
          have hcnt : (I.getD (posL pz) 0).toNat ≤ (extractorInput c π L).length / 5 :=
            tape_count_le4 c π L (by rw [hsz]; rfl) ht
          exact boundsOk_of_safe (safe_idxIR4 _ _ (by unfold posL; omega) hcnt) (wf_idxIR4 ..) s' hI')
        s hInv hMem
    let s1 := semXIR I (selBC (idxIR4 bXB) sizesBC) s
    let s2 := semXIR I recoverPrefixB s1
    have v1 : Inv s1.M := inv_sem I (wf_selBC _ (fun pL => wf_idxIR4 _ pL) _) hInv
    have v2 : Inv s2.M := inv_sem I wf_recoverPrefixB v1
    have hMem2 : XB.mem6B ≤ s2.M.size := by simp only [s2, s1, size_sem]; exact hMem
    have hbBody : BoundsOk I (extractorInput c π L).length (selBC bodyIRBC sizesBC) s2 :=
      bounds_selBC bodyIRBC c π L hπ64 sizesBC (fun n hn => (sizesBC_ok n hn).1)
        (fun pz hpz hsz s' hI' hm' => by
          let s3 := semXIR I resetDenseB s'
          have v3 : Inv s3.M := inv_sem I wf_resetDenseB hI'
          have hsz3 : chEnd ≤ s3.M.size := by
            simp only [s3, size_sem]
            exact (show chEnd ≤ XB.mem6B by decide).trans hm'
          have henough : logicalFrontB ≤ π.size := by rw [hsz]; exact hpz.1
          have hmodel := virtualOf_model c π L s3 henough v3 (resetScratchB I s' hI')
          have hcb := bounds_denseChain c π L nChB tabBC henough hq ht s3 hmodel hsz3
          rw [hsz] at hcb
          rw [bodyIRBC]
          exact ⟨boundsOk_of_noLoopT' noLoop_resetDenseB _, hcb, boundsOk_of_noLoopT' (noLoopT_readsIRBC _) _⟩)
        s2 v2 hMem2
    rw [decBOfC, frontAllBC]
    exact ⟨⟨hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _, hbBody⟩,
      boundsOk_of_noLoopT' Lvm6.CombinedCert.descOkGBcC.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBC_le t
    have hl : sizesBC.length = 3 := rfl
    rw [hl] at hf
    have hd := Lvm6.CombinedCert.descOkGBcC.cost t
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) t =
        cost frontAllBC t + (cost Lvm6.CombinedCert.descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 35 = 281440616972288 := by norm_num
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

set_option maxHeartbeats 3000000 in
theorem sizeIR_nodeOutIRBC_tight : sizeIR nodeOutIRBC ≤ 95000 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem sizeIR_decBC : sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) ≤ 693000 := by
  have h1 : sizeIR frontAllBC ≤ 132000 := by decide +kernel
  have h2 : sizeIR Lvm6.CombinedCert.descBcC ≤ 465000 := Lvm6.Subfield32.descent_checked.2.2.2.2
  have h3 := sizeIR_nodeOutIRBC_tight
  rw [decBOfC, sizeIR_seq, sizeIR_seq]
  generalize sizeIR frontAllBC = a at h1 ⊢
  generalize sizeIR Lvm6.CombinedCert.descBcC = b at h2 ⊢
  generalize sizeIR nodeOutIRBC = c at h3 ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem sizeIR_descX6D_tight : sizeIR (descX6 (LvD FDep) finX) ≤ 185000 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sizeIR_layeredOut_tight : sizeIR Multiproof.SmallCaps.layeredOut ≤ 95000 := by decide +kernel

theorem sizeIR_dec6F_DD_tight : sizeIR (dec6F DD) ≤ 350000 := by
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
