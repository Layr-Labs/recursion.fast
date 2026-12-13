import Subfield32Budget
import CompactBCert
set_option autoImplicit false
set_option maxRecDepth 500000
namespace Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem wf_projectedReadMIR
  noLoop_projectedReadMIR outs_projectedReadMIR hasOut_projectedReadMIR cost_projectedReadMIR
  size_projectedReadMIR logicalAnswer ledger_slack)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB FrontSegB frontHeapB pick6_eq_decDB BackB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 schemeU scheme3 schemeBU ΦU K0 K1 K3 V3_off V3_v2 V3_on Ex3_off Ex3_on
  K3_ext_off K1_B SIU ExtU G6_of_ExtU accA exA Ex_hdrU hdrKey6_of_ExU shOf_take
  isBH isB isBH_take Rel_mono3 DD VScU3_not_isB VScU3_isB VSc6_isF VScU_not_isF refA
  esc_of_forall commitsIn_of_follows)
open Lvm6.VB (P₂ ok₂ SIB followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf K0_εB_eq)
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
    have hl : sizesBC.length = 10 := rfl
    rw [hl] at hf
    have hd := Lvm6.CombinedCert.descOkGBcC.cost t
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) t =
        cost frontAllBC t + (cost Lvm6.CombinedCert.descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 33 = 281466386776064 := by norm_num
    have h48b : (2 : Nat) ^ 48 - 2 ^ 44 = 263882790666240 := by norm_num
    rw [h48]
    rw [h48b] at hd
    generalize cost frontAllBC t = cf at hf ⊢
    generalize cost Lvm6.CombinedCert.descBcC t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBC t = 0 := outs_frontAllBC t
    simp only [decBOfC, outs, h0, Lvm6.CombinedCert.descOkGBcC.outs, outCap]
    omega

theorem sizeIR_decBC : sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) ≤ 784000 := by
  have hfill := sizeIR_cpsIR fillTabBC
  rw [fillTabBC_facts.2.2] at hfill
  have hdesc := Lvm6.Subfield32.descent_checked.2.2.2.2
  have hrec : sizeIR recoverPrefixB ≤ 29050 := by decide +kernel
  have hidx := sizeIR_selBC_le (idxIR4 bXB) 294 (fun pL => le_of_eq (sizeIR_idxIR4_eq pL)) sizesBC
  have hbody := sizeIR_selBC_le bodyIRBC 35386 sizeIR_bodyIRBC_le sizesBC
  have hl : sizesBC.length = 10 := rfl
  rw [hl] at hidx hbody
  have hout := sizeIR_nodeOutIRBC
  rw [decBOfC, frontAllBC, Lvm6.CombinedCert.descBcC, Lvm6.Subfield32.Desc.descBcC, fillIRBC,
    sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq]
  omega

theorem sizeU3C :
    (extXU3C DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)).body.size ≤ progCap := by
  refine sizeU3C_gen ?_
  have h1 := sizeIR_dec6_DD
  have h3 : sizeIR (.blk []) = 1 := rfl
  have h5 := Lvm6.CombinedCert.sizeIR_decBC
  generalize sizeIR (dec6 DD) = a at h1 ⊢
  generalize sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) = decb at h5 ⊢
  omega

theorem computesU3C (A : Digest → Digest → Signed → Bool) :
    Computes (extXU3C DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (EXU3C A DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU3C X.descOk6_FDep decOkG_nil Lvm6.CombinedCert.decOkBC_main c π L h1 h2 h3
  have hwf := wf_extIRU3C (wf_dec6 X.descOk6_FDep) decOkG_nil.wf Lvm6.CombinedCert.decOkBC_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU3C, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU3C, if_neg hS, ← edenU3C_W _ _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

end Lvm6.CombinedCert
