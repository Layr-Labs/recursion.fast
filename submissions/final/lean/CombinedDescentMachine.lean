import DPackBFront
import CombinedBudget
import Subfield32GlueXBClose

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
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

theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExT (schemeBU Φ vk P₂' ok₂') (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadT L) (hp : Lvm6.Subfield32.Deployed.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h)
    (hgw : Lvm6.Subfield32.Deployed.PackB.GWB cl h) :
    Inv (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M ∧
      (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  have hFull : ¬ Lvm.FS.Bad L := fun h => hBad (Or.inl h)
  have hNodup : (L.map logicalAnswer).Nodup := Classical.byContradiction fun h => hBad (Or.inr (Or.inl h))
  obtain ⟨hc, hcm, hfor⟩ := front_histBT Φ vk P₂' ok₂' hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC (c := c) hNodup hπ hexp hM hDom.2.1 hDom.2.2 (notStateHit_of_notBad6 hFull)
  have hszF : 67108864 ≤ (frontStBC (extractorInput c π L)).M.size := by
    rw [frontStBC, size_sem, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [XB.mem6B]; omega
  have hnodup : (fillTabBC.map fun e => e.2.2).Nodup := by
    rw [fillTabBC_facts.2.1]; exact fill_okB.2.1
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTabBC _ m1 hszF
    fillTabBC_facts.1 hnodup
  have hnotin : ∀ {y : Nat}, (y < 33554432 ∨ 67108864 ≤ y) → y ∉ fillTabBC.map fun e => e.2.2 := fun hy => by
    rw [fillTabBC_facts.2.1]; exact XB.notin_dstsB hy
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillStBC c π L).M y = rd (frontStBC (extractorInput c π L)).M y := fun y hy hy' =>
    f2 y hy (hnotin hy')
  have hRows : RowsDB (fillStBC c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (XB.capB raw i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBB i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          norm_num [wBB]
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : Lvm6.Subfield32.XB.PackB.Seg (fillStBC c π L).M h :=
    Lvm6.Subfield32.XB.PackB.seg_of (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.PackB.start_offset hfor h1
  rw [hN] at hs
  have hsz : 2 ^ 32 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hMach := Lvm6.Subfield32.XB.PackB.machine (extractorInput c π L).toArray FDep XGB.cellsOK (fillStBC c π L) f3 hsz _ _
    (Lvm6.Subfield32.XB.PackB.front_heap hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := Lvm6.Subfield32.XB.PackB.chain _ (Lvm6.Subfield32.XB.PackB.Lv FDep) 100 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.PackB.fin_out (Lvm6.Subfield32.XB.PackB.Lv FDep 0) rfl rfl (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)
  rw [Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (Lvm6.Subfield32.XB.PackB.descend FDep) (fillStBC c π L) := by
    simp only [preOutBC, Lvm6.CombinedCert.descBcC, Lvm6.Subfield32.XB.PackB.filled, semXIR_seq, fillStBC, frontStBC]
  rw [hpre, Lvm6.Subfield32.XB.PackB.descend, show ∀ I Lv fin s, semXIR I (Lvm6.Subfield32.Desc.descX6 Lv fin) s = semXIR I fin (Lvm6.Subfield32.XGB.lvRun I Lv s 3) from fun _ _ _ _ => by simp only [Lvm6.Subfield32.Desc.descX6, semXIR_seq, Lvm6.Subfield32.XGB.lvRun]]
  exact ⟨y1, y2, y3⟩

end Lvm6.CombinedCert
