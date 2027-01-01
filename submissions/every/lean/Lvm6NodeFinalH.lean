-- Wave 1A: the node theorem on the deployed Wave 1A guard (`decAtH_deployed`, `node6VH_final_of`).
import Lvm6NodeFinDH
import Lvm6NodeVH
import Lvm6NodeFactsGH
import Lvm6NodeFinSH
import Lvm6NodeStmtRBH

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6)
open Lvm6.Node.Dep Lvm6.V
open LeanVM.Parameters

/-- **The Wave 1A decision on the deployed Wave 1A circuit**. -/
theorem decAtH_deployed (h : guard6H = true) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (hx : x.accIn.1.length = Ty.phiVarsE) (hr : rest6H base6H (guard6H_ok h) x q) :
    DecAtH (inst6H base6H (guard6H_ok h)) V.whirV base6H x q := by
  have o := guard6H_ok h
  have oA := (staticOk6H_at base6H).mp o
  have hS := slotsCoh6H
  have hP := progTie6H
  have hF := planFacts6H
  unfold SlotsCoh6H at hS
  unfold ProgTie6H ProgTie at hP
  unfold PlanFacts6H at hF
  have hok : base6H.Ti.Ok := ⟨o.lay, o.one⟩
  have hg : TGoodE base6H.Ti L6 (QD.pwOf base6H.Ti (hdrBytes x)) (toPair q) := hr.2.1
  have hsg : SGood6At SP.contRows6H q := by
    have h1 := hr.1
    unfold SGood6H at h1
    exact h1
  have hrd := readdOkAt oA hg
  have hQ' : base6H.Ti.Q = Lvm.VF.toProgramF nK 0 (famQ6H base6H.Ti.lay) := hP
  have hOk := segs_of_tgoodE (famQ6H base6H.Ti.lay) nK 0 base6H.Ti L6 _ (toPair q) hQ'
    o.node.grd.wf o.node.grd.twinsOk o.node.grd.noE3 hok hrd hg
  have hfl := flag_cellAt oA q x hb
  have hgate : gateC.val (memTi base6H.Ti L6 (QD.pwOf base6H.Ti (hdrBytes x)) (toPair q)) = 1 := by
    show FE.ofK ((memTi base6H.Ti L6 (QD.pwOf base6H.Ti (hdrBytes x)) (toPair q)).k (pbC + 1)) = 1
    rw [hfl]
    rfl
  have hks := sigKSAt oA hS (pw := QD.pwOf base6H.Ti (hdrBytes x)) hsg
  have hbits := sigBitsBothAt oA hS hg
  have hin := qIn6At oA hS hg hF hfl
  have hProj := projectedLinksSlotsAt oA hS hg
  have hrows := powRowsAt oA hS hg
  rw [← hS.powL] at hrows
  exact Fin.decAtH_of_dec o x q (Fin.dec_of_node_deployedH o rfl hOk hin (wsOf_length _) (ginjAt o.asm)
    (le_max_left _ _) (le_max_right _ _) pow_inj1024G hfl hks.1 hbits.1 hfl hks.2 hbits.2 hProj hrows hx hr.2.2
    (Fin.outShape_n6H hOk hgate))

/-- **S9′ at the deployed Wave 1A base, given S8′**. -/
theorem node6VH_final_of (hacc : Stmt.layeredChild_accH) : Stmt.node6VH_final := by
  intro h
  have H := node6V_QH (inst6H base6H (guard6H_ok h)) V.whirV
    (fun x q ↦ HdrWF P17H x ∧ rest6H base6H (guard6H_ok h) x q) trOfSH σOfS σlOfS hacc
    fun x q hb _ hr ↦ nodeFacts6H_deployed planFacts6H leafCopy6H _ _ h x q hb hr.2
      (decAtH_deployed h x q hb (hr.1.pt_len.trans (cdConsts_P17.1 : P17.phiVars = Ty.phiVarsE)) hr.2)
  intro vk c x q hwf hok hvk hg
  exact H vk c x q hwf hok hvk ⟨hg.1, hwf, hg.2⟩

end Lvm6.Node.Asm
