-- New for every H(0) (Δ6 step 4): the H(0) node theorem on the deployed H(0) guard (← `Lvm6NodeFinal`): the decision
-- `DecAtH` from the guard (`decAtH_deployed`), and S9′ at the deployed H(0) base (`Stmt.node6VH_final`) from S8′.
-- Δ6 swap: the leader modules named here as sources (`Lvm6NodeFinal`) were removed in the swap.
import Lvm6NodeFinDH
import Lvm6NodeVH
import Lvm6NodeFactsGH
import Lvm6NodeFinSH
import Lvm6NodeStmtRBH

/-!
# `node6VH` on the deployed H(0) circuit (Δ6 step 4)

* **`decAtH_deployed`** (← `decAt_deployed`): the decision `DecAtH` at V's phases of `inst6H base6H _`, from the
  H(0) guard, node mode, the header's point length and `rest6H`. The inputs of `dec_of_node_deployedH` come from the
  generic node lemmas (`Lvm6NodeFactsGPf`) at the H(0) slots (`slotsCoh6H`, `progTie6H`, `planFacts6H`), the rows
  from `segs_of_tgoodE` at `famQ6H`, `OutShape` from `outShape_n6H`.
* **`node6VH_final_of`** (← `node6V_final`): S9′ `Stmt.node6VH_final`, given S8′ `Stmt.layeredChild_accH` (the
  H(0) child's accumulator, `node6V_QH`'s one hypothesis that the leader proves as `layeredChild_acc`).
-/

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

/-- **The H(0) decision on the deployed H(0) circuit**: from the H(0) guard, node mode, the header's point length
and `rest6H`, the decision `DecAtH` at V's typed phase of the deployed instance, ring switching and V's opening. -/
theorem decAtH_deployed (h : guard6H = true) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (hx : x.accIn.1.length = Ty.phiVarsE) (hr : rest6H base6H (guard6H_ok h) x q) :
    DecAtH (V.typedV (inst6H base6H (guard6H_ok h))) ringPhase6 V.whirV base6H x q := by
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

/-- **S9′ at the deployed H(0) base, given S8′** (`node6V_final` at H(0)): from `Stmt.layeredChild_accH`, the
statement `Stmt.node6VH_final` holds. The node facts come from the generic node theorem (`nodeFacts6H_deployed`
with `planFacts6H`, `leafCopy6H`) and the decision from `decAtH_deployed`. -/
theorem node6VH_final_of (hacc : Stmt.layeredChild_accH) : Stmt.node6VH_final := by
  intro h
  have H := node6V_QH (V.typedV (inst6H base6H (guard6H_ok h))) ringPhase6 V.whirV
    (fun x q ↦ HdrWF P17H x ∧ rest6H base6H (guard6H_ok h) x q) trOfSH σOfS σlOfS hacc
    fun x q hb _ hr ↦ nodeFacts6H_deployed planFacts6H leafCopy6H _ _ _ h x q hb hr.2
      (decAtH_deployed h x q hb (hr.1.pt_len.trans (cdConsts_P17.1 : P17.phiVars = Ty.phiVarsE)) hr.2)
  intro vk c x q hwf hok hvk hg
  exact H vk c x q hwf hok hvk ⟨hg.1, hwf, hg.2⟩

end Lvm6.Node.Asm
