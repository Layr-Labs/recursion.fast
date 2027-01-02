-- Stage 2D (EV-HPQ2 + FROB6): `hdec` on the deployed circuit directly via `EVCCHar.physicalAtFamily`.
import EVCCHar
import Lvm6NodeTailHP
import Lvm6NodeSlots
import Lvm6QLinkP17

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters Lvm.QSig Lvm.QLink LeanVM.Protocol
open Multiproof.SmallCaps

local notation "πW" ws => reassemble6 P6 (semanticTrace ws)

private theorem powLanes_of_powOK {P : List PE6} {ws : List Word} (stream : streamOkL6 P = true)
    (size : hashedLen6 P ≤ 8 * ws.length) (h : PowOK6 P (decode6 P ws)) : PowLanes6 P ws := by
  intro i hi st g hk
  have checked := h i hi st g hk
  have ha := aOf_lanes6 stream size hi
  have hb := ansLane6_bound stream size (e := i) hi
  have len : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]
    omega
  have answer := Lvm.QLink.u64At_digest len ha (k := 2) (by decide)
  rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 P i) (n := 4) (l := 2)
    (by decide) (by omega)] at answer
  change Lvm6.Q.powLane (aOf (decode6 P ws) i) = _ at answer
  rw [Lvm6.Q.powOK, answer, decide_eq_true_eq] at checked
  exact checked

private theorem rawStreamSize : hashedLen6 P6 = 403112 := Lvm6.Plan2.blocks_P2.1

private theorem canonicalPowLanes {ws : List Word} (enough : hashedLen6 P6 ≤ 8 * ws.length)
    (h : PowLanes6 P6 ws) : PowLanes6 P6 (canonicalWords ws) := by
  have hs : hashedLen6 signedPlan ≤ 8 * ws.length := by rwa [signedGeometry, ← rawStreamSize]
  have hp := Dep.signedPowOK hs h
  have hr : hashedLen6 Lvm6.Plan2.planP2 ≤ 8 * ws.length := by
    rw [← Lvm6.Plan2.plan2S_eq]
    exact enough
  have hc := canonicalWords_decode ws hs hr
  rw [← hc, ← Lvm6.Plan2.plan2S_eq] at hp
  exact powLanes_of_powOK streamOkP17 (by simpa using enough) hp

/-- **`hdec` from the node runs on the deployed EV10 circuit**, directly via `EVCCHar.physicalAtFamily`. -/
theorem dec_of_node_deployed {B : V.TyBase6} (hB : V.staticOk6 B = true) {L : Lvm.M3.Lay} (_hL : L = Ty.L6)
    {x : Hdr} {p : Column L.nuMain × Column L.nuRec} {ws : List Word} {N : ℕ} {vk : RecursionFast.Digest}
    (hOk : OkAt (ctxOf B.Ti.Q) (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p) (famQ6 B.Ti.lay) ⟨nK, 0⟩)
    (hin : QIn6 physicalPlan opensP17 lay6 ws (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p)) (hwl : ws.length = 2 ^ 16)
    (hinj : GInj N) (hN : (ctxOf B.Ti.Q).cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hfl : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigI.flag = 1)
    (hks : SigKSin sigI (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK, 0⟩)).1.1
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hfl' : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigIl.flag = 1)
    (hksL : SigKSinC sigIl (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK, 0⟩)).1.2.pa
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p))
    (hrows : PowRowsHold B.Ti.lay (B.Ti.zOf L (QD.pwOf B.Ti (hdrBytes x)) p.1 p.2))
    (hx : x.accIn.1.length = Ty.phiVarsE) (hacc : Ty.AccOkE B.Ti (V.accFix x)) :
    F6FT (fun _ ↦ Multiproof.SmallCaps2.vS2) (Lvm6.phasesFEV (V.inst6 B hB)) P17 vk
      (πW ws) (accOfV Multiproof.SmallCaps2.vS2 (πW ws) (semanticTrace ws)) = true := by
  set M := memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p with hMdef
  have hS := V.staticOk6_ok hB
  have hl := famQ6_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 P6 ≤ 8 * ws.length := by rw [rawStreamSize, hwl]; decide
  have physSize : hashedLen6 signedPlan ≤ 8 * ws.length := by rwa [signedGeometry, ← rawStreamSize]
  have rawSize : hashedLen6 Lvm6.Plan2.planP2 ≤ 8 * ws.length := by simpa only [← Lvm6.Plan2.plan2S_eq] using size
  have rawDecode : decode6 P6 (canonicalWords ws) = semanticTrace ws := by
    change decode6 Lvm6.Plan2.plan2S _ = _
    rw [Lvm6.Plan2.plan2S_eq]
    exact canonicalWords_decode ws physSize rawSize
  have cwSize : hashedLen6 P6 ≤ 8 * (canonicalWords ws).length := by simpa using size
  have hM : ∀ j < ws.length, M.k j = laneK ws j := fun j hj ↦ by
    have e := hin.stream j (by rw [hwl] at hj; exact hj)
    rwa [show lay6.sb + j = j by simp [lay6, sbC]] at e
  have memoryView := logicalMem_view hM (by rw [hwl]; decide)
  have hpow : PowLanes6 P6 ws := powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have work := canonicalPowLanes size hpow
  have linked : LinkOk6 P6 (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)) := by
    rw [rawDecode]
    change LinkOk6 Lvm6.Plan2.plan2S _ _
    rw [Lvm6.Plan2.plan2S_eq]
    exact hl.1.2.1
  have hdr : ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)) := by
    rw [rawDecode, signedChildHeader]
    unfold physicalTrace
    rw [← physicalPlan_eq]
    exact hl.2.1
  have prefixCells : ∀ j < 114, M.k (lay6.sb + j) = laneK (canonicalWords ws) j := by
    intro j hj
    have bound : j < (canonicalWords ws).length := by rw [canonicalWords_length, hwl]; omega
    have equality := memoryView j bound
    change M.k (physicalWord j) = _ at equality
    rw [wordBeforeOpenings (by omega)] at equality
    simpa [lay6, sbC] using equality
  have hg : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [show M.k (pbC + 1) = 1 from hfl]
    rfl
  have hz : M.k zC = 0 := by
    show (B.Ti.lay.cst? zC).getD _ = 0
    simp [Lvm.Typed.Lay.cst?, hS.node.cst]
  have hprom := Hdr.promise_pub (hS.node.pub : PubCells B.Ti) L x p hx hacc
  rw [← rawDecode]
  exact (Lvm6.Node2.EV.CCHar.physicalAtFamily cwSize work memoryView B hB vk hg linked hdr.1
    prefixCells hz hOk hprom).1

end Lvm6.Node.Fin

#print axioms Lvm6.Node.Fin.dec_of_node_deployed
