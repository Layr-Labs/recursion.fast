import EVBatchMA

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps

/-- **Crown-jewel EV10 CC Soundness Bridge (`ccGIEV_runsO`)**:
from `OkAt c M (ccGo o B.Ti.lay ccbC gateC) pc` and `MiddleRep M B.Ti x o r`,
re-executes `whirPPQ2 (evBatch M (laneAt geo2 i2R) c0 r)` on `layOEV` returning `true`. -/
theorem ccGIEV_runsO {c : Ctx} {M : Mem} {B : V.TyBase6} (hB : V.staticOk6 B = true)
    {o : Lvm6.QR.EV.RideOutEV} {pc : Ptr}
    (hcc : OkAt c M (ccGo o B.Ti.lay ccbC gateC) pc) (hg : gateC.val M = 1)
    (hsh : OutShapeEV o) {x : Hdr} (hroot : RootLanesEV M x.h)
    {c0 : StackClaim6} (h0 : Claim0AtEV M c0)
    {r : StackClaim6 × List StackClaim6} (hmid : MiddleRep M B.Ti x o r) :
    QC.RunsO M layOEV (whirPPQ2 (evBatch M (laneAt geo2 i2R) c0 r)) (fun y => y = true) := by
  have hS := V.staticOk6_ok hB
  have hok : B.Ti.Ok := ⟨hS.lay, hS.one⟩
  -- Unpack `ccGo = ccPre >>= fun pr => ccGIEV ...`
  unfold ccGo at hcc
  obtain ⟨hP1, hP2⟩ := Dep.ok_bind' hcc
  set pr := (Dep.ccPre (outOfRideEV o) pc).1
  obtain ⟨hz, hone, htv⟩ := hs_ccPre_ev (c := c) (M := M) (outOfRideEV o) pc hP1.1
  set I := Dep.inpReal (outOfRideEV o) B.Ti.lay pr.1 pr.2.1 pr.2.2
  have hIaR : I.aRing = laneAt geo2 i2R := inpD_lanes_ev.1
  have hIa0 : I.aL 0 = a0EV := inpD_lanes_ev.2.1
  have hIa1 : I.aL 1 = a1EV := inpD_lanes_ev.2.2.1
  have hIa2 : I.aL 2 = a2EV := inpD_lanes_ev.2.2.2.1
  obtain ⟨hvs, ot, d, hvT, hvS, hr1⟩ := vals_ev hsh hz htv h0 hroot hmid
  obtain ⟨-, hma_batch⟩ := ma_ev h0 hmid
  set cl := evBatch M (laneAt geo2 i2R) c0 r
  -- Run `ccGIEV` step by step via `HsA`
  have hCC : HsA c M (ccGIEV I o.vT (o.d.enS.getD 64 pr.1) ccbC gateC) fun _ =>
      QC.RunsO M layOEV (whirPPQ2 cl) (fun y => y = true) := by
    refine Row.replayCC I o.vT (o.d.enS.getD 64 pr.1) ccbC gateC hg hIa0 hIa1 hIa2 cl ?_
    rw [hIaR]
    apply hsA_of_hs
    refine hs_mono (hs_frobPhaseGen_val P17.gRing o.vT (o.d.enS.getD 64 pr.1) I.vs
      (laneAt geo2 i2R) gateC (treeBitClaim ot).pt (treeBitClaim ot).om (treeBitClaim ot).v
      (spBitClaim d).pt (spBitClaim d).om (spBitClaim d).v (c0 :: r.2) hvT hvS hvs) fun fp ⟨hfp_eq, hfp_val⟩ => ?_
    have hfp_lam : ev2 M fp.lam = ev2 M (ld2 (laneAt geo2 i2R + 92)) := by rw [hfp_eq]; rfl
    have hcl_val : ev2 M fp.batchVal = cl.2 := by
      rw [hfp_val, ← hr1]; rfl
    have hclaims : List.Forall₂ (fun G c' => QC.ClaimAt (· = M) c' G)
        (Dep.claimGsEV I fp) (placeCFrob r.1 (c0 :: r.2)) := by
      rw [hfp_eq]
      exact claimsAt_ev hok hS.tyLay hS.node.regCom hS.node.regKs hz hone hsh h0 hmid fp.frobVal fp.batchVal
    exact Row.batchBase I fp (placeCFrob r.1 (c0 :: r.2)) (ev2 M (ld2 (laneAt geo2 i2R + 92)))
      hclaims hfp_lam hma_batch hcl_val
  exact hCC (pc.adv (Dep.ccPre (outOfRideEV o) pc).2) hP2.1 hP2.2

end Lvm6.Node2.EV.CCHar
