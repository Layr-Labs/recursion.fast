import EVFrames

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

private theorem shapeGen {c : Ctx} {M : Mem} (T : Ty.TInst6) (P : ℕ → Cell)
    (A : List C2) (y : C2) (X : List C2) (z : C2) (a : ℕ) (g : Cell) (hg : g.val M = 1) :
    HsA c M (Lvm6.QR.EV.rideGFEV T P A y X z a g) OutShapeEV := by
  intro p hp hq
  have h := Lvm6.QR.EV.hsA_rideGFEV_shape T P A y X z a g c M hg p hp hq
  exact ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem applyShape {c : Ctx} {M : Mem} {m : BM Lvm6.QR.EV.RideOutEV} {p : Ptr}
    (hm : HsA c M m OutShapeEV) (ho : OkAt c M m p) : OutShapeEV (m p).1 :=
  hm p ho.1 ho.2

theorem outShapeEV_n6 {c : Ctx} {M : Mem} {lay : Lvm.Typed.Lay}
    (hOk : OkAt c M (famQ6 lay) ⟨nK, 0⟩) (hg : gateC.val M = 1) :
    OutShapeEV (n6 lay ⟨nK, 0⟩).1 :=
  applyShape (m := n6 lay) (shapeGen (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC
    Lvm6.Node2.aTree2 gateC hg) (famQ6_parts hOk).1

end Lvm6.Node2.EV.CCHar
