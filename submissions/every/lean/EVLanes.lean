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

theorem inpD_lanes_ev :
    Dep.inpD.aRing = laneAt geo2 i2R ∧
    Dep.inpD.aL 0 = a0EV ∧
    Dep.inpD.aL 1 = a1EV ∧
    Dep.inpD.aL 2 = a2EV ∧
    frobStartEV = laneAt geo2 i2R := by
  have r : Dep.inpD.aRing = 12959 := by decide +kernel
  exact ⟨r.trans allPositionsEV.2.2.2.2.1.symm, inputStarts.1,inputStarts.2.1,inputStarts.2.2,
    endTreeEV.trans allPositionsEV.2.2.2.2.1.symm⟩

end Lvm6.Node2.EV.CCHar
