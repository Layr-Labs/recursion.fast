-- New for M-c7f (C7 stage 2, final assembly item B4, groundwork): the stage-2 node circuit `famQ6_2` at its
-- pointers, the ride run's slots and header form, and the stage-2 header view, for `dec_of_node_deployed`'s
-- stage-2 form (`Fin.dec_fin` on `node6E2_har`).
import Lvm6Node2
import Lvm6NodeFin
import Lvm6NodeTailHH

/-!
# Stage 2's node circuit at its pointers (M-c7f, B4 groundwork)

* **`famQ6_2_parts`**: `famQ6_parts` for `famQ6_2` (`n6_2`, `layerLink2`, `Q_sig`, the `σ_leaf` copy, `ccGo2`).
* **`aTree2_eq`**, **`rideSlots_eq`**: `node6E2_har`'s slots `layItems (treeItemsR …) aTree2` are
  `Fin.dec_fin`'s `layItems rideItems2 aTree` (kernel).
* **`rideRun_hdr`**: the ride run at the node's cells is the ride run at the child's header (`TyIn`; as
  `Hdr.typedRun_hdr`).
* **`hdrOfV_eq`**: `hdrOfV vS2 = hdrOf6` (the header length is unchanged at stage 2).
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node2

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Node Lvm6.Node.Dep Lvm6.BF
open Lvm6.QK Lvm6.QR Lvm6.K Lvm6.KPack

/-- **The stage-2 families at their pointers** (`famQ6_parts` for `famQ6_2`). -/
theorem famQ6_2_parts {c : Ctx} {M : Mem} {lay : Lvm.Typed.Lay} {p : Ptr} (h : OkAt c M (famQ6_2 lay) p) :
    OkAt c M (n6_2 lay) p ∧ OkAt c M layerLink2 (pL2 lay p) ∧
      OkAt c M (Lvm6.Q.qsig6 sigI sigIl sbC) (pS2 lay p) ∧
      OkAt c M (Lvm6.QD.sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pY2 lay p) ∧
      OkAt c M (ccGo2 (outOfRide (n6_2 lay p).1) lay ccbC gateC) (pC2 lay p) := by
  obtain ⟨h1, h2⟩ := ok_bind' (m := n6_2 lay)
    (f := fun r ↦ famR2 >>= fun _ ↦ ccGo2 (outOfRide r) lay ccbC gateC) h
  obtain ⟨h3, h4⟩ := ok_bind' (m := famR2) (f := fun _ ↦ ccGo2 (outOfRide (n6_2 lay p).1) lay ccbC gateC) h2
  obtain ⟨h5, h6⟩ := ok_bind' (m := layerLink2) (f := fun _ ↦
    (Lvm6.Q.qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
      Lvm6.QD.sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := ok_bind' (m := Lvm6.Q.qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ Lvm6.QD.sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := ok_bind' (m := Lvm6.Q.qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

/-- Stage 2's tree lane is stage 1's (`partLane P17.commitPart`; kernel). -/
theorem aTree2_eq : aTree2 = Lvm6.Node.aTree := by
  decide +kernel

/-- **`node6E2_har`'s slots are `dec_fin`'s.** -/
theorem rideSlots_eq :
    layItems (RideP.treeItemsRK Lvm6.Ride.kdH Lvm6.Ride.PH 18 (Lvm6.Ride.itemsOf RideP.preE)) aTree2 =
    layItems Lvm6.Node.Split.rideItems2 Lvm6.Node.aTree := by
  rw [Lvm6.Node.Split.rideItems2_eq, aTree2_eq]

/-- **The ride run at the child's header** (`Hdr.typedRun_hdr`'s analogue). -/
theorem rideRun_hdr {M : Mem} {Ti : Lvm6.Ty.TInst6} {x : Hdr} {lay : List LEv}
    {P : K.TreeOut × Lvm6.TreeOut × List StackClaim6 → Prop} (hT : Lvm6.Node.Hdr.TyIn M Ti x)
    (hr : Runs M lay (RideP.rideProgK Lvm6.Ride.kdH Lvm6.Ride.PH Ti (fun y ↦ ((pubCOf Ti.lay y).val M).c₀)
      (ainC.map (ev2 M), ev2 M yInC) 18) P) :
    Runs M lay (RideP.rideProgK Lvm6.Ride.kdH Lvm6.Ride.PH Ti (Lvm6.QD.pwOf Ti (hdrBytes x)) (V.accFix x) 18) P := by
  rw [← hT.pw, ← hT.acc]
  exact hr

/-- The header length is unchanged at stage 2 (kernel). -/
theorem hdrLen_vS2 : V.hdrLen Multiproof.SmallCaps2.vS2 = V.hdrLen (toV P17) := by
  decide +kernel

/-- **`hdrOfV vS2 = hdrOf6`.** -/
theorem hdrOfV_eq (π : ByteArray) : hdrOfV Multiproof.SmallCaps2.vS2 π = Lvm6.Node.hdrOf6 π := by
  unfold hdrOfV Lvm6.Node.hdrOf6
  rw [hdrLen_vS2]

end Lvm6.Node2

#print axioms Lvm6.Node2.famQ6_2_parts
#print axioms Lvm6.Node2.rideSlots_eq
#print axioms Lvm6.Node2.rideRun_hdr
#print axioms Lvm6.Node2.hdrOfV_eq
