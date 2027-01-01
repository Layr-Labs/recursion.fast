-- New for M-c5c (C7 stage 2, package 5, step 3): the stage-2 node circuit. Additive: `node6E`, `famQ6`, `progQ6`,
-- `progQ6F` (stage 1, the deployed chain `Lvm6NodeFinD` → `Solution`) are unchanged; the stage-2 generator entry is
-- `progQ6F_2` (= `progQ6_2`, `progQ6F_2_eq`).
import Lvm6QRideTop
import Lvm6QRideFrobEV
import Lvm6NodeBuildF
import Lvm6NodeLayF

/-!
# The stage-2 node circuit (`node6E2`, `famQ6_2`, `progQ6_2`, `progQ6F_2`)

* **Geometry** (`geo2`): stage 2's items `its2 = itemsOf stage2A` (`s61E ++ treeEA P2 preE ++ s65E ++ s66E`), the
  plan `plan2` (as `planOf P17` with `its2` for `sched6 P17`), the lanes `lanes2` (`walkA`, as `lanesD`). Indices:
  tree `i2T`, ring `i2R`, levels `i2Lev j`. The commit part is stage 1's, so `z₀`, `y₀` and the tree's first lane
  agree with stage 1's (build-time smoke checks, now removed).
* **`node6E2`** = `rideG` at `aTree2` (the tree hosting the sponge, link and typed riders); **`outOfRide`** reads
  the stage-1 output record `NodeOutE` off the riders' final cells, so `famR`, `ccPre`, `ccGI` are unchanged.
* **`inpReal2`**: CC's inputs with the ring and level lanes of `geo2` (`inpD2`).
* **`famQ6_2`**, **`progQ6_2`**, the fast twin **`progQ6F_2`** and **`progQ6F_2_eq`**.
* **`node6E2_har`**: `rideHar_kdH` at `aTree2`.
-/

set_option autoImplicit false

namespace Lvm6.Node2

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Node Lvm6.Node.Dep Lvm6.BF
open Lvm6.QK Lvm6.QR Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-! ## Stage 2's stream geometry -/

/-- **Stage 2's openings** (`opensP17` with `its2`: the same openings, at stage 2's plan indices). -/
abbrev opens2 : List Lvm6.Q.Open6Q := Lvm6.Q.opensP17

theorem opens2_def : opens2 = Lvm6.Q.opens6 Lvm6.PQ2Params17.lvPQ2 (its2.flatMap (Lvm6.Q.itOfs Lvm6.PQ2Params17.lvPQ2)) := rfl

/-- **Stage 2's signed plan** (`physicalPlan` with `plan2` and `opens2`: the trace as the circuit reads it). -/
def physicalPlan2 : List Lvm6.Q.PE6 := Multiproof.SmallCaps.signedFrom 0 plan2 opens2

theorem physicalPlan2_eq : physicalPlan2 = Multiproof.SmallCaps.physicalPlan := rfl

/-- **`Q_link` over stage 2's signed plan** (`layerLink` reads the child's stream at stage 1's plan indices). -/
def layerLink2 : BM Unit := Multiproof.Plan.linkProgram physicalPlan2 opens2 lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy at stage 2** (`famR` with `layerLink2`). -/
def famR2 : BM Unit :=
  layerLink2 >>= fun _ ↦ (Lvm6.Q.qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    Lvm6.QD.sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

/-- Stage 2's derived ring and level lanes over `inpD`. -/
def inpD2 : Inp :=
  { inpD with aRing := laneAt geo2 i2R, aLev := (List.range 3).map fun j ↦ laneAt geo2 (i2Lev j) }

/-- **CC's real inputs in stage 2**: `inpReal` with stage 2's ring and level lanes. -/
def inpReal2 (o : NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) : Inp :=
  { inpReal o lay z one tv with aRing := inpD2.aRing, aLev := inpD2.aLev }

/-! ## The node -/

variable {c : Ctx} {M : Mem}

/-- **The stage-2 node's HAR** (`rideHar_kdH` at `aTree2`). -/
theorem node6E2_har (Ti : Lvm6.Ty.TInst6) (hok : Ti.Ok) (hlay : Lvm6.QD.TyLayOk Ti) (pubC : ℕ → Cell)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = Lvm6.Ty.phiVarsE)
    (hown : own.length = Lvm6.Ty.phiVarsE) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6E2 Ti pubC ain yIn own ownY gate) fun o ↦
      Lvm6.QD.accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aAccRK Lvm6.Ride.kdH Lvm6.Ride.PH aTree2) 2) (o.d.accRxy.map (ev2 M))
          (scal M (aAccRK Lvm6.Ride.kdH Lvm6.Ride.PH aTree2 + 20) (Lvm6.Ty.phiVarsE + 1))
          (ev2 M (ld2 (aAccRK Lvm6.Ride.kdH Lvm6.Ride.PH aTree2 + 20 + 2 * (Lvm6.Ty.phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) ∧
      (Lvm6.Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems (Lvm6.K.RideP.EV.treeItemsRKEV Lvm6.Ride.kdH Lvm6.Ride.PH 18 (Lvm6.Ride.itemsOf RideP.preE)) aTree2)
          (Lvm6.K.RideP.EV.treeProgRKFrob Lvm6.Ride.kdH
            (Lvm6.K.RideP.EV.drvEV Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn)) Lvm6.Ride.PH 18)
          (Lvm6.QR.EV.RideRepEV M o)) :=
  Lvm6.QR.EV.rideHar_EV Ti hok hlay pubC ain yIn own ownY hain hown aTree2 gate c M hg

/-! ## The stage-2 node circuit -/

/-- CC on the node's output cells with stage 2's lanes. -/
def ccGo2 (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre (outOfRide r) >>= fun pr ↦
  ccGIEV (inpReal2 (outOfRide r) lay pr.1 pr.2.1 pr.2.2) r.vT (r.d.enS.getD 64 pr.1) B gate

/-- **The stage-2 node circuit**: `node6E2`, then `famR2`, then CC on the riders' output cells. -/
def famQ6_2 (lay : Lvm.Typed.Lay) : BM Unit :=
  node6E2 (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun r ↦ famR2 >>= fun _ ↦
    ccGo2 r lay ccbC gateC

/-- **The stage-2 program** on the layout `lay`. -/
def progQ6_2 (lay : Lvm.Typed.Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6_2 lay)

/-! ## The fast twin -/

/-- `ccGo2`'s twin. -/
def ccGoF2 (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPre (outOfRide r)) >>= fun pr ↦
  ccGIEVF (inpReal2 (outOfRide r) lay pr.1 pr.2.1 pr.2.2) r.vT (r.d.enS.getD 64 pr.1) B gate

theorem rep_ccGo2 (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) :
    Rep (ccGoF2 r lay B gate) (ccGo2 r lay B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_ccGIEV _ _ _ _ _

/-- `famQ6_2`'s twin. -/
def famQ6F_2 (lay : Lvm.Typed.Lay) : FM Unit :=
  rideGF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC aTree2 gateC >>= fun r ↦ lift famR2 >>= fun _ ↦
    ccGoF2 r lay ccbC gateC

theorem rep_famQ6_2 (lay : Lvm.Typed.Lay) : Rep (famQ6F_2 lay) (famQ6_2 lay) :=
  rep_bind (rep_rideG _ _ _ _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGo2 _ _ _ _

/-- **The stage-2 program, built fast** (the generator entry for the dump). -/
def progQ6F_2 (lay : Lvm.Typed.Lay) : Program := toProgramB nK 0 (famQ6F_2 lay)

/-- **It is the stage-2 program**, for every layout. -/
theorem progQ6F_2_eq (lay : Lvm.Typed.Lay) : progQ6F_2 lay = progQ6_2 lay :=
  toProgramB_eq (rep_famQ6_2 lay) nK 0

/-! ## The families' pointers in stage 2 (as `Lvm6NodeSlots`' `pL pS pY pC`, `Lvm6NodeLayF`'s `pSF`) -/

/-- `node6E2` at the deployed cells. -/
def n6_2 (lay : Lvm.Typed.Lay) : BM Lvm6.QR.EV.RideOutEV := node6E2 (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC

/-- `Q_link`'s pointer. -/
def pL2 (lay : Lvm.Typed.Lay) (p : Ptr) : Ptr := p.adv (n6_2 lay p).2

/-- `Q_sig`'s pointer. -/
def pS2 (lay : Lvm.Typed.Lay) (p : Ptr) : Ptr := (pL2 lay p).adv (layerLink2 (pL2 lay p)).2

/-- The `σ_leaf` copy's pointer. -/
def pY2 (lay : Lvm.Typed.Lay) (p : Ptr) : Ptr :=
  (pS2 lay p).adv ((Lvm6.Q.qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pS2 lay p)).2

/-- CC's pointer. -/
def pC2 (lay : Lvm.Typed.Lay) (p : Ptr) : Ptr := (pL2 lay p).adv (famR2 (pL2 lay p)).2

/-- `node6E2`'s twin, then `Q_link`. -/
def preSF2 (lay : Lvm.Typed.Lay) : FM Unit :=
  rideGF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC aTree2 gateC >>= fun _ ↦ lift layerLink2

/-- **`Q_sig`'s pointer in stage 2, fast.** -/
def pSF2 (lay : Lvm.Typed.Lay) (p : Ptr) : Ptr := (preSF2 lay ⟨p, #[], []⟩).2.p

theorem pSF2_eq (lay : Lvm.Typed.Lay) (p : Ptr) : pSF2 lay p = pS2 lay p := by
  have h1 : (rideGF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC aTree2 gateC ⟨p, #[], []⟩).2.p = pL2 lay p := by
    rw [rep_rideG, pushAll_p]
    rfl
  rw [pSF2, preSF2, bind_def, lift_snd_p, h1]
  rfl

end Lvm6.Node2

/-! ## Smoke checks (evaluated at build time; see `directions/M-c5c/STATUS.md`) -/

-- The tree's first lane: stage 1's `aTree`, stage 1's `laneAt geoD iT`, stage 2's `aTree2` (expected all equal).
-- Contiguity of the tree part in stage 2: the ring's lane and `layEnd` of the tree items from `aTree2`.
-- The commit part's lanes (z₀, y₀) in both stages; the wiring end's lane; A23's lane.
-- Ring and level lanes: stage 1, stage 2.
-- Stage 2's items and plan: items, plan entries, stream bytes (`bOff6` at the end), stage 1's for comparison.

#print axioms Lvm6.Node2.node6E2_har
#print axioms Lvm6.Node2.progQ6F_2_eq
#print axioms Lvm6.Node2.pSF2_eq
