/-
  Stage 2D (`EV-HPQ2 + FROB6`): Cycle-free LoopIR definitions for `rideGFEV`, `RideOutEV`,
  and `rideGFEV_congr` (exact match to `tools/ProbeEVExport.lean:148-273`).
  HAR (`rideHar_EV`) and cell-shape (`hsA_rideGFEV_shape`) live in `Lvm6QRideFrobEV`.
-/
import Lvm6QRideHTop
import Lvm6QRideFrob6

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace Lvm6.QR.EV

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK Lvm6.QR
open Lvm6 (Item rep rnd)
open Lvm6.QRideFrob6 (treeEndFrobGK spEndFrobEndG)

/-- EV10 rider end items (`.spEnd` emits `[.E 1]` for `v_sp`, matching `Lvm6.K.RideP.EV.endItemsEV`). -/
def endItemsEVD : Ride.Rider → List Item
  | .spEnd => [.E 1]
  | r => RideP.endItems r

/-! ## 1. EV10 Layer-23 Gadgets and `rideGFEV` (exact `ProbeEVExport` LoopIR) -/

def roundItemsNEV (P : List Ride.Stretch) (L h cnt : ℕ) : List Item :=
  (RideP.startsAt P L h).map (fun _ ↦ .G 1) ++
    (rnd (cnt - 1) 2 ++ (RideP.endingAt P L h).flatMap (fun s ↦ endItemsEVD s.r))

def roundsItemsHEV (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) : List Item :=
  (List.range 9).flatMap fun h ↦ roundItemsNEV P L h (RideP.cntR kd P L h)

def endsGEV {τ : Type} (DG : DriverG τ) (z : C2) (actsC : List (Ride.Rider × C2)) :
    List Ride.Stretch → ℕ → C2 → StC τ → Cell → BM (C2 × StC τ)
  | [], _, cC, stC, _ => pure (cC, stC)
  | s :: ss, a, cC, stC, gate =>
    DG.endG s.r (stC.pts s.r) stC.d a gate >>= fun ed ↦
    g2Mul (muOfC z actsC s.r) ed.1 cC >>= fun c' ↦
    endsGEV DG z actsC ss (layEnd (endItemsEVD s.r) a) c' { stC with d := ed.2 } gate

def roundGNEV {τ : Type} (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L h cnt a : ℕ) (cC : C2)
    (actsC : List (Ride.Rider × C2)) (stC : StC τ) (gate : Cell) :
    BM (C2 × C2 × List (Ride.Rider × C2) × StC τ) :=
  joinsG DG z stC (RideP.startsAt P L h) a cC actsC >>= fun ja ↦
  let a1 := a + 10 * (RideP.startsAt P L h).length
  hostRoundG cnt a1 ja.1 >>= fun rc ↦
  endsGEV DG z ja.2 (RideP.endingAt P L h) (a1 + hostLanes cnt) rc.2 (bindPtC P L h rc.1 stC) gate >>= fun ec ↦
  pure (rc.1, ec.1, ja.2, ec.2)

def roundsGNEV {τ : Type} (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    List ℕ → ℕ → C2 → List (Ride.Rider × C2) → StC τ → Cell →
      BM (List C2 × C2 × List (Ride.Rider × C2) × StC τ)
  | [], _, cC, actsC, stC, _ => pure ([], cC, actsC, stC)
  | h :: hs, a, cC, actsC, stC, gate =>
    roundGNEV DG z P L h (cnt h) a cC actsC stC gate >>= fun r ↦
    roundsGNEV DG z P L cnt hs (layEnd (roundItemsNEV P L h (cnt h)) a) r.2.1 r.2.2.1 r.2.2.2 gate >>= fun res ↦
    pure (r.1 :: res.1, res.2)

def layBodyRHEV {τ : Type} (DG : DriverG τ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L q : ℕ)
    (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2) (lnG : List C2 → BM (List C2)) (stC : StC τ) :
    BM (ClaimC × StC τ) :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let r := layEnd (roundsItemsHEV kd P L) (lC κ q)
  let m := (RideP.inflightAt P L).length
  let m0 := ld2 r
  let m1 := ld2 (r + 2)
  let bsC := (List.range m).map fun j ↦ ld2 (r + 2 * 2 + 2 * j)
  let β := ld2 (layEnd [.E (2 + m)] r + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z L fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  QK.hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  roundsGNEV DG z P L (RideP.cntR kd P L) (List.range 9) (lC κ q) vp.1 [] stC gate >>= fun rr ↦
  lnG (rr.1.take 6) >>= fun W ↦
  bsumPG z rr.2.2.1 9 rr.1 (RideP.inflightAt P L) bsC rr.2.1 >>= fun v ↦
  pivotG z one kap m0 m1 β v W (rr.1.drop 6) >>= fun pv ↦
  pure (⟨pv.2, mu', vp.2, .ot (rr.1.take 6) pv.1⟩,
    { rr.2.2.2 with held := heldUpd (RideP.inflightAt P L) bsC rr.2.2.2.held })

def layer23EV {τ : Type} (DG : DriverG τ) (q : ℕ) (claim : ClaimC) (gate : Cell) (stC : StC τ) :
    BM (ClaimC × StC τ) :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦
  match claim.w with
  | .ot a B =>
    if a.length = 6 then
      halvesG z one a >>= fun t ↦ eqHalvesG z t.1 t.2 >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyRHEV DG Ride.kdH Ride.PH 18 23 q claim gate z one fs (ltLanesG z one B t.1 t.2) stC
    else failG claim one gate >>= fun cl ↦ pure (cl, stC)
  | _ => failG claim one gate >>= fun cl ↦ pure (cl, stC)

/-- **EV10 end gadgets**: identical to `endRG` on 10/11 riders (note `linkEndG` already uses
`Lvm6.nodeB - 1 = 2964`), and swaps `.spEnd` to `spEndFrobEndG` (`[.E 1]`, storing `om ++ [v]`). -/
def endRGEV (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ)
    (z one : C2) (r : Ride.Rider) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  match r with
  | .spEnd =>
    spEndFrobEndG z one ptC dC.cl a gate >>= fun o ↦
    pure (o.1, { dC with enϱ := o.2.ϱ, enPt := o.2.pt, enS := o.2.om ++ [o.2.v] })
  | _ => endRG Ti pubC ain yIn own ownY aw z one r ptC dC a gate

def drvGEV (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ)
    (z one : C2) : DriverG RStC :=
  ⟨fun r dC _ ↦ startRG z one r dC, endRGEV Ti pubC ain yIn own ownY aw z one⟩

/-- EV10 tree+riders circuit output: `tree` (with `enPt` of len 22, `enS = om` of len 64),
`vT` (tree end scalar), and `d : RStC` (with `d.enS = om_sp ++ [v_sp]` of len 65). -/
structure RideOutEV where
  tree : TreeOutC
  vT : C2
  d : RStC

/-- **EV10 tree+riders LoopIR gadget** (layers `0..22` via `laysRGK`, layer 23 via `layer23EV`,
tree input end via `treeEndFrobGK 18`). -/
def rideGFEV (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (a : ℕ)
    (gate : Cell) : BM RideOutEV :=
  let q0 := layEnd (headItems 18) a
  let q1 := layEnd (Ride.itemsOf RideP.preE) q0
  let q23 := layEnd ((List.range 23).flatMap (RideP.hostItemsRK Ride.kdH Ride.PH 18)) q1
  let qEnd := layEnd ([.E 47, .G 6] ++ rep 14 (rnd 2 2) ++ roundsItemsHEV Ride.kdH Ride.PH 23 ++ [.E 2, .G 2]) q23
  treeHeadG 18 a >>= fun hd ↦
  g2Zero hd.u >>= fun z ↦ g2One z >>= fun one ↦
  preG q0 z >>= fun d0 ↦
  let dg := drvGEV Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) z one
  laysRGK dg Ride.kdH Ride.PH 18 (List.range 23) q1
    (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩ gate >>= fun o22 ↦
  layer23EV dg q23 o22.1 gate o22.2 >>= fun o ↦
  if o.2.d.wired = true ∧ endB (Ride.kdH 23) o.1.w = true then
    treeEndFrobGK 18 qEnd o.1 gate >>= fun en ↦
    pure ⟨⟨hd.δ, hd.ρ, hd.dd, hd.u, en.pt, en.om⟩, en.v, o.2.d⟩
  else failE ⟨⟨hd.δ, hd.ρ, hd.dd, hd.u, [], []⟩, z, o.2.d⟩ one gate


theorem rideGFEV_congr {Ti Ti' : Ty.TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs) :
    rideGFEV Ti = rideGFEV Ti' := by
  have hw : wireEndG Ti = wireEndG Ti' := by
    funext pubC ain yIn own ownY aw z one ptC dC a gate
    simp only [wireEndG, Lvm6.QD.pubBase, Lvm6.QD.onesOf, h, Lvm6.QD.qacc6]
  have he : endRGEV Ti = endRGEV Ti' := by
    funext pubC ain yIn own ownY aw z one r ptC dC a gate
    cases r <;> simp only [endRGEV, endRG, hw]
  funext pubC ain yIn own ownY a gate
  simp only [rideGFEV, drvGEV, he]



end Lvm6.QR.EV
