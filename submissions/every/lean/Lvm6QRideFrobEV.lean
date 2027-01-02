/-
  Stage 2D (`EV-HPQ2 + FROB6`): LoopIR tree+riders gadget `rideGFEV` (exact match to
  `tools/ProbeEVExport.lean:148-273`), HAR theorem `rideHar_EV` re-executing
  `Lvm6.K.RideP.EV.treeProgRKFrob` on `EV.treeItemsRKEV`, and cell-shape theorem
  `hsA_rideGFEV_shape` (`treePt = 22`, `treeS = 64`, `FSpEV`, `FLk`, `FWi`, `FV`) + `rideGFEV_congr`.
-/
import Lvm6QRideEVDef
import Lvm6QRideFrob6
import Lvm6RideFrobEV

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace Lvm6.QR.EV

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK Lvm6.QR
open Lvm.Q1 (iotaPos eqAtG prodWG)
open Lvm.Typed (xVars yVars)
open Lvm6 (Item rep rnd)
open Lvm6.K.RideP (endItems)
open Lvm6.K.RideP.EV (endItemsEV drvEndEV drvEV treeProgRKFrob treeItemsRKEV hostItemsRKEV
  hostItemsRHEV roundItemsRHEV TreeOutFrob)
open Lvm6.QK.En.Frob6 (hs_treeWtG hs_spWtMultiG)
open Lvm6.QRideFrob6 (treeEndFrobOt treeEndFrobGK treeEndFrobGK_har spEndFrobEndG spEndFrobEndG_runs)

private theorem endItemsEVD_eq (r : Ride.Rider) : endItemsEVD r = endItemsEV r := by
  cases r <;> rfl

/-! ## 2. Layer `0..22` Equivalence (`.spEnd` never ends before layer 23) -/

theorem laysRK_kdH_23_noSpEnd : laysRK Ride.kdH Ride.PH .spEnd (List.range 23) = false := by
  decide +kernel

private theorem ends_flatMap_eq_of_no_spEnd : ∀ (ss : List Ride.Stretch),
    endsR .spEnd ss = false →
    ss.flatMap (fun s ↦ endItemsEV s.r) = ss.flatMap (fun s ↦ endItems s.r)
  | [], _ => rfl
  | s :: ss, h => by
    simp only [endsR, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [List.flatMap_cons]
    have h1 : endItemsEV s.r = endItems s.r := by
      cases hr : s.r <;> first | exact absurd hr h.1 | rfl
    rw [h1, ends_flatMap_eq_of_no_spEnd ss h.2]

private theorem hostItemsRKEV_eq_of_no_spEnd (L : ℕ) (h : layR Ride.kdH Ride.PH .spEnd L = false) :
    hostItemsRKEV Ride.kdH Ride.PH 18 L = RideP.hostItemsRK Ride.kdH Ride.PH 18 L := by
  unfold layR at h
  unfold hostItemsRKEV RideP.hostItemsRK
  cases hk : Ride.kdH L with
  | K =>
    rw [hk] at h; dsimp only at h ⊢
    unfold Lvm6.K.RideP.EV.hostItemsREV RideP.hostItemsR
    have hflat : ∀ (rs : List ℕ), roundsR Ride.PH .spEnd L rs = false →
        rs.flatMap (Lvm6.K.RideP.EV.roundItemsREV Ride.PH L) = rs.flatMap (RideP.roundItemsR Ride.PH L) := by
      intro rs hrs
      induction rs with
      | nil => rfl
      | cons r0 rs ih =>
        simp only [roundsR, List.any_cons, Bool.or_eq_false_iff] at hrs
        simp only [List.flatMap_cons, Lvm6.K.RideP.EV.roundItemsREV, RideP.roundItemsR,
          ends_flatMap_eq_of_no_spEnd _ hrs.1, ih hrs.2]
    split_ifs with hL0
    · rw [ite_eq_left hL0] at h; rw [hflat _ h]
    · rw [ite_eq_right hL0] at h; rw [hflat _ h]
  | H =>
    rw [hk] at h; dsimp only at h ⊢
    unfold hostItemsRHEV RideP.hostItemsRH
    have hflat : ∀ (rs : List ℕ), roundsR Ride.PH .spEnd L rs = false →
        rs.flatMap (roundItemsRHEV Ride.kdH Ride.PH L) = rs.flatMap (RideP.roundItemsRK Ride.kdH Ride.PH L) := by
      intro rs hrs
      induction rs with
      | nil => rfl
      | cons r0 rs ih =>
        simp only [roundsR, List.any_cons, Bool.or_eq_false_iff] at hrs
        simp only [List.flatMap_cons, roundItemsRHEV, RideP.roundItemsRK,
          ends_flatMap_eq_of_no_spEnd _ hrs.1, ih hrs.2]
    rw [hflat _ h]

theorem hostItemsRKEV_eq_23 :
    (List.range 23).flatMap (hostItemsRKEV Ride.kdH Ride.PH 18) =
      (List.range 23).flatMap (RideP.hostItemsRK Ride.kdH Ride.PH 18) := by
  have hall : ∀ L ∈ List.range 23, layR Ride.kdH Ride.PH .spEnd L = false := by
    have h := laysRK_kdH_23_noSpEnd
    unfold laysRK at h
    simpa only [List.any_eq_false, Bool.not_eq_true] using h
  have hcongr : ∀ (Ls : List ℕ), (∀ L ∈ Ls, layR Ride.kdH Ride.PH .spEnd L = false) →
      Ls.flatMap (hostItemsRKEV Ride.kdH Ride.PH 18) = Ls.flatMap (RideP.hostItemsRK Ride.kdH Ride.PH 18) := by
    intro Ls hLs
    induction Ls with
    | nil => rfl
    | cons L Ls ih =>
      simp only [List.flatMap_cons,
        hostItemsRKEV_eq_of_no_spEnd L (hLs L List.mem_cons_self),
        ih (fun L' hL' ↦ hLs L' (List.mem_cons_of_mem _ hL'))]
  exact hcongr (List.range 23) hall

theorem hostItemsRKEV_23 :
    hostItemsRKEV Ride.kdH Ride.PH 18 23 =
      [.E 47, .G 6] ++ rep 14 (rnd 2 2) ++ roundsItemsHEV Ride.kdH Ride.PH 23 ++ [.E 2, .G 2] := by
  have hk : Ride.kdH 23 = .H := rfl
  have hinf : (RideP.inflightAt Ride.PH 23).length = 0 := by decide
  unfold hostItemsRKEV
  rw [hk]
  unfold hostItemsRHEV roundsItemsHEV roundItemsNEV roundItemsRHEV
  rw [hinf]
  simp only [endItemsEVD_eq, List.append_assoc, List.cons_append, List.nil_append]

theorem treeItemsRKEV_split :
    treeItemsRKEV Ride.kdH Ride.PH 18 (Ride.itemsOf RideP.preE) =
      headItems 18 ++ (Ride.itemsOf RideP.preE ++
        ((List.range 23).flatMap (RideP.hostItemsRK Ride.kdH Ride.PH 18) ++
          (hostItemsRKEV Ride.kdH Ride.PH 18 23 ++ Lvm6.QK.En.Frob6.treeEndFrobItems))) := by
  have h24 : List.range 24 = List.range 23 ++ [23] := by decide
  unfold treeItemsRKEV headItems Lvm6.QK.En.Frob6.treeEndFrobItems
  rw [h24, List.flatMap_append, List.flatMap_singleton, hostItemsRKEV_eq_23]
  simp only [List.append_assoc]

private theorem endsG_eq_of_no_spEnd {τ : Type} {DG1 DG2 : DriverG τ}
    (he : ∀ r, r ≠ .spEnd → DG1.endG r = DG2.endG r) (z : C2) (actsC : List (Ride.Rider × C2)) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (stC : StC τ) (gate : Cell),
      endsR .spEnd ss = false →
      endsG DG1 z actsC ss a cC stC gate = endsG DG2 z actsC ss a cC stC gate
  | [], _, _, _, _, _ => rfl
  | s :: ss, a, cC, stC, gate, h => by
    simp only [endsR, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [endsG, he s.r h.1]
    congr 1; funext ed; congr 1; funext c'
    exact endsG_eq_of_no_spEnd he z actsC ss _ c' _ gate h.2

private theorem joinsG_eq_of_start {τ : Type} {DG1 DG2 : DriverG τ}
    (hs : DG1.startG = DG2.startG) (z : C2) (stC : StC τ) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)),
      joinsG DG1 z stC ss a cC actsC = joinsG DG2 z stC ss a cC actsC
  | [], _, _, _ => rfl
  | s :: ss, a, cC, actsC => by
    simp only [joinsG, hs]
    congr 1; funext _
    congr 1; funext _
    exact joinsG_eq_of_start hs z stC ss _ _ _

private theorem roundsG_eq_of_no_spEnd {τ : Type} {DG1 DG2 : DriverG τ}
    (hs : DG1.startG = DG2.startG) (he : ∀ r, r ≠ .spEnd → DG1.endG r = DG2.endG r)
    (z : C2) (P : List Ride.Stretch) (L : ℕ) :
    ∀ (rs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ) (gate : Cell),
      roundsR P .spEnd L rs = false →
      roundsG DG1 z P L rs a cC actsC stC gate = roundsG DG2 z P L rs a cC actsC stC gate
  | [], _, _, _, _, _, _ => rfl
  | h0 :: rs, a, cC, actsC, stC, gate, h => by
    simp only [roundsR, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [roundsG, roundG, joinsG_eq_of_start hs, endsG_eq_of_no_spEnd he _ _ _ _ _ _ _ h.1]
    congr 1; funext r
    congr 1
    exact roundsG_eq_of_no_spEnd hs he z P L rs _ _ _ _ gate h.2

private theorem roundsGN_eq_of_no_spEnd {τ : Type} {DG1 DG2 : DriverG τ}
    (hs : DG1.startG = DG2.startG) (he : ∀ r, r ≠ .spEnd → DG1.endG r = DG2.endG r)
    (z : C2) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (rs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ) (gate : Cell),
      roundsR P .spEnd L rs = false →
      roundsGN DG1 z P L cnt rs a cC actsC stC gate = roundsGN DG2 z P L cnt rs a cC actsC stC gate
  | [], _, _, _, _, _, _ => rfl
  | h0 :: rs, a, cC, actsC, stC, gate, h => by
    simp only [roundsR, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [roundsGN, roundGN, joinsG_eq_of_start hs, endsG_eq_of_no_spEnd he _ _ _ _ _ _ _ h.1]
    congr 1; funext r
    congr 1
    exact roundsGN_eq_of_no_spEnd hs he z P L cnt rs _ _ _ _ gate h.2

private theorem laysRGK_eq_of_no_spEnd {τ : Type} {DG1 DG2 : DriverG τ}
    (hs : DG1.startG = DG2.startG) (he : ∀ r, r ≠ .spEnd → DG1.endG r = DG2.endG r)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimC) (stC : StC τ) (gate : Cell),
      laysRK kd P .spEnd Ls = false →
      laysRGK DG1 kd P κ Ls q claim stC gate = laysRGK DG2 kd P κ Ls q claim stC gate
  | [], _, _, _, _, _ => rfl
  | L :: Ls, q, claim, stC, gate, h => by
    simp only [laysRK, List.any_cons, Bool.or_eq_false_iff] at h
    have hlay : layerRGK DG1 kd P κ L q claim gate stC = layerRGK DG2 kd P κ L q claim gate stC := by
      unfold layerRGK
      unfold layR at h
      cases hk : kd L with
      | K =>
        rw [hk] at h; dsimp only at h ⊢
        have hbody : ∀ z one fs dotG,
            layBodyR DG1 P κ L q claim gate z one fs dotG stC =
            layBodyR DG2 P κ L q claim gate z one fs dotG stC := by
          intro z one fs dotG
          unfold layBodyR roundsPart
          split_ifs with hL0
          · rw [ite_eq_left hL0] at h
            simp only [roundsG_eq_of_no_spEnd hs he _ _ _ _ _ _ _ _ _ h.1]
          · rw [ite_eq_right hL0] at h
            simp only [roundsG_eq_of_no_spEnd hs he _ _ _ _ _ _ _ _ _ h.1]
        unfold layerRG layWR
        cases claim.w <;> simp only [hbody]
      | H =>
        rw [hk] at h; dsimp only at h ⊢
        have hbody : ∀ z one fs lnG,
            layBodyRH DG1 kd P κ L q claim gate z one fs lnG stC =
            layBodyRH DG2 kd P κ L q claim gate z one fs lnG stC := by
          intro z one fs lnG
          unfold layBodyRH
          simp only [roundsGN_eq_of_no_spEnd hs he _ _ _ _ _ _ _ _ _ _ h.1]
        unfold layerRGH layWRH
        cases claim.w <;> simp only [hbody]
    simp only [laysRGK, hlay]
    congr 1; funext o
    exact laysRGK_eq_of_no_spEnd hs he kd P κ Ls _ o.1 o.2 gate h.2

private theorem ends_eq_of_no_spEnd {σ : Type} {D1 D2 : RideP.Driver σ}
    (he : ∀ r, r ≠ .spEnd → D1.endP r = D2.endP r) (acts : List (Ride.Rider × E2)) :
    ∀ (ss : List Ride.Stretch) (c : E2) (st : RideP.St σ),
      endsR .spEnd ss = false →
      RideP.ends D1 acts ss c st = RideP.ends D2 acts ss c st
  | [], _, _, _ => rfl
  | s :: ss, c, st, h => by
    simp only [endsR, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [RideP.ends, he s.r h.1]
    congr 1; funext ed
    exact ends_eq_of_no_spEnd he acts ss _ _ h.2

private theorem joins_eq_of_start {σ : Type} {D1 D2 : RideP.Driver σ}
    (hs : D1.start = D2.start) (st : RideP.St σ) :
    ∀ (ss : List Ride.Stretch) (c : E2) (acts : List (Ride.Rider × E2)),
      RideP.joins D1 st ss c acts = RideP.joins D2 st ss c acts
  | [], _, _ => rfl
  | s :: ss, c, acts => by
    simp only [RideP.joins, hs]
    congr 1; funext _
    exact joins_eq_of_start hs st ss _ _

private theorem rideRounds_eq_of_no_spEnd {σ : Type} {D1 D2 : RideP.Driver σ}
    (hs : D1.start = D2.start) (he : ∀ r, r ≠ .spEnd → D1.endP r = D2.endP r)
    (P : List Ride.Stretch) (L : ℕ) :
    ∀ (rs : List ℕ) (c : E2) (acts : List (Ride.Rider × E2)) (st : RideP.St σ),
      roundsR P .spEnd L rs = false →
      RideP.rideRounds D1 P L rs c acts st = RideP.rideRounds D2 P L rs c acts st
  | [], _, _, _, _ => rfl
  | h0 :: rs, c, acts, st, h => by
    simp only [roundsR, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [RideP.rideRounds, joins_eq_of_start hs]
    congr 1; funext ja; congr 1; funext msg; congr 1; funext x
    rw [ends_eq_of_no_spEnd he _ _ _ _ h.1]
    congr 1; funext ec
    congr 1
    exact rideRounds_eq_of_no_spEnd hs he P L rs _ _ _ h.2

private theorem rideRoundsN_eq_of_no_spEnd {σ : Type} {D1 D2 : RideP.Driver σ}
    (hs : D1.start = D2.start) (he : ∀ r, r ≠ .spEnd → D1.endP r = D2.endP r)
    (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (rs : List ℕ) (c : E2) (acts : List (Ride.Rider × E2)) (st : RideP.St σ),
      roundsR P .spEnd L rs = false →
      RideP.rideRoundsN D1 P L cnt rs c acts st = RideP.rideRoundsN D2 P L cnt rs c acts st
  | [], _, _, _, _ => rfl
  | h0 :: rs, c, acts, st, h => by
    simp only [roundsR, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [RideP.rideRoundsN, joins_eq_of_start hs]
    congr 1; funext ja; congr 1; funext msg; congr 1; funext x
    rw [ends_eq_of_no_spEnd he _ _ _ _ h.1]
    congr 1; funext ec
    congr 1
    exact rideRoundsN_eq_of_no_spEnd hs he P L cnt rs _ _ _ h.2

private theorem layersRKW_eq_of_no_spEnd {σ : Type} {D1 D2 : RideP.Driver σ}
    (hs : D1.start = D2.start) (he : ∀ r, r ≠ .spEnd → D1.endP r = D2.endP r)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    ∀ (Ls : List ℕ) (cl : KClaim E2) (st : RideP.St σ),
      laysRK kd P .spEnd Ls = false →
      layersRKW kd D1 P κ Ls cl st = layersRKW kd D2 P κ Ls cl st
  | [], _, _, _ => rfl
  | L :: Ls, cl, st, h => by
    simp only [laysRK, List.any_cons, Bool.or_eq_false_iff] at h
    have hlay : layerRKW kd D1 P κ L cl st = layerRKW kd D2 P κ L cl st := by
      unfold layerRKW
      unfold layR at h
      cases hk : kd L with
      | K =>
        rw [hk] at h; dsimp only at h ⊢
        unfold RideP.layerR
        congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
        split_ifs with hL0
        · rw [ite_eq_left hL0] at h
          rw [rideRounds_eq_of_no_spEnd hs he P L _ _ _ _ h.1]
        · rw [ite_eq_right hL0] at h
          rw [rideRounds_eq_of_no_spEnd hs he P L _ _ _ _ h.1]
      | H =>
        rw [hk] at h; dsimp only at h ⊢
        unfold layerRHW
        congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
        rw [rideRoundsN_eq_of_no_spEnd hs he P L _ _ _ _ _ h.1]
    simp only [layersRKW, hlay]
    congr 1; funext r
    exact layersRKW_eq_of_no_spEnd hs he kd P κ Ls r.1 r.2 h.2

/-! ## 3. EV10 Layer-23 HAR (`EndHypEV` -> `endsGEV` -> `roundGNEV` -> `roundsGNEV` -> `layBodyRHEV` -> `layer23EV`) -/

section Layer23HAR

variable {σ τ : Type} {c : Ctx} {M : Mem}

/-- `EndHyp` with EV10 end items (`endItemsEV`: `[.E 1]` on `.spEnd`, `endItems` otherwise). -/
def EndHypEV (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) (c : Ctx) (M : Mem) (Ok : Prop)
    (DC : Mem → τ → Prop) (gate : Cell) : Prop :=
  ∀ (r : Ride.Rider) (ptC : List C2) (dC : τ) (a : ℕ), DC M dC →
    HsA c M (DG.endG r ptC dC a gate) fun o ↦ DC M o.2 ∧ (Ok → ∀ d, DR M dC d →
      Runs M (layItems (endItemsEV r) a) (D.endP r (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ DR M o.2 res.2))

theorem drvGEV_end (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (pubC : ℕ → Cell) (ain : List C2)
    (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (aw : ℕ) {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) {gate : Cell} (hg : gate.val M = 1) :
    EndHypEV (drvEV Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
      (drvGEV Ti pubC ain yIn own ownY aw z one) RStRep c M (Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
      (DCw ain yIn own ownY aw) gate := by
  have hbase := drvG_end (c := c) (M := M) Ti hok hlay pubC ain yIn own ownY hain hown aw hz0 hone0 hg
  intro r ptC dC a hdc
  cases r with
  | spEnd =>
    show HsA c M (spEndFrobEndG z one ptC dC.cl a gate >>= fun o ↦
      pure (o.1, { dC with enϱ := o.2.ϱ, enPt := o.2.pt, enS := o.2.om ++ [o.2.v] })) _
    refine hsA_bind (spEndFrobEndG_runs hz0 hone0 hg ptC dC.cl a) fun o ho ↦ hsA_pure ?_
    refine ⟨keeps_DCw ⟨rfl, rfl⟩ hdc, fun _ d hd ↦ ?_⟩
    obtain ⟨rfl, hwok⟩ := hd
    show Runs M (layItems [.E 1] a) (Lvm6.QRideFrob6.spEndFrobDrv (RStV M dC).cl (ptC.map (ev2 M)) >>= fun ed ↦
      pure (ed.1, { RStV M dC with en := ⟨ed.2.ϱ, ed.2.pt, ed.2.om ++ [ed.2.v]⟩ })) _
    refine runs_bind' (l₂ := []) (List.append_nil _).symm (ho (RStV M dC).cl (claimRep_V M dC.cl))
      fun res ⟨h1, hϱ, hpt, hom, hv⟩ ↦ runs_pure ⟨h1, ?_, hwok⟩
    show RStV M { dC with enϱ := o.2.ϱ, enPt := o.2.pt, enS := o.2.om ++ [o.2.v] } =
      { RStV M dC with en := ⟨res.2.ϱ, res.2.pt, res.2.om ++ [res.2.v]⟩ }
    simp only [RStV, hϱ, hpt, List.map_append, hom, List.map_cons, List.map_nil, hv]
  | zc => exact hbase .zc ptC dC a hdc
  | wire => exact hbase .wire ptC dC a hdc
  | spL0 => exact hbase .spL0 ptC dC a hdc
  | spL1 => exact hbase .spL1 ptC dC a hdc
  | spL2 => exact hbase .spL2 ptC dC a hdc
  | spL3 => exact hbase .spL3 ptC dC a hdc
  | spL4 => exact hbase .spL4 ptC dC a hdc
  | spL5 => exact hbase .spL5 ptC dC a hdc
  | spOut => exact hbase .spOut ptC dC a hdc
  | link => exact hbase .link ptC dC a hdc

theorem endsGEV_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
    {DC : Mem → τ → Prop} {gate : Cell} (hz : ev2 M z = 0) (hEnd : EndHypEV D DG DR c M Ok DC gate)
    (actsC : List (Ride.Rider × C2)) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (stC : StC τ), DC M stC.d →
    HsA c M (endsGEV DG z actsC ss a cC stC gate) fun o ↦ DC M o.2.d ∧ (Ok → ∀ st, StRep DR M stC st →
      Runs M (layItems (ss.flatMap fun s ↦ endItemsEV s.r) a)
        (RideP.ends D (actsV M actsC) ss (ev2 M cC) st)
        (fun res ↦ ev2 M o.1 = res.1 ∧ StRep DR M o.2 res.2))
  | [], _, _, _, hdc => hsA_pure ⟨hdc, fun _ _ hst ↦ runs_pure ⟨rfl, hst⟩⟩
  | s :: ss, a, cC, stC, hdc => by
    simp only [endsGEV]
    refine hsA_bind (hEnd s.r (stC.pts s.r) stC.d a hdc) fun ed hed ↦
      hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun c' hc' ↦
      hsA_mono (endsGEV_runs D DG DR hz hEnd actsC ss _ c' { stC with d := ed.2 } hed.1) fun o ho ↦
        ⟨ho.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append]
    have hr := hed.2 hok st.d hst.1
    rw [hst.2.1 s.r] at hr
    simp only [RideP.ends]
    refine runs_bind hr fun res hres ↦ ?_
    have e : ev2 M cC + RideP.muOf (actsV M actsC) s.r * res.1 = ev2 M c' := by
      rw [hc', ev2_muOfC hz, hres.1, add_comm]
    rw [e]
    exact ho.2 hok { st with d := res.2 } ⟨hres.2, hst.2.1, hst.2.2⟩

private theorem lay_roundNEV (P : List Ride.Stretch) (L h a n : ℕ) (hn : n = 3 ∨ n = 4) :
    layItems (roundItemsNEV P L h n) a =
      layItems ((RideP.startsAt P L h).map fun _ ↦ (.G 1 : Item)) a ++
        (layItems (rnd (n - 1) 2) (a + 10 * (RideP.startsAt P L h).length) ++
          layItems ((RideP.endingAt P L h).flatMap fun s ↦ endItemsEV s.r)
            (a + 10 * (RideP.startsAt P L h).length + hostLanes n)) := by
  rw [roundItemsNEV, layItems_append, layEnd_G1, layItems_append]
  have h2 : layEnd (rnd (n - 1) 2) (a + 10 * (RideP.startsAt P L h).length) =
      a + 10 * (RideP.startsAt P L h).length + hostLanes n := by
    rcases hn with rfl | rfl <;> simp [rnd, layEnd, hostLanes]
  rw [h2]; simp only [endItemsEVD_eq]

theorem roundGNEV_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
    {DC : Mem → τ → Prop} {gate : Cell} (hz : ev2 M z = 0) (hStart : StartHyp D DG DR c M z)
    (hEnd : EndHypEV D DG DR c M Ok DC gate) (P : List Ride.Stretch) (L h n a : ℕ) (hn : n = 3 ∨ n = 4) (cC : C2)
    (actsC : List (Ride.Rider × C2)) (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (roundGNEV DG z P L h n a cC actsC stC gate) fun o ↦ DC M o.2.2.2.d ∧ (Ok → ∀ st, StRep DR M stC st →
      Runs M (layItems (roundItemsNEV P L h n) a) (oneRoundN D P L h n (ev2 M cC) (actsV M actsC) st)
        (fun res ↦ res.1 = ev2 M o.1 ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
          StRep DR M o.2.2.2 res.2.2.2)) := by
  unfold roundGNEV
  refine hsA_bind (hsA_of_hs (hs_forall fun st hst ↦
    joinsG_runs D DG DR hStart stC st hst (RideP.startsAt P L h) a cC actsC)) fun ja hja ↦ ?_
  refine hsA_bind (hsA_of_hs (hostRoundG_runs n _ hn ja.1)) fun rc hrc ↦ ?_
  refine hsA_bind (endsGEV_runs D DG DR hz hEnd ja.2 _ _ rc.2 (bindPtC P L h rc.1 stC) hdc) fun ec hec ↦
    hsA_pure ⟨hec.1, fun hok st hst ↦ ?_⟩
  rw [lay_roundNEV P L h a n hn]
  unfold oneRoundN
  refine runs_bind (hja st hst) fun jr hjr ↦ ?_
  rw [← hjr.1]
  refine runs_bind hrc fun mx hmx ↦ ?_
  rw [hmx.2, hmx.1, ← hjr.2]
  refine runs_bind' (l₂ := []) (List.append_nil _).symm
    (hec.2 hok _ (stRep_bindPt P L h rc.1 hst)) fun ecr hecr ↦ runs_pure ⟨rfl, hecr.1, rfl, hecr.2⟩

private theorem hsA_roundsGNEV_len (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ)
    (gate : Cell) : ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
      HsA c M (roundsGNEV DG z P L cnt hs a cC actsC stC gate) fun o ↦ o.1.length = hs.length
  | [], _, _, _, _ => hsA_pure rfl
  | h :: hs, a, cC, actsC, stC => by
    simp only [roundsGNEV]
    exact hsA_bindN fun r ↦ hsA_bind (hsA_roundsGNEV_len DG z P L cnt gate hs _ _ _ _) fun res hres ↦
      hsA_pure (by simp [hres])

theorem roundsGNEV_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
    {DC : Mem → τ → Prop} {gate : Cell} (hz : ev2 M z = 0) (hStart : StartHyp D DG DR c M z)
    (hEnd : EndHypEV D DG DR c M Ok DC gate) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ), (∀ h ∈ hs, cnt h = 3 ∨ cnt h = 4) →
    ∀ (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ), DC M stC.d →
    HsA c M (roundsGNEV DG z P L cnt hs a cC actsC stC gate) fun o ↦ DC M o.2.2.2.d ∧
      (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (hs.flatMap fun h ↦ roundItemsNEV P L h (cnt h)) a)
          (rideRoundsNP D P L cnt hs (ev2 M cC) (actsV M actsC) st)
          (fun res ↦ res.1 = o.1.map (ev2 M) ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
            StRep DR M o.2.2.2 res.2.2.2))
  | [], _, _, _, _, _, hdc => hsA_pure ⟨hdc, fun _ _ hst ↦ runs_pure ⟨rfl, rfl, rfl, hst⟩⟩
  | h :: hs, hc, a, cC, actsC, stC, hdc => by
    simp only [roundsGNEV]
    refine hsA_bind (roundGNEV_runs D DG DR hz hStart hEnd P L h (cnt h) a (hc h (by simp)) cC actsC stC hdc)
      fun r hr ↦ hsA_bind (roundsGNEV_runs D DG DR hz hStart hEnd P L cnt hs (fun h' hh ↦ hc h' (by simp [hh])) _
        r.2.1 r.2.2.1 r.2.2.2 hr.1) fun res hres ↦ hsA_pure ⟨hres.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append, rideRoundsNP_cons]
    refine runs_bind (hr.2 hok st hst) fun x hx ↦ ?_
    rw [← hx.2.1, ← hx.2.2.1]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm (hres.2 hok _ hx.2.2.2) fun y hy ↦
      runs_pure ⟨?_, hy.2.1, hy.2.2.1, hy.2.2.2⟩
    show x.1 :: y.1 = (r.1 :: res.1).map (ev2 M)
    rw [hx.1, hy.1]; rfl

theorem layBodyRHEV_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
    {DC : Mem → τ → Prop} {gate : Cell} (hStart : StartHyp D DG DR c M z)
    (hEnd : EndHypEV D DG DR c M Ok DC gate)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (hL : L < 24)
    (hcnt : ∀ h ∈ List.range 9, RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4)
    (q : ℕ) (claim : ClaimC) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) {one : C2}
    (hz0 : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (lnG : List C2 → BM (List C2))
    (hln : ∀ rz : List C2, rz.length = 6 → Hs c M (lnG rz) fun W ↦
      W.map (ev2 M) = (List.range 25).map (Lvm6.KH.laneW cl.weights (rz.map (ev2 M))))
    (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layBodyRHEV DG kd P κ L q claim gate z one fs lnG stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ OtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (hostItemsRHEV kd P κ L) q) (layerRHW D kd P κ L cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  obtain ⟨hv, hmu, hpt', hw⟩ := hrep
  have hz' := ev2_zero hz0
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]; rfl
  unfold layBodyRHEV
  refine hsA_bind (hsA_of_hs (hs_projG hz0 claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz0 L hL fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ L cl * sumF cl.mu = cl.value := by
    have h0 : e1.val M = claim.value.val M := by
      rw [he1'] at hE1
      calc e1.val M = (e1.val M + claim.value.val M) + claim.value.val M := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = claim.value.val M := by rw [hE1, zero_add]
    have h1 : ev2 M e1 = ev2 M claim.value := by simp only [ev2, h0]
    rw [iotaSF_tape κ L cl (by rw [← hpt', List.length_map, hpt]), ← hproj, ← hiota,
      ← hv, sumF_eq_sum, ← hmu, ← h1, he1, hsm, hz', zero_add, add_comm]
  refine hsA_bind (hsA_of_hs (hs_instG hz0 hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz0 _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and2 (eqRounds6_runs (c := c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp hvp ↦ ?_
  refine hsA_bind (hsA_and2 (roundsGNEV_runs D DG DR hz' hStart hEnd P L (RideP.cntR kd P L) (List.range 9) hcnt
    (lC κ q) vp.1 [] stC hdc) (hsA_roundsGNEV_len DG z P L _ gate (List.range 9) (lC κ q) vp.1 [] stC))
    fun rr hrr ↦ ?_
  have hrl : rr.1.length = 9 := by rw [hrr.2]; simp
  have h6 : (rr.1.take 6).length = 6 := by simp [hrl]
  have h3 : (rr.1.drop 6).length = 3 := by simp [hrl]
  refine hsA_bind (hsA_of_hs (hln _ h6)) fun W hW ↦ ?_
  have hWf : ∀ l < 25, ev2 M (W.getD l z) = Lvm6.KH.laneW cl.weights ((rr.1.take 6).map (ev2 M)) l :=
    fun l hl ↦ by rw [Lvm6.QK.ev2_getDz hW hz', Lvm6.QK.getD_map_range _ hl]
  refine hsA_bind (hsA_of_hs (hs_bsumPG hz' rr.2.2.1 9 rr.1 _ _ rr.2.1)) fun v hvs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_pivotG hz0 hone kap _ _ _ v W _ _ hWf h3)) fun pv ⟨hB, hv'⟩ ↦
    hsA_pure ⟨hrr.1.1, by show vp.2.length = κ - 4; rw [hvp.2, hpt], ⟨rr.1.take 6, pv.1, rfl, h6, ?_⟩,
      fun hok st hst ↦ ?_⟩
  · have := congrArg List.length hB; simpa using this
  let r := layEnd (roundsItemsHEV kd P L) (lC κ q)
  have e2m : scal M r 2 = [ev2 M (ld2 r), ev2 M (ld2 (r + 2))] := by simp [scal, List.range_succ]
  have hbs : ((List.range (RideP.inflightAt P L).length).map fun j ↦
      ld2 (r + 2 * 2 + 2 * j)).map (ev2 M) =
        scal M (r + 2 * 2) (RideP.inflightAt P L).length := by rw [List.map_map]; rfl
  have hkv : ev2 M kap = sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) := by
    rw [hkap, hz', zero_add, ← hmu', sumF_eq_sum]
  have hvp1 := hvp.1
  rw [hpt, hpt', hv0, hprod] at hvp1
  have hItemsEq : hostItemsRHEV kd P κ L =
      [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
        (roundsItemsHEV kd P L ++ ([.E (2 + (RideP.inflightAt P L).length)] ++ [.G 2])))) := by
    unfold hostItemsRHEV roundsItemsHEV roundItemsNEV roundItemsRHEV
    simp only [endItemsEVD_eq, List.cons_append, List.nil_append]
  rw [hItemsEq]
  simp only [layItems_append]
  unfold layerRHW
  refine runs_bind (runs_e2Reads' M 47 q) fun product hp ↦ ?_
  subst hp
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hvp1 fun vpr hvpr ↦ ?_
  rw [hvpr.1, hvpr.2, rideRoundsN_eq]
  refine runs_bind (hrr.1.2 hok st hst) fun x hx ↦ ?_
  rw [hx.1, ← hx.2.1, ← hx.2.2.1]
  unfold pivotRW
  rw [lay_E_add 2 (RideP.inflightAt P L).length]
  refine runs_bind' (List.append_assoc _ _ _) (runs_e2Reads' M 2 _) fun mm hm ↦ ?_
  subst hm
  refine runs_bind (runs_e2Reads' M _ _) fun bs hb ↦ ?_
  subst hb
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _) fun β hβ ↦ ?_
  subst hβ
  refine runs_pure ⟨⟨?_, hmu', rfl, ?_⟩, hx.2.2.2.1, hx.2.2.2.2.1, fun r' ↦ ?_⟩
  · show ev2 M pv.2 = _
    rw [hv', hvs, e2m, RideP.bsumP, ← hbs, ← List.map_drop]; rfl
  · show wOf M (.ot (rr.1.take 6) pv.1) = _
    dsimp only [Lvm6.KH.pivotClaim]
    rw [e2m, ← List.map_take, ← List.map_drop, wOf_ot, hB, hkv]
    unfold Lvm6.KH.pivotW prodWG
    refine congrArg linearTransposeF (List.map_congr_left fun j hj ↦ ?_)
    have hj' : j < 1600 := List.mem_range.mp hj
    have hz64 : j % 64 < 2 ^ ((rr.1.take 6).map (ev2 M)).length := by
      rw [List.length_map, h6]; exact Nat.mod_lt _ (by norm_num)
    rw [eqAtG, Lvm.E2V.eqKernelF_getD, ite_eq_left hz64, Lvm6.QK.getD_map_range _ (by omega)]; rfl
  · have hf : (ev2 M ∘ rr.2.2.2.held) = x.2.2.2.held := funext hx.2.2.2.2.2
    dsimp only
    have e : layEnd (roundsItemsHEV kd P L) (layEnd (rep (κ - 4) (rnd 2 2)) (layEnd [.G 6] (layEnd [.E 47] q))) = r := rfl
    rw [heldUpd_map (ev2 M), hbs, hf, e]
    unfold heldUpd RideP.heldOf
    split <;> rename_i h <;> simp only [h]

theorem layer23EV_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {Ok : Prop}
    {DC : Mem → τ → Prop} {gate : Cell} (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHypEV D DG DR c M Ok DC gate) (q : ℕ) (claim : ClaimC) (hg : gate.val M = 1)
    (hpt : claim.point.length = 18 - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl)
    (hot : OtS claim.w) (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layer23EV DG q claim gate stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = 18 - 4 ∧ OtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (hostItemsRKEV Ride.kdH Ride.PH 18 23) q) (layerRKW Ride.kdH D Ride.PH 18 23 cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  obtain ⟨a, B, hcw, ha6, hB25⟩ := hot
  unfold layer23EV
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  rw [hcw]; dsimp only; rw [ite_eq_left ha6]
  have hw := hrep.2.2.2
  have hav : (a.map (ev2 M)).length = 6 := by simp [ha6]
  have hcnt23 : ∀ h ∈ List.range 9, RideP.cntR Ride.kdH Ride.PH 23 h = 3 ∨ RideP.cntR Ride.kdH Ride.PH 23 h = 4 :=
    cnt_kdH 23 (by decide) rfl
  refine hsA_bind (hsA_of_hs (hs_halvesG hz hone _)) fun t ht ↦
    hsA_bind (hsA_of_hs (hs_eqHalvesG hz hav t.1 t.2 ht.1 ht.2)) fun A hA ↦
    hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ rfl A _ hA)) fun fs hfs ↦ ?_
  refine layBodyRHEV_runs D DG DR (hStart z hz) hEnd Ride.kdH Ride.PH 18 23 (by norm_num) hcnt23 q claim hg hpt cl hrep
    hz hone fs ?_ _
    (fun rz hrz ↦ hs_ltLanesG_W hz hone B _ rfl hav t.1 t.2 ht.1 ht.2 _ (by rw [← hw, hcw, wOf_ot]) rz hrz)
    stC hdc
  rw [hfs, ← hw, hcw, wOf_ot]

end Layer23HAR

/-! ## 4. EV10 Top Representation & `rideHar_EV` -/

/-- Circuit representation of `TreeOutFrob` (64 slice weights in `o.s`, scalar `vT`). -/
def TreeRepFrob (M : Mem) (o : TreeOutC) (vT : C2) (out : TreeOutFrob) : Prop :=
  o.δ.map (kv M) = out.δ ∧ o.ρ.map (ev2 M) = out.ρ ∧ o.dd.map (ev2 M) = out.dd ∧
    ev2 M o.u = out.u ∧ o.pt.map (ev2 M) = out.en.pt ∧ o.s.map (ev2 M) = out.en.om ∧
    ev2 M vT = out.en.v

/-- Full EV10 ride output representation (`TreeRepFrob` + `RStRep`). -/
def RideRepEV (M : Mem) (o : RideOutEV) (res : TreeOutFrob × RideP.RSt) : Prop :=
  TreeRepFrob M o.tree o.vT res.1 ∧ RStRep M o.d res.2

private theorem treeProgRKFrob_split (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    treeProgRKFrob Ride.kdH (drvEV Ti pw acc) Ride.PH 18 =
      treeHeadProg 18 >>= fun v ↦ RideP.drvPre >>= fun d ↦
      layersRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 (List.range 23)
        (firstClaimT (v.2.2.2.1 :: v.2.1) (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1))
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= fun r22 ↦
      layerRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 23 r22.1 r22.2 >>= fun r ↦
      Lvm6.QK.En.Frob6.treeEndFrob6 18 r.1 >>= fun en ↦
      pure (⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1, ⟨v.2.2.2.2.2, r.1⟩, en⟩, r.2.d) := by
  have h24 : List.range 24 = List.range 23 ++ [23] := by decide
  have hsplit : ∀ (Ls1 Ls2 : List ℕ) (cl : KClaim E2) (st : RideP.St RideP.RSt),
      layersRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 (Ls1 ++ Ls2) cl st =
      layersRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 Ls1 cl st >>= fun r ↦
      layersRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 Ls2 r.1 r.2 := by
    intro Ls1 Ls2
    induction Ls1 with
    | nil => intro cl st; simp only [List.nil_append, layersRKW, pure_bind]
    | cons L Ls ih =>
      intro cl st
      simp only [List.cons_append, layersRKW, bind_assoc]
      exact congrArg (VerifierProgram.bind _) (funext fun r ↦ ih r.1 r.2)
  have hL24 : ∀ cl st, RideP.layersRK Ride.kdH (drvEV Ti pw acc) Ride.PH 18 (List.range 24) cl st =
      layersRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 (List.range 23) cl st >>= fun r22 ↦
      layerRKW Ride.kdH (drvEV Ti pw acc) Ride.PH 18 23 r22.1 r22.2 := by
    intro cl st
    rw [← layersRKW_eq, h24, hsplit]
    simp only [layersRKW, Prod.eta, bind_pure]
  simp only [treeProgRKFrob, hL24, treeHeadProg, bind_assoc, pure_bind]
  rfl

private theorem laysRGK_ot_last {τ : Type} {c : Ctx} {M : Mem} {σ : Type} {Ok : Prop} {DC : Mem → τ → Prop}
    {gate : Cell} (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop)
    (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ)
    (hg : gate.val M = 1) :
    ∀ (Ls : List ℕ) (Llast : ℕ) (q : ℕ) (claim : ClaimC) (stC : StC τ),
      (∀ L ∈ Ls ++ [Llast], L < 24) →
      (∀ L ∈ Ls ++ [Llast], kd L = .H → ∀ h ∈ List.range 9, RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4) →
      KindsOk kd (Ls ++ [Llast]) → kd Llast = .H → claim.point.length = κ - 4 → PreL kd (Ls ++ [Llast]) claim.w →
      DC M stC.d →
      HsA c M (laysRGK DG kd P κ (Ls ++ [Llast]) q claim stC gate) fun o ↦
        DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ OtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
          Runs M (layItems ((Ls ++ [Llast]).flatMap (RideP.hostItemsRK kd P κ)) q)
            (layersRKW kd D P κ (Ls ++ [Llast]) (claimV M claim) st)
            (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2))
  | [], Llast, q, claim, stC, hs, hc, _, hH, hpt, hw, hdc => by
    simp only [List.nil_append, laysRGK, List.flatMap_singleton, layersRKW, Prod.eta, bind_pure]
    have hlo : LtS claim.w ∨ OtS claim.w := by
      change PreW (kd Llast) claim.w at hw; rw [hH] at hw; exact hw
    have e1 : layerRGK DG kd P κ Llast q claim gate stC = layerRGH DG kd P κ Llast q claim gate stC := by
      unfold layerRGK; rw [hH]
    have e2 : layerRKW kd D P κ Llast (claimV M claim) = layerRHW D kd P κ Llast (claimV M claim) := by
      funext st; unfold layerRKW; rw [hH]
    have e3 : RideP.hostItemsRK kd P κ Llast = RideP.hostItemsRH kd P κ Llast := by
      unfold RideP.hostItemsRK; rw [hH]
    rw [e1, e3]
    refine hsA_bind (layerRGH_runs D DG DR hStart hEnd kd P κ Llast (hs Llast (by simp)) (hc Llast (by simp) hH)
      q claim hg hpt _ (claimRep_V M claim) hlo stC hdc) fun o ho ↦ ?_
    refine hsA_pure ⟨ho.1, ho.2.1, ho.2.2.1, fun hok st hst ↦ ?_⟩
    rw [e2]
    exact ho.2.2.2 hok st hst
  | L :: Ls, Llast, q, claim, stC, hs, hc, hko, hH, hpt, hw, hdc => by
    simp only [List.cons_append, laysRGK]
    refine hsA_bind (layerRGK_runs D DG DR hStart hEnd kd P κ L (hs L (by simp)) (hc L (by simp)) q claim hg hpt _
      (claimRep_V M claim) hw stC hdc) fun o ho ↦
      hsA_mono (laysRGK_ot_last D DG DR hStart hEnd kd P κ hg Ls Llast _ o.1 o.2
        (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
        (fun s hs' ↦ hc s (List.mem_cons_of_mem _ hs'))
        hko.2 hH ho.2.1 (preL_next kd L (Ls ++ [Llast]) hko.1 _ ho.2.2.1) ho.1)
        fun o2 ho2 ↦ ⟨ho2.1, ho2.2.1, ho2.2.2.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append]
    simp only [layersRKW]
    refine runs_bind (ho.2.2.2 hok st hst) fun res hres ↦ ?_
    rw [claimRep_eq hres.1]
    exact ho2.2.2.2 hok res.2 hres.2

/-- **EV10 HAR theorem**: `rideGFEV` enforces the deferred accumulator check and, under `PhiQE`,
re-executes `EV.treeProgRKFrob` on `EV.treeItemsRKEV`! -/
theorem rideHar_EV (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (pubC : ℕ → Cell) (ain : List C2)
    (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (a : ℕ) (gate : Cell) (c : Ctx) (M : Mem) (hg : gate.val M = 1) :
    HsA c M (rideGFEV Ti pubC ain yIn own ownY a gate) fun o ↦
      QD.accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aAccRK Ride.kdH Ride.PH a) 2) (o.d.accRxy.map (ev2 M))
          (scal M (aAccRK Ride.kdH Ride.PH a + 20) (Ty.phiVarsE + 1))
          (ev2 M (ld2 (aAccRK Ride.kdH Ride.PH a + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) ∧
      (Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems (treeItemsRKEV Ride.kdH Ride.PH 18 (Ride.itemsOf RideP.preE)) a)
          (treeProgRKFrob Ride.kdH (drvEV Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn)) Ride.PH 18)
          (RideRepEV M o)) := by
  unfold rideGFEV
  set q0 := layEnd (headItems 18) a with hq0
  set q1 := layEnd (Ride.itemsOf RideP.preE) q0 with hq1
  set q23 := layEnd ((List.range 23).flatMap (RideP.hostItemsRK Ride.kdH Ride.PH 18)) q1 with hq23
  set qEnd := layEnd ([.E 47, .G 6] ++ rep 14 (rnd 2 2) ++ roundsItemsHEV Ride.kdH Ride.PH 23 ++ [.E 2, .G 2]) q23 with hqEnd
  refine hsA_bind (hsA_of_hs (hs_and' (treeHead_runs (c := c) (M := M) 18 a) (treeHeadG_len 18 a))) fun hd hhd ↦
    hsA_bind (hsA_of_hs (hs_g2Zero hd.u)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hsA_bind (hsA_of_hs (preG_runs q0 hz)) fun d0 hd0 ↦ ?_
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = 18 - 4 := by
    simp [claim0, hhd.2]
  have h23 : List.range 23 = List.range 22 ++ [22] := by decide
  have hko23 : KindsOk Ride.kdH (List.range 23) := kindsOk_of_B _ _ (by decide +kernel)
  have hcnt23 : ∀ L ∈ List.range 23, Ride.kdH L = .H → ∀ h ∈ List.range 9,
      RideP.cntR Ride.kdH Ride.PH L h = 3 ∨ RideP.cntR Ride.kdH Ride.PH L h = 4 :=
    fun L hL => cnt_kdH L (List.mem_range.2 (by have := List.mem_range.1 hL; omega))
  have hpre0 : PreL Ride.kdH (List.range 23) (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).w := by
    obtain ⟨Ls, hLs⟩ : ∃ Ls, List.range 23 = 0 :: Ls := ⟨_, rfl⟩
    rw [hLs]; exact Or.inr ⟨_, rfl⟩
  let dgEV := drvGEV Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) z one
  let dg0 := drvG Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) z one
  let dEV := drvEV Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn)
  let d0P := RideP.drv Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn)
  have hdgEq : laysRGK dgEV Ride.kdH Ride.PH 18 (List.range 23) q1
      (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩ gate =
      laysRGK dg0 Ride.kdH Ride.PH 18 (List.range 23) q1
      (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩ gate :=
    laysRGK_eq_of_no_spEnd rfl (fun r hr ↦ by cases r <;> first | exact absurd rfl hr | rfl)
      Ride.kdH Ride.PH 18 (List.range 23) q1 _ _ gate laysRK_kdH_23_noSpEnd
  have h22 := laysRGK_ot_last (c := c) (M := M) d0P dg0 RStRep
    (fun z' _ ↦ drvG_start Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) hz hone z')
    (drvG_end Ti hok hlay pubC ain yIn own ownY hain hown (aWireK Ride.kdH Ride.PH a) hz hone hg)
    Ride.kdH Ride.PH 18 hg (List.range 22) 22 q1
    (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩
    (fun L hL ↦ by rw [← h23] at hL; have := List.mem_range.1 hL; omega)
    (fun L hL ↦ by rw [← h23] at hL; exact hcnt23 L hL)
    (by rw [← h23]; exact hko23) rfl hpt0 (by rw [← h23]; exact hpre0) (dcw_init hd0.1)
  rw [← h23, ← hdgEq] at h22
  refine hsA_bind h22 fun o22 ho22 ↦ ?_
  refine hsA_bind (layer23EV_runs dEV dgEV RStRep
    (fun z' _ ↦ drvG_start Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) hz hone z')
    (drvGEV_end Ti hok hlay pubC ain yIn own ownY hain hown (aWireK Ride.kdH Ride.PH a) hz hone hg)
    q23 o22.1 hg ho22.2.1 _ (claimRep_V M o22.1) ho22.2.2.1 o22.2 ho22.1) fun o ho ↦ ?_
  by_cases hif : o.2.d.wired = true ∧ endB (Ride.kdH 23) o.1.w = true
  · rw [ite_eq_left hif]
    refine hsA_bind (treeEndFrobGK_har qEnd o.1 gate (Or.inr ho.2.2.1) _ (claimRep_V M o.1)) fun en hen ↦
      hsA_pure ⟨ho.1 hif.1, fun hOk ↦ ?_⟩
    rw [treeItemsRKEV_split, layItems_append, ← hq0, layItems_append, ← hq1, layItems_append, ← hq23,
      layItems_append, hostItemsRKEV_23, ← hqEnd, ← hostItemsRKEV_23, treeProgRKFrob_split]
    refine runs_bind (runs_and hhd.1 (runs_treeHead M 18 a)) fun v hv ↦ runs_bind hd0.2 fun d hdd ↦ ?_
    obtain ⟨⟨hδ, hρ, hdd', hu, -, hrl, -, hmu, hval⟩, -⟩ := hv
    have hrep0 := claim0_rep (M := M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
      (by rw [hmu, List.map_cons, hu, hρ, hrl]) (by rw [hval, List.map_cons, hu, hρ, hrl])
    rw [List.map_cons, hu, hρ, hrl] at hrep0
    rw [claimRep_eq hrep0]
    have hprog22 : layersRKW Ride.kdH dEV Ride.PH 18 (List.range 23) (claimV M (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane))
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ =
        layersRKW Ride.kdH d0P Ride.PH 18 (List.range 23) (claimV M (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane))
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ :=
      layersRKW_eq_of_no_spEnd rfl (fun r hr ↦ by cases r <;> first | exact absurd rfl hr | rfl)
        Ride.kdH Ride.PH 18 (List.range 23) _ _ laysRK_kdH_23_noSpEnd
    rw [hprog22]
    have ho22r := ho22.2.2.2 hOk (⟨d, fun _ ↦ [], fun _ ↦ 0⟩ : RideP.St RideP.RSt)
      ⟨hdd, fun _ ↦ rfl, fun _ ↦ ev2_zero hz⟩
    refine runs_bind ho22r fun res22 hres22 ↦ ?_
    rw [claimRep_eq hres22.1]
    refine runs_bind (ho.2.2.2 hOk res22.2 hres22.2) fun res hres ↦ ?_
    rw [claimRep_eq hres.1]
    refine runs_bind' (List.append_nil _).symm hen fun e he ↦
      runs_pure ⟨⟨hδ, hρ, hdd', hu, he.2.1, he.2.2.1, he.2.2.2⟩, hres.2.1⟩
  · rw [ite_eq_right hif]
    exact hsA_failE hone hg

/-! ## 5. EV10 Cell-Shape Invariants (`hsA_rideGFEV_shape`) & `rideGFEV_congr` -/

/-- EV10 sponge input end cell shape: `enPt` len 20, `enS` len 65 (`64 om + 1 v`). -/
def FSpEV (d : RStC) : Prop := d.enPt.length = 12 + 8 ∧ d.enS.length = 65

private theorem hs_bind_n {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {Q : β → Prop}
    (hf : ∀ a, Hs c M (f a) Q) : Hs c M (m >>= f) Q :=
  hs_bind (P := fun _ ↦ True) (fun _ _ ↦ trivial) fun a _ ↦ hf a

private theorem hs_treeEndFrobOt_shape {c : Ctx} {M : Mem} (κ q : ℕ) (claim : ClaimC) (a B : List C2)
    (gate : Cell) (hκ : 5 ≤ κ) (hpt : claim.point.length = κ - 4) :
    Hs c M (treeEndFrobOt κ q claim a B gate) fun o ↦ o.pt.length = κ + 4 ∧ o.om.length = 64 := by
  unfold treeEndFrobOt
  refine hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2One z) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hs_bind (Lvm6.QK.En.hsE_eqTab hz0 hone a) fun ta hta ↦
    hs_bind_n fun cwp ↦ hs_bind_n fun cwl ↦ hs_bind_n fun v' ↦
    hs_bind (hs_sc2 8 q v') fun lv hlv ↦ hs_bind_n fun ml ↦ ?_
  have hl : lv.1.length = 8 := by rw [hlv.1, List.length_map, sc2Ans_length]
  have hlen4 : (lv.1.drop 4).length = 4 := by simp [hl]
  refine hs_bind (hs_treeWtG hz0 hone ta B _ _ hta rfl (ml.headD z) (claim.point.getD (κ - 5) z)
    (lv.1.drop 4) hlen4) fun om hom ↦ hs_pure ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hl, hpt]
    omega
  · have := congrArg List.length hom
    simpa using this

private theorem spEndFrob_est {c : Ctx} {M : Mem} {z one : C2} {gate : Cell}
    (hz0 : z.val M = 0) (hone : one.val M = 1) (hg : gate.val M = 1)
    (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (spEndFrobEndG z one ptC dC.cl a gate >>= fun o ↦
      pure (o.1, { dC with enϱ := o.2.ϱ, enPt := o.2.pt, enS := o.2.om ++ [o.2.v] })) fun o ↦ FSpEV o.2 := by
  have hcore : HsA c M (spEndFrobEndG z one ptC dC.cl a gate)
      fun o ↦ o.2.pt.length = 12 + 8 ∧ o.2.om.length = 64 := by
    unfold spEndFrobEndG
    cases dC.cl.w with
    | first _ => exact hsA_failE hone hg
    | ot _ _ => exact hsA_failE hone hg
    | lt pos β =>
      dsimp only
      split_ifs with h
      · obtain ⟨_, hrs, hpt⟩ := h
        refine hsA_of_hs (hs_bind (Lvm6.QK.En.hs_wDataG hz0 hone pos β) fun wd ⟨hta, hbc⟩ ↦
          hs_bind (hs_spWtMultiG hz0 hone wd.1 wd.2 _ _ hta hbc (dC.cl.point.drop 12) ptC hrs hpt) fun om hom ↦
          hs_pure ?_)
        have homl : om.length = 64 := by have := congrArg List.length hom; simpa using this
        have h12 : 12 ≤ dC.cl.point.length := by simp at hrs; omega
        exact ⟨by simp [List.length_take, hpt]; omega, homl⟩
      · exact hsA_failE hone hg
  refine hsA_bind hcore fun o ⟨hpt, hom⟩ ↦ hsA_pure ?_
  exact ⟨hpt, by simp [hom]⟩

private theorem hsA_endsGEV_prog {τ : Type} {c : Ctx} {M : Mem} (DG : DriverG τ) (F : τ → Prop) (r : Ride.Rider)
    {gate : Cell} (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2)
    (actsC : List (Ride.Rider × C2)) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (stC : StC τ),
      (F stC.d ∨ endsR r ss = true) → HsA c M (endsGEV DG z actsC ss a cC stC gate) fun o ↦ F o.2.d
  | [], _, _, _, h => hsA_pure (h.resolve_right (by simp [endsR]))
  | s :: ss, a, cC, stC, hc => by
    simp only [endsGEV]
    by_cases h1 : F stC.d ∨ s.r = r
    · have hed : HsA c M (DG.endG s.r (stC.pts s.r) stC.d a gate) fun o ↦ F o.2 :=
        h1.elim (hkeep s.r (stC.pts s.r) stC.d a) (fun hr ↦ hr ▸ hest (stC.pts s.r) stC.d a)
      exact hsA_bind hed fun ed hF ↦ hsA_bindN fun c' ↦
        hsA_endsGEV_prog DG F r hkeep hest z actsC ss _ c' { stC with d := ed.2 } (Or.inl hF)
    · have hc1 : ¬ F stC.d := fun h' ↦ h1 (Or.inl h')
      have hc2 : (s.r == r) ≠ true := fun h' ↦ h1 (Or.inr (beq_iff_eq.1 h'))
      have ht : endsR r ss = true := bor_right (hc.resolve_left hc1) hc2
      exact hsA_bindN fun ed ↦ hsA_bindN fun c' ↦
        hsA_endsGEV_prog DG F r hkeep hest z actsC ss _ c' { stC with d := ed.2 } (Or.inr ht)

private theorem hsA_roundsGNEV_prog {τ : Type} {c : Ctx} {M : Mem} (DG : DriverG τ) (F : τ → Prop) (r : Ride.Rider)
    {gate : Cell} (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2) (P : List Ride.Stretch)
    (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
      (F stC.d ∨ roundsR P r L hs = true) →
      HsA c M (roundsGNEV DG z P L cnt hs a cC actsC stC gate) fun o ↦ F o.2.2.2.d
  | [], _, _, _, _, h => hsA_pure (h.resolve_right (by simp [roundsR]))
  | h0 :: hs, a, cC, actsC, stC, hc => by
    simp only [roundsGNEV]
    by_cases h1 : F stC.d ∨ endsR r (RideP.endingAt P L h0) = true
    · have hr0 : HsA c M (roundGNEV DG z P L h0 (cnt h0) a cC actsC stC gate) fun o ↦ F o.2.2.2.d := by
        unfold roundGNEV
        exact hsA_bindN fun ja ↦ hsA_bindN fun rc ↦
          hsA_bind (hsA_endsGEV_prog DG F r hkeep hest z ja.2 _ _ _ (bindPtC P L h0 rc.1 stC) h1)
            fun ec hec ↦ hsA_pure hec
      exact hsA_bind hr0 fun o ho ↦
        hsA_bind (hsA_roundsGNEV_prog DG F r hkeep hest z P L cnt hs _ _ _ _ (Or.inl ho)) fun res hres ↦ hsA_pure hres
    · have hc1 : ¬ F stC.d := fun h' ↦ h1 (Or.inl h')
      have hc2 : endsR r (RideP.endingAt P L h0) ≠ true := fun h' ↦ h1 (Or.inr h')
      have ht : roundsR P r L hs = true := bor_right (hc.resolve_left hc1) hc2
      exact hsA_bindN fun o ↦
        hsA_bind (hsA_roundsGNEV_prog DG F r hkeep hest z P L cnt hs _ _ _ _ (Or.inr ht)) fun res hres ↦ hsA_pure hres

private theorem hsA_layer23EV_prog {τ : Type} {c : Ctx} {M : Mem} (DG : DriverG τ) (F : τ → Prop) (r : Ride.Rider)
    {gate : Cell} (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (q : ℕ) (claim : ClaimC)
    (stC : StC τ) (hg : gate.val M = 1) (hc : F stC.d ∨ roundsR Ride.PH r 23 (List.range 9) = true) :
    HsA c M (layer23EV DG q claim gate stC) fun o ↦ F o.2.d := by
  unfold layer23EV
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  cases claim.w with
  | first _ => exact hsA_bind (hsA_failG hone hg) fun _ h ↦ False.elim h
  | lt _ _ => exact hsA_bind (hsA_failG hone hg) fun _ h ↦ False.elim h
  | ot a B =>
    dsimp only
    split_ifs
    · iterate 3 refine hsA_bindN fun _ ↦ ?_
      dsimp only [layBodyRHEV]
      iterate 10 refine hsA_bindN fun _ ↦ ?_
      refine hsA_bind (hsA_roundsGNEV_prog DG F r hkeep hest z Ride.PH 23 _ _ _ _ _ _ hc) fun rr hrr ↦ ?_
      iterate 3 refine hsA_bindN fun _ ↦ ?_
      exact hsA_pure hrr
    · exact hsA_bind (hsA_failG hone hg) fun _ h ↦ False.elim h

theorem roundsR_PH_23_spEnd : roundsR Ride.PH .spEnd 23 (List.range 9) = true := by decide +kernel
theorem laysRK_kdH_23_link : laysRK Ride.kdH Ride.PH .link (List.range 23) = true := by decide +kernel
theorem roundsR_PH_23_wire : roundsR Ride.PH .wire 23 (List.range 9) = true := by decide +kernel

private theorem hsA_endsGEV_hold {τ : Type} {c : Ctx} {M : Mem} (DG : DriverG τ) (F : τ → Prop)
    {gate : Cell} (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (z : C2)
    (actsC : List (Ride.Rider × C2)) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (stC : StC τ),
      F stC.d → HsA c M (endsGEV DG z actsC ss a cC stC gate) fun o ↦ F o.2.d
  | [], _, _, _, h => hsA_pure h
  | t :: ts, a, cC, stC, hc => by
    simp only [endsGEV]
    exact hsA_bind (hkeep t.r (stC.pts t.r) stC.d a hc) fun ed hF ↦ hsA_bindN fun c' ↦
      hsA_endsGEV_hold DG F hkeep z actsC ts _ c' { stC with d := ed.2 } hF

private theorem hsA_roundsGNEV_hold {τ : Type} {c : Ctx} {M : Mem} (DG : DriverG τ) (F : τ → Prop)
    {gate : Cell} (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (z : C2) (P : List Ride.Stretch)
    (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
      F stC.d → HsA c M (roundsGNEV DG z P L cnt hs a cC actsC stC gate) fun o ↦ F o.2.2.2.d
  | [], _, _, _, _, h => hsA_pure h
  | h0 :: hs, a, cC, actsC, stC, hc => by
    simp only [roundsGNEV]
    have hr0 : HsA c M (roundGNEV DG z P L h0 (cnt h0) a cC actsC stC gate) fun o ↦ F o.2.2.2.d := by
      unfold roundGNEV
      exact hsA_bindN fun ja ↦ hsA_bindN fun rc ↦
        hsA_bind (hsA_endsGEV_hold DG F hkeep z ja.2 _ _ _ (bindPtC P L h0 rc.1 stC) hc)
          fun ec hec ↦ hsA_pure hec
    exact hsA_bind hr0 fun o ho ↦
      hsA_bind (hsA_roundsGNEV_hold DG F hkeep z P L cnt hs _ _ _ _ ho) fun res hres ↦ hsA_pure hres

private theorem hsA_layer23EV_hold {τ : Type} {c : Ctx} {M : Mem} (DG : DriverG τ) (F : τ → Prop)
    {gate : Cell} (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (q : ℕ) (claim : ClaimC)
    (stC : StC τ) (hg : gate.val M = 1) (hc : F stC.d) :
    HsA c M (layer23EV DG q claim gate stC) fun o ↦ F o.2.d ∧ o.1.point.length = claim.point.length := by
  unfold layer23EV
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  cases claim.w with
  | first _ => exact hsA_bind (hsA_failG hone hg) fun _ h ↦ False.elim h
  | lt _ _ => exact hsA_bind (hsA_failG hone hg) fun _ h ↦ False.elim h
  | ot a B =>
    dsimp only
    split_ifs
    · iterate 3 refine hsA_bindN fun _ ↦ ?_
      dsimp only [layBodyRHEV]
      iterate 9 refine hsA_bindN fun _ ↦ ?_
      refine hsA_bind (hsA_of_hs (hs_eqRounds6_len _ _ _)) fun vp hp ↦ ?_
      refine hsA_bind (hsA_roundsGNEV_hold DG F hkeep z Ride.PH 23 _ _ _ _ _ _ hc) fun rr hrr ↦ ?_
      iterate 3 refine hsA_bindN fun _ ↦ ?_
      exact hsA_pure ⟨hrr, hp⟩
    · exact hsA_bind (hsA_failG hone hg) fun _ h ↦ False.elim h

/-- **Full EV10 output cell-shape invariant** (`treePt = 22`, `treeS = 64`, `spPt = 20`, `spS = 65`,
`spV = 25`, `vals = 4`, `ry = yVars`). -/
theorem hsA_rideGFEV_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (a : ℕ) (gate : Cell) (c : Ctx) (M : Mem) (hg : gate.val M = 1) :
    HsA c M (rideGFEV Ti pubC ain yIn own ownY a gate) fun o ↦
      o.tree.pt.length = 18 + 4 ∧ o.tree.s.length = 64 ∧
      FSpEV o.d ∧ FLk o.d ∧ FWi o.d ∧ FV o.d := by
  unfold rideGFEV
  set q0 := layEnd (headItems 18) a
  set q1 := layEnd (Ride.itemsOf RideP.preE) q0
  set q23 := layEnd ((List.range 23).flatMap (RideP.hostItemsRK Ride.kdH Ride.PH 18)) q1
  set qEnd := layEnd ([.E 47, .G 6] ++ rep 14 (rnd 2 2) ++ roundsItemsHEV Ride.kdH Ride.PH 23 ++ [.E 2, .G 2]) q23
  refine hsA_bind (hsA_of_hs (treeHeadG_len (c := c) (M := M) 18 a)) fun hd hhd ↦
    hsA_bind (hsA_of_hs (hs_g2Zero hd.u)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hsA_bind (hsA_preG_v (c := c) (M := M) q0 z) fun d0 hV0 ↦ ?_
  obtain ⟨_, kLk0, kWi0, kV0⟩ := drvG_keep (c := c) (M := M) (z := z) Ti pubC ain yIn own ownY
    (aWireK Ride.kdH Ride.PH a) hone hg
  let dg := drvGEV Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) z one
  have hspKeep : ∀ (G : RStC → Prop),
      (∀ ptC dC a', G dC → HsA c M (dg.endG .spEnd ptC dC a' gate) fun o ↦ G o.2) →
      (∀ r' ptC dC a', G dC → HsA c M ((drvG Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) z one).endG r' ptC dC a' gate) fun o ↦ G o.2) →
      ∀ r' ptC dC a', G dC → HsA c M (dg.endG r' ptC dC a' gate) fun o ↦ G o.2 := by
    intro G hsp hall r' ptC dC a' hd'
    cases r' with
    | spEnd => exact hsp ptC dC a' hd'
    | zc => exact hall .zc ptC dC a' hd'
    | wire => exact hall .wire ptC dC a' hd'
    | spL0 => exact hall .spL0 ptC dC a' hd'
    | spL1 => exact hall .spL1 ptC dC a' hd'
    | spL2 => exact hall .spL2 ptC dC a' hd'
    | spL3 => exact hall .spL3 ptC dC a' hd'
    | spL4 => exact hall .spL4 ptC dC a' hd'
    | spL5 => exact hall .spL5 ptC dC a' hd'
    | spOut => exact hall .spOut ptC dC a' hd'
    | link => exact hall .link ptC dC a' hd'
  have hspEndNoTouch : ∀ (G : RStC → Prop),
      (∀ d e : RStC, e.vals = d.vals → e.ry = d.ry → e.v = d.v → G d → G e) →
      ∀ ptC dC a', G dC → HsA c M (dg.endG .spEnd ptC dC a' gate) fun o ↦ G o.2 := by
    intro G hG ptC dC a' hgd
    show HsA c M (spEndFrobEndG z one ptC dC.cl a' gate >>= fun o ↦
      pure (o.1, { dC with enϱ := o.2.ϱ, enPt := o.2.pt, enS := o.2.om ++ [o.2.v] })) _
    exact hsA_bindN fun o ↦ hsA_pure (hG dC _ rfl rfl rfl hgd)
  have kLk := hspKeep FLk (hspEndNoTouch FLk fun d e h _ _ hd' ↦ by show e.vals.length = 4; rw [h]; exact hd') kLk0
  have kWi := hspKeep FWi (hspEndNoTouch FWi fun d e _ h _ hd' ↦ by show e.ry.length = yVars; rw [h]; exact hd') kWi0
  have kV := hspKeep FV (hspEndNoTouch FV fun d e _ _ h hd' ↦ by show e.v.length = 25; rw [h]; exact hd') kV0
  have kSpEV : ∀ r' ptC dC a', FSpEV dC → HsA c M (dg.endG r' ptC dC a' gate) fun o ↦ FSpEV o.2 := by
    intro r' ptC dC a' hsp
    cases r' with
    | spEnd => exact spEndFrob_est hz hone hg ptC dC a'
    | link =>
      show HsA c M (linkEndG z one ptC dC a' gate) _
      unfold linkEndG; split_ifs
      · iterate 15 refine hsA_bindN fun _ ↦ ?_
        exact hsA_pure hsp
      · exact hsA_failE hone hg
    | wire =>
      show HsA c M (wireEndG Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) z one ptC dC a' gate) _
      unfold wireEndG; split_ifs
      · iterate 13 refine hsA_bindN fun _ ↦ ?_
        exact hsA_pure hsp
      · exact hsA_failE hone hg
    | zc | spL0 | spL1 | spL2 | spL3 | spL4 | spL5 | spOut =>
      exact endRG_keep FSpEV (fun d e h1 h2 _ _ _ hd' ↦ by
        show e.enPt.length = 12 + 8 ∧ e.enS.length = 65; rw [h1, h2]; exact hd')
        Ti pubC ain yIn own ownY (aWireK Ride.kdH Ride.PH a) _ (by decide) ptC dC a' hsp
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = 18 - 4 := by
    simp [claim0, hhd]
  have hko23 : KindsOk Ride.kdH (List.range 23) := kindsOk_of_B _ _ (by decide +kernel)
  have hcnt23 : ∀ L ∈ List.range 23, Ride.kdH L = .H → ∀ h ∈ List.range 9,
      RideP.cntR Ride.kdH Ride.PH L h = 3 ∨ RideP.cntR Ride.kdH Ride.PH L h = 4 :=
    fun L hL => cnt_kdH L (List.mem_range.2 (by have := List.mem_range.1 hL; omega))
  have hpre0 : PreL Ride.kdH (List.range 23) (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).w := by
    obtain ⟨Ls, hLs⟩ : ∃ Ls, List.range 23 = 0 :: Ls := ⟨_, rfl⟩
    rw [hLs]; exact Or.inr ⟨_, rfl⟩
  let dEV := drvEV Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn)
  have h22_ot : HsA c M (laysRGK dg Ride.kdH Ride.PH 18 (List.range 23) q1
      (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩ gate)
      fun o22 ↦ FV o22.2.d ∧ o22.1.point.length = 18 - 4 := by
    exact hsA_mono (laysRGK_runs (Ok := False) (DC := fun _ d ↦ FV d)
      dEV dg (fun _ _ _ ↦ False)
      (fun _ _ ↦ by intro _ _ _ h; exact (h : False).elim)
      (fun r' ptC dC a' hd' ↦ hsA_mono (kV r' ptC dC a' hd') fun _ h ↦ ⟨h, fun h' ↦ (h' : False).elim⟩)
      Ride.kdH Ride.PH 18 hg (List.range 23) q1 _ ⟨d0, fun _ ↦ [], fun _ ↦ z⟩
      (fun L hL ↦ by have := List.mem_range.1 hL; omega)
      hcnt23 hko23 hpt0 hpre0 hV0) fun _ ho ↦ ⟨ho.1, ho.2.1⟩
  refine hsA_bind (hsA_and2 h22_ot
    (hsA_laysRGK_prog dg FLk .link kLk (fun ptC dC a' ↦ link_est hone hg ptC dC a') Ride.kdH Ride.PH 18 hg _ q1 _ _
      (Or.inr laysRK_kdH_23_link))) fun o22 ⟨⟨hV22, hpt22⟩, hLk22⟩ ↦ ?_
  have h23_ot := hsA_layer23EV_hold dg FV kV q23 o22.1 o22.2 hg hV22
  refine hsA_bind (hsA_and2 h23_ot (hsA_and2
    (hsA_layer23EV_prog dg FSpEV .spEnd kSpEV (fun ptC dC a' ↦ spEndFrob_est hz hone hg ptC dC a') q23 o22.1 o22.2 hg
      (Or.inr roundsR_PH_23_spEnd))
    (hsA_and2
      (hsA_layer23EV_prog dg FLk .link kLk (fun ptC dC a' ↦ link_est hone hg ptC dC a') q23 o22.1 o22.2 hg
        (Or.inl hLk22))
      (hsA_layer23EV_prog dg FWi .wire kWi (fun ptC dC a' ↦ wire_est Ti pubC ain yIn own ownY _ hone hg ptC dC a')
        q23 o22.1 o22.2 hg (Or.inr roundsR_PH_23_wire))))) fun o ⟨⟨hVo, hpto⟩, hSpo, hLko, hWio⟩ ↦ ?_
  by_cases hif : o.2.d.wired = true ∧ endB (Ride.kdH 23) o.1.w = true
  · rw [ite_eq_left hif]
    obtain ⟨a0, B0, hw, -, -⟩ := otS_of_endB hif.2
    have e : treeEndFrobGK 18 qEnd o.1 gate = treeEndFrobOt 18 qEnd o.1 a0 B0 gate := by
      simp only [treeEndFrobGK, hw]
    rw [e]
    exact hsA_bind (hsA_of_hs (hs_treeEndFrobOt_shape 18 qEnd o.1 a0 B0 gate (by norm_num) (hpto.trans hpt22))) fun en ⟨h1, h2⟩ ↦
      hsA_pure ⟨h1, h2, hSpo, hLko, hWio, hVo⟩
  · rw [ite_eq_right hif]
    exact hsA_failE hone hg


end Lvm6.QR.EV
