-- New for M-f4c (fold F4, step 2): the node's tree gadget by host-layer kind (side module; today's `rideG` is
-- untouched and is this module's `rideGK` at today's kinds).
import Lvm6QRideTop
import Lvm6QRideH

/-!
# The tree phase hosting riders on layers of two kinds (`rideGK`)

* **`En.treeEndOt`**, **`En.treeEndOt_har`**: the tree's input end on a claim carried as `ot (a, B)` (after an
  `H` layer): the weight table `eq(a, ·)` and the lane weights `B` given, the rest as `treeEndCore`.
  **`En.treeEndGK`**: the end on `lt` or `ot`.
* **`layerRGK kd`** (`layerRG` on a `K` layer, `layerRGH` on an `H` layer), **`laysRGK kd`** (the layers advance by
  `RideP.hostItemsRK kd`); `laysRGK_kdK`: at today's kinds this is `laysRG`.
* **`roundsLaneN`**, **`laysLaneK kd`**, **`aWireK kd P`**: the wiring end's lane through layers of both kinds;
  `aWireK_kdK`: at today's kinds and `P2` it is `aWire`.
* **`rideGK kd P`**: tree head, preamble, the 24 layers by kind, the input end by the kind of layer 23 (`K`:
  today's `ltB` test and `treeEndG`; `H`: `ot` and `treeEndGK`). **`rideGK_kdK`**: `rideGK kdK P2 = rideG`.
-/

set_option autoImplicit false

namespace Lvm6.QK.En

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-- **The tree end on a claim carried as `ot (a, B)`**: `eq(a, ·)` and the lane weights `B`, then `treeEndCore`'s
steps. -/
def treeEndOt (κ q : ℕ) (claim : ClaimC) (a B : List C2) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] a >>= fun ta ↦
  cwG z ta B cPbits >>= fun cwp ↦ cwG z ta B cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 8 q v' >>= fun lv ↦
  mleG claim.mu (lv.1.take 4) >>= fun ml ↦
  treeTotG z one ta B (slC 8 q) (claim.point.getD (κ - 5) z) (lv.1.drop 4) >>= fun tot ↦
  g2Mul (ml.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [z], slC 8 q)

theorem treeEndOt_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (a B : List C2) (gate : Cell)
    (hg : gate.val M = 1) (hw : claim.w = .ot a B) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndOt κ q claim a B gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  rw [hw, Lvm6.QK.wOf_ot] at hwts
  unfold treeEndOt
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hsE_eqTab hz0 hone a)) fun ta hta ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta B _ _ hta rfl cPbits (by simp [cPbits]))) fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta B _ _ hta rfl cLbits (by simp [cLbits]))) fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q v') (hs_sc2 8 q v')))
    fun lv hlv ↦ ?_
  obtain ⟨hom, homs, -⟩ := hlv
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  have hlen4 : (lv.1.drop 4).length = 4 := by simp [hlen]
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun ml hml ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG hz0 hone ta B (slC 8 q) _ _ hta rfl _ (lv.1.drop 4) hlen4))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_assert he hE
  rw [hml, List.map_take, hmu, htot, List.map_drop, List.drop_drop, ev2_getDz hz, hpoint, hwts, slC_ev2] at hchk
  have hgd4 : ((lv.1.map (ev2 M)).drop 4).getD 0 0 = (lv.1.map (ev2 M)).getD 4 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hgd4] at hchk
  intro hpw evs hev
  rw [show layItems treeEndItems q = layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [treeEndItems, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint, hlvv.1, hz]
  · exact (slC_ev2 8 q).trans hs.symm

/-- **The tree end on `lt` or `ot` weights.** -/
def treeEndGK (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCore κ q claim pos β gate
  | .first _ => pure ([], [], [])
  | .ot a B => treeEndOt κ q claim a B gate

/-- **The tree's input end re-executes `treeEnd6`** on a claim carried as `lt` (11 positions) or `ot`. -/
theorem treeEndGK_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hlo : LtS claim.w ∨ Lvm6.QK.OtS claim.w) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndGK κ q claim gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  rcases hlo with ⟨pos, β, hw, hpl⟩ | ⟨a, B, hw, -, -⟩
  · have e : treeEndGK κ q claim gate = treeEndCore κ q claim pos β gate := by simp only [treeEndGK, hw]
    rw [e]
    exact treeEndCore_har q claim pos β gate hg hw hpl cl hrep
  · have e : treeEndGK κ q claim gate = treeEndOt κ q claim a B gate := by simp only [treeEndGK, hw]
    rw [e]
    exact treeEndOt_har q claim a B gate hg hw cl hrep

end Lvm6.QK.En

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

variable {σ τ : Type} {c : Ctx} {M : Mem}

/-! ## The layers by kind -/

/-- **A host layer of the kind `kd L`.** -/
def layerRGK (DG : DriverG τ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC)
    (gate : Cell) (stC : StC τ) : BM (ClaimC × StC τ) :=
  match kd L with
  | .K => layerRG DG P κ L q claim gate stC
  | .H => layerRGH DG kd P κ L q claim gate stC

/-- **The host layers `Ls` by kind** from lane `q`. -/
def laysRGK (DG : DriverG τ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → ℕ → ClaimC → StC τ → Cell → BM (ClaimC × StC τ)
  | [], _, claim, stC, _ => pure (claim, stC)
  | L :: Ls, q, claim, stC, gate => layerRGK DG kd P κ L q claim gate stC >>= fun o ↦
      laysRGK DG kd P κ Ls (layEnd (RideP.hostItemsRK kd P κ L) q) o.1 o.2 gate

theorem laysRGK_kdK (DG : DriverG τ) (P : List Ride.Stretch) (κ : ℕ) : ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimC)
    (stC : StC τ) (gate : Cell), laysRGK DG Ride.kdK P κ Ls q claim stC gate = laysRG DG P κ Ls q claim stC gate
  | [], _, _, _, _ => rfl
  | L :: Ls, q, claim, stC, gate => by
    simp only [laysRGK, laysRG, laysRGK_kdK DG P κ Ls]
    rfl

/-! ## The layers by kind re-execute the program by kind -/

/-- **A host layer of the program by kind** (`RideP.layerR` on a `K` layer, `layerRHW` on an `H` layer; F1's
`layerRK` with the pause weight). -/
def layerRKW (kd : ℕ → Ride.LKind) (D : RideP.Driver σ) (P : List Ride.Stretch) (κ L : ℕ) (claim : KClaim E2)
    (st : RideP.St σ) : VerifierProgram (KClaim E2 × RideP.St σ) :=
  match kd L with
  | .K => RideP.layerR D P κ L claim st
  | .H => layerRHW D kd P κ L claim st

def layersRKW (kd : ℕ → Ride.LKind) (D : RideP.Driver σ) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → KClaim E2 → RideP.St σ → VerifierProgram (KClaim E2 × RideP.St σ)
  | [], c, st => pure (c, st)
  | L :: Ls, c, st => layerRKW kd D P κ L c st >>= fun r => layersRKW kd D P κ Ls r.1 r.2

/-! ### Ties to F1's program (`pivotR` with `bsumP`, F1's delivery of 2026-12-18 ~15:50Z) -/

theorem pivotRW_eq (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (st : RideP.St σ)
    (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) :
    pivotRW P L acts st claim s point lv = RideP.pivotR P L acts st claim s point lv := rfl

theorem layerRHW_eq (D : RideP.Driver σ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ)
    (claim : KClaim E2) (st : RideP.St σ) : layerRHW D kd P κ L claim st = RideP.layerRH D kd P κ L claim st := rfl

theorem layerRKW_eq (kd : ℕ → Ride.LKind) (D : RideP.Driver σ) (P : List Ride.Stretch) (κ L : ℕ)
    (claim : KClaim E2) (st : RideP.St σ) : layerRKW kd D P κ L claim st = RideP.layerRK kd D P κ L claim st := rfl

theorem layersRKW_eq (kd : ℕ → Ride.LKind) (D : RideP.Driver σ) (P : List Ride.Stretch) (κ : ℕ) :
    ∀ (Ls : List ℕ) (c : KClaim E2) (st : RideP.St σ), layersRKW kd D P κ Ls c st = RideP.layersRK kd D P κ Ls c st
  | [], _, _ => rfl
  | L :: Ls, c, st => by
    simp only [layersRKW, RideP.layersRK, layerRKW_eq, layersRKW_eq kd D P κ Ls]

/-- The carried weights a layer of kind `k` takes: `first` or `lt` (`K`), `lt` or `ot` (`H`). -/
def PreW : Ride.LKind → WRep → Prop
  | .K, w => WOk w
  | .H, w => LtS w ∨ OtS w

/-- The carried weights a layer of kind `k` hands on. -/
def OutW : Ride.LKind → WRep → Prop
  | .K, w => LtS w
  | .H, w => OtS w

/-- No `K` layer after an `H` layer. -/
def KindsOk (kd : ℕ → Ride.LKind) : List ℕ → Prop
  | [] => True
  | L :: Ls => (kd L = .H → ∀ L' ∈ Ls, kd L' = .H) ∧ KindsOk kd Ls

/-- The weights the first layer of `Ls` takes. -/
def PreL (kd : ℕ → Ride.LKind) : List ℕ → WRep → Prop
  | [], _ => True
  | L :: _, w => PreW (kd L) w

theorem preL_next (kd : ℕ → Ride.LKind) (L : ℕ) (Ls : List ℕ) (hk : kd L = .H → ∀ L' ∈ Ls, kd L' = .H)
    (w : WRep) (hw : OutW (kd L) w) : PreL kd Ls w := by
  cases Ls with
  | nil => trivial
  | cons L' Ls' =>
    simp only [PreL]
    cases hL : kd L with
    | K =>
      rw [hL] at hw
      cases hL' : kd L' with
      | K => exact Or.inl hw
      | H => exact Or.inl hw
    | H =>
      rw [hL] at hw
      rw [hk hL L' (by simp)]
      exact Or.inr hw

section LayersK

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **A host layer by kind re-executes the program's layer by kind.** -/
theorem layerRGK_runs (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (hL : L < 24)
    (hcnt : kd L = .H → ∀ h ∈ List.range 9, RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4) (q : ℕ)
    (claim : ClaimC) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (hw : PreW (kd L) claim.w) (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layerRGK DG kd P κ L q claim gate stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ OutW (kd L) o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (RideP.hostItemsRK kd P κ L) q) (layerRKW kd D P κ L cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  cases hk : kd L with
  | K =>
    have e1 : layerRGK DG kd P κ L q claim gate stC = layerRG DG P κ L q claim gate stC := by
      simp only [layerRGK, hk]
    have e2 : ∀ st, layerRKW kd D P κ L cl st = RideP.layerR D P κ L cl st := fun st ↦ by
      simp only [layerRKW, hk]
    have e3 : RideP.hostItemsRK kd P κ L = RideP.hostItemsR P κ L := by simp only [RideP.hostItemsRK, hk]
    rw [hk] at hw
    rw [e1, e3]
    simp only [e2, OutW]
    exact layerRG_runs D DG DR hStart hEnd P κ L hL q claim hg hpt cl hrep hw stC hdc
  | H =>
    have e1 : layerRGK DG kd P κ L q claim gate stC = layerRGH DG kd P κ L q claim gate stC := by
      simp only [layerRGK, hk]
    have e2 : ∀ st, layerRKW kd D P κ L cl st = layerRHW D kd P κ L cl st := fun st ↦ by
      simp only [layerRKW, hk]
    have e3 : RideP.hostItemsRK kd P κ L = RideP.hostItemsRH kd P κ L := by simp only [RideP.hostItemsRK, hk]
    rw [hk] at hw
    rw [e1, e3]
    simp only [e2, OutW]
    exact layerRGH_runs D DG DR hStart hEnd kd P κ L hL (hcnt hk) q claim hg hpt cl hrep hw stC hdc

/-- **The host layers by kind re-execute the program's layers by kind** (`K` layers before `H` layers; every
`H` layer's host rounds of count 3 or 4). -/
theorem laysRGK_runs (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ)
    (hg : gate.val M = 1) :
    ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimC) (stC : StC τ), (∀ L ∈ Ls, L < 24) →
      (∀ L ∈ Ls, kd L = .H → ∀ h ∈ List.range 9, RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4) →
      KindsOk kd Ls → claim.point.length = κ - 4 → PreL kd Ls claim.w → DC M stC.d →
      HsA c M (laysRGK DG kd P κ Ls q claim stC gate) fun o ↦
        DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ (Ok → ∀ st, StRep DR M stC st →
          Runs M (layItems (Ls.flatMap (RideP.hostItemsRK kd P κ)) q)
            (layersRKW kd D P κ Ls (claimV M claim) st)
            (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2))
  | [], _, claim, stC, _, _, _, hpt, _, hdc =>
    hsA_pure ⟨hdc, hpt, fun _ _ hst ↦ runs_pure ⟨claimRep_V M claim, hst⟩⟩
  | L :: Ls, q, claim, stC, hs, hc, hko, hpt, hw, hdc => by
    simp only [laysRGK]
    refine hsA_bind (layerRGK_runs D DG DR hStart hEnd kd P κ L (hs L (by simp)) (hc L (by simp)) q claim hg hpt _
      (claimRep_V M claim) hw stC hdc) fun o ho ↦
      hsA_mono (laysRGK_runs hStart hEnd kd P κ hg Ls _ o.1 o.2 (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
        (fun s hs' ↦ hc s (List.mem_cons_of_mem _ hs')) hko.2 ho.2.1 (preL_next kd L Ls hko.1 _ ho.2.2.1) ho.1)
        fun o2 ho2 ↦ ⟨ho2.1, ho2.2.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append]
    simp only [layersRKW]
    refine runs_bind (ho.2.2.2 hok st hst) fun res hres ↦ ?_
    beta_reduce
    rw [claimRep_eq hres.1]
    exact ho2.2.2 hok res.2 hres.2

end LayersK

/-! ## The wiring end's lane through layers of both kinds -/

/-- `roundsLane` through host rounds of counts `cnt` (a round's ends start after its joins and `hostLanes`). -/
def roundsLaneN (P : List Ride.Stretch) (r : Ride.Rider) (L : ℕ) (cnt : ℕ → ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | h :: hs, a =>
    match endsLane r (RideP.endingAt P L h) (a + 10 * (RideP.startsAt P L h).length + hostLanes (cnt h)) with
    | some x => some x
    | none => roundsLaneN P r L cnt hs (layEnd (roundItemsN P L h (cnt h)) a)

/-- A layer's rounds by kind. -/
def layLaneK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) (r : Ride.Rider) (L q : ℕ) : Option ℕ :=
  match kd L with
  | .K => roundsLane P r L (if L = 0 then List.range 8 else List.range 11) (lC κ q)
  | .H => roundsLaneN P r L (RideP.cntR kd P L) (List.range 9) (lC κ q)

/-- `laysLane` through layers of the kinds `kd`. -/
def laysLaneK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) (r : Ride.Rider) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | L :: Ls, q =>
    match layLaneK kd P κ r L q with
    | some x => some x
    | none => laysLaneK kd P κ r Ls (layEnd (RideP.hostItemsRK kd P κ L) q)

theorem laysLaneK_kdK (P : List Ride.Stretch) (κ : ℕ) (r : Ride.Rider) :
    ∀ (Ls : List ℕ) (q : ℕ), laysLaneK Ride.kdK P κ r Ls q = laysLane P κ r Ls q
  | [], _ => rfl
  | L :: Ls, q => by
    simp only [laysLaneK, laysLane, laysLaneK_kdK P κ r Ls]
    rfl

/-- **The wiring end's first lane** in `layItems (treeItemsRK kd P 18 (itemsOf preE)) a`. -/
def aWireK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (a : ℕ) : ℕ :=
  (laysLaneK kd P 18 .wire (List.range 24) (layEnd (Ride.itemsOf RideP.preE) (layEnd (headItems 18) a))).getD 0

theorem aWireK_kdK (a : ℕ) : aWireK Ride.kdK Ride.P2 a = aWire a := by
  simp only [aWireK, aWire, laysLaneK_kdK]

/-! ## The top gadget by kind -/

/-- The static test of the carried weights before the input end: `lt` with 11 positions after a `K` layer, `ot`
(6, 25) after an `H` layer. -/
def endB (k : Ride.LKind) (w : WRep) : Bool :=
  match k with
  | .K => ltB w
  | .H => match w with
    | .ot a B => a.length == 6 && B.length == 25
    | _ => false

/-- The input end by the kind of the last layer. -/
def treeEndK (k : Ride.LKind) (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match k with
  | .K => En.treeEndG κ q claim gate
  | .H => En.treeEndGK κ q claim gate

/-- **The top gadget by kind**: tree head, riders' preamble, the 24 host layers of the kinds `kd` with the riders'
driver, the tree's input end. -/
def rideGK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2)
    (yIn : C2) (own : List C2) (ownY : C2) (a : ℕ) (gate : Cell) : BM RideOutC :=
  let q0 := layEnd (headItems 18) a
  let q1 := layEnd (Ride.itemsOf RideP.preE) q0
  let q2 := layEnd ((List.range 24).flatMap (RideP.hostItemsRK kd P 18)) q1
  treeHeadG 18 a >>= fun hd ↦
  g2Zero hd.u >>= fun z ↦ g2One z >>= fun one ↦
  preG q0 z >>= fun d0 ↦
  laysRGK (drvG Ti pubC ain yIn own ownY (aWireK kd P a) z one) kd P 18 (List.range 24) q1
    (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩ gate >>= fun o ↦
  if o.2.d.wired = true ∧ endB (kd 23) o.1.w = true then
    treeEndK (kd 23) 18 q2 o.1 gate >>= fun en ↦ pure (⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩, o.2.d)
  else failE (⟨hd.δ, hd.ρ, hd.dd, hd.u, [], []⟩, o.2.d) one gate

/-- **At today's kinds and schedule the top gadget is today's `rideG`.** -/
theorem rideGK_kdK (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : rideGK Ride.kdK Ride.P2 Ti pubC ain yIn own ownY a gate = rideG Ti pubC ain yIn own ownY a gate := by
  simp only [rideGK, rideG, aWireK_kdK, laysRGK_kdK]
  rfl

end Lvm6.QR

#print axioms Lvm6.QK.En.treeEndGK_har
#print axioms Lvm6.QR.laysRGK_runs
#print axioms Lvm6.QR.rideGK_kdK
#print axioms Lvm6.QR.layersRKW_eq
