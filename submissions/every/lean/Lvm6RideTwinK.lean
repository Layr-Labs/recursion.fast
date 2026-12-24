-- New for M-f1 (H(0) fold, package F1): the fast twin of the tree phase hosting riders over host layers of either
-- kind (`Lvm6RideProgK.treeProgRK`), for any fast driver that is a twin of the specification driver.
import Lvm6RideTwinL
import Lvm6RideProgK
import Lvm6KHTw

/-!
# Fast twins of the host layers of either kind

* `fRideRoundsN`/`tw_rideRoundsN`: the host rounds with the count per round.
* `fPivotR`/**`tw_pivotR`**: the pivot with riders in flight (`m₀ m₁`, the held claims, `β`; the next claim is
  M-f2's `Lvm6.V.fPivotNext`, whose decoding is `KH.pivotClaim`, `fPivotNext_dec`).
* `fLayerRH`/`tw_layerRH`, `fLayerRK`/`tw_layerRK`, `fLayersRK`/`tw_layersRK`, `fTreeProgRK`/**`tw_treeProgRK`**;
  `fTreeProgRK_kdK`: at `kdK` the fast tree phase is `fTreeProgR`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

variable {σ σF : Type}

/-- The fast host rounds with the count per round (`rideRoundsN`). -/
def fRideRoundsN (DF : DriverF σF) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF σF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    VF.bind (fJoins DF st (startsAt P L h) c acts) fun ja =>
    VF.bind (fRoundPoly (cnt h) ja.1 none) fun msg => VF.bind (fE2Sample gC3) fun x =>
    VF.bind (fEnds DF ja.2 (endingAt P L h) (polyEvalF msg x) (fBindPt P L h x st)) fun ec =>
    VF.bind (fRideRoundsN DF P L cnt hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

theorem tw_rideRoundsN {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ) (c : FE2) (acts : List (Ride.Rider × FE2)) (st : StF σF),
    TwinP (fun r => r.1.length = hs.length) (rrD dd)
      (rideRoundsN D P L cnt hs (FE2.toE2 c) (actsD acts) (st.dec dd)) (fRideRoundsN DF P L cnt hs c acts st)
  | [], _, _, _ => twP_pure rfl rfl
  | h :: hs, c, acts, st => by
    refine tw_bindG (tw_joins hD st (startsAt P L h) c acts) fun ja => ?_
    refine tw_bindG (tw_roundPoly (cnt h) ja.1 none) fun msg => ?_
    refine tw_bindG (tw_e2Sample gC3) fun x => ?_
    show Twin _ (ends D (actsD ja.2) (endingAt P L h) (polyEvalF (msg.map FE2.toE2) (FE2.toE2 x))
      (bindPt P L h (FE2.toE2 x) (st.dec dd)) >>= fun ec =>
        rideRoundsN D P L cnt hs ec.1 (actsD ja.2) ec.2 >>= fun res => pure (FE2.toE2 x :: res.1, res.2)) _
    rw [← toE2_polyEvalF, ← dec_bindPt]
    refine tw_bindG (tw_ends hD ja.2 _ _ _) fun ec => ?_
    exact twP_bind (tw_rideRoundsN hD P L cnt hs ec.1 ja.2 ec.2) fun res hres =>
      twP_pure rfl (by simp [hres])

/-! ## The pause weight (`heldFac`, `bsumP`) -/

/-- The fast `heldFac`: the product of the challenges `xs` of the rounds after the stretch's last ridden round. -/
def heldFacF (nh : ℕ) (s : Ride.Stretch) (xs : List FE2) : FE2 :=
  ((List.range' (s.h₀ + s.n) (nh - (s.h₀ + s.n))).map fun h => xs.getD h 0).prod

/-- The fast `bsumP`: `Σ μ_j · heldFac_j · b_j` over the riders in flight. -/
def fBsumP (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (nh : ℕ) (xs : List FE2)
    (bs : List FE2) : FE2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => muOfF acts sx.r * heldFacF nh sx xs * b) (inflightAt P L) bs).sum

theorem toE2_prodF (l : List FE2) : FE2.toE2 l.prod = (l.map FE2.toE2).prod := by
  induction l with
  | nil => simp only [List.prod_nil, List.map_nil, toE2_one']
  | cons a l ih => rw [List.prod_cons, toE2_mul', ih, List.map_cons, List.prod_cons]

theorem heldFac_dec (nh : ℕ) (s : Ride.Stretch) (xs : List FE2) :
    heldFac nh s (xs.map FE2.toE2) = FE2.toE2 (heldFacF nh s xs) := by
  unfold heldFac heldFacF
  rw [toE2_prodF, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun h _ ↦ (toE2_getD xs h).symm)

theorem bsumP_dec (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (nh : ℕ) (xs : List FE2)
    (bs : List FE2) :
    bsumP P L (actsD acts) nh (xs.map FE2.toE2) (bs.map FE2.toE2) = FE2.toE2 (fBsumP P L acts nh xs bs) := by
  unfold bsumP fBsumP
  generalize inflightAt P L = ss
  induction ss generalizing bs with
  | nil => simp [toE2_zero']
  | cons sx ss ih =>
    cases bs with
    | nil => simp [toE2_zero']
    | cons b bs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [ih bs, toE2_add', toE2_mul', toE2_mul', muOf_dec, heldFac_dec]

/-- **The fast pivot with riders in flight** (`pivotR`). -/
def fPivotR (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim) (s : FE2)
    (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF σF) :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Reads (inflightAt P L).length) fun bs =>
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (fPivotNext c s point (lv.1.take 6) (lv.1.drop 6) (lv.2 + fBsumP P L acts 9 lv.1 bs) (m.getD 0 0)
      (m.getD 1 0) beta,
    { st with held := heldOfF P L st.held bs })

theorem tw_pivotR (dd : σF → σ) (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF)
    (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 9) :
    TwinF (lsD dd) (pivotR P L (actsD acts) (st.dec dd) c.dec (FE2.toE2 s) (point.map FE2.toE2) (scD lv))
      (fPivotR P L acts st c s point lv) := by
  unfold pivotR fPivotR
  refine tw_bind (tw_e2Reads 2) fun m => ?_
  refine tw_bind (tw_e2Reads _) fun bs => ?_
  refine tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_
  refine Prod.ext ?_ ?_
  · show LClaim.dec _ = _
    rw [fPivotNext_dec c s point (lv.1.take 6) (lv.1.drop 6) (by simp [hlv]) (by simp [hlv])]
    simp only [scD, List.map_take, List.map_drop, toE2_add', bsumP_dec, toE2_getD]
  · show StF.dec dd _ = St.mk _ _ _
    unfold StF.dec
    congr 1
    funext r
    exact (held_dec P L st.held bs r).symm

/-- **The fast `H` host layer with riders** (`layerRH`). -/
def fLayerRH (DF : DriverF σF) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim)
    (st : StF σF) : VF (LClaim × StF σF) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ L c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fRideRoundsN DF P L (cntR kd P L) (List.range 9) vp.1 [] st) fun rr =>
  fPivotR P L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1)

theorem tw_layerRH {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim) (st : StF σF) :
    TwinF (lsD dd) (layerRH D kd P κ L c.dec (st.dec dd)) (fLayerRH DF kd P κ L c st) := by
  unfold layerRH fLayerRH
  refine tw_bind (tw_e2Reads _) fun product => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s => ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF Shape.tape κ L c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG Shape.tape κ L c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
    refine twP_bind (tw_rideRoundsN hD P L (cntR kd P L) (List.range 9) vp.1 [] st) fun rr hrr => ?_
    exact tw_pivotR dd P L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1) (by simpa using hrr)

/-- **The fast host layer of the kind `kd L`.** -/
def fLayerRK (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim)
    (st : StF σF) : VF (LClaim × StF σF) :=
  match kd L with
  | .K => fLayerR DF P κ L c st
  | .H => fLayerRH DF kd P κ L c st

theorem tw_layerRK {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim) (st : StF σF) :
    TwinF (lsD dd) (layerRK kd D P κ L c.dec (st.dec dd)) (fLayerRK kd DF P κ L c st) := by
  cases hk : kd L with
  | K =>
    rw [layerRK_K hk, show fLayerRK kd DF P κ L c st = fLayerR DF P κ L c st by simp only [fLayerRK, hk]]
    exact tw_layerR hD P κ L c st
  | H =>
    rw [layerRK_H hk, show fLayerRK kd DF P κ L c st = fLayerRH DF kd P κ L c st by simp only [fLayerRK, hk]]
    exact tw_layerRH hD kd P κ L c st

/-- **The fast host layers of the kinds `kd`** `Ls`, in order. -/
def fLayersRK (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → LClaim → StF σF → VF (LClaim × StF σF)
  | [], c, st => VF.pure (c, st)
  | L :: Ls, c, st => VF.bind (fLayerRK kd DF P κ L c st) fun r => fLayersRK kd DF P κ Ls r.1 r.2

theorem tw_layersRK {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) : ∀ (Ls : List ℕ) (c : LClaim) (st : StF σF),
    TwinF (lsD dd) (layersRK kd D P κ Ls c.dec (st.dec dd)) (fLayersRK kd DF P κ Ls c st)
  | [], _, _ => tw_pure rfl
  | L :: Ls, c, st => tw_bind (tw_layerRK hD kd P κ L c st) fun r => tw_layersRK hD kd P κ Ls r.1 r.2

/-- **The fast tree phase hosting riders on layers of the kinds `kd`** (`treeProgRK`). -/
def fTreeProgRK (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) : VF (TreeOutF × σF) :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind DF.pre fun d =>
  VF.bind (fLayersRK kd DF P κ (List.range 24) (fFirst (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o'))
    ⟨d, fun _ => [], fun _ => 0⟩) fun r =>
  VF.bind (fTreeEnd6 κ (toKF r.1)) fun en =>
  VF.pure (⟨δ, ρ, dd, u, oLowF u dd ++ o', ⟨lanes, r.1⟩, en⟩, r.2.d)

/-- **The fast tree phase hosting riders on layers of the kinds `kd` is a twin of `treeProgRK kd`** for every fast
driver meeting `DriverTwin`. -/
theorem tw_treeProgRK {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    TwinF (trD dd) (treeProgRK kd D P κ) (fTreeProgRK kd DF P κ) := by
  unfold treeProgRK fTreeProgRK
  refine tw_bind (tw_kReads 4) fun δ => tw_bind (tw_gPoint _ _) fun ρ => tw_bind (tw_e2Reads 8) fun ddv =>
    tw_bind (tw_e2Sample _) fun u => tw_bind (tw_e2Reads 21) fun o' => tw_bind (tw_gPoint _ _) fun lanes =>
    tw_bind hD.pre fun d => ?_
  rw [← List.map_cons, ← map_oLowF, ← List.map_append]
  have h : ∀ inst out : List FE2, (fFirst inst (lanes.take 2 ++ [0, 0, 0]) out).dec =
      firstClaimT (inst.map FE2.toE2) ((lanes.map FE2.toE2).take 2 ++ [0, 0, 0]) (out.map FE2.toE2) := by
    intro inst out
    have h1 := fFirst_dec inst (lanes.take 2 ++ [0, 0, 0]) out
    simp only [List.map_append, List.map_take, List.map_cons, List.map_nil, FE2.toE2_zero] at h1
    exact h1
  rw [← h, st0_dec dd d]
  refine tw_bind (tw_layersRK hD kd P κ (List.range 24) _ _) fun r => ?_
  rw [show treeEnd6 κ (lsD dd r).1 = treeEnd6 κ (toKF r.1).dec from congrArg (treeEnd6 κ) (toKF_dec r.1).symm]
  exact tw_bind (tw_treeEnd6 _ _) fun en => tw_pure rfl

theorem fLayersRK_kdK (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) :
    ∀ (Ls : List ℕ) (c : LClaim) (st : StF σF), fLayersRK Ride.kdK DF P κ Ls c st = fLayersR DF P κ Ls c st
  | [], _, _ => rfl
  | L :: Ls, c, st => by
    simp only [fLayersRK, fLayersR, show fLayerRK Ride.kdK DF P κ L c st = fLayerR DF P κ L c st from rfl]
    congr 1; funext r; exact fLayersRK_kdK DF P κ Ls r.1 r.2

theorem fTreeProgRK_kdK (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) :
    fTreeProgRK Ride.kdK DF P κ = fTreeProgR DF P κ := by
  simp only [fTreeProgRK, fTreeProgR, fLayersRK_kdK]

end Lvm6.K.RideP
