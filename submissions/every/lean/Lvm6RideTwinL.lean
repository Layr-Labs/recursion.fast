-- New for M-c3u (C7 stage 2, package 3, item C, second part): the fast twin of the close with riders, the host layers
-- with riders, and the tree program hosting riders (`Lvm6RideProg.treeProgR`), for any fast driver that is a twin of
-- the specification driver (`Lvm6RideTwin.DriverTwin`).
import Lvm6RideTwin
import Lvm6VTwH
import Lvm6VTwK

/-!
# Fast twins of the host layers with riders and of the tree program

* `fCloseR`/**`tw_closeR`** (the close: today's layer tail with `Σ μ b` on the right side, the held claims).
* `tw_rideRoundsL` (`tw_rideRounds` with the number of challenges), `fRoundsR`/`tw_roundsR` (the 11 position rounds,
  layer 0's three vacuous), `fLayerR`/**`tw_layerR`**, `fLayersR`/**`tw_layersR`**.
* `fTreeProgR`/**`tw_treeProgR`**: the fast tree phase hosting riders is a twin of `treeProgR D P κ` for every fast
  driver `DF` with `DriverTwin D DF dd`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

variable {σ σF : Type}

/-! ## The close with riders -/

/-- **The fast close with riders**: `t`, the riders' claims `bs`, the check against `lv.2 + Σ μ b`, `β`, the next
claim (weights `T(eqZ ⊗ laneWA eqL β)`), the held claims. -/
def fCloseR (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim) (s : FE2)
    (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF σF) :=
  VF.bind (fE2Reads 3) fun t =>
  VF.bind (fE2Reads (inflightAt P L).length) fun bs =>
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
      lv.2 + fBsum P L acts bs)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩,
    { st with held := heldOfF P L st.held bs })

/-- The decoding of a layer's result. -/
def lsD (dd : σF → σ) (r : LClaim × StF σF) : KClaim E2 × St σ := (r.1.dec, r.2.dec dd)

theorem tw_closeR (dd : σF → σ) (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF)
    (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF (lsD dd) (closeR P L (actsD acts) (st.dec dd) c.dec (FE2.toE2 s) (point.map FE2.toE2) (scD lv))
      (fCloseR P L acts st c s point lv) := by
  unfold closeR fCloseR
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_bind (tw_e2Reads _) fun bs => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr ?_ ?_) (toE2_eq_iff _ _)
    · have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
      change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
      rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
      simp only [← coe_tE, map_add, map_mul, map_sumF, map_getD, map_instWeightsF, map_eqKernelAF, LClaim.dec,
        scD, List.map_take, List.map_drop]
    · rw [toE2_add', ← bsum_dec]
      rfl
  · refine Prod.ext ?_ ?_
    · show LClaim.dec _ = (⟨_, _, _, _⟩ : KClaim E2)
      have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
      simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD]
      rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_instWeightsF, map_eqKernelAF,
        map_eqKernelAF, List.map_take, List.map_drop]
    · show StF.dec dd _ = St.mk _ _ _
      unfold StF.dec
      congr 1
      funext r
      exact (held_dec P L st.held bs r).symm

/-! ## The position rounds with their number of challenges -/

theorem tw_rideRoundsL {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (L : ℕ) :
    ∀ (hs : List ℕ) (c : FE2) (acts : List (Ride.Rider × FE2)) (st : StF σF),
    TwinP (fun r => r.1.length = hs.length) (rrD dd)
      (rideRounds D P L hs (FE2.toE2 c) (actsD acts) (st.dec dd)) (fRideRounds DF P L hs c acts st)
  | [], _, _, _ => twP_pure rfl rfl
  | h :: hs, c, acts, st => by
    refine tw_bindG (tw_joins hD st (startsAt P L h) c acts) fun ja => ?_
    refine tw_bindG (tw_roundPoly 4 ja.1 none) fun msg => ?_
    refine tw_bindG (tw_e2Sample gC3) fun x => ?_
    show Twin _ (ends D (actsD ja.2) (endingAt P L h) (polyEvalF (msg.map FE2.toE2) (FE2.toE2 x))
      (bindPt P L h (FE2.toE2 x) (st.dec dd)) >>= fun ec =>
        rideRounds D P L hs ec.1 (actsD ja.2) ec.2 >>= fun res => pure (FE2.toE2 x :: res.1, res.2)) _
    rw [← toE2_polyEvalF, ← dec_bindPt]
    refine tw_bindG (tw_ends hD ja.2 _ _ _) fun ec => ?_
    exact twP_bind (tw_rideRoundsL hD P L hs ec.1 ja.2 ec.2) fun res hres =>
      twP_pure rfl (by simp [hres])

/-- The fast position rounds of host layer `L` (layer 0: rounds 8–10 vacuous). -/
def fRoundsR (DF : DriverF σF) (P : List Ride.Stretch) (L : ℕ) (v : FE2) (st : StF σF) :
    VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF) :=
  if L = 0 then
    VF.bind (fRideRounds DF P L (List.range 8) v [] st) fun rr =>
      VF.bind (fVacRounds gC3 rr.2.1 4 3) fun w => VF.pure (rr.1 ++ w.1, w.2, rr.2.2.1, rr.2.2.2)
  else fRideRounds DF P L (List.range 11) v [] st

theorem tw_roundsR {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (L : ℕ) (v : FE2) (st : StF σF) :
    TwinP (fun r => r.1.length = 11) (rrD dd)
      (if L = 0 then
          rideRounds D P L (List.range 8) (FE2.toE2 v) [] (st.dec dd) >>= fun rr =>
            vacRoundsE2 gC3 rr.2.1 4 3 >>= fun w => pure (rr.1 ++ w.1, w.2, rr.2.2.1, rr.2.2.2)
        else rideRounds D P L (List.range 11) (FE2.toE2 v) [] (st.dec dd))
      (fRoundsR DF P L v st) := by
  unfold fRoundsR
  by_cases hL : L = 0
  · simp only [if_pos hL]
    refine twP_bind (tw_rideRoundsL hD P L (List.range 8) v [] st) fun rr hrr => ?_
    refine twP_bind (tw_vacRoundsL gC3 4 rr.2.1 3) fun w hw => twP_pure ?_ ?_
    · simp [rrD, scD, actsD]
    · simp only [List.length_append, List.length_range] at hrr ⊢
      omega
  · simp only [if_neg hL]
    have h := tw_rideRoundsL hD P L (List.range 11) v [] st
    exact twin_monoF h fun _ _ _ hb => ⟨hb.1, by simpa using hb.2⟩

/-! ## The host layers -/

/-- **The fast host layer with riders** (`layerR`). -/
def fLayerR (DF : DriverF σF) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim) (st : StF σF) :
    VF (LClaim × StF σF) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ L c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fRoundsR DF P L vp.1 st) fun rr =>
  fCloseR P L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1)

theorem tw_layerR {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim) (st : StF σF) :
    TwinF (lsD dd) (layerR D P κ L c.dec (st.dec dd)) (fLayerR DF P κ L c st) := by
  unfold layerR fLayerR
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
    refine twP_bind (tw_roundsR hD P L vp.1 st) fun rr hrr => ?_
    exact tw_closeR dd P L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1) hrr

/-- **The fast host layers** `Ls`, in order. -/
def fLayersR (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → LClaim → StF σF → VF (LClaim × StF σF)
  | [], c, st => VF.pure (c, st)
  | L :: Ls, c, st => VF.bind (fLayerR DF P κ L c st) fun r => fLayersR DF P κ Ls r.1 r.2

theorem tw_layersR {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (κ : ℕ) : ∀ (Ls : List ℕ) (c : LClaim) (st : StF σF),
    TwinF (lsD dd) (layersR D P κ Ls c.dec (st.dec dd)) (fLayersR DF P κ Ls c st)
  | [], _, _ => tw_pure rfl
  | L :: Ls, c, st => tw_bind (tw_layerR hD P κ L c st) fun r => tw_layersR hD P κ Ls r.1 r.2

/-! ## The tree phase hosting riders -/

/-- **The fast tree phase hosting riders** (`treeProgR`). -/
def fTreeProgR (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) : VF (TreeOutF × σF) :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind DF.pre fun d =>
  VF.bind (fLayersR DF P κ (List.range 24) (fFirst (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o'))
    ⟨d, fun _ => [], fun _ => 0⟩) fun r =>
  VF.bind (fTreeEnd6 κ (toKF r.1)) fun en =>
  VF.pure (⟨δ, ρ, dd, u, oLowF u dd ++ o', ⟨lanes, r.1⟩, en⟩, r.2.d)

/-- The decoding of the tree phase's result. -/
def trD (dd : σF → σ) (r : TreeOutF × σF) : TreeOut × σ := (r.1.dec, dd r.2)

theorem st0_dec (dd : σF → σ) (d : σF) :
    (⟨dd d, fun _ => [], fun _ => 0⟩ : St σ) = StF.dec dd ⟨d, fun _ => [], fun _ => 0⟩ := by
  simp only [StF.dec, List.map_nil, toE2_zero']

/-- **The fast tree phase hosting riders is a twin of `treeProgR`** for every fast driver meeting `DriverTwin`. -/
theorem tw_treeProgR {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (κ : ℕ) :
    TwinF (trD dd) (treeProgR D P κ) (fTreeProgR DF P κ) := by
  unfold treeProgR fTreeProgR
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
  refine tw_bind (tw_layersR hD P κ (List.range 24) _ _) fun r => ?_
  rw [show treeEnd6 κ (lsD dd r).1 = treeEnd6 κ (toKF r.1).dec from congrArg (treeEnd6 κ) (toKF_dec r.1).symm]
  exact tw_bind (tw_treeEnd6 _ _) fun en => tw_pure rfl

end Lvm6.K.RideP
