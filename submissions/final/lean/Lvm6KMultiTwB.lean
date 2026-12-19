-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 3, S = 8, packBits = 0) sponge
-- caller (`spCaller6Multi`) with the A-layer (v1) on all three layers and the typed riders (`layersR`).
import Lvm6KMultiSpongeB
import Lvm6VTwS
import Lvm6VM2K
import Lvm6VPhiU

set_option autoImplicit false

namespace Lvm6.VBMulti

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.KBB
open Finset

/-! ## The A-layer twins (`FE2`) -/

theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

/-- `toE2` of a column coefficient of the A-layer's functional (a polynomial in `w, p, m₀, m₁, β`). -/
theorem toE2_aCol (w p : List FE2) (m0 m1 beta : FE2) (x y z : ℕ) :
    FE2.toE2 (aCol w p m0 m1 beta x y z) =
      aCol (w.map FE2.toE2) (p.map FE2.toE2) (FE2.toE2 m0) (FE2.toE2 m1) (FE2.toE2 beta) x y z := by
  rw [← coe_tE]
  rcases x with _ | _ | _ | _ | x <;>
    simp only [aCol, aCm, aCb, aE, aC1, aW, map_add, map_mul, map_pow, apply_ite, map_eqAtF, map_getD]

/-- `toE2` commutes with the A-layer's functional. -/
theorem toE2_aFunctional (w p : List FE2) (m0 m1 beta : FE2) :
    (aFunctional w p m0 m1 beta).map FE2.toE2 =
      aFunctional (w.map FE2.toE2) (p.map FE2.toE2) (FE2.toE2 m0) (FE2.toE2 m1) (FE2.toE2 beta) := by
  simp only [aFunctional, List.map_map]
  exact List.map_congr_left fun j _ => toE2_aCol _ _ _ _ _ _ _ _

/-- The A-layer's pivot in `FE2` (`layerTailA`). -/
def fLayerTailA (w p point : List FE2) (v : FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
    .mat (linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)).toArray⟩

theorem tw_layerTailA (w p point : List FE2) (v : FE2) :
    TwinF LClaim.dec (layerTailA (w.map FE2.toE2) (p.map FE2.toE2) (point.map FE2.toE2) (FE2.toE2 v))
      (fLayerTailA w p point v) := by
  unfold layerTailA fLayerTailA
  refine tw_bind (tw_e2Reads 2) fun m => tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_
  simp only [LClaim.dec, WRep.dec, List.map_nil]
  rw [← coe_tE, map_linearTransposeF, coe_tE, toE2_aFunctional]
  simp only [← coe_tE, map_add, map_mul, map_sub, aC1, map_eqAtF, map_getD]

/-- The weights of a fast claim, materialized, decode to its weights. -/
theorem arr_toList_dec (W : WRep) : W.arr.toList.map FE2.toE2 = W.dec := by
  have := congrArg KClaim.weights (toKF_dec ⟨0, [], [], W⟩)
  simpa only [toKF, KClaimF.dec, LClaim.dec] using this

/-- One A-layer in `FE2` (`layerA`). -/
def fLayerA (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC2 vp.1 3 (List.replicate 9 none)) fun lv =>
  fLayerTailA c.W.arr.toList lv.1 vp.2 lv.2

theorem dec_iotaVal (h step : ℕ) (c : LClaim) :
    c.dec.value + iotaSB h step c.dec = FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
  have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
  rw [hiota, toE2_add', LClaim.dec]
  congr 1
  rw [← coe_tE, map_iotaGB]
  congr 1
  funext x
  exact (toE2_rc c.W x).symm

theorem tw_layerA (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layerA h step c.dec) (fLayerA h step c) := by
  unfold layerA fLayerA
  have hw : c.dec.weights = c.W.arr.toList.map FE2.toE2 := (arr_toList_dec c.W).symm
  rw [dec_iotaVal, hw]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  exact tw_bind (tw_sumcheckPlain gC2 3 9 vp.1) fun lv => tw_layerTailA c.W.arr.toList lv.1 vp.2 lv.2

/-! ## The typed riders' twins (`FE2`) -/

/-- `RideSt` in the word field. -/
structure RideStF where
  rx : List FE2
  γ : FE2
  ρ : FE2
  ry : List FE2

/-- Its value in `E2`. -/
def RideStF.dec (s : RideStF) : RideSt :=
  ⟨s.rx.map FE2.toE2, FE2.toE2 s.γ, FE2.toE2 s.ρ, s.ry.map FE2.toE2⟩

/-- `RideOut` in the word field. -/
structure RideOutF where
  rx : List FE2
  γ : FE2
  ry : List FE2
  fin : FE2

/-- Its value in `E2`. -/
def RideOutF.dec (o : RideOutF) : RideOut :=
  ⟨o.rx.map FE2.toE2, FE2.toE2 o.γ, o.ry.map FE2.toE2, FE2.toE2 o.fin⟩

/-- The decoding of `layerAP`'s value. -/
def lpD (r : LClaim × List FE2) : KClaim E2 × List E2 := (r.1.dec, r.2.map FE2.toE2)

/-- The decoding of `layerR`'s value. -/
def lrD (r : LClaim × RideStF) : KClaim E2 × RideSt := (r.1.dec, r.2.dec)

/-- The decoding of `rideTurn`'s value. -/
def t3D (r : FE2 × FE2 × FE2) : E2 × E2 × E2 := (FE2.toE2 r.1, FE2.toE2 r.2.1, FE2.toE2 r.2.2)

/-- One A-layer in `FE2`, returning the position point too (`layerAP`). -/
def fLayerAP (h step : ℕ) (c : LClaim) : VF (LClaim × List FE2) :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC2 vp.1 3 (List.replicate 9 none)) fun lv =>
  VF.bind (fLayerTailA c.W.arr.toList lv.1 vp.2 lv.2) fun c' => VF.pure (c', lv.1)

theorem tw_layerAP (h step : ℕ) (c : LClaim) :
    TwinF lpD (layerAP h step c.dec) (fLayerAP h step c) := by
  unfold layerAP fLayerAP
  have hw : c.dec.weights = c.W.arr.toList.map FE2.toE2 := (arr_toList_dec c.W).symm
  rw [dec_iotaVal, hw]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  exact tw_bind (tw_sumcheckPlain gC2 3 9 vp.1) fun lv =>
    tw_bind (tw_layerTailA c.W.arr.toList lv.1 vp.2 lv.2) fun c' => tw_pure rfl

/-- The riders' start in `FE2` (`rideStart`). -/
def fRideStart : VF (List FE2 × FE2) :=
  VF.bind (fE2Samples gC1 5) fun τ => VF.bind (fE2Sample gC1) fun μ => VF.pure (τ, μ)

theorem tw_rideStart : TwinF scD rideStart fRideStart := by
  unfold rideStart fRideStart
  exact tw_bind (tw_e2Samples gC1 5) fun τ => tw_bind (tw_e2Sample gC1) fun μ => tw_pure rfl

/-- `rideFin` in the word field. -/
def rideFinF (v : List FE2) : FE2 := v.getD 0 0 * v.getD 1 0 + v.getD 2 0

/-- `rideBatch` in the word field. -/
def rideBatchF (γ : FE2) (v : List FE2) : FE2 := v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0

/-- The zerocheck's end and the wiring's start in `FE2` (`rideTurn`). -/
def fRideTurn (τ : List FE2) (μ : FE2) (p : List FE2) (v : FE2) : VF (FE2 × FE2 × FE2) :=
  VF.bind (fE2Reads 3) fun abc => VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρ =>
    VF.pure (γ, ρ, v + μ * (eqEvalF τ p * rideFinF abc) + ρ * rideBatchF γ abc)

theorem tw_rideTurn (τ : List FE2) (μ : FE2) (p : List FE2) (v : FE2) :
    TwinF t3D (rideTurn (τ.map FE2.toE2) (FE2.toE2 μ) (p.map FE2.toE2) (FE2.toE2 v)) (fRideTurn τ μ p v) := by
  unfold rideTurn fRideTurn
  refine tw_bind (tw_e2Reads 3) fun abc => tw_bind (tw_e2Sample gC2) fun γ =>
    tw_bind (tw_e2Sample gC1) fun ρ => tw_pure ?_
  simp only [t3D, rideFinF, rideBatchF, rideFin, rideBatch, ← coe_tE, map_add, map_mul, map_pow, map_getD,
    map_eqEvalF]

/-- The A-layer that hosts the riders' start, in `FE2` (`layerR`). -/
def fLayerR (h step : ℕ) (c : LClaim) : VF (LClaim × RideStF) :=
  VF.bind fRideStart fun tm =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 5 none)) fun l5 =>
  VF.bind (fRideTurn tm.1 tm.2 l5.1 l5.2) fun t =>
  VF.bind (fSumcheck gC2 t.2.2 3 (List.replicate 4 none)) fun l4 =>
  VF.bind (fLayerTailA c.W.arr.toList (l5.1 ++ l4.1) vp.2 l4.2) fun c' =>
  VF.pure (c', ⟨vp.2 ++ l5.1, t.1, t.2.1, l4.1⟩)

theorem tw_layerR (h step : ℕ) (c : LClaim) :
    TwinF lrD (layerR h step c.dec) (fLayerR h step c) := by
  unfold layerR fLayerR
  have hw : c.dec.weights = c.W.arr.toList.map FE2.toE2 := (arr_toList_dec c.W).symm
  rw [dec_iotaVal, hw]
  refine tw_bind tw_rideStart fun tm => ?_
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine tw_bind (tw_sumcheckPlain gC3 4 5 vp.1) fun l5 => ?_
  refine tw_bind (tw_rideTurn tm.1 tm.2 l5.1 l5.2) fun t => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 4 t.2.2) fun l4 => ?_
  have ht := tw_layerTailA c.W.arr.toList (l5.1 ++ l4.1) vp.2 l4.2
  rw [List.map_append] at ht
  exact tw_bind ht fun c' => tw_pure (by simp only [lrD, RideStF.dec, List.map_append]; rfl)

/-- The three A-layers with the riders, in `FE2` (`layersR`). -/
def fLayersR (h : ℕ) (c : LClaim) : VF (LClaim × RideStF) :=
  VF.bind (fLayerA h 0 c) fun c1 =>
  VF.bind (fLayerR h 1 c1) fun cr =>
  VF.bind (fLayerAP h 2 cr.1) fun c3 => VF.pure (c3.1, { cr.2 with ry := cr.2.ry ++ c3.2 })

theorem tw_layersR (h : ℕ) (c : LClaim) : TwinF lrD (layersR h c.dec) (fLayersR h c) :=
  tw_bind (tw_layerA h 0 c) fun c1 => tw_bind (tw_layerR h 1 c1) fun cr =>
    tw_bind (tw_layerAP h 2 cr.1) fun c3 =>
      tw_pure (by simp only [lrD, lpD, RideStF.dec, List.map_append])

/-! ## Fast unpacked multi-segment first claim, head, input end, and caller -/

/-- Layer-0 weights indexed by `(r_x:3, r_y:3)` in `FE2`. -/
def firstWArrXY (rx ry : List FE2) : Array FE2 :=
  ((List.range keccakBits).map fun j =>
    eqAtF rx ((j / 64) % 5) * eqAtF ry ((j / 64) / 5) * xsTab.getD (j % 64) 0).toArray

theorem firstWArrXY_dec (rx ry : List FE2) :
    (firstWArrXY rx ry).toList.map FE2.toE2 =
      firstWeightsXYF (rx.map FE2.toE2) (ry.map FE2.toE2) := by
  simp only [firstWArrXY, List.toList_toArray, List.map_map, firstWeightsXYF]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by simpa [keccakBits] using hj
  simp only [Function.comp_apply]
  rw [xsTab_getD (Nat.mod_lt _ (by norm_num)), toE2_mul', toE2_mul', toE2_eqAtF, toE2_eqAtF]
  exact congrArg (HMul.hMul _) (toE2_algebraMap _)

def fFirstMulti (inst segment rx ry : List FE2) (committed : FE2) : LClaim :=
  ⟨committed, [], inst ++ segment, .mat (firstWArrXY rx ry)⟩

theorem fFirstMulti_dec (inst segment rx ry : List FE2) (committed : FE2) :
    (fFirstMulti inst segment rx ry committed).dec = firstClaimB (inst.map FE2.toE2)
      (segment.map FE2.toE2) (rx.map FE2.toE2) (ry.map FE2.toE2) [] (FE2.toE2 committed) := by
  simp only [fFirstMulti, LClaim.dec, WRep.dec, firstClaimB, firstWArrXY_dec, List.getD_nil,
    mul_zero, add_zero, List.map_append, List.map_nil]

def midWtMultiF (rseg rxy ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 8, eqAtF rseg m *
    ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) *
      (eqAtF (rxy.take 3) (l % 5) * eqAtF (rxy.drop 3) (l / 5))

theorem toE2_midWtMultiF (rseg rxy ϱ : List FE2) :
    FE2.toE2 (midWtMultiF rseg rxy ϱ) =
      midWtB (rseg.map FE2.toE2) (rxy.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtMultiF, midWtB, ← coe_tE, map_mul, map_sum, map_eqAtF, List.map_take, List.map_drop]

/-- The decoding of the head's value. -/
def hrD (r : HeadOutF × RideStF) : Lvm6.K.HeadOut × RideSt := (r.1.dec, r.2.dec)

def fKHead6Multi (h : ℕ) (inst sl : List FE2) : VF (HeadOutF × RideStF) :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun ctot =>
  VF.bind (fLayersR h (fFirstMulti inst (sl.take 3) rx ry ctot)) fun cr =>
  VF.pure (⟨sl, ctot, cr.1, [], ctot⟩, cr.2)

theorem tw_kHead6Multi (h : ℕ) (inst sl : List FE2) (_hsl : sl.length = 9) :
    TwinF hrD (kHead6Multi h (inst.map FE2.toE2) (sl.map FE2.toE2))
      (fKHead6Multi h inst sl) := by
  unfold kHead6Multi fKHead6Multi
  refine tw_bind tw_e2Read fun ctot => ?_
  simp only [← List.map_take, ← List.map_drop, ← fFirstMulti_dec]
  exact tw_bind (tw_layersR h _) fun cr => tw_pure rfl

/-! ## The input end (`rf6`): eight slot rounds, then the bit-linear claim -/

/-- `EndOutB` in the word field. -/
structure EndOutBF where
  ϱ : List FE2
  pt : List FE2
  om : List FE2
  v : FE2

/-- Its value in `E2`. -/
def EndOutBF.dec (o : EndOutBF) : EndOutB :=
  ⟨o.ϱ.map FE2.toE2, o.pt.map FE2.toE2, o.om.map FE2.toE2, FE2.toE2 o.v⟩

/-- The decoding of the multi-segment sponge core's value. -/
def coreDB (r : HeadOutF × EndOutBF) : Lvm6.K.HeadOut × EndOutB := (r.1.dec, r.2.dec)

/-- The decoding of the multi-segment sponge caller's value. -/
def spDB (r : List FE2 × List FE2 × (HeadOutF × EndOutBF)) : SpOutB :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, coreDB r.2.2)

/-- `spOmB` in the word field: the 64 weights `ω_z = spWtB r_seg w σ z` of the bit claim. -/
def spOmF (h : ℕ) (c : KClaimF) (slot : List FE2) : List FE2 :=
  (List.range 64).map fun z => ∑ m ∈ range 8, eqAtF (c.point.drop h) m *
    ∑ l ∈ range 25, eqAtF slot (25 * m + l) * c.weights.getD (64 * l + z) 0

theorem map_spOmF (h : ℕ) (c : KClaimF) (slot : List FE2) :
    (spOmF h c slot).map FE2.toE2 = spOmB h c.dec (slot.map FE2.toE2) := by
  simp only [spOmF, spOmB, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, spWtB, ← coe_tE, map_sum, map_mul]
  simp only [coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, KClaimF.dec]

/-- The decoding of the input end's value. -/
def enD (r : EndOutBF × RideOutF) : EndOutB × RideOut := (r.1.dec, r.2.dec)

/-- The decoding of the core's value with the riders' output. -/
def coreRD (r : (HeadOutF × EndOutBF) × RideOutF) : (Lvm6.K.HeadOut × EndOutB) × RideOut := (coreDB r.1, r.2.dec)

/-- The decoding of the caller's value with the riders' output. -/
def spRD (r : (List FE2 × List FE2 × (HeadOutF × EndOutBF)) × RideOutF) : SpOutB × RideOut := (spDB r.1, r.2.dec)

def fSpongeEnd6Multi (h : ℕ) (c : KClaimF) (s : RideStF) : VF (EndOutBF × RideOutF) :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind fReadF fun wfin =>
  VF.pure (⟨lv.1, c.point.take h ++ lv.1, spOmF h c lv.1, lv.2 + s.ρ * wfin⟩, ⟨s.rx, s.γ, s.ry ++ lv.1, wfin⟩)

theorem tw_spongeEnd6Multi (h : ℕ) (c : KClaimF) (s : RideStF) :
    TwinF enD (spongeEnd6Multi h c.dec s.dec) (fSpongeEnd6Multi h c s) := by
  rw [spongeEnd6Multi]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 c.value) fun lv => tw_bind tw_e2Read fun wfin => tw_pure ?_
  simp only [enD, EndOutBF.dec, RideOutF.dec, RideStF.dec, scD, KClaimF.dec, List.map_append, List.map_take,
    map_spOmF, toE2_add', toE2_mul']

def fSpongeCore6Multi (h : ℕ) (inst sl : List FE2) : VF ((HeadOutF × EndOutBF) × RideOutF) :=
  VF.bind (fKHead6Multi h inst sl) fun hd =>
  VF.bind (fSpongeEnd6Multi h (toKF hd.1.claim) hd.2) fun en => VF.pure ((hd.1, en.1), en.2)

theorem tw_spongeCore6Multi (h : ℕ) (inst sl : List FE2) (hsl : sl.length = 9) :
    TwinF coreRD (spongeCore6Multi h (inst.map FE2.toE2) (sl.map FE2.toE2))
      (fSpongeCore6Multi h inst sl) := by
  unfold spongeCore6Multi fSpongeCore6Multi
  refine tw_bind (tw_kHead6Multi _ _ _ hsl) fun hd => ?_
  rw [show (hrD hd).1.claim = (toKF hd.1.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6Multi _ _ _) fun en => tw_pure rfl

theorem tw_dDrawsL : ∀ n, TwinP (fun l => l.length = n) (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => twP_pure rfl rfl
  | n + 1 => tw_bindG (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      twP_bind (tw_dDrawsL n) fun xs hxs => twP_pure rfl (by simp [hxs])

theorem tw_gPointL (g n : ℕ) :
    TwinP (fun l => l.length = n + 1) (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bindG (tw_e2Sample g) fun c => twP_bind (tw_dDrawsL n) fun cs hcs => twP_pure rfl (by simp [hcs])

def fSpCaller6Multi (h : ℕ) : VF ((List FE2 × List FE2 × (HeadOutF × EndOutBF)) × RideOutF) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fSpongeCore6Multi h r sl) fun res => VF.pure ((r, sl.drop 3, res.1), res.2)

theorem tw_spCaller6Multi (h : ℕ) : TwinF spRD (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  exact tw_bind (tw_e2Samples _ _) fun r => twP_bind (tw_gPointL _ _) fun sl hsl =>
    tw_bind (tw_spongeCore6Multi _ _ _ hsl) fun res =>
      tw_pure (by simp only [spRD, spDB, coreRD, List.map_drop])

/-! ## `m2B`-accelerated twins (deployed `V_16` path) -/

/-- Precomputed `eqKernelAFB` lookup when `ρ.length = n`, fallback to `eqAtFB` otherwise. -/
def eqTabB (n : ℕ) (ρ : List FE2) : ℕ → FE2 :=
  if ρ.length = n then
    let a := eqKernelAFB ρ
    fun i => a.getD i 0
  else eqAtFB ρ

theorem eqTabB_eq {n : ℕ} (ρ : List FE2) {i : ℕ} (hi : i < 2 ^ n) : eqTabB n ρ i = eqAtF ρ i := by
  unfold eqTabB
  split_ifs with h
  · dsimp only
    rw [eqKernelAFB_eq, arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, h, ite_eq_left hi]
  · exact eqAtFB_eq ρ i

@[specialize] def sumRangeBGo (f : ℕ → FE2) : ℕ → FE2 → FE2
  | 0, acc => acc
  | n + 1, acc => sumRangeBGo f n (acc + f n)

@[inline] def sumRangeB (n : ℕ) (f : ℕ → FE2) : FE2 :=
  sumRangeBGo f n 0

theorem sumRangeBGo_eq (f : ℕ → FE2) : ∀ (n : ℕ) (acc : FE2),
    sumRangeBGo f n acc = acc + ∑ i ∈ range n, f i
  | 0, acc => by simp [sumRangeBGo]
  | n + 1, acc => by
    rw [sumRangeBGo, sumRangeBGo_eq f n (acc + f n), Finset.sum_range_succ, add_assoc, add_comm (f n)]

theorem sumRangeB_eq (n : ℕ) (f : ℕ → FE2) :
    sumRangeB n f = ∑ i ∈ range n, f i := by
  rw [sumRangeB, sumRangeBGo_eq, zero_add]

/-- `WRep.rc` reading `.mat` weights from the array (no list conversion). -/
def wRcB : WRep → UInt64 → FE2
  | .mat w, rc => sumF ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (w.getD z 0) else none)
  | .tro _ A ℓ _ _, rc => rcOuterF A ℓ rc

theorem wRcB_eq : wRcB = WRep.rc := by
  funext W rc
  cases W with
  | mat w => simp only [wRcB, WRep.rc, rcRefF, arr_getD]
  | tro => rfl

/-- `linearTransposeF` on an array of weights, stored as an array. -/
def linearTransposeFB (w : Array FE2) : Array FE2 := (linearTransposeF w.toList).toArray

/-- The 960 cover slots' products `c_half · eq(p, slot mod 512)` (`c₀` in half 0, `c₁` in half 1), from the table
`e = eq(p, ·)` of the 512 points. -/
def aRowTabB (e : Array FE2) (c0 c1 : FE2) : Array FE2 :=
  (Array.range 960).map fun s => m2B (if s < 512 then c0 else c1) (e.getD (s % 512) 0)

/-- An A-layer column coefficient from its row's six products `P_{h'} = C_m(h', y)·E_{h'}`,
`Q_{h'} = C_β(h', y)·E_{h'}`, `λ = m₁c₁` and the row's five weights (`aCol`'s table, on `m2B`). -/
@[inline] def aColB (lam P0 P1 P2 Q0 Q1 Q2 w0 w1 w2 w3 w4 : FE2) : ℕ → FE2
  | 0 => Q0 + m2B P2 w3 + m2B lam (w0 + w3)
  | 1 => m2B P0 w4 + m2B P1 w0 + m2B lam (w1 + w4)
  | 2 => Q1 + m2B lam (w2 + w0)
  | 3 => m2B P1 w1 + m2B P2 w2 + m2B lam (w3 + w1)
  | _ => Q2 + m2B lam (w4 + w2)

/-- **The A-layer's functional on arrays** (`m2B`): the row products once (`aRowTabB`, 1,920 products), then 10
products per row; `e = eq(p, ·)` on the 512 points, `c₁ = e[448]`. -/
def aFunctionalB (w e : Array FE2) (m0 m1 beta : FE2) : Array FE2 :=
  let lam := m2B m1 (e.getD 448 0)
  let P := aRowTabB e m0 m1
  let Q := aRowTabB e beta (m2B beta beta)
  (Array.range 1600).map fun j =>
    let y := j / 64 / 5
    let z := j % 64
    let r := 64 * (5 * y) + z
    aColB lam (P.getD (aSlot 0 y z) 0) (P.getD (aSlot 1 y z) 0) (P.getD (aSlot 2 y z) 0)
      (Q.getD (aSlot 0 y z) 0) (Q.getD (aSlot 1 y z) 0) (Q.getD (aSlot 2 y z) 0)
      (w.getD r 0) (w.getD (64 + r) 0) (w.getD (128 + r) 0) (w.getD (192 + r) 0) (w.getD (256 + r) 0)
      (j / 64 % 5)

private theorem getD_mapRange {n i : ℕ} (f : ℕ → FE2) (hi : i < n) :
    ((Array.range n).map f).getD i 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, hi]

/-- An array map over `range n` lists to the list map of any pointwise-equal function. -/
private theorem toList_mapRange_congr {n : ℕ} {f g : ℕ → FE2} (h : ∀ j < n, f j = g j) :
    ((Array.range n).map f).toList = (List.range n).map g := by
  rw [Array.toList_map, Array.toList_range]
  exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

theorem aRowTabB_getD {e : Array FE2} {p : List FE2} (he : ∀ i < 512, e.getD i 0 = eqAtF p i) (c0 c1 : FE2)
    {h' y z : ℕ} (hh : h' < 3) (hy : y < 5) (hz : z < 64) :
    (aRowTabB e c0 c1).getD (aSlot h' y z) 0 = (if 512 ≤ 320 * h' + 64 * y then c1 else c0) * aE p h' y z := by
  simp only [aRowTabB, getD_mapRange _ (aSlot_facts hh hy hz).1]
  rw [m2B_mul, aHalf_ite _ _ hz, he _ (Nat.mod_lt _ (by norm_num))]
  rfl

theorem aCol_eq_aColB (w p : List FE2) (m0 m1 beta : FE2) (x y z : ℕ) :
    aCol w p m0 m1 beta x y z =
      aColB (m1 * aC1 p) (aCm m0 m1 0 y * aE p 0 y z) (aCm m0 m1 1 y * aE p 1 y z)
        (aCm m0 m1 2 y * aE p 2 y z) (aCb beta 0 y * aE p 0 y z) (aCb beta 1 y * aE p 1 y z)
        (aCb beta 2 y * aE p 2 y z) (aW w 0 y z) (aW w 1 y z) (aW w 2 y z) (aW w 3 y z) (aW w 4 y z) x := by
  rcases x with _ | _ | _ | _ | x <;> simp only [aCol, aColB, m2B_mul]

theorem aFunctionalB_eq (w : Array FE2) (p : List FE2) (m0 m1 beta : FE2) :
    (aFunctionalB w (eqArrB 9 p) m0 m1 beta).toList = aFunctional w.toList p m0 m1 beta := by
  have he : ∀ i < 512, (eqArrB 9 p).getD i 0 = eqAtF p i := fun i hi => eqArrB_getD p (by norm_num; omega)
  -- `unfold aFunctionalB aFunctional` here costs ~100 s of kernel time; matching the map directly does not
  refine toList_mapRange_congr fun j hj => ?_
  have hy : j / 64 / 5 < 5 := by omega
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hw : ∀ o x, o = 64 * x →
      w.getD (o + (64 * (5 * (j / 64 / 5)) + j % 64)) 0 = aW w.toList x (j / 64 / 5) (j % 64) :=
    fun o x ho => by
      rw [aW, arr_getD, ho, show 64 * x + (64 * (5 * (j / 64 / 5)) + j % 64) = 64 * (x + 5 * (j / 64 / 5)) + j % 64
        by ring]
  have hP : ∀ h' < 3, (aRowTabB (eqArrB 9 p) m0 m1).getD (aSlot h' (j / 64 / 5) (j % 64)) 0 =
      aCm m0 m1 h' (j / 64 / 5) * aE p h' (j / 64 / 5) (j % 64) :=
    fun h' hh => aRowTabB_getD he _ _ hh hy hz
  have hQ : ∀ h' < 3, (aRowTabB (eqArrB 9 p) beta (m2B beta beta)).getD (aSlot h' (j / 64 / 5) (j % 64)) 0 =
      aCb beta h' (j / 64 / 5) * aE p h' (j / 64 / 5) (j % 64) :=
    fun h' hh => by rw [aRowTabB_getD he _ _ hh hy hz, m2B_mul, aCb, pow_two]
  have hl : m2B m1 ((eqArrB 9 p).getD 448 0) = m1 * aC1 p := by rw [m2B_mul, he 448 (by norm_num), aC1]
  have hw0 : w.getD (64 * (5 * (j / 64 / 5)) + j % 64) 0 = aW w.toList 0 (j / 64 / 5) (j % 64) := by
    rw [← hw 0 0 rfl, Nat.zero_add]
  rw [aCol_eq_aColB]
  dsimp only
  rw [hl, hP 0 (by norm_num), hP 1 (by norm_num), hP 2 (by norm_num), hQ 0 (by norm_num), hQ 1 (by norm_num),
    hQ 2 (by norm_num), hw0, hw 64 1 rfl, hw 128 2 rfl, hw 192 3 rfl, hw 256 4 rfl]

/-- The A-layer's pivot on `m2B` and arrays (`fLayerTailA`). -/
def fLayerTailAB (w : Array FE2) (p point : List FE2) (v : FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Sample gC2) fun beta =>
  let e := eqArrB 9 p
  let m0 := m.getD 0 0
  let m1 := m.getD 1 0
  VF.pure ⟨v + m2B beta (m0 + m2B beta (m1 + e.getD 448 0)), [], point,
    .mat (linearTransposeFB (aFunctionalB w e m0 m1 beta))⟩

theorem fLayerTailAB_eq (w : Array FE2) (p point : List FE2) (v : FE2) :
    fLayerTailAB w p point v = fLayerTailA w.toList p point v := by
  unfold fLayerTailAB fLayerTailA
  congr 1; funext m; congr 1; funext beta
  simp only [linearTransposeFB, aFunctionalB_eq, m2B_mul, eqArrB_getD p (show 448 < 2 ^ 9 by norm_num), aC1,
    CharTwo.sub_eq_add]

/-- One A-layer on `m2B` (`fLayerA`). -/
def fLayerAB (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point (wRcB c.W))) fun vp =>
  VF.bind (fSumcheckB gC2 vp.1 3 (List.replicate 9 none)) fun lv =>
  fLayerTailAB c.W.arrB lv.1 vp.2 lv.2

theorem fLayerAB_eq : fLayerAB = fLayerA := by
  funext h step c
  simp only [fLayerAB, fLayerA, fSumcheckB_eq, wRcB_eq, fLayerTailAB_eq, WRep.arrB_eq]

/-- `fLayerAP` on `m2B`. -/
def fLayerAPB (h step : ℕ) (c : LClaim) : VF (LClaim × List FE2) :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point (wRcB c.W))) fun vp =>
  VF.bind (fSumcheckB gC2 vp.1 3 (List.replicate 9 none)) fun lv =>
  VF.bind (fLayerTailAB c.W.arrB lv.1 vp.2 lv.2) fun c' => VF.pure (c', lv.1)

theorem fLayerAPB_eq : fLayerAPB = fLayerAP := by
  funext h step c
  simp only [fLayerAPB, fLayerAP, fSumcheckB_eq, wRcB_eq, fLayerTailAB_eq, WRep.arrB_eq]

/-- `fLayerR` on `m2B` (the riders' own arithmetic is a few products: it stays on the field's). -/
def fLayerRB (h step : ℕ) (c : LClaim) : VF (LClaim × RideStF) :=
  VF.bind fRideStart fun tm =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point (wRcB c.W))) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 5 none)) fun l5 =>
  VF.bind (fRideTurn tm.1 tm.2 l5.1 l5.2) fun t =>
  VF.bind (fSumcheckB gC2 t.2.2 3 (List.replicate 4 none)) fun l4 =>
  VF.bind (fLayerTailAB c.W.arrB (l5.1 ++ l4.1) vp.2 l4.2) fun c' =>
  VF.pure (c', ⟨vp.2 ++ l5.1, t.1, t.2.1, l4.1⟩)

theorem fLayerRB_eq : fLayerRB = fLayerR := by
  funext h step c
  simp only [fLayerRB, fLayerR, fSumcheckB_eq, wRcB_eq, fLayerTailAB_eq, WRep.arrB_eq]

/-- The three A-layers with the riders on `m2B` (`fLayersR`). -/
def fLayersRB (h : ℕ) (c : LClaim) : VF (LClaim × RideStF) :=
  VF.bind (fLayerAB h 0 c) fun c1 =>
  VF.bind (fLayerRB h 1 c1) fun cr =>
  VF.bind (fLayerAPB h 2 cr.1) fun c3 => VF.pure (c3.1, { cr.2 with ry := cr.2.ry ++ c3.2 })

theorem fLayersRB_eq : fLayersRB = fLayersR := by
  funext h c
  simp only [fLayersRB, fLayersR, fLayerAB_eq, fLayerRB_eq, fLayerAPB_eq]

def firstWArrXYB (rx ry : List FE2) : Array FE2 :=
  let ex := eqArrB 3 rx
  let ey := eqArrB 3 ry
  ((List.range keccakBits).map fun j =>
    m2B (m2B (ex.getD ((j / 64) % 5) 0) (ey.getD ((j / 64) / 5) 0)) (xsTab.getD (j % 64) 0)).toArray

theorem firstWArrXYB_eq (rx ry : List FE2) : firstWArrXYB rx ry = firstWArrXY rx ry := by
  unfold firstWArrXYB firstWArrXY
  dsimp only
  refine congrArg List.toArray (List.map_congr_left fun j hj => ?_)
  have hj' : j < 1600 := by simpa [keccakBits] using hj
  rw [m2B_mul, m2B_mul, eqArrB_getD rx (by omega), eqArrB_getD ry (by omega)]

def fFirstMultiB (inst segment rx ry : List FE2) (committed : FE2) : LClaim :=
  ⟨committed, [], inst ++ segment, .mat (firstWArrXYB rx ry)⟩

theorem fFirstMultiB_eq (inst segment rx ry : List FE2) (committed : FE2) :
    fFirstMultiB inst segment rx ry committed = fFirstMulti inst segment rx ry committed := by
  simp only [fFirstMultiB, fFirstMulti, firstWArrXYB_eq]

/-- `midWtMultiFB` on prebuilt tables (8 segments, `aX` × `aY` for 25 lanes). -/
def midWtArrB (aSeg aX aY aSlot : Array FE2) : FE2 :=
  let aLane : Array FE2 := (Array.range 25).map fun l => m2B (aX.getD (l % 5) 0) (aY.getD (l / 5) 0)
  sumRangeB 8 fun m => m2B (aSeg.getD m 0) (sumRangeB 25 fun l => m2B (aSlot.getD (25 * (m + 1) + l) 0) (aLane.getD l 0))

def midWtMultiFB (rseg rxy ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 3 (rxy.take 3)) (eqArrB 3 (rxy.drop 3)) (eqArrB 8 ϱ)

theorem midWtMultiFB_eq (rseg rxy ϱ : List FE2) :
    midWtMultiFB rseg rxy ϱ = midWtMultiF rseg rxy ϱ := by
  simp only [midWtMultiFB, midWtArrB, midWtMultiF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_eq_left hl', Option.map_some, Option.getD_some,
    eqArrB_getD (rxy.take 3) (by omega), eqArrB_getD (rxy.drop 3) (by omega)]

/-- `b1-mid`: claim 2's middle weight at a 9-coordinate slot point on prebuilt tables (`2^9` slots). -/
def midWt9FB (rseg rxy ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 3 (rxy.take 3)) (eqArrB 3 (rxy.drop 3)) (eqArrB 9 ϱ)

theorem midWt9FB_eq (rseg rxy ϱ : List FE2) :
    midWt9FB rseg rxy ϱ = midWtMultiF rseg rxy ϱ := by
  simp only [midWt9FB, midWtArrB, midWtMultiF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_eq_left hl', Option.map_some, Option.getD_some,
    eqArrB_getD (rxy.take 3) (by omega), eqArrB_getD (rxy.drop 3) (by omega)]

def fKHead6MultiB (h : ℕ) (inst sl : List FE2) : VF (HeadOutF × RideStF) :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun ctot =>
  VF.bind (fLayersRB h (fFirstMultiB inst (sl.take 3) rx ry ctot)) fun cr =>
  VF.pure (⟨sl, ctot, cr.1, [], ctot⟩, cr.2)

theorem fKHead6MultiB_eq : fKHead6MultiB = fKHead6Multi := by
  funext h inst sl
  simp only [fKHead6MultiB, fKHead6Multi, fLayersRB_eq, fFirstMultiB_eq]

/-- The 25 lane coefficients `A_l = Σ_m eq(r_seg, m)·eq(σ, 25m + l)` of the bit claim's weights. -/
def spLaneB (aSeg aSlot : Array FE2) : Array FE2 :=
  Array.ofFn (n := 25) fun l => sumRangeB 8 fun m => m2B (aSeg.getD m 0) (aSlot.getD (25 * m + l.1) 0)

/-- `ω_z = Σ_l A_l·w[64l + z]`, accumulated unreduced. -/
@[inline] def spOmDotB (aL wt : Array FE2) (z : ℕ) : FE2 :=
  sumU (fun l => m2U (aL.getD l 0) (wt.getD (64 * l + z) 0)) 0 25

/-- `spOmF` on prebuilt tables: 200 products for the lane coefficients, 1,600 unreduced for the 64 weights. -/
def spOmFB (h : ℕ) (c : KClaimF) (slot : List FE2) : List FE2 :=
  let aL := spLaneB (eqArrB 3 (c.point.drop h)) (eqArrB 8 slot)
  (List.range 64).map fun z => spOmDotB aL c.weights z

private theorem getD_ofFn25 (f : Fin 25 → FE2) (l : ℕ) (hl : l < 25) :
    (Array.ofFn f).getD l 0 = f ⟨l, hl⟩ := by
  simp [Array.getD_eq_getD_getElem?, hl]

theorem spOmFB_eq : spOmFB = spOmF := by
  funext h c slot
  simp only [spOmFB, spOmF]
  refine List.map_congr_left fun z _ => ?_
  simp only [spOmDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_m2U_eq]
  rw [← sumF_eq_sum, sumF_map_range]
  have hA : ∀ l ∈ range 25, (spLaneB (eqArrB 3 (c.point.drop h)) (eqArrB 8 slot)).getD l 0 *
        c.weights.getD (64 * l + z) 0 =
      ∑ m ∈ range 8, eqAtF (c.point.drop h) m * (eqAtF slot (25 * m + l) * c.weights.getD (64 * l + z) 0) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    rw [spLaneB, getD_ofFn25 _ l hl', sumRangeB_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [m2B_mul, eqArrB_getD _ (by omega), eqArrB_getD _ (by omega), mul_assoc]
  rw [Finset.sum_congr rfl hA, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]

def fSpongeEnd6MultiB (h : ℕ) (c : KClaimF) (s : RideStF) : VF (EndOutBF × RideOutF) :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind fReadF fun wfin =>
  VF.pure (⟨lv.1, c.point.take h ++ lv.1, spOmFB h c lv.1, lv.2 + m2B s.ρ wfin⟩, ⟨s.rx, s.γ, s.ry ++ lv.1, wfin⟩)

theorem fSpongeEnd6MultiB_eq : fSpongeEnd6MultiB = fSpongeEnd6Multi := by
  funext h c s
  simp only [fSpongeEnd6MultiB, fSpongeEnd6Multi, spOmFB_eq, fSumcheckB_eq, m2B_mul]

def fSpongeCore6MultiB (h : ℕ) (inst sl : List FE2) : VF ((HeadOutF × EndOutBF) × RideOutF) :=
  VF.bind (fKHead6MultiB h inst sl) fun hd =>
  VF.bind (fSpongeEnd6MultiB h (toKFB hd.1.claim) hd.2) fun en => VF.pure ((hd.1, en.1), en.2)

theorem fSpongeCore6MultiB_eq : fSpongeCore6MultiB = fSpongeCore6Multi := by
  funext h inst sl
  simp only [fSpongeCore6MultiB, fSpongeCore6Multi, fKHead6MultiB_eq, fSpongeEnd6MultiB_eq, toKFB_eq]

def fSpCaller6MultiB (h : ℕ) : VF ((List FE2 × List FE2 × (HeadOutF × EndOutBF)) × RideOutF) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fSpongeCore6MultiB h r sl) fun res => VF.pure ((r, sl.drop 3, res.1), res.2)

theorem fSpCaller6MultiB_eq : fSpCaller6MultiB = fSpCaller6Multi := by
  funext h
  simp only [fSpCaller6MultiB, fSpCaller6Multi, fSpongeCore6MultiB_eq]

/-! ## Evaluation controls of the A-layer programs -/

/-- Control (positive): `layerTailA` reads `m₀`, `m₁`, the nonce, then draws `β`; on a draw that passes the grind it
returns exactly the claim `⟨v + β (m₀ + β (m₁ − aC1 p)), [], point, (aFunctional w p m₀ m₁ β)ᵀ⟩` and consumes the
four entries. -/
theorem layerTailA_replay (w p point : List E2) (v : E2) (a b n c : E)
    (hc : LeanVM.Protocol.Verifier.powOK gC2 c) :
    replayP (layerTailA w p point v) [.e a, .e b, .e n, .c c] =
      some (⟨v + e2OfE c * (e2OfE a + e2OfE c * (e2OfE b - aC1 p)), [], point,
        linearTransposeF (aFunctional w p (e2OfE a) (e2OfE b) (e2OfE c))⟩, []) := by
  simp [layerTailA, e2Reads, e2Read, e2Sample, VerifierProgram.require, VerifierProgram.readScalar,
    VerifierProgram.sampleChallenge, hc, replayP_bind, replayP]

/-- Control (negative): a pivot draw `β` that fails the `gC2` grind rejects. -/
theorem layerTailA_replay_grind (w p point : List E2) (v : E2) (a b n c : E)
    (hc : ¬ LeanVM.Protocol.Verifier.powOK gC2 c) :
    replayP (layerTailA w p point v) [.e a, .e b, .e n, .c c] = none := by
  simp [layerTailA, e2Reads, e2Read, e2Sample, VerifierProgram.require, VerifierProgram.readScalar,
    VerifierProgram.sampleChallenge, hc, replayP_bind, replayP]

/-- `n` A-layer rounds of transcript: two messages `0`, the nonce `0`, the draw `0` (which passes every grind). -/
def aRoundsTr (n : ℕ) : List Val := (List.replicate n [Val.e 0, .e 0, .e 0, .c 0]).flatten

/-- A zero claim at `κ = 13` (16 instance-and-segment coordinates). -/
def aClaim0 : KClaim E2 := ⟨0, [], List.replicate 16 0, []⟩

/-- The transcript of `layerR` at `κ = 13` with every entry `0`: the riders' six draws (nonce, draw), 16 instance
rounds, 5 position rounds of degree 3 (three messages), `A, B, C`, `γ`, `ρ`, 4 position rounds of degree 2, the
pivot. -/
def rRoundsTr : List Val :=
  (List.replicate 6 [Val.e 0, .c 0]).flatten ++ aRoundsTr 16 ++
    (List.replicate 5 [Val.e 0, .e 0, .e 0, .e 0, .c 0]).flatten ++
    [.e 0, .e 0, .e 0, .e 0, .c 0, .e 0, .c 0] ++ aRoundsTr 5

/-- Control (positive and negative) of `layersR` at `κ = 13`, by kernel evaluation: the zero transcript of a plain
layer, the riders' layer and a plain layer is accepted and used up, and the riders' points have the typed phase's
lengths (21 and 13 coordinates); one entry fewer, a message where the riders' first draw is due, and one entry more
are not (the last leaves an entry unread). -/
theorem layersR_replay_ctl :
    (replayP (layersR 13 aClaim0) (aRoundsTr 26 ++ rRoundsTr ++ aRoundsTr 26)).map
      (fun r ↦ (r.2.length, r.1.2.rx.length, r.1.2.ry.length)) = some (0, 21, 13) ∧
    (replayP (layersR 13 aClaim0) (aRoundsTr 26 ++ rRoundsTr ++ aRoundsTr 26).dropLast).isNone = true ∧
    (replayP (layersR 13 aClaim0) (aRoundsTr 26 ++ [.e 0, .e 0] ++ rRoundsTr ++ aRoundsTr 26)).isNone = true ∧
    (replayP (layersR 13 aClaim0) (aRoundsTr 26 ++ rRoundsTr ++ aRoundsTr 26 ++ [.e 0])).map (·.2.length) =
      some 1 := by
  decide +kernel

/-- Control (positive) of `rideStart`: six draws, each after its nonce; the first five are `τ′` in order, the sixth
is the join `μ`. -/
theorem rideStart_replay (n1 n2 n3 n4 n5 n6 c1 c2 c3 c4 c5 c6 : E)
    (h1 : LeanVM.Protocol.Verifier.powOK gC1 c1) (h2 : LeanVM.Protocol.Verifier.powOK gC1 c2)
    (h3 : LeanVM.Protocol.Verifier.powOK gC1 c3) (h4 : LeanVM.Protocol.Verifier.powOK gC1 c4)
    (h5 : LeanVM.Protocol.Verifier.powOK gC1 c5) (h6 : LeanVM.Protocol.Verifier.powOK gC1 c6) :
    replayP rideStart [.e n1, .c c1, .e n2, .c c2, .e n3, .c c3, .e n4, .c c4, .e n5, .c c5, .e n6, .c c6] =
      some (([e2OfE c1, e2OfE c2, e2OfE c3, e2OfE c4, e2OfE c5], e2OfE c6), []) := by
  simp [rideStart, e2Samples, e2Sample, VerifierProgram.require, VerifierProgram.readScalar,
    VerifierProgram.sampleChallenge, h1, h2, h3, h4, h5, h6, replayP_bind, replayP]

/-- Control (negative) of `rideStart`: a message where a draw is due rejects. -/
theorem rideStart_replay_read : (replayP rideStart [.e 0, .e 0]).isNone = true := by
  decide +kernel

/-- Control (positive) of `rideTurn`: reads `A, B, C`, draws `γ` then `ρ` (each after its nonce), takes
`μ·eq(τ′, p)·(A·B + C)` and adds `ρ·(A + γB + γ²C)`: the join `μ` multiplies the zerocheck's term and the join `ρ`
the whole batch. -/
theorem rideTurn_replay (τ : List E2) (μ : E2) (p : List E2) (v : E2) (a b c n g n' r : E)
    (hg : LeanVM.Protocol.Verifier.powOK gC2 g) (hr : LeanVM.Protocol.Verifier.powOK gC1 r) :
    replayP (rideTurn τ μ p v) [.e a, .e b, .e c, .e n, .c g, .e n', .c r] =
      some ((e2OfE g, e2OfE r, v + μ * (eqEvalF τ p * (e2OfE a * e2OfE b + e2OfE c)) +
        e2OfE r * (e2OfE a + e2OfE g * e2OfE b + e2OfE g ^ 2 * e2OfE c)), []) := by
  simp [rideTurn, rideFin, rideBatch, e2Reads, e2Read, e2Sample, VerifierProgram.require,
    VerifierProgram.readScalar, VerifierProgram.sampleChallenge, hg, hr, replayP_bind, replayP]

/-- Control (negative) of `rideTurn`: a `ρ` that fails its grind rejects. -/
theorem rideTurn_replay_grind (τ : List E2) (μ : E2) (p : List E2) (v : E2) (a b c n g n' r : E)
    (hg : LeanVM.Protocol.Verifier.powOK gC2 g) (hr : ¬ LeanVM.Protocol.Verifier.powOK gC1 r) :
    replayP (rideTurn τ μ p v) [.e a, .e b, .e c, .e n, .c g, .e n', .c r] = none := by
  simp [rideTurn, e2Reads, e2Read, e2Sample, VerifierProgram.require,
    VerifierProgram.readScalar, VerifierProgram.sampleChallenge, hg, hr, replayP_bind, replayP]

/-- Control of the join `μ`: at `μ = 1`, on one coordinate, the zerocheck's term of `A·B + C = 1` moves the running
value by `eq(τ, p) = 1 + τ + p`, and a true triple (`A·B + C = 0`) does not move it. -/
theorem rideFin_ctl (t x : E2) :
    (1 : E2) * (eqEvalF [t] [x] * rideFin [0, 0, 1]) = 1 + t + x ∧ rideFin [1, 1, 1] = 0 := by
  refine ⟨by simp [eqEvalF, rideFin], ?_⟩
  simp only [rideFin, List.getD_cons_zero, List.getD_cons_succ, mul_one]
  exact CharTwo.add_self_eq_zero 1

/-- Control of the join `ρ`: it multiplies the whole batch, the coefficient of `γ⁰` (`A`) included, and nothing of
the batch is left at `ρ = 0`. -/
theorem rideBatch_ctl (ρ γ : E2) :
    ρ * rideBatch γ [1, 0, 0] = ρ ∧ ρ * rideBatch γ [0, 1, 0] = ρ * γ ∧ (0 : E2) * rideBatch γ [1, 0, 0] = 0 := by
  simp [rideBatch]

/-- Control (positive and negative) of the input end: 8 slot rounds, then the read that splits the sum; without it
the end rejects. -/
theorem spongeEnd_replay_ctl :
    (replayP (spongeEnd6Multi 13 aClaim0 ⟨[], 0, 0, []⟩) (aRoundsTr 8 ++ [.e 0])).map
      (fun r ↦ (r.2.length, r.1.2.ry.length)) = some (0, 8) ∧
    (replayP (spongeEnd6Multi 13 aClaim0 ⟨[], 0, 0, []⟩) (aRoundsTr 8)).isNone = true := by
  decide +kernel

/-- Control of `layerA` alone: one layer is `16 + 9 + 1` rounds. -/
theorem layerA_replay_ctl :
    (replayP (layerA 13 0 aClaim0) (aRoundsTr 26)).map (·.2.length) = some 0 ∧
    (replayP (layerA 13 0 aClaim0) (aRoundsTr 25)).isNone = true := by
  decide +kernel

end Lvm6.VBMulti
