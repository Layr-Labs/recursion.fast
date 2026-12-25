-- M-s3: the D = 3, S = 8 form (before S4), kept for its shared lemmas; names with an S4 counterpart carry `_d3`.
-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 3, S = 8, packBits = 0) sponge
-- caller (`spCaller6Multi_d3`). Purely Shape-B-local; reuses `Lvm6VTwL`/`Lvm6VTwH`/`Lvm6VTwS`/`Lvm6VM2K`
-- symbolic weight and sumcheck kernels.
import Lvm6KMultiSpongeD3
import Lvm6VTwS

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.KB
open Finset

/-! ## Fast `iotaGB_d3` and unpacked multi-segment layers -/

theorem map_iotaGB_d3 {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB_d3 h step point rc) = iotaGB_d3 h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB_d3, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

/-- Fast unpacked multi-segment layer tail (`layerTailB`). -/
def fLayerTailMulti (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

theorem tw_layerTailMulti (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (layerTailB c.dec (point.map FE2.toE2) (scD lv)) (fLayerTailMulti c point lv) := by
  unfold layerTailB fLayerTailMulti
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
    rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_add, map_mul, map_one, map_getD, map_eqKernelAF, LClaim.dec,
      scD, List.map_take, List.map_drop]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD, List.map_nil]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]

/-- Fast unpacked multi-segment layer (`layer6Multi_d3 h step`). -/
def fLayerMulti_d3 (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB_d3 h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailMulti c vp.2 lv

theorem tw_layer6Multi_d3 (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6Multi_d3 h step c.dec) (fLayerMulti_d3 h step c) := by
  unfold layer6Multi_d3 fLayerMulti_d3
  have hval : c.dec.value + iotaSB_d3 h step c.dec =
      FE2.toE2 (c.value + iotaGB_d3 h step c.point c.W.rc) := by
    have hiota : iotaSB_d3 h step c.dec = iotaGB_d3 h step c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1
    rw [← coe_tE, map_iotaGB_d3]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
  exact tw_layerTailMulti c vp.2 lv hlv

def fLayersMulti_d3 (h : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMulti_d3 h step c) fun c' => fLayersMulti_d3 h steps c'

theorem tw_layers6Multi_d3 (h : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (layers6Multi_d3 h steps c.dec) (fLayersMulti_d3 h steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6Multi_d3 h step c) fun c' => tw_layers6Multi_d3 h steps c'

/-! ## Fast unpacked multi-segment first claim, head, input end, and caller -/

def fFirstMulti_d3 (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, .mat (firstWArr lanesPt)⟩

theorem fFirstMulti_dec_d3 (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstMulti_d3 inst segment lanesPt output committed).dec = firstClaimB_d3 (inst.map FE2.toE2)
      (segment.map FE2.toE2) (lanesPt.map FE2.toE2) (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstMulti_d3, LClaim.dec, WRep.dec, firstClaimB_d3, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take,
    List.map_append, List.map_nil]

def midWtMultiF_d3 (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

theorem toE2_midWtMultiF_d3 (rseg rlane ϱ : List FE2) :
    FE2.toE2 (midWtMultiF_d3 rseg rlane ϱ) = midWtB_d3 (rseg.map FE2.toE2) (rlane.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtMultiF_d3, midWtB_d3, ← coe_tE, map_mul, map_sum, map_eqAtF]

def fKHead6Multi_d3 (h : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint gSegB 7) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMulti_d3 h (List.range 3) (fFirstMulti_d3 inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.bind (fSumcheck gC2 cst 3 (List.replicate 8 none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtMultiF_d3 (sl.take 3) (sl.drop 3) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem tw_kHead6Multi_d3 (h : ℕ) (inst output : List FE2) :
    TwinF HeadOutF.dec (kHead6Multi_d3 h (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6Multi_d3 h inst output) := by
  unfold kHead6Multi_d3 fKHead6Multi_d3
  refine tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstMulti_dec_d3]
  refine tw_bind (tw_layers6Multi_d3 _ _ _) fun claim => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 8 cst) fun om => ?_
  refine tw_bind tw_e2Read fun cout => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_midWtMultiF_d3, List.map_take, List.map_drop]
  rfl

/-- Factored sponge-end sum: computes the 64-slice dot product once per lane (25 times instead of 200). -/
def spFastMulti_d3 {F : Type} [Field F] (eSeg eSlot w s : ℕ → F) : F :=
  ∑ l ∈ range 25, (∑ m ∈ range 8, eSeg m * eSlot (25 * m + l)) *
    (∑ z ∈ range 64, w (64 * l + z) * s z)

theorem map_spFastMulti_d3 {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (eSeg eSlot w s : ℕ → F) :
    φ (spFastMulti_d3 eSeg eSlot w s) = spFastMulti_d3 (φ ∘ eSeg) (φ ∘ eSlot) (φ ∘ w) (φ ∘ s) := by
  simp only [spFastMulti_d3, map_sum, map_mul, Function.comp_apply]

theorem spSumMulti_eq_d3 (rseg w ϱs s : List E2) :
    ∑ z ∈ range 64, spWtB_d3 rseg w ϱs z * s.getD z 0 =
      spFastMulti_d3 (eqAtF rseg) (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold spWtB_d3 spFastMulti_d3
  have hL : ∑ z ∈ range 64, (∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) *
        w.getD (64 * l + z) 0) * s.getD z 0 =
      ∑ l ∈ range 25, ∑ m ∈ range 8, ∑ z ∈ range 64,
        eqAtF rseg m * eqAtF ϱs (25 * m + l) * (w.getD (64 * l + z) 0 * s.getD z 0) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]

def spSumMultiF_d3 (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  spFastMulti_d3 (eqAtF (c.point.drop h)) (eqAtF ϱ) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_spSumMultiF_d3 (h : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumMultiF_d3 h c ϱ s) = ∑ z ∈ range 64, spWtB_d3 (c.dec.point.drop h) c.dec.weights
      (ϱ.map FE2.toE2) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumMulti_eq_d3]
  simp only [spSumMultiF_d3]
  rw [← coe_tE, map_spFastMulti_d3]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [coe_tE, toE2_getD, KClaimF.dec]

def fSpongeEnd6Multi_d3 (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (spSumMultiF_d3 h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem tw_spongeEnd6Multi_d3 (h : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (spongeEnd6Multi_d3 h c.dec) (fSpongeEnd6Multi_d3 h c) := by
  rw [spongeEnd6Multi_d3]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · exact (Eq.congr_left (toE2_spSumMultiF_d3 h c lv.1 s).symm).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take]

def fSpongeCore6Multi_d3 (h : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6Multi_d3 h inst output) fun hd =>
  VF.bind (fSpongeEnd6Multi_d3 h (toKF hd.claim)) fun en => VF.pure (hd, en)

theorem tw_spongeCore6Multi_d3 (h : ℕ) (inst output : List FE2) :
    TwinF coreD (spongeCore6Multi_d3 h (inst.map FE2.toE2) (output.map FE2.toE2))
      (fSpongeCore6Multi_d3 h inst output) := by
  unfold spongeCore6Multi_d3 fSpongeCore6Multi_d3
  refine tw_bind (tw_kHead6Multi_d3 _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6Multi_d3 _ _) fun en => tw_pure rfl

def fSpCaller6Multi_d3 (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCore6Multi_d3 h r v) fun res => VF.pure (r, v, res)

theorem tw_spCaller6Multi_d3 (h : ℕ) : TwinF spD (spCaller6Multi_d3 h) (fSpCaller6Multi_d3 h) := by
  unfold spCaller6Multi_d3 fSpCaller6Multi_d3
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_spongeCore6Multi_d3 _ _ _) fun res => tw_pure rfl

end Lvm6.V
