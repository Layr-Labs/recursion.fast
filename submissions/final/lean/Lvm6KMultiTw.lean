-- Fast `FE2` and `m2B` twins for the multi-segment (D = 3, S = 8) sponge caller (`spCaller6Multi`).
-- Purely Shape-B-local; reuses `Lvm6VTwL`/`Lvm6VTwH`/`Lvm6VTwS`/`Lvm6VM2K` layer and sumcheck kernels.
import Lvm6KMultiSponge
import Lvm6VTwS
import Lvm6VM2K

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.KB
open Finset

/-! ## Fast `iotaGB` and multi-segment layers -/

theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (P step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB P step point rc) = iotaGB P step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

/-- Fast multi-segment layer (`layer6Multi P step`). -/
def fLayerMulti (P step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaGB P step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTail c s vp.2 lv

theorem tw_layer6Multi (P step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6Multi P step c.dec) (fLayerMulti P step c) := by
  unfold layer6Multi fLayerMulti
  refine tw_bind (tw_e2Reads _) fun product => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s => ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSB P step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaGB P step c.point c.W.rc * sumF c.mu) := by
      have hiota : iotaSB P step c.dec = iotaGB P step c.dec.point (rcRefF c.dec.weights) := rfl
      rw [hiota, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaGB]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
    refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
    exact tw_layerTail c s vp.2 lv hlv

def fLayersMulti (P : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMulti P step c) fun c' => fLayersMulti P steps c'

theorem tw_layers6Multi (P : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (layers6Multi P steps c.dec) (fLayersMulti P steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6Multi P step c) fun c' => tw_layers6Multi P steps c'

/-! ## Fast multi-segment first claim, head, input end, and caller -/

def fFirstMulti (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArr lanesPt)⟩

theorem fFirstMulti_dec (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstMulti inst segment lanesPt output committed).dec = firstClaimB (inst.map FE2.toE2)
      (segment.map FE2.toE2) (lanesPt.map FE2.toE2) (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstMulti, LClaim.dec, WRep.dec, firstClaimB, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take, List.map_drop,
    List.map_append]

def midWtMultiF (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

theorem toE2_midWtMultiF (rseg rlane ϱ : List FE2) :
    FE2.toE2 (midWtMultiF rseg rlane ϱ) = midWtB (rseg.map FE2.toE2) (rlane.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtMultiF, midWtB, ← coe_tE, map_mul, map_sum, map_eqAtF]

def fKHead6Multi (P : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint gSegB 7) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMulti P (List.range 3) (fFirstMulti inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.bind (fSumcheck gC2 cst 3 (List.replicate 8 none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtMultiF (sl.take 3) (sl.drop 3) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem tw_kHead6Multi (P : ℕ) (inst output : List FE2) :
    TwinF HeadOutF.dec (kHead6Multi P (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6Multi P inst output) := by
  unfold kHead6Multi fKHead6Multi
  refine tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstMulti_dec]
  refine tw_bind (tw_layers6Multi _ _ _) fun claim => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 8 cst) fun om => ?_
  refine tw_bind tw_e2Read fun cout => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_midWtMultiF, List.map_take, List.map_drop]
  rfl

/-- Factored sponge-end sum: computes the 64-slice dot product once per lane (25 times instead of 200). -/
def spFastMulti {F : Type} [Field F] (eSeg eSlot w s : ℕ → F) : F :=
  ∑ l ∈ range 25, (∑ m ∈ range 8, eSeg m * eSlot (25 * m + l)) *
    (∑ z ∈ range 64, w (64 * l + z) * s z)

theorem map_spFastMulti {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (eSeg eSlot w s : ℕ → F) :
    φ (spFastMulti eSeg eSlot w s) = spFastMulti (φ ∘ eSeg) (φ ∘ eSlot) (φ ∘ w) (φ ∘ s) := by
  simp only [spFastMulti, map_sum, map_mul, Function.comp_apply]

theorem spSumMulti_eq (rseg w ϱs s : List E2) :
    ∑ z ∈ range 64, spWtB rseg w ϱs z * s.getD z 0 =
      spFastMulti (eqAtF rseg) (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold spWtB spFastMulti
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

def spSumMultiF (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  spFastMulti (eqAtF (c.point.drop P)) (eqAtF (ϱ.drop 4)) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_spSumMultiF (P : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumMultiF P c ϱ s) = ∑ z ∈ range 64, spWtB (c.dec.point.drop P) c.dec.weights
      ((ϱ.map FE2.toE2).drop 4) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumMulti_eq]
  simp only [spSumMultiF]
  rw [← coe_tE, map_spFastMulti]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [coe_tE, toE2_getD, KClaimF.dec]

def fSpongeEnd6Multi (P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate 12 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * spSumMultiF P c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take P ++ lv.1.drop 4, s⟩)

theorem tw_spongeEnd6Multi (P : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (spongeEnd6Multi P c.dec) (fSpongeEnd6Multi P c) := by
  rw [spongeEnd6Multi]
  refine tw_bind (tw_sumcheckPlain gC2 3 12 c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · have h : multilinearEvalF c.dec.mu ((scD lv).1.take 4) * ∑ z ∈ range 64, spWtB (c.dec.point.drop P)
        c.dec.weights ((scD lv).1.drop 4) z * (s.map FE2.toE2).getD z 0 =
          FE2.toE2 (multilinearEvalF c.mu (lv.1.take 4) * spSumMultiF P c lv.1 s) := by
      rw [toE2_mul', toE2_spSumMultiF, toE2_multilinearEvalF, List.map_take]
      all_goals rfl
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take, List.map_drop]

def fSpongeCore6Multi (P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6Multi P inst output) fun hd =>
  VF.bind (fSpongeEnd6Multi P (toKF hd.claim)) fun en => VF.pure (hd, en)

theorem tw_spongeCore6Multi (P : ℕ) (inst output : List FE2) :
    TwinF coreD (spongeCore6Multi P (inst.map FE2.toE2) (output.map FE2.toE2))
      (fSpongeCore6Multi P inst output) := by
  unfold spongeCore6Multi fSpongeCore6Multi
  refine tw_bind (tw_kHead6Multi _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6Multi _ _) fun en => tw_pure rfl

def fSpCaller6Multi (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCore6Multi (h - 4) r v) fun res => VF.pure (r, v, res)

theorem tw_spCaller6Multi (h : ℕ) : TwinF spD (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_spongeCore6Multi _ _ _) fun res => tw_pure rfl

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

def fLayerMultiB (P step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaGB P step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailB c s vp.2 lv

theorem fLayerMultiB_eq : fLayerMultiB = fLayerMulti := by
  funext P step c
  simp only [fLayerMultiB, fLayerMulti, fLayerTailB_eq, polyEvalFB_eq, fSumcheckB_eq]

def fLayersMultiB (P : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMultiB P step c) fun c' => fLayersMultiB P steps c'

theorem fLayersMultiB_eq (P : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersMultiB P steps c = fLayersMulti P steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersMultiB, fLayersMulti, fLayerMultiB_eq, fLayersMultiB_eq P steps]

def fFirstMultiB (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArrB lanesPt)⟩

theorem fFirstMultiB_eq (inst segment lanesPt output : List FE2) (committed : FE2) :
    fFirstMultiB inst segment lanesPt output committed = fFirstMulti inst segment lanesPt output committed := by
  simp only [fFirstMultiB, fFirstMulti, firstWArrB_eq]

def midWtMultiFB (rseg rlane ϱ : List FE2) : FE2 :=
  let eSeg := eqTabB 3 rseg
  let eLane := eqTabB 5 rlane
  let eSlot := eqTabB 8 ϱ
  ∑ m ∈ range 7, m2B (eSeg m) (∑ l ∈ range 25, m2B (eSlot (25 * (m + 1) + l)) (eLane l))

theorem midWtMultiFB_eq (rseg rlane ϱ : List FE2) :
    midWtMultiFB rseg rlane ϱ = midWtMultiF rseg rlane ϱ := by
  simp only [midWtMultiFB, midWtMultiF, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqTabB_eq rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqTabB_eq ϱ (by omega), eqTabB_eq rlane (by omega)]

def fKHead6MultiB (P : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint gSegB 7) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMultiB P (List.range 3) (fFirstMultiB inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.bind (fSumcheckB gC2 cst 3 (List.replicate 8 none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtMultiFB (sl.take 3) (sl.drop 3) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem fKHead6MultiB_eq : fKHead6MultiB = fKHead6Multi := by
  funext P inst output
  simp only [fKHead6MultiB, fKHead6Multi, fLayersMultiB_eq, fFirstMultiB_eq, midWtMultiFB_eq, fSumcheckB_eq]

def spFastMultiB (eSeg eSlot w s : ℕ → FE2) : FE2 :=
  ∑ l ∈ range 25, m2B (∑ m ∈ range 8, m2B (eSeg m) (eSlot (25 * m + l)))
    (∑ z ∈ range 64, m2B (w (64 * l + z)) (s z))

theorem spFastMultiB_eq (eSeg eSlot w s : ℕ → FE2) :
    spFastMultiB eSeg eSlot w s = spFastMulti eSeg eSlot w s := by
  simp only [spFastMultiB, spFastMulti, m2B_mul]

def spSumMultiFB (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  let eSeg := eqTabB 3 (c.point.drop P)
  let eSlot := eqTabB 8 (ϱ.drop 4)
  spFastMultiB eSeg eSlot (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem spSumMultiFB_eq : spSumMultiFB = spSumMultiF := by
  funext P c ϱ s
  simp only [spSumMultiFB, spSumMultiF, spFastMultiB_eq, spFastMulti]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  refine congrArg (· * _) (Finset.sum_congr rfl fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  rw [eqTabB_eq _ (by omega), eqTabB_eq _ (by omega)]

def fSpongeEnd6MultiB (P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate 12 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * spSumMultiFB P c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take P ++ lv.1.drop 4, s⟩)

theorem fSpongeEnd6MultiB_eq : fSpongeEnd6MultiB = fSpongeEnd6Multi := by
  funext P c
  simp only [fSpongeEnd6MultiB, fSpongeEnd6Multi, spSumMultiFB_eq, fSumcheckB_eq]

def fSpongeCore6MultiB (P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6MultiB P inst output) fun hd =>
  VF.bind (fSpongeEnd6MultiB P (toKFB hd.claim)) fun en => VF.pure (hd, en)

theorem fSpongeCore6MultiB_eq : fSpongeCore6MultiB = fSpongeCore6Multi := by
  funext P inst output
  simp only [fSpongeCore6MultiB, fSpongeCore6Multi, fKHead6MultiB_eq, fSpongeEnd6MultiB_eq, toKFB_eq]

def fSpCaller6MultiB (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCore6MultiB (h - 4) r v) fun res => VF.pure (r, v, res)

theorem fSpCaller6MultiB_eq : fSpCaller6MultiB = fSpCaller6Multi := by
  funext h
  simp only [fSpCaller6MultiB, fSpCaller6Multi, fSpongeCore6MultiB_eq]

end Lvm6.V
