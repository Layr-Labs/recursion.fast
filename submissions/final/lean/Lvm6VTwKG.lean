-- New for lvm6 shallow sponge GKR (G6): fast twins of the Keccak reduction with `2^k` segments (`kHeadK`,
-- `spongeEndK`, `spongeCoreK`, `spCallerK` of `Lvm6KHeadG`/`Lvm6KSpongeG`) in the word field, and their `m2B`
-- versions. The layers are `fLayer` with the GKR shape as a parameter; the input end's sum is evaluated lane by
-- lane (the 25 lane sums over the 64 slices once, then the `2^k` segments).
import Lvm6VM2K
import Lvm6KSpongeG

/-!
# Fast twins: the Keccak reduction with `2^k` segments

* the layers at a shape: `fLayerSh`, `tw_layer6Sh`, **`fLayersSh`**, **`tw_layers6Sh`**,
  `fLayers_eq_sh` (`fLayers = fLayersSh Shape.v1`);
* the head: `fFirstK`, `fFirstK_dec`, `midWtKF`, `toE2_midWtKF`, **`fKHeadK`**, **`tw_kHeadK`**;
* the input end: `spLanes`, `spFastK`, `spFastK_congr`, `map_spLanes`, `map_spFastK`, `spSumK_eq`
  (`spongeEndK`'s sum in `E2` is `spFastK` of the lane sums), `segPtKF`, `map_segPtKF`,
  `getD_toArray_map_range`, `spSumKF`, `toE2_spSumKF`, **`fSpongeEndK`**, **`tw_spongeEndK`**;
* the core and caller: `fSpongeCoreK`, `tw_spongeCoreK`, **`fSpCallerK`**, **`tw_spCallerK`**;
* at `SegShape.v1` and six slot bits the twins are the depth-12 ones: `midWtKF_v1`, `fKHeadK_v1`, `spSumKF_v1`,
  `fSpongeEndK_v1`, `fSpCallerK_v1`;
* on `m2B`: `fLayerShB`, `fLayersShB`, `fFirstKB`, `midWtKFB`, `fKHeadKB`, `spLanesB`, `spFastKB`, `spSumKFB`,
  `fSpongeEndKB`, `fSpongeCoreKB`, `fSpCallerKB`, each with `_eq` (its original); `fSpCallerKB_v1`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr renaming Shape → KShape
open Lvm6.KG (SegShape gSegK)
open Finset

/-! ## The layers at a shape -/

/-- **The fast layer at the GKR shape `sh`** (`layer6Sh sh logSteps step`). -/
def fLayerSh (sh : KShape) (logSteps step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG sh logSteps step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTail c s vp.2 lv

theorem tw_layer6Sh (sh : KShape) (logSteps step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6Sh sh logSteps step c.dec) (fLayerSh sh logSteps step c) := by
  unfold Lvm6.K.layer6Sh
  refine tw_bind (tw_e2Reads _) fun product => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s => ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF sh logSteps step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG sh logSteps step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
    refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
    exact tw_layerTail c s vp.2 lv hlv

/-- **The fast layers at `sh`** `steps`, in order. -/
def fLayersSh (sh : KShape) (logSteps : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerSh sh logSteps step c) fun c' => fLayersSh sh logSteps steps c'

theorem tw_layers6Sh (sh : KShape) (logSteps : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.K.layers6Sh sh logSteps steps c.dec) (fLayersSh sh logSteps steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6Sh sh logSteps step c) fun c' => tw_layers6Sh sh logSteps steps c'

/-- `fLayers` is `fLayersSh` at v1's shape. -/
theorem fLayers_eq_sh (logSteps : ℕ) : fLayers logSteps = fLayersSh KShape.v1 logSteps := by
  funext steps c
  induction steps generalizing c with
  | nil => rfl
  | cons step steps ih => exact congrArg (VF.bind (fLayer logSteps step c)) (funext ih)

/-! ## The head -/

/-- The fast first claim at `g`'s shape (`firstClaimSF g.sh`). -/
def fFirstK (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD (g.sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArr lanesPt)⟩

theorem fFirstK_dec (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstK g inst segment lanesPt output committed).dec = firstClaimSF g.sh (inst.map FE2.toE2)
      (segment.map FE2.toE2) (lanesPt.map FE2.toE2) (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstK, LClaim.dec, WRep.dec, firstClaimSF, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take, List.map_drop,
    List.map_append]

/-- `midWtK g` in the word field. -/
def midWtKF (g : SegShape) (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range (2 ^ g.k - 1), eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

theorem toE2_midWtKF (g : SegShape) (rseg rlane ϱ : List FE2) :
    FE2.toE2 (midWtKF g rseg rlane ϱ) =
      Lvm6.KG.midWtK g (rseg.map FE2.toE2) (rlane.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtKF, Lvm6.KG.midWtK, ← coe_tE, map_mul, map_sum, map_eqAtF]

/-- **Fast `kHeadK g sb P inst output`.** -/
def fKHeadK (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint (gSegK g) (g.k + 4)) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersSh g.sh (P + 4) (List.range g.d) (fFirstK g inst (sl.take g.k) (sl.drop g.k) output cst))
    fun claim =>
  VF.bind (fSumcheck gC2 cst 3 (List.replicate sb none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtKF g (sl.take g.k) (sl.drop g.k) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem tw_kHeadK (g : SegShape) (sb P : ℕ) (inst output : List FE2) :
    TwinF HeadOutF.dec (Lvm6.KG.kHeadK g sb P (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHeadK g sb P inst output) := by
  unfold Lvm6.KG.kHeadK
  refine tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstK_dec]
  refine tw_bind (tw_layers6Sh _ _ _ _) fun claim => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 sb cst) fun om => ?_
  refine tw_bind tw_e2Read fun cout => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_midWtKF]
  rfl

/-! ## The input end -/

section Gen

variable {F : Type} [Field F]

/-- The input end's lane sum `Σ_z w(64ℓ + z)·s_z`. -/
def spLanes (w s : ℕ → F) (l : ℕ) : F := ∑ z ∈ range 64, w (64 * l + z) * s z

/-- **The input end's sum, segment by segment** over the lane sums `lane`:
`Σ_{m<n} e₁(m)·Σ_ℓ e(25m + ℓ)·lane(ℓ)`. -/
def spFastK (n : ℕ) (e1 e lane : ℕ → F) : F := ∑ m ∈ range n, e1 m * ∑ l ∈ range 25, e (25 * m + l) * lane l

theorem spFastK_congr (n : ℕ) (e1 e : ℕ → F) {lane lane' : ℕ → F} (h : ∀ l < 25, lane l = lane' l) :
    spFastK n e1 e lane = spFastK n e1 e lane' :=
  sum_congr rfl fun _ _ => congrArg _ (sum_congr rfl fun l hl => by rw [h l (mem_range.1 hl)])

variable {F' : Type} [Field F'] (φ : F →+* F')

theorem map_spLanes (w s : ℕ → F) (l : ℕ) : φ (spLanes w s l) = spLanes (φ ∘ w) (φ ∘ s) l := by
  simp only [spLanes, map_sum, map_mul, Function.comp]

theorem map_spFastK (n : ℕ) (e1 e lane : ℕ → F) :
    φ (spFastK n e1 e lane) = spFastK n (φ ∘ e1) (φ ∘ e) (φ ∘ lane) := by
  simp only [spFastK, map_sum, map_mul, Function.comp]

end Gen

/-- **`spongeEndK`'s sum is `spFastK` of the lane sums.** -/
theorem spSumK_eq (g : SegShape) (rseg w ϱs s : List E2) :
    ∑ z ∈ range 64, Lvm6.KG.spWtK g rseg w ϱs z * s.getD z 0 =
      spFastK (2 ^ g.k) (eqAtF rseg) (eqAtF ϱs) (spLanes (fun i => w.getD i 0) (fun i => s.getD i 0)) := by
  unfold Lvm6.KG.spWtK spFastK spLanes
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]

/-- `segPtK` in the word field. -/
def segPtKF (g : SegShape) (P : ℕ) (point : List FE2) : List FE2 :=
  (List.range g.k).map fun i => point.getD (P + i) 0

theorem map_segPtKF (g : SegShape) (P : ℕ) (point : List FE2) :
    (segPtKF g P point).map FE2.toE2 = Lvm6.KG.segPtK g P (point.map FE2.toE2) := by
  simp only [segPtKF, Lvm6.KG.segPtK, List.map_map, Function.comp_def, toE2_getD]

theorem getD_toArray_map_range {α : Type} (f : ℕ → α) (d : α) {n l : ℕ} (hl : l < n) :
    (((List.range n).map f).toArray).getD l d = f l := by
  simp [Array.getD_eq_getD_getElem?, hl]

/-- The input end's final sum in the word field (`ϱ` = the `4 + sb` round challenges): the 25 lane sums once,
then the `2^k` segments. -/
def spSumKF (g : SegShape) (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  let L := ((List.range 25).map (spLanes (fun i => c.weights.getD i 0) (fun i => sA.getD i 0))).toArray
  spFastK (2 ^ g.k) (eqAtF (segPtKF g P c.point)) (eqAtF (ϱ.drop 4)) (fun l => L.getD l 0)

theorem toE2_spSumKF (g : SegShape) (P : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumKF g P c ϱ s) = ∑ z ∈ range 64, Lvm6.KG.spWtK g (Lvm6.KG.segPtK g P c.dec.point)
      c.dec.weights ((ϱ.map FE2.toE2).drop 4) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumK_eq]
  simp only [spSumKF]
  rw [spFastK_congr _ _ _ fun l hl => getD_toArray_map_range _ 0 hl, ← coe_tE, map_spFastK]
  simp only [coe_tE]
  congr 1
  · funext i
    simp only [Function.comp, toE2_eqAtF, map_segPtKF, KClaimF.dec]
  · funext i
    simp only [Function.comp, toE2_eqAtF, List.map_drop]
  · funext l
    simp only [Function.comp]
    rw [← coe_tE, map_spLanes]
    simp only [coe_tE]
    congr 1
    all_goals (funext i; simp [Function.comp, toE2_optGetD, KClaimF.dec])

/-- **Fast `spongeEndK g sb P`.** -/
def fSpongeEndK (g : SegShape) (sb P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate (4 + sb) none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * spSumKF g P c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take P ++ lv.1.drop 4, s⟩)

theorem tw_spongeEndK (g : SegShape) (sb P : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (Lvm6.KG.spongeEndK g sb P c.dec) (fSpongeEndK g sb P c) := by
  rw [Lvm6.KG.spongeEndK]
  refine tw_bind (tw_sumcheckPlain gC2 3 (4 + sb) c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · have h : multilinearEvalF c.dec.mu ((scD lv).1.take 4) * ∑ z ∈ range 64, Lvm6.KG.spWtK g
        (Lvm6.KG.segPtK g P c.dec.point) c.dec.weights ((scD lv).1.drop 4) z * (s.map FE2.toE2).getD z 0 =
          FE2.toE2 (multilinearEvalF c.mu (lv.1.take 4) * spSumKF g P c lv.1 s) := by
      rw [toE2_mul', toE2_spSumKF, toE2_multilinearEvalF, List.map_take]
      rfl
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take, List.map_drop]

/-! ## The core and the caller -/

/-- **Fast `spongeCoreK g sb P inst output`.** -/
def fSpongeCoreK (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHeadK g sb P inst output) fun hd =>
  VF.bind (fSpongeEndK g sb P (toKF hd.claim)) fun en => VF.pure (hd, en)

theorem tw_spongeCoreK (g : SegShape) (sb P : ℕ) (inst output : List FE2) :
    TwinF coreD (Lvm6.KG.spongeCoreK g sb P (inst.map FE2.toE2) (output.map FE2.toE2))
      (fSpongeCoreK g sb P inst output) := by
  unfold Lvm6.KG.spongeCoreK
  refine tw_bind (tw_kHeadK _ _ _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEndK _ _ _ _) fun en => tw_pure rfl

/-- **Fast `spCallerK g sb h`.** -/
def fSpCallerK (g : SegShape) (sb h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCoreK g sb (h - 4) r v) fun res => VF.pure (r, v, res)

theorem tw_spCallerK (g : SegShape) (sb h : ℕ) : TwinF spD (Lvm6.KG.spCallerK g sb h) (fSpCallerK g sb h) := by
  unfold Lvm6.KG.spCallerK
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_spongeCoreK _ _ _ _ _) fun res => tw_pure rfl

/-! ## At 12 rounds × 2 segments and six slot bits -/

theorem midWtKF_v1 (sl ϱ : List FE2) :
    midWtKF SegShape.v1 (sl.take SegShape.v1.k) (sl.drop SegShape.v1.k) ϱ = midWtF 25 (sl.headD 0) (sl.drop 1) ϱ := by
  rw [midWtKF, midWtF]
  change ∑ m ∈ range 1, eqAtF (sl.take 1) m *
    ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF (sl.drop 1) l = _
  rw [sum_range_one]
  cases sl with
  | nil => simp
  | cons a t => simp [eqAtF_succ]

/-- **At `SegShape.v1` and six slot bits the head's twin is `fKHead6 P 25`.** -/
theorem fKHeadK_v1 (P : ℕ) (inst output : List FE2) :
    fKHeadK SegShape.v1 6 P inst output = fKHead6 P 25 inst output := by
  simp only [fKHeadK, fKHead6, midWtKF_v1, fLayers_eq_sh]
  rfl

theorem spSumKF_v1 (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : spSumKF SegShape.v1 P c ϱ s = spSumF P c ϱ s :=
  FE2.toE2_injective (by rw [toE2_spSumKF, toE2_spSumF]; rfl)

/-- At `SegShape.v1` and six slot bits the input end's twin is `fSpongeEnd6`. -/
theorem fSpongeEndK_v1 (P : ℕ) (c : KClaimF) : fSpongeEndK SegShape.v1 6 P c = fSpongeEnd6 P c := by
  simp only [fSpongeEndK, fSpongeEnd6, spSumKF_v1]

/-- **At `SegShape.v1` and six slot bits the caller's twin is `fSpCaller6`.** -/
theorem fSpCallerK_v1 (h : ℕ) : fSpCallerK SegShape.v1 6 h = fSpCaller6 h := by
  simp only [fSpCallerK, fSpCaller6, fSpongeCoreK, fSpongeCore6, fKHeadK_v1, fSpongeEndK_v1]

/-! ## On `m2B` -/

/-- `fLayerSh` over `fLayerTailB`. -/
def fLayerShB (sh : KShape) (logSteps step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG sh logSteps step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailB c s vp.2 lv

theorem fLayerShB_eq : fLayerShB = fLayerSh := by
  funext sh logSteps step c
  simp only [fLayerShB, fLayerSh, fLayerTailB_eq, polyEvalFB_eq, fSumcheckB_eq]

/-- `fLayersSh` over `fLayerShB`. -/
def fLayersShB (sh : KShape) (logSteps : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerShB sh logSteps step c) fun c' => fLayersShB sh logSteps steps c'

theorem fLayersShB_eq (sh : KShape) (logSteps : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersShB sh logSteps steps c = fLayersSh sh logSteps steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersShB, fLayersSh, fLayerShB_eq, fLayersShB_eq sh logSteps steps]

/-- `fFirstK` over `firstWArrB`. -/
def fFirstKB (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD (g.sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArrB lanesPt)⟩

theorem fFirstKB_eq (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) :
    fFirstKB g inst segment lanesPt output committed = fFirstK g inst segment lanesPt output committed := by
  simp only [fFirstKB, fFirstK, firstWArrB_eq]

/-- `midWtKF` on `eqAtFB`, `m2B`. -/
def midWtKFB (g : SegShape) (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range (2 ^ g.k - 1), m2B (eqAtFB rseg m)
    (∑ l ∈ range 25, m2B (eqAtFB ϱ (25 * (m + 1) + l)) (eqAtFB rlane l))

theorem midWtKFB_eq (g : SegShape) (rseg rlane ϱ : List FE2) :
    midWtKFB g rseg rlane ϱ = midWtKF g rseg rlane ϱ := by
  simp only [midWtKFB, midWtKF, eqAtFB_eq, m2B_mul]

/-- **`fKHeadK` over `fLayersShB`, `fFirstKB`, `midWtKFB`.** -/
def fKHeadKB (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint (gSegK g) (g.k + 4)) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersShB g.sh (P + 4) (List.range g.d) (fFirstKB g inst (sl.take g.k) (sl.drop g.k) output cst))
    fun claim =>
  VF.bind (fSumcheckB gC2 cst 3 (List.replicate sb none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtKFB g (sl.take g.k) (sl.drop g.k) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem fKHeadKB_eq : fKHeadKB = fKHeadK := by
  funext g sb P inst output
  simp only [fKHeadKB, fKHeadK, fLayersShB_eq, fFirstKB_eq, midWtKFB_eq, fSumcheckB_eq]

/-- `spLanes` on `m2B`. -/
def spLanesB (w s : ℕ → FE2) (l : ℕ) : FE2 := ∑ z ∈ range 64, m2B (w (64 * l + z)) (s z)

theorem spLanesB_eq : spLanesB = spLanes := by
  funext w s l
  simp only [spLanesB, spLanes, m2B_mul]

/-- `spFastK` on `m2B`. -/
def spFastKB (n : ℕ) (e1 e lane : ℕ → FE2) : FE2 :=
  ∑ m ∈ range n, m2B (e1 m) (∑ l ∈ range 25, m2B (e (25 * m + l)) (lane l))

theorem spFastKB_eq : spFastKB = spFastK := by
  funext n e1 e lane
  simp only [spFastKB, spFastK, m2B_mul]

/-- `spSumKF` on `spLanesB`, `spFastKB`, `eqAtFB`. -/
def spSumKFB (g : SegShape) (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  let L := ((List.range 25).map (spLanesB (fun i => c.weights.getD i 0) (fun i => sA.getD i 0))).toArray
  spFastKB (2 ^ g.k) (eqAtFB (segPtKF g P c.point)) (eqAtFB (ϱ.drop 4)) (fun l => L.getD l 0)

theorem spSumKFB_eq : spSumKFB = spSumKF := by
  funext g P c ϱ s
  have e1 : eqAtFB (segPtKF g P c.point) = eqAtF (segPtKF g P c.point) := funext (eqAtFB_eq _)
  have e : eqAtFB (ϱ.drop 4) = eqAtF (ϱ.drop 4) := funext (eqAtFB_eq _)
  simp only [spSumKFB, spSumKF, spFastKB_eq, spLanesB_eq, e1, e]

/-- **`fSpongeEndK` over `spSumKFB`.** -/
def fSpongeEndKB (g : SegShape) (sb P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate (4 + sb) none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * spSumKFB g P c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take P ++ lv.1.drop 4, s⟩)

theorem fSpongeEndKB_eq : fSpongeEndKB = fSpongeEndK := by
  funext g sb P c
  simp only [fSpongeEndKB, fSpongeEndK, spSumKFB_eq, fSumcheckB_eq]

/-- `fSpongeCoreK` over `fKHeadKB`, `fSpongeEndKB`, `toKFB`. -/
def fSpongeCoreKB (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHeadKB g sb P inst output) fun hd =>
  VF.bind (fSpongeEndKB g sb P (toKFB hd.claim)) fun en => VF.pure (hd, en)

theorem fSpongeCoreKB_eq : fSpongeCoreKB = fSpongeCoreK := by
  funext g sb P inst output
  simp only [fSpongeCoreKB, fSpongeCoreK, fKHeadKB_eq, fSpongeEndKB_eq, toKFB_eq]

/-- **`fSpCallerK` over `fSpongeCoreKB`.** -/
def fSpCallerKB (g : SegShape) (sb h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCoreKB g sb (h - 4) r v) fun res => VF.pure (r, v, res)

theorem fSpCallerKB_eq : fSpCallerKB = fSpCallerK := by
  funext g sb h
  simp only [fSpCallerKB, fSpCallerK, fSpongeCoreKB_eq]

/-- At `SegShape.v1` and six slot bits the `m2B` caller is `fSpCaller6B`. -/
theorem fSpCallerKB_v1 (h : ℕ) : fSpCallerKB SegShape.v1 6 h = fSpCaller6B h := by
  rw [fSpCallerKB_eq, fSpCaller6B_eq, fSpCallerK_v1]

end Lvm6.V
