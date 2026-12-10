-- New for lvm6 C11 (U6): fast twins of the unpacked Keccak reduction with `2^k` segments (`layerU`, `kHeadU`,
-- `spongeEndU`, `spongeCoreU`, `spCallerU` of `Lvm6KULayer`/`Lvm6KUHead`/`Lvm6KUSponge`) in the word field, and
-- their `m2B` versions. The weights stay symbolic through the layers as in `fLayerTail`; the input end's sum is
-- evaluated lane by lane (`spLanes`, `spFastK`) as in `fSpongeEndK`, with no instance rounds and no μ factor.
import Lvm6VTwKG
import Lvm6KUSponge

/-!
# Fast twins: the unpacked Keccak reduction with `2^k` segments

* the layers: `fLayerTailU`, `tw_layerTailU`, `fLayerU`, `toE2_startU`, `tw_layerU`, **`fLayersU`**, **`tw_layersU`**;
* the head: `fFirstU`, `fFirstU_dec`, **`fKHeadU`**, **`tw_kHeadU`** (the middle opening's weight is `midWtKF`);
* the input end: `spSumUF`, `toE2_spSumUF` (`spongeEndU`'s sum is `spFastK` of the lane sums at the segment
  coordinates after the first `P + 4`), **`fSpongeEndU`**, **`tw_spongeEndU`**;
* the core and caller: `fSpongeCoreU`, `tw_spongeCoreU`, **`fSpCallerU`**, **`tw_spCallerU`**;
* on `m2B`: `fLayerTailUB`, `fLayerUB`, `fLayersUB`, `fFirstUB`, `fKHeadUB`, `spSumUFB`, `fSpongeEndUB`,
  `fSpongeCoreUB`, `fSpCallerUB`, each with `_eq` (its original).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr renaming Shape → KShape
open Lvm6.KG (SegShape gSegK)
open Finset

/-! ## The layers -/

/-- **The fast unpacked layer's tail** (`layerTailU`): `t`, the check `dot(eq, w)·(t₀ + (1 + t₁)·t₂)`, `β`, the
next claim (no instance weights; weights `T(eqZ ⊗ laneWA eqL β)`). -/
def fLayerTailU (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

/-- `fLayerTailU` is the twin of `layerTailU` (the position rounds' challenges have 11 coordinates). -/
theorem tw_layerTailU (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (Lvm6.KG.layerTailU c.dec (point.map FE2.toE2) (scD lv)) (fLayerTailU c point lv) := by
  unfold Lvm6.KG.layerTailU
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
    rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_add, map_mul, map_one, map_getD, map_eqKernelAF, LClaim.dec, scD, List.map_take,
      List.map_drop]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD, List.map_nil]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_eqKernelAF, map_eqKernelAF, List.map_take,
      List.map_drop]

/-- **The fast unpacked layer** (`layerU g P step`): the equality rounds over the claim's whole point from
`value + ι` (ι on the coordinates after the first `P + 4`), the eleven position rounds, the tail. -/
def fLayerU (g : SegShape) (P step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaG g.sh (P + 8) step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailU c vp.2 lv

/-- The unpacked layer's start value `value + ι` in the word field. -/
theorem toE2_startU (g : SegShape) (P step : ℕ) (c : LClaim) :
    c.dec.value + iotaSF g.sh (P + 8) step c.dec = FE2.toE2 (c.value + iotaG g.sh (P + 8) step c.point c.W.rc) := by
  rw [iotaSF_eq, toE2_add', ← coe_tE, map_iotaG]
  congr 2
  funext x
  exact (toE2_rc c.W x).symm

/-- `fLayerU` is the twin of `layerU`. -/
theorem tw_layerU (g : SegShape) (P step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.KG.layerU g P step c.dec) (fLayerU g P step c) := by
  unfold Lvm6.KG.layerU
  rw [toE2_startU]
  exact tw_bind (tw_packRoundsN gC3 c.point _) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => tw_layerTailU c vp.2 lv hlv

/-- **The fast unpacked layers** `steps`, in order. -/
def fLayersU (g : SegShape) (P : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerU g P step c) fun c' => fLayersU g P steps c'

/-- `fLayersU` is the twin of `layersU`. -/
theorem tw_layersU (g : SegShape) (P : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.KG.layersU g P steps c.dec) (fLayersU g P steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layerU g P step c) fun c' => tw_layersU g P steps c'

/-! ## The head -/

/-- The fast unpacked first claim at `g`'s shape (`firstClaimU g.sh`): no instance weights, the point
`inst ++ segment`. -/
def fFirstU (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD (g.sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, .mat (firstWArr lanesPt)⟩

/-- `fFirstU` decodes to `firstClaimU`. -/
theorem fFirstU_dec (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstU g inst segment lanesPt output committed).dec = Lvm6.KG.firstClaimU g.sh (inst.map FE2.toE2)
      (segment.map FE2.toE2) (lanesPt.map FE2.toE2) (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstU, LClaim.dec, WRep.dec, Lvm6.KG.firstClaimU, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take, List.map_nil,
    List.map_append]

/-- **Fast `kHeadU g sb P inst output`.** -/
def fKHeadU (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint (gSegK g) (g.k + 4)) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersU g P (List.range g.d) (fFirstU g inst (sl.take g.k) (sl.drop g.k) output cst)) fun claim =>
  VF.bind (fSumcheck gC2 cst 3 (List.replicate sb none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtKF g (sl.take g.k) (sl.drop g.k) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

/-- `fKHeadU` is the twin of `kHeadU`. -/
theorem tw_kHeadU (g : SegShape) (sb P : ℕ) (inst output : List FE2) :
    TwinF HeadOutF.dec (Lvm6.KG.kHeadU g sb P (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHeadU g sb P inst output) := by
  unfold Lvm6.KG.kHeadU
  refine tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstU_dec]
  refine tw_bind (tw_layersU _ _ _ _) fun claim => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 sb cst) fun om => ?_
  refine tw_bind tw_e2Read fun cout => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_midWtKF]
  rfl

/-! ## The input end -/

/-- The unpacked input end's final sum in the word field (`ϱ` = the `sb` slot challenges; the segment
coordinates after the first `P + 4`): the 25 lane sums once, then the `2^k` segments. -/
def spSumUF (g : SegShape) (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  let L := ((List.range 25).map (spLanes (fun i => c.weights.getD i 0) (fun i => sA.getD i 0))).toArray
  spFastK (2 ^ g.k) (eqAtF (segPtKF g (P + 4) c.point)) (eqAtF ϱ) (fun l => L.getD l 0)

/-- `spSumUF` decodes to `spongeEndU`'s final sum. -/
theorem toE2_spSumUF (g : SegShape) (P : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumUF g P c ϱ s) = ∑ z ∈ range 64, Lvm6.KG.spWtK g (Lvm6.KG.segPtK g (P + 4) c.dec.point)
      c.dec.weights (ϱ.map FE2.toE2) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumK_eq]
  simp only [spSumUF]
  rw [spFastK_congr _ _ _ fun l hl => getD_toArray_map_range _ 0 hl, ← coe_tE, map_spFastK]
  simp only [coe_tE]
  congr 1
  · funext i
    simp only [Function.comp, toE2_eqAtF, map_segPtKF, KClaimF.dec]
  · funext i
    simp only [Function.comp, toE2_eqAtF]
  · funext l
    simp only [Function.comp]
    rw [← coe_tE, map_spLanes]
    simp only [coe_tE]
    congr 1
    all_goals (funext i; simp [Function.comp, toE2_optGetD, KClaimF.dec])

/-- **Fast `spongeEndU g sb P`.** -/
def fSpongeEndU (g : SegShape) (sb P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate sb none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (spSumUF g P c lv.1 s = lv.2)) (VF.pure ⟨lv.1, c.point.take (P + 4) ++ lv.1, s⟩)

/-- `fSpongeEndU` is the twin of `spongeEndU`. -/
theorem tw_spongeEndU (g : SegShape) (sb P : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (Lvm6.KG.spongeEndU g sb P c.dec) (fSpongeEndU g sb P c) := by
  rw [Lvm6.KG.spongeEndU]
  refine tw_bind (tw_sumcheckPlain gC2 3 sb c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · exact (Eq.congr_left (toE2_spSumUF g P c lv.1 s).symm).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take]

/-! ## The core and the caller -/

/-- **Fast `spongeCoreU g sb P inst output`.** -/
def fSpongeCoreU (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHeadU g sb P inst output) fun hd =>
  VF.bind (fSpongeEndU g sb P (toKF hd.claim)) fun en => VF.pure (hd, en)

/-- `fSpongeCoreU` is the twin of `spongeCoreU`. -/
theorem tw_spongeCoreU (g : SegShape) (sb P : ℕ) (inst output : List FE2) :
    TwinF coreD (Lvm6.KG.spongeCoreU g sb P (inst.map FE2.toE2) (output.map FE2.toE2))
      (fSpongeCoreU g sb P inst output) := by
  unfold Lvm6.KG.spongeCoreU
  refine tw_bind (tw_kHeadU _ _ _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEndU _ _ _ _) fun en => tw_pure rfl

/-- **Fast `spCallerU g sb h`.** -/
def fSpCallerU (g : SegShape) (sb h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCoreU g sb (h - 4) r v) fun res => VF.pure (r, v, res)

/-- **`fSpCallerU` is the twin of `spCallerU`.** -/
theorem tw_spCallerU (g : SegShape) (sb h : ℕ) : TwinF spD (Lvm6.KG.spCallerU g sb h) (fSpCallerU g sb h) := by
  unfold Lvm6.KG.spCallerU
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_spongeCoreU _ _ _ _ _) fun res => tw_pure rfl

/-! ## On `m2B` -/

/-- `fLayerTailU` on the kernels. -/
def fLayerTailUB (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩

/-- `fLayerTailUB` is `fLayerTailU`. -/
theorem fLayerTailUB_eq : fLayerTailUB = fLayerTailU := by
  funext c point lv
  simp only [fLayerTailUB, fLayerTailU, WRep.dotB_eq, eqKernelAFB_eq, laneWAB_eq]

/-- `fLayerU` over `fSumcheckB`, `fLayerTailUB`. -/
def fLayerUB (g : SegShape) (P step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaG g.sh (P + 8) step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailUB c vp.2 lv

/-- `fLayerUB` is `fLayerU`. -/
theorem fLayerUB_eq : fLayerUB = fLayerU := by
  funext g P step c
  simp only [fLayerUB, fLayerU, fLayerTailUB_eq, fSumcheckB_eq]

/-- `fLayersU` over `fLayerUB`. -/
def fLayersUB (g : SegShape) (P : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerUB g P step c) fun c' => fLayersUB g P steps c'

/-- `fLayersUB` is `fLayersU`. -/
theorem fLayersUB_eq (g : SegShape) (P : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersUB g P steps c = fLayersU g P steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersUB, fLayersU, fLayerUB_eq, fLayersUB_eq g P steps]

/-- `fFirstU` over `firstWArrB`. -/
def fFirstUB (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD (g.sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, .mat (firstWArrB lanesPt)⟩

/-- `fFirstUB` is `fFirstU`. -/
theorem fFirstUB_eq (g : SegShape) (inst segment lanesPt output : List FE2) (committed : FE2) :
    fFirstUB g inst segment lanesPt output committed = fFirstU g inst segment lanesPt output committed := by
  simp only [fFirstUB, fFirstU, firstWArrB_eq]

/-- **`fKHeadU` over `fLayersUB`, `fFirstUB`, `midWtKFB`.** -/
def fKHeadUB (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint (gSegK g) (g.k + 4)) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersUB g P (List.range g.d) (fFirstUB g inst (sl.take g.k) (sl.drop g.k) output cst)) fun claim =>
  VF.bind (fSumcheckB gC2 cst 3 (List.replicate sb none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtKFB g (sl.take g.k) (sl.drop g.k) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

/-- `fKHeadUB` is `fKHeadU`. -/
theorem fKHeadUB_eq : fKHeadUB = fKHeadU := by
  funext g sb P inst output
  simp only [fKHeadUB, fKHeadU, fLayersUB_eq, fFirstUB_eq, midWtKFB_eq, fSumcheckB_eq]

/-- `spSumUF` on `spLanesB`, `spFastKB`, `eqAtFB`. -/
def spSumUFB (g : SegShape) (P : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  let L := ((List.range 25).map (spLanesB (fun i => c.weights.getD i 0) (fun i => sA.getD i 0))).toArray
  spFastKB (2 ^ g.k) (eqAtFB (segPtKF g (P + 4) c.point)) (eqAtFB ϱ) (fun l => L.getD l 0)

/-- `spSumUFB` is `spSumUF`. -/
theorem spSumUFB_eq : spSumUFB = spSumUF := by
  funext g P c ϱ s
  have e : eqAtFB = Lvm.E2V.eqAtF := funext fun ρ ↦ funext (eqAtFB_eq ρ)
  simp only [spSumUFB, spSumUF, spFastKB_eq, spLanesB_eq, e]

/-- **`fSpongeEndU` over `spSumUFB`, `fSumcheckB`.** -/
def fSpongeEndUB (g : SegShape) (sb P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate sb none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (spSumUFB g P c lv.1 s = lv.2)) (VF.pure ⟨lv.1, c.point.take (P + 4) ++ lv.1, s⟩)

/-- `fSpongeEndUB` is `fSpongeEndU`. -/
theorem fSpongeEndUB_eq : fSpongeEndUB = fSpongeEndU := by
  funext g sb P c
  simp only [fSpongeEndUB, fSpongeEndU, spSumUFB_eq, fSumcheckB_eq]

/-- `fSpongeCoreU` over `fKHeadUB`, `fSpongeEndUB`, `toKFB`. -/
def fSpongeCoreUB (g : SegShape) (sb P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHeadUB g sb P inst output) fun hd =>
  VF.bind (fSpongeEndUB g sb P (toKFB hd.claim)) fun en => VF.pure (hd, en)

/-- `fSpongeCoreUB` is `fSpongeCoreU`. -/
theorem fSpongeCoreUB_eq : fSpongeCoreUB = fSpongeCoreU := by
  funext g sb P inst output
  simp only [fSpongeCoreUB, fSpongeCoreU, fKHeadUB_eq, fSpongeEndUB_eq, toKFB_eq]

/-- **`fSpCallerU` over `fSpongeCoreUB`.** -/
def fSpCallerUB (g : SegShape) (sb h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCoreUB g sb (h - 4) r v) fun res => VF.pure (r, v, res)

/-- **`fSpCallerUB` is `fSpCallerU`.** -/
theorem fSpCallerUB_eq : fSpCallerUB = fSpCallerU := by
  funext g sb h
  simp only [fSpCallerUB, fSpCallerU, fSpongeCoreUB_eq]

end Lvm6.V
