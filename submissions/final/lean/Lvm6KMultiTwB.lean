-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 3, S = 8, packBits = 0) sponge
-- caller (`spCaller6Multi`). Purely Shape-B-local; reuses `Lvm6VTwL`/`Lvm6VTwH`/`Lvm6VTwS`/`Lvm6VM2K`
-- symbolic weight and sumcheck kernels.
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

/-! ## Fast `iotaGB` and unpacked multi-segment layers -/

theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

/-- Fast unpacked multi-segment layer tail (`layerTailB`). -/
def t3F (d fin : FE2) (t2 : List FE2) : List FE2 :=
  [fin * d⁻¹ + (1 + t2.getD 0 0) * t2.getD 1 0, t2.getD 0 0, t2.getD 1 0]

theorem map_t3F (d fin : FE2) (t2 : List FE2) :
    (t3F d fin t2).map FE2.toE2 = t3B (FE2.toE2 d) (FE2.toE2 fin) (t2.map FE2.toE2) := by
  simp only [t3F, t3B, List.map_cons, List.map_nil, toE2_add', toE2_mul', FE2.toE2_inv, toE2_getD, toE2_one']

def fLayerTailMulti (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun t2 =>
  let t := t3F (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6))) lv.2 t2
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

theorem tw_layerTailMulti (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (layerTailB c.dec (point.map FE2.toE2) (scD lv)) (fLayerTailMulti c point lv) := by
  unfold layerTailB fLayerTailMulti
  refine tw_bind (tw_e2Reads 2) fun t2 => ?_
  have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
  have hd : dotF ((eqKernelF (scD lv).1).take LeanVM.Protocol.Verifier.keccakBits) c.dec.weights = FE2.toE2 (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6))) := by
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights = _
    rw [dot_weightedRef _ _ hl, toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_eqKernelAF, LClaim.dec, scD, List.map_take, List.map_drop]
  dsimp only
  rw [hd, show (scD lv).2 = FE2.toE2 lv.2 from rfl, ← map_t3F]
  generalize t3F (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6))) lv.2 t2 = t
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    simp only [← coe_tE, map_add, map_mul, map_one, map_getD]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD, List.map_nil]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]

/-- Fast unpacked multi-segment layer (`layer6Multi h step`). -/
def fLayerMulti (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailMulti c vp.2 lv

theorem tw_layer6Multi (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6Multi h step c.dec) (fLayerMulti h step c) := by
  unfold layer6Multi fLayerMulti
  have hval : c.dec.value + iotaSB h step c.dec =
      FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
    have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1
    rw [← coe_tE, map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
  exact tw_layerTailMulti c vp.2 lv hlv

def fLayersMulti (h : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMulti h step c) fun c' => fLayersMulti h steps c'

theorem tw_layers6Multi (h : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (layers6Multi h steps c.dec) (fLayersMulti h steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6Multi h step c) fun c' => tw_layers6Multi h steps c'

/-! ## Fast unpacked multi-segment first claim, head, input end, and caller -/

def fFirstMulti (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * output.getD 0 0,
    [], inst ++ segment, .mat (firstWArr lanesPt)⟩

theorem fFirstMulti_dec (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstMulti inst segment lanesPt output committed).dec = firstClaimB (inst.map FE2.toE2)
      (segment.map FE2.toE2) (lanesPt.map FE2.toE2) (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstMulti, LClaim.dec, WRep.dec, firstClaimB, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF,
    List.map_append, List.map_nil]

def midWtMultiF (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

theorem toE2_midWtMultiF (rseg rlane ϱ : List FE2) :
    FE2.toE2 (midWtMultiF rseg rlane ϱ) = midWtB (rseg.map FE2.toE2) (rlane.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtMultiF, midWtB, ← coe_tE, map_mul, map_sum, map_eqAtF]

def fKHead6Multi (h : ℕ) (inst sl output : List FE2) : VF HeadOutF :=
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMulti h (List.range 3) (fFirstMulti inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.pure ⟨sl, cst, claim, [], cst⟩

theorem tw_kHead6Multi (h : ℕ) (inst sl output : List FE2) :
    TwinF HeadOutF.dec (kHead6Multi h (inst.map FE2.toE2) (sl.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6Multi h inst sl output) := by
  unfold kHead6Multi fKHead6Multi
  refine tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstMulti_dec]
  exact tw_bind (tw_layers6Multi _ _ _) fun claim => tw_pure rfl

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

def spSumMultiF (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  spFastMulti (eqAtF (c.point.drop h)) (eqAtF ϱ) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_spSumMultiF (h : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumMultiF h c ϱ s) = ∑ z ∈ range 64, spWtB (c.dec.point.drop h) c.dec.weights
      (ϱ.map FE2.toE2) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumMulti_eq]
  simp only [spSumMultiF]
  rw [← coe_tE, map_spFastMulti]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [coe_tE, toE2_getD, KClaimF.dec]

/-- The coefficient of the omitted slice uses only the first weight of each lane. -/
def spDenF (h : ℕ) (c : KClaimF) (slot : List FE2) : FE2 :=
  ∑ m ∈ range 8, eqAtF (c.point.drop h) m *
    ∑ l ∈ range 25, eqAtF slot (25 * m + l) * c.weights.getD (64 * l) 0

theorem toE2_spDenF (h : ℕ) (c : KClaimF) (slot : List FE2) :
    FE2.toE2 (spDenF h c slot) =
      spWtB (c.dec.point.drop h) c.dec.weights (slot.map FE2.toE2) 0 := by
  simp only [spDenF, spWtB, ← coe_tE, map_sum, map_mul]
  simp only [coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, KClaimF.dec, Nat.add_zero]

def inputSlicesF (h : ℕ) (c : KClaimF) (slot : List FE2) (value : FE2) (tail : List FE2) : List FE2 :=
  ((value + spSumMultiF h c slot (0 :: tail)) * (spDenF h c slot)⁻¹) :: tail

theorem map_inputSlicesF (h : ℕ) (c : KClaimF) (slot : List FE2) (value : FE2) (tail : List FE2) :
    (inputSlicesF h c slot value tail).map FE2.toE2 =
      inputSlicesB h c.dec (slot.map FE2.toE2) (FE2.toE2 value) (tail.map FE2.toE2) := by
  simp only [inputSlicesF, inputSlicesB, List.map_cons, toE2_add', toE2_mul', FE2.toE2_inv,
    toE2_spSumMultiF, toE2_spDenF, toE2_zero']

def fSpongeEnd6Multi (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 63) fun tail =>
  let s := inputSlicesF h c lv.1 lv.2 tail
  VF.guard (decide (spSumMultiF h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem tw_spongeEnd6Multi (h : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (spongeEnd6Multi h c.dec) (fSpongeEnd6Multi h c) := by
  rw [spongeEnd6Multi]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 63) fun tail => ?_
  dsimp only [scD]
  rw [← map_inputSlicesF]
  generalize inputSlicesF h c lv.1 lv.2 tail = s
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · exact (Eq.congr_left (toE2_spSumMultiF h c lv.1 s).symm).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, KClaimF.dec, List.map_append, List.map_take]

def fSpongeCore6Multi (h : ℕ) (inst sl output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6Multi h inst sl output) fun hd =>
  VF.bind (fSpongeEnd6Multi h (toKF hd.claim)) fun en => VF.pure (hd, en)

theorem tw_spongeCore6Multi (h : ℕ) (inst sl output : List FE2) :
    TwinF coreD (spongeCore6Multi h (inst.map FE2.toE2) (sl.map FE2.toE2) (output.map FE2.toE2))
      (fSpongeCore6Multi h inst sl output) := by
  unfold spongeCore6Multi fSpongeCore6Multi
  refine tw_bind (tw_kHead6Multi _ _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6Multi _ _) fun en => tw_pure rfl

def fSpCaller6Multi (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 7) fun sl =>
  VF.bind (fE2Reads 1) fun v =>
  VF.bind (fSpongeCore6Multi h r sl v) fun res => VF.pure (r, v ++ sl.drop 3, res)

theorem tw_spCaller6Multi (h : ℕ) : TwinF spD (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_gPoint _ _) fun sl =>
    tw_bind (tw_e2Reads 1) fun v => tw_bind (tw_spongeCore6Multi _ _ _ _) fun res =>
      tw_pure (by simp only [spD, List.map_append, List.map_drop])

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

/-- `fLayerTailMulti` on `m2B`. -/
def fLayerTailMultiB (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun t2 =>
  let t := t3F (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6))) lv.2 t2
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (t.getD 0 0 + m2B (1 + t.getD 1 0) (t.getD 2 0)) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩

theorem fLayerTailMultiB_eq : fLayerTailMultiB = fLayerTailMulti := by
  funext c point lv
  simp only [fLayerTailMultiB, fLayerTailMulti, WRep.dotB_eq, eqKernelAFB_eq, laneWAB_eq, m2B_mul]

def fLayerMultiB (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailMultiB c vp.2 lv

theorem fLayerMultiB_eq : fLayerMultiB = fLayerMulti := by
  funext h step c
  simp only [fLayerMultiB, fLayerMulti, fLayerTailMultiB_eq, fSumcheckB_eq]

def fLayersMultiB (h : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMultiB h step c) fun c' => fLayersMultiB h steps c'

theorem fLayersMultiB_eq (h : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersMultiB h steps c = fLayersMulti h steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersMultiB, fLayersMulti, fLayerMultiB_eq, fLayersMultiB_eq h steps]

def fFirstMultiB (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * output.getD 0 0,
    [], inst ++ segment, .mat (firstWArrB lanesPt)⟩

theorem fFirstMultiB_eq (inst segment lanesPt output : List FE2) (committed : FE2) :
    fFirstMultiB inst segment lanesPt output committed = fFirstMulti inst segment lanesPt output committed := by
  simp only [fFirstMultiB, fFirstMulti, firstWArrB_eq]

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

/-- The table of `eqTabB n ρ` on `[0, 2^n)`, built once (a function-valued `eqTabB` is eta-expanded by the
compiler, which rebuilds its kernel at every call). -/
def eqArrB (n : ℕ) (ρ : List FE2) : Array FE2 :=
  if ρ.length = n then eqKernelAFB ρ else (Array.range (2 ^ n)).map (eqAtFB ρ)

theorem eqArrB_getD {n : ℕ} (ρ : List FE2) {i : ℕ} (hi : i < 2 ^ n) : (eqArrB n ρ).getD i 0 = eqAtF ρ i := by
  rw [← eqTabB_eq ρ hi]
  unfold eqArrB eqTabB
  split_ifs
  · rfl
  · simp [Array.getD_eq_getD_getElem?, hi]

/-- `midWtMultiFB` on prebuilt tables. -/
def midWtArrB (aSeg aLane aSlot : Array FE2) : FE2 :=
  sumRangeB 7 fun m => m2B (aSeg.getD m 0) (sumRangeB 25 fun l => m2B (aSlot.getD (25 * (m + 1) + l) 0) (aLane.getD l 0))

def midWtMultiFB (rseg rlane ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 5 rlane) (eqArrB 8 ϱ)

theorem midWtMultiFB_eq (rseg rlane ϱ : List FE2) :
    midWtMultiFB rseg rlane ϱ = midWtMultiF rseg rlane ϱ := by
  simp only [midWtMultiFB, midWtArrB, midWtMultiF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), eqArrB_getD rlane (by omega)]

/-- `b1-mid`: claim 2's middle weight at a 9-coordinate slot point (the top coordinate is the `SP` selector bit),
on prebuilt tables (`2^9` slot entries). -/
def midWt9FB (rseg rlane ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 5 rlane) (eqArrB 9 ϱ)

theorem midWt9FB_eq (rseg rlane ϱ : List FE2) :
    midWt9FB rseg rlane ϱ = midWtMultiF rseg rlane ϱ := by
  simp only [midWt9FB, midWtArrB, midWtMultiF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), eqArrB_getD rlane (by omega)]

def fKHead6MultiB (h : ℕ) (inst sl output : List FE2) : VF HeadOutF :=
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMultiB h (List.range 3) (fFirstMultiB inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.pure ⟨sl, cst, claim, [], cst⟩

theorem fKHead6MultiB_eq : fKHead6MultiB = fKHead6Multi := by
  funext h inst sl output
  simp only [fKHead6MultiB, fKHead6Multi, fLayersMultiB_eq, fFirstMultiB_eq]

/-- Accumulate each lane in six words and reduce once at the end. -/
@[inline] def spDotB (w s : ℕ → FE2) (l : ℕ) : FE2 :=
  sumU (fun z => m2U (w (64 * l + z)) (s z)) 0 64

theorem spDotB_eq (w s : ℕ → FE2) (l : ℕ) :
    spDotB w s l = ∑ z ∈ range 64, w (64 * l + z) * s z := by
  simp only [spDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_m2U_eq]
  rw [← sumF_eq_sum, sumF_map_range]

def spFastMultiB (eSeg eSlot w s : ℕ → FE2) : FE2 :=
  sumRangeB 25 fun l => m2B (sumRangeB 8 fun m => m2B (eSeg m) (eSlot (25 * m + l)))
    (spDotB w s l)

theorem spFastMultiB_eq (eSeg eSlot w s : ℕ → FE2) :
    spFastMultiB eSeg eSlot w s = spFastMulti eSeg eSlot w s := by
  simp only [spFastMultiB, spFastMulti, spDotB_eq, sumRangeB_eq, m2B_mul]

/-- `spFastMultiB` on prebuilt tables. -/
def spArrB (aSeg aSlot : Array FE2) (wt : Array FE2) (sA : Array FE2) : FE2 :=
  spFastMultiB (fun m => aSeg.getD m 0) (fun i => aSlot.getD i 0) (fun i => wt.getD i 0) (fun i => sA.getD i 0)

def spSumMultiFB (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  spArrB (eqArrB 3 (c.point.drop h)) (eqArrB 8 ϱ) c.weights s.toArray

theorem spSumMultiFB_eq : spSumMultiFB = spSumMultiF := by
  funext h c ϱ s
  simp only [spSumMultiFB, spArrB, spSumMultiF, spFastMultiB_eq, spFastMulti]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  refine congrArg (· * _) (Finset.sum_congr rfl fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD _ (by omega), eqArrB_getD _ (by omega)]

def spDenFB (h : ℕ) (c : KClaimF) (slot : List FE2) : FE2 :=
  let seg := eqArrB 3 (c.point.drop h)
  let slots := eqArrB 8 slot
  sumRangeB 8 fun m => m2B (seg.getD m 0)
    (sumRangeB 25 fun l => m2B (slots.getD (25 * m + l) 0) (c.weights.getD (64 * l) 0))

theorem spDenFB_eq : spDenFB = spDenF := by
  funext h c slot
  simp only [spDenFB, spDenF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD _ (by omega)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD _ (by omega)]

def fSpongeEnd6MultiB (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 63) fun tail =>
  let s := ((lv.2 + spSumMultiFB h c lv.1 (0 :: tail)) * (spDenFB h c lv.1)⁻¹) :: tail
  VF.guard (decide (spSumMultiFB h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem fSpongeEnd6MultiB_eq : fSpongeEnd6MultiB = fSpongeEnd6Multi := by
  funext h c
  simp only [fSpongeEnd6MultiB, fSpongeEnd6Multi, inputSlicesF, spDenFB_eq, spSumMultiFB_eq, fSumcheckB_eq]
  rfl

def fSpongeCore6MultiB (h : ℕ) (inst sl output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6MultiB h inst sl output) fun hd =>
  VF.bind (fSpongeEnd6MultiB h (toKFB hd.claim)) fun en => VF.pure (hd, en)

theorem fSpongeCore6MultiB_eq : fSpongeCore6MultiB = fSpongeCore6Multi := by
  funext h inst sl output
  simp only [fSpongeCore6MultiB, fSpongeCore6Multi, fKHead6MultiB_eq, fSpongeEnd6MultiB_eq, toKFB_eq]

def fSpCaller6MultiB (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 7) fun sl =>
  VF.bind (fE2Reads 1) fun v =>
  VF.bind (fSpongeCore6MultiB h r sl v) fun res => VF.pure (r, v ++ sl.drop 3, res)

theorem fSpCaller6MultiB_eq : fSpCaller6MultiB = fSpCaller6Multi := by
  funext h
  simp only [fSpCaller6MultiB, fSpCaller6Multi, fSpongeCore6MultiB_eq]

end Lvm6.VBMulti
