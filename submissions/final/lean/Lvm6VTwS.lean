import Lvm6VTwA
import Lvm6KStmt

section
-- Lvm6VTwH
section
-- Lvm6VTwL
-- New for lvm6 (WP-V1b): the fast twin of K1's Keccak layer (`layer6`, K0's normalized layer without the separator)
-- and of the twelve layers. The claim's weights stay symbolic (`WRep.tro A ℓ` = `T(A ⊗ ℓ)`): the tail's dot product is
-- season 1's correlation form (`weightedCF`), the round constants' sum `rcOuterF`; nothing of size 1600 is built.

/-!
# Fast twins: the Keccak layers

* `iotaG` (`iotaSF` with the weights' round-constant sums as a function; `iotaSF_eq`, `map_iotaG`), `map_projectedF`.
* `LClaim` (a claim with `WRep` weights), `LClaim.dec`.
* `fPackRoundsN`, `tw_packRoundsN`; **`fLayer`**, **`tw_layer6`**; **`fLayers`**, **`tw_layers6`**.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

section

variable {F : Type} [Field F]

/-- `iotaSF` with the weights' round-constant sum as a function `rc`. -/
def iotaG (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop (logSteps - 4))
  sumF ((List.range sh.segments).map fun segment ↦
    segments.getD segment 0 * rc (keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0))

theorem iotaSF_eq (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim F) :
    iotaSF sh logSteps step claim = iotaG sh logSteps step claim.point (rcRefF claim.weights) := rfl

end

end Lvm.E2V

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

section Map

variable {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')

theorem map_iotaGT (step : ℕ) (rc : UInt64 → F) :
    φ (Lvm6.K.iotaGT step rc) = Lvm6.K.iotaGT step (fun x => φ (rc x)) := rfl

theorem map_iotaG (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaG sh logSteps step point rc) = iotaG sh logSteps step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaG, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

theorem map_projectedF (c : KClaim F) (c' : KClaim F') (h : c'.mu = c.mu.map φ) (product : List F) :
    φ (projectedF c product) = projectedF c' (product.map φ) := by
  simp only [projectedF, h, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, List.map_filterMap,
    List.zip_map_left, List.filterMap_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  congr 2
  refine List.filterMap_congr fun x _ => ?_
  obtain ⟨m, mask⟩ := x
  by_cases hb : mask.testBit k = true <;> simp [hb, Prod.map]

end Map

theorem map_laneWA (eqL : Array FE2) (beta : FE2) :
    (laneWA eqL beta).map FE2.toE2 = laneWA (eqL.map FE2.toE2) (FE2.toE2 beta) := by
  simp only [laneWA, Array.map_map, Function.comp_def, ← coe_tE, arr_getD_map, map_add, map_mul]

/-! ## Claims with symbolic weights -/

/-- A Keccak claim in the word field with symbolic weights. -/
structure LClaim where
  value : FE2
  mu : List FE2
  point : List FE2
  W : WRep

/-- Its value in `E2`. -/
def LClaim.dec (c : LClaim) : KClaim E2 :=
  ⟨FE2.toE2 c.value, c.mu.map FE2.toE2, c.point.map FE2.toE2, c.W.dec⟩

/-! ## The pack rounds -/

/-- Fast `packRoundsN g`. -/
def fPackRoundsN (g : ℕ) : List FE2 → FE2 → VF (FE2 × List FE2)
  | [], value => VF.pure (value, [])
  | r :: rs, value => VF.bind (fRoundPoly 3 value (some r)) fun msg => VF.bind (fE2Sample g) fun c =>
      VF.bind (fPackRoundsN g rs (polyEvalF msg c)) fun res => VF.pure (res.1, c :: res.2)

/-- The decoding of the pack rounds' value. -/
def pkD (r : FE2 × List FE2) : E2 × List E2 := (FE2.toE2 r.1, r.2.map FE2.toE2)

theorem tw_packRoundsN (g : ℕ) : ∀ (rs : List FE2) (value : FE2),
    TwinF pkD (Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (FE2.toE2 value)) (fPackRoundsN g rs value)
  | [], _ => tw_pure rfl
  | r :: rs, value =>
    tw_bind (f := fun msg => e2Sample g >>= fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2)
        (polyEvalF msg c) >>= fun res => pure (res.1, c :: res.2))
      (tw_roundPoly 3 value (some r)) fun msg =>
      tw_bind (f := fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (polyEvalF (msg.map FE2.toE2) c) >>=
          fun res => pure (res.1, c :: res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact tw_bind (tw_packRoundsN g rs _) fun res => tw_pure rfl

/-! ## K1b: vacuous rounds (the tree's layer 0) -/

/-- Fast `vacRoundsE2 g claim count n`: each round reads its message and draws its challenge, then ignores both. -/
def fVacRounds (g : ℕ) (claim : FE2) (count : ℕ) : ℕ → VF (List FE2 × FE2)
  | 0 => VF.pure ([], claim)
  | n + 1 => VF.bind (fRoundPoly count claim none) fun _ => VF.bind (fE2Sample g) fun _ =>
      VF.bind (fVacRounds g claim count n) fun res => VF.pure (0 :: res.1, res.2)

theorem tw_vacRoundsL (g count : ℕ) (claim : FE2) : ∀ n : ℕ,
    TwinP (fun r => r.1.length = n) scD (vacRoundsE2 g (FE2.toE2 claim) count n) (fVacRounds g claim count n)
  | 0 => twP_pure rfl rfl
  | n + 1 =>
    tw_bindG (f := fun _ => e2Sample g >>= fun _ => vacRoundsE2 g (FE2.toE2 claim) count n >>= fun res =>
        pure ((0 : E2) :: res.1, res.2))
      (tw_roundPoly count claim none) fun _ =>
      tw_bindG (f := fun _ => vacRoundsE2 g (FE2.toE2 claim) count n >>= fun res => pure ((0 : E2) :: res.1, res.2))
        (tw_e2Sample g) fun _ =>
        twP_bind (tw_vacRoundsL g count claim n) fun res hres =>
          twP_pure (by simp [scD, FE2.toE2_zero]) (by simp [hres])

/-- Fast `sumcheckVacE2 g claim count k m`. -/
def fSumcheckVac (g : ℕ) (claim : FE2) (count k m : ℕ) : VF (List FE2 × FE2) :=
  VF.bind (fSumcheck g claim count (List.replicate k none)) fun r =>
  VF.bind (fVacRounds g r.2 count m) fun v => VF.pure (r.1 ++ v.1, v.2)

theorem tw_sumcheckVacL (g count : ℕ) (claim : FE2) (k m : ℕ) :
    TwinP (fun r => r.1.length = k + m) scD (sumcheckVacE2 g (FE2.toE2 claim) count k m)
      (fSumcheckVac g claim count k m) := by
  unfold sumcheckVacE2 fSumcheckVac
  exact twP_bind (tw_sumcheckPlainL g count k claim) fun r hr =>
    twP_bind (tw_vacRoundsL g count r.2 m) fun v hv => twP_pure (by simp [scD]) (by simp [hr, hv])

/-! ## One layer (zero-midstate `16:1` packed RMFE `D = 24, S = 1`, `Shape.tape`) -/

/-- The fast layer's tail: `t`, the check, `β`, the next claim (weights `T(eqZ ⊗ laneWA eqL β)`). -/
def fLayerTail (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

/-- **The fast zero-midstate `16:1` RMFE layer** (`layer6 κ step`, `Shape.tape`). -/
def fLayer (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTail c s vp.2 lv

theorem tw_layerTail (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (Lvm6.KPack.layerTailE2N c.dec (FE2.toE2 s) (point.map FE2.toE2) (scD lv))
      (fLayerTail c s point lv) := by
  unfold Lvm6.KPack.layerTailE2N
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
    rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_add, map_mul, map_sumF, map_getD, map_instWeightsF, map_eqKernelAF, LClaim.dec,
      scD, List.map_take, List.map_drop]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_instWeightsF, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]

theorem tw_layer6 (κ step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6 κ step c.dec) (fLayer κ step c) := by
  unfold Lvm6.K.layer6
  refine tw_bind (tw_e2Reads _) fun product => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s => ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF Shape.tape κ step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
    refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
    exact tw_layerTail c s vp.2 lv hlv

/-- K1b: **the fast layer 0** (`layer6K κ step`, position rounds 9–11 vacuous); otherwise as the fast zero-midstate `16:1` RMFE layer** (`layer6 κ step`, `Shape.tape`). -/
def fLayerK (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheckVac gC3 vp.1 4 8 3) fun lv =>
  fLayerTail c s vp.2 lv

theorem tw_layer6K (κ step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6K κ step c.dec) (fLayerK κ step c) := by
  unfold Lvm6.K.layer6K fLayerK
  refine tw_bind (tw_e2Reads _) fun product => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s => ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF Shape.tape κ step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
    refine twP_bind (tw_sumcheckVacL gC3 4 _ 8 3) fun lv hlv => ?_
    exact tw_layerTail c s vp.2 lv hlv

/-! ## The layers -/

/-- **The fast layers** `steps`, in order. -/
def fLayers (κ : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayer κ step c) fun c' => fLayers κ steps c'

theorem tw_layers6 (κ : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.K.layers6 κ steps c.dec) (fLayers κ steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6 κ step c) fun c' => tw_layers6 κ steps c'

end Lvm6.V

end

-- New for lvm6 (WP-V1b): fast twins of K1's reduction head (`kHead6`: the segment and lane point, `c_st`, the first
-- claim, twelve layers, the middle-state opening) and of the tree batch (`treeProg`, §6.2 rows 1–10) and its phase
-- form (`treeProgS`: the column claims as point claims, the slices to ring switching).

/-!
# Fast twins: the reduction head and the tree phase

* `tw_dDraw`, `tw_dDraws`, `tw_gPoint`, `tw_kRead`, `tw_kReads` (`decK`: lane 0 of a read at its offset).
* `firstWArr` (the first claim's weights with the lane kernel and the powers `x^z` tabulated), `fFirst`, `fFirst_dec`.
* **`fKHead6`**, **`tw_kHead6`**; `toKF` (the weights materialized once, after the layers).
* **`fTreeProg`**, **`tw_treeProg`**; `TreeSF` (point claims), **`fTreeProgS`**, **`tw_treeProgS`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Finset

/-! ## Draws, points, words -/

/-- Fast `dDraw`: one answer's lanes 0–1. -/
def fDDraw : VF FE2 := VF.bind fSample fun a => VF.pure (fe2OfAns a)

theorem tw_dDraw : TwinF FE2.toE2 Lvm6.K.dDraw fDDraw := tw_sample fun a => tw_pure (e2OfE_chal a).symm

/-- Fast `dDraws n`. -/
def fDDraws : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind fDDraw fun x => VF.bind (fDDraws n) fun xs => VF.pure (x :: xs)

theorem tw_dDraws : ∀ n, TwinF (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      tw_bind (tw_dDraws n) fun xs => tw_pure rfl

/-- Fast `gPoint g n`. -/
def fGPoint (g n : ℕ) : VF (List FE2) :=
  VF.bind (fE2Sample g) fun c => VF.bind (fDDraws n) fun cs => VF.pure (c :: cs)

theorem tw_gPoint (g n : ℕ) : TwinF (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bind (tw_e2Sample g) fun c => tw_bind (tw_dDraws n) fun cs => tw_pure rfl

/-- A read's lane 0 as a `K` word (8 bytes or more: the word at its offset). -/
def decK (π : ByteArray) (o w : ℕ) : K :=
  if 8 ≤ w then FK.toBF64 (kAt π o) else (eOfBytes (((bl π).drop o).take w)).limb 0

theorem decK_eq (π : ByteArray) (o w : ℕ) : decK π o w = (eOfBytes (((bl π).drop o).take w)).limb 0 := by
  unfold decK
  split
  · rw [limb_eOfBytes]
    refine Lvm.VEq.toBF64_kAt_of π o _ fun i hi => ?_
    rw [show 8 * (0 : Fin 3).val = 0 from rfl, List.drop_zero, get!_bl, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
  · rfl

/-- Fast `kRead`. -/
def fKRead : VF K := fun π tr => (fRead π tr).map fun r => (decK π r.1.1 r.1.2, r.2)

theorem tw_kRead : TwinF id Lvm6.K.kRead fKRead :=
  twin_map' (R := readR) (fun x => x.limb 0) (fun π ow => decK π ow.1 ow.2) twin_read fun π ow x hR => by
    simp only [readR] at hR
    show decK π ow.1 ow.2 = _
    rw [decK_eq, hR]

/-- Fast `kReads n`. -/
def fKReads : ℕ → VF (List K)
  | 0 => VF.pure []
  | n + 1 => VF.bind fKRead fun x => VF.bind (fKReads n) fun xs => VF.pure (x :: xs)

theorem tw_kReads : ∀ n, TwinF id (Lvm6.K.kReads n) (fKReads n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => Lvm6.K.kReads n >>= fun xs => pure (x :: xs)) tw_kRead fun x =>
      tw_bind (tw_kReads n) fun xs => tw_pure rfl

/-! ## The first claim -/

theorem toE2_algebraMap (k : K) : FE2.toE2 (algebraMap K FE2 k) = algebraMap K E2 k := by
  apply QuadraticAlgebra.ext <;> rfl

/-- `x^z = nF (2^z)` for `z < 64`, in the word field. -/
def xsTab : Array FE2 := ((List.range 64).map fun z => (nF (2 ^ z) : FE2)).toArray

theorem xsTab_getD {z : ℕ} (hz : z < 64) : xsTab.getD z 0 = nF (2 ^ z) := by
  simp [xsTab, array_getD_toArrayF, List.getD_eq_getElem?_getD, hz]

/-- The first claim's weights (`firstWeightsF`) with the lane kernel and the powers tabulated. -/
def firstWArr (lp : List FE2) : Array FE2 :=
  let E := eqKernelAF lp
  ((List.range keccakBits).map fun j => E.getD (j / 64) 0 * xsTab.getD (j % 64) 0).toArray

theorem firstWArr_dec (lp : List FE2) :
    (firstWArr lp).toList.map FE2.toE2 = firstWeightsF (lp.map FE2.toE2) := by
  simp only [firstWArr, List.toList_toArray, List.map_map, firstWeightsF]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by simpa [keccakBits] using hj
  simp only [Function.comp_apply]
  rw [xsTab_getD (Nat.mod_lt _ (by norm_num)), toE2_mul', arr_getD_toList, eqKernelAF_toList, toE2_getD,
    ← coe_tE, map_eqKernelF]
  congr 1
  all_goals exact toE2_algebraMap _

/-- The fast zero-midstate `16:1` RMFE first claim (`firstClaimT`). -/
def fFirst (inst lanesPt output : List FE2) : LClaim :=
  ⟨dotF ((eqKernelF lanesPt).take 25) output, eqKernelF (inst.take 4), inst.drop 4, .mat (firstWArr lanesPt)⟩

theorem fFirst_dec (inst lanesPt output : List FE2) :
    (fFirst inst lanesPt output).dec = Lvm6.K.firstClaimT (inst.map FE2.toE2)
      (lanesPt.map FE2.toE2) (output.map FE2.toE2) := by
  simp only [fFirst, LClaim.dec, WRep.dec, Lvm6.K.firstClaimT, firstWArr_dec]
  simp only [← coe_tE, map_dotF, map_eqKernelF, List.map_take, List.map_drop]

/-! ## The reduction head -/

/-- The multi-segment head's output in the word field (`KB.kHead6Multi`). -/
structure HeadOutF where
  sl : List FE2
  cst : FE2
  claim : LClaim
  ϱm : List FE2
  cout : FE2

/-- Its value in `E2`. -/
def HeadOutF.dec (h : HeadOutF) : Lvm6.K.HeadOut :=
  ⟨h.sl.map FE2.toE2, FE2.toE2 h.cst, h.claim.dec, h.ϱm.map FE2.toE2, FE2.toE2 h.cout⟩

/-- The zero-midstate tree head's output in the word field. -/
structure TreeHeadOutF where
  lanes : List FE2
  claim : LClaim

/-- Its value in `E2`. -/
def TreeHeadOutF.dec (h : TreeHeadOutF) : Lvm6.K.TreeHeadOut :=
  ⟨h.lanes.map FE2.toE2, h.claim.dec⟩

/-- **Fast `kHead6 κ inst output` (zero-midstate `16:1` RMFE `D = 24, S = 1`, `Shape.tape`).** -/
def fKHead6 (κ : ℕ) (inst output : List FE2) : VF TreeHeadOutF :=
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  -- R13: the first claim at `digestPt lanes = (r₀, r₁, 0, 0, 0)`.
  -- K1b: layer 0 with its position rounds 9–11 vacuous, then layers 1–23.
  VF.bind (fLayerK κ 0 (fFirst inst (Lvm6.K.digestPt lanes) output)) fun c0 =>
  VF.bind (fLayers κ (List.range' 1 23) c0) fun claim =>
  VF.pure ⟨lanes, claim⟩

theorem toE2_headD (l : List FE2) : FE2.toE2 (l.headD 0) = (l.map FE2.toE2).headD 0 := map_headD tE l

theorem tw_kHead6 (κ : ℕ) (inst output : List FE2) :
    TwinF TreeHeadOutF.dec (Lvm6.K.kHead6 κ (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6 κ inst output) := by
  unfold Lvm6.K.kHead6 fKHead6
  refine tw_bind (tw_gPoint _ _) fun lanes => ?_
  have hd : Lvm6.K.digestPt (lanes.map FE2.toE2) =
      (Lvm6.K.digestPt lanes).map FE2.toE2 := by
    simp [Lvm6.K.digestPt, List.map_take]
  rw [hd, ← fFirst_dec]
  exact tw_bind (tw_layer6K _ _ _) fun c0 => tw_bind (tw_layers6 _ _ _) fun claim => tw_pure rfl

/-! ## The tree batch -/

/-- The weights materialized (after the layers). -/
def WRep.arr : WRep → Array FE2
  | .mat w => w
  | .tro _ A ℓ _ _ => (linearTransposeF (outerUGF A ℓ)).toArray

/-- A claim with materialized weights. -/
def toKF (c : LClaim) : KClaimF := ⟨c.value, c.mu, c.point, c.W.arr⟩

theorem toKF_dec (c : LClaim) : (toKF c).dec = c.dec := by
  cases c with
  | mk v mu pt W =>
    cases W with
    | mat w => rfl
    | tro pA A ℓ hp hA =>
      simp only [toKF, KClaimF.dec, LClaim.dec, WRep.arr, WRep.dec, List.toList_toArray]
      rw [← coe_tE, map_linearTransposeF, map_outerUGF]

/-- `oLow` in the word field. -/
def oLowF (u : FE2) (dd : List FE2) : List FE2 :=
  (List.range 4).map fun m => (1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0

theorem map_oLowF (u : FE2) (dd : List FE2) : (oLowF u dd).map FE2.toE2 = Lvm6.K.oLow (FE2.toE2 u) (dd.map FE2.toE2) := by
  simp only [oLowF, Lvm6.K.oLow, List.map_map, Function.comp_def, ← coe_tE, map_add, map_mul, map_one, map_getD]

/-- The tree batch's output in the word field. -/
structure TreeOutF where
  δ : List K
  ρ : List FE2
  dd : List FE2
  u : FE2
  o : List FE2
  hd : TreeHeadOutF
  en : EndOutF

/-- Its value in `E2`. -/
def TreeOutF.dec (t : TreeOutF) : Lvm6.K.TreeOut :=
  ⟨t.δ, t.ρ.map FE2.toE2, t.dd.map FE2.toE2, FE2.toE2 t.u, t.o.map FE2.toE2, t.hd.dec, t.en.dec⟩

/-- **Fast `treeProg κ` (zero-midstate `16:1` RMFE `D = 24, S = 1`).** -/
def fTreeProg (κ : ℕ) : VF TreeOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fKHead6 κ (u :: ρ) (oLowF u dd ++ o')) fun hd =>
  VF.bind (fTreeEnd6 κ (toKF hd.claim)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', hd, en⟩

theorem tw_treeProg (κ : ℕ) : TwinF TreeOutF.dec (Lvm6.K.treeProg κ) (fTreeProg κ) := by
  unfold Lvm6.K.treeProg
  refine tw_bind (tw_kReads 4) fun δ => tw_bind (tw_gPoint _ _) fun ρ => tw_bind (tw_e2Reads 8) fun dd =>
    tw_bind (tw_e2Sample _) fun u => tw_bind (tw_e2Reads 21) fun o' => ?_
  rw [← List.map_cons, ← map_oLowF, ← List.map_append]
  refine tw_bind (tw_kHead6 _ _ _) fun hd => ?_
  rw [show (TreeHeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_treeEnd6 _ _) fun en => tw_pure rfl

/-! ## The tree phase -/

/-- The tree phase's output in the word field: the slices and the column claims as point claims. -/
structure TreeSF where
  pt : List FE2
  s : List FE2
  cols : List (List FE2 × FE2)

/-- A point claim's value: `(eq(p, ·), v)`. -/
def pcDec (c : List FE2 × FE2) : StackClaim6 := (fun q => eqPt (c.1.map FE2.toE2) q, FE2.toE2 c.2)

/-- Its value in `E2` (WP S's `TreeOut`). -/
def TreeSF.dec (t : TreeSF) : Lvm6.TreeOut :=
  ⟨⟨t.pt.map FE2.toE2, fun z => (t.s.map FE2.toE2).getD z 0⟩, t.cols.map pcDec⟩

/-- `treeColsS` (12 claims: wiring slots `0..7` and root slots `4..7`, zero-midstate `M = κ + 4`). -/
def treeColsF (κ : ℕ) (h : Digest) (out : TreeOutF) : List (List FE2 × FE2) :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 3 ++ [0],
      out.dd.getD m 0 + eqAtF out.ρ 0 * algebraMap K FE2 (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0], out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 3 ++ [0], algebraMap K FE2 (K.ofLane (dLane h m))))

theorem map_bitsF {F F' : Type} [Field F] [Field F'] (φ : F →+* F') :
    ∀ (z m : ℕ), (bitsF z m : List F).map φ = bitsF z m
  | _, 0 => rfl
  | z, m + 1 => by simp only [bitsF, List.map_cons, apply_ite (⇑φ), map_one, map_zero, map_bitsF φ (z / 2) m]

theorem treeColsF_dec (κ : ℕ) (h : Digest) (out : TreeOutF) :
    (treeColsF κ h out).map (fun c => (c.1.map FE2.toE2, FE2.toE2 c.2)) = Lvm6.K.treeColsS κ h out.dec := by
  have hA : ∀ k : K, tE (algebraMap K FE2 k) = algebraMap K E2 k := toE2_algebraMap
  simp only [treeColsF, Lvm6.K.treeColsS, Lvm6.K.treeCols, TreeOutF.dec, List.map_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, ← coe_tE, map_add, map_mul, map_zero, map_eqAtF, map_getD,
    map_bitsF tE, hA, kF]

/-- `toS` in the word field. -/
def toSF (κ : ℕ) (h : Digest) (out : TreeOutF) : TreeSF := ⟨out.en.pt, out.en.s, treeColsF κ h out⟩

theorem toSF_dec (κ : ℕ) (h : Digest) (out : TreeOutF) : (toSF κ h out).dec = Lvm6.K.toS κ h out.dec := by
  unfold toSF TreeSF.dec Lvm6.K.toS
  rw [← treeColsF_dec, List.map_map]
  rfl

/-- **Fast `treeProgS sh x`.** -/
def fTreeProgS (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN then
    VF.bind (fTreeProg (sh.logN + 1)) fun out => VF.pure (toSF (sh.logN + 1) x.h out)
  else fun _ _ => none

theorem tw_treeProgS (sh : Lvm6.Shape) (x : Lvm6.Hdr) : TwinF TreeSF.dec (Lvm6.K.treeProgS sh x) (fTreeProgS sh x) := by
  unfold Lvm6.K.treeProgS fTreeProgS
  split
  · exact tw_bind (tw_treeProg _) fun out => tw_pure (toSF_dec _ _ _)
  · intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.V

end

-- New for lvm6 (Strike 2B): shared `fE2Samples`, `coreD`, `spD` used by `Lvm6KMultiTw` and `Lvm6VTwR`.

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- Fast `e2Samples g n`. -/
def fE2Samples (g : ℕ) : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fE2Sample g) fun x => VF.bind (fE2Samples g n) fun xs => VF.pure (x :: xs)

theorem tw_e2Samples (g : ℕ) : ∀ n, TwinF (List.map FE2.toE2) (e2Samples g n) (fE2Samples g n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => e2Samples g n >>= fun xs => pure (x :: xs)) (tw_e2Sample g) fun x =>
      tw_bind (tw_e2Samples g n) fun xs => tw_pure rfl

/-- The decoding of the multi-segment sponge core's value. -/
def coreD (r : HeadOutF × EndOutF) : Lvm6.K.HeadOut × Lvm6.K.EndOut := (r.1.dec, r.2.dec)

/-- The decoding of the multi-segment sponge caller's value. -/
def spD (r : List FE2 × List FE2 × (HeadOutF × EndOutF)) : Lvm6.K.SpOut :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, coreD r.2.2)

end Lvm6.V
