-- New for every H(0) (Δ4): the fast twin of the H(0) tree layer (`layer6H`), beside `fLayer` (`Lvm6VTwL`).
import Lvm6VTwL
import Lvm6KLayerH

/-!
# Fast twins: the H(0) tree layers

* `unitA`, **`laneFormsC`** (the 25 lane values of `T(A ⊗ ℓ)` folded over `z` at `eq(q)`, from the 50 correlations
  `weightedCF` reads; `laneFormsC_getD`: lane `m` is `weightedCF` at the unit vector of `m`), `laneRead_unit`;
* **`WRep.lanes`** (the readout `W'` of symbolic weights) and **`toE2_lanes_getD`** (it is `laneRead` of the
  decoded weights);
* `map_laneRead`, `map_hLaneW`;
* **`fLayerTailH`**, **`fLayerH`**, `tw_layerTailH`, **`tw_layer6H`**; `fLayersH`, `tw_layers6H`; `fTreeLayersH`,
  **`tw_treeLayersH`** (layer 0 `fLayerK`, then `fLayerH`).

The next claim's weights stay symbolic, `.tro p_hi eq(p_hi) Y'`, so the next layer's iota and readout and the
tree end read them as they read the leader's `.tro` weights.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm6.H
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Finset

section Gen

variable {F : Type} [Field F]

/-- The unit vector of lane `m` (25 lanes). -/
def unitA (m : ℕ) : Array F := (Array.range 25).map fun l => if l = m then 1 else 0

/-- `Σ_{y<5} a_{c + 5y}`: the sum over column `c` of a lane vector. -/
def colSum (a : Array F) (c : ℕ) : F :=
  a.getD c 0 + a.getD (c + 5) 0 + a.getD (c + 10) 0 + a.getD (c + 15) 0 + a.getD (c + 20) 0

/-- The lane values `P_m + Σ P_{column c+1} + Σ Q_{column c−1}` (`c` the column of `m`), from the lane vectors
`P`, `Q`, their column sums computed once. -/
def laneFormsOf (P Q : Array F) : Array F :=
  let cP : Array F := (Array.range 5).map (colSum P)
  let cQ : Array F := (Array.range 5).map (colSum Q)
  (Array.range 25).map fun m => P.getD m 0 + cP.getD ((m % 5 + 1) % 5) 0 + cQ.getD ((m % 5 + 4) % 5) 0

/-- **The lane values of `T(A ⊗ ℓ)` at `eq(q)`** from the correlations `corr r = corrGF A eq(q) r`: with
`P_l = ℓ_{π l}·corr(ρ_l)`, `Q_l = ℓ_{π l}·corr(ρ_l + 1)`, lane `m` (column `c`) is
`P_m + ΣP_{column c+1} + ΣQ_{column c−1}` (`weightedCF` at the unit vector of `m`, `laneFormsC_getD`). -/
def laneFormsC (corr : ℕ → F) (ℓ : Array F) : Array F :=
  laneFormsOf ((Array.range 25).map fun l => ℓ.getD (Lvm.keccakPi l) 0 * corr (rhoA.getD l 0))
    ((Array.range 25).map fun l => ℓ.getD (Lvm.keccakPi l) 0 * corr ((rhoA.getD l 0 + 1) % 64))

theorem getD_map_range (f : ℕ → F) {n i : ℕ} (hi : i < n) : ((Array.range n).map f).getD i 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, hi]

/-- **The lane forms against a lane vector**: `Σ_l (e_l + S_{x_l − 1}) P_l + S_{x_l + 1} Q_l`, `S_c` the column sums
of `e`, is `Σ_m e_m · (laneFormsOf P Q)_m` (a ring identity in the 75 entries). -/
theorem laneFormsOf_dot (P Q eqL : Array F) :
    ∑ l ∈ range 25, ((eqL.getD l 0 + colSum eqL ((l % 5 + 4) % 5)) * P.getD l 0 +
      colSum eqL ((l % 5 + 1) % 5) * Q.getD l 0) =
      ∑ m ∈ range 25, eqL.getD m 0 * (laneFormsOf P Q).getD m 0 := by
  simp only [laneFormsOf, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMod, Nat.reduceAdd,
    getD_map_range _ (show (0 : ℕ) < 25 by norm_num), getD_map_range _ (show (1 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (2 : ℕ) < 25 by norm_num), getD_map_range _ (show (3 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (4 : ℕ) < 25 by norm_num), getD_map_range _ (show (5 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (6 : ℕ) < 25 by norm_num), getD_map_range _ (show (7 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (8 : ℕ) < 25 by norm_num), getD_map_range _ (show (9 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (10 : ℕ) < 25 by norm_num), getD_map_range _ (show (11 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (12 : ℕ) < 25 by norm_num), getD_map_range _ (show (13 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (14 : ℕ) < 25 by norm_num), getD_map_range _ (show (15 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (16 : ℕ) < 25 by norm_num), getD_map_range _ (show (17 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (18 : ℕ) < 25 by norm_num), getD_map_range _ (show (19 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (20 : ℕ) < 25 by norm_num), getD_map_range _ (show (21 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (22 : ℕ) < 25 by norm_num), getD_map_range _ (show (23 : ℕ) < 25 by norm_num),
    getD_map_range _ (show (24 : ℕ) < 25 by norm_num), getD_map_range (colSum P) (show (0 : ℕ) < 5 by norm_num),
    getD_map_range (colSum P) (show (1 : ℕ) < 5 by norm_num), getD_map_range (colSum P) (show (2 : ℕ) < 5 by norm_num),
    getD_map_range (colSum P) (show (3 : ℕ) < 5 by norm_num), getD_map_range (colSum P) (show (4 : ℕ) < 5 by norm_num),
    getD_map_range (colSum Q) (show (0 : ℕ) < 5 by norm_num), getD_map_range (colSum Q) (show (1 : ℕ) < 5 by norm_num),
    getD_map_range (colSum Q) (show (2 : ℕ) < 5 by norm_num), getD_map_range (colSum Q) (show (3 : ℕ) < 5 by norm_num),
    getD_map_range (colSum Q) (show (4 : ℕ) < 5 by norm_num), colSum]
  ring

/-- The sum against the unit vector of `k` picks entry `k`. -/
theorem sum_unitA (X : ℕ → F) {k : ℕ} (hk : k < 25) : ∑ m ∈ range 25, (unitA k : Array F).getD m 0 * X m = X k := by
  rw [Finset.sum_congr rfl fun m hm => by rw [unitA, getD_map_range _ (mem_range.1 hm)]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range 25) k X]
  exact ite_eq_left_of_eq_true _ _ (eq_true (mem_range.2 hk))

private theorem foldl_add_sumH (g : ℕ → F) : ∀ (l : List ℕ) (a : F),
    l.foldl (fun acc k => acc + g k) a = a + (l.map g).sum
  | [], a => by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | k :: l, a => by rw [List.foldl_cons, foldl_add_sumH g l]; simp only [add_assoc, List.map_cons, List.sum_cons]

/-- `weightedCF` as a sum over the 25 lanes. -/
theorem weightedCF_expand (corr : ℕ → F) (eqL ℓ : Array F) :
    weightedCF corr eqL ℓ = ∑ l ∈ range 25, ℓ.getD (Lvm.keccakPi l) 0 *
      ((eqL.getD l 0 + ((Array.range 5).map fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 +
          eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0).getD ((l % 5 + 4) % 5) 0) * corr (rhoA.getD l 0) +
        ((Array.range 5).map fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 +
          eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0).getD ((l % 5 + 1) % 5) 0 *
          corr ((rhoA.getD l 0 + 1) % 64)) := by
  simp only [weightedCF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    foldl_add_sumH, pure_bind, zero_add]
  show ((List.range' 0 25).map _).sum = _
  rw [← List.range_eq_range', ← sumF_eq_sum, sumF_map_range]

/-- **`weightedCF` is linear in its lane vector, with the lane forms as coefficients.** -/
theorem weightedCF_lanes (corr : ℕ → F) (eqL ℓ : Array F) :
    weightedCF corr eqL ℓ = ∑ m ∈ range 25, eqL.getD m 0 * (laneFormsC corr ℓ).getD m 0 := by
  rw [weightedCF_expand, laneFormsC, ← laneFormsOf_dot]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  rw [getD_map_range _ hl, getD_map_range _ hl, getD_map_range (fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 +
    eqL.getD (c + 10) 0 + eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0) (show (l % 5 + 4) % 5 < 5 by omega),
    getD_map_range (fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 + eqL.getD (c + 15) 0 +
      eqL.getD (c + 20) 0) (show (l % 5 + 1) % 5 < 5 by omega)]
  simp only [colSum]
  ring

/-- **`weightedRefF` is linear in its lane vector, with the readout as coefficients.** -/
theorem weightedRef_lanes (B eqL : Array F) (w : List F) :
    weightedRefF B eqL w = ∑ m ∈ range 25, eqL.getD m 0 * (laneRead B w).getD m 0 := by
  simp only [weightedRefF]
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [laneRead, getD_map_range _ (mem_range.1 hm)]
  simp only [array_getD_toArrayF]

/-- **The readout is `weightedRefF` at a unit vector.** -/
theorem laneRead_unit (B : Array F) (w : List F) {m : ℕ} (hm : m < 25) :
    (laneRead B w).getD m 0 = weightedRefF B (unitA m) w := by
  rw [weightedRef_lanes, sum_unitA _ hm]

/-- **Lane `m` of `laneFormsC` is `weightedCF` at the unit vector of `m`.** -/
theorem laneFormsC_getD (corr : ℕ → F) (ℓ : Array F) {m : ℕ} (hm : m < 25) :
    (laneFormsC corr ℓ).getD m 0 = weightedCF corr (unitA m) ℓ :=
  ((weightedCF_lanes corr (unitA m) ℓ).trans (sum_unitA _ hm)).symm

end Gen

section Map

variable {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')

theorem map_laneRead (B : Array F) (w : List F) : (laneRead B w).map φ = laneRead (B.map φ) (w.map φ) := by
  simp only [laneRead, Array.map_map, Function.comp_def, map_sumF, List.map_map, map_mul, arr_getD_map,
    map_getD]

theorem map_hLaneW (W eL : Array F) (m0 m1 beta kappa : F) :
    (hLaneW W eL m0 m1 beta kappa).map φ = hLaneW (W.map φ) (eL.map φ) (φ m0) (φ m1) (φ beta) (φ kappa) := by
  simp only [hLaneW, slotA, slotB, Array.map_map, Function.comp_def, map_add, map_mul, arr_getD_map,
    apply_ite φ]

omit [Algebra K F] [Algebra K F'] in
/-- `hLaneW` reads its `W` at the 25 lanes only. -/
theorem hLaneW_congr {W W' : Array F} (h : ∀ i < 25, W.getD i 0 = W'.getD i 0) (eL : Array F)
    (m0 m1 beta kappa : F) : hLaneW W eL m0 m1 beta kappa = hLaneW W' eL m0 m1 beta kappa := by
  unfold hLaneW
  refine Array.map_congr_left fun L hL => ?_
  have hL : L < 25 := by simpa using hL
  have e : ∀ i, W.getD (5 * (L / 5) + i % 5) 0 = W'.getD (5 * (L / 5) + i % 5) 0 := fun i =>
    h _ (by omega)
  simp only [e]

end Map

/-! ## The readout of symbolic weights -/

/-- **The readout `W'` of a claim's symbolic weights at `eqZ = eq(q)`**: `laneRead` of the array, or `laneFormsC`
of the correlations `corrAF (corrTabF q pA)` for `T(eq(pA) ⊗ ℓ)`. -/
def WRep.lanes : WRep → List FE2 → Array FE2 → Array FE2
  | .mat w, _, eqZ => laneRead eqZ w.toList
  | .tro pA _ ℓ _ _, q, _ => laneFormsC (corrAF (corrTabF q pA)) ℓ

theorem unitA_map (m : ℕ) : (unitA m : Array FE2).map FE2.toE2 = unitA m := by
  simp only [unitA, Array.map_map, Function.comp_def]
  congr 1
  funext x
  split <;> simp [← coe_tE]

/-- Lane `m` of the readout is `WRep.dot` at the unit vector of `m`. -/
theorem lanes_getD_dot (W : WRep) (q : List FE2) (eqZ : Array FE2) {m : ℕ} (hm : m < 25) :
    (W.lanes q eqZ).getD m 0 = W.dot q eqZ (unitA m) := by
  cases W with
  | mat w => exact laneRead_unit _ _ hm
  | tro pA A ℓ hp hA => exact laneFormsC_getD _ _ hm

/-- **The readout of symbolic weights is the readout of their value.** -/
theorem toE2_lanes_getD (W : WRep) (q : List FE2) (hq : q.length = 6) {m : ℕ} (hm : m < 25) :
    FE2.toE2 ((W.lanes q (eqKernelAF q)).getD m 0) = (laneRead ((eqKernelAF q).map FE2.toE2) W.dec).getD m 0 := by
  rw [lanes_getD_dot _ _ _ hm, toE2_dot _ _ hq, unitA_map, laneRead_unit _ _ hm]

/-! ## The H(0) layer -/

/-- **The fast H(0) layer's end**: `m₀ m₁`, `β`, the next claim with value `v_L + β(m₀ + β(m₁ + eq(p_L, 7)))` and
weights `T(eq(p_hi) ⊗ Y')` (`.tro`), `Y' = hLaneW W' eq(p_L) m₀ m₁ β κ`, `W'` the readout `WRep.lanes`. -/
def fLayerTailH (c : LClaim) (s : FE2) (point pHi : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Sample gC2) fun beta =>
  let q := z6 pHi
  let A := eqKernelAF q
  let eL := eqKernelAF lv.1
  VF.pure ⟨lv.2 + beta * (m.getD 0 0 + beta * (m.getD 1 0 + eL.getD 7 0)), instWeightsF s, point,
    .tro q A (hLaneW (c.W.lanes q A) eL (m.getD 0 0) (m.getD 1 0) beta (sumF (instWeightsF s))) (z6_length _) rfl⟩

/-- **The fast H(0) layer** (`layer6H κ step`): `fLayer`'s product check, `s` and pack rounds; six cubic `z`
rounds; three quadratic slot rounds; `fLayerTailH`. -/
def fLayerH (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 6 none)) fun zv =>
  VF.bind (fSumcheck gC2 zv.2 3 (List.replicate 3 none)) fun lv =>
  fLayerTailH c s vp.2 zv.1 lv

theorem tw_layerTailH (c : LClaim) (s : FE2) (point pHi : List FE2) (lv : List FE2 × FE2)
    (hp : pHi.length = 6) :
    TwinF LClaim.dec (Lvm6.K.layerTailH c.dec (FE2.toE2 s) (point.map FE2.toE2) (pHi.map FE2.toE2) (scD lv))
      (fLayerTailH c s point pHi lv) := by
  unfold Lvm6.K.layerTailH
  refine tw_bind (tw_e2Reads 2) fun m => ?_
  refine tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_
  have hq : z6 pHi = pHi := by rw [z6_eq (by rw [hp]), List.take_of_length_le (by rw [hp])]
  have hW : ∀ i < 25, ((c.W.lanes (z6 pHi) (eqKernelAF (z6 pHi))).map tE).getD i 0 =
      (laneRead (eqKernelAF (pHi.map tE)) c.dec.weights).getD i 0 := by
    intro i hi
    rw [arr_getD_map, coe_tE, toE2_lanes_getD _ _ (z6_length _) hi, hq, ← coe_tE, map_eqKernelAF]
    rfl
  simp only [LClaim.dec, WRep.dec, scD, nextValueH]
  rw [← coe_tE, map_hLaneW, hLaneW_congr hW, hq]
  simp only [LClaim.dec, WRep.dec, map_add, map_mul, map_getD, ← arr_getD_map, map_eqKernelAF, map_sumF,
    map_instWeightsF]
  rfl

theorem tw_layer6H (κ step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6H κ step c.dec) (fLayerH κ step c) := by
  unfold Lvm6.K.layer6H Lvm6.K.layer6ShH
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
    refine twP_bind (tw_sumcheckPlainL gC3 4 6 vp.1) fun zv hzv => ?_
    refine twP_bind (tw_sumcheckPlainL gC2 3 3 zv.2) fun lv _ => ?_
    exact tw_layerTailH c s vp.2 zv.1 lv hzv

/-- **The fast H(0) layers** `steps`, in order. -/
def fLayersH (κ : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerH κ step c) fun c' => fLayersH κ steps c'

theorem tw_layers6H (κ : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.K.layers6H κ steps c.dec) (fLayersH κ steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6H κ step c) fun c' => tw_layers6H κ steps c'

/-- **The fast H(0) tree layers**: `fLayerK` at step 0, then `fLayersH` at steps `1 … 23`. -/
def fTreeLayersH (κ : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fLayerK κ 0 c) fun c0 => fLayersH κ (List.range' 1 23) c0

theorem tw_treeLayersH (κ : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.treeLayersH κ c.dec) (fTreeLayersH κ c) :=
  tw_bind (tw_layer6K κ 0 c) fun c0 => tw_layers6H κ _ c0

end Lvm6.V
