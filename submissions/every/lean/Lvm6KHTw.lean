-- New for the H(0) position stage (M-f2): the fast twin of an H(0) layer (`Lvm6.KH.layerHSh`): the 25 lane weights
-- of the incoming claim at the `z` point (from the symbolic weights, one correlation pass as today's tail), the six
-- `z` rounds and three slot rounds, the pivot fold and the dense next weights (`T(eq(r_z) ⊗ coef)`, symbolic).
import Lvm6VTwL
import Lvm6KHLayer
/-!
# Fast twin of the H(0) layer
* `laneCF`, `lanesCF`: the 25 lane weights `Σ_z eq(q, z)·w_{64l+z}` of `T(A ⊗ ℓ)` from the correlations (50 `corr`
  values, as `weightedCF`); **`weightedCF_lanes`**: `weightedCF corr eqL ℓ = Σ_l eqL_l·laneCF corr ℓ l`.
* `WRep.lanes`, **`toE2_lanes`**: the lane weights of a fast claim's weights are `KH.laneW` of its decoding.
* `pivotCoefE` (`pivotCoef` with the slot weights as functions), `fPivotNext` (the next claim, pure),
  **`fPivotNext_dec`**: its decoding is `KH.pivotClaim`. The slot weights `eq(ρ ++ [b])` are two 16-entry tables.
* `fPivotH`, **`tw_pivotH`**; **`fLayerH`**, **`tw_layerH`**: twins of `KH.pivotH`, `KH.layerHSh Shape.tape`.
Work per layer against today's tail (`fLayerTail`): the lane pass replaces the tail's one `weightedCF` (the same 50
correlations); the slot tables (2·30 products), the 25 coefficients (about 10 products each) and the Horner value are
new; the dense weights stay symbolic as today's. Two fewer rounds and one fewer value read.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Finset

/-! ## The lane weights from the correlations -/

section Lanes

variable {F : Type} [Field F] [Algebra K F]

private theorem kh_sum_eq_sum (l : List F) : sumF l = l.sum := by
  unfold sumF
  suffices h : ∀ a : F, l.foldl (· + ·) a = a + l.sum by simpa using h 0
  induction l with
  | nil => simp only [List.foldl_nil, List.sum_nil, add_zero, implies_true]
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

private theorem kh_list_sum_range (f : ℕ → F) (n : ℕ) :
    ((List.range n).map f).sum = ∑ y ∈ Finset.range n, f y := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, range_zero, sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem kh_sumF_range (f : ℕ → F) (n : ℕ) :
    sumF ((List.range n).map f) = ∑ y ∈ Finset.range n, f y := by
  rw [kh_sum_eq_sum, kh_list_sum_range]

private theorem kh_foldl_add_sum (g : ℕ → F) : ∀ (l : List ℕ) (a : F),
    l.foldl (fun acc k => acc + g k) a = a + (l.map g).sum
  | [], a => by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | k :: l, a => by rw [List.foldl_cons, kh_foldl_add_sum g l]; simp only [add_assoc, List.map_cons,
      List.sum_cons]

private theorem kh_rhoA_getD (l : ℕ) : rhoA.getD l 0 = Lvm.keccakRho.getD l 0 := by
  simp only [rhoA, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- A column sum of `eqL`. -/
def khColS (eqL : Array F) (c : ℕ) : F := ∑ y ∈ Finset.range 5, eqL.getD (c + 5 * y) 0

/-- `weightedCF` as a sum (`LvmE2VFastK`'s private `weightedC_sum`, restated). -/
theorem kh_weightedC_sum (corr : ℕ → F) (eqL laneW : Array F) :
    weightedCF corr eqL laneW = ∑ l ∈ Finset.range 25, laneW.getD (Lvm.keccakPi l) 0 *
      ((eqL.getD l 0 + khColS eqL ((l % 5 + 4) % 5)) * corr (Lvm.keccakRho.getD l 0) +
        khColS eqL ((l % 5 + 1) % 5) * corr ((Lvm.keccakRho.getD l 0 + 1) % 64)) := by
  simp only [weightedCF, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, kh_foldl_add_sum, pure_bind, zero_add]
  have hS : ∀ c < 5, ((Array.range 5).map fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 +
      eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0).getD c 0 = khColS eqL c := by
    intro c hc
    simp only [Array.getD_eq_getD_getElem?, Array.size_map, Array.size_range, hc, getElem?_pos,
        Array.getElem_map, Array.getElem_range, Option.getD_some, khColS, sum_range_succ, range_one,
        sum_singleton, mul_zero, add_zero, mul_one, Nat.reduceMul]
  show ((List.range' 0 25).map _).sum = _
  rw [← List.range_eq_range', kh_list_sum_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hS _ (by (clear * -; omega)), hS _ (by (clear * -; omega)), kh_rhoA_getD]

private theorem kh_regroup (e f : ℕ → F) (k k' : ℕ) (hk : (k = 1 ∧ k' = 4) ∨ (k = 4 ∧ k' = 1)) :
    ∑ l ∈ Finset.range 25, (∑ y ∈ Finset.range 5, e ((l % 5 + k') % 5 + 5 * y)) * f l =
      ∑ l ∈ Finset.range 25, e l * ∑ y ∈ Finset.range 5, f ((l % 5 + k) % 5 + 5 * y) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceMod, zero_add]
    ring

/-- `ℓ_{π l}·corr(ρ_l)`. -/
def khG (corr : ℕ → F) (ℓ : Array F) (l : ℕ) : F := ℓ.getD (Lvm.keccakPi l) 0 * corr (Lvm.keccakRho.getD l 0)

/-- `ℓ_{π l}·corr(ρ_l + 1)`. -/
def khH (corr : ℕ → F) (ℓ : Array F) (l : ℕ) : F := ℓ.getD (Lvm.keccakPi l) 0 * corr ((Lvm.keccakRho.getD l 0 + 1) % 64)

/-- **Lane `m`'s weight** of `T(A ⊗ ℓ)` (closed form): `g_m + Σ_y g_{(m+1) mod 5 + 5y} + Σ_y h_{(m+4) mod 5 + 5y}`. -/
def laneCF (corr : ℕ → F) (ℓ : Array F) (m : ℕ) : F :=
  khG corr ℓ m + ∑ y ∈ Finset.range 5, khG corr ℓ ((m % 5 + 1) % 5 + 5 * y) +
    ∑ y ∈ Finset.range 5, khH corr ℓ ((m % 5 + 4) % 5 + 5 * y)

/-- **`weightedCF` is linear in `eqL`, with the lane weights `laneCF`.** -/
theorem weightedCF_lanes (corr : ℕ → F) (eqL ℓ : Array F) :
    weightedCF corr eqL ℓ = ∑ m ∈ Finset.range 25, eqL.getD m 0 * laneCF corr ℓ m := by
  rw [kh_weightedC_sum]
  have h1 := kh_regroup (fun i => eqL.getD i 0) (khG corr ℓ) 1 4 (Or.inl ⟨rfl, rfl⟩)
  have h2 := kh_regroup (fun i => eqL.getD i 0) (khH corr ℓ) 4 1 (Or.inr ⟨rfl, rfl⟩)
  simp only [khColS] at *
  have e : ∀ l, ℓ.getD (Lvm.keccakPi l) 0 *
      ((eqL.getD l 0 + ∑ y ∈ Finset.range 5, eqL.getD ((l % 5 + 4) % 5 + 5 * y) 0) * corr (Lvm.keccakRho.getD l 0) +
        (∑ y ∈ Finset.range 5, eqL.getD ((l % 5 + 1) % 5 + 5 * y) 0) * corr ((Lvm.keccakRho.getD l 0 + 1) % 64)) =
      eqL.getD l 0 * khG corr ℓ l +
        (∑ y ∈ Finset.range 5, eqL.getD ((l % 5 + 4) % 5 + 5 * y) 0) * khG corr ℓ l +
        (∑ y ∈ Finset.range 5, eqL.getD ((l % 5 + 1) % 5 + 5 * y) 0) * khH corr ℓ l := by
    intro l; simp only [khG, khH]; ring
  simp only [e, Finset.sum_add_distrib, h1, h2, laneCF, mul_add]

/-- The 50 correlation products, then the 25 lane weights (column sums of 5). -/
def lanesCF (corr : ℕ → F) (ℓ : Array F) : Array F :=
  let g := (Array.range 25).map (khG corr ℓ)
  let h := (Array.range 25).map (khH corr ℓ)
  let col (a : Array F) (c : ℕ) : F :=
    a.getD c 0 + a.getD (c + 5) 0 + a.getD (c + 10) 0 + a.getD (c + 15) 0 + a.getD (c + 20) 0
  (Array.range 25).map fun m => g.getD m 0 + col g ((m % 5 + 1) % 5) + col h ((m % 5 + 4) % 5)

private theorem kh_range_getD (f : ℕ → F) {i : ℕ} (hi : i < 25) : ((Array.range 25).map f).getD i 0 = f i := by
  simp only [Array.getD_eq_getD_getElem?, Array.size_map, Array.size_range, hi, getElem?_pos,
    Array.getElem_map, Array.getElem_range, Option.getD_some]

theorem lanesCF_getD (corr : ℕ → F) (ℓ : Array F) {m : ℕ} (hm : m < 25) :
    (lanesCF corr ℓ).getD m 0 = laneCF corr ℓ m := by
  simp only [lanesCF, kh_range_getD _ hm, laneCF, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc1 : (m % 5 + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hc4 : (m % 5 + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [kh_range_getD _ (by omega : (m % 5 + 1) % 5 < 25), kh_range_getD _ (by omega : (m % 5 + 1) % 5 + 5 < 25),
    kh_range_getD _ (by omega : (m % 5 + 1) % 5 + 10 < 25), kh_range_getD _ (by omega : (m % 5 + 1) % 5 + 15 < 25),
    kh_range_getD _ (by omega : (m % 5 + 1) % 5 + 20 < 25),
    kh_range_getD _ (by omega : (m % 5 + 4) % 5 < 25), kh_range_getD _ (by omega : (m % 5 + 4) % 5 + 5 < 25),
    kh_range_getD _ (by omega : (m % 5 + 4) % 5 + 10 < 25), kh_range_getD _ (by omega : (m % 5 + 4) % 5 + 15 < 25),
    kh_range_getD _ (by omega : (m % 5 + 4) % 5 + 20 < 25)]
  simp only [Nat.reduceMul, mul_zero, add_zero, mul_one]

/-- The unit vector `e_m` over the 25 lanes. -/
def unitA (m : ℕ) : Array F := (Array.range 25).map fun i => if i = m then 1 else 0

theorem unitA_getD (m : ℕ) {i : ℕ} (hi : i < 25) : (unitA (F := F) m).getD i 0 = if i = m then 1 else 0 := by
  rw [unitA, kh_range_getD _ hi]

theorem sum_unitA (m : ℕ) (hm : m < 25) (X : ℕ → F) :
    ∑ i ∈ Finset.range 25, (unitA m).getD i 0 * X i = X m := by
  rw [Finset.sum_congr rfl fun i hi => by
    rw [unitA, kh_range_getD _ (Finset.mem_range.mp hi), ite_mul, one_mul, zero_mul]]
  rw [Finset.sum_ite_eq' (Finset.range 25) m X, if_pos (Finset.mem_range.mpr hm)]

/-- `weightedCF` at `e_m` is lane `m`'s weight. -/
theorem weightedCF_unit (corr : ℕ → F) (ℓ : Array F) {m : ℕ} (hm : m < 25) :
    weightedCF corr (unitA m) ℓ = (lanesCF corr ℓ).getD m 0 := by
  rw [weightedCF_lanes, sum_unitA m hm, lanesCF_getD _ _ hm]

/-- One lane of `weightedRefF`. -/
def laneRefF (eqZ : Array F) (w : List F) (l : ℕ) : F :=
  sumF ((List.range 64).map fun z => eqZ.getD z 0 * w.toArray.getD (64 * l + z) 0)

theorem weightedRefF_lanes (eqZ eqL : Array F) (w : List F) :
    weightedRefF eqZ eqL w = ∑ l ∈ Finset.range 25, eqL.getD l 0 * laneRefF eqZ w l := by
  simp only [weightedRefF, laneRefF]
  rw [kh_sumF_range]

end Lanes

/-- **The 25 lane weights at `q`** (`|q| = 6`) of a fast claim's weights. -/
def WRep.lanes : WRep → List FE2 → Array FE2
  | .mat w, q => (Array.range 25).map (laneRefF (eqKernelAF q) w.toList)
  | .tro pA _ ℓ _ _, q => lanesCF (corrAF (corrTabF q pA)) ℓ

theorem WRep.lanes_dot (W : WRep) (q : List FE2) {m : ℕ} (hm : m < 25) :
    (W.lanes q).getD m 0 = W.dot q (eqKernelAF q) (unitA m) := by
  cases W with
  | mat w =>
    simp only [WRep.lanes, WRep.dot]
    rw [weightedRefF_lanes, sum_unitA m hm]
    simp only [Array.getD_eq_getD_getElem?, Array.size_map, Array.size_range, hm, getElem?_pos,
      Array.getElem_map, Array.getElem_range, Option.getD_some]
  | tro pA A ℓ hp hA =>
    simp only [WRep.lanes, WRep.dot]
    rw [weightedCF_unit _ _ hm]

/-- **The lane weights decode to `KH.laneW`.** -/
theorem toE2_lanes (W : WRep) (q : List FE2) (hq : q.length = 6) {m : ℕ} (hm : m < 25) :
    FE2.toE2 ((W.lanes q).getD m 0) = Lvm6.KH.laneW W.dec (q.map FE2.toE2) m := by
  rw [W.lanes_dot q hm, toE2_dot W q hq, weightedRefF_lanes, ← coe_tE, map_eqKernelAF]
  have hu : ∀ i ∈ Finset.range 25, ((unitA m).map tE).getD i 0 * laneRefF (eqKernelAF (q.map tE)) W.dec i =
      (unitA m).getD i 0 * laneRefF (eqKernelAF (q.map tE)) W.dec i := by
    intro i hi
    rw [arr_getD_map, unitA_getD m (Finset.mem_range.mp hi), unitA_getD m (Finset.mem_range.mp hi)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hu, sum_unitA m hm, laneRefF, kh_sumF_range, Lvm6.KH.laneW]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : z < 2 ^ (q.map tE).length := by
    rw [List.length_map, hq]; exact Finset.mem_range.mp hz
  rw [eqKernelAF_getD, if_pos hz', add_comm (64 * m) z]
  congr 1
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-! ## The pivot -/

section Pivot

variable {F : Type} [Field F]

/-- `KH.pivotCoef` with the two slot-weight functions given. -/
def pivotCoefE (κ : F) (W e0 e1 : ℕ → F) (m0 m1 beta : F) (l : ℕ) : F :=
  m0 * Lvm6.KH.bCoef κ W e0 l + m1 * Lvm6.KH.bCoef κ W e1 l +
    beta * (Lvm6.KH.aCoef e0 l + beta * Lvm6.KH.aCoef e1 l)

theorem pivotCoef_eqE (κ : F) (W : ℕ → F) (ρ : List F) (m0 m1 beta : F) (l : ℕ) :
    Lvm6.KH.pivotCoef κ W ρ m0 m1 beta l =
      pivotCoefE κ W (eqAtF (ρ ++ [0])) (eqAtF (ρ ++ [1])) m0 m1 beta l := rfl

theorem aCoef_congr {e e' : ℕ → F} (he : ∀ o < 16, e o = e' o) {l : ℕ} (hl : l < 25) :
    Lvm6.KH.aCoef e l = Lvm6.KH.aCoef e' l := by
  unfold Lvm6.KH.aCoef Lvm6.KH.rowAc
  have h0 := he (0 + 3 * (l / 5)) (by omega)
  have h1 := he (1 + 3 * (l / 5)) (by omega)
  have h2 := he (2 + 3 * (l / 5)) (by omega)
  split_ifs <;> simp only [h0, h1, h2]

theorem bCoef_congr (κ : F) {W W' e e' : ℕ → F} (hW : ∀ i < 25, W i = W' i) (he : ∀ o < 16, e o = e' o)
    {l : ℕ} (hl : l < 25) : Lvm6.KH.bCoef κ W e l = Lvm6.KH.bCoef κ W' e' l := by
  unfold Lvm6.KH.bCoef Lvm6.KH.rowBc Lvm6.KH.laneAlong
  have h0 := he (0 + 3 * (l / 5)) (by omega)
  have h1 := he (1 + 3 * (l / 5)) (by omega)
  have h2 := he (2 + 3 * (l / 5)) (by omega)
  have h15 := he 15 (by omega)
  have w0 := hW (0 + 5 * (l / 5)) (by omega)
  have w1 := hW (1 + 5 * (l / 5)) (by omega)
  have w2 := hW (2 + 5 * (l / 5)) (by omega)
  have w3 := hW (3 + 5 * (l / 5)) (by omega)
  have w4 := hW (4 + 5 * (l / 5)) (by omega)
  have wl := hW l hl
  have wa := hW ((l % 5 + 3) % 5 + 5 * (l / 5)) (by omega)
  split_ifs <;> simp only [h0, h1, h2, h15, w0, w1, w2, w3, w4, wl, wa]

theorem pivotCoefE_congr (κ : F) {W W' e0 e0' e1 e1' : ℕ → F} (hW : ∀ i < 25, W i = W' i)
    (h0 : ∀ o < 16, e0 o = e0' o) (h1 : ∀ o < 16, e1 o = e1' o) (m0 m1 beta : F) {l : ℕ} (hl : l < 25) :
    pivotCoefE κ W e0 e1 m0 m1 beta l = pivotCoefE κ W' e0' e1' m0 m1 beta l := by
  unfold pivotCoefE
  rw [bCoef_congr κ hW h0 hl, bCoef_congr κ hW h1 hl, aCoef_congr h0 hl, aCoef_congr h1 hl]

variable {F' : Type} [Field F'] (φ : F →+* F')

theorem map_aCoef (e : ℕ → F) (l : ℕ) : φ (Lvm6.KH.aCoef e l) = Lvm6.KH.aCoef (fun o => φ (e o)) l := by
  unfold Lvm6.KH.aCoef Lvm6.KH.rowAc
  split_ifs <;> simp

theorem map_bCoef (κ : F) (W e : ℕ → F) (l : ℕ) :
    φ (Lvm6.KH.bCoef κ W e l) = Lvm6.KH.bCoef (φ κ) (fun i => φ (W i)) (fun o => φ (e o)) l := by
  unfold Lvm6.KH.bCoef Lvm6.KH.rowBc
  split_ifs <;> simp

theorem map_pivotCoefE (κ : F) (W e0 e1 : ℕ → F) (m0 m1 beta : F) (l : ℕ) :
    φ (pivotCoefE κ W e0 e1 m0 m1 beta l) = pivotCoefE (φ κ) (fun i => φ (W i)) (fun o => φ (e0 o))
      (fun o => φ (e1 o)) (φ m0) (φ m1) (φ beta) l := by
  simp only [pivotCoefE, map_add, map_mul, map_aCoef, map_bCoef]

end Pivot

/-- **The pivot's next claim, fast**: lane weights at `r_z`, the two slot-weight tables `eq(ρ ++ [b])`, the 25 lane
coefficients, value `v + β(m₀ + β(m₁ + c₁))`, weights `T(eq(r_z) ⊗ coef)` (symbolic). -/
def fPivotNext (c : LClaim) (s : FE2) (point rz ρ : List FE2) (v m0 m1 beta : FE2) : LClaim :=
  let Wl := c.W.lanes (z6 rz)
  let e0 := eqKernelAF (ρ ++ [0])
  let e1 := eqKernelAF (ρ ++ [1])
  let coef := (Array.range 25).map
    (pivotCoefE (sumF (instWeightsF s)) (fun i => Wl.getD i 0) (fun o => e0.getD o 0) (fun o => e1.getD o 0)
      m0 m1 beta)
  ⟨v + beta * (m0 + beta * (m1 + e1.getD 15 0)), instWeightsF s, point,
    .tro (z6 rz) (eqKernelAF (z6 rz)) coef (z6_length _) rfl⟩

private theorem kh_range_getD' (f : ℕ → FE2) {i : ℕ} (hi : i < 25) : ((Array.range 25).map f).getD i 0 = f i := by
  simp only [Array.getD_eq_getD_getElem?, Array.size_map, Array.size_range, hi, getElem?_pos,
    Array.getElem_map, Array.getElem_range, Option.getD_some]

theorem kh_toE2_one : FE2.toE2 1 = 1 := map_one tE

theorem kh_toE2_zero : FE2.toE2 0 = 0 := map_zero tE

private theorem kh_slotW (ρ : List FE2) (hρ : ρ.length = 3) (b : FE2) {o : ℕ} (ho : o < 16) :
    FE2.toE2 ((eqKernelAF (ρ ++ [b])).getD o 0) = eqAtF (ρ.map FE2.toE2 ++ [FE2.toE2 b]) o := by
  rw [← coe_tE, ← arr_getD_map, map_eqKernelAF, eqKernelAF_getD, List.map_append, List.map_singleton, if_pos]
  simp only [List.length_append, List.length_map, hρ, List.length_singleton]
  omega

/-- **The fast next claim decodes to `KH.pivotClaim`.** -/
theorem fPivotNext_dec (c : LClaim) (s : FE2) (point rz ρ : List FE2) (hrz : rz.length = 6) (hρ : ρ.length = 3)
    (v m0 m1 beta : FE2) :
    (fPivotNext c s point rz ρ v m0 m1 beta).dec =
      Lvm6.KH.pivotClaim c.dec.weights (FE2.toE2 s) (point.map FE2.toE2) (rz.map FE2.toE2) (ρ.map FE2.toE2)
        (FE2.toE2 v) (FE2.toE2 m0) (FE2.toE2 m1) (FE2.toE2 beta) := by
  have hz : z6 rz = rz := by rw [z6_eq (by omega), List.take_of_length_le (by omega)]
  simp only [fPivotNext, LClaim.dec, Lvm6.KH.pivotClaim, Lvm6.KH.pivotValue, WRep.dec, KClaim.mk.injEq,
    true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [toE2_add', toE2_mul', toE2_add', toE2_mul', toE2_add', kh_slotW ρ hρ 1 (by norm_num), kh_toE2_one]
  · rw [← coe_tE, map_instWeightsF]
  · refine congrArg linearTransposeF ?_
    rw [hz]
    unfold outerUGF Lvm6.KH.pivotW
    rw [show keccakBits = 1600 from rfl]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < 1600 := List.mem_range.mp hj
    have hW : ∀ i < 25, (fun i => tE ((c.W.lanes rz).getD i 0)) i =
        Lvm6.KH.laneW c.W.dec (rz.map tE) i := fun i hi => by
      show tE _ = _
      rw [coe_tE]; exact toE2_lanes c.W rz hrz hi
    have h0 : ∀ o < 16, (fun o => tE ((eqKernelAF (ρ ++ [0])).getD o 0)) o = Lvm.E2V.eqAtF (ρ.map tE ++ [0]) o :=
      fun o ho => by
        show tE _ = _
        rw [coe_tE, kh_slotW ρ hρ 0 ho, kh_toE2_zero]
    have h1 : ∀ o < 16, (fun o => tE ((eqKernelAF (ρ ++ [1])).getD o 0)) o = Lvm.E2V.eqAtF (ρ.map tE ++ [1]) o :=
      fun o ho => by
        show tE _ = _
        rw [coe_tE, kh_slotW ρ hρ 1 ho, kh_toE2_one]
    simp only [← coe_tE]
    rw [arr_getD_map, arr_getD_map, kh_range_getD' _ (by omega), map_pivotCoefE, ← arr_getD_map tE (eqKernelAF rz),
      map_eqKernelAF, eqKernelAF_getD, if_pos (by rw [List.length_map, hrz]; omega), pivotCoef_eqE,
      map_sumF, map_instWeightsF]
    exact congrArg (HMul.hMul _) (pivotCoefE_congr _ hW h0 h1 _ _ _ (by omega))

/-- **The fast pivot** (`KH.pivotH`). -/
def fPivotH (c : LClaim) (s : FE2) (point rz ρ : List FE2) (v : FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m => VF.bind (fE2Sample gC2) fun beta =>
    VF.pure (fPivotNext c s point rz ρ v (m.getD 0 0) (m.getD 1 0) beta)

theorem tw_pivotH (c : LClaim) (s : FE2) (point rz ρ : List FE2) (v : FE2) (hrz : rz.length = 6)
    (hρ : ρ.length = 3) :
    TwinF LClaim.dec (Lvm6.KH.pivotH c.dec (FE2.toE2 s) (point.map FE2.toE2) (rz.map FE2.toE2)
      (ρ.map FE2.toE2) (FE2.toE2 v)) (fPivotH c s point rz ρ v) := by
  unfold Lvm6.KH.pivotH fPivotH
  refine tw_bind (tw_e2Reads 2) fun m => ?_
  refine tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_
  rw [fPivotNext_dec c s point rz ρ hrz hρ, toE2_getD, toE2_getD]

/-- **The fast H(0) layer** (`KH.layerHSh Shape.tape κ step`). -/
def fLayerH (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG Shape.tape κ step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 6 none)) fun lz =>
  VF.bind (fSumcheck gC3 lz.2 3 (List.replicate 3 none)) fun ls =>
  fPivotH c s vp.2 lz.1 ls.1 ls.2

theorem tw_layerH (κ step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.KH.layerHSh Shape.tape κ step c.dec) (fLayerH κ step c) := by
  unfold Lvm6.KH.layerHSh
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
    refine twP_bind (tw_sumcheckPlainL gC3 4 6 vp.1) fun lz hlz => ?_
    refine twP_bind (tw_sumcheckPlainL gC3 3 3 lz.2) fun ls hls => ?_
    exact tw_pivotH c s vp.2 lz.1 ls.1 ls.2 hlz hls

end Lvm6.V
