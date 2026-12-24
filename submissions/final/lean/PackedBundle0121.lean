import PackedBundle0063Part1
import PackedBundle0113

section ScopeLvmQEqKeccakAlg3



-- ===== merged from `LvmQEqKeccakAlg` (GOLF module merge: `LvmQEqKeccakAlg.lean` is now a stub importing `LvmQEqKeccakAlg3`) =====
section

/-!
# QA1: `F`'s materialised Keccak weights = the circuit's structured forms (`Lvm.FE` algebra)

Pure algebra on `Lvm.FE` (no reader, no builder). `F` = `LvmDecideKeccak` (leanVM's verifier on the
fast field types); the structured forms are `LvmQKeccakSpec`'s.

* `lt_getD`: `keccakLinearTranspose` in closed form, `θᵀ` of the weights moved back through `ρπ`
  (adapted from WP-2's `LvmKeccakLinear`, which proves it over `LeanVM.Parameters.E` for the
  ported verifier; here for `F`'s copy over `Lvm.FE`).
* **`lane_dot`**: `Σ_z u(z)·Lᵀ(prodW A B)(64ℓ + z) = laneForm B (rotSum u A) ℓ`; **`weighted_kForm`**:
  `F`'s final-check weight on `Lᵀ(prodW A B)` is `kForm`.
* `eqAt_prod` (product formula of `eqKernel`), `eqAt_split`, **`shift_LH`**: the rotated `eq` sum
  through the guest's two 8-entry tables.
* **`iota_flips`**: `F`'s iota sum on `Lᵀ(prodW A B)` for every round constant is
  `Σ_{i<7} rcBit·flipForm` (round constants use bits `2^i − 1` only).
* First claim (`w1 = lanes ⊗ x^z`): **`weighted_first`** (`(Σ f·lanes)·indexMle b`), **`iota_first`**.
* `keccakOpen`'s fold: `slotWeights_getD`, `foldAll_eq` (adapted from WP-2's
  `LvmKeccakSlotWeights`), **`open_committed`**, **`open_input`**.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Finset

/-! ## Sums and lists (adapted from rf-lvm-QA1 LvmKeccakLinear.lean, WP-2) -/

theorem listSum_range (f : ℕ → FE) (n : ℕ) :
    ((List.range n).map f).sum = ∑ y ∈ range n, f y := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, range_zero, sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem sumE_range (f : ℕ → FE) (n : ℕ) : sumE ((List.range n).map f) = ∑ y ∈ range n, f y := by
  rw [sumE_eq_sum, listSum_range]

theorem sum_range_mul' (a b : ℕ) (F : ℕ → FE) :
    ∑ p ∈ range (a * b), F p = ∑ i ∈ range a, ∑ k ∈ range b, F (b * i + k) := by
  induction a with
  | zero => simp only [zero_mul, range_zero, sum_empty]
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.mul_comm a b]

theorem array_getD_toArray' (l : List FE) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

theorem setIfInBounds_getD' (a : Array FE) (i p : ℕ) (x : FE) :
    (a.setIfInBounds i x).getD p 0 = if i = p ∧ i < a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all only [Option.getD_some, and_self, not_true_eq_false, not_lt,
      Option.getD_none, true_and, getElem?_neg, false_and, not_false_eq_true]
  omega

/-- A row of a grid flattened by rows. -/
theorem flatMap_getD' (F : ℕ → ℕ → FE) (m : ℕ) :
    ∀ (n x z : ℕ), x < n → z < m →
      ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).getD (m * x + z) 0 = F x z
  | 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, z, hx, hz => by
    have hlen : ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length = n * m := by
      simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
          List.sum_replicate, smul_eq_mul]
    rw [List.range_succ, List.flatMap_append]
    by_cases hxn : x < n
    · rw [List.getD_append _ _ _ _ (by
        rw [hlen]
        refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) ?_
        rw [← Nat.mul_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_right m hxn)]
      exact flatMap_getD' F m n x z hxn hz
    · have : x = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hx) (Nat.not_lt.mp hxn)
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen, Nat.mul_comm]; exact Nat.le_add_right _ _),
        hlen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_comm,
          add_tsub_cancel_left, List.getD_eq_getElem?_getD, List.length_map, List.length_range, hz,
          getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]

theorem flatMap_length' (F : ℕ → ℕ → FE) (m n : ℕ) :
    ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length = n * m := by
  simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
      List.sum_replicate, smul_eq_mul]

/-! ## `keccakLinearTranspose` in closed form (adapted from WP-2's `LvmKeccakLinear`) -/

/-- A θ column sum: `Σ_y v(x + 5y, z)`. -/
def colLE (v : ℕ → FE) (x z : ℕ) : FE := ∑ y ∈ range 5, v (64 * (x + 5 * y) + z)

/-- The transpose of θ: `g` plus the columns `x + 1` at `z` and `x − 1` at `z + 1`. -/
def thetaTE (g : ℕ → FE) (p : ℕ) : FE :=
  g p + colLE g ((p / 64 % 5 + 1) % 5) (p % 64) + colLE g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64)

/-- Where `ρπ` takes position `p` from: lane `π(ℓ)`, slice `z + ρ_ℓ`. -/
def rhoPiDstE (p : ℕ) : ℕ := 64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64

/-- θ's input weights after ρπ. -/
def gOfE (w : List FE) (p : ℕ) : FE := w.getD (rhoPiDstE p) 0

theorem inner_loopE (W : ℕ → FE) (lane : ℕ) (g : Array FE) :
    ∀ Z, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).size =
        g.size ∧
      ∀ p, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).getD p 0 =
        if 64 * lane ≤ p ∧ p < 64 * lane + Z ∧ p < g.size then W (p - 64 * lane)
        else g.getD p 0
  | 0 => ⟨rfl, fun p ↦ by simp only [List.range_zero, List.foldl_nil, Array.getD_eq_getD_getElem?,
      add_zero, right_eq_ite_iff, and_imp]; omega⟩
  | Z + 1 => by
    obtain ⟨hs, hg⟩ := inner_loopE W lane g Z
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp only [Array.size_setIfInBounds, hs], fun p ↦ ?_⟩
    rw [setIfInBounds_getD', hg p, hs]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; (clear hg hs; omega))

theorem outer_loopE (w : List FE) :
    ∀ L, L ≤ 25 →
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).size = 1600 ∧
      ∀ p, ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).getD p 0 = if p < 64 * L then gOfE w p else 0
  | 0, _ => ⟨by simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, keccakBits, List.range_zero, List.foldl_nil,
      Array.size_replicate], fun p ↦ by
      simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
          keccakBits, List.range_zero, List.foldl_nil, Array.getElem?_replicate, mul_zero,
          not_lt_zero, ↓reduceIte]
      split_ifs <;> rfl⟩
  | L + 1, hL => by
    obtain ⟨hs, hg⟩ := outer_loopE w L (by omega)
    rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs', hg'⟩ := inner_loopE
      (fun z ↦ w.toArray.getD (64 * keccakPi L + (z + keccakRho.getD L 0) % 64) 0) L
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)) 64
    refine ⟨hs'.trans hs, fun p ↦ ?_⟩
    rw [hg' p, hg p, hs]
    by_cases h1 : 64 * L ≤ p ∧ p < 64 * L + 64 ∧ p < 1600
    · rw [ite_eq_left h1, ite_eq_left (by (clear * - h1; omega)), array_getD_toArray', gOfE, rhoPiDstE]
      have e1 : p / 64 = L := by (clear * - h1; omega)
      have e2 : p % 64 = p - 64 * L := by (clear * - h1 e1; omega)
      rw [e1, e2]
    · rw [ite_eq_right h1]
      by_cases h2 : p < 64 * L
      · rw [ite_eq_left h2, ite_eq_left (by (clear * - h2; omega))]
      · rw [ite_eq_right h2, ite_eq_right (by (clear * - hL h1 h2; omega))]

theorem columns_getDE (A : Array FE) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
        sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
      (64 * x + z) 0 = colLE (fun p ↦ A.getD p 0) x z := by
  rw [array_getD_toArray', flatMap_getD' (fun x z ↦
    sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) 64 5 x z hx hz]
  rw [sumE_range]
  rfl

theorem transposeList_getDE (A : Array FE) (g : ℕ → FE) (hA : ∀ p < 1600, A.getD p 0 = g p)
    {p : ℕ} (hp : p < 1600) :
    ((List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
      A.getD (64 * lane + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 1) % 5) + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0).getD p 0 = thetaTE g p := by
  have hp' : p = 64 * (p / 64) + p % 64 := by (clear * -; omega)
  conv_lhs => rw [hp']
  rw [flatMap_getD' _ 64 25 (p / 64) (p % 64) (by (clear * - hp; omega)) (Nat.mod_lt _ (by decide))]
  rw [columns_getDE _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide)),
    columns_getDE _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide)), ← hp', hA p hp]
  have hcol : ∀ x z, x < 5 → z < 64 → colLE (fun p ↦ A.getD p 0) x z = colLE g x z := by
    intro x z hx hz
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_range] at hy
    exact hA _ (by (clear * - hx hz hy; omega))
  rw [hcol _ _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide)), hcol _ _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide))]
  rfl

/-- **`keccakLinearTranspose` in closed form** (`F`'s copy over `Lvm.FE`). -/
theorem lt_getD (w : List FE) {p : ℕ} (hp : p < 1600) :
    (keccakLinearTranspose w).getD p 0 = thetaTE (gOfE w) p := by
  obtain ⟨-, hg⟩ := outer_loopE w 25 le_rfl
  exact transposeList_getDE _ (gOfE w) (fun q hq ↦ by rw [hg, ite_eq_left (by omega)]) hp

theorem lt_length (w : List FE) : (keccakLinearTranspose w).length = 1600 := by
  unfold keccakLinearTranspose
  simp only []
  rw [flatMap_length']

end Lvm.Q1
end
-- ===== end of `LvmQEqKeccakAlg` =====

-- ===== merged from `LvmQEqKeccakAlg2` (GOLF module merge: `LvmQEqKeccakAlg2.lean` is now a stub importing `LvmQEqKeccakAlg3`) =====
section

/-!
# QA1: Keccak weight algebra, part 2 (lanes, the final-check weight, shifts, iota, first claim, openings)

See `LvmQEqKeccakAlg` for the overview.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Finset

/-! ## Product weights through the transpose: `lane_dot`, `weighted_kForm` -/

theorem keccakPi_lt {i : ℕ} (hi : i < 25) : keccakPi i < 25 := by
  unfold keccakPi; omega

theorem prodW_getD (A : ℕ → FE) (B : List FE) {j : ℕ} (hj : j < 1600) :
    (prodW A B).getD j 0 = A (j % 64) * B.getD (j / 64) 0 := by
  simp only [prodW, List.getD_eq_getElem?_getD, keccakBits, List.length_map, List.length_range, hj,
      getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]

theorem gOf_prodW (A : ℕ → FE) (B : List FE) {p : ℕ} (hp : p < 1600) :
    gOfE (prodW A B) p = A ((p % 64 + rho (p / 64)) % 64) * B.getD (keccakPi (p / 64)) 0 := by
  have hpi := keccakPi_lt (i := p / 64) (by omega)
  rw [gOfE, prodW_getD A B (by unfold rhoPiDstE; (clear * - hpi; omega)), rhoPiDstE]
  have e1 : (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) % 64 =
      (p % 64 + keccakRho.getD (p / 64) 0) % 64 := by (clear * -; omega)
  have e2 : (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) / 64 =
      keccakPi (p / 64) := by (clear * - e1; omega)
  rw [e1, e2]
  rfl

/-- A column's dot with `u` at a slice offset `c`. -/
theorem col_dot (A u : ℕ → FE) (B : List FE) {x : ℕ} (hx : x < 5) (c : ℕ) :
    ∑ z ∈ range 64, u z * colLE (gOfE (prodW A B)) x ((z + c) % 64) =
      ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + c) % 64 + rho (x + 5 * y)) % 64) := by
  simp only [colLE, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_range] at hy hz
  rw [gOf_prodW A B (by (clear * - hx hy; omega))]
  have e1 : (64 * (x + 5 * y) + (z + c) % 64) % 64 = (z + c) % 64 := by (clear * -; omega)
  have e2 : (64 * (x + 5 * y) + (z + c) % 64) / 64 = x + 5 * y := by (clear * - e1; omega)
  rw [e1, e2]
  ring

/-- **A lane of the transposed product weights against a slice vector `u`.** -/
theorem lane_dot (A u : ℕ → FE) (B : List FE) {l : ℕ} (hl : l < 25) :
    sumE ((List.range 64).map fun z => u z * (keccakLinearTranspose (prodW A B)).getD (64 * l + z) 0) =
      laneForm B (rotSum u A) l := by
  rw [sumE_range]
  have hz : ∀ z ∈ range 64, u z * (keccakLinearTranspose (prodW A B)).getD (64 * l + z) 0 =
      u z * gOfE (prodW A B) (64 * l + z) +
        u z * colLE (gOfE (prodW A B)) ((l % 5 + 1) % 5) ((z + 0) % 64) +
        u z * colLE (gOfE (prodW A B)) ((l % 5 + 4) % 5) ((z + 1) % 64) := by
    intro z hz
    simp only [Finset.mem_range] at hz
    rw [lt_getD _ (by omega), thetaTE]
    have e1 : (64 * l + z) / 64 % 5 = l % 5 := by (clear * - hz; omega)
    have e2 : (64 * l + z) % 64 = z := by (clear * - hz e1; omega)
    have e3 : (z + 0) % 64 = z := by (clear * - e1 e2; omega)
    rw [e1, e2, e3, mul_add, mul_add]
  rw [Finset.sum_congr rfl hz, Finset.sum_add_distrib, Finset.sum_add_distrib,
    col_dot A u B (by (clear * -; omega)), col_dot A u B (by (clear * -; omega))]
  have h1 : ∑ z ∈ range 64, u z * gOfE (prodW A B) (64 * l + z) =
      B.getD (keccakPi l) 0 * rotSum u A (rho l) := by
    rw [rotSum, sumE_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_range] at hz
    rw [gOf_prodW A B (by omega)]
    have e1 : (64 * l + z) % 64 = z := by (clear * - hz; omega)
    have e2 : (64 * l + z) / 64 = l := by (clear * - e1; omega)
    rw [e1, e2]
    ring
  have h2 : ∀ x, ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + 0) % 64 + rho (x + 5 * y)) % 64) =
      sumE ((List.range 5).map fun y => B.getD (keccakPi (x + 5 * y)) 0 * rotSum u A (rho (x + 5 * y))) := by
    intro x
    rw [sumE_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSum, sumE_range]
    simp only [Nat.add_zero, Nat.mod_add_mod]
  have h3 : ∀ x, ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + 1) % 64 + rho (x + 5 * y)) % 64) =
      sumE ((List.range 5).map fun y =>
        B.getD (keccakPi (x + 5 * y)) 0 * rotSum u A ((rho (x + 5 * y) + 1) % 64)) := by
    intro x
    rw [sumE_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSum, sumE_range]
    rw [Finset.sum_congr rfl (fun z _ => by
      rw [show ((z + 1) % 64 + rho (x + 5 * y)) % 64 = (z + (rho (x + 5 * y) + 1) % 64) % 64 by (clear * -; omega)])]
  rw [h1, h2, h3]
  rfl

/-- Regroup `25` lanes by column. -/
theorem regroup25 (f : List FE) (G : ℕ → FE) :
    ∑ l ∈ range 25, f.getD l 0 * G (l % 5) = ∑ x ∈ range 5, (∑ y ∈ range 5, f.getD (x + 5 * y) 0) * G x := by
  rw [show (25 : ℕ) = 5 * 5 from rfl, sum_range_mul', Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Finset.mem_range] at hx
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (5 * y + x) % 5 = x by omega, Nat.add_comm (5 * y) x]

/-- The column part of a lane's form (a function of `x = ℓ mod 5`). -/
def colForm (B : List FE) (R : ℕ → FE) (x : ℕ) : FE :=
  sumE ((List.range 5).map fun y => B.getD (keccakPi ((x + 1) % 5 + 5 * y)) 0 *
      R (rho ((x + 1) % 5 + 5 * y))) +
    sumE ((List.range 5).map fun y => B.getD (keccakPi ((x + 4) % 5 + 5 * y)) 0 *
      R ((rho ((x + 4) % 5 + 5 * y) + 1) % 64))

theorem laneForm_split (B : List FE) (R : ℕ → FE) (l : ℕ) :
    laneForm B R l = B.getD (keccakPi l) 0 * R (rho l) + colForm B R (l % 5) := by
  simp only [laneForm, colForm, add_assoc]

/-- **`F`'s final-check weight on transposed product weights is `kForm`.** -/
theorem weighted_kForm (A : ℕ → FE) (B f e : List FE) :
    weightedF f e (keccakLinearTranspose (prodW A B)) = kForm B (rotSum (fun z => e.getD z 0) A) f := by
  unfold weightedF
  rw [sumE_range, Finset.sum_congr rfl (fun l hl => by
    rw [lane_dot A (fun z => e.getD z 0) B (Finset.mem_range.mp hl), laneForm_split, mul_add]),
    Finset.sum_add_distrib, regroup25]
  simp only [kForm, sumE_range, colForm]
/-! ## `eqKernel` entries: the product formula, the split, the rotated sum -/

theorem eqKernel_snoc (p : List FE) (r : FE) :
    eqKernel (p ++ [r]) = (eqKernel p).map (· * (1 + r)) ++ (eqKernel p).map (· * r) := by
  simp only [eqKernel, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem eqKernel_length : ∀ (p : List FE), (eqKernel p).length = 2 ^ p.length := by
  intro p
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    rw [eqKernel_snoc, List.length_append, List.length_map, List.length_map, ih, List.length_append,
      List.length_singleton, pow_succ]; ring

theorem getD_map_mul (l : List FE) (c : FE) (z : ℕ) : (l.map (· * c)).getD z 0 = l.getD z 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[z]? <;> simp only [Option.map_none, Option.getD_none, zero_mul, Option.map_some,
      Option.getD_some]

/-- The product formula's factors. -/
def eqProd (p : List FE) (z : ℕ) : FE :=
  ∏ t ∈ range p.length, (if z.testBit t then p.getD t 0 else 1 + p.getD t 0)

/-- **`eq(p, z) = Π_t (bit t of z ? p_t : 1 + p_t)`** below `2^|p|`. -/
theorem eqAt_prod : ∀ (p : List FE) {z : ℕ}, z < 2 ^ p.length → eqAt p z = eqProd p z := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro z hz; simp only [List.length_nil, pow_zero,
      Order.lt_one_iff] at hz; subst hz; simp only [eqAt, eqKernel, List.foldl_nil,
      List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add, Order.lt_one_iff,
      getElem?_pos, List.getElem_cons_zero, Option.getD_some, eqProd, range_zero, Nat.zero_testBit,
      Bool.false_eq_true, ↓reduceIte, not_lt_zero, not_false_eq_true, getElem?_neg,
      Option.getD_none, add_zero, prod_const_one]
  | append_singleton p r ih =>
    intro z hz
    have hl := eqKernel_length p
    rw [List.length_append, List.length_singleton, pow_succ] at hz
    have hget : ∀ t < p.length, (p ++ [r]).getD t 0 = p.getD t 0 := by
      intro t ht; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]
    have hlast : (p ++ [r]).getD p.length 0 = r := by simp only [List.getD_eq_getElem?_getD,
        List.length_append, List.length_cons, List.length_nil, zero_add, lt_add_iff_pos_right,
        Order.lt_one_iff, getElem?_pos, Std.le_refl, List.getElem_append_right, tsub_self,
        List.getElem_cons_zero, Option.getD_some]
    unfold eqProd
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, hlast]
    rw [Finset.prod_congr rfl (fun t ht => by rw [hget t (Finset.mem_range.mp ht)])]
    unfold eqAt
    rw [eqKernel_snoc]
    by_cases hz' : z < 2 ^ p.length
    · rw [List.getD_append _ _ _ _ (by simp only [List.length_map, hl, hz']), getD_map_mul]
      have := ih hz'
      unfold eqAt eqProd at this
      rw [this, Nat.testBit_lt_two_pow hz']
      simp only [List.getD_eq_getElem?_getD, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨z', rfl⟩ : ∃ z', z = 2 ^ p.length + z' := ⟨z - 2 ^ p.length, by (clear * - hl hz'; omega)⟩
      have hz'' : z' < 2 ^ p.length := by (clear * - hz; omega)
      rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map, hl,
          le_add_iff_nonneg_right, zero_le]), List.length_map, hl,
        show 2 ^ p.length + z' - 2 ^ p.length = z' by (clear * -; omega), getD_map_mul]
      have := ih hz''
      unfold eqAt eqProd at this
      rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz'']
      simp only [Bool.not_false, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)]

/-- **`eq` of a 6-point splits** into its low and high three coordinates. -/
theorem eqAt_split {a : List FE} (ha : a.length = 6) {z : ℕ} (hz : z < 64) :
    eqAt a z = eqAt (a.take 3) (z % 8) * eqAt (a.drop 3) (z / 8) := by
  rw [eqAt_prod a (by rw [ha]; omega), eqAt_prod _ (by simp only [List.length_take, ha,
      Nat.reduceLeDiff, inf_of_le_left, Nat.reducePow]; (clear * -; omega)),
    eqAt_prod _ (by simp only [List.length_drop, ha, Nat.reduceSub,
        Nat.reducePow]; (clear * - hz; omega))]
  unfold eqProd
  rw [ha, show (6 : ℕ) = 3 + 3 from rfl, Finset.prod_range_add]
  simp only [List.length_take, List.length_drop, ha, show min 3 6 = 3 from rfl,
    show 6 - 3 = 3 from rfl]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hb : (z % 8).testBit t = z.testBit t := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp only [ht', decide_true,
          Bool.true_and]
    have hg : (a.take 3).getD t 0 = a.getD t 0 := by
      simp only [List.getD_eq_getElem?_getD, ht', List.getElem?_take_of_lt]
    rw [hb, hg]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hb : (z / 8).testBit t = z.testBit (3 + t) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    have hg : (a.drop 3).getD t 0 = a.getD (3 + t) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hb, hg]

/-- **The rotated `eq` sum through the guest's tables** (`keccak_shifts_eq`). -/
theorem shift_LH {a b : List FE} (ha : a.length = 6) (hb : b.length = 6) {r : ℕ} (hr : r < 64) :
    rotSum (eqAt b) (eqAt a) r = shiftLH a b r := by
  have hterm : ∀ zh < 8, ∀ zl < 8, eqAt b (8 * zh + zl) * eqAt a ((8 * zh + zl + r) % 64) =
      (eqAt (b.take 3) zl * eqAt (a.take 3) ((zl + r % 8) % 8)) *
        (eqAt (b.drop 3) zh * eqAt (a.drop 3) ((zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8)) := by
    intro zh hzh zl hzl
    rw [eqAt_split hb (by (clear * - hzh hzl; omega)), eqAt_split ha (by (clear * -; omega))]
    have e1 : (8 * zh + zl) % 8 = zl := by (clear * - hzl; omega)
    have e2 : (8 * zh + zl) / 8 = zh := by (clear * - e1; omega)
    have e3 : (8 * zh + zl + r) % 64 % 8 = (zl + r % 8) % 8 := by (clear * - e1; omega)
    have e4 : (8 * zh + zl + r) % 64 / 8 = (zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8 := by (clear * - e1 e3; omega)
    rw [e1, e2, e3, e4]
    ring
  unfold rotSum
  rw [sumE_range, show (64 : ℕ) = 8 * 8 from rfl, sum_range_mul',
    Finset.sum_congr rfl (fun zh hzh => Finset.sum_congr rfl (fun zl hzl =>
      hterm zh (Finset.mem_range.mp hzh) zl (Finset.mem_range.mp hzl))), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  unfold shiftLH lowTab highTab
  simp only [sumE_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun zl hzl => ?_
  have hzl' := Finset.mem_range.mp hzl
  rcases (show (zl + r % 8) / 8 = 0 ∨ (zl + r % 8) / 8 = 1 by (clear * - hzl'; omega)) with hc | hc
  · rw [hc, if_pos rfl, if_neg (by decide), zero_mul, Nat.add_zero, add_zero,
      Nat.mod_eq_of_lt (show r / 8 < 8 by (clear * - hr; omega))]
  · rw [hc, if_neg (by decide), if_pos rfl, zero_mul, zero_add]

/-! ## The iota term -/

/-- Round constants use the bits `2^i − 1` only. (Decided as "each constant is a submask of
`Σ_i 2^(2^i − 1)`" plus the 64 bits of that mask, not over the 24 · 64 pairs: 0.6 s → 0.03 s.) -/
theorem rc_bits : ∀ rc ∈ keccakRC, ∀ z < 64, rc.toNat.testBit z = true →
    z ∈ (List.range 7).map iotaPos := by
  have hA : ∀ z < 64, (9223372039002292363 : Nat).testBit z = true → z ∈ (List.range 7).map iotaPos := by
    decide
  have hall : (keccakRC.all fun rc => rc.toNat &&& 9223372039002292363 == rc.toNat) = true := by decide
  intro rc hrc z hz ht
  have h1 := List.all_eq_true.mp hall rc hrc
  rw [beq_iff_eq] at h1
  apply hA z hz
  rw [← h1, Nat.testBit_land] at ht
  exact ((Bool.and_eq_true _ _).mp ht).2

theorem iotaPos_lt {i : ℕ} (hi : i < 7) : iotaPos i < 64 := by
  unfold iotaPos
  interval_cases i <;> decide

theorem sumE_filterMap (P : ℕ → Bool) (g : ℕ → FE) (n : ℕ) :
    sumE ((List.range n).filterMap fun z => if P z then some (g z) else none) =
      ∑ z ∈ range n, if P z then g z else 0 := by
  rw [sumE_eq_sum]
  induction n with
  | zero => simp only [List.range_zero, List.filterMap_nil, List.sum_nil, range_zero, sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : P n <;> simp only [h, ↓reduceIte, Option.some.injEq, List.filterMap_cons_some,
        List.filterMap_nil, List.sum_cons, List.sum_nil, add_zero, Bool.false_eq_true,
        List.filterMap_cons_none]

/-- **`F`'s iota sum for a round constant** reads the weights at `2^i − 1` only. -/
theorem iotaF_reduce {rc : UInt64} (hrc : rc ∈ keccakRC) (W : List FE) :
    iotaF rc W = sumE ((List.range 7).map fun i => rcBit rc i * W.getD (iotaPos i) 0) := by
  unfold iotaF
  rw [sumE_filterMap (fun z => rc.toNat.testBit z) (fun z => W.getD z 0), sumE_range]
  have hsub : (range 7).image iotaPos ⊆ range 64 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (iotaPos_lt (Finset.mem_range.mp hi))
  rw [← Finset.sum_subset hsub (fun z hz hz' => by
    have hz64 := Finset.mem_range.mp hz
    by_cases hb : rc.toNat.testBit z = true
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (rc_bits rc hrc z hz64 hb)
      exact hz' (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), rfl⟩)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte])]
  rw [Finset.sum_image (fun i hi j hj hij => by
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    unfold iotaPos at hij
    interval_cases i <;> interval_cases j <;> simp_all only [coe_range, Set.mem_Iio, Nat.ofNat_pos,
        pow_zero, tsub_self, Nat.one_lt_ofNat, pow_one, Nat.add_one_sub_one, zero_ne_one,
        Nat.reduceLT, Nat.reducePow, OfNat.zero_ne_ofNat, Nat.lt_add_one, one_ne_zero,
        OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff])]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rcBit
  by_cases hb : rc.toNat.testBit (iotaPos i) = true <;> simp only [hb, ↓reduceIte,
      List.getD_eq_getElem?_getD, one_mul, Bool.false_eq_true, zero_mul]

/-- The weight at slice `2^i − 1` of lane `0` of the transposed product weights is `flipForm`. -/
theorem lt_flip (A : ℕ → FE) (B : List FE) {i : ℕ} (hi : i < 7) :
    (keccakLinearTranspose (prodW A B)).getD (iotaPos i) 0 = flipForm B A i := by
  have h := lane_dot A (fun z => if z = iotaPos i then 1 else 0) B (l := 0) (by decide)
  rw [sumE_range] at h
  simp only [Nat.mul_zero, Nat.zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, iotaPos_lt hi, if_true] at h
  rw [h]
  unfold flipForm
  congr 1
  funext s
  unfold rotSum
  rw [sumE_range]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, iotaPos_lt hi,
      if_true]

/-- **The iota term on transposed product weights**, for every round constant. -/
theorem iota_flips {rc : UInt64} (hrc : rc ∈ keccakRC) (A : ℕ → FE) (B : List FE) :
    iotaF rc (keccakLinearTranspose (prodW A B)) =
      sumE ((List.range 7).map fun i => rcBit rc i * flipForm B A i) := by
  rw [iotaF_reduce hrc, List.map_congr_left (fun i hi => by rw [lt_flip A B (List.mem_range.mp hi)])]

end Lvm.Q1
end
-- ===== end of `LvmQEqKeccakAlg2` =====

/-!
# QA1: Keccak weight algebra, part 3 (the first claim, `keccakOpen`'s fold)

See `LvmQEqKeccakAlg` for the overview.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Finset

/-! ## The first claim: weights `lanes ⊗ x^z` -/

/-- `F`'s first-claim weights (`keccakFirstClaim`): lane `ℓ`'s weight times the word `x^z`. -/
def firstW (lanes : List FE) : List FE :=
  (List.range keccakBits).map fun j => lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))

theorem toUInt64_two_pow : ∀ z < 64, (2 ^ z : ℕ).toUInt64 = (1 : UInt64) <<< z.toUInt64 := by
  decide

/-- `x^z` as `F` writes it (`eOfNat (2^z)`), `z < 64`. -/
theorem eOfNat_two_pow {z : ℕ} (hz : z < 64) : eOfNat (2 ^ z) = FE.ofK (FK.x ^ z) := by
  unfold eOfNat
  rw [show z = ((⟨z, hz⟩ : Fin 64) : ℕ) from rfl, FK.x_pow_word ⟨z, hz⟩, toUInt64_two_pow z hz]

theorem ofK_pow (a : FK) (n : ℕ) : FE.ofK (a ^ n) = FE.ofK a ^ n := map_pow FE.ofKRingHom a n

theorem firstW_getD (lanes : List FE) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    (firstW lanes).getD (64 * l + z) 0 = lanes.getD l 0 * gen ^ z := by
  have h : 64 * l + z < 1600 := by omega
  simp only [firstW, keccakBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range h, Option.map_some, Option.getD_some]
  rw [show (64 * l + z) / 64 = l by (clear * - hz; omega), show (64 * l + z) % 64 = z by (clear * - hz; omega), eOfNat_two_pow hz,
    ofK_pow]
  rfl

/-- `Σ_{z<2^n} eq(β, z)·g^z = Π_t ((1 + β_t) + β_t·g^(2^t))` (product formula). -/
theorem sum_eqProd_pow (β : ℕ → FE) (g : FE) : ∀ n : ℕ,
    ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z =
      ∏ t ∈ range n, ((1 + β t) + β t * g ^ (2 ^ t))
  | 0 => by simp only [pow_zero, range_one, range_zero, prod_empty, one_mul, sum_singleton]
  | n + 1 => by
    have h1 : ∑ z ∈ range (2 ^ n), (∏ t ∈ range (n + 1), (if z.testBit t then β t else 1 + β t)) * g ^ z =
        ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z * (1 + β n) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hz']
      simp only [Bool.false_eq_true, ite_false]
      ring
    have h2 : ∑ z ∈ range (2 ^ n),
        (∏ t ∈ range (n + 1), (if (2 ^ n + z).testBit t then β t else 1 + β t)) * g ^ (2 ^ n + z) =
        ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z *
          (β n * g ^ (2 ^ n)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz', pow_add]
      simp only [Bool.not_false, ite_true]
      rw [Finset.prod_congr rfl (fun t ht => by rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)])]
      ring
    rw [pow_succ, show 2 ^ n * 2 = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add, h1, h2,
      Finset.prod_range_succ, ← sum_eqProd_pow β g n, ← Finset.sum_mul, ← Finset.sum_mul, ← mul_add]

theorem indexMleFrom_eq : ∀ (rs : List FE) (gp acc : FE),
    indexMleFrom gp rs acc = acc * ∏ i ∈ range rs.length, (1 + rs.getD i 0 * (1 + gp ^ (2 ^ i)))
  | [], gp, acc => by simp only [indexMleFrom, List.length_nil, range_zero,
      List.getD_eq_getElem?_getD, not_lt_zero, not_false_eq_true, getElem?_neg, Option.getD_none,
      zero_mul, add_zero, prod_const_one, mul_one]
  | r :: rs, gp, acc => by
    rw [indexMleFrom, indexMleFrom_eq rs, List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one]
    rw [Finset.prod_congr rfl (fun i _ => by rw [← pow_mul, ← pow_succ']), mul_assoc,
      mul_comm (∏ i ∈ range rs.length, _)]

/-- `Σ_z eq(b, z)·x^z = indexMle b` for a six-point. -/
theorem sum_eq_gen_pow {b : List FE} (hb : b.length = 6) :
    ∑ z ∈ range 64, eqAt b z * gen ^ z = indexMle b := by
  rw [Finset.sum_congr rfl (fun z hz => by
    rw [eqAt_prod b (by rw [hb]; exact Finset.mem_range.mp hz)])]
  unfold eqProd indexMle
  rw [hb, show (64 : ℕ) = 2 ^ 6 from rfl, sum_eqProd_pow (fun t => b.getD t 0) gen 6, indexMleFrom_eq, hb,
    one_mul]
  refine Finset.prod_congr rfl fun t _ => by ring

/-- **The first claim's final-check weight**: `(Σ_ℓ f(ℓ)·lanes(ℓ))·indexMle b`. -/
theorem weighted_first (f lanes b : List FE) (hb : b.length = 6) :
    weightedF f (eqKernel b) (firstW lanes) =
      sumE ((List.range 25).map fun l => f.getD l 0 * lanes.getD l 0) * indexMle b := by
  unfold weightedF
  rw [sumE_range, sumE_range, Finset.sum_mul, ← sum_eq_gen_pow hb]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [sumE_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [firstW_getD lanes (Finset.mem_range.mp hl) (Finset.mem_range.mp hz)]
  unfold eqAt
  ring

/-- **The first claim's iota term**, per bit: `Σ_i rcBit_i · lanes(0)·x^(2^i−1)`. -/
theorem iota_first {rc : UInt64} (hrc : rc ∈ keccakRC) (lanes : List FE) :
    iotaF rc (firstW lanes) =
      sumE ((List.range 7).map fun i => rcBit rc i * (lanes.getD 0 0 * FE.ofK (FK.x ^ iotaPos i))) := by
  rw [iotaF_reduce hrc]
  refine congrArg sumE (List.map_congr_left (fun i hi => ?_))
  have h := firstW_getD lanes (l := 0) (by decide) (iotaPos_lt (List.mem_range.mp hi))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h, show gen = FE.ofK FK.x from rfl, ← ofK_pow]

end Lvm.Q1

end ScopeLvmQEqKeccakAlg3

section ScopeLvmQEqKeccakRead



/-!
# QA1: `F`'s Keccak GKR verifier read from the stream (pure forms of the reader programs)

`F`'s Keccak GKR (`LvmDecideKeccak`: `keccakPackRounds`, `verifyKeccakLayer`, `keccakLayers`,
`keccakOpen`, `verifyKeccak`) reads the stream through the cursor; every read sits at the position
`p = ent + msg` plus a constant. Here each program is a pure function of the view `v` (`feAt Σ`)
and `p` (`packSpec`, `layerSpec`, …), and `*_run` says the reader program is that function, its
state moved to the end position with `ok` conjoined with the program's checks. The layer's
expressions are `F`'s, copied verbatim (so the run lemmas are definitional after the reads).
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm DM

theorem require_run (c : Bool) (sig : ByteArray) (s : RS) :
    require c sig s = ((), { s with ok := c && s.ok }) := rfl

/-! ## The pack rounds -/

/-- **`keccakPackRounds` on a view**: value, scale, challenges, end position. -/
def packSpec (v : Nat → FE) : List FE → FE → FE → Nat → FE × FE × List FE × Nat
  | [], value, scale, p => (value, scale, [], p)
  | r :: rs, value, scale, p =>
    let msg := roundPoly v p 3 value (some r)
    let ch := v (p + 88)
    let res := packSpec v rs ((1 + r + ch) * polyEval msg ch) (scale * (1 + r + ch)) (p + 120)
    (res.1, res.2.1, ch :: res.2.2.1, res.2.2.2)

theorem packRounds_cons (r : FE) (rs : List FE) (value scale : FE) :
    keccakPackRounds (r :: rs) value scale =
      (sumcheckRoundPoly 3 value (some r) >>= fun message => sampleE >>= fun challenge =>
        keccakPackRounds rs ((1 + r + challenge) * polyEval message challenge) (scale * (1 + r + challenge)) >>=
          fun res => pure (res.1, res.2.1, challenge :: res.2.2)) := rfl

theorem packRounds_run (sig : ByteArray) : ∀ (pt : List FE) (value scale : FE) (s : RS),
    keccakPackRounds pt value scale sig s =
      (((packSpec (feAt sig) pt value scale (s.ent + s.msg)).1,
        (packSpec (feAt sig) pt value scale (s.ent + s.msg)).2.1,
        (packSpec (feAt sig) pt value scale (s.ent + s.msg)).2.2.1),
        if pt = [] then s else ⟨(packSpec (feAt sig) pt value scale (s.ent + s.msg)).2.2.2, 0, s.ok⟩)
  | [], value, scale, s => rfl
  | r :: rs, value, scale, s => by
    rw [packRounds_cons, bind_run, roundPoly_run sig 3 (by omega), bind_run, sampleE_run, bind_run,
      packRounds_run sig rs, pure_run]
    have h1 : s.ent + 40 + (s.msg + 24 * (3 - 1)) = s.ent + s.msg + 88 := by omega
    have h2 : s.ent + 72 + (s.msg + 24 * (3 - 1)) + 0 = s.ent + s.msg + 120 := by omega
    simp only [h1, h2, packSpec]
    cases rs with
    | nil => simp only [packSpec, if_true, if_neg (List.cons_ne_nil r [])]; congr 2
    | cons r' rs' => simp

theorem scState_replicate (count : Nat) (s : RS) {n : Nat} (hn : 0 < n) (e : Option FE) :
    scState count s (List.replicate n e) = ⟨s.ent + s.msg + n * roundLen count, 0, s.ok⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [scState, List.replicate_succ]

/-! ## A layer -/

/-- `F`'s projected value (`verifyKeccakLayer`, verbatim). -/
def projF (claim : KeccakClaim) (product : List FE) : FE :=
  sumE ((List.range productBits).map fun c =>
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) =>
      if mask.testBit c then some m else none) * product.getD c 0)

/-- `F`'s iota term (verbatim). -/
def iotaLayerF (logSteps step : Nat) (claim : KeccakClaim) : FE :=
  sumE ((List.range gkrSegments).map fun segment =>
    (eqKernel (claim.point.drop (logSteps - 4))).getD segment 0 *
      sumE ((List.range 64).filterMap fun z =>
        if (keccakRC.getD (gkrDepth * (segment + 1) - step - 1) 0).toNat.testBit z then
          some (claim.weights.getD z 0) else none))

/-- `F`'s final-check weight (verbatim, arrays). -/
def weightedLayerF (localPoint : List FE) (claim : KeccakClaim) : FE :=
  sumE ((List.range 25).map fun l => (eqKernelA (localPoint.drop 6)).getD l 0 *
    sumE ((List.range 64).map fun z => (eqKernelA (localPoint.take 6)).getD z 0 *
      claim.weights.toArray.getD (64 * l + z) 0))

/-- `F`'s next lane weights (verbatim). -/
def laneWF (localPoint : List FE) (beta : FE) : Array FE :=
  ((List.range 25).map fun l => (eqKernelA (localPoint.drop 6)).getD l 0 + beta *
    ((eqKernelA (localPoint.drop 6)).getD (keccakAlong (64 * l) 4 / 64) 0 + beta *
      (eqKernelA (localPoint.drop 6)).getD (keccakAlong (64 * l) 3 / 64) 0)).toArray

/-- A layer's result: the next claim, its two checks, the end position. -/
structure LayerOut where
  /-- The claim before the round. -/
  claim : KeccakClaim
  /-- The projection check. -/
  ok1 : Bool
  /-- The final check. -/
  ok2 : Bool
  /-- The position after the layer. -/
  pos : Nat

/-- **`verifyKeccakLayer` on a view** from position `p`. -/
def layerSpec (v : Nat → FE) (logSteps step : Nat) (claim : KeccakClaim) (p : Nat) : LayerOut :=
  let product := scalarsAt v (p + 40) productBits
  let s := v (p + 40 + 24 * productBits)
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let pk := packSpec v claim.point (polyEval product s) 1 (p + 72 + 24 * productBits)
  let sc := scSpec v 4 pk.2.2.2 pk.1 (List.replicate localBits none)
  let p3 := pk.2.2.2 + localBits * roundLen 4
  let t := scalarsAt v (p3 + 40) 3
  let beta := v (p3 + 40 + 24 * 3)
  let eqZ := eqKernelA (sc.1.take 6)
  let laneW := laneWF sc.1 beta
  ⟨⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), mu, pk.2.2.1,
      keccakLinearTranspose ((List.range keccakBits).map fun j => eqZ.getD (j % 64) 0 * laneW.getD (j / 64) 0)⟩,
    projF claim product + iotaLayerF logSteps step claim * sumE claim.mu == claim.value,
    pk.2.1 * weightedLayerF sc.1 claim * (kappa * t.getD 0 0 + (kappa + t.getD 1 0) * t.getD 2 0) == sc.2,
    p3 + 72 + 24 * 3⟩

/-- **A layer on a view with the `ι` term given** (`io`, a function of the claim): `layerSpec` is the
instance `io = iotaLayerF logSteps step` (`layerSpec_eq_I`); the tape (lvm2) uses one segment's
`ι` (`RC[23 − step]`). -/
def layerSpecI (v : Nat → FE) (logSteps : Nat) (io : KeccakClaim → FE) (claim : KeccakClaim) (p : Nat) :
    LayerOut :=
  let product := scalarsAt v (p + 40) productBits
  let s := v (p + 40 + 24 * productBits)
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let pk := packSpec v claim.point (polyEval product s) 1 (p + 72 + 24 * productBits)
  let sc := scSpec v 4 pk.2.2.2 pk.1 (List.replicate localBits none)
  let p3 := pk.2.2.2 + localBits * roundLen 4
  let t := scalarsAt v (p3 + 40) 3
  let beta := v (p3 + 40 + 24 * 3)
  let eqZ := eqKernelA (sc.1.take 6)
  let laneW := laneWF sc.1 beta
  ⟨⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), mu, pk.2.2.1,
      keccakLinearTranspose ((List.range keccakBits).map fun j => eqZ.getD (j % 64) 0 * laneW.getD (j / 64) 0)⟩,
    projF claim product + io claim * sumE claim.mu == claim.value,
    pk.2.1 * weightedLayerF sc.1 claim * (kappa * t.getD 0 0 + (kappa + t.getD 1 0) * t.getD 2 0) == sc.2,
    p3 + 72 + 24 * 3⟩

theorem layerSpec_eq_I (v : Nat → FE) (logSteps step : Nat) (claim : KeccakClaim) (p : Nat) :
    layerSpec v logSteps step claim p = layerSpecI v logSteps (iotaLayerF logSteps step) claim p := rfl

/-! The reading equations as proof-producing `simp` rules: as `rfl` lemmas `simp` applies them
definitionally and the kernel re-derives each step by unfolding `>>=`, comparing the remaining
reads first (3–8 s in `verifyKeccakLayer_run`); with a proof that is not `rfl`, `simp` cites them. -/

theorem rd_bind_run {α β : Type} (m : DM α) (f : α → DM β) (sig : ByteArray) (s : RS) :
    (m >>= f) sig s = f (m sig s).1 sig (m sig s).2 := (bind_run m f sig s).trans rfl

theorem rd_pure_run {α : Type} (a : α) (sig : ByteArray) (s : RS) : (pure a : DM α) sig s = (a, s) :=
  (pure_run a sig s).trans rfl

theorem rd_sampleE_run (sig : ByteArray) (s : RS) :
    sampleE sig s = (feAt sig (s.ent + 40 + s.msg), { s with ent := s.ent + 72 + s.msg, msg := 0 }) :=
  (sampleE_run sig s).trans rfl

theorem rd_require_run (c : Bool) (sig : ByteArray) (s : RS) :
    require c sig s = ((), { s with ok := c && s.ok }) := (require_run c sig s).trans rfl

theorem verifyKeccakLayer_run (sig : ByteArray) (logSteps step : Nat) (claim : KeccakClaim)
    (hpt : claim.point ≠ []) (s : RS) :
    verifyKeccakLayer logSteps step claim sig s =
      ((layerSpec (feAt sig) logSteps step claim (s.ent + s.msg)).claim,
        ⟨(layerSpec (feAt sig) logSteps step claim (s.ent + s.msg)).pos, 0,
          (layerSpec (feAt sig) logSteps step claim (s.ent + s.msg)).ok2 &&
            ((layerSpec (feAt sig) logSteps step claim (s.ent + s.msg)).ok1 && s.ok)⟩) := by
  simp only [verifyKeccakLayer, rd_bind_run, rd_pure_run, readEs_run, rd_require_run, rd_sampleE_run,
    packRounds_run sig, sumcheck_run sig 4 (by norm_num), if_neg hpt]
  have r1 : ∀ a b : Nat, a + 40 + (b + 24 * productBits) = a + b + 40 + 24 * productBits := by
    intro a b; omega
  have r2 : ∀ a b : Nat, a + 72 + (b + 24 * productBits) = a + b + 72 + 24 * productBits := by
    intro a b; omega
  simp only [scState_replicate _ _ (show 0 < localBits by decide), layerSpec, Nat.add_zero, Nat.zero_add]
  rw [r1, r2]
  rfl

theorem packSpec_length (v : Nat → FE) : ∀ (pt : List FE) (value scale : FE) (p : Nat),
    (packSpec v pt value scale p).2.2.1.length = pt.length
  | [], _, _, _ => rfl
  | r :: rs, value, scale, p => by
    simp only [packSpec, List.length_cons]; rw [packSpec_length v rs]

/-- **`keccakLayers` on a view**: the claim, the end position and the checks (`ok` threaded). -/
def layersSpec (v : Nat → FE) (logSteps : Nat) : List Nat → KeccakClaim → Nat → Bool → KeccakClaim × Nat × Bool
  | [], claim, p, ok => (claim, p, ok)
  | step :: steps, claim, p, ok =>
    let L := layerSpec v logSteps step claim p
    layersSpec v logSteps steps L.claim L.pos (L.ok2 && (L.ok1 && ok))

theorem layerSpec_point_length (v : Nat → FE) (logSteps step : Nat) (claim : KeccakClaim) (p : Nat) :
    (layerSpec v logSteps step claim p).claim.point.length = claim.point.length :=
  packSpec_length v _ _ _ _

theorem layersSpec_point (v : Nat → FE) (logSteps : Nat) : ∀ (steps : List Nat) (claim : KeccakClaim)
    (p : Nat) (ok : Bool), (layersSpec v logSteps steps claim p ok).1.point.length = claim.point.length := by
  -- `induction`, not structural recursion: the recursion's functional cost the kernel 0.6 s
  intro steps
  induction steps with
  | nil => intro _ _ _; rfl
  | cons step steps ih =>
    intro claim p ok
    rw [layersSpec, ih, layerSpec_point_length]

/-! ## Openings and the whole GKR -/

/-- `keccakOpen`'s fold of the slot weight rows along the slot challenges (verbatim). -/
def openFold (slot : List FE) (rows : List (List FE)) : List (List FE) :=
  slot.foldl (fun rows challenge =>
    (List.range (rows.length / 2)).map fun i =>
      List.zipWith (fun lo hi => lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) rows

/-- **`keccakOpen` on a view**: the slot point, the folded weights, the final claim. -/
def openSpec (v : Nat → FE) (logSteps : Nat) (claim : KeccakClaim) (first count : Nat) (value : FE)
    (p : Nat) : List FE × List FE × FE :=
  let sc := scSpec v 3 p value (List.replicate keccakSlotBits none)
  (sc.1, (openFold sc.1 (keccakSlotWeights logSteps claim first count)).headD [], sc.2)

theorem keccakOpen_run (sig : ByteArray) (logSteps : Nat) (claim : KeccakClaim) (first count : Nat)
    (value : FE) (s : RS) :
    keccakOpen logSteps claim first count value sig s =
      (openSpec (feAt sig) logSteps claim first count value (s.ent + s.msg),
        ⟨s.ent + s.msg + keccakSlotBits * roundLen 3, 0, s.ok⟩) := by
  rw [show keccakOpen logSteps claim first count value =
    (sumcheck value 3 (List.replicate keccakSlotBits none) >>= fun r =>
      pure (r.1, (openFold r.1 (keccakSlotWeights logSteps claim first count)).headD [], r.2)) from rfl,
    bind_run, sumcheck_run sig 3 (by norm_num), pure_run, scState_replicate _ _ (by decide)]
  rfl

end Lvm.Q1

end ScopeLvmQEqKeccakRead
