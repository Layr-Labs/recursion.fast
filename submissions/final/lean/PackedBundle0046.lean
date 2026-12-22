import LvmRS
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree
import CompPoly.Fields.Binary.BF64.Ext3
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

section ScopeLvmMcaUd
-- WP-6 (UD). Section "One coordinate" is ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Fold.lean` (leanVM `0b850750`): `fold`, `foldBad`,
-- `McaBad`, `card_foldBad_le_of_mca` and their lemmas, without the ArkLib Johnson and exact-line
-- parts and without `foldMany` (unused downstream). The unique-decoding counts are new; their line
-- bound is `LvmUdBW.lineBad_cover` (after flock-recursive `mca_ud_line`).







-- ===== merged from `LvmUdBW` (GOLF module merge: `LvmUdBW.lean` is now a stub importing `LvmMcaUd`) =====
section
-- WP-6 (UD). Ported from flock-recursive `FRProximityFold.lean` sections `G6_FRProximityBW` and
-- `G6_FRProximityLine` (branch kk/base `c52529eb`): `mul_mem_degreeLT`, `poly_eq_zero_of_vanish`,
-- `bw_unique`, `polyOf`, `colPoly`, `rowPoly`, `bwRes`, `bwMap`, `bw_exists`, `bw_E_ne`,
-- `bw_few_zero_cols`, `line_eq_root`, `mca_ud_line_cover`. Changes: positions are any finite type
-- `ι` with an embedding `domain : ι ↪ F` (FR: `Fin n` and an injective `x`); the line is
-- `u₀ + z u₁` (FR: `u₀ + z (u₁ − u₀)`); the threshold is an agreement count `A` (FR: `n − e`).

/-!
# Correlated agreement on lines in the unique-decoding range (Berlekamp–Welch with a variable)

Generic over a field `F`, a finite position type `ι` (`n = |ι|`), `domain : ι ↪ F`, the code
`C = RS[F, domain, k]` and an error bound `e` with `2e + k ≤ n` (`2e < d = n − k + 1`).

For words `u₀ u₁ : ι → F`, `lineBad C e u₀ u₁` is the set of `z` for which `u₀ + z u₁` agrees with
a codeword `w` on at least `n − e` positions but **no** pair `v₀ v₁ ∈ C` has joint agreement with
`(u₀, u₁)` exactly equal to that agreement set. **`lineBad_cover`**: that set is covered by a
finite set of at most `lineMca n k e = k e + n` elements. No threshold on the number of close `z`
is needed; the bound holds in every field.

The proof (Berlekamp–Welch with a variable `Z`, solved by counting rather than by a rank argument
over `F(Z)`; FR's argument):

1. **Interpolation** (`bw_exists`). With `a := n − k − e ≥ e`, there are coefficient arrays
   `E` (`X`-degree `≤ a`, `Z`-degree `≤ e`) and `N` (`X`-degree `< n − e`, `Z`-degree `≤ e + 1`),
   not both zero, with `N(x_j, Z) = E(x_j, Z) · (u₀_j + Z u₁_j)` in `F[Z]` for every `j`:
   `(a+1)(e+1) + (n−e)(e+2)` unknowns against `n (e+2)` linear equations.
2. `E ≠ 0` (else `N` vanishes at `n` points with `X`-degree `< n`), so `E(x_j, Z) = 0` for at
   most `a` positions (`bw_few_zero_cols`); pick `k` positions `J` with `E(x_j, Z) ≠ 0`, and let
   `v₀, v₁ ∈ C` interpolate `u₀, u₁` on `J`.
3. For `z` off the `≤ k e` roots of the `E(x_j, Z)`, `j ∈ J`, and `u₀ + z u₁` close to `w = P(x)`:
   `bw_unique` gives `N(X, z) = E(X, z) P`, so `u₀ + z u₁ = P` on `J`, so `w = v₀ + z v₁`.
4. Off the joint agreement set of `(u₀, u₁)` with `(v₀, v₁)`, `u₀ + z u₁ − (v₀ + z v₁)` is a
   nonzero affine function of `z` at each position: at most `n` further values of `z` add an
   agreement. For every other close `z` the agreement set is exactly the joint one.
-/

namespace LeanVM.Protocol.Whir.Ud

open Polynomial Finset

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-! ## Degree facts and Berlekamp–Welch uniqueness -/

/-- `deg p ≤ a`, `deg q < b` give `deg (p q) < a + b`. -/
theorem mul_mem_degreeLT {a b : ℕ} {p q : F[X]} (hp : p ∈ degreeLT F (a + 1))
    (hq : q ∈ degreeLT F b) : p * q ∈ degreeLT F (a + b) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  have h1 := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
  have h2 := (natDegree_lt_iff_degree_lt hq0).2 (mem_degreeLT.1 hq)
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  omega

omit [Fintype ι] in
/-- A polynomial of degree `< m` vanishing at `m` of the points `domain j` is zero. -/
theorem poly_eq_zero_of_vanish (domain : ι ↪ F) {m : ℕ} {p : F[X]}
    (hp : p ∈ degreeLT F m) (S : Finset ι) (hS : m ≤ S.card)
    (h : ∀ j ∈ S, p.eval (domain j) = 0) : p = 0 := by
  have hk : ((m : ℕ) : WithBot ℕ) ≤ (S.card : WithBot ℕ) := by exact_mod_cast hS
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq S (domain.injective.injOn)
    ((mem_degreeLT.1 hp).trans_le hk) (by simp) fun j hj ↦ by simp [h j hj]

omit [Fintype ι] in
/-- **Berlekamp–Welch uniqueness** (FR `bw_unique`): if `N(x_j) = E(x_j) · u_j` at every
position, `deg E ≤ a`, `deg N < a + k`, `deg P < k`, and `u_j = P(x_j)` on a set `S` of `a + k`
positions, then `N = E · P`. -/
theorem bw_unique (domain : ι ↪ F) {a k : ℕ} {E N P : F[X]}
    (hE : E ∈ degreeLT F (a + 1)) (hN : N ∈ degreeLT F (a + k)) (hP : P ∈ degreeLT F k)
    (u : ι → F) (hEN : ∀ j, N.eval (domain j) = E.eval (domain j) * u j) (S : Finset ι)
    (hS : a + k ≤ S.card) (hagree : ∀ j ∈ S, u j = P.eval (domain j)) : N = E * P := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_vanish domain (sub_mem hN (mul_mem_degreeLT hE hP)) S hS fun j hj ↦ ?_
  rw [eval_sub, eval_mul, hEN, hagree j hj, sub_self]

/-! ## Coefficient arrays as polynomials -/

/-- The polynomial `Σ_{a<m} d_a X^a`. -/
noncomputable def polyOf {m : ℕ} (d : Fin m → F) : F[X] := ∑ a : Fin m, C (d a) * X ^ (a : ℕ)

omit [Fintype ι] in
theorem polyOf_mem {m : ℕ} (d : Fin m → F) : polyOf d ∈ degreeLT F m :=
  mem_degreeLT.2 (degree_sum_fin_lt d)

omit [Fintype ι] in
theorem eval_polyOf {m : ℕ} (d : Fin m → F) (y : F) :
    (polyOf d).eval y = ∑ a, d a * y ^ (a : ℕ) := by
  simp [polyOf, eval_finsetSum]

omit [Fintype ι] in
theorem coeff_polyOf {m : ℕ} (d : Fin m → F) (a : Fin m) : (polyOf d).coeff a = d a := by
  simp [polyOf, finsetSum_coeff, coeff_X_pow, Fin.val_inj]

omit [Fintype ι] in
theorem polyOf_add {m : ℕ} (d d' : Fin m → F) : polyOf (d + d') = polyOf d + polyOf d' := by
  simp [polyOf, add_mul, sum_add_distrib]

omit [Fintype ι] in
theorem polyOf_smul {m : ℕ} (c : F) (d : Fin m → F) : polyOf (c • d) = C c * polyOf d := by
  simp [polyOf, mul_sum, mul_assoc]

/-- `B(y, Z) = Σ_a y^a B_a(Z)` for the coefficient array `B a b` of `X^a Z^b`. -/
noncomputable def colPoly {m T : ℕ} (B : Fin m → Fin T → F) (y : F) : F[X] :=
  ∑ a : Fin m, C (y ^ (a : ℕ)) * polyOf (B a)

/-- `B(X, z)`. -/
noncomputable def rowPoly {m T : ℕ} (B : Fin m → Fin T → F) (z : F) : F[X] :=
  polyOf fun a ↦ (polyOf (B a)).eval z

omit [Fintype ι] in
theorem eval_colPoly {m T : ℕ} (B : Fin m → Fin T → F) (y z : F) :
    (colPoly B y).eval z = (rowPoly B z).eval y := by
  simp [colPoly, rowPoly, eval_polyOf, eval_finsetSum, mul_comm]

omit [Fintype ι] in
theorem coeff_colPoly {m T : ℕ} (B : Fin m → Fin T → F) (y : F) (t : Fin T) :
    (colPoly B y).coeff t = (polyOf fun a ↦ B a t).eval y := by
  simp only [colPoly, finsetSum_coeff, coeff_C_mul, coeff_polyOf, eval_polyOf]
  exact sum_congr rfl fun a _ ↦ mul_comm _ _

omit [Fintype ι] in
theorem colPoly_mem {m T : ℕ} (B : Fin m → Fin T → F) (y : F) : colPoly B y ∈ degreeLT F T :=
  sum_mem fun a _ ↦ by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (polyOf_mem _)

omit [Fintype ι] in
theorem colPoly_add {m T : ℕ} (B B' : Fin m → Fin T → F) (y : F) :
    colPoly (B + B') y = colPoly B y + colPoly B' y := by
  simp [colPoly, polyOf_add, mul_add, sum_add_distrib]

omit [Fintype ι] in
theorem colPoly_smul {m T : ℕ} (c : F) (B : Fin m → Fin T → F) (y : F) :
    colPoly (c • B) y = C c * colPoly B y := by
  simp only [colPoly, Pi.smul_apply, polyOf_smul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

omit [Fintype ι] in
theorem colPoly_zero {m T : ℕ} (y : F) : colPoly (0 : Fin m → Fin T → F) y = 0 := by
  simpa using colPoly_smul (0 : F) (0 : Fin m → Fin T → F) y

/-! ## The Berlekamp–Welch system with a variable `Z` -/

/-- The residual `N(x_j, Z) − E(x_j, Z) (u₀_j + Z u₁_j)` at position `j`. -/
noncomputable def bwRes {m m' T T' : ℕ} (domain : ι ↪ F) (u₀ u₁ : ι → F)
    (E : Fin m → Fin T → F) (N : Fin m' → Fin T' → F) (j : ι) : F[X] :=
  colPoly N (domain j) - colPoly E (domain j) * (C (u₀ j) + X * C (u₁ j))

/-- The residuals' first `T + 1` coefficients, an `F`-linear map of `(E, N)`. -/
noncomputable def bwMap (domain : ι ↪ F) (u₀ u₁ : ι → F) (m m' T : ℕ) :
    ((Fin m → Fin T → F) × (Fin m' → Fin (T + 1) → F)) →ₗ[F] (ι → Fin (T + 1) → F) where
  toFun p j t := (bwRes domain u₀ u₁ p.1 p.2 j).coeff t
  map_add' p q := by
    funext j t
    simp only [bwRes, Prod.fst_add, Prod.snd_add, colPoly_add, Pi.add_apply]
    rw [← coeff_add]; exact congrArg (fun (p : F[X]) ↦ p.coeff t) (by ring)
  map_smul' c p := by
    funext j t
    simp only [bwRes, Prod.smul_fst, Prod.smul_snd, colPoly_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [← coeff_C_mul]; exact congrArg (fun (p : F[X]) ↦ p.coeff t) (by ring)

omit [Fintype ι] in
theorem bwRes_mem {m m' T : ℕ} (domain : ι ↪ F) (u₀ u₁ : ι → F) (E : Fin m → Fin T → F)
    (N : Fin m' → Fin (T + 1) → F) (j : ι) : bwRes domain u₀ u₁ E N j ∈ degreeLT F (T + 1) := by
  refine sub_mem (colPoly_mem N _) ?_
  rw [mul_comm, Nat.add_comm T 1]
  refine mul_mem_degreeLT ?_ (colPoly_mem E _)
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
  compute_degree!

/-- **Step 1** (`bw_exists`): with `2e + k ≤ n` the system has a nonzero solution with
`X`-degrees `≤ n − k − e`, `< n − e` and `Z`-degrees `≤ e`, `≤ e + 1`. -/
theorem bw_exists (domain : ι ↪ F) (u₀ u₁ : ι → F) {k e : ℕ}
    (h : 2 * e + k ≤ Fintype.card ι) :
    ∃ (E : Fin (Fintype.card ι - k - e + 1) → Fin (e + 1) → F)
      (N : Fin (Fintype.card ι - e) → Fin (e + 2) → F),
      (E, N) ≠ 0 ∧ ∀ j, bwRes domain u₀ u₁ E N j = 0 := by
  set n := Fintype.card ι with hn
  have hdim : Module.finrank F (ι → Fin (e + 1 + 1) → F) <
      Module.finrank F ((Fin (n - k - e + 1) → Fin (e + 1) → F) ×
        (Fin (n - e) → Fin (e + 1 + 1) → F)) := by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Fintype.card_fin, mul_one, sum_const, card_univ, smul_eq_mul, ← hn]
    obtain ⟨a, ha⟩ : ∃ a, n - k - e = e + a := ⟨n - k - e - e, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n = e + b := ⟨n - e, by omega⟩
    rw [ha, hb, Nat.add_sub_cancel_left]
    ring_nf
    omega
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := bwMap domain u₀ u₁ _ _ _) hdim)
  refine ⟨p.1, p.2, hp0, fun j ↦ ?_⟩
  have hres := bwRes_mem domain u₀ u₁ p.1 p.2 j
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hres
  ext t
  rw [coeff_zero]
  by_cases ht : t < e + 2
  · exact congrFun (congrFun (LinearMap.mem_ker.1 hp) j) ⟨t, ht⟩
  · exact hres t (by omega)

/-- **Step 2a**: a solution with `E = 0` and `m' ≤ n` is zero. -/
theorem bw_E_ne (domain : ι ↪ F) {u₀ u₁ : ι → F} {m m' T T' : ℕ}
    (hm' : m' ≤ Fintype.card ι) {E : Fin m → Fin T → F} {N : Fin m' → Fin T' → F}
    (hne : (E, N) ≠ 0) (hres : ∀ j, bwRes domain u₀ u₁ E N j = 0) : E ≠ 0 := by
  rintro rfl
  apply hne
  ext a t
  · rfl
  have hj : ∀ j, (polyOf fun a ↦ N a t).eval (domain j) = 0 := fun j ↦ by
    have := congrArg (fun p ↦ p.coeff t) (hres j)
    simpa [bwRes, colPoly_zero, coeff_colPoly] using this
  have h0 := poly_eq_zero_of_vanish domain (polyOf_mem _) univ (by simpa using hm')
    fun j _ ↦ hj j
  simpa [coeff_polyOf] using congrArg (fun p ↦ p.coeff a) h0

omit [Fintype ι] in
/-- **Step 2b** (`bw_few_zero_cols`): for `E ≠ 0` of `X`-degree `< m`, `E(x_j, Z) = 0` at fewer
than `m` positions. -/
theorem bw_few_zero_cols (domain : ι ↪ F) {m T : ℕ} {E : Fin m → Fin T → F} (hE : E ≠ 0)
    (S : Finset ι) (hS : ∀ j ∈ S, colPoly E (domain j) = 0) : S.card + 1 ≤ m := by
  classical
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hE
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
  set p := polyOf fun a ↦ E a b
  have hp0 : p ≠ 0 := fun h0 ↦ hb (by simpa [p, coeff_polyOf] using congrArg (fun (p : F[X]) ↦ p.coeff a) h0)
  have hsub : (S.image domain).val ⊆ p.roots := by
    intro y hy
    simp only [Finset.mem_val, mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [mem_roots hp0, IsRoot, ← coeff_colPoly, hS j hj, coeff_zero]
  have h1 := card_le_degree_of_subset_roots hsub
  rw [card_image_of_injective _ domain.injective] at h1
  have := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 (polyOf_mem fun a ↦ E a b))
  omega

/-! ## The bad set of a line -/

variable [DecidableEq F]

/-- The positions where two single words agree. -/
def wAgree (u w : ι → F) : Finset ι := univ.filter fun j ↦ u j = w j

/-- The positions where `u₀ = v₀` and `u₁ = v₁` (the joint agreement of two pairs of words). -/
def wAgree₂ (u₀ u₁ v₀ v₁ : ι → F) : Finset ι := univ.filter fun j ↦ u₀ j = v₀ j ∧ u₁ j = v₁ j

omit [Field F] in
@[simp] theorem mem_wAgree {u w : ι → F} {j : ι} : j ∈ wAgree u w ↔ u j = w j := by
  simp [wAgree]

omit [Field F] in
@[simp] theorem mem_wAgree₂ {u₀ u₁ v₀ v₁ : ι → F} {j : ι} :
    j ∈ wAgree₂ u₀ u₁ v₀ v₁ ↔ u₀ j = v₀ j ∧ u₁ j = v₁ j := by
  simp [wAgree₂]

/-- The **bad set** of the line `u₀ + z u₁` (FR `lineBad`, direction form): the `z` for which
`u₀ + z u₁` agrees with a codeword `w` on at least `n − e` positions, but no pair of codewords has
joint agreement with `(u₀, u₁)` equal to that agreement set. -/
def lineBad (C : Submodule F (ι → F)) (e : ℕ) (u₀ u₁ : ι → F) : Set F :=
  {z | ∃ w ∈ C, Fintype.card ι - e ≤ (wAgree (u₀ + z • u₁) w).card ∧
    ¬ ∃ v₀ ∈ C, ∃ v₁ ∈ C, wAgree₂ u₀ u₁ v₀ v₁ = wAgree (u₀ + z • u₁) w}

/-- The count the proof gives: `k e + n`. -/
def lineMca (n k e : ℕ) : ℕ := k * e + n

omit [Fintype ι] [DecidableEq F] in
/-- At a position where `(u₀, u₁) ≠ (v₀, v₁)`, `u₀ + z u₁ = v₀ + z v₁` holds only at
`z = (v₀ − u₀) / (u₁ − v₁)`. -/
theorem line_eq_root {a₀ a₁ b₀ b₁ z : F} (hne : ¬ (a₀ = b₀ ∧ a₁ = b₁))
    (h : a₀ + z * a₁ = b₀ + z * b₁) : z = (b₀ - a₀) / (a₁ - b₁) := by
  by_cases hc : a₁ - b₁ = 0
  · exfalso; apply hne
    have h1 : a₁ = b₁ := sub_eq_zero.mp hc
    exact ⟨by rw [h1] at h; linear_combination h, h1⟩
  · field_simp
    linear_combination h

/-- **The line cover** (FR `mca_ud_line_cover`, direction form): for any field `F`, any
`domain : ι ↪ F` and `2e + k ≤ n`, the bad set of every line is contained in a finite set of at
most `k e + n` elements. -/
theorem lineBad_cover [DecidableEq ι] (domain : ι ↪ F) {k e : ℕ}
    (h : 2 * e + k ≤ Fintype.card ι) (u₀ u₁ : ι → F) :
    ∃ B : Finset F, B.card ≤ lineMca (Fintype.card ι) k e ∧
      lineBad (rsCode domain k) e u₀ u₁ ⊆ B := by
  set n := Fintype.card ι with hn
  -- step 1: the interpolating pair
  obtain ⟨E, N, hne, hres⟩ := bw_exists domain u₀ u₁ h
  have hE := bw_E_ne domain (by omega) hne hres
  -- step 2: `k` positions where `E(x_j, Z) ≠ 0`, and the interpolated line
  have hfew := bw_few_zero_cols domain hE (univ.filter fun j ↦ colPoly E (domain j) = 0)
    fun j hj ↦ (mem_filter.1 hj).2
  obtain ⟨J, hJA, hJ⟩ : ∃ J ⊆ univ.filter (fun j ↦ ¬ colPoly E (domain j) = 0), J.card = k := by
    apply exists_subset_card_eq
    have := card_filter_add_card_filter_not (s := (univ : Finset ι))
      fun j ↦ colPoly E (domain j) = 0
    rw [card_univ] at this
    omega
  obtain ⟨v₀, hv₀, hv₀J⟩ := exists_mem_rsCode_eqOn domain J hJ.le u₀
  obtain ⟨v₁, hv₁, hv₁J⟩ := exists_mem_rsCode_eqOn domain J hJ.le u₁
  -- the cover
  let S₁ := J.biUnion fun j ↦ (colPoly E (domain j)).roots.toFinset
  let S₂ := univ.image fun j ↦ (v₀ j - u₀ j) / (u₁ j - v₁ j)
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · have h1 : S₁.card ≤ k * e := by
      refine (card_biUnion_le).trans ((sum_le_card_nsmul _ _ e fun j hj ↦ ?_).trans
        (by rw [hJ, smul_eq_mul]))
      have := (natDegree_lt_iff_degree_lt (mem_filter.1 (hJA hj)).2).2
        (mem_degreeLT.1 (colPoly_mem E (domain j)))
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by omega))
    have h2 : S₂.card ≤ n := card_image_le.trans (by simp [hn])
    exact (card_union_le _ _).trans (by unfold lineMca; omega)
  rintro z ⟨w, hw, hcl, hnot⟩
  by_contra hzB
  obtain ⟨hz1, hz2⟩ := not_or.1 (mt mem_union.2 hzB)
  apply hnot
  refine ⟨v₀, hv₀, v₁, hv₁, ?_⟩
  set uz := u₀ + z • u₁
  have hVz : v₀ + z • v₁ ∈ rsCode domain k := add_mem hv₀ (Submodule.smul_mem _ _ hv₁)
  -- step 3: `w` is the line's codeword at `z`
  have hwV : w = v₀ + z • v₁ := by
    obtain ⟨P, hP, hPw⟩ := mem_rsCode_iff_eval.1 hw
    have hspec : ∀ j, (rowPoly N z).eval (domain j) = (rowPoly E z).eval (domain j) * uz j :=
      fun j ↦ by
        have := congrArg (eval z) (hres j)
        simp only [bwRes, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_zero,
          eval_colPoly, sub_eq_zero] at this
        simpa [uz, smul_eq_mul, mul_comm z] using this
    have hNE := bw_unique domain (a := n - k - e) (k := k) (polyOf_mem _)
      (by rw [show n - k - e + k = n - e by omega]; exact polyOf_mem _) (mem_degreeLT.2 hP) uz
      hspec (wAgree uz w) (by omega) fun j hj ↦ by rw [hPw]; exact mem_wAgree.1 hj
    refine eq_of_mem_code_of_agreeOn domain hw hVz J hJ.ge fun j hj ↦ ?_
    have hEz : (rowPoly E z).eval (domain j) ≠ 0 := fun h0 ↦ hz1 (mem_biUnion.2 ⟨j, hj,
      Multiset.mem_toFinset.2 ((mem_roots (mem_filter.1 (hJA hj)).2).2 (by rwa [IsRoot.def,
        eval_colPoly]))⟩)
    have h1 := hspec j
    rw [hNE, eval_mul] at h1
    rw [← hPw j, show P.eval (domain j) = uz j from mul_left_cancel₀ hEz h1]
    simp [uz, hv₀J j hj, hv₁J j hj]
  -- step 4: the agreement set is the joint one
  rw [hwV]
  ext j
  simp only [mem_wAgree₂, mem_wAgree, uz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h0, h1⟩; rw [h0, h1]
  · intro hj
    by_contra hnj
    exact hz2 (mem_image.2 ⟨j, mem_univ _, (line_eq_root hnj hj).symm⟩)

end LeanVM.Protocol.Whir.Ud
end
-- ===== end of `LvmUdBW` =====

/-!
# Folding preserves lists in the unique-decoding range (per fold challenge)

leanVM's WHIR round-by-round analysis (`Whir/Sound/Code.lean`, `card_foldStep_bad_le`) folds one
coordinate per sumcheck round, and consumes, per level code, a list bound and a count of the
challenges at which folding creates a list member that is not the fold of one
(`foldBad`, Annex B `lem:fold-list`). This module proves both in the unique-decoding range
`n + k ≤ 2 A` for `RS[F, domain, k]` at agreement threshold `A`:

* `card_mcaBad_le_ud`: the MCA event of a pair of rows has at most `mcaUd n k A = k (n − A) + n`
  challenges (`McaBad ⊆ lineBad`, then `lineBad_cover`);
* `card_foldBad_le_ud`: **the fold-list count**, at most `|ρ| · mcaUd n k A` challenges for a word
  with rows `Bool × ρ` (leanVM's `card_foldBad_le_of_mca`, the row-by-row union);
* `CodeFacts`, `codeFacts_ud`: the per-level hypothesis of the WHIR analysis (uniqueness at `k`,
  `k ≤ thr`, `listMax`, `mcaMax`) and its unique-decoding instance `listMax = 1`,
  `mcaMax = mcaUd n k A`; `udThr`, `codeFacts_udLevel` for `n = 2^(κ+R)`, `k = 2^κ`;
* `card_foldLuck_le`: per fold challenge, at most `n` challenges make a column on which two
  interleaved words differ agree after the fold (the extractor's luck, BLUEPRINT §6.2).
-/

namespace LeanVM.Protocol.Whir

open Finset

variable {F : Type*} [Field F] {ι ρ σ : Type*}

/-! ## One coordinate (leanVM `ToArkLib/Whir/Fold`) -/

/-- **The fold at `s`** of an interleaved word with rows `Bool × ρ`:
`fold s O u = (1 - s) O (false, u) + s O (true, u)`. -/
def fold (s : F) (O : Bool × ρ → ι → F) : ρ → ι → F :=
  fun u x ↦ (1 - s) * O (false, u) x + s * O (true, u) x

/-- The fold on the affine line through `O (false, u)` in direction `O (true, u) - O (false, u)`. -/
theorem fold_apply_eq_line (s : F) (O : Bool × ρ → ι → F) (u : ρ) (x : ι) :
    fold s O u x = O (false, u) x + s * (O (true, u) x - O (false, u) x) := by
  simp only [fold]; ring

/-- A folded row is a linear combination of the two rows. -/
theorem fold_apply_eq_smul (s : F) (O : Bool × ρ → ι → F) (u : ρ) :
    fold s O u = (1 - s) • O (false, u) + s • O (true, u) := by
  funext x; simp [fold]

/-- Folding keeps interleaved codewords of a linear code. -/
theorem isInterleavedCodeword_fold (C : Submodule F (ι → F)) {U : Bool × ρ → ι → F}
    (hU : IsInterleavedCodeword C U) (s : F) : IsInterleavedCodeword C (fold s U) := fun u ↦ by
  rw [fold_apply_eq_smul]
  exact C.add_mem (C.smul_mem _ (hU _)) (C.smul_mem _ (hU _))

/-- Folding keeps agreement on a set. -/
theorem AgreeOn.fold {O U : Bool × ρ → ι → F} {S : Finset ι} (h : AgreeOn O U S) (s : F) :
    AgreeOn (Whir.fold s O) (Whir.fold s U) S := fun u x hx ↦ by
  simp only [Whir.fold, h (false, u) x hx, h (true, u) x hx]

/-- **Folding commutes with decoding** (Annex B, `fact:fold-decode`): for a linear encoder
applied row by row, the fold of the encoded word is the encoding of the folded messages. -/
theorem fold_encoder (enc : (σ → F) →ₗ[F] (ι → F)) (s : F) (g : Bool × ρ → σ → F) :
    fold s (fun r ↦ enc (g r)) = fun u ↦ enc (fold s g u) := by
  funext u
  rw [fold_apply_eq_smul, fold_apply_eq_smul, map_add, map_smul, map_smul]

/-- **The decoded message of a fold.** For an injective linear encoder, a row of the fold of an
encoded word decodes to the fold of the messages. -/
theorem eq_fold_of_encoder (enc : (σ → F) →ₗ[F] (ι → F)) (henc : Function.Injective enc)
    (s : F) (g : Bool × ρ → σ → F) (u : ρ) {m : σ → F}
    (hm : fold s (fun r ↦ enc (g r)) u = enc m) : m = fold s g u :=
  henc (hm.symm.trans (congrFun (fold_encoder enc s g) u))

section List

variable [Fintype F] [Fintype ι] [Fintype ρ]

/-- **The fold of a list member is in the list of the fold.** -/
theorem fold_mem_iList (C : Submodule F (ι → F)) {A : ℕ} {O U : Bool × ρ → ι → F}
    (hU : U ∈ iList C A O) (s : F) : fold s U ∈ iList C A (fold s O) := by
  rw [mem_iList] at hU ⊢
  obtain ⟨hcw, S, hS, hagree⟩ := hU
  exact ⟨isInterleavedCodeword_fold C hcw s, S, hS, hagree.fold s⟩

/-- **The inclusion that always holds** (Annex B, `lem:fold-list`, `⊇`): the fold of the list is
contained in the list of the fold. -/
theorem image_fold_iList_subset [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F))
    (A : ℕ) (O : Bool × ρ → ι → F) (s : F) :
    (iList C A O).image (fold s) ⊆ iList C A (fold s O) := by
  intro V hV
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
  exact fold_mem_iList C hU s

/-- The challenges at which folding the list differs from the list of the fold: the bad event of
Annex B, `lem:fold-list`. -/
noncomputable def foldBad [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F)) (A : ℕ)
    (O : Bool × ρ → ι → F) : Finset F :=
  univ.filter fun s ↦ iList C A (fold s O) ≠ (iList C A O).image (fold s)

theorem mem_foldBad [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F)) (A : ℕ)
    (O : Bool × ρ → ι → F) (s : F) :
    s ∈ foldBad C A O ↔ iList C A (fold s O) ≠ (iList C A O).image (fold s) := by
  simp [foldBad]

/-- A challenge is good as soon as every member of the list of the fold is a fold of a member of
the list. -/
theorem not_mem_foldBad_of_subset [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F))
    (A : ℕ) (O : Bool × ρ → ι → F) (s : F)
    (h : ∀ V ∈ iList C A (fold s O), ∃ W ∈ iList C A O, fold s W = V) :
    s ∉ foldBad C A O := by
  rw [mem_foldBad, not_not]
  refine Finset.Subset.antisymm (fun V hV ↦ ?_) (image_fold_iList_subset C A O s)
  obtain ⟨W, hW, rfl⟩ := h V hV
  exact Finset.mem_image_of_mem _ hW

/-- **The MCA event** for the affine line `u₀ + s u₁` at threshold `A` (Annex B, the event of
`thm:mca-udr` and `thm:mca-johnson`): on some set of at least `A` coordinates the combination
agrees with a codeword while the pair does not agree with the interleaved code. -/
def McaBad (C : Submodule F (ι → F)) (A : ℕ) (u₀ u₁ : ι → F) (s : F) : Prop :=
  ∃ S : Finset ι, A ≤ S.card ∧ (∃ c ∈ C, ∀ x ∈ S, u₀ x + s * u₁ x = c x) ∧
    ¬ ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∀ x ∈ S, u₀ x = c₀ x ∧ u₁ x = c₁ x

open Classical in
/-- **The fold-list lemma, the Annex's argument** (Annex B, `lem:fold-list`, count form). For a
linear code in which codewords agreeing on `A` coordinates are equal, if every pair of words has
at most `E` challenges with the MCA event at threshold `A`, then every interleaved word with
rows `Bool × ρ` has at most `|ρ| E` challenges with `Λ(fold s O) ≠ fold s '' Λ(O)`. -/
theorem card_foldBad_le_of_mca [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F))
    {A E : ℕ}
    (huniq : ∀ c ∈ C, ∀ c' ∈ C, ∀ S : Finset ι, A ≤ S.card → (∀ x ∈ S, c x = c' x) → c = c')
    (hmca : ∀ u₀ u₁ : ι → F, (univ.filter fun s ↦ McaBad C A u₀ u₁ s).card ≤ E)
    (O : Bool × ρ → ι → F) :
    (foldBad C A O).card ≤ Fintype.card ρ * E := by
  classical
  let ex : ρ → Finset F := fun u ↦
    univ.filter fun s ↦ McaBad C A (O (false, u)) (fun x ↦ O (true, u) x - O (false, u) x) s
  refine (Finset.card_le_card (t := univ.biUnion ex) fun s hs ↦ ?_).trans
    ((Finset.card_biUnion_le).trans ?_)
  · by_contra hsex
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, ex,
      Finset.mem_filter] at hsex
    refine not_mem_foldBad_of_subset _ A O s (fun V hV ↦ ?_) hs
    obtain ⟨hVcw, S, hS, hagree⟩ := (mem_iList _ A _ V).mp hV
    have hpair : ∀ u, ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∀ x ∈ S,
        O (false, u) x = c₀ x ∧ O (true, u) x - O (false, u) x = c₁ x := by
      intro u
      by_contra hno
      exact hsex u ⟨S, hS, ⟨V u, hVcw u, fun x hx ↦ by
        rw [← fold_apply_eq_line]; exact hagree u x hx⟩, hno⟩
    choose c₀ hc₀ c₁ hc₁ hc using hpair
    let W : Bool × ρ → ι → F := fun r ↦ if r.1 then c₀ r.2 + c₁ r.2 else c₀ r.2
    have hWcw : IsInterleavedCodeword C W := by
      rintro ⟨b, u⟩
      cases b
      · simpa [W] using hc₀ u
      · simpa [W] using C.add_mem (hc₀ u) (hc₁ u)
    have hWagree : AgreeOn O W S := by
      rintro ⟨b, u⟩ x hx
      cases b
      · simp [W, (hc u x hx).1]
      · simp only [W, ite_true, Pi.add_apply, ← (hc u x hx).1, ← (hc u x hx).2]
        ring
    refine ⟨W, (mem_iList _ A O W).mpr ⟨hWcw, S, hS, hWagree⟩, funext fun u ↦ ?_⟩
    refine huniq _ (isInterleavedCodeword_fold C hWcw s u) _ (hVcw u) S hS fun x hx ↦ ?_
    rw [← hagree u x hx]
    exact ((hWagree.fold s) u x hx).symm
  · simpa using Finset.sum_le_card_nsmul univ (fun u ↦ (ex u).card) E fun u _ ↦ hmca _ _

end List

/-! ## The unique-decoding counts -/

section UniqueDecoding

variable [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- The MCA count of a pair of rows in the unique-decoding range: `k (n − A) + n`. -/
def mcaUd (n k A : ℕ) : ℕ := k * (n - A) + n

omit [DecidableEq ι] in
/-- The MCA event at threshold `A ≤ n` is inside the exact-agreement bad set of the line at
`e = n − A`. -/
theorem mcaBad_mem_lineBad (C : Submodule F (ι → F)) {A : ℕ} (hAn : A ≤ Fintype.card ι)
    {u₀ u₁ : ι → F} {s : F} (h : McaBad C A u₀ u₁ s) :
    s ∈ Ud.lineBad C (Fintype.card ι - A) u₀ u₁ := by
  obtain ⟨S, hS, ⟨c, hc, hcS⟩, hno⟩ := h
  have hsub : S ⊆ Ud.wAgree (u₀ + s • u₁) c := fun x hx ↦ by
    simpa [Ud.mem_wAgree, smul_eq_mul] using hcS x hx
  refine ⟨c, hc, ?_, ?_⟩
  · rw [show Fintype.card ι - (Fintype.card ι - A) = A by omega]
    exact hS.trans (card_le_card hsub)
  · rintro ⟨v₀, hv₀, v₁, hv₁, heq⟩
    exact hno ⟨v₀, hv₀, v₁, hv₁, fun x hx ↦ Ud.mem_wAgree₂.1 (heq ▸ hsub hx)⟩

open Classical in
/-- **The MCA count of a pair of rows** in the unique-decoding range `n + k ≤ 2 A`: at most
`k (n − A) + n` challenges `s`. -/
theorem card_mcaBad_le_ud [Fintype F] (domain : ι ↪ F) {k A : ℕ}
    (hA : Fintype.card ι + k ≤ 2 * A) (u₀ u₁ : ι → F) :
    (univ.filter fun s ↦ McaBad (rsCode domain k) A u₀ u₁ s).card ≤
      mcaUd (Fintype.card ι) k A := by
  by_cases hAn : A ≤ Fintype.card ι
  · obtain ⟨B, hB, hsub⟩ := Ud.lineBad_cover domain (k := k) (e := Fintype.card ι - A)
      (by omega) u₀ u₁
    refine (card_le_card fun s hs ↦ ?_).trans hB
    exact hsub (mcaBad_mem_lineBad _ hAn (mem_filter.1 hs).2)
  · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun s _ h ↦ ?_)).le.trans (Nat.zero_le _)
    obtain ⟨S, hS, -⟩ := h
    have : S.card ≤ Fintype.card ι := card_le_univ _
    omega

omit [DecidableEq ι] [DecidableEq F] in
/-- Codewords of `RS[F, domain, k]` agreeing on `A` coordinates are equal when `n + k ≤ 2 A`. -/
theorem uniq_of_ud (domain : ι ↪ F) {k A : ℕ} (hA : Fintype.card ι + k ≤ 2 * A) :
    ∀ c ∈ rsCode domain k, ∀ c' ∈ rsCode domain k, ∀ S : Finset ι, A ≤ S.card →
      (∀ x ∈ S, c x = c' x) → c = c' := fun _ hc _ hc' S hS h ↦
  eq_of_mem_code_of_agreeOn domain hc hc' S (le_card_of_ud hA hS) h

/-- **The fold-list count in the unique-decoding range**: for `n + k ≤ 2 A`, every interleaved
word with rows `Bool × ρ` has at most `|ρ| · (k (n − A) + n)` challenges `s` with
`Λ(fold s O) ≠ fold s '' Λ(O)`. -/
theorem card_foldBad_le_ud [Fintype F] [Fintype ρ] (domain : ι ↪ F) {k A : ℕ}
    (hA : Fintype.card ι + k ≤ 2 * A) (O : Bool × ρ → ι → F) :
    (foldBad (rsCode domain k) A O).card ≤ Fintype.card ρ * mcaUd (Fintype.card ι) k A :=
  card_foldBad_le_of_mca _ (uniq_of_ud domain hA) (card_mcaBad_le_ud domain hA) O

end UniqueDecoding

/-! ## The per-level hypothesis of the WHIR analysis -/

section Facts

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- **The code facts a WHIR level needs** (leanVM `Whir/Sound/Code.lean`, `LevelCode`, with its
Johnson-specific parameters replaced by fields): codewords agreeing on `k` coordinates are equal,
the threshold is at least `k`, every list has at most `listMax` members, and every word with rows
`Bool × ρ` has at most `|ρ| · mcaMax` fold-bad challenges. -/
structure CodeFacts (C : Submodule F (ι → F)) (k thr listMax mcaMax : ℕ) : Prop where
  /-- Two codewords agreeing on `k` coordinates are equal. -/
  uniq : ∀ c ∈ C, ∀ c' ∈ C, ∀ S : Finset ι, k ≤ S.card → (∀ x ∈ S, c x = c' x) → c = c'
  /-- The threshold is at least the dimension (`LevelCode.two_pow_le_thr`). -/
  k_le_thr : k ≤ thr
  /-- **The list bound** (`LevelCode.card_iList_le`). -/
  card_iList_le : ∀ (ρ : Type) [Fintype ρ] (O : ρ → ι → F), (iList C thr O).card ≤ listMax
  /-- **The fold-list count** (`LevelCode.card_foldBad_le`). -/
  card_foldBad_le : ∀ (ρ : Type) [Fintype ρ] (O : Bool × ρ → ι → F),
    (foldBad C thr O).card ≤ Fintype.card ρ * mcaMax

/-- **The unique-decoding instance**: for `k ≤ n` and `n + k ≤ 2 A`, `RS[F, domain, k]` at
threshold `A` has `listMax = 1` and `mcaMax = k (n − A) + n`. -/
theorem codeFacts_ud (domain : ι ↪ F) {k A : ℕ} (hk : k ≤ Fintype.card ι)
    (hA : Fintype.card ι + k ≤ 2 * A) :
    CodeFacts (rsCode domain k) k A 1 (mcaUd (Fintype.card ι) k A) where
  uniq _ hc _ hc' S hS h := eq_of_mem_code_of_agreeOn domain hc hc' S hS h
  k_le_thr := by omega
  card_iList_le _ _ O := card_iList_le_one domain hA O
  card_foldBad_le _ _ O := card_foldBad_le_ud domain hA O

/-- The unique-decoding threshold of the level code with `2^κ` messages on `2^(κ+R)` points:
`2^(κ+R−1) + 2^(κ−1)`, the least `A` with `n + k ≤ 2 A`. -/
def udThr (κ R : ℕ) : ℕ := 2 ^ (κ + R - 1) + 2 ^ (κ - 1)

/-- `n + k = 2 · udThr` for `κ ≥ 1`. -/
theorem two_mul_udThr {κ R : ℕ} (hκ : 1 ≤ κ) : 2 * udThr κ R = 2 ^ (κ + R) + 2 ^ κ := by
  obtain ⟨a, rfl⟩ : ∃ a, κ = a + 1 := ⟨κ - 1, by omega⟩
  rw [udThr, show a + 1 + R - 1 = a + R by omega, show a + 1 - 1 = a by omega,
    show a + 1 + R = a + R + 1 by omega, pow_succ, pow_succ]
  ring

/-- The threshold is at most the block length. -/
theorem udThr_le {κ : ℕ} (R : ℕ) (hκ : 1 ≤ κ) : udThr κ R ≤ 2 ^ (κ + R) := by
  have h := two_mul_udThr (R := R) hκ
  have hle : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (κ + R) = X at h hle
  omega

/-- **The query factor**: `(udThr − 1)/n < (1 + 2^-R)/2`, as `2^(R+1) (udThr − 1) < (2^R + 1) n`
(the per-query escape `((thr − 1)/n)^t` of leanVM's `eQuery` against BLUEPRINT §3.1's
`((1 + 2^-R)/2)^t`). -/
theorem udThr_query {κ R : ℕ} (hκ : 1 ≤ κ) :
    2 ^ (R + 1) * (udThr κ R - 1) < (2 ^ R + 1) * 2 ^ (κ + R) := by
  have h := two_mul_udThr (R := R) hκ
  have hpos : 1 ≤ udThr κ R := by
    have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    generalize 2 ^ (κ + R) = X at h
    omega
  have hr : 0 < 2 ^ R := Nat.two_pow_pos R
  calc 2 ^ (R + 1) * (udThr κ R - 1) < 2 ^ (R + 1) * udThr κ R :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2 ^ R * (2 * udThr κ R) := by rw [pow_succ]; ring
    _ = 2 ^ R * (2 ^ (κ + R) + 2 ^ κ) := by rw [h]
    _ ≤ (2 ^ R + 1) * 2 ^ (κ + R) := by
        rw [add_mul, one_mul, mul_add, show 2 ^ R * 2 ^ κ = 2 ^ (κ + R) by rw [← pow_add, add_comm]]

/-- The MCA count of the level code: `2^κ (2^(κ+R) − udThr) + 2^(κ+R)`. -/
def udMca (κ R : ℕ) : ℕ := mcaUd (2 ^ (κ + R)) (2 ^ κ) (udThr κ R)

/-- **The unique-decoding level code**: `RS[F, domain, 2^κ]` on `2^(κ+R)` points at threshold
`udThr κ R` has `listMax = 1`, `mcaMax = udMca κ R`. -/
theorem codeFacts_udLevel {κ R : ℕ} (hκ : 1 ≤ κ) (domain : Fin (2 ^ (κ + R)) ↪ F) :
    CodeFacts (rsCode domain (2 ^ κ)) (2 ^ κ) (udThr κ R) 1 (udMca κ R) := by
  have hn : Fintype.card (Fin (2 ^ (κ + R))) = 2 ^ (κ + R) := Fintype.card_fin _
  have hk : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := codeFacts_ud domain (k := 2 ^ κ) (A := udThr κ R) (by rw [hn]; exact hk)
    (by rw [hn, two_mul_udThr hκ])
  rwa [hn] at h

end Facts

/-! ## Controls -/

section Controls

/-- **The MCA counts of BLUEPRINT §3.1's levels** (`C_main` levels 0–3, then `C_rec`):
`udMca κ R = 2^κ e + n` with `n = 2^(κ+R)`, `e = n − udThr κ R`. -/
theorem udMca_levels : udMca 20 1 = 2 ^ 39 + 2 ^ 21 ∧ udMca 16 2 = 3 * 2 ^ 31 + 2 ^ 18 ∧
    udMca 12 3 = 7 * 2 ^ 23 + 2 ^ 15 ∧ udMca 8 4 = 15 * 2 ^ 15 + 2 ^ 12 ∧
    udMca 13 2 = 3 * 2 ^ 25 + 2 ^ 15 := by
  simp only [udMca, mcaUd, udThr]
  norm_num

/-- **The fold escape numerators** `2 · listMax + 2^(ℓ−1) · mcaMax` of those levels (leanVM `eFold`
times `|E| = 2^192`, `ℓ = 6, 4, 4, 4` and `6`): below `2^45, 2^36, 2^29, 2^22, 2^32`, so the fold
escapes are at most `2^-147, 2^-156, 2^-163, 2^-170, 2^-160`. -/
theorem eFold_num_levels : 2 * 1 + 2 ^ 5 * udMca 20 1 < 2 ^ 45 ∧
    2 * 1 + 2 ^ 3 * udMca 16 2 < 2 ^ 36 ∧ 2 * 1 + 2 ^ 3 * udMca 12 3 < 2 ^ 29 ∧
    2 * 1 + 2 ^ 3 * udMca 8 4 < 2 ^ 22 ∧ 2 * 1 + 2 ^ 5 * udMca 13 2 < 2 ^ 32 := by
  simp only [udMca, mcaUd, udThr]
  norm_num

/-- **Negative control of `card_iList_le_one`**: without `n + k ≤ 2 A` the list can have two
members. With `n = 2`, `k = 1`, `A = 1` (`n + k = 3 > 2 A`), the word `(0, 1)` is close to both
constant codewords `(0, 0)` and `(1, 1)`. -/
theorem two_le_card_iList_not_ud [Fintype F] (domain : Fin 2 ↪ F) :
    2 ≤ (iList (rsCode domain 1) 1 fun (_ : Unit) ↦ ![(0 : F), 1]).card := by
  have hconst (a : F) : (fun _ : Fin 2 ↦ a) ∈ rsCode domain 1 :=
    mem_rsCode_iff_eval.mpr ⟨Polynomial.C a, (Polynomial.degree_C_le).trans_lt (by norm_num),
      fun _ ↦ Polynomial.eval_C⟩
  refine Finset.one_lt_card.mpr ⟨fun _ _ ↦ 0, ?_, fun _ _ ↦ 1, ?_, fun h ↦ ?_⟩
  · refine (mem_iList _ _ _ _).mpr ⟨fun _ ↦ hconst 0, {0}, by simp, fun _ x hx ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx]; rfl
  · refine (mem_iList _ _ _ _).mpr ⟨fun _ ↦ hconst 1, {1}, by simp, fun _ x hx ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx]; rfl
  · exact zero_ne_one (congrFun (congrFun h ()) 0)

/-- **Positive control of `McaBad`**: the event happens in the unique-decoding range. With `n = 2`,
`k = 1`, `A = 2` (`n + k ≤ 2 A`), the line through `(0, 1)` in direction `(1, 0)` is the constant
codeword `(1, 1)` at `s = 1`, while `(0, 1)` agrees with no constant codeword on both positions. -/
theorem mcaBad_ud_example (domain : Fin 2 ↪ F) :
    McaBad (rsCode domain 1) 2 ![(0 : F), 1] ![(1 : F), 0] 1 := by
  refine ⟨univ, by simp, ⟨fun _ ↦ 1, mem_rsCode_iff_eval.mpr ⟨Polynomial.C 1,
    (Polynomial.degree_C_le).trans_lt (by norm_num), fun _ ↦ Polynomial.eval_C⟩, fun x _ ↦ ?_⟩, ?_⟩
  · fin_cases x <;> simp
  · rintro ⟨c₀, hc₀, _, _, h⟩
    obtain ⟨p, hp, hpc⟩ := mem_rsCode_iff_eval.mp hc₀
    have hp0 : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp hp)
    have e0 := (h 0 (mem_univ _)).1
    have e1 := (h 1 (mem_univ _)).1
    rw [← hpc, hp0, Polynomial.eval_C] at e0 e1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    exact zero_ne_one (e0.trans e1.symm)

end Controls

/-! ## The extractor's luck, per fold challenge -/

section Luck

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype ρ]

omit [Fintype F] [DecidableEq ι] in
/-- Folding never shrinks the agreement set. -/
theorem agreeSet_subset_agreeSet_fold (O U : Bool × ρ → ι → F) (s : F) :
    agreeSet O U ⊆ agreeSet (fold s O) (fold s U) :=
  (agreeOn_iff_subset_agreeSet _ _ _).mp
    (((agreeOn_iff_subset_agreeSet O U _).mpr subset_rfl).fold s)

omit [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype ρ] in
/-- A fold `(1 − s) a₀ + s a₁ = (1 − s) b₀ + s b₁` of two differing pairs pins `s`. -/
theorem fold_root {a₀ a₁ b₀ b₁ s : F} (hne : ¬ (a₀ = b₀ ∧ a₁ = b₁))
    (h : (1 - s) * a₀ + s * a₁ = (1 - s) * b₀ + s * b₁) :
    s = (a₀ - b₀) / ((a₀ - b₀) - (a₁ - b₁)) := by
  by_cases hc : (a₀ - b₀) - (a₁ - b₁) = 0
  · exfalso
    have h0 : a₀ - b₀ = 0 := by linear_combination h + s * hc
    have h1 : a₁ - b₁ = 0 := by linear_combination h0 - hc
    exact hne ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  · rw [eq_div_iff hc]
    linear_combination (-1 : F) * h

/-- **The luck count**: at most `n` challenges `s` make a column on which `O` and `U` differ agree
after the fold (for each such column some row pair differs, and `(1 − s) D₀ + s D₁ = 0` with
`(D₀, D₁) ≠ 0` has at most one root). -/
theorem card_foldLuck_le (O U : Bool × ρ → ι → F) :
    (univ.filter fun s ↦ ¬ agreeSet (fold s O) (fold s U) ⊆ agreeSet O U).card ≤
      Fintype.card ι := by
  classical
  -- the root of column `x`, read off a row pair `u` that differs at `x`
  let root : ι → F := fun x ↦
    if h : ∃ u, ¬ (O (false, u) x = U (false, u) x ∧ O (true, u) x = U (true, u) x) then
      (O (false, h.choose) x - U (false, h.choose) x) /
        ((O (false, h.choose) x - U (false, h.choose) x) -
          (O (true, h.choose) x - U (true, h.choose) x))
    else 0
  refine (card_le_card (t := univ.image root) fun s hs ↦ ?_).trans
    (card_image_le.trans_eq card_univ)
  obtain ⟨x, hxf, hx⟩ := not_subset.mp (mem_filter.mp hs).2
  have hex : ∃ u, ¬ (O (false, u) x = U (false, u) x ∧ O (true, u) x = U (true, u) x) := by
    by_contra hall
    push Not at hall
    exact hx ((mem_agreeSet O U x).mpr fun ⟨b, u⟩ ↦ by cases b <;> simp [hall u])
  refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
  have hfx := (mem_agreeSet _ _ x).mp hxf hex.choose
  simp only [fold] at hfx
  simp only [root, hex, ↓reduceDIte]
  exact (fold_root hex.choose_spec hfx).symm

omit [Fintype F] [DecidableEq ι] in
/-- Off the luck event the agreement set of the fold is that of the word. -/
theorem agreeSet_fold_eq {O U : Bool × ρ → ι → F} {s : F}
    (hs : agreeSet (fold s O) (fold s U) ⊆ agreeSet O U) :
    agreeSet (fold s O) (fold s U) = agreeSet O U :=
  Finset.Subset.antisymm hs (agreeSet_subset_agreeSet_fold O U s)

end Luck

end LeanVM.Protocol.Whir

end ScopeLvmMcaUd

section ScopeLvmXDec
-- WP-13b: the pure decoder of `C_rec` (BLUEPRINT §6.2 steps 5–6) and its correctness. New on the model of
-- rf-k/submissions/flock-recursive/lean/FRXLevel.lean@8bff272b (`level_decode`: interpolate on the first `k`
-- agreeing positions, then the butterflies) and FRXBaryDefs.lean (`decode_agree`); the proof uses the ported
-- `Lvm.Nb.decode_row` (FR `decode_row`).








-- (GOLF2: 22 declarations that `certified` does not use moved verbatim to `LvmXDecUdOff`, outside its import closure.)

-- ===== merged from `LvmXEnc` (GOLF module merge: `LvmXEnc.lean` is now a stub importing `LvmXDec`) =====
section
-- WP-13b. adapted from rf-k/submissions/flock-recursive/lean@8bff272b, generic over the field:
-- FRRS.lean (sections Generic (`rsCode` part), Bits, Tensor, NovelBasis, Linear, Enc), FRSoundnessCoreTruths.lean
-- (section `Twin`, formerly `FRRSEval`), FRXBaryDefs.lean (sections `Bfly`, `Pure`) and FRXFwd.lean (section
-- `FRXEncB`, generalised from FR's domain `D` to any additive `pt`: `pt_block`, `normW_block`, `fwdRun_block`,
-- `fwdRun_enc`). Namespace `FR` → `Lvm.Nb`. Proofs verbatim except where the generalisation needs it.

/-!
# The novel basis, its encoder, the additive NTT and interpolation (generic)

Over a field `L` of characteristic 2 with a domain `pt : ℕ → L` additive in the bits
(`pt (a xor b) = pt a + pt b`) and injective on `[0, 2^N)`, and an extension `M ⊇ L`:

* `normW pt v = Ŵ_v` (LCH14's normalised subspace polynomial `W_v / W_v(pt 2^v)`,
  `W_v = Π_{a < 2^v} (X − pt a)`), `novelX pt x = X_x = Π_{v ∈ bits x} Ŵ_v`;
* `enc`, `encN`: `Enc_k(c)[j] = Σ_{x<k} c_x X_x(pt j)`, injective for `k ≤ n ≤ 2^N`
  (`enc_injective`); its range is the Reed–Solomon code on `pt` (`encCode_eq_rsCode`);
* `wRow`, `wAt`: the computable table `Ŵ_v(pt 2^i)` (LCH recursion) and `Ŵ_v(pt j)` by additivity
  (`wAt_eq`);
* `coeffsAt` (the inverse additive NTT, top-down) and `bflyRun` (the same, bottom-up in place):
  values on `pt [0, 2^ℓ)` to novel-basis coefficients (`coeffs_spec`, `coeffs_unique`,
  `bflyRun_coeffs`);
* `fwdRun` (the forward additive NTT, in place): `Enc` of a zero-padded message at every position
  (`fwdRun_enc`);
* `interpF` (Lagrange interpolation at `pt`), `interpF_eq`, `decode_row` (interpolate on `2^ℓ`
  agreeing positions, then take coefficients: the message), and the barycentric forms
  `interpF_self`, `interpF_bary`.

lvm's instance (`L = K = BF64`, `pt j = K.ofBits j`, `N = 15`) is in `LvmXDec`.
-/

namespace Lvm.Nb

open Polynomial Finset

section Generic

variable {K : Type*} [Field K] {n : ℕ}

/-- `evalWord x` as a `K`-linear map. -/
noncomputable def evalWordL (x : Fin n → K) : K[X] →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun j => Polynomial.leval (x j)

/-- **The Reed–Solomon code** `RS[K, x, k]`: evaluations at `x` of the polynomials of degree
`< k`. -/
noncomputable def rsCode (x : Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  (degreeLT K k).map (evalWordL x)

variable [DecidableEq K]

/-- Two polynomials of degree `< k` agreeing at `k` distinct points `x j`, `j ∈ S`, are equal. -/
theorem poly_eq_of_agree {x : Fin n → K} (hx : Function.Injective x) {k : ℕ} {p q : K[X]}
    (hp : p.degree < k) (hq : q.degree < k) (S : Finset (Fin n)) (hS : k ≤ S.card)
    (h : ∀ j ∈ S, p.eval (x j) = q.eval (x j)) : p = q := by
  have hS' : (k : WithBot ℕ) ≤ (S.image x).card := by
    rw [card_image_of_injective _ hx]; exact_mod_cast hS
  exact eq_of_degrees_lt_of_eval_finset_eq _ (hp.trans_le hS') (hq.trans_le hS')
    (forall_mem_image.2 h)

end Generic

/-! ## Bit products, `eq` on the bits, the tensor identity -/

section Bits

variable {R : Type*} [CommMonoid R]

/-- `∏_{i<ℓ} (f_i if bit i of j else g_i)`. -/
def bitSel (f g : ℕ → R) (ℓ j : ℕ) : R := ∏ i ∈ range ℓ, if j.testBit i then f i else g i

/-- `∏_{i<ℓ} f_i^{bit_i j}` (spartan-srom's `bitProd`). -/
def bitProd (f : ℕ → R) (ℓ j : ℕ) : R := bitSel f 1 ℓ j

theorem bitSel_succ_lo (f g : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitSel f g (ℓ + 1) j = bitSel f g ℓ j * g ℓ := by
  simp only [bitSel, prod_range_succ, Nat.testBit_lt_two_pow hj, Bool.false_eq_true, ↓reduceIte]

theorem bitSel_succ_hi (f g : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitSel f g (ℓ + 1) (2 ^ ℓ + j) = bitSel f g ℓ j * f ℓ := by
  simp only [bitSel, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj,
    Bool.not_false, ite_true]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hi)]

theorem bitProd_succ_lo (f : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitProd f (ℓ + 1) j = bitProd f ℓ j := by
  simp only [bitProd, bitSel_succ_lo _ _ hj, Pi.one_apply, mul_one]

theorem bitProd_succ_hi (f : ℕ → R) {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    bitProd f (ℓ + 1) (2 ^ ℓ + j) = bitProd f ℓ j * f ℓ := bitSel_succ_hi _ _ hj

/-- Induction on `ℓ` for statements about `j < 2^ℓ`, splitting off the top bit (spartan-srom). -/
theorem bit_induction {P : ℕ → ℕ → Prop} (h0 : P 0 0)
    (hlo : ∀ ℓ j, j < 2 ^ ℓ → P ℓ j → P (ℓ + 1) j)
    (hhi : ∀ ℓ j, j < 2 ^ ℓ → P ℓ j → P (ℓ + 1) (2 ^ ℓ + j)) : ∀ ℓ j, j < 2 ^ ℓ → P ℓ j := by
  intro ℓ
  induction ℓ with
  | zero => intro j hj; rwa [Nat.lt_one_iff.1 hj]
  | succ ℓ ih =>
    intro j hj
    by_cases hlt : j < 2 ^ ℓ
    · exact hlo ℓ j hlt (ih j hlt)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      have : j' < 2 ^ ℓ := by rw [pow_succ] at hj; (clear * - hj; omega)
      exact hhi ℓ j' this (ih j' this)

/-- `bitProd f ℓ j` does not depend on `ℓ` once `j < 2^ℓ`. -/
theorem bitProd_congr (f : ℕ → R) {ℓ ℓ' j : ℕ} (hj : j < 2 ^ ℓ) (hj' : j < 2 ^ ℓ') :
    bitProd f ℓ j = bitProd f ℓ' j := by
  have key : ∀ a b, j < 2 ^ a → a ≤ b → bitProd f b j = bitProd f a j := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      rw [bitProd_succ_lo _ (ha.trans_le (Nat.pow_le_pow_right (by norm_num) hab)), ih]
  rcases le_total ℓ ℓ' with h | h
  · exact (key _ _ hj h).symm
  · exact key _ _ hj' h

end Bits

section Tensor

variable {R : Type*} [CommRing R]

/-- `eq(r, x)` on the bits of `x`, bit `v` of `x` against `r_v` (little-endian):
`∏_{v<ℓ} (r_v if bit v of x else 1 − r_v)`. -/
def eqBits (r : ℕ → R) (ℓ x : ℕ) : R := bitSel r (fun v => 1 - r v) ℓ x

end Tensor

/-! ## The novel basis (LCH14; BLUEPRINT §2.1, Appendix A.1) -/

section NovelBasis

variable {L : Type*} [Field L]

/-- The subspace vanishing polynomial `W_v(X) = ∏_{a < 2^v} (X − pt a)`. -/
noncomputable def subW (pt : ℕ → L) (v : ℕ) : L[X] := ∏ a ∈ range (2 ^ v), (X - C (pt a))

/-- The normalised `Ŵ_v = W_v / W_v(pt (2^v))`. -/
noncomputable def normW (pt : ℕ → L) (v : ℕ) : L[X] :=
  C ((subW pt v).eval (pt (2 ^ v)))⁻¹ * subW pt v

/-- The novel basis polynomial `X_x = ∏_{v ∈ bits x} Ŵ_v`. -/
noncomputable def novelX (pt : ℕ → L) (x : ℕ) : L[X] := bitProd (normW pt) x x

theorem eval_subW (pt : ℕ → L) (v : ℕ) (y : L) :
    (subW pt v).eval y = ∏ a ∈ range (2 ^ v), (y - pt a) := by
  simp only [subW, eval_prod, eval_sub, eval_X, eval_C]

theorem subW_monic (pt : ℕ → L) (v : ℕ) : (subW pt v).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (pt a)

theorem natDegree_subW (pt : ℕ → L) (v : ℕ) : (subW pt v).natDegree = 2 ^ v := by
  rw [subW, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (pt a)]
  simp only [natDegree_sub_C, natDegree_X, sum_const, card_range, smul_eq_mul, mul_one]

variable {pt : ℕ → L} {N : ℕ}

/-- `W_v(pt (2^v)) ≠ 0` for `v < N` when `pt` is injective on `[0, 2^N)`. -/
theorem subW_eval_ne (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v < N) :
    (subW pt v).eval (pt (2 ^ v)) ≠ 0 := by
  have hvN : 2 ^ v < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) hv
  rw [eval_subW, prod_ne_zero_iff]
  intro a ha h
  have := hpt (Set.mem_Iio.2 hvN) (Set.mem_Iio.2 ((mem_range.1 ha).trans hvN)) (sub_eq_zero.1 h)
  exact absurd (mem_range.1 ha) (by (clear * - this; omega))

theorem normW_eval_self (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v < N) :
    (normW pt v).eval (pt (2 ^ v)) = 1 := by
  rw [normW, eval_mul, eval_C, inv_mul_cancel₀ (subW_eval_ne hpt hv)]

/-- `Ŵ_v` vanishes on `pt a`, `a < 2^v`. -/
theorem normW_eval_lt (pt : ℕ → L) {v a : ℕ} (ha : a < 2 ^ v) : (normW pt v).eval (pt a) = 0 := by
  rw [normW, eval_mul, eval_C, eval_subW pt v (pt a), prod_eq_zero (mem_range.2 ha) (sub_self _),
    mul_zero]

theorem normW_natDegree (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v < N) :
    normW pt v ≠ 0 ∧ (normW pt v).natDegree = 2 ^ v := by
  have hc : ((subW pt v).eval (pt (2 ^ v)))⁻¹ ≠ 0 := inv_ne_zero (subW_eval_ne hpt hv)
  refine ⟨mul_ne_zero (C_ne_zero.2 hc) (subW_monic pt v).ne_zero, ?_⟩
  rw [normW, natDegree_C_mul hc, natDegree_subW]

theorem novelX_eq_bitProd (pt : ℕ → L) {ℓ x : ℕ} (hx : x < 2 ^ ℓ) :
    novelX pt x = bitProd (normW pt) ℓ x :=
  bitProd_congr _ Nat.lt_two_pow_self hx

/-- **`novelX_natDegree`**: `X_x ≠ 0` has degree exactly `x` for `x < 2^N`. -/
theorem novelX_natDegree (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {x : ℕ} (hx : x < 2 ^ N) :
    novelX pt x ≠ 0 ∧ (novelX pt x).natDegree = x := by
  rw [novelX_eq_bitProd pt hx]
  have key : ∀ ℓ j, j < 2 ^ ℓ → ℓ ≤ N →
      bitProd (normW pt) ℓ j ≠ 0 ∧ (bitProd (normW pt) ℓ j).natDegree = j := by
    apply bit_induction
    · intro _; simp only [bitProd, bitSel, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, prod_const_one, ne_eq, one_ne_zero, not_false_eq_true, natDegree_one, and_self]
    · intro ℓ j hj ih hℓ; rw [bitProd_succ_lo _ hj]; exact ih (by (clear * - ℓ N x j hℓ; omega))
    · intro ℓ j hj ih hℓ
      obtain ⟨h0, hd⟩ := ih (by (clear * - ℓ N x j hℓ; omega))
      obtain ⟨hW0, hWd⟩ := normW_natDegree hpt (show ℓ < N by omega)
      rw [bitProd_succ_hi _ hj]
      exact ⟨mul_ne_zero h0 hW0, by rw [natDegree_mul h0 hW0, hd, hWd, add_comm]⟩
  exact key N x hx le_rfl

end NovelBasis

/-! ## `W_v` is additive on a subspace domain (`W_linear`) -/

section Linear

variable {L : Type*} [Field L] [CharP L 2] {pt : ℕ → L}

theorem two_pow_add_eq_xor {v a : ℕ} (ha : a < 2 ^ v) : 2 ^ v + a = 2 ^ v ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i v with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp only [h.ne', decide_false, Bool.false_bne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; simp only [Bool.not_false, decide_true, Bool.bne_false]
  · have h1 : 2 ^ v + a < 2 ^ i :=
      calc 2 ^ v + a < 2 ^ v + 2 ^ v := by (clear * - ha; omega)
        _ = 2 ^ (v + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.testBit_lt_two_pow h1,
      Nat.testBit_lt_two_pow (ha.trans (Nat.pow_lt_pow_right (by norm_num) h))]
    simp only [h.ne, decide_false, bne_self_eq_false]

omit [CharP L 2] in
/-- The recursion `W_{v+1}(y) = W_v(y) (W_v(y) − W_v(pt 2^v))`, given the additivity of `W_v`. -/
theorem eval_subW_succ (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) {v : ℕ}
    (hW : ∀ y z, (subW pt v).eval (y + z) = (subW pt v).eval y + (subW pt v).eval z) (y : L) :
    (subW pt (v + 1)).eval y =
      (subW pt v).eval y * ((subW pt v).eval y - (subW pt v).eval (pt (2 ^ v))) := by
  have hsh : (subW pt v).eval y - (subW pt v).eval (pt (2 ^ v)) =
      (subW pt v).eval (y - pt (2 ^ v)) := by
    rw [sub_eq_iff_eq_add, ← hW, sub_add_cancel]
  rw [hsh, eval_subW pt (v + 1) y, eval_subW pt v y, eval_subW pt v (y - pt (2 ^ v)), pow_succ,
    mul_two, prod_range_add]
  congr 1
  refine prod_congr rfl fun a ha => ?_
  rw [two_pow_add_eq_xor (mem_range.1 ha), hadd]
  ring

/-- **`W_linear`** (Appendix A.1): on a domain with `pt (a xor b) = pt a + pt b`, every `W_v` is
additive (a linearised polynomial). -/
theorem subW_add (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (v : ℕ) (y z : L) :
    (subW pt v).eval (y + z) = (subW pt v).eval y + (subW pt v).eval z := by
  induction v generalizing y z with
  | zero =>
    have h0 : pt 0 = 0 := by simpa only [Nat.xor_self, left_eq_add] using hadd 0 0
    simp only [eval_subW, pow_zero, range_one, prod_singleton, h0, sub_zero]
  | succ v ih =>
    rw [eval_subW_succ hadd ih, eval_subW_succ hadd ih, eval_subW_succ hadd ih, ih]
    linear_combination ((subW pt v).eval y * (subW pt v).eval z) * CharTwo.two_eq_zero (R := L)

theorem normW_add (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (v : ℕ) (y z : L) :
    (normW pt v).eval (y + z) = (normW pt v).eval y + (normW pt v).eval z := by
  simp only [normW, eval_mul, eval_C, subW_add hadd, mul_add]

/-- The LCH recursion on normalised values: with `p = pt 2^{v+1}`,
`Ŵ_{v+1}(y) = Ŵ_v(y)(Ŵ_v(y) − 1) / (Ŵ_v(p)(Ŵ_v(p) − 1))`. -/
theorem normW_succ (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) {N : ℕ}
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {v : ℕ} (hv : v + 1 < N) (y : L) :
    (normW pt (v + 1)).eval y =
      (normW pt v).eval y * ((normW pt v).eval y - 1) /
        ((normW pt v).eval (pt (2 ^ (v + 1))) * ((normW pt v).eval (pt (2 ^ (v + 1))) - 1)) := by
  have hc := subW_eval_ne hpt (show v < N by (clear * - hv; omega))
  have hc1 := subW_eval_ne hpt hv
  simp only [normW, eval_mul, eval_C] at hc1 ⊢
  rw [eval_subW_succ hadd (subW_add hadd v), eval_subW_succ hadd (subW_add hadd v)] at *
  set a := (subW pt v).eval y
  set b := (subW pt v).eval (pt (2 ^ (v + 1)))
  set c := (subW pt v).eval (pt (2 ^ v))
  have hb : b * (b - c) ≠ 0 := hc1
  have hb' : c⁻¹ * b * (c⁻¹ * b - 1) ≠ 0 := by
    rw [show c⁻¹ * b * (c⁻¹ * b - 1) = c⁻¹ * c⁻¹ * (b * (b - c)) by field_simp]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hc) (inv_ne_zero hc)) hb
  field_simp

end Linear

/-! ## The encoding `Enc_k` (BLUEPRINT §2.1) -/

section Enc

variable {L M : Type*} [Field L] [Field M] [Algebra L M]

/-- **`Enc_k`**: `Enc_k(c)[j] = Σ_{x<k} c_x X_x(pt j)` for `c ∈ M^k`, `j < n`; the message is the
vector of novel-basis coefficients. -/
noncomputable def enc (pt : ℕ → L) (n k : ℕ) (c : Fin k → M) : Fin n → M :=
  fun j => ∑ x : Fin k, c x * algebraMap L M ((novelX pt x).eval (pt j))

/-- The polynomial `Σ_x c_x X_x ∈ M[X]` that `Enc_k(c)` evaluates. -/
noncomputable def encPoly (pt : ℕ → L) {k : ℕ} (c : Fin k → M) : M[X] :=
  ∑ x : Fin k, C (c x) * (novelX pt x).map (algebraMap L M)

theorem encPoly_eval (pt : ℕ → L) (n k : ℕ) (c : Fin k → M) (j : Fin n) :
    (encPoly pt c).eval (algebraMap L M (pt j)) = enc pt n k c j := by
  simp only [encPoly, enc, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply]

variable {pt : ℕ → L} {N : ℕ}

theorem novelX_map (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {x : ℕ} (hx : x < 2 ^ N) :
    ((novelX pt x).map (algebraMap L M)).natDegree = x ∧
      ((novelX pt x).map (algebraMap L M)).leadingCoeff ≠ 0 := by
  obtain ⟨h0, hd⟩ := novelX_natDegree hpt hx
  refine ⟨by rw [natDegree_map, hd], ?_⟩
  rw [leadingCoeff_map, ne_eq, map_eq_zero, leadingCoeff_eq_zero]
  exact h0

theorem encPoly_mem (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {k : ℕ} (hk : k ≤ 2 ^ N)
    (c : Fin k → M) : encPoly pt c ∈ degreeLT M k := by
  refine sum_mem fun x _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_le_natDegree.trans_lt ?_))
  rw [(novelX_map (M := M) hpt (x.2.trans_le hk)).1]; exact_mod_cast x.2

/-- `Σ_x c_x X_x ≠ 0` for `c ≠ 0`: its coefficient at the top nonzero index `t` is
`c_t · lc(X_t) ≠ 0`. -/
theorem encPoly_ne_zero (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {k : ℕ} (hk : k ≤ 2 ^ N)
    {c : Fin k → M} (h : c ≠ 0) : encPoly pt c ≠ 0 := by
  classical
  have hne : (univ.filter fun x => c x ≠ 0).Nonempty := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h; exact ⟨x, by simpa only [ne_eq, mem_filter, mem_univ, true_and, Pi.zero_apply] using hx⟩
  set t := (univ.filter fun x => c x ≠ 0).max' hne
  have ht : c t ≠ 0 := by simpa only [ne_eq, mem_filter, mem_univ, true_and] using (univ.filter fun x => c x ≠ 0).max'_mem hne
  intro h0
  have hc := congrArg (fun p => p.coeff t) h0
  simp only [encPoly, finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
  rw [sum_eq_single t] at hc
  · obtain ⟨hdeg, hlc⟩ := novelX_map (M := M) hpt (t.2.trans_le hk)
    rw [leadingCoeff, hdeg] at hlc
    exact mul_ne_zero ht hlc hc
  · intro x _ hxt
    by_cases hx : c x = 0
    · simp only [hx, coeff_map, zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by
      rw [(novelX_map (M := M) hpt (x.2.trans_le hk)).1]
      exact (le_max' _ x (by simpa only [ne_eq, mem_filter, mem_univ, true_and] using hx)).lt_of_ne hxt), mul_zero]
  · simp only [mem_univ, not_true_eq_false, coeff_map, mul_eq_zero, map_eq_zero, IsEmpty.forall_iff]

/-- **`enc_injective`** (`coeffs_of_values` is well defined): with `k ≤ n` points, `Enc_k` is
injective, so a codeword has one message. -/
theorem enc_injective (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {n k : ℕ} (hk : k ≤ 2 ^ N)
    (hn : n ≤ 2 ^ N) (hkn : k ≤ n) : Function.Injective (enc (M := M) pt n k) := by
  classical
  intro c c' h
  by_contra hne
  apply encPoly_ne_zero hpt hk (sub_ne_zero.2 hne)
  have hinj : Function.Injective fun j : Fin n => algebraMap L M (pt j) := fun a b e =>
    Fin.ext (hpt (Set.mem_Iio.2 (a.2.trans_le hn)) (Set.mem_Iio.2 (b.2.trans_le hn))
      ((algebraMap L M).injective e))
  have hc := poly_eq_of_agree hinj (mem_degreeLT.1 (encPoly_mem hpt hk c))
    (mem_degreeLT.1 (encPoly_mem hpt hk c')) univ (by simpa only [card_univ, Fintype.card_fin] using hkn) fun j _ => by
      rw [encPoly_eval pt n k, encPoly_eval pt n k, h]
  rw [show encPoly pt (c - c') = encPoly pt c - encPoly pt c' by
    simp only [encPoly, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib], hc, sub_self]

end Enc
section Twin

variable {L : Type*} [Field L]

/-- **The basis table row** `v`: `(Ŵ_v(pt 2^i))_{i<N}`, by the LCH recursion on values. -/
def wRow (pt : ℕ → L) (N : ℕ) : ℕ → List L
  | 0 => (List.range N).map fun i => (pt (2 ^ i) - pt 0) / (pt 1 - pt 0)
  | v + 1 =>
    let r := wRow pt N v
    let b := r.getD (v + 1) 0
    r.map fun a => a * (a - 1) / (b * (b - 1))

/-- **`Ŵ_v(pt j)`** from the table: the sum over the set bits `i` of `j` of `Ŵ_v(pt 2^i)`. -/
def wAt (pt : ℕ → L) (N v j : ℕ) : L :=
  ∑ i ∈ range N, if j.testBit i then (wRow pt N v).getD i 0 else 0

theorem wRow_length (pt : ℕ → L) (N : ℕ) : ∀ v, (wRow pt N v).length = N
  | 0 => by simp only [wRow, List.length_map, List.length_range]
  | v + 1 => by simp only [wRow, List.getD_eq_getElem?_getD, List.length_map, wRow_length pt N v]

theorem normW_zero_eval (pt : ℕ → L) (y : L) :
    (normW pt 0).eval y = (y - pt 0) / (pt 1 - pt 0) := by
  simp only [normW, pow_zero, eval_subW, range_one, prod_singleton, mul_comm, eval_mul, eval_C, div_eq_mul_inv]

variable [CharP L 2] {pt : ℕ → L} {N : ℕ}

/-- The table holds the values of `Ŵ_v` at the basis points. -/
theorem wRow_spec (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ v, v < N → ∀ i, i < N → (wRow pt N v).getD i 0 = (normW pt v).eval (pt (2 ^ i)) := by
  intro v
  induction v with
  | zero =>
    intro _ i hi
    simp only [wRow, List.getD_eq_getElem?_getD, List.length_map, List.length_range, hi, getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some, normW_zero_eval]
  | succ v ih =>
    intro hv i hi
    have hlen := wRow_length pt N v
    rw [wRow, List.getD_eq_getElem _ _ (by simpa only [List.getD_eq_getElem?_getD, List.length_map, hlen]), List.getElem_map,
      ← List.getD_eq_getElem _ 0, ih (by omega) i hi, ih (by omega) (v + 1) hv,
      normW_succ hadd hpt hv]

omit [CharP L 2] in
/-- `pt j` is the sum of `pt 2^i` over the set bits `i` of `j < 2^ℓ`. -/
theorem pt_bits (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) :
    ∀ ℓ j, j < 2 ^ ℓ → pt j = ∑ i ∈ range ℓ, if j.testBit i then pt (2 ^ i) else 0 := by
  have h0 : pt 0 = 0 := by simpa only [Nat.xor_self, left_eq_add] using hadd 0 0
  apply bit_induction
  · simp only [h0, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  · intro ℓ j hj ih
    rw [sum_range_succ, Nat.testBit_lt_two_pow hj, ih]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  · intro ℓ j hj ih
    rw [two_pow_add_eq_xor hj, hadd, ← two_pow_add_eq_xor hj, sum_range_succ,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj, ih]
    simp only [Bool.not_false, ite_true]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hi)]

theorem normW_eval_sum (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (v : ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → L) :
    (normW pt v).eval (∑ i ∈ s, g i) = ∑ i ∈ s, (normW pt v).eval (g i) := by
  classical
  have h0 : (normW pt v).eval 0 = 0 := by simpa only [add_zero, left_eq_add] using normW_add hadd v 0 0
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, h0]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, normW_add hadd, ih]

/-- **`wAt_eq`**: the table value is `Ŵ_v(pt j)` (`v < N`, `j < 2^N`). -/
theorem wAt_eq (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b) (hpt : Set.InjOn pt (Set.Iio (2 ^ N)))
    {v j : ℕ} (hv : v < N) (hj : j < 2 ^ N) : wAt pt N v j = (normW pt v).eval (pt j) := by
  rw [pt_bits hadd N j hj, normW_eval_sum hadd, wAt]
  refine sum_congr rfl fun i hi => ?_
  split_ifs
  · exact wRow_spec hadd hpt v hv i (mem_range.1 hi)
  · simpa only [sum_const, card_empty, zero_nsmul, sum_const_zero] using (normW_eval_sum hadd v (∅ : Finset ℕ) fun _ => (0 : L)).symm

variable {M : Type*} [Field M] [Algebra L M]

/-! ## Values to coefficients, interpolation (S-D2; BLUEPRINT §6.2) -/

/-- `Enc` as a word indexed by `ℕ`: `encN pt c j = Σ_x c_x X_x(pt j)` (`enc pt n k c j` for
`j < n`, `enc_eq_encN`). -/
noncomputable def encN (pt : ℕ → L) {k : ℕ} (c : Fin k → M) (j : ℕ) : M :=
  ∑ x : Fin k, c x * algebraMap L M ((novelX pt x).eval (pt j))

omit [CharP L 2] in
theorem enc_eq_encN (pt : ℕ → L) {n k : ℕ} (c : Fin k → M) (j : Fin n) :
    enc pt n k c j = encN pt c j := rfl

omit [CharP L 2] in
theorem novelX_two_pow_add (pt : ℕ → L) {ℓ x : ℕ} (hx : x < 2 ^ ℓ) :
    novelX pt (2 ^ ℓ + x) = novelX pt x * normW pt ℓ := by
  rw [novelX_eq_bitProd pt (show 2 ^ ℓ + x < 2 ^ (ℓ + 1) by rw [pow_succ]; (clear * - ℓ x hx; omega)),
    bitProd_succ_hi _ hx, ← novelX_eq_bitProd pt hx]

/-- **The inverse additive NTT** on the coset `pt s + pt [0, 2^ℓ)`: from the values `y j` at
`pt (s + j)`, `j < 2^ℓ`, the novel-basis coefficients (`coeffsAt_spec`). One level: with
`α = Ŵ_ℓ(pt s)`, the halves give `u = c_lo + α c_hi` and `w = c_lo + (α + 1) c_hi`. -/
def coeffsAt (pt : ℕ → L) (N : ℕ) : ℕ → ℕ → (ℕ → M) → ℕ → M
  | 0, _, y => y
  | ℓ + 1, s, y => fun x =>
    let u := coeffsAt pt N ℓ s y
    let w := coeffsAt pt N ℓ (s + 2 ^ ℓ) fun j => y (2 ^ ℓ + j)
    let α := algebraMap L M (wAt pt N ℓ s)
    if x < 2 ^ ℓ then u x - α * (w x - u x) else w (x - 2 ^ ℓ) - u (x - 2 ^ ℓ)

omit [CharP L 2] in
theorem sum_novel_succ (pt : ℕ → L) (ℓ : ℕ) (c : ℕ → M) (P : L) :
    ∑ x ∈ range (2 ^ (ℓ + 1)), c x * algebraMap L M ((novelX pt x).eval P) =
      ∑ x ∈ range (2 ^ ℓ), (c x + c (2 ^ ℓ + x) * algebraMap L M ((normW pt ℓ).eval P)) *
        algebraMap L M ((novelX pt x).eval P) := by
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [novelX_two_pow_add pt (mem_range.1 hx), eval_mul, map_mul]
  ring

/-- **`coeffsAt_spec`**: on a coset `pt s + pt [0, 2^ℓ)` (`pt (s + j) = pt s + pt j`), the
coefficients reproduce the values. -/
theorem coeffsAt_spec (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ ℓ s (y : ℕ → M), ℓ ≤ N → s + 2 ^ ℓ ≤ 2 ^ N → (∀ j < 2 ^ ℓ, pt (s + j) = pt s + pt j) →
      ∀ j < 2 ^ ℓ, ∑ x ∈ range (2 ^ ℓ),
        coeffsAt pt N ℓ s y x * algebraMap L M ((novelX pt x).eval (pt (s + j))) = y j := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro s y _ _ _ j hj
    obtain rfl : j = 0 := by simpa only [pow_zero, Order.lt_one_iff] using hj
    simp only [pow_zero, range_one, coeffsAt, add_zero, novelX, bitProd, bitSel, Pi.one_apply, sum_singleton, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, prod_const_one, eval_one, map_one, mul_one]
  | succ ℓ ih =>
    intro s y hN hs H j hj
    have hsN : s < 2 ^ N := by have := Nat.one_le_two_pow (n := ℓ + 1); (clear * - hs this; omega)
    have hα : (normW pt ℓ).eval (pt s) = wAt pt N ℓ s := (wAt_eq hadd hpt (by (clear * - hN; omega)) hsN).symm
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ]; ring
    have hW : ∀ i < 2 ^ ℓ, (normW pt ℓ).eval (pt i) = 0 := fun i hi => normW_eval_lt pt hi
    have hup : ∀ j' < 2 ^ ℓ, pt (2 ^ ℓ + j') = pt (2 ^ ℓ) + pt j' := fun j' h' => by
      rw [two_pow_add_eq_xor h', hadd]
    rw [sum_novel_succ]
    simp only [coeffsAt]
    by_cases hlo : j < 2 ^ ℓ
    · rw [H j (by (clear * - hj; omega)), normW_add hadd, hW j hlo, add_zero, hα, ← H j (by (clear * - hj; omega))]
      rw [← ih s y (by (clear * - hN; omega)) (by (clear * - hs hsN; omega)) (fun i hi => H i (by (clear * - hj hi; omega))) j hlo]
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      simp only [hx', ite_true, show ¬ (2 ^ ℓ + x < 2 ^ ℓ) from Nat.not_lt.2 (Nat.le_add_right _ _), ite_false,
        Nat.add_sub_cancel_left]
      ring
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlo)
      have hj' : j' < 2 ^ ℓ := by (clear * - hj; omega)
      have hP : pt (s + (2 ^ ℓ + j')) = pt (s + 2 ^ ℓ + j') := by rw [Nat.add_assoc]
      have H' : ∀ i < 2 ^ ℓ, pt (s + 2 ^ ℓ + i) = pt (s + 2 ^ ℓ) + pt i := fun i hi => by
        rw [Nat.add_assoc, H _ (by (clear * - hi; omega)), H _ (by (clear * - hi; omega)), hup i hi, add_assoc]
      have hWv : (normW pt ℓ).eval (pt (s + (2 ^ ℓ + j'))) = wAt pt N ℓ s + 1 := by
        rw [H _ (by (clear * - hj; omega)), normW_add hadd, hup j' hj', normW_add hadd, hW j' hj',
          normW_eval_self hpt (by (clear * - hN; omega)), add_zero, hα]
      rw [hWv, hP]
      rw [← ih (s + 2 ^ ℓ) (fun i => y (2 ^ ℓ + i)) (by (clear * - hN; omega)) (by (clear * - hs; omega)) H' j' hj']
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      simp only [hx', ite_true, show ¬ (2 ^ ℓ + x < 2 ^ ℓ) from Nat.not_lt.2 (Nat.le_add_right _ _), ite_false,
        Nat.add_sub_cancel_left, map_add, map_one]
      ring

/-- **`coeffs_of_values`**: the novel-basis message of the codeword whose values on
`pt 0, …, pt (2^ℓ − 1)` are `y` (the inverse additive NTT, `O(ℓ 2^ℓ)` butterflies). -/
def coeffsOfValues (pt : ℕ → L) (N ℓ : ℕ) (y : ℕ → M) : Fin (2 ^ ℓ) → M :=
  fun x => coeffsAt pt N ℓ 0 y x

/-- **`coeffs_spec`**: `Enc(coeffs_of_values y)` takes the values `y` on `pt [0, 2^ℓ)`. -/
theorem coeffs_spec (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ : ℕ} (hℓ : ℓ ≤ N) (y : ℕ → M) {j : ℕ}
    (hj : j < 2 ^ ℓ) : encN pt (coeffsOfValues pt N ℓ y) j = y j := by
  have h0 : pt 0 = 0 := by simpa only [Nat.xor_self, left_eq_add] using hadd 0 0
  have := coeffsAt_spec hadd hpt ℓ 0 y hℓ (by simpa only [zero_add] using Nat.pow_le_pow_right two_pos hℓ)
    (fun i _ => by simp only [zero_add, h0]) j hj
  rw [zero_add] at this
  rw [encN, ← this]
  exact Fin.sum_univ_eq_sum_range (fun x => coeffsAt pt N ℓ 0 y x *
    algebraMap L M ((novelX pt x).eval (pt j))) _

/-- The message is determined by the values on `pt [0, 2^ℓ)`: `coeffs_of_values` inverts
`Enc`. -/
theorem coeffs_unique (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ : ℕ} (hℓ : ℓ ≤ N) (y : ℕ → M)
    (c : Fin (2 ^ ℓ) → M) (hc : ∀ j < 2 ^ ℓ, encN pt c j = y j) :
    coeffsOfValues pt N ℓ y = c := by
  have hk : 2 ^ ℓ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos hℓ
  refine enc_injective (n := 2 ^ ℓ) hpt hk hk le_rfl (funext fun j => ?_)
  rw [enc_eq_encN, enc_eq_encN, coeffs_spec hadd hpt hℓ y j.2, hc j j.2]

/-- **`interpF`**: Lagrange interpolation through the values `y i` at `pt i`, `i ∈ J`, evaluated at
`pt j`: `Σ_{i∈J} y_i ∏_{m ∈ J∖i} (pt j − pt m)/(pt i − pt m)`. -/
def interpF (pt : ℕ → L) (J : Finset ℕ) (y : ℕ → M) (j : ℕ) : M :=
  ∑ i ∈ J, y i * ∏ m ∈ J.erase i,
    (algebraMap L M (pt j) - algebraMap L M (pt m)) /
      (algebraMap L M (pt i) - algebraMap L M (pt m))

omit [CharP L 2] in
theorem interpF_congr (pt : ℕ → L) (J : Finset ℕ) {y y' : ℕ → M} (h : ∀ i ∈ J, y i = y' i)
    (j : ℕ) : interpF pt J y j = interpF pt J y' j :=
  sum_congr rfl fun i hi => by rw [h i hi]

omit [CharP L 2] in
/-- **`interpF_eq`**: on distinct points, `interpF` evaluates every polynomial of degree `< |J|`
from its values on `J`. -/
theorem interpF_eq {pt : ℕ → L} {J : Finset ℕ} (hJ : Set.InjOn pt J) {p : M[X]}
    (hp : p.degree < J.card) (j : ℕ) :
    interpF pt J (fun i => p.eval (algebraMap L M (pt i))) j = p.eval (algebraMap L M (pt j)) := by
  have hv : Set.InjOn (fun i => algebraMap L M (pt i)) J := fun a ha b hb h =>
    hJ ha hb ((algebraMap L M).injective h)
  conv_rhs => rw [Lagrange.eq_interpolate hv hp]
  simp only [interpF, div_eq_inv_mul, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]

/-- **Erasure decoding of a row** (BLUEPRINT §6.2): if the word `u` agrees with `Enc(c)` on a set
`J` of `2^ℓ` distinct points, interpolating on `J` and taking coefficients returns `c`. -/
theorem decode_row (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ : ℕ} (hℓ : ℓ ≤ N) {J : Finset ℕ}
    (hJ : Set.InjOn pt J) (hJc : J.card = 2 ^ ℓ) (c : Fin (2 ^ ℓ) → M) (u : ℕ → M)
    (hu : ∀ i ∈ J, u i = encN pt c i) :
    coeffsOfValues pt N ℓ (interpF pt J u) = c := by
  refine coeffs_unique hadd hpt hℓ _ c fun j _ => ?_
  have hdeg : (encPoly pt c).degree < J.card := by
    rw [hJc]; exact mem_degreeLT.1 (encPoly_mem hpt (Nat.pow_le_pow_right two_pos hℓ) c)
  have he : ∀ i, encN pt c i = (encPoly pt c).eval (algebraMap L M (pt i)) := fun i =>
    (encPoly_eval pt (i + 1) _ c ⟨i, Nat.lt_succ_self i⟩).symm
  rw [interpF_congr pt J hu, funext he, interpF_eq hJ hdeg]

end Twin
section Bfly

variable {L : Type*} [Field L] {M : Type*} [Field M] [Algebra L M]

/-- **One butterfly level** `l`: in each block of `2^(l+1)` at `base`, the halves' coefficients
`u` (low) and `w` (high) merge into `u − α (w − u)` (low) and `w − u` (high), with
`α = Ŵ_l(pt (s₀ + base))` (`coeffsAt`'s step). -/
def bflyLevel (pt : ℕ → L) (N s0 l : ℕ) (A : ℕ → M) (i : ℕ) : M :=
  let base := i / 2 ^ (l + 1) * 2 ^ (l + 1)
  let x := i % 2 ^ (l + 1)
  let u := A (base + x % 2 ^ l)
  let w := A (base + 2 ^ l + x % 2 ^ l)
  let α := algebraMap L M (wAt pt N l (s0 + base))
  if x < 2 ^ l then u - α * (w - u) else w - u

/-- **The iteration**: levels `0, …, ℓ − 1`. -/
def bflyRun (pt : ℕ → L) (N s0 : ℕ) : ℕ → (ℕ → M) → ℕ → M
  | 0, A => A
  | l + 1, A => bflyLevel pt N s0 l (bflyRun pt N s0 l A)

/-- **The block invariant**: after `l` levels, block `b` holds `coeffsAt` of its coset. -/
theorem bflyRun_block (pt : ℕ → L) (N s0 : ℕ) (y : ℕ → M) :
    ∀ l b x, x < 2 ^ l → bflyRun pt N s0 l y (b * 2 ^ l + x) =
      coeffsAt pt N l (s0 + b * 2 ^ l) (fun j => y (b * 2 ^ l + j)) x := by
  intro l
  induction l with
  | zero =>
    intro b x hx
    obtain rfl : x = 0 := by simpa only [pow_zero, Order.lt_one_iff] using hx
    simp only [bflyRun, pow_zero, mul_one, add_zero, coeffsAt]
  | succ l ih =>
    intro b x hx
    have hp : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ l := by positivity
    have hdiv : (b * 2 ^ (l + 1) + x) / 2 ^ (l + 1) = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx,
        Nat.zero_add]
    have hmod : (b * 2 ^ (l + 1) + x) % 2 ^ (l + 1) = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hu := ih (2 * b) (x % 2 ^ l) (Nat.mod_lt _ hpos)
    have hw := ih (2 * b + 1) (x % 2 ^ l) (Nat.mod_lt _ hpos)
    have e1 : 2 * b * 2 ^ l = b * 2 ^ (l + 1) := by rw [hp]; ring
    have e2 : (2 * b + 1) * 2 ^ l = b * 2 ^ (l + 1) + 2 ^ l := by rw [hp]; ring
    rw [e1] at hu
    rw [e2] at hw
    simp only [bflyRun, bflyLevel, hdiv, hmod, coeffsAt]
    rw [hu, hw]
    have hY : (fun j => y (b * 2 ^ (l + 1) + 2 ^ l + j)) =
        fun j => (fun j => y (b * 2 ^ (l + 1) + j)) (2 ^ l + j) := by
      funext j; rw [Nat.add_assoc]
    rw [hY, ← Nat.add_assoc]
    by_cases hx' : x < 2 ^ l
    · rw [if_pos hx', if_pos hx', Nat.mod_eq_of_lt hx']
    · rw [if_neg hx', if_neg hx', show x % 2 ^ l = x - 2 ^ l by
        rw [Nat.mod_eq_sub_mod (by (clear * - hmod e2 hx'; omega)), Nat.mod_eq_of_lt (by (clear * - hx hmod e2 hx'; omega))]]

/-- **The iteration is `coeffsAt`** on the array's first `2^ℓ` entries. -/
theorem bflyRun_eq (pt : ℕ → L) (N s0 ℓ : ℕ) (y : ℕ → M) {i : ℕ} (hi : i < 2 ^ ℓ) :
    bflyRun pt N s0 ℓ y i = coeffsAt pt N ℓ s0 y i := by
  simpa only [zero_mul, zero_add, add_zero] using bflyRun_block pt N s0 y ℓ 0 i hi

end Bfly

/-! ## The pure form -/

section Pure

variable {L : Type*} [Field L] {M : Type*} [Field M] [Algebra L M]

/-- **On `J`, the interpolation returns the value.** -/
theorem interpF_self {pt : ℕ → L} {J : Finset ℕ} (hJ : Set.InjOn pt J) (y : ℕ → M) {s : ℕ}
    (hs : s ∈ J) : interpF pt J y s = y s := by
  unfold interpF
  rw [Finset.sum_eq_single s]
  · rw [Finset.prod_eq_one, mul_one]
    intro m hm
    obtain ⟨hne, hmJ⟩ := Finset.mem_erase.1 hm
    have : algebraMap L M (pt s) - algebraMap L M (pt m) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hne (hJ hmJ hs ((algebraMap L M).injective h).symm)
    exact div_self this
  · intro i hi hne
    rw [Finset.prod_eq_zero (i := s) (Finset.mem_erase.2 ⟨Ne.symm hne, hs⟩) (by simp only [sub_self, zero_div]), mul_zero]
  · intro h; exact absurd hs h

/-- **Off `J`, the interpolation is barycentric**: `ℓ(s) · Σ_i y i · w_i (pt s − pt i)⁻¹`. -/
theorem interpF_bary {pt : ℕ → L} {J : Finset ℕ} {s : ℕ} (hs : ∀ m ∈ J, pt s ≠ pt m)
    (y : ℕ → M) :
    interpF pt J y s = algebraMap L M (∏ m ∈ J, (pt s - pt m)) *
      ∑ i ∈ J, y i * algebraMap L M ((∏ m ∈ J.erase i, (pt i - pt m))⁻¹ * (pt s - pt i)⁻¹) := by
  unfold interpF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hsi : pt s - pt i ≠ 0 := sub_ne_zero.2 (hs i hi)
  have hl : ∏ m ∈ J, (pt s - pt m) = (pt s - pt i) * ∏ m ∈ J.erase i, (pt s - pt m) :=
    (Finset.mul_prod_erase J (fun m => pt s - pt m) hi).symm
  have e : ∏ m ∈ J.erase i, (algebraMap L M (pt s) - algebraMap L M (pt m)) /
      (algebraMap L M (pt i) - algebraMap L M (pt m)) =
      algebraMap L M (∏ m ∈ J.erase i, (pt s - pt m) / (pt i - pt m)) := by
    rw [map_prod]; simp only [prod_div_distrib, map_div₀, map_sub]
  rw [e, Finset.prod_div_distrib, hl]
  rw [mul_left_comm, ← map_mul]
  congr 2
  field_simp

end Pure

/-- `b·2^k + j = b·2^k ⊕ j` for `j < 2^k`. -/
theorem mul_two_pow_add_eq_xor {b k j : ℕ} (hj : j < 2 ^ k) : b * 2 ^ k + j = b * 2 ^ k ^^^ j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases h : i < k
  · simp only [h, ↓reduceIte, ge_iff_le, show ¬(k ≤ i) by (clear * - h; omega), decide_false, Bool.false_and, Bool.false_bne]
  · rw [if_neg h, Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by norm_num)
      (by (clear * - h; omega))))]
    simp only [ge_iff_le, show k ≤ i by (clear * - h; omega), decide_true, Bool.true_and, Bool.bne_false]

/-- `pt` is additive on an aligned block: `pt (b·2^k + j) = pt (b·2^k) + pt j` (`j < 2^k`). -/
theorem pt_block {L : Type*} [Field L] {pt : ℕ → L} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    {b k j : ℕ} (hj : j < 2 ^ k) : pt (b * 2 ^ k + j) = pt (b * 2 ^ k) + pt j := by
  rw [mul_two_pow_add_eq_xor hj, hadd]

section Fwd

variable {L : Type*} [Field L] [CharP L 2] {M : Type*} [Field M] [Algebra L M]

/-- **One forward level** `l`: in each block of `2^(l+1)` at `base`, the halves `u` (low) and
`w` (high) become `u + α w` (low) and `u + α w + w` (high), `α = Ŵ_l(pt base)` (`bflyLevel`'s
inverse). -/
def fwdLevel (pt : ℕ → L) (N : ℕ) (l : ℕ) (A : ℕ → M) (i : ℕ) : M :=
  let base := i / 2 ^ (l + 1) * 2 ^ (l + 1)
  let x := i % 2 ^ (l + 1)
  let u := A (base + x % 2 ^ l)
  let w := A (base + 2 ^ l + x % 2 ^ l)
  let α := algebraMap L M (wAt pt N l base)
  if x < 2 ^ l then u + α * w else u + α * w + w

/-- **The forward iteration**: levels `ℓ − 1, ℓ − 2, …, 0`. -/
def fwdRun (pt : ℕ → L) (N : ℕ) : ℕ → (ℕ → M) → ℕ → M
  | 0, A => A
  | l + 1, A => fwdRun pt N l (fwdLevel pt N l A)

/-- `Ŵ_ℓ` on the block `b` of size `2^(ℓ+1)`: `Ŵ_ℓ(pt(b·2^(ℓ+1) + j))` is `α` on the low half
and `α + 1` on the high half. -/
theorem normW_block {pt : ℕ → L} {N : ℕ} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {ℓ b j : ℕ} (hN : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ N)
    (hj : j < 2 ^ (ℓ + 1)) :
    (normW pt ℓ).eval (pt (b * 2 ^ (ℓ + 1) + j)) =
      wAt pt N ℓ (b * 2 ^ (ℓ + 1)) + if j < 2 ^ ℓ then 0 else 1 := by
  have hℓ : ℓ < N := by
    by_contra h
    have : 2 ^ (N + 1) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (by (clear * - h; omega))
    have h2 : 2 ^ (ℓ + 1) ≤ (b + 1) * 2 ^ (ℓ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    have h3 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N)
    (clear * - hN this h2 h3; omega)
  have hb : b * 2 ^ (ℓ + 1) < 2 ^ N := by
    have : 0 < 2 ^ (ℓ + 1) := by positivity
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) this) hN
  rw [pt_block hadd hj, normW_add hadd, wAt_eq hadd hpt hℓ hb]
  congr 1
  split_ifs with h
  · exact normW_eval_lt pt h
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [two_pow_add_eq_xor (show j' < 2 ^ ℓ by (clear * - hj; omega)), hadd, normW_add hadd,
      normW_eval_lt pt (show j' < 2 ^ ℓ by (clear * - hj; omega)), add_zero]
    exact normW_eval_self hpt hℓ

/-- **The block invariant**: after the levels `ℓ − 1, …, 0`, position `j` of block `b` holds the
value at `pt(b·2^ℓ + j)` of the block's coefficients. -/
theorem fwdRun_block {pt : ℕ → L} {N : ℕ} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ (ℓ : ℕ) (A : ℕ → M) (b j : ℕ), j < 2 ^ ℓ → (b + 1) * 2 ^ ℓ ≤ 2 ^ N →
    fwdRun pt N ℓ A (b * 2 ^ ℓ + j) = ∑ x ∈ range (2 ^ ℓ),
      A (b * 2 ^ ℓ + x) * algebraMap L M ((novelX pt x).eval (pt (b * 2 ^ ℓ + j))) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro A b j hj _
    obtain rfl : j = 0 := by simpa only [pow_zero, Order.lt_one_iff] using hj
    simp only [fwdRun, pow_zero, mul_one, add_zero, range_one, novelX, bitProd, bitSel, Pi.one_apply, sum_singleton, range_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, prod_const_one, eval_one, map_one]
  | succ ℓ ih =>
    intro A b j hj hN
    have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ ℓ := by positivity
    -- the level's value at the two halves
    have hval : ∀ x < 2 ^ ℓ, ∀ e < 2, fwdLevel pt N ℓ A ((2 * b + e) * 2 ^ ℓ + x) =
        A (b * 2 ^ (ℓ + 1) + x) + algebraMap L M (wAt pt N ℓ (b * 2 ^ (ℓ + 1))) *
          A (b * 2 ^ (ℓ + 1) + 2 ^ ℓ + x) + if e = 0 then 0 else A (b * 2 ^ (ℓ + 1) + 2 ^ ℓ + x) := by
      intro x hx e he
      have hi : (2 * b + e) * 2 ^ ℓ + x = b * 2 ^ (ℓ + 1) + (e * 2 ^ ℓ + x) := by rw [hp]; ring
      have hlt : e * 2 ^ ℓ + x < 2 ^ (ℓ + 1) := by
        rw [hp]; interval_cases e <;> (clear * - hx hi; omega)
      have hdiv : (b * 2 ^ (ℓ + 1) + (e * 2 ^ ℓ + x)) / 2 ^ (ℓ + 1) = b := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
          Nat.zero_add]
      have hmod : (b * 2 ^ (ℓ + 1) + (e * 2 ^ ℓ + x)) % 2 ^ (ℓ + 1) = e * 2 ^ ℓ + x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hxm : (e * 2 ^ ℓ + x) % 2 ^ ℓ = x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      rw [hi, fwdLevel]
      simp only [hdiv, hmod, hxm]
      interval_cases e
      · simp only [zero_mul, zero_add, hx, ↓reduceIte, add_zero]
      · rw [if_neg (by (clear * - hi hmod hxm; omega)), if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))]
    -- the target, split by the top coefficient bit
    have hN' : (2 * b + 1 + 1) * 2 ^ ℓ ≤ 2 ^ N := by
      have : (2 * b + 1 + 1) * 2 ^ ℓ = (b + 1) * 2 ^ (ℓ + 1) := by rw [hp]; ring
      (clear * - hN this; omega)
    have key : ∀ e < 2, ∀ j' < 2 ^ ℓ, j = e * 2 ^ ℓ + j' →
        fwdRun pt N (ℓ + 1) A (b * 2 ^ (ℓ + 1) + j) = ∑ x ∈ range (2 ^ (ℓ + 1)),
          A (b * 2 ^ (ℓ + 1) + x) * algebraMap L M ((novelX pt x).eval (pt (b * 2 ^ (ℓ + 1) + j))) := by
      intro e he j' hj' hjj
      have hpos2 : b * 2 ^ (ℓ + 1) + j = (2 * b + e) * 2 ^ ℓ + j' := by rw [hjj, hp]; ring
      rw [fwdRun, hpos2, ih (fwdLevel pt N ℓ A) (2 * b + e) j' hj' (by
        have : (2 * b + e + 1) * 2 ^ ℓ ≤ (2 * b + 1 + 1) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ (by (clear * - he; omega))
        (clear * - hN' this; omega))]
      rw [← hpos2, sum_novel_succ, normW_block hadd hpt (by rwa [show (b + 1) * 2 ^ (ℓ + 1) =
        (2 * b + 1 + 1) * 2 ^ ℓ by rw [hp]; ring]) hj]
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      rw [hval x hx' e he]
      have hjlt : (j < 2 ^ ℓ) ↔ e = 0 := by
        constructor
        · intro h; by_contra h'; have : e = 1 := by (clear * - he h'; omega)
          subst this; (clear * - h hjj; omega)
        · intro h; subst h; (clear * - hj' hjj; omega)
      by_cases h0 : e = 0
      · rw [if_pos h0, if_pos (hjlt.2 h0), Nat.add_assoc, add_zero, add_zero]; ring
      · rw [if_neg h0, if_neg (fun h => h0 (hjlt.1 h)), Nat.add_assoc, map_add, map_one]; ring
    by_cases hlo : j < 2 ^ ℓ
    · exact key 0 (by norm_num) j hlo (by ring)
    · exact key 1 (by norm_num) (j - 2 ^ ℓ) (by rw [hp] at hj; (clear * - hj hlo; omega)) (by (clear * - hlo; omega))

/-- **The forward run is `Enc`**: on a message `c` of `2^m` coefficients zero-padded to `2^n`
(`m ≤ n ≤ N`), the `n` forward levels give `encN pt c j` at every position `j < 2^n`. -/
theorem fwdRun_enc {pt : ℕ → L} {N : ℕ} (hadd : ∀ a b, pt (a ^^^ b) = pt a + pt b)
    (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
    (c : Fin (2 ^ m) → M)
    (A : ℕ → M) (hA : ∀ x, A x = if h : x < 2 ^ m then c ⟨x, h⟩ else 0) {j : ℕ} (hj : j < 2 ^ n) :
    fwdRun pt N n A j = encN pt c j := by
  have hnN : 2 ^ n ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hn
  have hN : (0 + 1) * 2 ^ n ≤ 2 ^ N := by (clear * - hnN; omega)
  have h := fwdRun_block hadd hpt n A 0 j hj hN
  simp only [Nat.zero_mul, Nat.zero_add] at h
  have hm : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
  rw [h, encN, ← sum_range_add_sum_Ico _ hm, sum_eq_zero (s := Ico _ _) (fun x hx => by
      rw [hA x, dif_neg (by have := (mem_Ico.1 hx).1; (clear * - this; omega)), zero_mul]), add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun x => A x * algebraMap L M ((novelX pt x).eval (pt j)))]
  exact sum_congr rfl fun x _ => by rw [hA x, dif_pos x.2]

end Fwd

end Lvm.Nb
end
-- ===== end of `LvmXEnc` =====

/-!
# Decoding `C_rec`: the pure specification and its correctness

`C_rec` (BLUEPRINT §3.1, §11 A11) commits `2^19` words of `K = BF64` as 64 lane blocks ("rows")
of `k = 2^13` novel-basis coefficients; row `l` is words `l·2^13 + v`, `v < 2^13`. Its codeword
has `n₀ = 2^15` positions (rate `1/4`): position `q` is the point `x_q = K.ofBits q` (`ptK q`), and
the leaf at `q` holds 64 words, **leaf word `t` = row `63 − t`** (`rowW`). The extractor reads a
word `wd` (`wd q t` = leaf word `t` at position `q`; a missing leaf reads as zeros, as in WP-5's
`wordOf`) and decodes it with the fold challenges `α ∈ E^6` and the final `f₁` (`2^13` `E`
coefficients) of the proof:

* `foldAt α wd q = Σ_{l<64} eq(α, l)·w[l, q]`, `eq(α, l) = Π_i (l_i ? α_i : 1 − α_i)` (bit 0
  first: the first fold challenge is on the lowest lane bit, WP-0);
* `enc0 f₁ q = Σ_{v<2^13} f₁(v)·X_v(x_q)` (`Enc₀`, leanVM's novel-basis encoder);
* `agreeL`: the positions `q < 2^15`, increasing, with `foldAt α wd q = enc0 f₁ q`;
  `selJ`: its first `2^13`;
* `decWord i`: row `l = i / 2^13`, interpolated on `selJ` at the points `x_s`, `s < 2^13`
  (`interpF`), then converted to novel-basis coefficients by the inverse additive NTT
  (`coeffsAt`); `decWord i` is coefficient `i % 2^13`;
* **`decodeRec wd α f₁`**: `none` if fewer than `2^13` positions agree, else the `2^19` words
  `decWord 0, …, decWord (2^19 − 1)`.

## Correctness (`decodeRec_correct`, what WP-14 consumes)

Let `msg` be a message (`2^19` words) with codeword `cwRec msg` (row `l` = `Enc(row l of msg)`).
If

* (`hclose`) at least `2^13` positions agree with `cwRec msg` on all 64 rows (WP-6: in the UD regime
  the close codeword has `udThr 13 2 = 20480 ≥ 2^13` such positions, `decodeRec_correct_ud`),
* (`hf`) `f₁` is the fold of `msg` by `α`: `f₁(v) = Σ_l eq(α, l)·msg(l·2^13 + v)`,
* (`hluck`) the luck event fails: every position where the fold of `wd` agrees with `Enc₀(f₁)`
  agrees with `cwRec msg` on all rows (WP-6's `Ud.card_foldAllLuck_le` prices its complement),

then `decodeRec wd α f₁ = some [msg 0, …, msg (2^19 − 1)]`. Proof: the agreement set contains the
close positions (`Enc₀` is linear, so `fold(cwRec msg) = Enc₀(f₁)`), so it has `≥ 2^13` members;
it is contained in them (`hluck`); interpolation on `2^13` agreeing points and the inverse NTT
return the message (`Lvm.Nb.decode_row`).

## Equality with leanVM's encoder

`lvNovelAt` is leanVM's `novelAt` (`Protocol/Whir/NovelBasis.lean`, with `Subspace.lean`'s
`vanishingAt`, `normVanishingAt`, `basisVec`), transcribed; **`nbAt_eq_lvNovelAt`**: `X_v(x_q)`
here is `novelAt v (K.ofBits q)` there, so `enc0` and `cwRec` are leanVM's `enc`/`encK` at `κ = 13`,
`R = 2` (up to the reindexing `bitsToNat` of cube points). WP-7's `LvmNovelBasis` ports the same
definitions; the identification of the two copies is a later obligation (definitional when they
match leanVM's text).
-/

namespace Lvm.X

open Polynomial Finset Lvm.Nb CompPoly.Extension BF64

/-! ## The domain -/

/-- **The domain point** of index `j`: the `K` word whose bit `c` is the coefficient of `x^c`
(leanVM's `K.ofBits`). -/
def ptK (j : ℕ) : BF64 := BF64.ofBitVec (BitVec.ofNat 64 j)

theorem ptK_xor (a b : ℕ) : ptK (a ^^^ b) = ptK a + ptK b := by
  simp only [ptK, BitVec.ofNat_xor]; rfl

theorem ptK_zero : ptK 0 = 0 := rfl

theorem ptK_injOn64 : Set.InjOn ptK (Set.Iio (2 ^ 64)) := by
  intro a ha b hb h
  have h' := congrArg (fun x : BF64 => (BF64.toBitVec x).toNat) h
  simp only [ptK, BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt (Set.mem_Iio.1 ha), Nat.mod_eq_of_lt (Set.mem_Iio.1 hb)] at h'

/-- `ptK` is injective below `2^N` for `N ≤ 64`. -/
theorem ptK_injOn {N : ℕ} (hN : N ≤ 64) : Set.InjOn ptK (Set.Iio (2 ^ N)) := fun a ha b hb h =>
  ptK_injOn64 (Set.mem_Iio.2 ((Set.mem_Iio.1 ha).trans_le (Nat.pow_le_pow_right (by norm_num) hN)))
    (Set.mem_Iio.2 ((Set.mem_Iio.1 hb).trans_le (Nat.pow_le_pow_right (by norm_num) hN))) h

/-- The table size of the decoder: points below `2^15`. -/
abbrev nLog : ℕ := 15

theorem ptK_injOn15 : Set.InjOn ptK (Set.Iio (2 ^ nLog)) := ptK_injOn (by decide)

/-! ## The objects of the decoder -/

/-- `K` inside `E`. -/
abbrev ofK (a : BF64) : Ext3 := algebraMap BF64 Ext3 a

/-- `X_v(x_q)`: the novel basis polynomial `v` at the point of position `q`. -/
noncomputable def nbAt (v q : ℕ) : BF64 := (novelX ptK v).eval (ptK q)

/-- **The `K`-codeword of a message** (`2^19` words): row `l` at position `q` is
`Enc(msg(l·2^13 + ·))[q] = Σ_{v<2^13} msg(l·2^13 + v)·X_v(x_q)`. -/
noncomputable def cwRec (msg : ℕ → BF64) (l q : ℕ) : BF64 :=
  ∑ v ∈ range (2 ^ 13), msg (l * 2 ^ 13 + v) * nbAt v q

/-- **`Enc₀`** of the final message `f₁` (`2^13` `E` coefficients) at position `q`. -/
noncomputable def enc0 (f₁ : ℕ → Ext3) (q : ℕ) : Ext3 :=
  ∑ v ∈ range (2 ^ 13), f₁ v * ofK (nbAt v q)

/-- Row `l` (lane block `l`) of the read word at position `q`: leaf word `63 − l`. -/
def rowW (wd : ℕ → ℕ → BF64) (l q : ℕ) : BF64 := wd q (63 - l)

/-- `eq(α, l) = Π_{i<6} (l_i ? α_i : 1 − α_i)`, bit 0 of the lane index first. -/
def eqA (α : ℕ → Ext3) (l : ℕ) : Ext3 := eqBits α 6 l

/-- **The fold** of the read word at position `q`: `Σ_{l<64} eq(α, l)·w[l, q]`. -/
def foldAt (α : ℕ → Ext3) (wd : ℕ → ℕ → BF64) (q : ℕ) : Ext3 :=
  ∑ l ∈ range 64, eqA α l * ofK (rowW wd l q)

/-- **The agreement list**: the positions `q < 2^15`, increasing, where the fold agrees with
`Enc₀(f₁)`. -/
noncomputable def agreeL (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3) : List ℕ :=
  (List.range (2 ^ 15)).filter fun q => decide (foldAt α wd q = enc0 f₁ q)

/-- The interpolation positions: the first `2^13` of the agreement list. -/
noncomputable def selJ (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3) : List ℕ :=
  (agreeL wd α f₁).take (2 ^ 13)

/-- **Word `i` of the decoded message**: row `i / 2^13` interpolated on `selJ` at the points
`x_s`, `s < 2^13`, then coefficient `i % 2^13` of the inverse additive NTT. -/
noncomputable def decWord (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3) (i : ℕ) : BF64 :=
  coeffsAt ptK nLog 13 0 (interpF ptK (selJ wd α f₁).toFinset (rowW wd (i / 2 ^ 13))) (i % 2 ^ 13)

/-- **The decoder of `C_rec`**: `none` when fewer than `2^13` positions agree, else the `2^19`
message words. -/
noncomputable def decodeRec (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3) : Option (List BF64) :=
  if 2 ^ 13 ≤ (agreeL wd α f₁).length then
    some ((List.range (2 ^ 19)).map (decWord wd α f₁))
  else none

/-! ## Correctness -/

open Classical in
/-- The positions where the read word agrees with a codeword on all rows. -/
noncomputable def closeSet (wd : ℕ → ℕ → BF64) (msg : ℕ → BF64) : Finset ℕ :=
  (range (2 ^ 15)).filter fun q => ∀ l < 64, rowW wd l q = cwRec msg l q

/-- `cwRec` is `Enc` of the row (FR's `encN`). -/
theorem cwRec_eq_encN (msg : ℕ → BF64) (l q : ℕ) :
    cwRec msg l q = encN ptK (fun x : Fin (2 ^ 13) => msg (l * 2 ^ 13 + x)) q := by
  rw [cwRec, encN, ← Fin.sum_univ_eq_sum_range (fun v => msg (l * 2 ^ 13 + v) * nbAt v q)]
  rfl

/-- **`Enc₀` is linear**: the fold of the codeword is `Enc₀` of the folded message. -/
theorem fold_cwRec (α : ℕ → Ext3) (msg : ℕ → BF64) (q : ℕ) :
    ∑ l ∈ range 64, eqA α l * ofK (cwRec msg l q) =
      enc0 (fun v => ∑ l ∈ range 64, eqA α l * ofK (msg (l * 2 ^ 13 + v))) q := by
  simp only [cwRec, enc0, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem nodup_agreeL (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3) : (agreeL wd α f₁).Nodup :=
  List.nodup_range.filter _

theorem mem_agreeL {wd : ℕ → ℕ → BF64} {α f₁ : ℕ → Ext3} {q : ℕ} :
    q ∈ agreeL wd α f₁ ↔ q < 2 ^ 15 ∧ foldAt α wd q = enc0 f₁ q := by
  simp only [agreeL, Nat.reducePow, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- **Correctness of the decoder** (BLUEPRINT §6.2): close, folded, and not lucky ⇒ the message. -/
theorem decodeRec_correct (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3) (msg : ℕ → BF64)
    (hclose : 2 ^ 13 ≤ (closeSet wd msg).card)
    (hf : ∀ v < 2 ^ 13, f₁ v = ∑ l ∈ range 64, eqA α l * ofK (msg (l * 2 ^ 13 + v)))
    (hluck : ∀ q < 2 ^ 15, foldAt α wd q = enc0 f₁ q → ∀ l < 64, rowW wd l q = cwRec msg l q) :
    decodeRec wd α f₁ = some ((List.range (2 ^ 19)).map msg) := by
  -- the agreement set contains the close set
  have henc : ∀ q, enc0 f₁ q =
      enc0 (fun v => ∑ l ∈ range 64, eqA α l * ofK (msg (l * 2 ^ 13 + v))) q := fun q =>
    Finset.sum_congr rfl fun v hv => by rw [hf v (mem_range.1 hv)]
  have hsub : closeSet wd msg ⊆ (agreeL wd α f₁).toFinset := by
    intro q hq
    simp only [closeSet, mem_filter, mem_range] at hq
    rw [List.mem_toFinset, mem_agreeL]
    refine ⟨hq.1, ?_⟩
    rw [henc, ← fold_cwRec, foldAt]
    exact Finset.sum_congr rfl fun l hl => by rw [hq.2 l (mem_range.1 hl)]
  have hlen : 2 ^ 13 ≤ (agreeL wd α f₁).length := by
    have := (card_le_card hsub).trans (List.toFinset_card_le _)
    (clear * - wd α f₁ msg hclose this; omega)
  rw [decodeRec, if_pos hlen]
  refine congrArg some (List.map_congr_left fun i hi => ?_)
  have hi' := List.mem_range.1 hi
  -- the interpolation positions
  set J := (selJ wd α f₁).toFinset with hJ
  have hJsub : ∀ q ∈ J, q ∈ agreeL wd α f₁ := fun q hq =>
    List.mem_of_mem_take (List.mem_toFinset.1 hq)
  have hJcard : J.card = 2 ^ 13 := by
    rw [hJ, selJ, List.toFinset_card_of_nodup
      ((nodup_agreeL wd α f₁).sublist (List.take_sublist _ _)), List.length_take,
      Nat.min_eq_left hlen]
  have hJlt : ∀ q ∈ J, q < 2 ^ nLog := fun q hq => (mem_agreeL.1 (hJsub q hq)).1
  set l := i / 2 ^ 13 with hl
  have hl64 : l < 64 := by rw [hl]; (clear * - i wd α f₁ msg hi'; omega)
  have hrow : ∀ q ∈ J, rowW wd l q = encN ptK (fun x : Fin (2 ^ 13) => msg (l * 2 ^ 13 + x)) q :=
    fun q hq => by
      obtain ⟨hq15, hfq⟩ := mem_agreeL.1 (hJsub q hq)
      rw [← cwRec_eq_encN]; exact hluck q hq15 hfq l hl64
  have hdec := decode_row ptK_xor ptK_injOn15 (ℓ := 13) (by decide)
    (fun a ha b hb h => ptK_injOn15 (hJlt a ha) (hJlt b hb) h) hJcard _ (rowW wd l) hrow
  have hv : i % 2 ^ 13 < 2 ^ 13 := Nat.mod_lt _ (by positivity)
  have := congrFun hdec ⟨i % 2 ^ 13, hv⟩
  simp only [coeffsOfValues] at this
  rw [decWord, ← hl, this]
  show msg (l * 2 ^ 13 + i % 2 ^ 13) = msg i
  rw [hl, Nat.div_add_mod' i (2 ^ 13)]

end Lvm.X

end ScopeLvmXDec

section ScopeLvm6XFold
-- lvm6 X2 (part 2): the descent's re-indexing question (X1 §5, FORMAT6 v2.5.1 §5). New.


/-!
# A fold round keeps the positions and raises the degree bound by one

FORMAT6 §5: a fold round pairs **lanes** `2m` (`F`) and `2m + 1` (`G`) of a row into `G + (α + β·x)·F`, `x = K(p)`
the position's point; positions are not paired. So the folded lanes of rounds 2–6 (level 0) and of every round at
levels 1–4 are functions on the **same** positions `pt [0, 2^ht)` as the committed lanes, and no re-indexing is
needed. What changes is the degree: **`fold_encN`**: the fold of two `encN pt` codewords with `k` coefficients is
an `encN pt` codeword with `k + 1` coefficients (BLUEPRINT §3's `k' = 2^κ + j` in round `j`). This is the form
FD1's `OneErr ℓ k' S y c` takes (`y j = encN ptK c j`). The challenges and lanes may live in an extension `M`
(`E`), the points in `L` (`K`). Between levels the domain changes (`pt [0, 2^ht_{i+1})`), and the next level's lanes
are codewords of its own message, read on its own positions.

* **`novel_expand`**: a polynomial over `M` of degree `< m ≤ 2^N` is a combination of the first `m` novel
  polynomials (they are triangular: `natDegree (novelX pt x) = x`, nonzero leading coefficient).
* **`encN_eq_eval`**: `encN pt c j` evaluates `Σ c_x X_x` at `pt j`.
-/

set_option autoImplicit false

namespace Lvm.Nb

open Polynomial Finset

variable {L M : Type*} [Field L] [Field M] [Algebra L M] {pt : ℕ → L} {N : ℕ}

/-- The novel polynomial `X_x` over `M`. -/
noncomputable def novM (pt : ℕ → L) (x : ℕ) : M[X] := (novelX pt x).map (algebraMap L M)

/-- **Triangular expansion** in the novel basis. -/
theorem novel_expand (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) :
    ∀ m : ℕ, m ≤ 2 ^ N → ∀ P : M[X], P.degree < (m : WithBot ℕ) → ∃ c : Fin m → M, P = ∑ x : Fin m, C (c x) * novM pt x
  | 0, _, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext j
    rw [degree_lt_iff_coeff_zero] at hP
    simpa using hP j (by simp)
  | m + 1, hm, P, hP => by
    obtain ⟨hd, hl⟩ := novelX_map (M := M) hpt (x := m) (by omega)
    set Q : M[X] := novM pt m with hQ
    have hQd : Q.natDegree = m := hd
    have hQl : Q.leadingCoeff ≠ 0 := hl
    set d := P.coeff m / Q.leadingCoeff
    have hP' : (P - C d * Q).degree < (m : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero] at hP ⊢
      intro j hj
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.eq_or_lt_of_le (show m ≤ j by exact_mod_cast hj) with hjm | hlt
      · subst hjm
        have : Q.coeff m = Q.leadingCoeff := by rw [leadingCoeff, hQd]
        rw [this, div_mul_cancel₀ _ hQl, sub_self]
      · rw [hP j (by exact_mod_cast hlt), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := novel_expand hpt m (by omega) _ hP'
    refine ⟨Fin.lastCases d c', ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.coe_castSucc, Fin.val_last]
    rw [← hc', ← hQ]
    ring

/-- `encN` evaluates the message polynomial. -/
theorem encN_eq_eval {k : ℕ} (c : Fin k → M) (j : ℕ) :
    encN pt c j = (∑ x : Fin k, C (c x) * novM pt x).eval (algebraMap L M (pt j)) := by
  rw [encN, eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_mul, eval_C, novM, eval_map, eval₂_at_apply]

theorem degree_sum_novM_lt (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {k : ℕ} (hk : k ≤ 2 ^ N) (c : Fin k → M) :
    (∑ x : Fin k, C (c x) * novM pt x).degree < (k : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
  show ((novelX pt x).map (algebraMap L M)).natDegree < j
  rw [(novelX_map (M := M) hpt (x := x) (by omega)).1]
  omega

/-- **A fold round of two codewords is a codeword with one more coefficient**, on the same positions. -/
theorem fold_encN (hpt : Set.InjOn pt (Set.Iio (2 ^ N))) {k : ℕ} (hk : k + 1 ≤ 2 ^ N) (F G : Fin k → M)
    (α β : M) : ∃ c : Fin (k + 1) → M, ∀ j,
      encN pt G j + (α + β * algebraMap L M (pt j)) * encN pt F j = encN pt c j := by
  set PF := ∑ x : Fin k, C (F x) * novM pt x
  set PG := ∑ x : Fin k, C (G x) * novM pt x
  have hF := degree_sum_novM_lt hpt (by omega) F
  have hG := degree_sum_novM_lt hpt (by omega) G
  have hP : (PG + (C α * PF + C β * (X * PF))).degree < ↑(k + 1) := by
    rw [degree_lt_iff_coeff_zero] at hF hG ⊢
    intro j hj
    have hj' : k + 1 ≤ j := by exact_mod_cast hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, hG _ (by exact_mod_cast (by omega : k ≤ n + 1)),
      hF _ (by exact_mod_cast (by omega : k ≤ n + 1)), hF _ (by exact_mod_cast (by omega : k ≤ n))]
    ring
  obtain ⟨c, hc⟩ := novel_expand hpt (k + 1) hk _ hP
  refine ⟨c, fun j => ?_⟩
  rw [encN_eq_eval, encN_eq_eval, encN_eq_eval, ← hc]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

end Lvm.Nb

end ScopeLvm6XFold
