import PackedBundle0054
import Lvm6AffInterpolation
import PackedBundle0058
import PackedBundle0056
import Mathlib.RingTheory.Polynomial.UniqueFactorization

section ScopeLvm6AffMca
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerMca.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerMca

  The affine MCA count for interleaved words and the escape count of one affine fold round, at
  admissible interpolation parameters. Candidate for ArkLib.
-/







/-!
# Affine MCA and the fold round, assembled

Annex B of the leanVM specification, `thm:mca-affine` and `lem:fold-list`, in
counting form, over a finite field `F` with `q = |F|`, a domain of `n` points, and words with any
finite number of lanes.

* `card_excSet_le_persistent_add`: the exceptional pairs of the lanes number at most the
  persistent term `jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the
  packed word over any packing field ([CWYZ26], Lemmas 4.4 and 4.5, and the proof of Theorem 5.2).
* `NonpersistentCount L dom d A m D B`: every word pair over `L` has at most
  `D² + 4 d² M² D³ (n/(A - B))²` non-persistent exceptional pairs ([CWYZ26, Lemmas 4.2, 4.3 and
  4.7]); `nonpersistentCount_of_interpolant` derives it, through Lemma 4.2
  (`exists_interpolant`), from `InterpolantCount`, the statement of Lemmas 4.3 and 4.7 for the
  interpolant, proved as `lemma43` (`AffineCombinerLemma43.lean`).
* `card_excSet_le_nAff` (`thm:mca-affine`): under `InterpolantCount` over the algebraic closure,
  at most `nAff q n d A m D B = q² ε_aff` exceptional pairs.
* `card_foldBad_le_nAff` (`lem:fold-list`): the escapes `(α, β)` of a fold round number at most
  `nAff + 2 L q`, that is the Annex's `ε_aff + 2L/|E|` times `q²`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **The exceptional pairs, persistent part proved**: for any packing `b`, `π` into `L`, at most
`jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the packed word. -/
theorem card_excSet_le_persistent_add {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    (b : ρ → L) (π : L →ₗ[F] (ρ → F))
    (hπ : ∀ c : ρ → F, π (∑ r, algebraMap F L (c r) * b r) = c)
    (f g : ρ → ι → F) {d A B : ℕ} (hgap : Fintype.card ι * (d + 1) < B * B) :
    (excSet dom f g d A).card ≤ nAffPersistent (Fintype.card F) (Fintype.card ι) d B +
      (nonpersSet dom (packW b f) (packW b g) d A B).card := by
  refine (card_le_card (excSet_subset_excSetL dom b π hπ f g d A)).trans
    ((card_excSetL_le dom _ _ d A B).trans ?_)
  exact Nat.add_le_add_right (card_persSet_le dom _ _ hgap) _

/-- **The non-persistent count** ([CWYZ26, Lemmas 4.2, 4.3 and 4.7]) over a field `L` of words:
every pair of words `f g : ι → L` has at most `D² + 4 d² M² D³ (n / (A - B))²` pairs `(α, β)` with
a non-persistent exceptional triple. -/
def NonpersistentCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ f g : ι → L, ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B

/-- **The excluded and non-persistent counts** ([CWYZ26, Lemmas 4.3 and 4.7]) over a field `L` of
words: for every pair of words `f g : ι → L` and every nonzero `Q ∈ L[X, Y, Z]` with
`deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` that vanishes along every exceptional triple
(`Q(X, α + β X, P(X)) = 0`), at most `D² + 4 d² M² D³ (n / (A - B))²` pairs `(α, β)` have a
non-persistent exceptional triple. Lemma 4.2 (`exists_interpolant`) supplies `Q`, so this implies
`NonpersistentCount` (`nonpersistentCount_of_interpolant`). -/
def InterpolantCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ (f g : ι → L) (Q : MvPolynomial (Fin 3) L), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
    (∀ α β P, IsExcTriple dom f g d A α β P → MvPolynomial.aeval ![X, linL α β, P] Q = 0) →
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B

omit [DecidableEq ι] in
/-- Lemma 4.2 reduces the non-persistent count to `InterpolantCount`. -/
theorem nonpersistentCount_of_interpolant {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hQ : InterpolantCount L dom d A m D B) : NonpersistentCount L dom d A m D B := by
  intro f g
  obtain ⟨Q, hQ0, hsupp, hvan⟩ := exists_interpolant dom f g hadm.2.2.1 hadm.2.2.2.2.1
  refine hQ f g Q hQ0 (fun s hs ↦ ⟨(hsupp s hs).1, (hsupp s hs).2.1⟩) fun α β P hP ↦ ?_
  exact hvan (linL α β) P (natDegree_linL_le α β) hP.1 _ hP.2.1 fun x hx ↦
    (mem_agreeL dom f g P α β x).mp hx

/-- **Affine MCA, counting form** (Annex B, `thm:mca-affine`; [CWYZ26, Thm. 4.10 and the proof of
Thm. 5.2]): at admissible `(m, D, B)`, and given Lemmas 4.3 and 4.7 (`InterpolantCount`) over the
algebraic closure of `F`, every pair of interleaved words has at most `nAff q n d A m D B` exceptional
pairs. -/
theorem card_excSet_le_nAff (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (hN : InterpolantCount (AlgebraicClosure F) dom d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  obtain ⟨b, π, hπ⟩ := exists_packing (F := F) (ρ := ρ)
  have hN := nonpersistentCount_of_interpolant dom hadm hN
  have h := card_excSet_le_persistent_add dom b π hπ f g (d := d) (A := A) hadm.2.2.2.2.2.2.2
  unfold nAff
  calc ((excSet dom f g d A).card : ℚ)
      ≤ (nAffPersistent (Fintype.card F) (Fintype.card ι) d B : ℚ) +
          ((nonpersSet dom (packW b f) (packW b g) d A B).card : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr; exact hN _ _

/-- **One affine fold round** (Annex B, `lem:fold-list`, counting form). Let `(A - 1)² > n d`,
`(m, D, B)` admissible for `(n, d, A)`, and `InterpolantCount` hold over the algebraic closure.
If every pair of `lst(f, g; A - 1, d)` violates `Λ₀ F + Λ₁ G = c`, then for every table at most `nAff + 2 jl n (A - 1) d q` challenges `(α, β)` let a tuple of
`lst(fold; A, d)` satisfy the new claim: probability `ε_aff + 2 L / q`. -/
theorem card_foldBad_le_nAff [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (hN : InterpolantCount (AlgebraicClosure F) dom d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have h := card_foldBad_le dom f g hgap Λ₀ Λ₁ c hviol u₀ v c₀ c₁
  have hmca := card_excSet_le_nAff dom hadm hN g f
  calc ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ)
      ≤ ((excSet dom g f d A).card : ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffMca

section ScopeLvm6AffReduction
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReduction.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerReduction

  [CWYZ26], Lemma 4.7 from Lemma 4.3: the non-persistent count of the interpolant from
  a factorization of it with bounded excluded pairs. Candidate for ArkLib.
-/





/-!
# The non-persistent count from a factorization

[CWYZ26], proof of Lemma 4.7, with Lemma 4.3 as its input. A
`ExcludedFactorization Q p D M` records what the paper's Lemma 4.3 and (4.6) extract from the
interpolant `Q ∈ L[X, Y, Z]`, `L` of characteristic `p`:

* a polynomial `C(X, Y)` (`cpoly`, the product of the factors without `Z`) and Frobenius-reduced
  factors `R_i` with exponents `e_i = p^κ_i` and `(Y, Z)`-degrees `h_i ≥ 1` (`R_i` is the
  paper's `R_i`, with `Q_i(X^e, Y^e, Z) = R_i^e`);
* `deg_Y C + Σ h_i ≤ D` and `e_i ≤ M` ((4.6));
* every root `P` of `Q(X, α + β X, Z)` has `C(X, α + β X) = 0` or is a root `P(X^e_i)` of some
  `R_i(X, α' + β' X, Z)`, `α'^e_i = α`, `β'^e_i = β` ((4.7));
* at most `deg_Y C` pairs of `F²` have `C(X, α + β X) = 0`, and for each `i` at most
  `h_i (h_i - 1)` pairs have a root `P(X^e_i)` of `R_i` along the line at which `∂_Z R_i` also
  vanishes (the two halves of `|E| ≤ D²`, Lemma 4.3).

`card_nonpersSet_le_of_factorization`: such a factorization of an interpolant that vanishes on
every exceptional triple bounds the non-persistent pairs by `D² + 4 d² M² D³ (n / (A - B))²`:
each such pair lies on `C`, in an excluded set, or in `factorPairs` of some `R_i`
(`card_factorPairs_le`, Claims 4.8 and 4.9), and
`deg_Y C + Σ h_i (h_i - 1) ≤ D²`, `Σ e_i² h_i³ ≤ M² D³`.

`interpolantCount_of_factorization`: if every interpolant admits such a factorization (Lemma 4.3),
`InterpolantCount` holds.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

open Classical in
/-- **A factorization of the interpolant with bounded excluded pairs** ([CWYZ26, Lemma 4.3 and
(4.6), (4.7)]), over a field `L` of characteristic `p`, with the challenges in `F`. -/
structure ExcludedFactorization (Q : MvPolynomial (Fin 3) L) (p D M : ℕ) where
  /-- The number of factors with positive `Z`-degree. -/
  r : ℕ
  /-- The Frobenius-reduced factors. -/
  R : Fin r → MvPolynomial (Fin 3) L
  /-- Their Frobenius exponents `e_i = p^κ_i`. -/
  κ : Fin r → ℕ
  /-- Their `(Y, Z)`-degrees. -/
  h : Fin r → ℕ
  /-- The factor without `Z`, in `X` and `Y`. -/
  cpoly : MvPolynomial (Fin 2) L
  /-- Its `Y`-degree bound. -/
  cY : ℕ
  deg_R : ∀ i, ∀ m ∈ (R i).support, m 1 + m 2 ≤ h i
  one_le_h : ∀ i, 1 ≤ h i
  e_le : ∀ i, p ^ κ i ≤ M
  deg_sum : cY + ∑ i, h i ≤ D
  cover : ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] Q = 0 →
    MvPolynomial.aeval ![X, C α + C β * X] cpoly = 0 ∨
      ∃ i, ∃ α' β' : L, α' ^ p ^ κ i = α ∧ β' ^ p ^ κ i = β ∧
        MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)] (R i) = 0
  card_line : (univ.filter fun ab : F × F ↦ MvPolynomial.aeval
    ![X, C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] cpoly = 0).card ≤ cY
  card_excluded : ∀ i, (univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
    α' ^ p ^ κ i = algebraMap F L ab.1 ∧ β' ^ p ^ κ i = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)] (R i) = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)]
      (MvPolynomial.pderiv 2 (R i)) = 0).card ≤ h i * (h i - 1)

theorem sum_cube_le_cube_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 3 ≤ (∑ i ∈ s, a i) ^ 3 := by
  calc ∑ i ∈ s, a i ^ 3 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) ^ 2 := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (single_le_sum (fun _ _ ↦ Nat.zero_le _)
          hi) 2)
    _ = (∑ i ∈ s, a i) ^ 3 := by rw [← sum_mul]; ring

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  calc ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    _ = (∑ i ∈ s, a i) ^ 2 := by rw [← sum_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.7 from Lemma 4.3**: an interpolant vanishing on every exceptional triple, with an
excluded factorization, leaves at most `D² + 4 d² M² D³ (n / (A - B))²` non-persistent pairs. -/
theorem card_nonpersSet_le_of_factorization {p : ℕ} [Fact p.Prime] [CharP L p] (dom : ι ↪ F)
    (f g : ι → L) {d A m D B : ℕ} (hd : 1 ≤ d) (hdB : d + 1 < B) (hBA : B < A)
    (hAn : A ≤ Fintype.card ι) (Q : MvPolynomial (Fin 3) L)
    (hvan : ∀ α β P, IsExcTriple dom f g d A α β P →
      MvPolynomial.aeval ![X, linL α β, P] Q = 0)
    (fac : ExcludedFactorization (F := F) Q p D (bigM d A m D)) :
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B := by
  classical
  set n := Fintype.card ι
  set M := bigM d A m D
  set Cs := univ.filter fun ab : F × F ↦ MvPolynomial.aeval
    ![X, C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] fac.cpoly = 0
  set Es : Fin fac.r → Finset (F × F) := fun i ↦ univ.filter fun ab : F × F ↦
    ∃ (P : L[X]) (α' β' : L), α' ^ p ^ fac.κ i = algebraMap F L ab.1 ∧
      β' ^ p ^ fac.κ i = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)] (fac.R i) = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)]
        (MvPolynomial.pderiv 2 (fac.R i)) = 0
  set Fs : Fin fac.r → Finset (F × F) := fun i ↦
    factorPairs dom f g (fac.R i) (p ^ fac.κ i) d A B
  have hsub : nonpersSet dom f g d A B ⊆
      Cs ∪ (univ.biUnion Es ∪ univ.biUnion Fs) := by
    intro ab hab
    obtain ⟨P, hexc, hnp⟩ := (mem_filter.mp hab).2
    have hQ := hvan ab.1 ab.2 P hexc
    rcases fac.cover _ _ P (by simpa [linL] using hQ) with hC | ⟨i, α', β', hα, hβ, hR⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hC⟩)
    · refine mem_union_right _ ?_
      by_cases hZ : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)]
          (MvPolynomial.pderiv 2 (fac.R i)) = 0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _,
          mem_filter.mpr ⟨mem_univ _, P, α', β', hα, hβ, hR, hZ⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _,
          mem_filter.mpr ⟨mem_univ _, P, α', β', hexc.1, hexc.2.1, hnp, hα, hβ, hR, hZ⟩⟩)
  -- Each factor's count.
  have hF : ∀ i, ((Fs i).card : ℚ) ≤
      4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    intro i
    have := card_factorPairs_le dom f g (fac.R i) (p ^ fac.κ i) d (fac.h i) (κ := fac.κ i) rfl
      (fac.deg_R i) hd (fac.one_le_h i) hdB hBA hAn
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
  -- Totals.
  have hcard : ((nonpersSet dom f g d A B).card : ℚ) ≤
      (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) +
        ∑ i, 4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 *
          ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le Cs (univ.biUnion Es ∪ univ.biUnion Fs)
    have h3 := card_union_le (univ.biUnion Es) (univ.biUnion Fs)
    have h4 : (univ.biUnion Es).card ≤ ∑ i, fac.h i * (fac.h i - 1) :=
      card_biUnion_le.trans (sum_le_sum fun i _ ↦ fac.card_excluded i)
    have h5 : ((univ.biUnion Fs).card : ℚ) ≤ ∑ i, ((Fs i).card : ℚ) := by
      exact_mod_cast card_biUnion_le
    have h6 : ((nonpersSet dom f g d A B).card : ℚ) ≤
        (Cs.card + (univ.biUnion Es).card : ℕ) + ((univ.biUnion Fs).card : ℚ) := by
      exact_mod_cast (h1.trans (h2.trans (by omega)))
    have h7 : (Cs.card + (univ.biUnion Es).card : ℕ) ≤ fac.cY + ∑ i, fac.h i * (fac.h i - 1) :=
      add_le_add fac.card_line h4
    calc _ ≤ _ := h6
      _ ≤ _ := add_le_add (by exact_mod_cast h7) (h5.trans (sum_le_sum fun i _ ↦ hF i))
  refine hcard.trans ?_
  unfold nAffRest
  -- `deg_Y C + Σ h_i (h_i - 1) ≤ D²`.
  have hE : (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) ≤ D ^ 2 := by
    have hsq := sum_sq_le_sq_sum univ fac.h
    have hle : ∑ i, fac.h i * (fac.h i - 1) ≤ ∑ i, fac.h i ^ 2 :=
      sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcY : fac.cY ≤ fac.cY ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    calc fac.cY + ∑ i, fac.h i * (fac.h i - 1) ≤ fac.cY ^ 2 + (∑ i, fac.h i) ^ 2 :=
          add_le_add hcY (hle.trans hsq)
      _ ≤ (fac.cY + ∑ i, fac.h i) ^ 2 := by rw [add_sq]; omega
      _ ≤ D ^ 2 := Nat.pow_le_pow_left fac.deg_sum 2
  -- `Σ e_i² h_i³ ≤ M² D³`.
  have hN : (∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) ≤ M ^ 2 * D ^ 3 := by
    calc ∑ i, (p ^ fac.κ i) ^ 2 * fac.h i ^ 3 ≤ ∑ i, M ^ 2 * fac.h i ^ 3 :=
          sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fac.e_le i) 2)
      _ = M ^ 2 * ∑ i, fac.h i ^ 3 := by rw [mul_sum]
      _ ≤ M ^ 2 * (∑ i, fac.h i) ^ 3 := Nat.mul_le_mul_left _ (sum_cube_le_cube_sum _ _)
      _ ≤ M ^ 2 * D ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (le_trans (Nat.le_add_left _ _) fac.deg_sum) 3)
  have hEq : (((fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ)) : ℚ) ≤ (D : ℚ) ^ 2 := by
    exact_mod_cast hE
  have hNq : ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) ≤
      (M : ℚ) ^ 2 * (D : ℚ) ^ 3 := by exact_mod_cast hN
  have hv : (0 : ℚ) ≤ ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := sq_nonneg _
  have hsumq : ∑ i, 4 * (d : ℚ) ^ 2 * ((p ^ fac.κ i : ℕ) : ℚ) ^ 2 * (fac.h i : ℚ) ^ 3 *
      ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 = 4 * (d : ℚ) ^ 2 *
        ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    push_cast
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsumq]
  have : 4 * (d : ℚ) ^ 2 * ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) *
      ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 ≤
      4 * (d : ℚ) ^ 2 * ((M : ℚ) ^ 2 * (D : ℚ) ^ 3) * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNq (by positivity)) hv
  exact (add_le_add hEq this).trans_eq (by ring)

/-- **The non-persistent count from Lemma 4.3**: if every nonzero interpolant over `L` (degree
bounds `deg_{Y,Z} ≤ D`, `deg_Z ≤ M`) has an excluded factorization, then `InterpolantCount`
holds at admissible parameters. -/
theorem interpolantCount_of_factorization {p : ℕ} [Fact p.Prime] [CharP L p] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hfac : ∀ Q : MvPolynomial (Fin 3) L, Q ≠ 0 →
      (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
      Nonempty (ExcludedFactorization (F := F) Q p D (bigM d A m D))) :
    InterpolantCount L dom d A m D B := by
  intro f g Q hQ hsupp hvan
  obtain ⟨fac⟩ := hfac Q hQ hsupp
  obtain ⟨hd, hAn, -, -, -, hdB, hBA, -⟩ := hadm
  exact card_nonpersSet_le_of_factorization dom f g hd hdB hBA hAn Q hvan fac

/-- **Lemma 4.3 for the interpolants over the algebraic closure** ([CWYZ26, Lemma 4.3] with (4.6)
and (4.7)): every nonzero `Q ∈ F̄[X, Y, Z]` with `deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` has an
excluded factorization. The affine MCA count below takes it as a hypothesis, which `lemma43`
(`AffineCombinerLemma43.lean`) discharges. -/
def Lemma43 (F : Type*) [Field F] [Fintype F] (p D M : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 3) (AlgebraicClosure F), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ M) →
    Nonempty (ExcludedFactorization (F := F) Q p D M)

/-- **Affine MCA, counting form, from Lemma 4.3** (Annex B, `thm:mca-affine`): at admissible
`(m, D, B)`, every pair of interleaved words has at most `nAff q n d A m D B = q² ε_aff`
exceptional pairs. -/
theorem card_excSet_le_nAff_of_lemma43 {p : ℕ} [Fact p.Prime] [CharP F p] {ρ : Type*}
    [Fintype ρ] (dom : ι ↪ F) {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (h43 : Lemma43 F p D (bigM d A m D)) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_excSet_le_nAff dom hadm (interpolantCount_of_factorization dom hadm h43) f g

/-- **One affine fold round from Lemma 4.3** (Annex B, `lem:fold-list`, counting form): the
escapes `(α, β)` number at most `nAff + 2 jl n (A - 1) d q`, the Annex's `ε_aff + 2L/|E|` times
`q²`. -/
theorem card_foldBad_le_nAff_of_lemma43 [DecidableEq F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {ρ : Type*} [Fintype ρ] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B) (h43 : Lemma43 F p D (bigM d A m D))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_foldBad_le_nAff dom f g hgap hadm (interpolantCount_of_factorization dom hadm h43)
    Λ₀ Λ₁ c hviol u₀ v c₀ c₁

end

end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffReduction

section ScopeLvm6AffLemma43
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerLemma43

  [CWYZ26], Lemma 4.3 with (4.6) and (4.7): every interpolant over the algebraic closure
  of a finite field has an excluded factorization, so the affine MCA and fold-round bounds hold
  unconditionally. Candidate for ArkLib.
-/






/-!
# Lemma 4.3

`lemma43`: for a finite field `F` of characteristic `p`, every nonzero `Q ∈ F̄[X, Y, Z]` with
`deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` has an `ExcludedFactorization`. Factor `Q` into irreducibles;
the factors without `Z` multiply to `C`, and each factor with `Z` is replaced by its Frobenius
reduction (`exists_reducedFactor`). The `(Y, Z)`-degrees add up to at most `yzDeg Q ≤ D`
(`yzDeg_prod`, `yzDeg_le_of_dvd`), the Frobenius exponents are at most `deg_Z Q ≤ M`, `C` vanishes
on at most `deg_Y C` lines, and each reduced factor has at most `h (h - 1)` excluded lines
(`card_excludedLines_le`).

`card_excSet_le_nAff'` and `card_foldBad_le_nAff'`: the affine MCA count and the fold round's
escape count, with no hypothesis beyond admissibility.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

section L43

open Classical in
/-- The lines on which a nonzero `c(X, Y) ∈ L[X][Y]` vanishes: at most `deg_Y c`. -/
theorem card_lines_le {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {c : L[X][X]} (hc : c ≠ 0) :
    (univ.filter fun ab : F × F ↦
      c.eval (C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X) = 0).card ≤ c.natDegree := by
  classical
  let line : F × F → L[X] := fun ab ↦ C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X
  calc _ ≤ c.roots.toFinset.card := by
        refine card_le_card_of_injOn line (fun ab hab ↦ ?_) fun ab _ ab' _ heq ↦ ?_
        · rw [mem_coe, Multiset.mem_toFinset, mem_roots hc]
          exact (mem_filter.mp hab).2
        · have c0 := congrArg (AddMonoidAlgebra.coeff · 0) heq
          have c1 := congrArg (AddMonoidAlgebra.coeff · 1) heq
          simp only [line, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, mul_zero, add_zero,
            mul_one, coeff_C, one_ne_zero, ↓reduceIte, zero_add] at c0 c1
          exact Prod.ext ((algebraMap F L).injective c0) ((algebraMap F L).injective c1)
    _ ≤ c.roots.card := Multiset.toFinset_card_le _
    _ ≤ c.natDegree := card_roots' c

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **[CWYZ26, Lemma 4.3]** over the algebraic closure of a finite field. -/
theorem lemma43 (D M : ℕ) : Lemma43 F p D M := by
  classical
  intro Q hQ hsupp
  set L := AlgebraicClosure F
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  -- Factors.
  set nf := UniqueFactorizationMonoid.factors Q
  set s := nf.toFinset
  have hirr : ∀ q ∈ s, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
  have hne : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ (hirr q hq).ne_zero
  have hassoc := UniqueFactorizationMonoid.factors_prod hQ
  have hsdvd : ∏ q ∈ s, q ∣ Q := by
    have h1 : ∏ q ∈ s, q ∣ nf.prod := by
      rw [prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
      exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le nf)
    exact h1.trans hassoc.dvd
  set sZ := s.filter fun q ↦ MvPolynomial.degreeOf 2 q = 0
  set sP := s.filter fun q ↦ ¬ MvPolynomial.degreeOf 2 q = 0
  have hred : ∀ q ∈ sP, ∃ (R : MvPolynomial (Fin 3) L) (κ : ℕ), Irreducible R ∧
      MvPolynomial.pderiv 2 R ≠ 0 ∧ 1 ≤ yzDeg R ∧ yzDeg R ≤ yzDeg q ∧
      p ^ κ ≤ MvPolynomial.degreeOf 2 q ∧
      ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] q = 0 →
        ∀ α' β' : L, α' ^ p ^ κ = α → β' ^ p ^ κ = β →
          MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ)] R = 0 := by
    intro q hq
    obtain ⟨hqs, hq0⟩ := mem_filter.mp hq
    exact exists_reducedFactor q (hirr q hqs) (Nat.pos_of_ne_zero hq0)
  choose! Rf κf hRirr hRd hR1 hRle hκ hcov using hred
  set r := sP.card
  set eq := sP.equivFin
  -- The `Z`-free part.
  set Cf := ∏ q ∈ sZ, q
  have hCf0 : Cf ≠ 0 := prod_ne_zero_iff.mpr fun q hq ↦ hne q (mem_filter.mp hq).1
  have hCfZ : MvPolynomial.degreeOf 2 Cf = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le 2 _ _).trans ?_)
    exact (sum_eq_zero fun q hq ↦ (mem_filter.mp hq).2).le
  set c0 := (trivEquiv L Cf).coeff 0
  have hCt : trivEquiv L Cf = C c0 := by
    refine eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr ?_)
    refine degree_le_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
    ext j k
    have h := coeff_trivEquiv Cf (tri k j i)
    simp only [tri_zero, tri_one, tri_two] at h
    rw [h]
    simp only [coeff_zero]
    by_contra hc
    have := MvPolynomial.monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr hc)
    simp only [tri_two] at this
    have : 0 < i := hi
    omega
  have hc0 : c0 ≠ 0 := fun h ↦ hCf0 ((trivEquiv L).injective (by rw [hCt, h, C_0, map_zero]))
  have hCeval (y z : L[X]) : MvPolynomial.aeval ![X, y, z] Cf = c0.eval y := by
    rw [← trivEval_trivEquiv, hCt, trivEval_X_eq]; simp only [map_C, coe_evalRingHom, eval_C]
  set cpoly : MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Cf
  have hcpoly (y : L[X]) : MvPolynomial.aeval ![X, y] cpoly = c0.eval y := by
    have : MvPolynomial.aeval ![X, y] cpoly = MvPolynomial.aeval ![X, y, 0] Cf := by
      have hf : (fun i ↦ MvPolynomial.aeval ![X, y]
          (![MvPolynomial.X 0, MvPolynomial.X 1, 0] i : MvPolynomial (Fin 2) L)) = ![X, y, 0] := by
        funext i; fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
            Fin.zero_eta, Matrix.cons_val_zero, MvPolynomial.aeval_X, Fin.mk_one,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceFinMk, Matrix.cons_val,
            map_zero]
      rw [show cpoly = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Cf from rfl,
        ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
    rw [this, hCeval]
  have hcY : c0.natDegree ≤ yzDeg Cf := by
    have := add_natDegree_coeff_le Cf 0 (by rw [hCt, coeff_C_zero]; exact hc0)
    simpa only [ge_iff_le, zero_add, c0] using this
  -- Degree bookkeeping.
  have hQD : yzDeg Q ≤ D := yzDeg_le_iff.mpr fun m hm ↦ (hsupp m hm).1
  have hQM : MvPolynomial.degreeOf 2 Q ≤ M := by
    rw [MvPolynomial.degreeOf_le_iff]; exact fun m hm ↦ (hsupp m hm).2
  have hdegZ : ∀ q ∈ s, MvPolynomial.degreeOf 2 q ≤ MvPolynomial.degreeOf 2 Q := by
    intro q hq
    obtain ⟨c, hc⟩ := (dvd_prod_of_mem (fun q ↦ q) hq).trans hsdvd
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hQ hc
    rw [hc, MvPolynomial.degreeOf_mul_eq (hne q hq) hc0]
    omega
  have hsum : yzDeg Cf + ∑ q ∈ sP, yzDeg q ≤ D := by
    rw [yzDeg_prod _ _ fun q hq ↦ hne q (mem_filter.mp hq).1, sum_filter_add_sum_filter_not,
      ← yzDeg_prod _ _ hne]
    exact (yzDeg_le_of_dvd hsdvd hQ).trans hQD
  refine ⟨{
    r := r
    R := fun i ↦ Rf (eq.symm i)
    κ := fun i ↦ κf (eq.symm i)
    h := fun i ↦ yzDeg (Rf (eq.symm i))
    cpoly := cpoly
    cY := c0.natDegree
    deg_R := fun i m hm ↦ le_yzDeg hm
    one_le_h := fun i ↦ hR1 _ (eq.symm i).2
    e_le := fun i ↦ ((hκ _ (eq.symm i).2).trans (hdegZ _ (mem_filter.mp (eq.symm i).2).1)).trans
      hQM
    deg_sum := ?_
    cover := ?_
    card_line := ?_
    card_excluded := fun i ↦ card_excludedLines_le _ (hRirr _ (eq.symm i).2)
      (hRd _ (eq.symm i).2) _ }⟩
  · calc c0.natDegree + ∑ i, yzDeg (Rf (eq.symm i))
        ≤ yzDeg Cf + ∑ q ∈ sP, yzDeg q := by
          refine add_le_add hcY ?_
          rw [Equiv.sum_comp eq.symm (fun x ↦ yzDeg (Rf x)), ← sum_coe_sort sP]
          exact sum_le_sum fun x _ ↦ hRle _ x.2
      _ ≤ D := hsum
  · intro α β P hQP
    -- Some factor vanishes along the line.
    obtain ⟨u, hu⟩ := hassoc
    have hprod : MvPolynomial.aeval ![X, C α + C β * X, P] nf.prod = 0 := by
      have := congrArg (MvPolynomial.aeval ![X, C α + C β * X, P]) hu
      rw [map_mul, hQP] at this
      exact (mul_eq_zero.mp this).resolve_right (u.isUnit.map _).ne_zero
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨q, hqnf, hq0⟩ := hprod
    have hqs : q ∈ s := Multiset.mem_toFinset.mpr hqnf
    by_cases hZq : MvPolynomial.degreeOf 2 q = 0
    · left
      rw [hcpoly, ← hCeval _ P, map_prod]
      exact prod_eq_zero (mem_filter.mpr ⟨hqs, hZq⟩) hq0
    · right
      have hqP : q ∈ sP := mem_filter.mpr ⟨hqs, hZq⟩
      refine ⟨eq ⟨q, hqP⟩, (iterateFrobeniusEquiv L p (κf q)).symm α,
        (iterateFrobeniusEquiv L p (κf q)).symm β, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β
      · simp only [Equiv.symm_apply_apply]
        exact hcov q hqP α β P hq0 _ _ ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α)
          ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β)
  · simp only [hcpoly]
    exact card_lines_le hc0

end L43

section Final

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **Affine MCA, counting form, unconditional** (Annex B, `thm:mca-affine`). -/
theorem card_excSet_le_nAff' (p : ℕ) [Fact p.Prime] [CharP F p] (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B :=
  card_excSet_le_nAff_of_lemma43 dom hadm (lemma43 (p := p) D _) f g

/-- **One affine fold round, unconditional** (Annex B, `lem:fold-list`, counting form). -/
theorem card_foldBad_le_nAff' [DecidableEq F] (p : ℕ) [Fact p.Prime] [CharP F p] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) :=
  card_foldBad_le_nAff_of_lemma43 dom f g hgap hadm (lemma43 (p := p) D _) Λ₀ Λ₁ c hviol
    u₀ v c₀ c₁

end Final

end

end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffLemma43

section ScopeLvm6AffFoldRel
-- Vendored for lvm6 (WP M1) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFoldRel.lean` @ fdb317982 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFoldRel

  The fold round's escape count relativised to a predicate on pairs of tuples, pulled back to the
  fold's tuples through the pairs near them.
-/




/-!
# An affine fold round, relativised

`card_foldBad_le` (`lem:fold-list`) counts the challenges `(α, β)` after which some tuple of
`lst(fold; A, d)` satisfies the new claim, when every pair of `lst(f, g; A − 1, d)` violates the
old one. The agreement-set extractor's invariant only asks this of the pairs satisfying a
predicate `Bp` (those whose descent is bad), and of the fold's tuples all of whose near pairs
satisfy it:

* `NearPair dom f g d S p`: both halves of `p` have degree at most `d` and agree with `(f, g)` on
  all of `S` but at most one point, the agreement loss of `thm:mca-affine`.
* `foldBadR`: the challenges after which a tuple `P` of the fold's list, every near pair of whose
  agreement set satisfies `Bp`, satisfies the new claim.
* `card_foldBadR_le`: if every pair of `lst(f, g; A − 1, d)` satisfying `Bp` violates the old
  claim, at most `|excSet(g, f)| + 2 jl n (A − 1) d |F|` such challenges. Outside the exceptional
  pairs, `P`'s MCA witness is a near pair, so it satisfies `Bp`, and the count is
  `card_foldBad_le`'s over the pairs satisfying `Bp`.
* `card_foldBadR_le_nAff'`: with the unconditional MCA count, `nAff + 2 jl n (A − 1) d |F|`.

With `Bp` true this is `card_foldBad_le`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

open Classical in
/-- **A near pair**: `p = (F, G)` has both halves of degree at most `d`, and agrees with `(f, g)`
on all of `S` but at most one point. -/
def NearPair (dom : ι ↪ F) (f g : ρ → ι → F) (d : ℕ) (S : Finset ι)
    (p : (ρ → F[X]) × (ρ → F[X])) : Prop :=
  DegLE d p.1 ∧ DegLE d p.2 ∧
    (S.filter fun x ↦ ∃ r, (p.1 r).eval (dom x) ≠ f r x ∨ (p.2 r).eval (dom x) ≠ g r x).card ≤ 1

open Classical in
/-- **The fold round's relativised escapes**: the challenges `(α, β)` after which some tuple of
`lst(fold; A, d)`, every near pair of whose agreement set satisfies `Bp`, satisfies the new
claim. -/
noncomputable def foldBadR (dom : ι ↪ F) (f g : ρ → ι → F) (A d : ℕ)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c u₀ v c₀ c₁ : F)
    (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop) : Finset (F × F) :=
  univ.filter fun t ↦ ∃ P ∈ tupleList dom (foldW dom f g t.1 t.2) A d,
    (∀ p, NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p → Bp p) ∧
      ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ P

variable [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}

/-- **`lem:fold-list`, relativised.** Let every pair of `lst(f, g; A - 1, d)` satisfying `Bp`
violate the claim `Λ₀ F + Λ₁ G = c`. For every table `u₀ v c₀ c₁`, at most
`|excSet(g, f)| + 2 jl n (A - 1) d |F|` challenges `(α, β)` let a tuple of `lst(fold; A, d)`, all
of whose near pairs satisfy `Bp`, satisfy the new claim. -/
theorem card_foldBadR_le (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := (pairList dom f g (A - 1) d).filter Bp
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub : foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht
    obtain ⟨P, hP, hpull, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    set S := agree dom P (comb dom g f t.1 t.2) with hS
    have hagr : S.filter (fun x ↦ ¬ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x) ⊆ agree dom p.1 f ∩ agree dom p.2 g := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.mp hx
      simp only [not_exists, not_or, not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS : A ≤ S.card := hP.2
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x ↦ ∃ r,
      (U r).eval (dom x) ≠ g r x ∨ (V r).eval (dom x) ≠ f r x)
    have hloss' : (S.filter fun x ↦ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x).card ≤ 1 := by
      convert hloss
    have hA1 : A - 1 ≤ (agree dom p.1 f ∩ agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear : NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p := by
      refine ⟨hdV, hU, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter, hS, foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp : p ∈ pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV, hU, hA1⟩, hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _ = _ := by ring

/-- **One affine fold round, relativised and unconditional**: at most
`nAff + 2 jl n (A - 1) d |F|` escapes. -/
theorem card_foldBadR_le_nAff' (p : ℕ) [Fact p.Prime] [CharP F p] {m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Bp q → Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have h := card_foldBadR_le dom f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  have hmca := card_excSet_le_nAff' p dom hadm g f
  calc ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ)
      ≤ ((excSet dom g f d A).card : ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffFoldRel

section ScopeLvm6Aff
-- New for lvm6 (WP M1). The affine MCA (CWYZ26) in the form the affine opening (WP W1) consumes.
-- Paper: Chiesa–Weissenberg–Yogev–Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", cited as
-- CWYZ26. The proofs are the vendored leanVM `AffineCombiner*` files (`Lvm6Aff*`, Apache-2.0, see
-- `LICENSE-leanVM`, `LICENSE-ArkLib`, `LICENSE-CompPoly`); this module only removes the characteristic
-- argument (`p := ringChar F`) and names the three statements for lvm6.



/-!
# The affine MCA for lvm6 (BLUEPRINT T3)

Fix a finite field `F`, an evaluation domain `dom : ι ↪ F` of `n = |ι|` points, the two halves
`f g : ρ → ι → F` of an interleaved word (lanes `ρ`), a degree `d`, an agreement `A` with
`(A − 1)² > n d`, and interpolation parameters `(m, D, B)` with `Admissible n d A m D B`. Write
`L = jl n (A − 1) d` (the Johnson list bound at `A − 1`) and `q = |F|`.

* `card_excSet_le_nAff`: **affine MCA** (CWYZ26 Thm 1.1/4.10, Annex B `thm:mca-affine`). At most
  `nAff q n d A m D B = q² · ε_aff` pairs `(α, β)` are exceptional for the combiner `f + (α + β x) g`.
* `card_foldBad_le_nAff`: **one affine fold round** (Annex B `lem:fold-list`). If every pair of
  `lst(f, g; A − 1, d)` violates the running claim `Λ₀ F + Λ₁ G = c`, then at most
  `nAff + 2 L q` challenges `(α, β)` let a tuple of `lst(g + (α + β x) f; A, d)` satisfy the folded
  claim. Over `q²` challenges this is the escape `ε_aff + 2L/q` of BLUEPRINT §4's fold group
  (numerator `q · ε_aff + 2L` over `q`).
* `card_foldBadR_le_nAff`: the same, **relativised** to a predicate `Bp` on pairs, the form the
  agreement-set extractor's descent invariant uses (leanVM `Whir/Sound/FoldRoundCwyz`, which calls
  it at `p = 2`): only pairs satisfying `Bp` must violate the claim, and only fold tuples all of
  whose near pairs satisfy `Bp` are counted. With `Bp = True` it is `card_foldBad_le_nAff`.

No hypothesis on the characteristic: a finite field has prime characteristic `ringChar F`.
-/

namespace Lvm6.Aff

open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **Affine MCA, counting form** (CWYZ26 Thm 4.10; Annex B `thm:mca-affine`): at admissible
`(m, D, B)`, at most `nAff |F| n d A m D B = |F|² ε_aff` exceptional pairs `(α, β)`. -/
theorem card_excSet_le_nAff (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  have := ringChar.charP F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_excSet_le_nAff' (ringChar F) dom hadm f g

/-- **One affine fold round** (Annex B `lem:fold-list`, counting form; BLUEPRINT T3): at most
`nAff + 2 jl n (A − 1) d |F|` escapes `(α, β)`. -/
theorem card_foldBad_le_nAff [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have := ringChar.charP F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_foldBad_le_nAff' (ringChar F) dom f g hgap hadm Λ₀ Λ₁ c hviol u₀ v c₀ c₁

/-- **One affine fold round, relativised** (the form W1's descent invariant consumes): if every
pair of `lst(f, g; A − 1, d)` satisfying `Bp` violates the claim, at most
`nAff + 2 jl n (A − 1) d |F|` challenges `(α, β)` let a fold tuple all of whose near pairs satisfy
`Bp` satisfy the folded claim. -/
theorem card_foldBadR_le_nAff [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Bp q → Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have := ringChar.charP F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_foldBadR_le_nAff' dom f g (ringChar F) hgap hadm Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁

end Lvm6.Aff

end ScopeLvm6Aff
