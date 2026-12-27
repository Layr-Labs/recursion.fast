import PackedBundle0016
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Free

section ScopeLvm6AffParams
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerParams.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerParams

  The interpolation parameters of the affine MCA error and the error's numerator, as decidable
  integer conditions. Candidate for ArkLib.
-/




/-!
# Interpolation parameters

Annex B of the leanVM specification, `def:epsaff`, and the Rust that checks the
deployed parameters (`crates/pcs/src/whir_config/affine_mca.rs`: `interpolation_m`,
`interpolation_holds`, `hypotheses`, `affine_error_log2`, `combiner_within`). For integers
`1 ≤ d < A ≤ n` and positive `m, D, B`:

* `bigM d A m D = min(D, ⌊(m A - D - 1) / d⌋)` (`M`);
* `unknowns d A m D = Σ_{j ≤ M} (m A - D - d j)(D - j + 1)` and
  `equations n d A m D = n Σ_{s ≤ min(m - 1, M)} (m - s)(D - s + 1)`, the two sides of the
  interpolation inequality ([CWYZ26], Lemma 4.2, (4.5)), in natural numbers (truncated
  subtraction is the Annex's `max(0, ·)`; every summand on the left is positive for `j ≤ M`);
* `Admissible n d A m D B`: (i) `M ≥ 1`, (ii) `equations < unknowns`, (iii) `d + 1 < B < A` and
  `B² > n (d + 1)`, with `1 ≤ d` and `A ≤ n`; decidable, so a concrete instance is checked by
  `decide`;
* `nAff q n d A m D B = D² + jl n B (d + 1) max(q, C(n, 2)) + 4 d² M² D³ (n / (A - B))²`, the
  numerator of `ε_aff = nAff / q²` at one admissible triple. `nAffPersistent` is its middle term
  and `nAffRest` the other two.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset

section

/-- `M = min(D, ⌊(m A - D - 1) / d⌋)`. -/
def bigM (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)

/-- The unknowns of the interpolation, `Σ_{j ≤ M} (m A - D - d j)(D - j + 1)`. -/
def unknowns (d A m D : ℕ) : ℕ :=
  ∑ j ∈ range (bigM d A m D + 1), (m * A - D - d * j) * (D - j + 1)

/-- The equations of the interpolation, `n Σ_{s ≤ min(m - 1, M)} (m - s)(D - s + 1)`. -/
def equations (n d A m D : ℕ) : ℕ :=
  n * ∑ s ∈ range (min (m - 1) (bigM d A m D) + 1), (m - s) * (D - s + 1)

/-- **Admissible interpolation parameters** (Annex B, `def:epsaff`), with the standing
hypotheses `1 ≤ d` and `A ≤ n` (the Rust's `hypotheses`). -/
def Admissible (n d A m D B : ℕ) : Prop :=
  1 ≤ d ∧ A ≤ n ∧ 1 ≤ m ∧ 1 ≤ bigM d A m D ∧ equations n d A m D < unknowns d A m D ∧
    d + 1 < B ∧ B < A ∧ n * (d + 1) < B * B

instance (n d A m D B : ℕ) : Decidable (Admissible n d A m D B) := by
  unfold Admissible; infer_instance

/-- The persistent term of the affine MCA count, `jl n B (d + 1) max(q, C(n, 2))`. -/
def nAffPersistent (q n d B : ℕ) : ℕ := jl n B (d + 1) * max q (n.choose 2)

/-- The other two terms, `D² + 4 d² M² D³ (n / (A - B))²`. -/
def nAffRest (n d A m D B : ℕ) : ℚ :=
  (D : ℚ) ^ 2 + 4 * (d : ℚ) ^ 2 * (bigM d A m D : ℚ) ^ 2 * (D : ℚ) ^ 3 *
    ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2

/-- **The affine MCA count** at one admissible triple:
`D² + jl n B (d + 1) max(q, C(n, 2)) + 4 d² M² D³ (n / (A - B))²`; `ε_aff` is the least of these
over admissible triples, divided by `q²`. -/
def nAff (q n d A m D B : ℕ) : ℚ := nAffPersistent q n d B + nAffRest n d A m D B

/-- The example of [CWYZ26, Remark 5.3] and of the Rust's `worked_example` test:
`n = 2^20`, `d = 2^18`, `A = 576717`, `m = 3`, `D = 49`, `B = 567980`. -/
example : bigM (2 ^ 18) 576717 3 49 = 6 ∧ jl (2 ^ 20) 567980 (2 ^ 18 + 1) = 6 ∧
    jl (2 ^ 20) (576717 - 1) (2 ^ 18) = 5 := by
  decide +kernel

example : Admissible (2 ^ 20) (2 ^ 18) 576717 3 49 567980 := by
  decide +kernel

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffParams

section ScopeLvm6AffDefs
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDefs.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerDefs

  Polynomial tuples against interleaved words, the affine combiner `f + (α + β x) g`, witnesses
  with agreement loss one, exceptional coefficient pairs, and the lists of close tuples.
  Candidate for ArkLib.
-/






/-!
# Affine combiners: definitions

The objects of [CWYZ26], Section 1.1 and Definition 3.1, for interleaved words, as Annex B
of the leanVM specification (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`)
uses them in `thm:mca-affine` and `lem:fold-list`. Fix a field `F`, a domain `dom : ι ↪ F` of
`n = |ι|` points and a finite lane index `ρ`.

* A *tuple* is `P : ρ → F[X]`, of degree at most `d` (`DegLE d P`) when every lane is.
* `agree dom P w`: the coordinates where every lane of `P` agrees with the word `w : ρ → ι → F`.
* `comb dom f g α β`: the affine combination `f + (α + β x) g`, lane by lane.
* `IsWitness dom f g d α β P U V`: `deg U ≤ d`, `deg V ≤ d - 1`, `P = U + (α + β X) V`, and
  `U = f`, `V = g` on all but at most one coordinate of `agree P (comb f g α β)` (agreement loss
  one).
* `IsExceptional dom f g d A α β`: some tuple of degree at most `d` agrees with the combination on
  at least `A` coordinates and has no witness. `excSet` is the set of these pairs, and
  `[CWYZ26, Thm. 4.10]` bounds its size (`thm:mca-affine` in counting form).
* `pairList dom f g A d`: the pairs of tuples of degree at most `d` agreeing with `(f, g)` on a
  common set of at least `A` coordinates (the Annex's `lst(orc; A, d)` for the interleaved word
  with halves `f` and `g`), and `tupleList dom w A d` the tuples close to one word.

`card_pairList_le_jl` is the Johnson bound for `pairList`: two distinct pairs of degree at most
`d` agree on at most `d` coordinates.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F : Type*} [Field F] {ι ρ : Type*}

/-- Every lane of `P` has degree at most `d`. -/
def DegLE (d : ℕ) (P : ρ → F[X]) : Prop := ∀ r, (P r).natDegree ≤ d

/-- The affine combiner `α + β X`. -/
noncomputable def lin (α β : F) : F[X] := C α + C β * X

@[simp] theorem eval_lin (α β x : F) : (lin α β).eval x = α + β * x := by simp [lin]

/-- The affine combination `f + (α + β x) g` of two words, lane by lane. -/
def comb (dom : ι ↪ F) (f g : ρ → ι → F) (α β : F) : ρ → ι → F :=
  fun r x ↦ f r x + (α + β * dom x) * g r x

variable [Fintype ι] [DecidableEq ι] [Fintype ρ]

open Classical in
/-- The coordinates where every lane of `P` agrees with the word `w`. -/
noncomputable def agree (dom : ι ↪ F) (P : ρ → F[X]) (w : ρ → ι → F) : Finset ι :=
  univ.filter fun x ↦ ∀ r, (P r).eval (dom x) = w r x

omit [DecidableEq ι] in
@[simp] theorem mem_agree (dom : ι ↪ F) (P : ρ → F[X]) (w : ρ → ι → F) (x : ι) :
    x ∈ agree dom P w ↔ ∀ r, (P r).eval (dom x) = w r x := by
  classical
  simp [agree]

open Classical in
/-- **A witness with agreement loss one** ([CWYZ26, Section 1.1]): `deg U ≤ d`, `deg V ≤ d - 1`,
`P = U + (α + β X) V`, and at most one coordinate where `P` agrees with `f + (α + β x) g` has
`U ≠ f` or `V ≠ g` in some lane. -/
def IsWitness (dom : ι ↪ F) (f g : ρ → ι → F) (d : ℕ) (α β : F) (P U V : ρ → F[X]) : Prop :=
  DegLE d U ∧ DegLE (d - 1) V ∧ (∀ r, P r = U r + lin α β * V r) ∧
    ((agree dom P (comb dom f g α β)).filter fun x ↦
      ∃ r, (U r).eval (dom x) ≠ f r x ∨ (V r).eval (dom x) ≠ g r x).card ≤ 1

/-- **An exceptional pair** ([CWYZ26, Definition 3.1]): some tuple of degree at most `d` agrees
with `f + (α + β x) g` on at least `A` coordinates and has no witness with agreement loss one. -/
def IsExceptional (dom : ι ↪ F) (f g : ρ → ι → F) (d A : ℕ) (α β : F) : Prop :=
  ∃ P : ρ → F[X], DegLE d P ∧ A ≤ (agree dom P (comb dom f g α β)).card ∧
    ¬ ∃ U V, IsWitness dom f g d α β P U V

open Classical in
/-- The exceptional pairs. `[CWYZ26, Thm. 4.10]` bounds their number; divided by `|F|²` it is the
affine MCA error `ε_aff` of Annex B, `def:epsaff`. -/
noncomputable def excSet [Fintype F] (dom : ι ↪ F) (f g : ρ → ι → F) (d A : ℕ) :
    Finset (F × F) :=
  univ.filter fun p ↦ IsExceptional dom f g d A p.1 p.2

omit [DecidableEq ι] in
@[simp] theorem mem_excSet [Fintype F] (dom : ι ↪ F) (f g : ρ → ι → F) (d A : ℕ) (p : F × F) :
    p ∈ excSet dom f g d A ↔ IsExceptional dom f g d A p.1 p.2 := by
  classical
  simp [excSet]

/-! ## Root counting -/

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
/-- A nonzero polynomial vanishes at no more domain points than its degree. -/
theorem card_filter_eval_eq_zero_le (dom : ι ↪ F) {D : F[X]} (hD : D ≠ 0) (S : Finset ι)
    (hS : ∀ x ∈ S, D.eval (dom x) = 0) : S.card ≤ D.natDegree := by
  classical
  calc S.card ≤ D.roots.toFinset.card :=
        Finset.card_le_card_of_injOn dom (fun x hx ↦ by
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          exact (mem_roots hD).mpr (hS x hx)) (dom.injective.injOn)
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := card_roots' D

/-- Two tuples of degree at most `d` that differ agree on at most `d` coordinates. -/
theorem card_inter_agree_le (dom : ι ↪ F) {d : ℕ} {P P' : ρ → F[X]} (hP : DegLE d P)
    (hP' : DegLE d P') (hne : P ≠ P') (w : ρ → ι → F) (S : Finset ι)
    (hS : S ⊆ agree dom P w ∩ agree dom P' w) : S.card ≤ d := by
  obtain ⟨r, hr⟩ : ∃ r, P r ≠ P' r := by
    by_contra h
    exact hne (funext fun r ↦ not_not.mp ((not_exists.mp h) r))
  refine (card_filter_eval_eq_zero_le dom (sub_ne_zero.mpr hr) S fun x hx ↦ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hP r) (hP' r)))
  have h := Finset.mem_inter.mp (hS hx)
  rw [eval_sub, (mem_agree dom P w x).mp h.1 r, (mem_agree dom P' w x).mp h.2 r, sub_self]

/-! ## Finiteness of bounded-degree tuples -/

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
/-- Over a finite field, there are finitely many polynomials of degree at most `d`. -/
theorem finite_natDegree_le [Finite F] (d : ℕ) : {P : F[X] | P.natDegree ≤ d}.Finite := by
  refine Set.Finite.of_finite_image (f := fun P : F[X] ↦ fun i : Fin (d + 1) ↦ P.coeff i)
    (Set.toFinite _) fun P hP Q hQ h ↦ Polynomial.ext fun i ↦ ?_
  by_cases hi : i ≤ d
  · exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((show P.natDegree ≤ d from hP).trans_lt (not_le.mp hi)),
      coeff_eq_zero_of_natDegree_lt ((show Q.natDegree ≤ d from hQ).trans_lt (not_le.mp hi))]

omit [Fintype ι] [DecidableEq ι] in
/-- Over a finite field, there are finitely many tuples of degree at most `d`. -/
theorem finite_degLE [Finite F] (d : ℕ) : {P : ρ → F[X] | DegLE d P}.Finite := by
  have : {P : ρ → F[X] | DegLE d P} = Set.pi Set.univ fun _ ↦ {P : F[X] | P.natDegree ≤ d} := by
    ext P; simp [DegLE]
  rw [this]
  exact Set.Finite.pi fun _ ↦ finite_natDegree_le d

/-! ## Lists -/

section Lists

variable [Finite F] (dom : ι ↪ F)

/-- The pairs of tuples of degree at most `d` agreeing with `(f, g)` on a common set of at least
`A` coordinates. -/
noncomputable def pairList (f g : ρ → ι → F) (A d : ℕ) : Finset ((ρ → F[X]) × (ρ → F[X])) :=
  Set.Finite.toFinset
    (s := {p : (ρ → F[X]) × (ρ → F[X]) |
      DegLE d p.1 ∧ DegLE d p.2 ∧ A ≤ (agree dom p.1 f ∩ agree dom p.2 g).card})
    (((finite_degLE d).prod (finite_degLE d)).subset
      fun p (hp : DegLE d p.1 ∧ DegLE d p.2 ∧ _) ↦ ⟨hp.1, hp.2.1⟩)

@[simp] theorem mem_pairList (f g : ρ → ι → F) (A d : ℕ) (p : (ρ → F[X]) × (ρ → F[X])) :
    p ∈ pairList dom f g A d ↔
      DegLE d p.1 ∧ DegLE d p.2 ∧ A ≤ (agree dom p.1 f ∩ agree dom p.2 g).card := by
  simp [pairList]

/-- The tuples of degree at most `d` agreeing with `w` on at least `A` coordinates. -/
noncomputable def tupleList (w : ρ → ι → F) (A d : ℕ) : Finset (ρ → F[X]) :=
  Set.Finite.toFinset (s := {P : ρ → F[X] | DegLE d P ∧ A ≤ (agree dom P w).card})
    ((finite_degLE d).subset fun P (hP : DegLE d P ∧ _) ↦ hP.1)

omit [DecidableEq ι] in
@[simp] theorem mem_tupleList (w : ρ → ι → F) (A d : ℕ) (P : ρ → F[X]) :
    P ∈ tupleList dom w A d ↔ DegLE d P ∧ A ≤ (agree dom P w).card := by
  simp [tupleList]

/-- **Johnson bound for pairs of tuples** (Annex B, `thm:johnson-interleaved`): with `A² > n d`,
at most `jl n A d` pairs of tuples of degree at most `d` agree with `(f, g)` on a common set of
`A` coordinates. -/
theorem card_pairList_le_jl (f g : ρ → ι → F) (A d : ℕ) (hgap : Fintype.card ι * d < A * A) :
    (pairList dom f g A d).card ≤ jl (Fintype.card ι) A d := by
  have key : ∀ p ∈ pairList dom f g A d, ∀ p' ∈ pairList dom f g A d, p ≠ p' →
      ((agree dom p.1 f ∩ agree dom p.2 g) ∩ (agree dom p'.1 f ∩ agree dom p'.2 g)).card ≤ d := by
    intro p hp p' hp' hne
    rw [mem_pairList] at hp hp'
    by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact card_inter_agree_le dom hp.2.1 hp'.2.1 h2 g _ fun x hx ↦ by
        simp only [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.2, hx.2.2⟩
    · exact card_inter_agree_le dom hp.1 hp'.1 h1 f _ fun x hx ↦ by
        simp only [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.1, hx.2.1⟩
  classical
  exact card_le_jl (pairList dom f g A d) (fun p ↦ agree dom p.1 f ∩ agree dom p.2 g) A d
    (fun p hp ↦ ((mem_pairList dom f g A d p).mp hp).2.2) key hgap

end Lists

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffDefs

section ScopeLvm6AffYZDegree
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerYZDegree.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerYZDegree

  The `(Y, Z)`-degree of a trivariate polynomial, its additivity over products, and monotonicity
  under divisibility. Candidate for ArkLib.
-/





/-!
# The `(Y, Z)`-degree

`yzDeg Q = max_{m ∈ supp Q} (m₁ + m₂)`, the total degree in the variables `1, 2` (`Y`, `Z`) of
`Q ∈ L[X, Y, Z]`. It is the total degree of `yzSplit Q ∈ L[X][Y, Z]` (`X` moved into the
coefficients), so it is additive over products of nonzero polynomials (`yzDeg_mul`) and monotone
under divisibility (`yzDeg_le_of_dvd`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Polynomial

section

variable {L : Type*} [Field L]

/-- The exponent `(a, b, c)`. -/
noncomputable def tri (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp] theorem tri_zero (a b c : ℕ) : tri a b c 0 = a := rfl
@[simp] theorem tri_one (a b c : ℕ) : tri a b c 1 = b := rfl
@[simp] theorem tri_two (a b c : ℕ) : tri a b c 2 = c := rfl

theorem tri_eq (m : Fin 3 →₀ ℕ) : tri (m 0) (m 1) (m 2) = m := by
  ext i; fin_cases i <;> rfl

/-- The `(Y, Z)`-degree. -/
noncomputable def yzDeg (Q : MvPolynomial (Fin 3) L) : ℕ := Q.support.sup fun m ↦ m 1 + m 2

theorem le_yzDeg {Q : MvPolynomial (Fin 3) L} {m : Fin 3 →₀ ℕ} (hm : m ∈ Q.support) :
    m 1 + m 2 ≤ yzDeg Q :=
  Finset.le_sup (f := fun m : Fin 3 →₀ ℕ ↦ m 1 + m 2) hm

theorem yzDeg_le_iff {Q : MvPolynomial (Fin 3) L} {D : ℕ} :
    yzDeg Q ≤ D ↔ ∀ m ∈ Q.support, m 1 + m 2 ≤ D := Finset.sup_le_iff

/-- `X` moved into the coefficients: `L[X, Y, Z] → L[X][Y, Z]`. -/
noncomputable def yzSplit : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 2) L[X] :=
  MvPolynomial.aeval ![MvPolynomial.C X, MvPolynomial.X 0, MvPolynomial.X 1]

/-- The exponent `(b, c)`. -/
noncomputable def duo (b c : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![b, c]

theorem coeff_yzSplit (Q : MvPolynomial (Fin 3) L) (n : Fin 2 →₀ ℕ) (k : ℕ) :
    ((yzSplit Q).coeff n).coeff k = Q.coeff (tri k (n 0) (n 1)) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have himg : yzSplit (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (duo (m 1) (m 2)) (C c * X ^ m 0) := by
      rw [yzSplit, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ← MvPolynomial.C_pow]
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_mul, Finsupp.prod_fintype _ _
        (fun _ ↦ pow_zero _)]
      simp only [MvPolynomial.algebraMap_apply, algebraMap_eq, Fin.isValue, MvPolynomial.C_pow, duo,
          Finsupp.equivFunOnFinite_symm_apply_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [himg, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : duo (m 1) (m 2) = n ∧ m 0 = k ↔ m = tri k (n 0) (n 1) := by
      constructor
      · rintro ⟨h, rfl⟩
        rw [← tri_eq m]
        congr 1
        · exact congrArg (· 0) h
        · exact congrArg (· 1) h
      · rintro rfl
        refine ⟨?_, rfl⟩
        ext i; fin_cases i <;> rfl
    by_cases hm : m = tri k (n 0) (n 1)
    · have hd : duo (n 0) (n 1) = n := by ext i; fin_cases i <;> rfl
      subst hm
      simp only [Fin.isValue, tri_one, tri_two, hd, ↓reduceIte, tri_zero, coeff_C_mul, coeff_X_pow,
          mul_one]
    · have hn : ¬ (duo (m 1) (m 2) = n ∧ m 0 = k) := mt hiff.mp hm
      by_cases h1 : duo (m 1) (m 2) = n
      · have h0 : m 0 ≠ k := fun h0 ↦ hn ⟨h1, h0⟩
        simp only [Fin.isValue, h1, ↓reduceIte, coeff_C_mul, coeff_X_pow, Ne.symm h0, mul_zero, hm]
      · simp only [Fin.isValue, h1, ↓reduceIte, coeff_zero, hm]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_add, hp, Fin.isValue, hq]

theorem yzSplit_ne_zero {Q : MvPolynomial (Fin 3) L} (hQ : Q ≠ 0) : yzSplit Q ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hQ
  intro h
  apply hm
  have := coeff_yzSplit Q (duo (m 1) (m 2)) (m 0)
  rw [h] at this
  simp only [AddMonoidAlgebra.coeff_zero, Fin.isValue, Finsupp.coe_zero, Pi.zero_apply,
      coeff_zero] at this
  rw [← tri_eq m]
  exact this.symm

/-- `yzDeg` is the total degree of the split. -/
theorem totalDegree_yzSplit (Q : MvPolynomial (Fin 3) L) : (yzSplit Q).totalDegree = yzDeg Q := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, ((yzSplit Q).coeff n).coeff k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact MvPolynomial.mem_support_iff.mp hn (Polynomial.ext fun k ↦ by simp only [hc k,
          coeff_zero])
    rw [coeff_yzSplit] at hk
    have := le_yzDeg (MvPolynomial.mem_support_iff.mpr hk)
    simp only [tri_one, tri_two] at this
    simpa only [implies_true, Finsupp.sum_fintype, Fin.sum_univ_two, Fin.isValue,
        ge_iff_le] using this
  · refine Finset.sup_le fun m hm ↦ ?_
    have hc : ((yzSplit Q).coeff (duo (m 1) (m 2))).coeff (m 0) ≠ 0 := by
      rw [coeff_yzSplit]
      have : tri (m 0) (duo (m 1) (m 2) 0) (duo (m 1) (m 2) 1) = m := tri_eq m
      rw [this]
      exact MvPolynomial.mem_support_iff.mp hm
    have hmem : duo (m 1) (m 2) ∈ (yzSplit Q).support :=
      MvPolynomial.mem_support_iff.mpr (fun h ↦ hc (by rw [h]; simp only [Fin.isValue, coeff_zero]))
    have := MvPolynomial.le_totalDegree hmem
    simpa only [Fin.isValue, ge_iff_le, duo, implies_true, Finsupp.sum_fintype,
        Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using this

/-- **Additivity of the `(Y, Z)`-degree.** -/
theorem yzDeg_mul {P Q : MvPolynomial (Fin 3) L} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    yzDeg (P * Q) = yzDeg P + yzDeg Q := by
  rw [← totalDegree_yzSplit, ← totalDegree_yzSplit, ← totalDegree_yzSplit, map_mul,
    MvPolynomial.totalDegree_mul_of_isDomain (yzSplit_ne_zero hP) (yzSplit_ne_zero hQ)]

theorem yzDeg_le_of_dvd {P Q : MvPolynomial (Fin 3) L} (h : P ∣ Q) (hQ : Q ≠ 0) :
    yzDeg P ≤ yzDeg Q := by
  obtain ⟨c, rfl⟩ := h
  rw [yzDeg_mul (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)]
  omega

theorem yzDeg_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) L)
    (hf : ∀ i ∈ s, f i ≠ 0) : yzDeg (∏ i ∈ s, f i) = ∑ i ∈ s, yzDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [yzDeg, Finset.prod_empty, MvPolynomial.support_one, Fin.isValue,
      Finset.sup_singleton, Finsupp.coe_zero, Pi.zero_apply, add_zero, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, yzDeg_mul (hf a (by simp only [
        Finset.mem_insert, true_or]))
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (by simp only [Finset.mem_insert, hi, or_true])),
      ih fun i hi ↦ hf i (by simp only [Finset.mem_insert, hi, or_true])]

end

end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffYZDegree

section ScopeLvm6AffDeployed
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDeployed.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerDeployed

  A Boolean check of one fold round's interpolation parameters, as the Rust's `combiner_within`
  checks them, and its soundness: the parameters are admissible and the round's escape count
  `q · nAff + 2 L q²` is at most `budget · q²`.
-/





/-!
# Checking a fold round

Round `j` (`1 ≤ j ≤ k`) of a level with `κ` message variables, rate exponent `R`, `k` fold rounds
and final threshold `Aend` is analysed (Annex B, `thm:rbr`) on `n = 2^(κ+R)` points at the level's
final degree `d = 2^κ - 1 + k` and threshold `A = Aend - (k - j)` (`roundN`, `roundD`, `roundA`).
`foldRoundOK κ R k Aend j m D B budget` checks, in natural numbers:

* `Admissible n d A m D B` and `n d < (A - 1)²`;
* `n (n - 1) / 2 ≤ q` with `q = 2^128` (`qE`), so `max(q, C(n, 2)) = q`;
* `jl n B (d + 1) + 2 jl n (A - 1) d ≤ budget`;
* `D² (A - B)² + 4 d² M² D³ n² ≤ (budget - jl n B (d + 1) - 2 jl n (A - 1) d) q (A - B)²`,
  `crates/pcs/src/whir_config/affine_mca.rs`, `combiner_within`, exactly.

`foldRoundOK_sound`: a passing round has `Admissible`, `n d < (A - 1)²`, and the fold row `q · nAff + 2 jl n (A - 1) d q² ≤ budget q²`
(in `ℚ`), which with `card_foldBad_le_nAff_of_lemma43` bounds the round's escapes `(α, β)` by
`budget · q`, a probability of `budget / q`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset

section

/-- `|E| = 2^128`. -/
abbrev qE : ℕ := 2 ^ 128

/-- The block length `2^(κ + R)`. -/
def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)

/-- The degree bound of every round of a level of `k` folds, `2^κ - 1 + k`. -/
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k

/-- Round `j`'s threshold `Aend - (k - j)`. -/
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)

/-! ## Closed forms of the interpolation sums -/

/-- Six times `Σ_{j ≤ N} (c - d j)(e - j)`, in closed form. -/
def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)

/-- The closed form of `Σ_{j ≤ N} (c - d j)(e - j)` when every term is a product of naturals. -/
theorem six_mul_sum_eq (c d e N : ℕ) (hc : d * N ≤ c) (he : N ≤ e) :
    6 * ((∑ j ∈ range (N + 1), (c - d * j) * (e - j) : ℕ) : ℤ) = sixSum c d e N := by
  induction N with
  | zero => simp [sixSum]; ring
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_add, mul_add, ih (le_trans (Nat.mul_le_mul_left _
      (Nat.le_succ N)) hc) (by omega), Nat.cast_mul, Nat.cast_sub hc, Nat.cast_sub he]
    simp only [sixSum]
    push_cast
    ring

/-- `Admissible`, with the interpolation sums in closed form. -/
def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)

theorem admissible_of_fast {n d A m D B : ℕ} (h : admissibleFast n d A m D B = true) :
    Admissible n d A m D B := by
  simp only [admissibleFast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hAn⟩, hm⟩, hM⟩, hineq⟩, hB1⟩, hBA⟩, hB2⟩ := h
  refine ⟨hd, hAn, hm, hM, ?_, hB1, hBA, hB2⟩
  set M := bigM d A m D
  have hMD : M ≤ D := min_le_left _ _
  have hdM : d * M ≤ m * A - D := by
    have : M ≤ (m * A - D - 1) / d := min_le_right _ _
    have h2 := Nat.mul_le_mul_left d this
    have h3 := Nat.mul_div_le (m * A - D - 1) d
    omega
  have hU : 6 * ((unknowns d A m D : ℕ) : ℤ) = sixSum (m * A - D) d (D + 1) M := by
    have hs : unknowns d A m D =
        ∑ j ∈ range (M + 1), (m * A - D - d * j) * (D + 1 - j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have : j ≤ D := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hMD
      congr 1
      omega
    rw [hs]
    exact six_mul_sum_eq _ _ _ _ hdM (by omega)
  set N := min (m - 1) M
  have hNM : N ≤ M := min_le_right _ _
  have hE : 6 * ((equations n d A m D : ℕ) : ℤ) = n * sixSum m 1 (D + 1) N := by
    have hs : ∑ s ∈ range (N + 1), (m - s) * (D - s + 1) =
        ∑ s ∈ range (N + 1), (m - 1 * s) * (D + 1 - s) := by
      refine sum_congr rfl fun s hs ↦ ?_
      have : s ≤ D := (Nat.lt_succ_iff.mp (mem_range.mp hs)).trans (hNM.trans hMD)
      rw [one_mul]
      congr 1
      omega
    rw [equations, Nat.cast_mul, ← mul_assoc, mul_comm 6, mul_assoc, hs,
      six_mul_sum_eq _ _ _ _ (by have := min_le_left (m - 1) M; omega) (by omega)]
  have : 6 * ((equations n d A m D : ℕ) : ℤ) < 6 * ((unknowns d A m D : ℕ) : ℤ) := by
    rw [hU, hE]; exact hineq
  exact_mod_cast (lt_of_mul_lt_mul_left this (by norm_num))

/-- **The check of one fold round**, as the Rust's `check_fold_round`. -/
def foldRoundOK (κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)

/-- **Soundness of the round check**: admissibility, the Johnson hypothesis, and the fold row
`q · nAff + 2 jl n (A - 1) d q² ≤ budget q²`. -/
theorem foldRoundOK_sound {κ R k Aend j m D B budget : ℕ}
    (h : foldRoundOK κ R k Aend j m D B budget = true) :
    Admissible (roundN κ R) (roundD κ k) (roundA k Aend j) m D B ∧
      roundN κ R * roundD κ k < (roundA k Aend j - 1) * (roundA k Aend j - 1) ∧
      (qE : ℚ) * nAff qE (roundN κ R) (roundD κ k) (roundA k Aend j) m D B +
          2 * jl (roundN κ R) (roundA k Aend j - 1) (roundD κ k) * (qE : ℚ) ^ 2 ≤
        budget * (qE : ℚ) ^ 2 := by
  simp only [foldRoundOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hfast, hgap⟩, hchoose⟩, hbud⟩, hcomb⟩ := h
  have hadm := admissible_of_fast hfast
  set n := roundN κ R
  set d := roundD κ k
  set A := roundA k Aend j
  set M := bigM d A m D
  set lB := jl n B (d + 1)
  set lA := jl n (A - 1) d
  refine ⟨hadm, hgap, ?_⟩
  have hBA : B < A := hadm.2.2.2.2.2.2.1
  have hmax : max qE (n.choose 2) = qE := by
    rw [Nat.choose_two_right]; exact max_eq_left hchoose
  have hAB : (0 : ℚ) < ((A - B : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hBA
  -- `(D² + 4 d² M² D³ (n/(A-B))²) ≤ (budget - lB - 2 lA) q`.
  have hrest : nAffRest n d A m D B ≤ ((budget - lB - 2 * lA : ℕ) : ℚ) * qE := by
    unfold nAffRest
    have hc : ((D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * n ^ 2 : ℕ) : ℚ) ≤
        (((budget - lB - 2 * lA) * qE * (A - B) ^ 2 : ℕ) : ℚ) := by exact_mod_cast hcomb
    push_cast at hc
    rw [div_pow, ← sub_nonneg]
    have key : ((budget - lB - 2 * lA : ℕ) : ℚ) * (qE : ℚ) - ((D : ℚ) ^ 2 +
        4 * (d : ℚ) ^ 2 * (M : ℚ) ^ 2 * (D : ℚ) ^ 3 * ((n : ℚ) ^ 2 / ((A - B : ℕ) : ℚ) ^ 2)) =
        (((budget - lB - 2 * lA : ℕ) : ℚ) * (qE : ℚ) * ((A - B : ℕ) : ℚ) ^ 2 -
          ((D : ℚ) ^ 2 * ((A - B : ℕ) : ℚ) ^ 2 + 4 * (d : ℚ) ^ 2 * (M : ℚ) ^ 2 * (D : ℚ) ^ 3 *
            (n : ℚ) ^ 2)) / ((A - B : ℕ) : ℚ) ^ 2 := by
      field_simp
    rw [key]
    exact div_nonneg (by push_cast; linarith only [hc]) (sq_nonneg _)
  have hsub : ((budget - lB - 2 * lA : ℕ) : ℚ) = (budget : ℚ) - lB - 2 * lA := by
    rw [Nat.sub_sub, Nat.cast_sub hbud]; push_cast; ring
  rw [hsub] at hrest
  unfold nAff nAffPersistent
  rw [hmax]
  have hq : (0 : ℚ) ≤ (qE : ℚ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hrest hq
  push_cast at hmul ⊢
  linear_combination hmul

end

end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffDeployed

section ScopeLvm6AffFold
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFold.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFold

  One affine fold round whose weight is folded at the combiner's own `α`: Annex B's
  `lem:fold-list`, from any bound on the exceptional pairs of the affine combiner.
  Candidate for ArkLib.
-/




/-!
# An affine fold round

Annex B of the leanVM specification
(`doc/leanvm/body/b-polynomial-commitment-scheme.tex`), `lem:fold-list`, after [CWYZ26],
Thm. 1.1 (Lemma 4.1). Fix an interleaved word with halves `f g : ρ → ι → F` (the lanes whose
folded bit is `0` and `1`), a degree `1 ≤ d`, a threshold `A` with `(A - 1)² > n d`, and
`L := jl n (A - 1) d`. The round's claim is `Λ₀ F + Λ₁ G = c` on pairs `(F, G)` of tuples, for
`F`-linear functionals `Λ₀ Λ₁` (the Annex's `⟨W₀, ·⟩` and `⟨W₁, ·⟩`; that coefficients of index
`2^κ` and above carry no weight is irrelevant here, only linearity is used).

* `foldW dom f g α β = g + (α + β x) f`, the affine fold (`def:affine-fold`).
* `card_foldBad_le`: if every pair of `lst(f, g; A - 1, d)` violates the claim, then for every
  table `u₀ v c₀ c₁` (the claimed `⟨W₀, G⟩`, `⟨W₁ − W₀, F⟩`, `⟨W₀, XF⟩`, `⟨W₁, XF⟩`), at most
  `N + 2 L |F|` challenges `(α, β)` let some tuple of `lst(fold; A, d)` satisfy the new claim
  `(1 - α) Λ₀ P + α Λ₁ P = u₀ + α (c - u₀) + α² v + β c₀ + α β (c₁ - c₀)`, where `N` is the
  number of exceptional pairs of the combiner for the words `g` and `f`. Divided by `|F|²`, this
  is the Annex's `ε_aff + 2L/|E|` when `N ≤ |F|² ε_aff`.

Outside the exceptional pairs, a tuple `P` of the fold's list is `U + (α + β X) V` with
`deg U ≤ d`, `deg V ≤ d - 1`, `U = g` and `V = f` off at most one agreement point, so `(V, U)` is
in `lst(f, g; A - 1, d)` at the same degree `d`. Its true value and the claimed one have the
same shape `a + α (c − a) + α² b + β d + α β e` (true: `a = Λ₀ U`, `c = Λ₀ V + Λ₁ U`,
`b = Λ₁ V − Λ₀ V`, `d = Λ₀ (X V)`, `e = Λ₁ (X V) − Λ₀ (X V)`), so their difference is a
polynomial of degree at most two in `(α, β)`; it is nonzero, for its constant coefficient would
force `a = u₀` and then its `α` coefficient `Λ₀ V + Λ₁ U = c`, which the pair violates. It
vanishes at most at `2 |F|` pairs (`card_quad_zero_le`). The two events are counted over the same
pairs; no independence of the weight's point from the combiner is needed.

In characteristic `2` the claim is the Annex's `u₀ + α (u₀ + c) + α² w + β c₀ + α β (c₀ + c₁)`,
`w = ⟨W₀ + W₁, F⟩`; the form here is the one valid in every characteristic. The weight
`mle W (α, ·)` of the Annex is `(1 - α) W₀ + α W₁`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-! ## Counting zeros of a quadratic in two variables -/

section Quadratic

variable [DecidableEq F]

/-- A nonzero quadratic `a₀ + α a₁ + α² a₂` has at most two roots. -/
theorem card_quad_roots_le (a₀ a₁ a₂ : F) (h : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0)) :
    (univ.filter fun α : F ↦ a₀ + α * a₁ + α ^ 2 * a₂ = 0).card ≤ 2 := by
  classical
  set p : F[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 with hp
  have hp0 : p ≠ 0 := by
    intro h0
    apply h
    have e := fun n ↦ congrArg (fun q : F[X] ↦ q.coeff n) h0
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp only [hp, coeff_add, coeff_C, ↓reduceIte, mul_coeff_zero, coeff_X, one_ne_zero, mul_zero,
        add_zero, coeff_X_pow, OfNat.zero_ne_ofNat, coeff_zero, two_ne_zero, coeff_mul_X, zero_add,
        coeff_C_mul, OfNat.one_ne_ofNat, mul_one] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  have hdeg : p.natDegree ≤ 2 := by
    rw [hp]
    compute_degree!
  calc (univ.filter fun α : F ↦ a₀ + α * a₁ + α ^ 2 * a₂ = 0).card
      ≤ p.roots.toFinset.card := card_le_card fun α hα ↦ by
        rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, hp]
        have := (mem_filter.mp hα).2
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
        linear_combination this
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 2 := hdeg

/-- **A quadratic in two variables.** If `a₀ + α a₁ + α² a₂ + β (b₀ + α b₁)` is not the zero
polynomial, it vanishes at no more than `2 |F|` pairs `(α, β)`: for each `α` it is affine in `β`,
and either `b₀ + α b₁` vanishes for at most one `α`, or the coefficient of `β` is zero and the
quadratic in `α` has at most two roots. -/
theorem card_quad_zero_le (a₀ a₁ a₂ b₀ b₁ : F)
    (h : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₀ = 0 ∧ b₁ = 0)) :
    (univ.filter fun t : F × F ↦
      a₀ + t.1 * a₁ + t.1 ^ 2 * a₂ + t.2 * (b₀ + t.1 * b₁) = 0).card ≤
      2 * Fintype.card F := by
  classical
  set q := Fintype.card F
  let cα : F → F := fun α ↦ a₀ + α * a₁ + α ^ 2 * a₂
  let eα : F → F := fun α ↦ b₀ + α * b₁
  let fib : F → Finset F := fun α ↦ univ.filter fun β ↦ cα α + β * eα α = 0
  have hsub : (univ.filter fun t : F × F ↦
      a₀ + t.1 * a₁ + t.1 ^ 2 * a₂ + t.2 * (b₀ + t.1 * b₁) = 0) ⊆
      univ.biUnion fun α ↦ (fib α).map ⟨fun β ↦ (α, β), fun β β' h ↦ (Prod.mk.inj h).2⟩ := by
    intro t ht
    have ht := (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨t.1, mem_univ _, mem_map.mpr ⟨t.2, mem_filter.mpr ⟨mem_univ _, ht⟩,
      rfl⟩⟩
  -- A fiber with a nonzero `β` coefficient has at most one point.
  have hone : ∀ α, eα α ≠ 0 → (fib α).card ≤ 1 := fun α he ↦ card_le_one.mpr fun β hβ β' hβ' ↦ by
    have h1 := (mem_filter.mp hβ).2
    have h2 := (mem_filter.mp hβ').2
    exact mul_right_cancel₀ he (by linear_combination h1 - h2)
  -- A fiber with a zero `β` coefficient is empty or everything.
  have hzero : ∀ α, eα α = 0 → (fib α).card ≤ if cα α = 0 then q else 0 := fun α he ↦ by
    split_ifs with hc
    · exact (card_le_univ _)
    · refine le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun β _ hβ ↦ hc ?_))
      simpa only [he, mul_zero, add_zero] using hβ
  have hsum : (univ.filter fun t : F × F ↦
      a₀ + t.1 * a₁ + t.1 ^ 2 * a₂ + t.2 * (b₀ + t.1 * b₁) = 0).card ≤ ∑ α, (fib α).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (by simp only [card_map, Std.le_refl]))
  by_cases hb : b₀ = 0 ∧ b₁ = 0
  · -- The `β` coefficient vanishes everywhere: the quadratic's roots, each a full fiber.
    have ha : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0) := fun ha ↦ h ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2⟩
    have he : ∀ α, eα α = 0 := fun α ↦ by simp only [hb.1, hb.2, mul_zero, add_zero, eα]
    calc _ ≤ ∑ α, (fib α).card := hsum
      _ ≤ ∑ α, (if cα α = 0 then q else 0) := sum_le_sum fun α _ ↦ hzero α (he α)
      _ = (univ.filter fun α ↦ cα α = 0).card * q := by rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ 2 * q := Nat.mul_le_mul_right _ (card_quad_roots_le a₀ a₁ a₂ ha)
  · -- The `β` coefficient vanishes for at most one `α`; elsewhere a fiber has one point.
    have hZ : (univ.filter fun α ↦ eα α = 0).card ≤ 1 := card_le_one.mpr fun α hα α' hα' ↦ by
      by_contra hne
      have h1 := (mem_filter.mp hα).2
      have h2 := (mem_filter.mp hα').2
      have hd : (α - α') * b₁ = 0 := by simp only [eα] at h1 h2; linear_combination h1 - h2
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)
      have hb₀ : b₀ = 0 := by simp only [eα, hb₁, mul_zero, add_zero] at h1; exact h1
      exact hb ⟨hb₀, hb₁⟩
    have hfib : ∀ α, (fib α).card ≤ 1 + if eα α = 0 then q else 0 := fun α ↦ by
      by_cases he : eα α = 0
      · simp only [he, ↓reduceIte]
        exact (card_le_univ _).trans (Nat.le_add_left _ _)
      · simp only [he, ↓reduceIte, add_zero]
        exact hone α he
    calc _ ≤ ∑ α, (fib α).card := hsum
      _ ≤ ∑ α, (1 + if eα α = 0 then q else 0) := sum_le_sum fun α _ ↦ hfib α
      _ = q + (univ.filter fun α ↦ eα α = 0).card * q := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
          card_univ, mul_one]
      _ ≤ q + 1 * q := by gcongr
      _ = 2 * q := by ring

end Quadratic

/-! ## The fold -/

/-- **The affine fold** (Annex B, `def:affine-fold`): `g + (α + β x) f`, lane by lane. -/
def foldW (dom : ι ↪ F) (f g : ρ → ι → F) (α β : F) : ρ → ι → F :=
  comb dom g f α β

omit [Fintype F] [DecidableEq ι] [Fintype ρ] in
/-- The fold of a tuple is linear in the affine combiner: `Λ (G + (α + β X) H) =
Λ G + α Λ H + β Λ (X H)`. -/
theorem map_fold (Λ : (ρ → F[X]) →ₗ[F] F) (G H : ρ → F[X]) (α β : F) :
    Λ (fun r ↦ G r + lin α β * H r) = Λ G + α * Λ H + β * Λ (fun r ↦ X * H r) := by
  have : (fun r ↦ G r + lin α β * H r) = G + α • H + β • (fun r ↦ X * H r) := by
    funext r
    simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_C_mul]
    ring
  rw [this, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The claim after a fold round, the weight folded at `α`:
`(1 - α) Λ₀ P + α Λ₁ P = Σ_ι eq(α, ι) (u_ι + α v_ι + β c_ι)`. -/
def ClaimHolds (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (α β c u₀ v c₀ c₁ : F) (P : ρ → F[X]) : Prop :=
  (1 - α) * Λ₀ P + α * Λ₁ P = u₀ + α * (c - u₀) + α ^ 2 * v + β * c₀ + α * β * (c₁ - c₀)

open Classical in
/-- **The fold round's escapes**: the challenges `(α, β)` after which some tuple of
`lst(fold; A, d)` satisfies the new claim, for the table `u₀ v c₀ c₁` and the running claim
`c`. -/
noncomputable def foldBad (dom : ι ↪ F) (f g : ρ → ι → F) (A d : ℕ)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c u₀ v c₀ c₁ : F) : Finset (F × F) :=
  univ.filter fun t ↦ ∃ P ∈ tupleList dom (foldW dom f g t.1 t.2) A d,
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ P

variable [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}

/-- **`lem:fold-list`**, counting form. Let every pair of `lst(f, g; A - 1, d)` violate the claim
`Λ₀ F + Λ₁ G = c`. For every table `u₀ v c₀ c₁`, at most
`|excSet(g, f)| + 2 jl n (A - 1) d |F|` challenges `(α, β)` let a tuple of `lst(fold; A, d)`
satisfy the new claim. -/
theorem card_foldBad_le (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := pairList dom f g (A - 1) d
  -- The fold of a pair, and its escapes.
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp
      linear_combination ha₁ + ha₀
  have hsub : foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht
    obtain ⟨P, hP, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    -- `(F, G) = (V, U)` agrees with `(f, g)` wherever the witness does.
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
    have hp : p ∈ pairs :=
      (mem_pairList _ _ _ _ _ _).mpr ⟨fun r ↦ (hV r).trans (Nat.sub_le _ _), hU, hA1⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact card_pairList_le_jl dom f g (A - 1) d hgap
    _ = _ := by ring

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffFold

section ScopeLvm6AffCore
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerCore.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerCore

  The affine combiner on one word over an extension field: exceptional triples, persistence, and
  the bound on the persistent exceptional pairs ([CWYZ26], Lemmas 4.4 and 4.5).
  Candidate for ArkLib.
-/







/-!
# Affine combiners on one word: the persistent pairs

The setting of [CWYZ26], Sections 3 and 4, for one received word over a field `L` with
the domain and the challenges in a subfield `F` (the proof of its Theorem 5.2
packs the lanes of an interleaved word into one word over an extension of `F`;
`AffineCombinerPacking` does so). Fix `dom : ι ↪ F`, `n = |ι|`, and words `f g : ι → L`; write
`pt x` for the point `dom x ∈ L`.

* `IsExcTriple dom f g d A α β P`: `deg P ≤ d`, `P` agrees with `f + (α + β x) g` on at least `A`
  coordinates (`agreeL`), and `P` has no witness `U`, `V` (`deg U ≤ d`, `deg V ≤ d - 1`,
  `P = U + (α + β X) V`, agreement loss at most one): the exceptional triples of [CWYZ26,
  Definition 3.1].
* `PersistentData dom f g d B α β P I H Lp`: `I` is a set of at least `B` agreement coordinates of
  `P`, and the rational function `G = H / Lp`, `deg H ≤ d`, `Lp ≠ 0`, `deg Lp ≤ 1`, is defined on
  `I` and equals `g` there; then `F = P - (α + β X) G` equals `f` on `I` as well. `IsPersistent`
  is its existence: the persistent triples of [CWYZ26, Section 4.1], with `Lp` nonvanishing on
  `I` (the form the proof of Claim 4.8 produces).
* `persSet`, `nonpersSet`: the pairs `(α, β)` with an exceptional triple that is, resp. is not,
  persistent; `excSetL ⊆ persSet ∪ nonpersSet`.

## Main statement

`card_persSet_le` ([CWYZ26, Lemma 4.5], with Lemma 4.4): if `B² > n (d + 1)`,
then `|persSet| ≤ jl n B (d + 1) · max(|F|, C(n, 2))`. The rational pairs `(F, G)` explaining the
persistent triples (`key`) agree pairwise on at most `d + 1` coordinates (`card_inter_le_of_key_ne`),
so the Johnson bound counts at most `jl n B (d + 1)` of them; one pair accounts for at most
`C(n, 2)` exceptional pairs if it is a pair of polynomials of degrees `d` and `d - 1`
(`card_le_choose_of_polyPair`: two agreements outside the pair's own agreement set determine the
line), and for at most `|F|` otherwise (`card_le_of_not_polyPair`: the admissible `(α, β)` form a
proper `F`-affine subspace of `F²`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Defs

variable (dom : ι ↪ F) (f g : ι → L)

/-- The domain point `dom x`, in `L`. -/
def pt (x : ι) : L := algebraMap F L (dom x)

omit [Fintype ι] [DecidableEq ι] in
theorem pt_injective : Function.Injective (pt (L := L) dom) :=
  (algebraMap F L).injective.comp dom.injective

/-- The affine combiner `α + β X` over `L`. -/
noncomputable def linL (α β : F) : L[X] := C (algebraMap F L α) + C (algebraMap F L β) * X

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem eval_linL (α β : F) (z : L) :
    (linL (L := L) α β).eval z = algebraMap F L α + algebraMap F L β * z := by
  simp [linL]

omit [Fintype ι] [DecidableEq ι] in
theorem natDegree_linL_le (α β : F) : (linL (L := L) α β).natDegree ≤ 1 := by
  unfold linL
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

open Classical in
/-- The coordinates where `P` agrees with `f + (α + β x) g`. -/
noncomputable def agreeL (P : L[X]) (α β : F) : Finset ι :=
  univ.filter fun x ↦ P.eval (pt dom x) = f x + (linL α β).eval (pt dom x) * g x

omit [DecidableEq ι] in
@[simp] theorem mem_agreeL (P : L[X]) (α β : F) (x : ι) :
    x ∈ agreeL dom f g P α β ↔ P.eval (pt dom x) = f x + (linL α β).eval (pt dom x) * g x := by
  classical
  simp [agreeL]

open Classical in
/-- **A witness with agreement loss one** for `P` at `(α, β)`. -/
def IsWitnessL (d : ℕ) (α β : F) (P U V : L[X]) : Prop :=
  U.natDegree ≤ d ∧ V.natDegree ≤ d - 1 ∧ P = U + linL α β * V ∧
    ((agreeL dom f g P α β).filter fun x ↦ U.eval (pt dom x) ≠ f x ∨ V.eval (pt dom x) ≠ g x).card
      ≤ 1

/-- **An exceptional triple** ([CWYZ26, Definition 3.1]). -/
def IsExcTriple (d A : ℕ) (α β : F) (P : L[X]) : Prop :=
  P.natDegree ≤ d ∧ A ≤ (agreeL dom f g P α β).card ∧ ¬ ∃ U V, IsWitnessL dom f g d α β P U V

/-- **Persistence data**: `I` holds at least `B` agreement coordinates of `P`, on which
`G = H / Lp` is defined and equals `g`. -/
def PersistentData (d B : ℕ) (α β : F) (P : L[X]) (I : Finset ι) (H Lp : L[X]) : Prop :=
  I ⊆ agreeL dom f g P α β ∧ B ≤ I.card ∧ H.natDegree ≤ d ∧ Lp ≠ 0 ∧ Lp.natDegree ≤ 1 ∧
    ∀ x ∈ I, Lp.eval (pt dom x) ≠ 0 ∧ H.eval (pt dom x) = g x * Lp.eval (pt dom x)

/-- **A persistent triple** ([CWYZ26, Section 4.1]). -/
def IsPersistent (d B : ℕ) (α β : F) (P : L[X]) : Prop :=
  ∃ I H Lp, PersistentData dom f g d B α β P I H Lp

variable [Fintype F]

open Classical in
/-- The exceptional pairs of one word. -/
noncomputable def excSetL (d A : ℕ) : Finset (F × F) :=
  univ.filter fun p ↦ ∃ P, IsExcTriple dom f g d A p.1 p.2 P

open Classical in
/-- The pairs with a persistent exceptional triple. -/
noncomputable def persSet (d A B : ℕ) : Finset (F × F) :=
  univ.filter fun p ↦ ∃ P, IsExcTriple dom f g d A p.1 p.2 P ∧ IsPersistent dom f g d B p.1 p.2 P

open Classical in
/-- The pairs with a non-persistent exceptional triple. -/
noncomputable def nonpersSet (d A B : ℕ) : Finset (F × F) :=
  univ.filter fun p ↦ ∃ P, IsExcTriple dom f g d A p.1 p.2 P ∧
    ¬ IsPersistent dom f g d B p.1 p.2 P

omit [DecidableEq ι] in
/-- Every exceptional pair has a persistent or a non-persistent exceptional triple. -/
theorem card_excSetL_le (d A B : ℕ) :
    (excSetL dom f g d A).card ≤ (persSet dom f g d A B).card + (nonpersSet dom f g d A B).card := by
  classical
  refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
  obtain ⟨P, hP⟩ := (mem_filter.mp hp).2
  by_cases h : IsPersistent dom f g d B p.1 p.2 P
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, P, hP, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, P, hP, h⟩)

end Defs

/-! ## Root counting at injective points -/

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero polynomial vanishes at no more of a family of distinct points than its degree. -/
theorem card_le_natDegree_of_eval_eq_zero {e : ι → L} (he : Function.Injective e) {D : L[X]}
    (hD : D ≠ 0) (S : Finset ι) (hS : ∀ x ∈ S, D.eval (e x) = 0) : S.card ≤ D.natDegree := by
  classical
  calc S.card ≤ D.roots.toFinset.card :=
        Finset.card_le_card_of_injOn e (fun x hx ↦ by
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          exact (mem_roots hD).mpr (hS x hx)) he.injOn
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := card_roots' D

/-! ## Rational pairs -/

section Key

variable (dom : ι ↪ F) (f g : ι → L)

/-- The rational pair `(P - (α + β X) H / Lp, H / Lp)` of persistence data, in `L(X)`. -/
noncomputable def key (α β : F) (P H Lp : L[X]) : RatFunc L × RatFunc L :=
  (algebraMap L[X] (RatFunc L) P - algebraMap L[X] (RatFunc L) (linL α β) *
      (algebraMap L[X] (RatFunc L) H / algebraMap L[X] (RatFunc L) Lp),
    algebraMap L[X] (RatFunc L) H / algebraMap L[X] (RatFunc L) Lp)

/-- **Distinct rational pairs agree on at most `d + 1` coordinates** ([CWYZ26, Lemma 4.5]): if
`G ≠ G'`, then `H Lp' - H' Lp` vanishes on `I ∩ I'`; otherwise `F ≠ F'`, and
`(P - P') Lp - ((α - α') + (β - β') X) H = (F - F') Lp` does. Both have degree at most `d + 1`. -/
theorem card_inter_le_of_key_ne {d B : ℕ} {α β α' β' : F} {P P' I I' H H' Lp Lp'}
    (hP : P.natDegree ≤ d) (hP' : P'.natDegree ≤ d)
    (h : PersistentData dom f g d B α β P I H Lp) (h' : PersistentData dom f g d B α' β' P' I' H' Lp')
    (hne : key α β P H Lp ≠ key α' β' P' H' Lp') : (I ∩ I').card ≤ d + 1 := by
  obtain ⟨hI, -, hH, hL, hL1, hval⟩ := h
  obtain ⟨hI', -, hH', hL', hL1', hval'⟩ := h'
  have hLa : (algebraMap L[X] (RatFunc L)) Lp ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hL
  have hLa' : (algebraMap L[X] (RatFunc L)) Lp' ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hL'
  by_cases hG : (algebraMap L[X] (RatFunc L)) H / (algebraMap L[X] (RatFunc L)) Lp = (algebraMap L[X] (RatFunc L)) H' / (algebraMap L[X] (RatFunc L)) Lp'
  · -- Same `G`: then `F ≠ F'`.
    set D := (P - P') * Lp - (linL α β - linL α' β') * H with hDdef
    have hD : D ≠ 0 := by
      intro hD0
      apply hne
      have h1 : (algebraMap L[X] (RatFunc L)) P * (algebraMap L[X] (RatFunc L)) Lp - (algebraMap L[X] (RatFunc L)) P' * (algebraMap L[X] (RatFunc L)) Lp = ((algebraMap L[X] (RatFunc L)) (linL α β) - (algebraMap L[X] (RatFunc L)) (linL α' β')) * (algebraMap L[X] (RatFunc L)) H := by
        have := congrArg (algebraMap L[X] (RatFunc L)) hD0
        simp only [hDdef, RingHom.map_sub, RingHom.map_mul, RingHom.map_zero] at this
        linear_combination this
      refine Prod.ext ?_ hG
      simp only [key]
      rw [← hG]
      field_simp
      linear_combination h1
    refine (card_le_natDegree_of_eval_eq_zero (pt_injective dom) hD _ fun x hx ↦ ?_).trans ?_
    · obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      have e1 := (mem_agreeL dom f g P α β x).mp (hI hx)
      have e2 := (mem_agreeL dom f g P' α' β' x).mp (hI' hx')
      have e3 := (hval x hx).2
      simp only [hDdef, eval_sub, eval_mul, e1, e2, e3]
      ring
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (add_le_add ((natDegree_sub_le _ _).trans (max_le hP hP'))
          hL1)
      · refine (natDegree_mul_le).trans ?_
        have := (natDegree_sub_le (linL (L := L) α β) (linL α' β')).trans
          (max_le (natDegree_linL_le α β) (natDegree_linL_le α' β'))
        omega
  · -- Different `G`.
    set D := H * Lp' - H' * Lp with hDdef
    have hD : D ≠ 0 := by
      intro hD0
      apply hG
      rw [div_eq_div_iff hLa hLa']
      have := congrArg (algebraMap L[X] (RatFunc L)) hD0
      simp only [hDdef, RingHom.map_sub, RingHom.map_mul, RingHom.map_zero] at this
      linear_combination this
    refine (card_le_natDegree_of_eval_eq_zero (pt_injective dom) hD _ fun x hx ↦ ?_).trans ?_
    · obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      simp only [hDdef, eval_sub, eval_mul, (hval x hx).2, (hval' x hx').2]
      ring
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (by omega)
      · exact (natDegree_mul_le).trans (by omega)

end Key

/-! ## One rational pair -/

section OnePair

variable (dom : ι ↪ F) (f g : ι → L) {d A : ℕ}

/-- **A polynomial pair** ([CWYZ26, Lemma 4.4], first case): if `deg F₀ ≤ d` and `deg G₀ ≤ d - 1`,
at most `C(n, 2)` pairs `(α, β)` make `F₀ + (α + β X) G₀` exceptional. Such a pair has two
agreement coordinates where `G₀ ≠ g`, and these two determine the line `α + β x`. -/
theorem card_le_choose_of_polyPair (F₀ G₀ : L[X]) (hF : F₀.natDegree ≤ d)
    (hG : G₀.natDegree ≤ d - 1) (Ps : Finset (F × F))
    (hPs : ∀ p ∈ Ps, IsExcTriple dom f g d A p.1 p.2 (F₀ + linL p.1 p.2 * G₀)) :
    Ps.card ≤ (Fintype.card ι).choose 2 := by
  classical
  let bad : F × F → Finset ι := fun p ↦ (agreeL dom f g (F₀ + linL p.1 p.2 * G₀) p.1 p.2).filter
    fun x ↦ F₀.eval (pt dom x) ≠ f x ∨ G₀.eval (pt dom x) ≠ g x
  have hbad : ∀ p ∈ Ps, 2 ≤ (bad p).card := by
    intro p hp
    by_contra hlt
    have hle : (bad p).card ≤ 1 := by omega
    exact (hPs p hp).2.2 ⟨F₀, G₀, hF, hG, rfl, by convert hle⟩
  -- At a coordinate of `bad p`, `G₀ ≠ g` and `(α + β x)(g - G₀) = F₀ - f`.
  have hline : ∀ p, ∀ x ∈ bad p, G₀.eval (pt dom x) ≠ g x ∧
      (linL (L := L) p.1 p.2).eval (pt dom x) * (g x - G₀.eval (pt dom x)) =
        F₀.eval (pt dom x) - f x := by
    intro p x hx
    obtain ⟨hx, hne⟩ := mem_filter.mp hx
    have e := (mem_agreeL dom f g _ p.1 p.2 x).mp hx
    simp only [eval_add, eval_mul] at e
    refine ⟨fun hG' ↦ ?_, by linear_combination -e⟩
    rw [hG'] at e
    exact hne.elim (fun h ↦ h (by linear_combination e)) fun h ↦ h hG'
  have hex : ∀ p ∈ Ps, ∃ s ⊆ bad p, s.card = 2 := fun p hp ↦ exists_subset_card_eq (hbad p hp)
  choose! s hs hs2 using hex
  refine (card_le_card_of_injOn s (fun p hp ↦ ?_) fun p hp p' hp' heq ↦ ?_).trans
    (card_powersetCard 2 (univ : Finset ι)).le |>.trans (by rw [card_univ])
  · exact mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, hs2 p hp⟩)
  · obtain ⟨x, y, hxy, hsxy⟩ := card_eq_two.mp (hs2 p hp)
    have hx : x ∈ s p := by rw [hsxy]; simp
    have hy : y ∈ s p := by rw [hsxy]; simp
    have hx' : x ∈ s p' := heq ▸ hx
    have hy' : y ∈ s p' := heq ▸ hy
    -- The two lines agree at `x` and at `y`.
    have hpt (z : ι) (hz : z ∈ s p) (hz' : z ∈ s p') :
        (linL (L := L) p.1 p.2).eval (pt dom z) = (linL (L := L) p'.1 p'.2).eval (pt dom z) := by
      obtain ⟨hG1, e1⟩ := hline p z (hs p hp hz)
      obtain ⟨-, e2⟩ := hline p' z (hs p' hp' hz')
      have hgz : g z - G₀.eval (pt dom z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hG1)
      exact mul_right_cancel₀ hgz (e1.trans e2.symm)
    have ex := hpt x hx hx'
    have ey := hpt y hy hy'
    simp only [eval_linL] at ex ey
    have hdiff : pt (L := L) dom x - pt dom y ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hxy (pt_injective dom h)
    have hβ : algebraMap F L p.2 = algebraMap F L p'.2 :=
      mul_right_cancel₀ hdiff (by linear_combination ex - ey)
    have hα : algebraMap F L p.1 = algebraMap F L p'.1 := by
      rw [hβ] at ex; linear_combination ex
    exact Prod.ext ((algebraMap F L).injective hα) ((algebraMap F L).injective hβ)

/-- The polynomials `P'` with `deg P' ≤ d`, times `Lp`, as an `F`-submodule of `L[X]`. -/
noncomputable def timesLp (d : ℕ) (Lp : L[X]) : Submodule F L[X] where
  carrier := {Q | ∃ P', P'.natDegree ≤ d ∧ P' * Lp = Q}
  add_mem' := by
    rintro _ _ ⟨P₁, h₁, rfl⟩ ⟨P₂, h₂, rfl⟩
    exact ⟨P₁ + P₂, (natDegree_add_le _ _).trans (max_le h₁ h₂), by ring⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨P₁, h₁, rfl⟩
    refine ⟨c • P₁, ?_, by rw [smul_mul_assoc]⟩
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    exact (natDegree_C_mul_le _ _).trans h₁

/-- `(a, b) ↦ (a + b X) H` as an `F`-linear map. -/
noncomputable def linMul (H : L[X]) : (F × F) →ₗ[F] L[X] where
  toFun p := linL p.1 p.2 * H
  map_add' p p' := by
    simp only [linL, Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' c p := by
    obtain ⟨a, b⟩ := p
    show linL (c * a) (c * b) * H = c • (linL a b * H)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [linL, map_mul]
    ring

/-- **A non-polynomial pair** ([CWYZ26, Lemma 4.4], second case), with the rational pair
`(P₀ - (α₀ + β₀ X) H₀ / Lp₀, H₀ / Lp₀)` written by its numerators. If it is not a pair of
polynomials of degrees `d` and `d - 1`, at most `|F|` pairs `(α, β)` make
`P₀ + (α - α₀ + (β - β₀) X) H₀ / Lp₀` a polynomial of degree at most `d`: they form a proper
`F`-affine subspace of `F²`. -/
theorem card_le_of_not_polyPair [Fintype F] (P₀ H₀ Lp₀ : L[X]) (hL : Lp₀ ≠ 0) (hP₀ : P₀.natDegree ≤ d)
    (α₀ β₀ : F)
    (hnot : ¬ ∃ F₀ G₀ : L[X], F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
      F₀ * Lp₀ = P₀ * Lp₀ - linL α₀ β₀ * H₀ ∧ G₀ * Lp₀ = H₀)
    (Ps : Finset (F × F))
    (hPs : ∀ p ∈ Ps, ∃ P' : L[X], P'.natDegree ≤ d ∧
      P' * Lp₀ = P₀ * Lp₀ + (linL p.1 p.2 - linL α₀ β₀) * H₀) :
    Ps.card ≤ Fintype.card F := by
  classical
  set W := (timesLp d Lp₀).comap (linMul (F := F) H₀) with hW
  have hlin (p : F × F) : linMul (F := F) H₀ p = linL p.1 p.2 * H₀ := rfl
  have hWtop : W ≠ ⊤ := by
    intro htop
    have h10 : ((1, 0) : F × F) ∈ W := htop ▸ Submodule.mem_top
    have h01 : ((0, 1) : F × F) ∈ W := htop ▸ Submodule.mem_top
    have h00 : ((α₀, β₀) : F × F) ∈ W := htop ▸ Submodule.mem_top
    obtain ⟨G₀, hG₀, eG⟩ := h10
    obtain ⟨G₁, hG₁, eG₁⟩ := h01
    obtain ⟨Q₀, hQ₀, eQ⟩ := h00
    simp only [hlin, linL, RingHom.map_one, RingHom.map_zero, zero_mul, add_zero, one_mul,
      zero_add] at eG eG₁ eQ
    -- `G₁ = X G₀`, so `deg G₀ ≤ d - 1`.
    have hX : G₁ = X * G₀ := mul_right_cancel₀ hL (by rw [eG₁, mul_assoc, eG])
    have hG₀' : G₀.natDegree ≤ d - 1 := by
      rcases eq_or_ne G₀ 0 with h0 | h0
      · simp [h0]
      · rw [hX, natDegree_X_mul h0] at hG₁; omega
    refine hnot ⟨P₀ - Q₀, G₀, (natDegree_sub_le _ _).trans (max_le hP₀ hQ₀), hG₀', ?_, eG⟩
    rw [sub_mul, eQ]
    simp only [linL]
  -- `Ps - (α₀, β₀)` lies in `W`, a proper subspace.
  have hcardW : (univ.filter fun v : F × F ↦ v ∈ W).card ≤ Fintype.card F := by
    have hrank : Module.finrank F W < 2 := by
      have := Submodule.finrank_lt hWtop
      rwa [Module.finrank_prod, Module.finrank_self] at this
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F)]
    calc Fintype.card F ^ Module.finrank F W ≤ Fintype.card F ^ 1 :=
          Nat.pow_le_pow_right Fintype.card_pos (by omega)
      _ = Fintype.card F := pow_one _
  refine le_trans (card_le_card_of_injOn (fun p ↦ p - (α₀, β₀)) (fun p hp ↦ ?_)
    fun p _ p' _ h ↦ sub_left_injective h) hcardW
  obtain ⟨P', hP', e⟩ := hPs p hp
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, P' - P₀, (natDegree_sub_le _ _).trans
    (max_le hP' hP₀), ?_⟩)
  rw [hlin, sub_mul, e]
  simp only [linL, Prod.fst_sub, Prod.snd_sub, RingHom.map_sub]
  ring

end OnePair

/-! ## The persistent pairs -/

/-- **The persistent exceptional pairs** ([CWYZ26, Lemma 4.5]): if `B² > n (d + 1)`, at most `jl n B (d + 1) · max(|F|, C(n, 2))` pairs `(α, β)` have a persistent
exceptional triple. -/
theorem card_persSet_le [Fintype F] (dom : ι ↪ F) (f g : ι → L) {d A B : ℕ}
    (hgap : Fintype.card ι * (d + 1) < B * B) :
    (persSet dom f g d A B).card ≤
      jl (Fintype.card ι) B (d + 1) * max (Fintype.card F) ((Fintype.card ι).choose 2) := by
  classical
  have hex : ∀ p ∈ persSet dom f g d A B, ∃ P I H Lp, IsExcTriple dom f g d A p.1 p.2 P ∧
      PersistentData dom f g d B p.1 p.2 P I H Lp := by
    intro p hp
    obtain ⟨P, he, I, H, Lp, hpd⟩ := (mem_filter.mp hp).2
    exact ⟨P, I, H, Lp, he, hpd⟩
  choose! P I H Lp hPe hPd using hex
  set S := persSet dom f g d A B
  let κ : F × F → RatFunc L × RatFunc L := fun p ↦ key p.1 p.2 (P p) (H p) (Lp p)
  set K := S.image κ
  -- The rational pairs: at most `jl n B (d + 1)` of them.
  have hK : K.card ≤ jl (Fintype.card ι) B (d + 1) := by
    have hrep : ∀ k ∈ K, ∃ p ∈ S, κ p = k := fun k hk ↦ mem_image.mp hk
    choose! rep hrep1 hrep2 using hrep
    refine card_le_jl K (fun k ↦ I (rep k)) B (d + 1)
      (fun k hk ↦ (hPd _ (hrep1 k hk)).2.1) (fun k hk k' hk' hne ↦ ?_) hgap
    refine card_inter_le_of_key_ne dom f g (hPe _ (hrep1 k hk)).1 (hPe _ (hrep1 k' hk')).1
      (hPd _ (hrep1 k hk)) (hPd _ (hrep1 k' hk')) ?_
    change κ (rep k) ≠ κ (rep k')
    rw [hrep2 k hk, hrep2 k' hk']
    exact hne
  -- Each rational pair: at most `max(|F|, C(n, 2))` pairs `(α, β)`.
  have hfib : ∀ k ∈ K, (S.filter fun p ↦ κ p = k).card ≤
      max (Fintype.card F) ((Fintype.card ι).choose 2) := by
    intro k hk
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hk
    obtain ⟨-, -, -, hL₀, -, -⟩ := hPd p₀ hp₀
    have hLa : (algebraMap L[X] (RatFunc L)) (Lp p₀) ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hL₀
    -- A pair in the fiber satisfies `P Lp₀ = P₀ Lp₀ + (lin - lin₀) H₀`.
    have hfiber : ∀ p ∈ S.filter fun p ↦ κ p = κ p₀,
        P p * Lp p₀ = P p₀ * Lp p₀ + (linL p.1 p.2 - linL p₀.1 p₀.2) * H p₀ := by
      intro p hp
      obtain ⟨-, hκ⟩ := mem_filter.mp hp
      have h1 := congrArg Prod.fst hκ
      have h2 := congrArg Prod.snd hκ
      simp only [κ, key] at h1 h2
      rw [h2] at h1
      apply RatFunc.algebraMap_injective L
      simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_sub]
      field_simp at h1
      linear_combination h1
    by_cases hpoly : ∃ F₀ G₀ : L[X], F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
        F₀ * Lp p₀ = P p₀ * Lp p₀ - linL p₀.1 p₀.2 * H p₀ ∧ G₀ * Lp p₀ = H p₀
    · obtain ⟨F₀, G₀, hF₀, hG₀, eF, eG⟩ := hpoly
      refine (card_le_choose_of_polyPair (A := A) dom f g F₀ G₀ hF₀ hG₀ _ fun p hp ↦ ?_).trans
        (le_max_right _ _)
      have hPp : P p = F₀ + linL p.1 p.2 * G₀ := by
        refine mul_right_cancel₀ hL₀ ?_
        rw [hfiber p hp, add_mul, eF, mul_assoc, eG]
        ring
      rw [← hPp]
      exact hPe p (mem_filter.mp hp).1
    · exact (card_le_of_not_polyPair (P p₀) (H p₀) (Lp p₀) hL₀ (hPe p₀ hp₀).1 p₀.1 p₀.2 hpoly _
        fun p hp ↦ ⟨P p, (hPe p (mem_filter.mp hp).1).1, hfiber p hp⟩).trans (le_max_left _ _)
  calc S.card = ∑ k ∈ K, (S.filter fun p ↦ κ p = k).card := card_eq_sum_card_image κ S
    _ ≤ ∑ _k ∈ K, max (Fintype.card F) ((Fintype.card ι).choose 2) := sum_le_sum hfib
    _ = K.card * max (Fintype.card F) ((Fintype.card ι).choose 2) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hK

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffCore

section ScopeLvm6AffPacking
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerPacking.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerPacking

  Packing the lanes of an interleaved word into one word over an extension field: an exceptional
  pair of the lanes is an exceptional pair of the packed word. Candidate for ArkLib.
-/






/-!
# Packing lanes

[CWYZ26], proof of Theorem 5.2 ("Higher-arity interleavings"): fix an extension `L` of `F`
and `F`-linearly independent `b : ρ → L`. A tuple of lanes `w : ρ → ι → F` packs into the word
`Σ_r w r · b r` over `L`, a tuple of polynomials `P : ρ → F[X]` into `Σ_r P r · b r ∈ L[X]`, and
agreement of the packed objects at a domain point is agreement of every lane. The challenges stay
in `F`.

`excSet_subset_excSetL`: an exceptional pair of the lanes is an exceptional pair of the packed
word. A witness `Ũ`, `Ṽ` over `L` for the packed tuple would project, coefficient by coefficient,
along an `F`-linear left inverse `π` of `c ↦ Σ_r c_r b_r`, to witnesses of the lanes
(`proj`, which commutes with evaluation at points of `F` and with multiplication by `α + β X`).

`exists_packing`: such `b` and `π` exist in `AlgebraicClosure F` for a finite field `F` (an
algebraically closed field is infinite, so infinite-dimensional over a finite `F`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-! ## Projecting coefficients -/

section Proj

/-- Apply an `F`-linear map `φ : L → F` to every coefficient. -/
noncomputable def proj (φ : L →ₗ[F] F) (Q : L[X]) : F[X] :=
  ∑ k ∈ range (Q.natDegree + 1), C (φ (Q.coeff k)) * X ^ k

@[simp] theorem coeff_proj (φ : L →ₗ[F] F) (Q : L[X]) (k : ℕ) :
    (proj φ Q).coeff k = φ (Q.coeff k) := by
  simp only [proj, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem natDegree_proj_le (φ : L →ₗ[F] F) (Q : L[X]) : (proj φ Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_proj, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), map_zero]

theorem proj_add (φ : L →ₗ[F] F) (Q Q' : L[X]) : proj φ (Q + Q') = proj φ Q + proj φ Q' := by
  ext k; simp only [coeff_proj, coeff_add, map_add]

theorem proj_linL_mul (φ : L →ₗ[F] F) (α β : F) (Q : L[X]) :
    proj φ (linL α β * Q) = lin α β * proj φ Q := by
  ext k
  simp only [coeff_proj, linL, lin, add_mul, coeff_add, coeff_C_mul, mul_assoc]
  rcases k with _ | k
  · simp only [← Algebra.smul_def, mul_coeff_zero, coeff_X_zero, zero_mul, mul_zero, add_zero,
      map_smul, smul_eq_mul, coeff_proj]
  · simp only [coeff_X_mul, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul, coeff_proj]

theorem eval_proj (φ : L →ₗ[F] F) (Q : L[X]) (a : F) :
    (proj φ Q).eval a = φ (Q.eval (algebraMap F L a)) := by
  rw [eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_of_le (natDegree_proj_le φ Q)),
    eval_eq_sum_range, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_proj, ← map_pow, mul_comm (Q.coeff k), ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

end Proj

/-! ## Packing -/

section Packing

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- The packed word `Σ_r w r · b r`. -/
def packW (b : ρ → L) (w : ρ → ι → F) : ι → L := fun x ↦ ∑ r, algebraMap F L (w r x) * b r

/-- The packed polynomial `Σ_r P r · b r`. -/
noncomputable def packP (b : ρ → L) (P : ρ → F[X]) : L[X] :=
  ∑ r, (P r).map (algebraMap F L) * C (b r)

theorem natDegree_packP_le (b : ρ → L) {d : ℕ} {P : ρ → F[X]} (hP : DegLE d P) :
    (packP b P).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
  exact (natDegree_mul_le).trans (by simpa only [natDegree_map, natDegree_C, add_zero] using hP r)

theorem eval_packP (b : ρ → L) (P : ρ → F[X]) (a : F) :
    (packP b P).eval (algebraMap F L a) = ∑ r, algebraMap F L ((P r).eval a) * b r := by
  simp only [packP, eval_finsetSum, eval_mul, eval_map, eval₂_at_apply, eval_C]

theorem coeff_packP (b : ρ → L) (P : ρ → F[X]) (k : ℕ) :
    (packP b P).coeff k = ∑ r, algebraMap F L ((P r).coeff k) * b r := by
  simp only [packP, finsetSum_coeff, coeff_mul_C, coeff_map]

variable (dom : ι ↪ F) (b : ρ → L) (π : L →ₗ[F] (ρ → F))
  (hπ : ∀ c : ρ → F, π (∑ r, algebraMap F L (c r) * b r) = c)

include hπ in
theorem proj_packP (P : ρ → F[X]) (r : ρ) :
    proj ((LinearMap.proj r).comp π) (packP b P) = P r := by
  ext k
  rw [coeff_proj, coeff_packP]
  exact congrFun (hπ fun s ↦ (P s).coeff k) r

omit [DecidableEq ι] in
include hπ in
/-- **Packing** ([CWYZ26], proof of Thm. 5.2): every exceptional pair of the lanes `(f, g)` is an
exceptional pair of the packed word. -/
theorem excSet_subset_excSetL [Fintype F] (f g : ρ → ι → F) (d A : ℕ) :
    excSet dom f g d A ⊆ excSetL dom (packW b f) (packW b g) d A := by
  classical
  intro p hp
  obtain ⟨P, hP, hA, hno⟩ := (mem_excSet _ _ _ _ _ _).mp hp
  -- Lane agreement implies packed agreement.
  have hsub : agree dom P (comb dom f g p.1 p.2) ⊆
      agreeL dom (packW b f) (packW b g) (packP b P) p.1 p.2 := by
    intro x hx
    rw [mem_agree] at hx
    rw [mem_agreeL, pt, eval_packP, eval_linL, packW, packW, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hx r, comb]
    simp only [map_add, map_mul]
    ring
  refine mem_filter.mpr ⟨mem_univ _, packP b P, natDegree_packP_le b hP,
    hA.trans (card_le_card hsub), ?_⟩
  rintro ⟨U, V, hU, hV, hPUV, hloss⟩
  apply hno
  let πr : ρ → L →ₗ[F] F := fun r ↦ (LinearMap.proj r).comp π
  refine ⟨fun r ↦ proj (πr r) U, fun r ↦ proj (πr r) V, fun r ↦ (natDegree_proj_le _ _).trans hU,
    fun r ↦ (natDegree_proj_le _ _).trans hV, fun r ↦ ?_, ?_⟩
  · rw [← proj_packP b π hπ P r, hPUV, proj_add, proj_linL_mul]
  · refine le_trans (card_le_card fun x hx ↦ ?_) hloss
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hsub hx, ?_⟩
    by_contra hgood
    push Not at hgood
    obtain ⟨r, hr⟩ := hbad
    have hf : π (packW b f x) = fun s ↦ f s x := hπ fun s ↦ f s x
    have hg : π (packW b g x) = fun s ↦ g s x := hπ fun s ↦ g s x
    rcases hr with hr | hr
    · apply hr
      rw [eval_proj, ← pt, hgood.1]
      exact congrFun hf r
    · apply hr
      rw [eval_proj, ← pt, hgood.2]
      exact congrFun hg r

end Packing

/-! ## Existence of a packing -/

/-- **A packing exists**: over a finite field `F`, the algebraic closure contains `|ρ|`
`F`-independent elements `b`, with an `F`-linear left inverse `π` of `c ↦ Σ_r c_r b_r`. -/
theorem exists_packing {ρ : Type*} [Fintype ρ] [Finite F] :
    ∃ (b : ρ → AlgebraicClosure F) (π : AlgebraicClosure F →ₗ[F] (ρ → F)),
      ∀ c : ρ → F, π (∑ r, algebraMap F (AlgebraicClosure F) (c r) * b r) = c := by
  classical
  set K := AlgebraicClosure F
  -- `K` is infinite, hence not finite-dimensional over the finite field `F`.
  have hinf : ¬ Module.Finite F K := fun h ↦ by
    have := h
    have : Finite K := Module.finite_of_finite F
    exact not_finite K
  -- An injective linear map from `ρ → F`.
  obtain ⟨b, hb⟩ : ∃ b : ρ → K, LinearIndependent F b := by
    have hrank : (Fintype.card ρ : Cardinal) ≤ Module.rank F K := by
      by_contra h
      exact hinf (Module.rank_lt_aleph0_iff.mp ((not_le.mp h).trans Cardinal.natCast_lt_aleph0))
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
    exact ⟨v ∘ Fintype.equivFin ρ, hv.comp _ (Fintype.equivFin ρ).injective⟩
  let φ : (ρ → F) →ₗ[F] K := Fintype.linearCombination F b
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hb
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective φ hφ
  refine ⟨b, π, fun c ↦ ?_⟩
  have := LinearMap.congr_fun hπ c
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
  have e : φ c = ∑ r, algebraMap F K (c r) * b r := by
    simp only [Fintype.linearCombination_apply, Algebra.smul_def, φ]
  rw [← e]
  exact this

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffPacking
