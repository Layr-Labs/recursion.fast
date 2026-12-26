import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv

section ScopeLvm6AffJohnson
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerJohnson.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerJohnson

  The Johnson count `jl n a r`, in natural numbers, for set systems. Candidate for ArkLib.
-/










/-!
# The Johnson count

Annex B of the leanVM specification (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`),
`thm:johnson-general`, and [CWYZ26], Lemma 3.2, in the integer form the Rust analysis
evaluates (`crates/pcs/src/whir_config/affine_mca.rs`, `johnson_list(n, a, r)`):

* `jl n a r = ⌊n (a - r) / (a² - n r)⌋`;
* `card_le_jl`: a family of sets of at least `a` points of an `n`-set, meeting pairwise in at most
  `r` points, has at most `jl n a r` members when `a² > n r`.

The proof is the double count of `LeanVM.Protocol.Whir.johnson_count` (Cauchy-Schwarz on the
incidence counts), repeated here so that the affine-combiner files depend on Mathlib alone.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset

section

/-- **The Johnson count** `⌊n (a - r) / (a² - n r)⌋` (`johnson_list(n, a, r)` in the Rust): at most
this many sets of at least `a` points of an `n`-set meet pairwise in at most `r` points, when
`a² > n r` (`card_le_jl`). -/
def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)

section SetSystem

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The double count: `L` sets of exactly `a` points of an `n`-set, pairwise meeting in at most `r`
points, satisfy `(|L| a)² ≤ n (|L| a + |L| (|L| - 1) r)`. -/
theorem jl_count (L : Finset β) (S : β → Finset ι) (a r : ℕ)
    (ha : ∀ b ∈ L, (S b).card = a)
    (hr : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (S b ∩ S b').card ≤ r) :
    (L.card * a) ^ 2 ≤ Fintype.card ι * (L.card * a + L.card * (L.card - 1) * r) := by
  set d : ι → ℕ := fun i ↦ ∑ b ∈ L, if i ∈ S b then 1 else 0 with hd
  have hcard (T : Finset ι) : ∑ i, (if i ∈ T then 1 else 0 : ℕ) = T.card := by
    rw [Finset.sum_boole]
    simp
  have h1 : ∑ i, d i = L.card * a := by
    rw [hd, Finset.sum_comm, Finset.sum_congr rfl fun b hb ↦ (hcard (S b)).trans (ha b hb)]
    simp
  have h2 : ∑ i, d i ^ 2 = ∑ b ∈ L, ∑ b' ∈ L, (S b ∩ S b').card := by
    simp_rw [hd, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [← hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i ∈ S b <;> by_cases h' : i ∈ S b' <;> simp [h, h']
  have h3 : ∑ b ∈ L, ∑ b' ∈ L, (S b ∩ S b').card ≤ L.card * a + L.card * (L.card - 1) * r := by
    calc
      _ ≤ ∑ b ∈ L, (a + (L.card - 1) * r) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        rw [← Finset.add_sum_erase L _ hb, Finset.inter_self, ha b hb]
        refine Nat.add_le_add_left ?_ a
        calc
          _ ≤ ∑ _b' ∈ L.erase b, r := Finset.sum_le_sum fun b' hb' ↦
                hr b hb b' (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb').symm
          _ = (L.card - 1) * r := by rw [Finset.sum_const, Finset.card_erase_of_mem hb,
                smul_eq_mul]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring
  calc
    (L.card * a) ^ 2 = (∑ i, d i) ^ 2 := by rw [h1]
    _ ≤ (univ : Finset ι).card * ∑ i, d i ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [Finset.card_univ, h2]
      exact Nat.mul_le_mul_left _ h3

/-- The double count for sets of at least `a` points: each set is shrunk to `a` of its points. -/
theorem jl_count_of_le (L : Finset β) (T : β → Finset ι) (a r : ℕ)
    (ha : ∀ b ∈ L, a ≤ (T b).card)
    (hr : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (T b ∩ T b').card ≤ r) :
    (L.card * a) ^ 2 ≤ Fintype.card ι * (L.card * a + L.card * (L.card - 1) * r) := by
  have hex (b : β) : ∃ S : Finset ι, b ∈ L → S ⊆ T b ∧ S.card = a := by
    by_cases hb : b ∈ L
    · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (ha b hb)
      exact ⟨S, fun _ ↦ ⟨hS, hcard⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hb⟩
  choose S hS using hex
  refine jl_count L S a r (fun b hb ↦ (hS b hb).2) fun b hb b' hb' hne ↦ ?_
  exact (Finset.card_le_card (Finset.inter_subset_inter (hS b hb).1 (hS b' hb').1)).trans
    (hr b hb b' hb' hne)

/-- **Johnson bound, integer form** (Annex B, `thm:johnson-general`; [CWYZ26, Lemma 3.2]): a
family of sets of at least `a` points of an `n`-set, meeting pairwise in at most `r` points, has
at most `jl n a r` members when `a² > n r`. -/
theorem card_le_jl (L : Finset β) (T : β → Finset ι) (a r : ℕ)
    (ha : ∀ b ∈ L, a ≤ (T b).card)
    (hr : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (T b ∩ T b').card ≤ r)
    (hgap : Fintype.card ι * r < a * a) :
    L.card ≤ jl (Fintype.card ι) a r := by
  set n := Fintype.card ι
  rcases L.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  have han : a ≤ n := (ha b₀ hb₀).trans (Finset.card_le_univ _)
  have hra : r ≤ a := by
    by_contra h
    have : a * a ≤ n * r := Nat.mul_le_mul han (not_le.mp h).le
    omega
  have hN : 1 ≤ L.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
  have hcount := jl_count_of_le L T a r ha hr
  unfold jl
  rw [Nat.le_div_iff_mul_le (by omega)]
  -- Divide the double count by `|L|`, in the integers.
  set N := L.card
  have hz : ((N : ℤ) * a) ^ 2 ≤ n * (N * a + N * (N - 1) * r) := by
    have := (Nat.cast_le (α := ℤ)).mpr hcount
    push_cast [Nat.cast_sub hN] at this
    linarith only [this]
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hdiv : (N : ℤ) * (a * a - n * r) ≤ n * (a - r) := by
    have h₁ : (N : ℤ) * ((N : ℤ) * (a * a - n * r)) ≤ N * (n * (a - r)) := by
      linear_combination hz
    exact le_of_mul_le_mul_left h₁ hNpos
  have hsub1 : ((a * a - n * r : ℕ) : ℤ) = a * a - n * r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub2 : ((a - r : ℕ) : ℤ) = a - r := by rw [Nat.cast_sub hra]
  have : ((N * (a * a - n * r) : ℕ) : ℤ) ≤ ((n * (a - r) : ℕ) : ℤ) := by
    push_cast [hsub1, hsub2]
    linarith only [hdiv]
  exact_mod_cast this

end SetSystem

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffJohnson

section ScopeLvm6AffTrivariate
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerTrivariate.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerTrivariate

  `L[X, Y, Z]` as nested polynomials `L[X][Y][Z]`: the algebra equivalence, its coefficients,
  evaluation along a line, and the `Z`-derivative. Candidate for ArkLib.
-/










/-!
# Trivariate polynomials as nested polynomials

`trivEquiv L : MvPolynomial (Fin 3) L ≃ₐ[L] L[X][Y][Z]` sends the variables `0, 1, 2` (`X, Y, Z`)
to `C (C X)`, `C X` and `X`: `Z` is the outer variable, `Y` the middle one, `X` the inner one.

* `coeff_trivEquiv`: `((Q.coeff m₂).coeff m₁).coeff m₀ = coeff m Q`;
* `trivEval x y z`: substituting `x, y, z ∈ L[X]`, and `trivEval_trivEquiv`:
  `trivEval x y z (trivEquiv Q) = Q(x, y, z)`;
* `trivEquiv_pderiv`: the `Z`-derivative is the outer derivative.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Polynomial

section

variable (L : Type*) [Field L]

/-- `L[X]` as `MvPolynomial (Fin 1) L`. -/
noncomputable def triv1 : MvPolynomial (Fin 1) L ≃ₐ[L] L[X] :=
  (MvPolynomial.finSuccEquiv L 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv L (Fin 0)))

/-- `L[Y, X]` (variables `0, 1`) as `L[X][Y]`. -/
noncomputable def triv2 : MvPolynomial (Fin 2) L ≃ₐ[L] L[X][X] :=
  (MvPolynomial.finSuccEquiv L 1).trans (Polynomial.mapAlgEquiv (triv1 L))

/-- **`L[X, Y, Z]` as `L[X][Y][Z]`.** -/
noncomputable def trivEquiv : MvPolynomial (Fin 3) L ≃ₐ[L] L[X][X][X] :=
  (MvPolynomial.renameEquiv L (Equiv.swap 0 2)).trans
    ((MvPolynomial.finSuccEquiv L 2).trans (Polynomial.mapAlgEquiv (triv2 L)))

variable {L}

@[simp] theorem triv1_X : triv1 L (MvPolynomial.X 0) = X := by
  rw [triv1, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

@[simp] theorem trivEquiv_X_two : trivEquiv L (MvPolynomial.X 2) = X := by
  rw [trivEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    Equiv.swap_apply_right, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero,
    coe_mapAlgEquiv, map_X]

@[simp] theorem triv2_X_zero : triv2 L (MvPolynomial.X 0) = X := by
  rw [triv2, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

@[simp] theorem triv2_X_one : triv2 L (MvPolynomial.X 1) = C X := by
  rw [triv2, AlgEquiv.trans_apply, show (1 : Fin 2) = Fin.succ 0 from rfl,
    MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  exact congrArg C triv1_X

@[simp] theorem trivEquiv_X_one : trivEquiv L (MvPolynomial.X 1) = C X := by
  have h : (Equiv.swap (0 : Fin 3) 2) 1 = Fin.succ 0 := by decide
  rw [trivEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  exact congrArg C triv2_X_zero

@[simp] theorem trivEquiv_X_zero : trivEquiv L (MvPolynomial.X 0) = C (C X) := by
  have h : (Equiv.swap (0 : Fin 3) 2) 0 = Fin.succ 1 := by decide
  rw [trivEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  exact congrArg C triv2_X_one

@[simp] theorem trivEquiv_C (c : L) : trivEquiv L (MvPolynomial.C c) = C (C (C c)) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl

/-- The image of a monomial. -/
theorem trivEquiv_monomial (m : Fin 3 →₀ ℕ) (c : L) :
    trivEquiv L (MvPolynomial.monomial m c) =
      C (C (C c * X ^ m 0) * X ^ m 1) * X ^ m 2 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow, trivEquiv_C,
    trivEquiv_X_zero, trivEquiv_X_one, trivEquiv_X_two]
  simp only [C_mul, C_pow]
  ring

/-- **The coefficients of the nested form.** -/
theorem coeff_trivEquiv (Q : MvPolynomial (Fin 3) L) (m : Fin 3 →₀ ℕ) :
    (((trivEquiv L Q).coeff (m 2)).coeff (m 1)).coeff (m 0) = Q.coeff m := by
  induction Q using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [trivEquiv_monomial, MvPolynomial.coeff_monomial, coeff_C_mul_X_pow,
      apply_ite (fun p : L[X][X] ↦ p.coeff (m 1)), coeff_C_mul_X_pow, coeff_zero,
      apply_ite (fun p : L[X] ↦ p.coeff (m 0)), apply_ite (fun p : L[X] ↦ p.coeff (m 0)),
      coeff_C_mul_X_pow]
    have hiff : n = m ↔ (m 2 = n 2 ∧ m 1 = n 1 ∧ m 0 = n 0) :=
      ⟨fun h ↦ by subst h; simp only [Fin.isValue,
          and_self], fun ⟨a, b, c⟩ ↦ by ext i; fin_cases i <;> simp [a, b, c]⟩
    by_cases h : n = m
    · obtain ⟨a, b, c'⟩ := hiff.mp h
      simp only [Fin.isValue, a, h, ↓reduceIte, b, c']
    · have := mt hiff.mpr h
      split_ifs <;> simp_all only [Fin.isValue, and_self, iff_true, and_false, not_false_eq_true,
          false_and, coeff_zero]
  | add p q hp hq => simp only [map_add, Fin.isValue, coeff_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply]

/-- Substituting `x, y, z ∈ L[X]` for the inner, middle and outer variables. -/
noncomputable def trivEval (x y z : L[X]) : L[X][X][X] →+* L[X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom C x) y) z

/-- **Evaluation through the nested form**: `trivEval x y z (trivEquiv Q) = Q(x, y, z)`. -/
theorem trivEval_trivEquiv (x y z : L[X]) (Q : MvPolynomial (Fin 3) L) :
    trivEval x y z (trivEquiv L Q) = MvPolynomial.aeval ![x, y, z] Q := by
  have : (trivEval x y z).comp (trivEquiv L).toRingHom =
      (MvPolynomial.aeval (R := L) ![x, y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp only [trivEval, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
        RingHom.coe_comp, coe_eval₂RingHom, RingHom.coe_coe, Function.comp_apply, trivEquiv_C,
        eval₂_C, Nat.succ_eq_add_one, Nat.reduceAdd, AlgHom.toRingHom_eq_coe, MvPolynomial.algHom_C,
        algebraMap_eq]
    · fin_cases i <;> simp only [trivEval, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingEquiv_toRingHom, Fin.zero_eta, Fin.isValue, RingHom.coe_comp,
        coe_eval₂RingHom, RingHom.coe_coe, Function.comp_apply, trivEquiv_X_zero, eval₂_C, eval₂_X,
        Nat.succ_eq_add_one, Nat.reduceAdd, AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Fin.mk_one, trivEquiv_X_one, Matrix.cons_val_one, Fin.reduceFinMk,
        trivEquiv_X_two, Matrix.cons_val]
  exact congrArg (fun φ : MvPolynomial (Fin 3) L →+* L[X] ↦ φ Q) this

/-- **The `Z`-derivative** is the outer derivative of the nested form. -/
theorem trivEquiv_pderiv (Q : MvPolynomial (Fin 3) L) :
    trivEquiv L (MvPolynomial.pderiv 2 Q) = derivative (trivEquiv L Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [Fin.isValue, MvPolynomial.derivation_C, map_zero, trivEquiv_C, derivative_C]
  | add p q hp hq => simp only [Fin.isValue, map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, map_mul,
      derivative_mul]
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, MvPolynomial.pderiv_X, ne_eq,
        Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, map_zero, mul_zero, trivEquiv_X_zero,
        zero_add, derivative_C, add_zero, Fin.mk_one, trivEquiv_X_one, Fin.reduceFinMk,
        Pi.single_eq_same, map_one, mul_one, trivEquiv_X_two, derivative_X] <;> ring

end

end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffTrivariate
