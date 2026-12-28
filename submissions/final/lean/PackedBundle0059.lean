import LvmCpAmbientStacking
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import LvmKeccakRmfeLit
import PackedBundle0041
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Operations
import RecursionFast.Library.Security
import RecursionFast.Contract.Relation
import PackedBundle0043

section ScopeLvmCpPowerBatching
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/PowerBatching.lean` (formal rev 40f877dc) as `LvmCpPowerBatching` for lvm (WP-2).
/-
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Derived-source notice:
Copyright (c) 2026 Leanth Contributors. All rights reserved.
-/

/-
  LeanVM.Protocol.ToCompPoly.PowerBatching

  Power batching of weighted claims, with exponents starting at zero.
-/






-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmTypedVEqPhasesXOff`, outside its import closure.)

/-!
# Power batching

A family of `J` values or tables is combined with powers `ρ^j`, starting at zero.
The difference polynomial has degree at most `J - 1`. A false singleton remains false
at every challenge, including zero. The empty family is handled separately.

Candidate for CompPoly: finite power combinations, their multilinear table pairing and
extension, and the finite-field root count. The values are fixed before the challenge is
chosen.

Derived from the zero-based scalar-batching results in Verified-zkEVM/leanth at
23929f8c922cd4461ab22dbfaa6520f3ad23a3b2, by Aristotle (Harmonic), Stefano Rocca and
Elias Judin: `Leanth/ProofSystem/ZeroCheck.lean:670-697`, `scalarBatch_rejection` and
`scalarBatch_eq_zero`. The current API takes separate actual and claimed values, exposes the
difference polynomial, and includes the empty case. `Leanth/ProofSystem/Stacking.lean:779-804`
uses positive powers in `BatchedAccepts` and `batchPoly`; that distinct convention has an
additional automatic root at zero and a `J` bound.

-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R] {J μ : ℕ}

/-- A finite power combination, with coefficient zero weighted by one. -/
def powerBatch (a : Fin J → R) (ρ : R) : R := ∑ j : Fin J, a j * ρ ^ j.val

/-- The polynomial whose coefficients are the differences of the individual claims. -/
noncomputable def batchDifference (a v : Fin J → R) : Polynomial R :=
  ∑ j : Fin J, Polynomial.monomial j.val (a j - v j)

/-- The coefficient at index `j` is precisely the difference of claim `j`. -/
theorem coeff_batchDifference (a v : Fin J → R) (j : Fin J) :
    (batchDifference a v).coeff j.val = a j - v j := by
  classical
  simp only [batchDifference, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A false component makes the difference polynomial nonzero. -/
theorem batchDifference_ne_zero (a v : Fin J → R) (h : ∃ j, a j ≠ v j) :
    batchDifference a v ≠ 0 := by
  obtain ⟨j, hj⟩ := h
  intro hp
  have hc := coeff_batchDifference a v j
  rw [hp, Polynomial.coeff_zero] at hc
  exact hj (sub_eq_zero.mp hc.symm)

/-- Evaluation of the difference polynomial is the difference of the two batches. -/
theorem eval_batchDifference (a v : Fin J → R) (ρ : R) :
    (batchDifference a v).eval ρ = powerBatch a ρ - powerBatch v ρ := by
  simp [batchDifference, powerBatch, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.sum_sub_distrib]

/-- The zero polynomial convention makes the same natural-degree bound valid when `J = 0`. -/
theorem natDegree_batchDifference_le (a v : Fin J → R) :
    (batchDifference a v).natDegree ≤ J - 1 := by
  unfold batchDifference
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (Polynomial.natDegree_monomial_le (a j - v j)).trans (by have := j.isLt; omega)

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At most `J - 1` challenges make a false family appear true after power batching. -/
theorem card_false_batch_le (a v : Fin J → F) (h : ∃ j, a j ≠ v j) :
    (Finset.univ.filter fun ρ ↦ powerBatch a ρ = powerBatch v ρ).card ≤ J - 1 := by
  have hp := batchDifference_ne_zero a v h
  calc
    _ ≤ (batchDifference a v).roots.toFinset.card := by
      apply Finset.card_le_card
      intro ρ hρ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact (eval_batchDifference a v ρ).trans
        (sub_eq_zero.mpr (Finset.mem_filter.mp hρ).2)
    _ ≤ (batchDifference a v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (batchDifference a v).natDegree := Polynomial.card_roots' _
    _ ≤ J - 1 := natDegree_batchDifference_le a v

end FiniteField

end
end LeanVM.Protocol

end ScopeLvmCpPowerBatching

section ScopeLvmCpFingerprint
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/Fingerprint.lean` (formal rev 40f877dc) as `LvmCpFingerprint` for lvm (WP-2).
/-
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Derived-source notice:
Copyright (c) 2026 Leanth Contributors. All rights reserved.
-/

/-
  LeanVM.Protocol.ToCompPoly.Fingerprint

  Symbolic fingerprints of hypercube tables over arbitrary commutative rings.
-/





/-!
# Multilinear fingerprints

Candidate for CompPoly: the symbolic multilinear extension of a hypercube value table,
with coordinate `j` reading the low-order bit `j`. Evaluation agrees with CompPoly's
mixed-ring evaluator. No base/extension-field protocol assembly is defined here.

Derived from Verified-zkEVM/leanth at 23929f8c922cd4461ab22dbfaa6520f3ad23a3b2,
by Aristotle (Harmonic), Stefano Rocca and Elias Judin,
`Leanth/ProofSystem/Logup.lean:275-444`: `fingerprintPoly`, `eval_fingerprintPoly`,
`fingerprintPoly_injective`, and `totalDegree_fingerprintPoly`. The original notice above
is retained for this derived algebra. No logarithmic derivative or
characteristic-versus-multiplicity assumption enters this module.

The fingerprint has `n` variables. The grand-product challenge is a separate polynomial
variable over this coefficient ring, so it cannot be confused with a fingerprint coordinate.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The symbolic multilinear extension of a tuple, with little-endian Boolean indexing. -/
noncomputable def fingerprintPoly (t : CMlPolynomialEval R n) : MvPolynomial (Fin n) R :=
  ∑ i : Fin (2 ^ n), MvPolynomial.C t[i] *
    ∏ j : Fin n, if i.val.testBit j.val then MvPolynomial.X j else 1 - MvPolynomial.X j

/-- Symbolic evaluation agrees with the actual CompPoly mixed-ring multilinear evaluator. -/
theorem eval₂_fingerprintPoly (t : CMlPolynomialEval R n) (φ : R →+* S)
    (z : Vector S n) :
    MvPolynomial.eval₂ φ (fun j ↦ z[j]) (fingerprintPoly t) = eval₂Mle t φ z := by
  rw [eval₂Mle, evalMle_eq_sum]
  simp [fingerprintPoly, CMlPolynomialEval.map, lagrangeBasis_getElem_nat, apply_ite]

/-- Boolean evaluation reads the corresponding input coordinate, in every characteristic. -/
theorem eval_fingerprintPoly_boolVec (t : CMlPolynomialEval R n) (i : Fin (2 ^ n)) :
    MvPolynomial.eval (fun j ↦ (boolVec i : Vector R n)[j]) (fingerprintPoly t) = t[i] := by
  have h := eval₂_fingerprintPoly t (RingHom.id R) (boolVec i)
  simpa [eval₂Mle, CMlPolynomialEval.map, evalMle_boolVec] using h

/-- Distinct tuples give distinct symbolic fingerprints; no field hypothesis is needed. -/
theorem fingerprintPoly_injective :
    Function.Injective (fingerprintPoly (R := R) (n := n)) := by
  intro t u h
  apply Vector.ext
  intro i hi
  have ht := eval_fingerprintPoly_boolVec t ⟨i, hi⟩
  have hu := eval_fingerprintPoly_boolVec u ⟨i, hi⟩
  rw [h] at ht
  simpa only [Fin.getElem_fin] using ht.symm.trans hu

/-- Each Boolean basis factor has degree at most one, so the total degree is at most `n`. -/
theorem totalDegree_fingerprintPoly (t : CMlPolynomialEval R n) :
    (fingerprintPoly t).totalDegree ≤ n := by
  classical
  nontriviality R using (Subsingleton.elim (fingerprintPoly t) 0)
  unfold fingerprintPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · simp
      · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        simp
    _ = n := by simp

/-- Coefficient mapping commutes with fingerprints, including noninjective maps. -/
theorem map_fingerprintPoly (t : CMlPolynomialEval R n) (φ : R →+* S) :
    MvPolynomial.map φ (fingerprintPoly t) =
      fingerprintPoly (CMlPolynomialEval.map φ t) := by
  classical
  simp [fingerprintPoly, CMlPolynomialEval.map, apply_ite]

/-- Reflecting inequality after a coefficient map needs the map's injectivity. -/
theorem mapped_fingerprint_ne {R S : Type*} [Semiring R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ)
    {t u : CMlPolynomialEval R n} (htu : t ≠ u) :
    fingerprintPoly (CMlPolynomialEval.map φ t) ≠
      fingerprintPoly (CMlPolynomialEval.map φ u) := by
  exact fun h ↦ htu ((Vector.map_inj_right fun _ _ h ↦ hφ h).mp
    (fingerprintPoly_injective h))

/-- A grand-product factor with a distinct formal challenge at `none`; the fingerprint
coordinates occupy `some j`. -/
noncomputable def fingerprintFactorPoly (t : CMlPolynomialEval R n) :
    MvPolynomial (Option (Fin n)) R :=
  MvPolynomial.X none - MvPolynomial.rename some (fingerprintPoly t)

/-- The extra formal variable evaluates to the grand-product challenge. -/
theorem eval₂_fingerprintFactorPoly (t : CMlPolynomialEval R n) (φ : R →+* S)
    (z : Vector S n) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (fingerprintFactorPoly t) =
      β - eval₂Mle t φ z := by
  rw [fingerprintFactorPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_rename]
  exact congrArg (β - ·) (eval₂_fingerprintPoly t φ z)

/-- Adding the separate grand-product challenge gives joint degree at most `max 1 n`, not
`n + 1`. -/
theorem totalDegree_fingerprintFactorPoly (t : CMlPolynomialEval R n) :
    (fingerprintFactorPoly t).totalDegree ≤ max 1 n := by
  classical
  nontriviality R using (Subsingleton.elim (fingerprintFactorPoly t) 0)
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  apply max_le_max
  · simp
  · exact (MvPolynomial.totalDegree_rename_le some (fingerprintPoly t)).trans
      (totalDegree_fingerprintPoly t)

end
end LeanVM.Protocol

end ScopeLvmCpFingerprint

section ScopeLvmWhirCounting
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean` (formal rev 40f877dc) as `LvmWhirCounting` for lvm (WP-7).
/-
  LeanVM.Protocol.ToArkLib.Whir.Counting

  Small counts for a round-by-round soundness analysis: independent queries landing in a set, a
  union bound over a list, power batching of a nonzero discrepancy, and agreement of two distinct
  low-degree polynomials. Candidate for ArkLib.
-/





/-!
# Counting lemmas for WHIR

Count forms of the elementary steps of the proof of Annex B, `thm:rbr`, of the leanVM
specification (leanVM `127510d1`, `doc/leanvm/body/b-polynomial-commitment-scheme.tex`):

* `card_forall_mem`, `card_forall_mem_fin`: the query step. Of the `|ι|^t` query vectors
  `x : Fin t → ι`, exactly `|A|^t` land in `A` at every query, the count behind the error
  `(1 - γ)^t` when `A` is the agreement set of a far word.
* `card_filter_exists_le`: the union bound over a finite list, used for the batching and fold
  challenges with one bad set per list member.
* `card_powerBatch_eq_zero_le`: the batching step. A discrepancy vector `d : Fin J → F` that is
  not identically zero has `Σ_t λ^t d_t = 0` at at most `J - 1` values `λ`, from
  `card_false_batch_le` of `LeanVM.Protocol.ToCompPoly.PowerBatching`.
* `card_polyEval_eq_le`, `card_quadratic_eq_le`: the fold step's sumcheck part. Two distinct
  coefficient vectors of length `d + 1` agree as polynomials at at most `d` points; for degree
  `2` in Horner form `c₀ + x (c₁ + x c₂)`, at at most `2` points. The sumcheck round's message
  form is `LeanVM.Protocol.SumcheckRound.card_filter_evaluate_eq_le`.
-/

namespace LeanVM.Protocol.Whir

open Finset

section

/-! ## Queries -/

/-- **Query count.** Exactly `|A|^|Q|` maps `Q → ι` land in `A` at every point of `Q`. -/
theorem card_forall_mem {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]
    (A : Finset ι) [DecidablePred fun x : Q → ι ↦ ∀ q, x q ∈ A] :
    (univ.filter fun x : Q → ι ↦ ∀ q, x q ∈ A).card = A.card ^ Fintype.card Q := by
  classical
  have h : (univ.filter fun x : Q → ι ↦ ∀ q, x q ∈ A) = Fintype.piFinset fun _ ↦ A := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]

/-- **Query count, `t` queries.** Exactly `|A|^t` query vectors `x : Fin t → ι` land in `A`
at every query. -/
theorem card_forall_mem_fin {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (t : ℕ)
    [DecidablePred fun x : Fin t → ι ↦ ∀ q, x q ∈ A] :
    (univ.filter fun x : Fin t → ι ↦ ∀ q, x q ∈ A).card = A.card ^ t := by
  rw [card_forall_mem, Fintype.card_fin]

/-! ## Union bound -/

/-- **Union bound over a list.** If each member of `L` has at most `N` bad challenges, at most
`|L| N` challenges are bad for some member. -/
theorem card_filter_exists_le {X G : Type*} [Fintype G] [DecidableEq G] (L : Finset X)
    (bad : X → G → Prop) [∀ U, DecidablePred (bad U)] [DecidablePred fun s ↦ ∃ U ∈ L, bad U s]
    {N : ℕ} (h : ∀ U ∈ L, (univ.filter (bad U)).card ≤ N) :
    (univ.filter fun s ↦ ∃ U ∈ L, bad U s).card ≤ L.card * N := by
  classical
  calc
    _ ≤ (L.biUnion fun U ↦ univ.filter (bad U)).card :=
      Finset.card_le_card fun s hs ↦ by
        obtain ⟨U, hU, hb⟩ := (Finset.mem_filter.mp hs).2
        exact Finset.mem_biUnion.mpr ⟨U, hU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ U ∈ L, (univ.filter (bad U)).card := Finset.card_biUnion_le
    _ ≤ L.card * N := by simpa using Finset.sum_le_card_nsmul L _ N h

/-! ## Polynomial agreement -/

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Batching count.** A discrepancy vector `d : Fin J → F` that is not identically zero has
`Σ_t d_t λ^t = 0` at at most `J - 1` values of `λ`. -/
theorem card_powerBatch_eq_zero_le {J : ℕ} (d : Fin J → F) (h : ∃ t, d t ≠ 0) :
    (univ.filter fun l : F ↦ ∑ t : Fin J, d t * l ^ t.val = 0).card ≤ J - 1 := by
  have := card_false_batch_le d 0 (by simpa using h)
  simpa [powerBatch] using this

/-- **Low-degree agreement count.** Two distinct coefficient vectors of length `d + 1` give
polynomials agreeing at at most `d` points. -/
theorem card_polyEval_eq_le {d : ℕ} (c c' : Fin (d + 1) → F) (hne : c ≠ c') :
    (univ.filter fun x : F ↦ ∑ i : Fin (d + 1), c i * x ^ i.val =
        ∑ i : Fin (d + 1), c' i * x ^ i.val).card ≤ d := by
  have h : ∃ i, c i ≠ c' i := by
    by_contra hall
    exact hne (funext fun i ↦ not_not.mp fun hi ↦ hall ⟨i, hi⟩)
  have hb := card_false_batch_le c c' h
  simp only [powerBatch, Nat.add_sub_cancel] at hb
  refine le_of_eq_of_le ?_ hb
  congr 1

/-- **Quadratic agreement count.** Two distinct polynomials of degree at most `2`, given by their
coefficient vectors in Horner form `c₀ + x (c₁ + x c₂)`, agree at at most `2` points. -/
theorem card_quadratic_eq_le (c c' : Fin 3 → F) (hne : c ≠ c') :
    (univ.filter fun x : F ↦ c 0 + x * (c 1 + x * c 2) = c' 0 + x * (c' 1 + x * c' 2)).card ≤
      2 := by
  have hform (e : Fin 3 → F) (x : F) :
      e 0 + x * (e 1 + x * e 2) = ∑ i : Fin 3, e i * x ^ i.val := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  simpa only [hform] using card_polyEval_eq_le (d := 2) c c' hne

end Field

end
end LeanVM.Protocol.Whir

end ScopeLvmWhirCounting

section ScopeLvmDslProg
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/Prog.lean` (formal rev 40f877dc) as `LvmDslProg` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.Prog

  The interactive-oracle reading of the verifier language of `Statement.LeanVmVerifier`: histories
  of prover messages, challenges and committed words, and the round-by-round certificate whose
  escape probabilities the random-oracle theorem sums.
-/







/-!
# The interactive reading of the verifier language

The language (`VerifierProgram`, its five operations, and the compiled reading `runProof` on a proof
with a hash function) is defined with the verifier, in `Statement.LeanVmVerifier` (Part 2). This
module gives the second reading of the same programs: a public-coin protocol in which the prover
sends field elements and whole matrices (`Word`s), and the verifier draws uniform challenges and
reads rows of the matrices directly. A run is a history (`List Ev`).

Soundness is stated on the interactive reading by a *doom certificate* (`Cert`): a predicate
`D` on histories ("the prover has lost") that prover moves keep, that the verdict refutes, and
that each *group* of challenges (the maximal run of samples and openings between two prover
moves) leaves with probability at most `ε` (`esc`). This is round-by-round soundness
([CCHLRR19]) with the challenges between two prover messages taken together, the form in which
a run of squeezes with no absorb in between (the query positions of a WHIR level) has its
escape probability. The random-oracle theorem turns a certificate into a bound on the compiled
verifier.

## Conventions

* A committed matrix is a `Word`: position `p` holds the row `word (p % 2^height)`, the reading
  the Merkle path gives a position (its low `height` bits pick the leaf,
  `crates/verifier/src/merkle.rs:30-35`).
* A history records a commitment with its shape and word, an opening with the rows the words
  give (`answer`); `Reachable P h` says `h` is a run of `P` with every opening answered from the
  words committed before it, and every committed word well shaped.
* The nonce of a proof of work is not recorded: no interactive reading depends on it.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

section

namespace VerifierProgram

variable {α β γ : Type}

@[simp] theorem pure_eq (a : α) : (pure a : VerifierProgram α) = ret a := rfl

@[simp] theorem bind_eq (p : VerifierProgram α) (f : α → VerifierProgram β) : p >>= f = p.bind
    f := rfl

@[simp] theorem ret_bind (a : α) (f : α → VerifierProgram β) : (ret a).bind f = f a := rfl

theorem bind_ret (p : VerifierProgram α) : p.bind ret = p := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind b k ih => simp only [bind, ih]
  | commit h w k ih => simp only [bind, ih]
  | query i ps k ih => simp only [bind, ih]

theorem bind_assoc (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind b k ih => simp only [bind, ih]
  | commit h w k ih => simp only [bind, ih]
  | query i ps k ih => simp only [bind, ih]

instance : LawfulMonad VerifierProgram := LawfulMonad.mk'
  (id_map := fun p ↦ bind_ret p)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := fun p f g ↦ bind_assoc p f g)

end VerifierProgram

-- lvm (WP-2): leanVM's `Fintype Digest` and `Fintype KeccakState` instances (random-oracle side,
-- they need `Fintype UInt64`, absent at the contract's pins) are not ported.


/-! ## The interactive reading -/

-- `Word`, a committed matrix (the row at each position), is the statement's
-- (`Statement/Prover/Script.lean`).

/-- Every row of a word has `width` entries. -/
def WellShaped (width : ℕ) (word : Word) : Prop := ∀ p, (word p).length = width

/-- An event of an interactive run. -/
inductive Ev where
  /-- The prover sent the scalar `x`. -/
  | read (x : E)
  /-- The verifier drew the challenge `c`. -/
  | sample (c : E)
  /-- The prover passed (or skipped) a proof of work of `bits` bits. -/
  | grind (bits : ℕ)
  /-- The prover committed `word`, a matrix of `2^height` rows of `width` words. -/
  | commit (height width : ℕ) (word : Word)
  /-- The verifier opened rows and read `rows`. -/
  | query (rows : List (List K))

/-- The commitments of a history, in order, with their shapes. -/
def commits : List Ev → List (ℕ × ℕ × Word)
  | [] => []
  | Ev.commit h w word :: es => (h, w, word) :: commits es
  | _ :: es => commits es

/-- The rows the `i`-th commitment of `h` holds at `positions`, if there is such a commitment. -/
def answer (h : List Ev) (i : ℕ) (positions : List ℕ) : Option (List (List K)) :=
  (commits h)[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)

namespace VerifierProgram

variable {α : Type}

/-- The program after a history: follow the events, each of the kind the program expects. -/
def after : VerifierProgram α → List Ev → Option (VerifierProgram α)
  | p, [] => some p
  | read k, Ev.read x :: es => (k x).after es
  | sample k, Ev.sample c :: es => (k c).after es
  | grind b k, Ev.grind b' :: es => if b = b' then k.after es else none
  | commit h w k, Ev.commit h' w' _ :: es => if h = h' ∧ w = w' then k.after es else none
  | query _ _ k, Ev.query rows :: es => (k rows).after es
  | _, _ :: _ => none

/-- The interactive runs of a program: every prover move the program expects, every challenge,
every well-shaped commitment, and every opening answered from the words committed so far. -/
inductive Reachable (P : VerifierProgram α) : List Ev → Prop where
  | nil : Reachable P []
  | read {h k} (x : E) : Reachable P h → P.after h = some (read k) →
      Reachable P (h ++ [Ev.read x])
  | sample {h k} (c : E) : Reachable P h → P.after h = some (sample k) →
      Reachable P (h ++ [Ev.sample c])
  | grind {h b k} : Reachable P h → P.after h = some (grind b k) →
      Reachable P (h ++ [Ev.grind b])
  | commit {h ht w k} (word : Word) : Reachable P h → P.after h = some (commit ht w k) →
      WellShaped w word → Reachable P (h ++ [Ev.commit ht w word])
  | query {h i ps k rows} : Reachable P h → P.after h = some (query i ps k) →
      answer h i ps = some rows → Reachable P (h ++ [Ev.query rows])

end VerifierProgram

/-- A history ends with a prover move (or is empty): the points at which a group of challenges
can start. -/
def Boundary : List Ev → Prop
  | [] => True
  | h => match h.getLast? with
    | some (Ev.read _) => True
    | some (Ev.grind _) => True
    | some (Ev.commit _ _ _) => True
    | _ => False

/-- The proof-of-work bits of the move that ends a history, `0` if it ends otherwise. -/
def grindBits (h : List Ev) : ℕ :=
  match h.getLast? with
  | some (Ev.grind b) => b
  | _ => 0

/-- The escape probability of a group: from history `h` at program `p`, the probability over
the group's uniform challenges that the run reaches the next prover move, or the verdict,
outside the doom predicate `D`. Openings answer from the words of `h`; an opening of a missing
commitment, and a rejection, escape nothing. -/
noncomputable def esc (D : List Ev → Prop) : List Ev → VerifierProgram Bool → ENNReal
  | h, VerifierProgram.sample k
      => (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc D (h ++ [Ev.sample c]) (k c)
  | h, VerifierProgram.query i ps k => match answer h i ps with
    | some rows => esc D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, VerifierProgram.fail => 0
  | _, VerifierProgram.ret false => 0
  | h, _ => by classical exact if D h then 0 else 1

/-- A **doom certificate** for the program `P`: a predicate `D` on histories ("the prover has
lost") with

* `read`, `grind`, `commit`: prover moves keep it (`commit` for well-shaped words);
* `group`: from a boundary history in `D` at which the program draws a challenge or opens rows,
  the group of challenges escapes `D` with probability at most `ε h`;
* `final`: the program does not accept from a history in `D`.

The random-oracle theorem bounds the probability that the compiled verifier accepts a proof whose
extracted history passes through `D` by the number of queries times the largest `ε`, each
discounted by the proof of work that precedes its group, plus the hash's collision terms. -/
structure Cert (P : VerifierProgram Bool) where
  /-- The doom predicate. -/
  D : List Ev → Prop
  /-- The escape bound of the group starting at a history. -/
  ε : List Ev → ENNReal
  /-- A scalar from the prover keeps doom. -/
  read : ∀ {h k} (x : E), P.Reachable h → P.after h = some (.read k) → D h →
    D (h ++ [Ev.read x])
  /-- A proof of work keeps doom. -/
  grind : ∀ {h b k}, P.Reachable h → P.after h = some (.grind b k) → D h →
    D (h ++ [Ev.grind b])
  /-- A well-shaped commitment keeps doom. -/
  commit : ∀ {h ht w k} (word : Word), P.Reachable h → P.after h = some (.commit ht w k) →
    WellShaped w word → D h → D (h ++ [Ev.commit ht w word])
  /-- A group of challenges escapes doom with probability at most `ε`. -/
  group : ∀ {h p}, P.Reachable h → Boundary h → P.after h = some p →
    (∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k) → D h → esc D h p ≤ ε h
  /-- The verifier rejects from doom. -/
  final : ∀ {h}, P.Reachable h → P.after h = some (.ret true) → ¬ D h

end
end LeanVM.Protocol.Compile

end ScopeLvmDslProg

section ScopeLvmCompile
-- WP-5 (FS). New for lvm (BLUEPRINT §2.2, §7.3): the Fiat–Shamir compilation of a verifier
-- program onto the contract's oracle, the first-preimage reading of committed words, and the
-- specification extractor.






-- ===== merged from `LvmProg` (GOLF module merge: `LvmProg.lean` is now a stub importing `LvmCompile`) =====
section
-- WP-5 (FS), reconciled at the PB merge (INT-1, BLUEPRINT §11 A15). This module only re-exports
-- WP-2's canonical definitions: `LeanVM.Parameters.K`/`E` (`LvmFields`), `instFintypeK`
-- (`LvmFieldFacts`), `VerifierProgram`, `bind` (`LvmDsl`) and `Word`, `WellShaped`, `Ev`, `commits`,
-- `answer`, `after`, `Reachable`, `Boundary`, `grindBits`, `esc`, `Cert` (`LvmDslProg`). The FS
-- compiler's modules import this one; nothing is declared here.

end
-- ===== end of `LvmProg` =====

/-!
# The compiled verifier (`compile P` of BLUEPRINT §7.3)

A **scheme** (`Scheme`) fixes the statement type, the interactive program `P x` of each statement,
the statement's bytes in the seed, the proof's header parser, the executable statement check, the cap
level of each commitment shape, the constant first query `q₀`, and the byte decoders of `E`
scalars, `K` words and challenges (with the uniformity of the challenge map, `chal_sum`).

**The compiled verifier** `S.V c π` (BLUEPRINT §2.2, generic in the program):

* parse the header `x` of `π` (`hdr`), check `ok c x` natively; ask `q₀` (answer `a₀`), then the
  seed `a₀ ‖ enc x` (answer: the state `st₀`);
* run `P x` on the body with a state `st` and a buffer `buf` of absorbed-but-unsqueezed bytes:
  a `read` takes `rw n` bytes of the body into `buf` (the `n`-th read of the run; 24 by default; lvm2 E2F:
  `runW` carries `n`, `trun` reads it off the history, `nReads`); a `commit` takes the cap (`2^c` digests,
  `c = capOf height width`) into `buf` and records it; a `sample` asks `st ‖ buf` (one query per
  challenge: the answer is the new state, its first 24 bytes the challenge, `chal`) and empties
  `buf`; a `query` opens each position from the body: the leaf's bytes (the row's last `occ`
  words, `Scheme.occ`; the words before them read as zero) are a leaf query, each
  sibling a node query `left ‖ right` (the position's bit at the level choosing the side), and the
  last answer must be the cap node above the position; `ret b` accepts iff `b` and the body is used
  up exactly; `fail` and `grind` (no proofs of work) reject;
* every Fiat–Shamir query is checked against `queryCap` before it is asked.

**The first-preimage reading** (`wordOf L ci`): the row at a position is read from the log by
walking down from the cap node over the *first* entry whose answer is the node (`findA`), taking
the half of a 64-byte query the position's bit names, then the first entry whose answer is the
leaf digest: its query's bytes are the leaf, read as the row by `padRow`; a missing entry reads as the empty byte
string (an erasure). Under no bad event (`LvmLog`) the reading of a cap absorbed into a query of
the log never changes when the log grows (`LvmForest`), and agrees with every Merkle opening the
verifier accepts.

**`trun`** runs the same program on a log and returns the interactive history it follows, words
read by `wordOf`; **`Ex ext`**, the specification extractor, runs it on the final log and applies
the certificate's extraction map (`KCert.ext`). It rebuilds each Fiat–Shamir query exactly
(state ‖ message from `π`) and looks the whole query up (BLUEPRINT A4).

`LengthRule` (BLUEPRINT §2.2, A8/R0) is recorded for the extractor program; the compiler theorem
does not need it: a log entry is classified by the program, never by its length.
-/

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof  -- INT-1: WP-2's DSL also has a `Proof`; here it is `RecursionFast.Proof`
open scoped NNReal
open Multiproof.TruncatedMerkle

/-- Byte strings. -/
abbrev Bytes : Type := List UInt8

/-- The bytes of a query. -/
def qb (q : ByteArray) : Bytes := q.data.toList

/-- The query of a byte string. -/
def toQ (b : Bytes) : ByteArray := ⟨b.toArray⟩

@[simp] theorem qb_toQ (b : Bytes) : qb (toQ b) = b := by simp [qb, toQ]

@[simp] theorem size_toQ (b : Bytes) : (toQ b).size = b.length := by
  simp [toQ, ByteArray.size]

theorem size_eq_length_qb (q : ByteArray) : q.size = (qb q).length := by
  cases q; simp only [qb, ByteArray.size, Array.length_toList]

theorem toQ_qb (q : ByteArray) : toQ (qb q) = q := by
  cases q; simp only [qb, toQ, Array.toArray_toList]

theorem toQ_injective : Function.Injective toQ := fun a b h => by
  rw [← qb_toQ a, h, qb_toQ]

/-- The digest of the first 32 bytes of a byte string (zero-padded). -/
def dg (b : Bytes) : Digest := Vector.ofFn fun i => b.getD i 0

/-- The 32-byte window of a query at offset `k`. -/
def win (q : ByteArray) (k : ℕ) : Digest := dg ((qb q).drop k)

/-- The queried edge is projected. The unused sibling is supplied as bytes;
packed openings supply its canonical projected representation. -/
def pathQuery (d sibling : Digest) (b : Nat) : ByteArray :=
  if b = 0 then toQ ((trimDigest d).toList ++ sibling.toList)
  else toQ (sibling.toList ++ (trimDigest d).toList)

@[simp] theorem pathQuery_size (d s : Digest) (b : Nat) :
    (pathQuery d s b).size = 64 := by
  by_cases h : b = 0 <;> simp [pathQuery, h]

/-- `n` digests from consecutive 32-byte blocks. -/
def digestsOf (b : Bytes) (n : ℕ) : List Digest := (List.range n).map fun i => dg (b.drop (32 * i))

/-- A row of `w` words from consecutive 8-byte blocks. -/
def rowOf (dec : Bytes → K) (w : ℕ) (b : Bytes) : List K :=
  (List.range w).map fun i => dec ((b.drop (8 * i)).take 8)

@[simp] theorem length_rowOf (dec : Bytes → K) (w : ℕ) (b : Bytes) : (rowOf dec w b).length = w := by
  simp [rowOf]

/-- A row of `wd` words from a leaf that carries only the row's last `min oc wd` words (consecutive
8-byte blocks of `b`): the words before them read as zero. -/
def padRowOf (dec : Bytes → K) (wd oc : ℕ) (b : Bytes) : List K :=
  List.replicate (wd - min oc wd) 0 ++ rowOf dec (min oc wd) b

@[simp] theorem length_padRowOf (dec : Bytes → K) (wd oc : ℕ) (b : Bytes) :
    (padRowOf dec wd oc b).length = wd := by
  simp only [padRowOf, List.length_append, List.length_replicate, length_rowOf]
  omega

/-- A leaf that carries the whole row is the row. -/
theorem padRowOf_full (dec : Bytes → K) {wd oc : ℕ} (h : wd ≤ oc) (b : Bytes) :
    padRowOf dec wd oc b = rowOf dec wd b := by
  rw [padRowOf, Nat.min_eq_right h, Nat.sub_self, List.replicate_zero, List.nil_append]

/-- A commitment as the compiled verifier holds it: height, width, cap level, cap nodes. -/
structure CapI where
  /-- `2^ht` rows. -/
  ht : ℕ
  /-- `wd` words per row. -/
  wd : ℕ
  /-- The cap is level `lv`: `2^lv` nodes. -/
  lv : ℕ
  /-- The cap nodes. -/
  cap : List Digest

/-- **A scheme**: the data the compiler needs besides the program. -/
structure Scheme where
  /-- The statements of the interactive proof. -/
  Stmt : Type
  /-- The interactive program of each statement. -/
  P : Stmt → VerifierProgram Bool
  /-- The statement's bytes in the seed query. -/
  enc : Stmt → Bytes
  enc_inj : Function.Injective enc
  /-- The proof's header and body. -/
  hdr : Proof → Option (Stmt × Bytes)
  /-- The executable check of the contract statement against the header. -/
  ok : Digest → Stmt → Bool
  /-- The cap level of a commitment of `2^height` rows of `width` words. -/
  capOf : ℕ → ℕ → ℕ
  /-- The first query. -/
  q0 : Bytes
  q0_short : q0.length < 32
  /-- 24 bytes as a scalar. -/
  decE : Bytes → E
  /-- 8 bytes as a word. -/
  decK : Bytes → K
  /-- The challenge of an answer. -/
  chal : Digest → E
  /-- Uniform answers give uniform challenges: every challenge has `2^64` answers. -/
  chal_sum : ∀ f : E → ℝ≥0, ∑ a : Digest, f (chal a) = 2 ^ 64 * ∑ c : E, f c
  /-- The occupied words of a commitment of `2^height` rows of `width` words: a leaf carries only
  the row's last `min (occ height width) width` words, and the verifier reads the others as zero
  (the prover leaves them empty). By default every leaf carries its whole row. -/
  occ : ℕ → ℕ → ℕ := fun _ w => w
  /-- **The width of the `n`-th read** of a run (lvm2 E2F: S2GF reads 24-B `E` scalars, 16-B `E2` scalars and
  8-B nonces): a static function of the read's index, which the history determines (`nReads`). The read
  takes `rw n` bytes of the body and decodes them with `decE` (`eOfBytes` zero-pads: 8 B is a `K` word in lane
  0, 16 B two words in lanes 0–1). By default every read takes 24 bytes. -/
  rw : ℕ → ℕ := fun _ => 24
  /-- Every read takes at least one byte (an empty message reads openings only). -/
  rw_pos : ∀ n, 0 < rw n := by intro _; decide
  /-- H3: **the read widths of a statement's run** (`rw` at every statement by default). The compiled verifier, the
  replay and the extractor run the program of the statement `x` at `S.atS x`, the scheme whose widths are `rwX x`'s
  (`rw` when `none`, the default); a scheme that keeps the default runs every statement at `rw` (`atS_eq`). -/
  rwX : Stmt → Option (ℕ → ℕ) := fun _ => none

/-- The number of reads of a history: the index of the next read. -/
def nReads (h : List Ev) : ℕ := h.countP fun e => match e with | .read _ => true | _ => false

@[simp] theorem nReads_nil : nReads [] = 0 := rfl

theorem nReads_append (h l : List Ev) : nReads (h ++ l) = nReads h + nReads l := List.countP_append ..

@[simp] theorem nReads_read (h : List Ev) (x : E) : nReads (h ++ [.read x]) = nReads h + 1 := by
  rw [nReads_append]; rfl

@[simp] theorem nReads_sample (h : List Ev) (c : E) : nReads (h ++ [.sample c]) = nReads h := by
  rw [nReads_append]; rfl

@[simp] theorem nReads_commit (h : List Ev) (ht w : ℕ) (W : Word) :
    nReads (h ++ [.commit ht w W]) = nReads h := by
  rw [nReads_append]; rfl

@[simp] theorem nReads_query (h : List Ev) (rows : List (List K)) :
    nReads (h ++ [.query rows]) = nReads h := by
  rw [nReads_append]; rfl

namespace Scheme

variable (S : Scheme)

/-- H3: the widths of the statement `x`'s run: `rwX x`'s (at least one byte), or `rw`. -/
def rwAt (x : S.Stmt) : ℕ → ℕ :=
  match S.rwX x with
  | none => S.rw
  | some r => fun n => max 1 (r n)

theorem rwAt_pos (x : S.Stmt) (n : ℕ) : 0 < S.rwAt x n := by
  unfold rwAt
  cases S.rwX x with
  | none => exact S.rw_pos n
  | some r => exact Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- H3: **the scheme a statement's run uses**: `S` with the statement's read widths. -/
def atS (x : S.Stmt) : Scheme := { S with rw := S.rwAt x, rw_pos := S.rwAt_pos x }

@[simp] theorem atS_P (x : S.Stmt) : (S.atS x).P = S.P := rfl

/-- A scheme whose statements keep the default widths runs every statement at itself (definitionally). -/
theorem atS_eq (h : S.rwX = fun _ => none) (x : S.Stmt) : S.atS x = S := by
  cases S with
  | mk Stmt P enc enc_inj hdr ok capOf q0 q0_short decE decK chal chal_sum occ rw rw_pos rwX =>
    simp only at h; subst h; rfl

/-- The widths of a statement with positive widths `r`. -/
theorem atS_rw_of (x : S.Stmt) {r : ℕ → ℕ} (h : S.rwX x = some r) (hp : ∀ n, 0 < r n) : (S.atS x).rw = r := by
  funext n; show S.rwAt x n = r n
  unfold rwAt; rw [h]; exact Nat.max_eq_right (hp n)

/-- **Every read takes 24 bytes** (the schemes before lvm2 E2F, `rw`'s default). -/
def Uniform : Prop := ∀ n, S.rw n = 24

/-- The cap bytes of a commitment shape. -/
def capBytes (ht w : ℕ) : ℕ := 32 * 2 ^ S.capOf ht w

/-- The commitment record of a cap read from `b`. -/
def capI (ht w : ℕ) (b : Bytes) : CapI :=
  ⟨ht, w, S.capOf ht w, digestsOf (b.take (S.capBytes ht w)) (2 ^ S.capOf ht w)⟩

/-! ## The compiled verifier -/

/-- Climb `n` levels from the digest `d` at position `q`, one sibling (32 bytes of the body) per
level: the node query is `d ‖ s` when the position's bit is `0`, else `s ‖ d`. Returns the top
digest and the rest of the body; `none` if the body runs out. -/
def climb : ℕ → Digest → ℕ → Bytes → OProg (Option (Digest × Bytes))
  | 0, d, _, body => .ret (some (d, body))
  | n + 1, d, q, body =>
    if body.length < 32 then .ret none else
    .query (pathQuery d (dg body) (q % 2))
      fun d' => climb n d' (q / 2) (body.drop 32)

/-- The bytes a leaf of `ci` carries: its row's occupied words. -/
def lb (ci : CapI) : ℕ := 8 * min (S.occ ci.ht ci.wd) ci.wd

/-- The row of `ci` a leaf's bytes give: zero words, then the occupied words. -/
def padRow (ci : CapI) (b : Bytes) : List K := padRowOf S.decK ci.wd (S.occ ci.ht ci.wd) b

@[simp] theorem length_padRow (ci : CapI) (b : Bytes) : (S.padRow ci b).length = ci.wd :=
  length_padRowOf _ _ _ _

/-- A commitment whose leaves carry their whole rows reads them as before. -/
theorem padRow_of_full (ci : CapI) (b : Bytes) (h : S.occ ci.ht ci.wd = ci.wd) :
    S.padRow ci b = rowOf S.decK ci.wd b :=
  padRowOf_full _ (le_of_eq h.symm) _

theorem lb_of_full (ci : CapI) (h : S.occ ci.ht ci.wd = ci.wd) : S.lb ci = 8 * ci.wd := by
  rw [lb, h, Nat.min_self]

/-- Open one position of a commitment: the leaf (`lb ci` bytes of the body: the row's occupied
words) as a leaf query, then the climb to the cap level, compared with the cap node above the
position; the row is the leaf read by `padRow`. -/
def openOne (ci : CapI) (p : ℕ) (body : Bytes) : OProg (Option (List K × Bytes)) :=
  if body.length < S.lb ci then .ret none else
  .query (toQ (body.take (S.lb ci))) fun d₀ =>
    (climb (ci.ht - ci.lv) d₀ (p % 2 ^ ci.ht) (body.drop (S.lb ci))).bind fun
      | some (top, rest) =>
        .ret (if ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top then
          some (S.padRow ci (body.take (S.lb ci)), rest) else none)
      | none => .ret none

/-- Open positions in order. -/
def openAll (ci : CapI) : List ℕ → Bytes → OProg (Option (List (List K) × Bytes))
  | [], body => .ret (some ([], body))
  | p :: ps, body => (S.openOne ci p body).bind fun
      | some (r, rest) => (openAll ci ps rest).bind fun
          | some (rs, rest') => .ret (some (r :: rs, rest'))
          | none => .ret none
      | none => .ret none

/-- **The compiled run** of a program from state `st`, buffer `buf`, commitments `caps` on the
proof body `body`. -/
def run : VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → OProg Bool
  | .ret b, _, _, _, body => .ret (b && body.isEmpty)
  | .fail, _, _, _, _ => .ret false
  | .grind _ _, _, _, _, _ => .ret false
  | .read k, st, buf, caps, body =>
    if body.length < 24 then .ret false else
    run (k (S.decE (body.take 24))) st (buf ++ body.take 24) caps (body.drop 24)
  | .sample k, st, buf, caps, body =>
    if 32 + buf.length ≤ queryCap then
      .query (toQ (st.toList ++ buf)) fun a => run (k (S.chal a)) a [] caps body
    else .ret false
  | .commit ht w k, st, buf, caps, body =>
    if body.length < S.capBytes ht w then .ret false else
    run k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w))
  | .query i ps k, st, buf, caps, body =>
    match caps[i]? with
    | none => .ret false
    | some ci => (S.openAll ci ps body).bind fun
      | some (rows, rest) => run (k rows) st buf caps rest
      | none => .ret false

/-- **The compiled run with read widths**: as `run`, the `n`-th read (`n` counts the reads so far) taking
`rw n` bytes. `V` runs it from `n = 0`; at a `Uniform` scheme it is `run` (`runW_eq_run`). -/
def runW : ℕ → VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → OProg Bool
  | _, .ret b, _, _, _, body => .ret (b && body.isEmpty)
  | _, .fail, _, _, _, _ => .ret false
  | _, .grind _ _, _, _, _, _ => .ret false
  | n, .read k, st, buf, caps, body =>
    if body.length < S.rw n then .ret false else
    runW (n + 1) (k (S.decE (body.take (S.rw n)))) st (buf ++ body.take (S.rw n)) caps (body.drop (S.rw n))
  | n, .sample k, st, buf, caps, body =>
    if 32 + buf.length ≤ queryCap then
      .query (toQ (st.toList ++ buf)) fun a => runW n (k (S.chal a)) a [] caps body
    else .ret false
  | n, .commit ht w k, st, buf, caps, body =>
    if body.length < S.capBytes ht w then .ret false else
    runW n k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w))
  | n, .query i ps k, st, buf, caps, body =>
    match caps[i]? with
    | none => .ret false
    | some ci => (S.openAll ci ps body).bind fun
      | some (rows, rest) => runW n (k rows) st buf caps rest
      | none => .ret false

/-- The seed query of a statement after the answer `a₀` to `q₀`. -/
def seedQ (a₀ : Digest) (x : S.Stmt) : ByteArray := toQ (a₀.toList ++ S.enc x)

/-- The header checks before any query: the statement check and the seed's size. -/
def preOk (c : Digest) (x : S.Stmt) : Bool := S.ok c x && decide (32 + (S.enc x).length ≤ queryCap)

/-- **The compiled verifier** (`compile P`). -/
def V (c : Digest) (π : Proof) : OProg Bool :=
  match S.hdr π with
  | none => .ret false
  | some (x, body) =>
    if S.preOk c x then
      .query (toQ S.q0) fun a₀ => .query (S.seedQ a₀ x) fun st => (S.atS x).runW 0 (S.P x) st [] [] body
    else .ret false

/-! ## The first-preimage reading of a committed word -/

/-- The first entry of the log whose answer is `v`. -/
def findA (L : Log) (v : Digest) : Option (ByteArray × Digest) := L.find? fun e => e.2 = v

/-- Search the projected labels of internal nodes and rows. -/
def findProjected (L : Log) (v : Digest) : Option (ByteArray × Digest) :=
  L.find? fun e => decide (logicalAnswer e = v)

def child (q : ByteArray) (b : Nat) : Digest :=
  trimDigest (if b = 0 then win q 0 else win q 32)

def descendInner (L : Log) : Nat → Digest → Nat → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findProjected L v).bind fun e =>
    if e.1.size = 64 then descendInner L n (child e.1 (q / 2 ^ n % 2)) q else none

def descend (L : Log) : Nat → Digest → Nat → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findA L v).bind fun e =>
    if e.1.size = 64 then descendInner L n (child e.1 (q / 2 ^ n % 2)) q else none

/-- The leaf bytes the log holds under a commitment at a position (`none`: an erasure). -/
def leafBytes (L : Log) (ci : CapI) (p : ℕ) : Option Bytes :=
  (ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]?).bind fun v =>
    (descend L (ci.ht - ci.lv) v (p % 2 ^ ci.ht)).bind fun d =>
      (if ci.ht - ci.lv = 0 then findA L d else findProjected L d).map fun e => qb e.1

/-- **The word a log holds under a commitment**: the first-preimage reading of the leaf, read by
`padRow`; an erasure reads as the row of the empty byte string. Every row has `wd` words. -/
def wordOf (L : Log) (ci : CapI) : Word := fun p => S.padRow ci ((leafBytes L ci p).getD [])

theorem wellShaped_wordOf (L : Log) (ci : CapI) : WellShaped ci.wd (S.wordOf L ci) :=
  fun _ => S.length_padRow _ _

/-! ### H3: a statement's scheme `S.atS x` runs every part but the reads as `S` -/

section AtS
variable (x : S.Stmt)
@[simp] theorem atS_chal : (S.atS x).chal = S.chal := rfl
@[simp] theorem atS_decE : (S.atS x).decE = S.decE := rfl
@[simp] theorem atS_decK : (S.atS x).decK = S.decK := rfl
@[simp] theorem atS_capOf : (S.atS x).capOf = S.capOf := rfl
@[simp] theorem atS_occ : (S.atS x).occ = S.occ := rfl
@[simp] theorem atS_capBytes : (S.atS x).capBytes = S.capBytes := rfl
@[simp] theorem atS_capI : (S.atS x).capI = S.capI := rfl
@[simp] theorem atS_lb : (S.atS x).lb = S.lb := rfl
@[simp] theorem atS_padRow : (S.atS x).padRow = S.padRow := rfl
@[simp] theorem atS_openOne : (S.atS x).openOne = S.openOne := rfl
@[simp] theorem atS_openAll : (S.atS x).openAll = S.openAll := by
  funext ci ps
  induction ps with
  | nil => rfl
  | cons p ps ih => funext body; simp only [openAll, ih, atS_openOne]
@[simp] theorem atS_wordOf : (S.atS x).wordOf = S.wordOf := rfl
end AtS

/-! ## The run on a log, as an interactive history -/

/-- **The compiled run on the log `L`, with the history it follows** (words by `wordOf L`):
`some (b, h)` when every query is answered by `L`; `b` is the verdict of `runW` (`runLog_runW`). -/
def trun (L : Log) : VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → List Ev →
    Option (Bool × List Ev)
  | .ret b, _, _, _, body, h => some (b && body.isEmpty, h)
  | .fail, _, _, _, _, h => some (false, h)
  | .grind _ _, _, _, _, _, h => some (false, h)
  | .read k, st, buf, caps, body, h =>
    if body.length < S.rw (nReads h) then some (false, h) else
    trun L (k (S.decE (body.take (S.rw (nReads h))))) st (buf ++ body.take (S.rw (nReads h))) caps
      (body.drop (S.rw (nReads h))) (h ++ [.read (S.decE (body.take (S.rw (nReads h))))])
  | .sample k, st, buf, caps, body, h =>
    if 32 + buf.length ≤ queryCap then
      (L.find? fun e => e.1 = toQ (st.toList ++ buf)).bind fun e =>
        trun L (k (S.chal e.2)) e.2 [] caps body (h ++ [.sample (S.chal e.2)])
    else some (false, h)
  | .commit ht w k, st, buf, caps, body, h =>
    if body.length < S.capBytes ht w then some (false, h) else
    trun L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (S.wordOf L (S.capI ht w body))])
  | .query i ps k, st, buf, caps, body, h =>
    match caps[i]? with
    | none => some (false, h)
    | some ci => ((S.openAll ci ps body).runLog L).bind fun
      | some (rows, rest) => trun L (k rows) st buf caps rest (h ++ [.query rows])
      | none => some (false, h)

/-- **The specification extractor**: replay the compiled verifier on the final log and apply the
extraction map `ext` to the history of an accepting replay. -/
def Ex {Wit' : Type} (ext : Digest → S.Stmt → List Ev → Wit') (c : Digest) (π : Proof) (L : Log) :
    Option Wit' :=
  match S.hdr π with
  | none => none
  | some (x, body) =>
    if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).bind fun r => if r.1 then some (ext c x r.2) else none
    else none

/-! ## The length rule (BLUEPRINT §2.2; for the extractor program, not used by the theorem) -/

/-- **The length rule** on a set `fs` of Fiat–Shamir query lengths, given the leaf lengths `leaf`:
no Fiat–Shamir query has a node's or a leaf's length, and no leaf has a node's length. -/
def LengthRule (fs leaf : List ℕ) : Prop := (∀ n ∈ fs, n ≠ 64 ∧ n ∉ leaf) ∧ 64 ∉ leaf

end Scheme

/-! ## The oracle-program facts the compiler uses -/

namespace OProgFacts

variable {α β : Type}

/-- `runLog` of a bind. -/
theorem runLog_bind (L : Log) (p : OProg α) (f : α → OProg β) :
    (p.bind f).runLog L = (p.runLog L).bind fun a => (f a).runLog L := by
  induction p with
  | ret a => simp [OProg.bind, OProg.runLog]
  | query q k ih =>
    simp only [OProg.bind, OProg.runLog]
    cases L.find? (fun e => decide (e.1 = q)) with
    | none => rfl
    | some e => simpa using ih e.2

end OProgFacts

namespace Scheme

variable (S : Scheme)

/-- **The compiled run is the replay's verdict** (the read index is the history's, `nReads`). -/
theorem runLog_runW (L : Log) : ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes)
    (caps : List CapI) (body : Bytes) (h : List Ev),
    (S.runW (nReads h) p st buf caps body).runLog L = (S.trun L p st buf caps body h).map Prod.fst := by
  intro p
  induction p with
  | ret b => intros; simp [runW, trun, OProg.runLog]
  | fail => intros; simp [runW, trun, OProg.runLog]
  | grind _ _ _ => intros; simp [runW, trun, OProg.runLog]
  | read k ih =>
    intro st buf caps body h
    simp only [runW, trun]
    split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_read h]; exact ih _ _ _ _ _ _
  | sample k ih =>
    intro st buf caps body h
    simp only [runW, trun]
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rfl
      | some e => rw [← nReads_sample h (S.chal e.2)]; exact ih _ _ _ _ _ _
    · simp [OProg.runLog]
  | commit ht w k ih =>
    intro st buf caps body h
    simp only [runW, trun]
    split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_commit h ht w (S.wordOf L (S.capI ht w body))]; exact ih _ _ _ _ _
  | query i ps k ih =>
    intro st buf caps body h
    simp only [runW, trun]
    cases caps[i]? with
    | none => simp [OProg.runLog]
    | some ci =>
      simp only
      rw [OProgFacts.runLog_bind]
      cases (S.openAll ci ps body).runLog L with
      | none => rfl
      | some r =>
        rcases r with _ | ⟨rows, rest⟩
        · simp [OProg.runLog]
        · rw [← nReads_query h rows]; exact ih rows _ _ _ _ _

/-- **At a `Uniform` scheme the run with read widths is `run`.** -/
theorem runW_eq_run (hU : S.Uniform) : ∀ (p : VerifierProgram Bool) (n : ℕ) (st : Digest) (buf : Bytes)
    (caps : List CapI) (body : Bytes), S.runW n p st buf caps body = S.run p st buf caps body := by
  intro p
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro n st buf caps body
    simp only [runW, run, hU n]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _ _
  | sample k ih =>
    intro n st buf caps body
    simp only [runW, run]
    split_ifs
    · congr 1; funext a; exact ih _ _ _ _ _ _
    · rfl
  | commit ht w k ih =>
    intro n st buf caps body
    simp only [runW, run]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _
  | query i ps k ih =>
    intro n st buf caps body
    simp only [runW, run]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only
      congr 1; funext o
      rcases o with _ | ⟨rows, rest⟩
      · rfl
      · exact ih rows _ _ _ _ _

/-- **The compiled run is the replay's verdict** at a `Uniform` scheme. -/
theorem runLog_run (hU : S.Uniform) (L : Log) (p : VerifierProgram Bool) (st : Digest) (buf : Bytes)
    (caps : List CapI) (body : Bytes) (h : List Ev) :
    (S.run p st buf caps body).runLog L = (S.trun L p st buf caps body h).map Prod.fst := by
  rw [← S.runW_eq_run hU p (nReads h)]; exact S.runLog_runW L p st buf caps body h

/-- The compiled verifier on a log, by the replay. -/
theorem runLog_V (L : Log) (c : Digest) (π : Proof) :
    (S.V c π).runLog L = match S.hdr π with
      | none => some false
      | some (x, body) =>
        if S.preOk c x then
          (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
          (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
          ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).map Prod.fst
        else some false := by
  unfold V
  rcases S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ => exact (S.atS x).runLog_runW L _ _ _ _ _ []
    · rfl

end Scheme

end Lvm.FS

end ScopeLvmCompile
