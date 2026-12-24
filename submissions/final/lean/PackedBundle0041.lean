import LvmMlBasic
import LvmKeccakRmfeLit

section ScopeLvmInnerProduct
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/InnerProduct.lean` (formal rev 40f877dc) as `LvmInnerProduct` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.InnerProduct

  The inner-product interface on a hypercube table: a query is a weight on the cube, the answer
  is the weighted sum of the table. Candidate for ArkLib.
-/




/-!
# The inner-product oracle

A table `t : CMlPolynomialEval R n` holds `2 ^ n` values, and `evalMle t r` is its multilinear
extension at a point `r`. An interface built on `Weight.pair` answers a *weight*: a table `W` over a ring `S` into
which `R` maps, given with an evaluator of `W`'s own extension that the party asking can run (a
weight given by its cube values alone would cost the asker `2 ^ n` to extend). The answer is the
inner product `⟨W, t⟩ = Σ_x W(x)·φ(t(x))`. A table is a vector, on which ArkLib registers the
position-query interface, so a consumer wraps its tables in a type of its own and declares the
instance there (`LeanVM.Protocol.Field` does, on `Column`).

An evaluation `t̃(p)` is the answer to the equality kernel at `p` (`Weight.pair_eqWeight`), so
the interface subsumes the evaluation interface; a weight that is no equality kernel is what a
sum against the table, such as a batch of claims, asks for.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

/-- A weight on the cube: its values, and an evaluator of its multilinear extension, with the
proof that the two agree. -/
structure Weight (S : Type*) [CommRing S] (n : ℕ) where
  /-- The values on the cube. -/
  onCube : CMlPolynomialEval S n
  /-- The extension, as the asker evaluates it. -/
  mle : Vector S n → S
  /-- The evaluator computes the extension of the cube values. -/
  mle_eq : ∀ r, mle r = evalMle onCube r

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The inner product `Σ_x W(x)·φ(t(x))` of a weight over `S` with a table over `R`. -/
def Weight.pair {n : ℕ} (φ : R →+* S) (W : Weight S n) (t : CMlPolynomialEval R n) : S :=
  ∑ i : Fin (2 ^ n), W.onCube[i] * φ t[i]

/-- The equality kernel at `p` as a weight: its values are the Lagrange basis at `p`, its
extension the product of the coordinatewise factors. -/
def eqWeight {n : ℕ} (p : Vector S n) : Weight S n where
  onCube := lagrangeBasis p
  mle := fun r ↦ ∏ k : Fin n, (p[k] * r[k] + (1 - p[k]) * (1 - r[k]))
  mle_eq := fun r ↦ by rw [← eqTilde_eq_prod, eqTilde, eval_mle_eq_eval]

/-- Pairing the equality kernel at `p` with a table evaluates the table's extension at `p`. -/
theorem Weight.pair_eqWeight {n : ℕ} (φ : R →+* S) (p : Vector S n)
    (t : CMlPolynomialEval R n) : (eqWeight p).pair φ t = eval₂Mle t φ p := by
  unfold Weight.pair eqWeight eval₂Mle
  rw [eval_mle_eq_eval, CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct]
  simp only [dotProduct, CMlPolynomialEval.map, Fin.getElem_fin, Vector.getElem_map,
    Vector.get_eq_getElem]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end
end LeanVM.Protocol

end ScopeLvmInnerProduct

section ScopeLvmProtoField
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Field.lean` (formal rev 40f877dc) as `LvmProtoField` for lvm (WP-2).




-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmM3MidOff`, outside its import closure.)

/-!
# Fields for the proof system

leanVM's columns take values in `K` and its challenges in `E`, the cubic extension of `K`. This
module keeps, of leanVM's `LeanVM.Protocol.Field`:

* `Column n`, the value table of a `K`-multilinear on `n` variables;
* the equivalences `finEquivK : Fin (2^64) ≃ K` and `limbsEquiv : Vector K 3 ≃ E`;
* `card_E`: `Fintype.card E = 2^192`, the one cardinality fact every error bound rewrites with;
* `answer_eqWeight`: pairing the equality kernel with a column evaluates its extension.

lvm cut (WP-2): leanVM's VCVio `SampleableType` samplers and ArkLib's `OracleInterface` instance
on `Column`. Uniform sampling is stated directly as sums over `Fintype E` (`card_E`), and the
inner-product oracle is `Weight.pair` (`LvmInnerProduct`).
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly

section

/-! ## Columns -/

/-- A column of height `2^n`: the values of a `K`-multilinear on the cube, low bit first. A
structure rather than an abbreviation so that its oracle interface below does not overlap
ArkLib's position-query interface on `Vector`. -/
structure Column (n : ℕ) where
  /-- The value table, CompPoly's hypercube representation. -/
  values : CMlPolynomialEval K n

/-! ## Sampling -/

/-- `|E| = 2^192`: the size of the challenge space in every error bound. -/
theorem card_E : Fintype.card E = 2 ^ 192 := BF64.card_ext3

/-! ## The inner-product oracle -/

end
end LeanVM.Protocol

end ScopeLvmProtoField
