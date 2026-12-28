-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/GrandProduct.lean` (formal rev 40f877dc) as `LvmGrandProduct` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.GrandProduct

  The batched grand-product argument as a typed component: from the roots of several product
  trees to one evaluation claim per tree at one shared point, layer by layer, at the slot
  `Typed.gkrSlot`. Definition and completeness. Candidate for ArkLib.
-/
import LvmSumcheckRound
import PackedBundle0059
import Mathlib.Algebra.Polynomial.BigOperators
import LvmCpAmbientStacking

-- ===== merged from `LvmCpPartialSum` (GOLF module merge: `LvmCpPartialSum.lean` is now a stub importing `LvmGrandProduct`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/PartialSum.lean` (formal rev 40f877dc) as `LvmCpPartialSum` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.PartialSum

  The eq-weighted sum of a function over the cube with its first coordinates fixed: the running
  claim of a sumcheck that binds the lowest variable first. Candidate for CompPoly.
-/

/-!
# Running sums over the cube

For a function `g` on `m` coordinates, a point `r`, and the first `j` coordinates fixed to `c`,
`partialSum g r j c` is `Σ_{x ∈ {0,1}^(m - j)} eq(r_{≥ j}, x) · g(c, x)`: the extension, at the
remaining coordinates of `r`, of the table of `g` on the cube of the remaining coordinates
(`restrictTable`). It is the claim a sumcheck on `Σ_x eq(r, x) g(x)` carries after `j` rounds
when the rounds bind the lowest variable first:

* `partialSum_zero`: with nothing fixed it is the extension of the table of `g` at `r`;
* `partialSum_split`: fixing one more coordinate splits it into the two values at `0` and at `1`,
  weighted by `1 - r_j` and `r_j`;
* `partialSum_self`: with everything fixed it is `g c`.

Over an arbitrary commutative ring. Candidate for CompPoly, beside `CompPoly.Multilinear.Basic`.
Nothing here transcribes a source.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R]

end
end LeanVM.Protocol
end
-- ===== end of `LvmCpPartialSum` =====

-- ===== merged from `LvmCpProductTree` (GOLF module merge: `LvmCpProductTree.lean` is now a stub importing `LvmGrandProduct`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/ProductTree.lean` (formal rev 40f877dc) as `LvmCpProductTree` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.ProductTree

  The product tree over a hypercube table: each layer multiplies adjacent entries of the layer
  below it, and the root is the product of the leaves. The layer identities a grand-product
  argument reduces along. Candidate for CompPoly.
-/

/-!
# Product trees

The product tree of a table `t` of `2 ^ μ` leaves has, one level up, the table `contract t` of
`2 ^ (μ - 1)` entries, entry `x` being `t[2x] * t[2x + 1]`, and so on up to the root, the product
of every leaf. `layerTable t m` is the level on `m` variables, for every `m ≤ μ`: `t` itself at
`m = μ`, the root at `m = 0`. Over an arbitrary commutative ring. Candidate for CompPoly, beside
`CompPoly.Multilinear.Basic`. Nothing here transcribes a source.

Contracting `ρ` levels at once, node `x` is the product of its `2 ^ ρ` descendants
`childIndex ρ c x = c + 2 ^ ρ · x` (`contractPow_getElem`), whose Boolean points are
`childPoint ρ c (boolVec x) = (bits of c, bits of x)`: the descendants occupy the low
coordinates. The layer identity a grand-product argument runs sumcheck on,
`Ṽ_i(r) = Σ_x eq(r, x) ∏_c Ṽ_{i - ρ}(c, x)`, is `evalMle_contractPow`.

## Wrong readings excluded

* The descendants of a node are at the low bits of the index, so the point of a descendant is
  `(bits of c, x)` and not `(x, bits of c)`; a `childPoint` with the bits high evaluates a
  different node.
* `layerTable t m` for `m > μ` is a table of ones, so that the definition is total; every
  identity about it takes `m ≤ μ`.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R]

end
end LeanVM.Protocol
end
-- ===== end of `LvmCpProductTree` =====

/-! lvm (WP-2): the ArkLib-typed components and their typed completeness (`lambdaStep`,
`lambdaComplete`, `sendChildren`, `childrenComplete`, `interpPrefix`, `interpPrefixComplete`,
`interpolate`, `interpolateComplete`, `layerStep`, `layerStepComplete`, `layerSteps`,
`layerStepsComplete`, `odd`, `oddComplete`, `gkr`, `gkrComplete`), built on `ToArkLib.Typed.*`
outside lvm's imports, are cut. Kept: the statements and relations, the layer's sumcheck family
and its honesty, the combiner's, descendants' and combination challenges' next statements and
checks, and the facts the typed completeness proofs composed (`lambdaNext_mem_rel`,
`combineCheck_children`, `interpDone_mem`, `layerRel_subset_relOut`, `relIn_iff_layerRel_zero`),
made public here. The round polynomial `roundPolyRaw` is restated on Mathlib's `Polynomial`
(leanVM: CompPoly's `CPolynomial`, outside lvm's imports), so `roundPoly` is noncomputable. The
verifier lvm runs is `LvmVCore`'s `gkrStep`/`gkrLayers`. -/

/-!
# The grand product by GKR

`nside` product trees of `2 ^ μ` leaves each. The leaves are tables computed from the public data
and the oracles' contents (`leaves`); nobody sends them. The input statement is the public data
and one claimed root per tree, and the input relation (`Gkr.relIn`) says each root is the product
of its tree's leaves. The output statement is the public data, a point `ζ` of `μ` coordinates and
one value per tree, and the output relation (`Gkr.relOut`) says each value is the multilinear
extension of its tree's leaves at `ζ`. In between, the statement at layer `m` (`LayerStmt`) is a
point of `m` coordinates and one value per tree, the extension of the tree's level on `m`
variables (`layerRel`). A step (`layerStep`) goes `ρ` levels down, from layer `m` to `m + ρ`, at
the slot `Typed.stepSlot F nside ρ m`:

* the combiner (`lambdaStep`, one challenge, batching by powers, `Typed.batch`): the verifier
  draws `λ`, and the claims become one, `Σ_s value_s · λ^s` (`powerBatch`), the sum of the layer
  identity `Σ_s Ṽ_s(r) · λ^s = Σ_x eq(r, x) Σ_s λ^s ∏_c Ṽ'_s(c, x)` over the level `ρ` below;
* the normalized sumcheck on that identity (`m` rounds of `SumcheckRound.round` on
  `SumcheckRound.normalizedWeights`): the message is the cofactor of `eq(r, ·)` (`roundPoly`), a
  sum of products of `2 ^ ρ` affine factors, so of degree `2 ^ ρ`, sent as its `2 ^ ρ + 1`
  coefficients;
* the descendants (`sendChildren`, one message): the prover sends, per tree, the `2 ^ ρ` values of
  the level below at the descendants of the sumcheck's point `c`, and the verifier checks that
  their combined products are the sumcheck's final claim (`combineCheck`);
* the combination challenges (`interpolate`, `ρ` challenges `u`, one round each, lowest first):
  the new point is `(u, c)` and each tree's new value is the extension of its descendants'
  values at `u`.

`gkr` reads the roots as the statement at layer `0`, takes one binary step first when `μ` is odd
(`Gkr.odd`) and steps of radix four after (`Gkr.layerSteps`), each step opening with its
combiner; its slot is `Typed.gkrSlot F nside μ`, so that a protocol's slot that appends it takes
it, and its errors are `Typed.gkrErrors`, which its knowledge soundness is stated at.
`gkrComplete` is its completeness, composed from its parts' through `Typed.Complete.append` on the
layer identities of `LeanVM.Protocol.ToCompPoly.ProductTree`.

*Riders* are further tables computed from the public data and the oracles, each on at most `μ`
variables. The input relation asks each to be zero; the output relation asks each extension to
vanish at the low coordinates of `ζ` (`lowPoint`). They are for a protocol that reuses `ζ` as a
zerocheck point; no definition reads them. A rider on no variable is one value: it states a
condition on the public data and the oracles, carried unchanged from the input relation to the
output relation, which no challenge can make true. The oracles pass through untouched, and there
is no witness.

Written from the mathematics of the product-tree argument. The deployed verifier draws each
layer's combiner at the start of the layer, as here (`verify_gkr_grand_products`,
`crates/verifier/src/bus.rs:20-48` at leanVM `40f877dc`).

## Relation to ArkLib pull request 818

ArkLib's pull request 818 formalizes GKR for layered circuits of addition and multiplication
gates: a sumcheck over the `2k` variables of the two children's indices against the wiring
predicates, and Thaler's line restriction. It is another protocol, whose shapes correspond:
`LayerStmt` and `layerRel` to its `GKRStatement` and `Materialized.layerRel`, `layerStep` and
`layerSteps` to its `gkrLayer` and `gkrReduction` (with `Typed.Def.append` for
`seqCompose`), `sendChildren` with `interpolate` to its `Combine` (interpolation for the line).
This module goes when ArkLib carries a product-tree GKR with round-by-round knowledge soundness.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval
open scoped Polynomial

section

namespace Gkr

variable {F : Type} [Field F]
  {X : Type} {ι : Type} {O : ι → Type}

/-! ## Statements and relations -/

/-- The statement at a layer: the public data, the point, and one claimed value per tree. -/
abbrev LayerStmt (X F : Type) (nside m : ℕ) : Type := X × (Vector F m × (Fin nside → F))

variable (nside μ : ℕ) (leaves : X → (∀ i, O i) → Fin nside → CMlPolynomialEval F μ)
  (riders : X → (∀ i, O i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval F τ))

/-- Every rider table is zero. -/
def RidersZero (x : X) (o : ∀ i, O i) : Prop :=
  ∀ r ∈ riders x o, ∀ i : Fin (2 ^ (r.1 : ℕ)), r.2[i] = 0

section Layer

variable (ρ m : ℕ)

variable [DecidableEq F]

end Layer

end Gkr

end
end LeanVM.Protocol
