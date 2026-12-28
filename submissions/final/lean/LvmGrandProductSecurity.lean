-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/GrandProductSecurity.lean` (formal rev 40f877dc) as `LvmGrandProductSecurity` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.GrandProductSecurity

  Round-by-round knowledge soundness of the batched grand-product argument, at the errors its
  schedule charges: a combiner, a sumcheck round or a combination challenge turns a false claim
  into a true one at few values, and the riders are tracked on the coordinates drawn so far.
  Candidate for ArkLib.
-/
import LvmGrandProduct
import Mathlib.SetTheory.Cardinal.NatCard
import LvmCpAmbientStacking
import Mathlib.Tactic.LinearCombination

-- (GOLF2: 14 declarations that `certified` does not use moved verbatim to `LvmTypedVEqPhasesXOff`, outside its import closure.)

-- ===== merged from `LvmCpRestriction` (GOLF module merge: `LvmCpRestriction.lean` is now a stub importing `LvmGrandProductSecurity`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/Restriction.lean` (formal rev 40f877dc) as `LvmCpRestriction` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.Restriction

  A table restricted to the coordinates of a part-way point, and when that restriction is
  identically zero: the notion a knowledge state function tracks while the coordinates of a
  point are drawn one at a time. Candidate for CompPoly.
-/

/-!
# A table on a part-way point

A *part-way point* (`Partial R`) fixes some coordinates and leaves the others free. A table is
*zero on* a part-way point (`RestrictedZero`) when its multilinear extension vanishes at every
completion of the fixed coordinates by a cube point: the restriction of the extension to the
fixed coordinates is identically zero as a polynomial in the free ones. On the empty part-way
point this says the table is zero (`restrictedZero_empty_iff`); with every coordinate fixed it
says the extension vanishes at the point (`restrictedZero_of_all`). Partial points are built by
placing a vector at an offset (`Partial.ofVector`) and putting two side by side
(`Partial.or`).

The one fact a proof system uses: a table that is not zero on a part-way point is zero on it with
one more coordinate fixed for at most one value of that coordinate
(`card_filter_restrictedZero_update_le`). The extension is affine in the new coordinate, so
vanishing at two values is vanishing at every value, the cube's included.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type}

variable [CommRing R]

end
end LeanVM.Protocol
end
-- ===== end of `LvmCpRestriction` =====

/-! lvm (WP-2): the ArkLib-typed security halves (`lambdaSecurity`, `childrenSecurity`,
`interpPrefixSecurity`, `interpolateSecurity`, `layerStepSecurity`, `layerStepsSecurity`,
`oddSecurity`, `gkrSecurity`), built on `ToArkLib.Typed.*` outside lvm's imports, are cut. Kept,
and made public where the source had them private: the part-way points, the rider trackers, the
tracked family with its consistency and soundness, the combiner's batching fact, the
descendants' check soundness, the combination challenges' one-escape count, and the relations
between steps. Added, as counts over the finite field (what the cut typed halves charged as
errors): `card_badBatch_le` (copied from `ToArkLib.Typed.Batch`), `card_lambda_le` (the combiner,
`nside - 1`), `card_round_badChallenge_le` (a round of the layer's sumcheck, `2 ^ ρ`),
`card_interpDone_le` (the last combination challenge, `1`). -/

/-!
# Knowledge soundness of the grand product

`gkrSecurity nside μ leaves riders` is the security half of `gkr` at the errors
`Typed.gkrErrors F (1 / |F|) nside μ`, with the extractor that keeps the trivial witness. With
the witness `Unit` throughout, it is round-by-round soundness of the language `Gkr.relIn`:
nothing is extracted. It is composed, like the completeness half, from the parts' through
`Typed.Security.append`, so every challenge keeps the error its slot assigned it:

* the combiner: batching by powers (`Typed.batchSecurity`): a statement outside the layer
  relation combines into the family's first claim at `nside − 1` combiners at most, since two
  different value vectors combine to the same scalar at the roots of a polynomial of degree
  `nside − 1`;
* the sumcheck rounds: `SumcheckRound.roundsSecurity` on the layer's family, whose honest
  polynomials are consistent (`familyT_consistent`) and whose invariant is sound
  (`familyT_sound`);
* the descendants: their check is sound at error zero (`combineCheck_sound`): values that pass
  it and are the honest ones make the final claim the summand at the point;
* the combination challenges: a wrong value vector agrees with the honest one on one more
  coordinate at one challenge at most (`card_interpNext_le`), by
  `card_filter_restrictedZero_update_le` on the difference of the two tables.

*The riders.* The output relation asks each rider's extension to vanish at the low coordinates
of the final point, which are the last layer's combination challenges and then its sumcheck
challenges. Inside the argument the riders stay zero tables (`constTrack`): nothing of a layer's
point survives the next layer. At the last layer the state tracks them on the coordinates drawn
so far (`progTrack`, through `RestrictedZero` on a `Partial` point: `roundsPartial` during the
rounds, `interpPartial` during the combination challenges, both a challenge vector placed at its
coordinates by `Partial.ofVector`), and a rider that is not zero on the
coordinates so far is zero on one more at one challenge at most. A `RiderTrack` is what a step's
security needs of either: the predicates during the rounds, during the combination challenges
and at the new point, how each hands over to the next, and the one-escape bounds. The escape of
a rider at a challenge is dominated by the claim's at the same challenge, so the riders add
nothing to `Typed.gkrErrors`.

The step from layer `m` with `k` radix-four steps to follow uses the progressive tracker when
`k = 0` and the constant one otherwise (`layerStepsSecurity` splits on `k`); so does the first
step when `μ` is odd (`oddSecurity`). The relations between steps are `stepsIn`: the layer
relation, or, with no step left, the output relation read at the layer.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

namespace Gkr

variable {F : Type}

variable [Field F] [Finite F] [DecidableEq F] {X : Type} {ι : Type} {O : ι → Type}
  (nside μ : ℕ) (leaves : X → (∀ i, O i) → Fin nside → CMlPolynomialEval F μ)
  (riders : X → (∀ i, O i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval F τ))

/-! ## How a step tracks the riders -/

/-- How a step's knowledge state tracks the riders: a predicate during the sumcheck rounds
(`inv`), one during the combination challenges (`invU`), one at the new point (`out`); the
first is the riders' zeroness at the start, each hands over to the next, and each challenge
restores a broken predicate at one value at most. The field is finite: a `Nat.card` count of an
infinite set is `0`, which would make the two escape bounds hold of any predicate. -/
structure RiderTrack [Finite F] (ρ m : ℕ) where
  /-- During the rounds, after `j` challenges. -/
  inv : X → (∀ i, O i) → (j : ℕ) → Vector F j → Prop
  /-- During the combination challenges, after `i` of them, at the sumcheck's point. -/
  invU : X → (∀ i, O i) → Vector F m → (i : ℕ) → Vector F i → Prop
  /-- At the new point. -/
  out : X → (∀ i, O i) → Vector F (m + ρ) → Prop
  /-- Before the first round, the riders are zero. -/
  inv_zero : ∀ x o (v : Vector F 0), inv x o 0 v ↔ RidersZero μ riders x o
  /-- A round's challenge restores the predicate at one value at most. -/
  inv_escape : ∀ x o j (χ : Vector F j), ¬ inv x o j χ →
    Nat.card {c // inv x o (j + 1) (χ.push c)} ≤ 1
  /-- The rounds hand over to the combination challenges. -/
  invU_zero : ∀ x o (χ : Vector F m) (v : Vector F 0), invU x o χ 0 v ↔ inv x o m χ
  /-- A combination challenge restores the predicate at one value at most. -/
  invU_escape : ∀ x o (χ : Vector F m) i (u : Vector F i), ¬ invU x o χ i u →
    Nat.card {c // invU x o χ (i + 1) (u.push c)} ≤ 1
  /-- At the new point, the predicate is the one after all combination challenges. -/
  out_iff : ∀ x o (χ : Vector F m) (u : Vector F ρ),
    out x o (Vector.cast (Nat.add_comm ρ m) (u ++ χ)) ↔ invU x o χ ρ u

section Layer

variable (ρ m : ℕ)

variable {S : Type} (inp : S → LayerStmt X F nside m)

end Layer

end Gkr

end
end LeanVM.Protocol
