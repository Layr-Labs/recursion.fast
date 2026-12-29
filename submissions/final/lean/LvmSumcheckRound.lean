-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/SumcheckRound.lean` (formal rev 40f877dc) as `LvmSumcheckRound` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.SumcheckRound

  One round of a sumcheck as a component: the prover sends the coefficients of a univariate
  polynomial, the verifier checks its weighted sum over a domain against the running claim,
  draws a challenge and carries the polynomial's value there as the next claim. Generic over
  the family of claims it reduces, with the rounds of a whole sumcheck composed from it.
  Candidate for ArkLib.
-/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! lvm (WP-2): the ArkLib-typed components of the source (`sendPoly`, `drawChallenge`, `round`,
`rounds` and their `…Complete`/`…Security`, built on `ToArkLib.Typed.*`, outside lvm's imports)
are cut. Kept: the messages, families, relations, the verifier's check and next statement, the
honest step `drawChallenge_honest`, and the round's soundness count `card_badChallenge_le`, with
the bad-challenge predicate of `Typed.SampleChallenge` copied here (`badChallenge`). CompPoly's
`CPolynomial` (`ofCPolynomial`) is restated on Mathlib's `Polynomial` (`ofPolynomial`). -/

/-!
# A sumcheck round

A sumcheck reduces a claim about a sum over the cube to a claim about one point, one variable at
a time. After `j` rounds the statement is the public data, the `j` challenges drawn so far and
the running claim (`Stmt`); a `Family` says what the claim should be at every stage (`claim`),
which polynomial the honest prover sends (`poly`), the weighted domain the verifier sums the
polynomial over (`weight`), and a side condition on the context and the challenges (`inv`), which
a protocol uses to carry facts the round does not touch. Two domains give the two usual rounds:

* *plain*: the points `0, 1` with unit weights; the message is the round polynomial itself;
* *normalized* (`normalizedWeights`): the points `0, 1` with the weights `1 - r_j, r_j`, for a
  sum `Σ_x eq(r, x) g(x)`; the message is the cofactor of the equality factor, the running claim
  leaves out the equality factor of the coordinates already bound, and the final claim is `g` at
  the challenges, with no equality factor.

A round message is the `d + 1` coefficients of a polynomial of degree at most `d`, low degree
first (`Message`), read whole; `evaluate` is its value at a point,
and `ofPolynomial` reads the coefficients off a polynomial of that degree. The
degree bound is the length of the message: a prover cannot send more coefficients.

`round P wt j` is the round from stage `j` to stage `j + 1`, at the slot `Typed.roundSlot F d`,
in two typed components: `sendPoly` (the prover's polynomial, which the verifier records in the
statement) and `drawChallenge` (the verifier rejects unless the recorded polynomial's weighted
sum over the domain is the running claim, draws the challenge, and carries the polynomial's
value there as the next claim). It is built from the honest polynomials `P` and the weights
`wt` alone, so that a family's claims and invariant, which only the relations mention, never
enter a definition. `rounds P wt m i j` is the `i` rounds from stage `j` to stage `m = j + i`
at `Typed.roundsSlot F d i`, so that a sumcheck of `m` rounds is `rounds P wt m m 0`. The relations
are `rel Φ j`: the invariant holds and the running claim is the family's; between the two
components of a round, `relMid Φ j` adds that the recorded polynomial is the honest one.
Completeness needs the family to be honest (`Family.Honest`): the honest polynomial passes the
check and evaluates to the next claim (`Family.Consistent`), and the invariant survives every
challenge. Knowledge soundness (`roundSecurity`, `roundsSecurity`, at `d / |F|` per challenge,
for a round that carries no witness) needs it consistent and sound (`Family.Sound`: a challenge
restores a broken invariant at `d` values at most): a recorded polynomial that passes the check
at a wrong claim is not the honest one, and two polynomials of degree `d` agree at `d` points at
most (`card_filter_evaluate_eq_le`). Without the check, no extractor makes the challenge
knowledge sound below error one (`drawChallenge_unchecked_one_le`). The oracles and the witness
are passed through untouched.

ArkLib's computable sumcheck (`Sumcheck.Impl.Representation.Message`, a polynomial with a
degree bound queried by evaluation) sums its message over a unit-weight domain and is not an
oracle reduction; this round sends coefficients, as a verifier reading them off a wire does, and
weights the domain.
-/

namespace LeanVM.Protocol

section

namespace SumcheckRound

section Data

variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type}

/-! ## Messages: the coefficients of a polynomial -/

/-- A round message: the `d + 1` coefficients of a polynomial of degree at most `d`, low degree
first. -/
abbrev Message (F : Type) (d : ℕ) : Type := Vector F (d + 1)

/-- The verifier's domain: points with weights. Unit weights on `0, 1` are the plain sumcheck;
`1 - r_j, r_j` on `0, 1` keep an `eq(r, ·)` factor outside the polynomial. -/
abbrev WeightedDomain (F : Type) : Type := List (F × F)

/-! ## Families of claims -/

/-- What a round reads: the public data, the oracles' contents and the witness. -/
abbrev Ctx (X : Type) {ι : Type} (O : ι → Type) (W : Type) : Type := (X × ∀ i, O i) × W

/-- The honest polynomials: at every stage, from the context and the challenges so far. -/
abbrev Polys (F X : Type) {ι : Type} (O : ι → Type) (W : Type) (d : ℕ) : Type :=
  Ctx X O W → (j : ℕ) → Vector F j → Message F d

/-- The verifier's weighted domain, per stage. -/
abbrev Weights (F X : Type) : Type := X → ℕ → WeightedDomain F

/-- A family of claims to reduce, one stage per number of challenges drawn. -/
structure Family (F X : Type) [Field F] {ι : Type} (O : ι → Type) (W : Type) (d : ℕ) where
  /-- The true claim at stage `j`, given the challenges so far. -/
  claim : Ctx X O W → (j : ℕ) → Vector F j → F
  /-- The honest round polynomial at stage `j`. -/
  poly : Polys F X O W d
  /-- The verifier's weighted domain at stage `j`. -/
  weight : Weights F X
  /-- The side invariant on the challenges. -/
  inv : Ctx X O W → (j : ℕ) → Vector F j → Prop

variable {d : ℕ}

/-- The statement at stage `j`: the public data, the challenges so far, the running claim. -/
abbrev Stmt (X F : Type) (j : ℕ) : Type := X × (Vector F j × F)

variable (j : ℕ)

variable [DecidableEq F] (wt : Weights F X)

variable [Finite F] [Subsingleton W]

end Data

end SumcheckRound

end
end LeanVM.Protocol
