-- new for lvm (WP-9b): the verifier program's table phase for the lvm instance on `E` (the program
-- objects `lbusTableSpec` is stated at): the tables, the layout, the bus result (`busFinalV`, the
-- `E` transcription of the executable `LvmDecideM3Real.busFinalR`, list for list), the global column
-- numbering, and the fixed-column check (`tableCheckVB`, the program's version of `tableCheckR`).
import PackedBundle0063Part2
import LvmBus
import LvmGrandProductSecurity
import LvmCpAmbientStacking
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import LvmSumcheckRound
import Mathlib.LinearAlgebra.Lagrange
import PackedBundle0095Part1

import PackedBundle0059
import Mathlib.Algebra.BigOperators.Fin
import LvmFrontBusSpec
import PackedBundle0048Part1
import PackedBundle0059Part1
import PackedBundle0102

-- (GOLF2: 34 declarations that `certified` does not use moved verbatim to `LvmM3MidOff`, outside its import closure.)

-- ===== merged from `LvmBusSecurity` (GOLF module merge: `LvmBusSecurity.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/BusSecurity.lean` (formal rev 40f877dc) as `LvmBusSecurity` for lvm (WP-2).
/-
  LeanVM.Protocol.BusSecurity

  Round-by-round knowledge soundness of the bus phase at the slot's error: the fingerprint
  challenges at `4·2^{μ_bus}/|E|`, the grand-product argument at its own errors, the roots and
  the boundary values at none.
-/

/-! lvm (WP-2): cut, as ArkLib's typed front: `challengeSecurity`, `rootsSecurity`,
`valuesSecurity`, `busSecurity` (`Typed.Security` halves). Kept, and made public where the source
had them private: what they are built from, the challenge count `card_afterChallenge_le` (with
`challenge_error_eq`, its fraction `4·2^{μ_bus}/|E|`), and the reflections `roots_reflect`,
`values_reflect` of the two checked messages. The bus phase's doom (`LvmFrontBusPhase`) uses these
directly. -/

/-!
# Knowledge soundness of the bus phase

`busSecurity I h` is the security half of `busPhase I h` at the slot's errors `busErrors I`, from
`Seam.commit` to `Seam.bus`. The stack is the oracle and every witness is trivial, so it is
round-by-round soundness: a stack outside `M3Holds` reaches `Seam.bus` only through a bad
challenge. It is composed from the four steps' halves, at the same intermediate relations as
`busComplete`, so every challenge keeps the error the slot assigns it:

* **The challenges `(α, β)`** (`challengeSecurity`), at `4·2^{μ_bus}/|E|` (Theorem 5.1 and
  Proposition `prop:pad`, `doc/leanvm/body/08-end-to-end-protocol.tex` at leanVM `3a37fb6e1`).
  The state after them is `afterChallenge`: the push and pull products agree at `(α, β)`, the
  count product is nonzero, every constraint vanishes, and the public lines and the Keccak
  predicate hold. It asks the products to agree, not the multisets, since a collision of the
  products could be charged to no later challenge. A stack outside `M3Holds` whose executed count
  cells are nonzero and that meets the clauses no challenge touches is unbalanced: its executed
  rows' two multisets differ. Each side's product is then its executed tuples' product times its
  padding leaves, the fingerprints of nonzero tuples whatever the padding rows hold, so the two
  sides of at most `2^{μ_bus}` leaves collide at no more than `4·2^{μ_bus}·|E|⁴` of the `|E|⁵`
  challenges (`card_paddedSideProduct_collision_le`). A zero executed count cell makes the count
  product zero at every challenge (`countsNonzero_of_prod`).
* **The roots** (`rootsSecurity`), at no error: a root that passes the check `R_c ≠ 0` and is
  the product of its leaves makes the count product nonzero, and one root for push and pull makes
  their products agree. This is where the check is load-bearing: a zero count is otherwise
  balanced on the bus (§6.2, `06-bus-interactions.tex:78`; the deployed verifier's check is
  `crates/verifier/src/bus.rs:117-119`).
* **The grand-product argument** (`gkrSecurity`), at `Typed.gkrErrors` from the unit `1/|E|`. Its riders
  carry the constraints and the public lines with the Keccak predicate, so its state function
  carries the zerocheck: a constraint that does not vanish on the cube has a nonzero extension
  restricted to the coordinates of `ζ` drawn so far, which a coordinate makes zero at one value at
  most, inside the argument's own bound.
* **The boundary values** (`valuesSecurity`), at no error: the claims of `Seam.bus` force the
  values sent to be the boundary columns' extensions, and then the forms sum to the totals
  exactly when the leaf claims hold (`sum_forms_eq_total_iff`); the zerocheck clause gives the
  riders' vanishing.

Every part takes no real number and no `Fintype` instance as an argument, and the compositions
are inlined, so the security computes, its extractor included. The count of bad challenges is a
number the compiled security holds, so `|E|` is written `2^192` there (`card_E`): `Nat.card E` does
not compute.

Written from the specification and the protocol's relations; nothing is transcribed.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal

section

namespace Bus

variable {I : M3Instance}

end Bus

end
end LeanVM.Protocol
end
-- ===== end of `LvmBusSecurity` =====

-- ===== merged from `LvmCpIndividualDegree` (GOLF module merge: `LvmCpIndividualDegree.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/IndividualDegree.lean` (formal rev 40f877dc) as `LvmCpIndividualDegree` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.IndividualDegree

  Functions of a point that are polynomials of bounded degree in each coordinate separately, and
  the operations that keep the bounds. Candidate for CompPoly.
-/

/-!
# Degree in each coordinate

`DegreeLEAt f k e`: fixing every coordinate of the point but coordinate `k`, `f` is a polynomial
of degree at most `e` in coordinate `k`. `IndividualDegreeLE f d`: that, at the bound `d`, for every
coordinate. It is what a sumcheck needs of its summand: the round polynomial, a sum of such
restrictions, then has degree at most `d`.

The bound in one coordinate is computed by the usual rules: constants have degree `0` (`const`), a
coordinate has degree `1` in itself (`coord_self`) and `0` in the others (`coord_ne`), so does any
function that ignores the coordinate (`of_set_eq`), the extension of a table has degree `1`
(`evalMle`), the bound adds under products (`mul`, `pow`, `prod`) and takes the larger of two
under sums and differences (`add`, `sub`, `sum`), and a polynomial of total degree `d` applied to
functions of degree at most `1` has degree at most `d` (`mvPolynomial_eval`), also with its
coefficients mapped into the ring (`mvPolynomial_eval₂`; lvm cuts leanVM's `cmvPolynomial_eval₂`
for CompPoly's `CMvPolynomial`, outside lvm's imports: use `mvPolynomial_eval₂` on Mathlib's
`MvPolynomial`). A product of factors in different coordinates, such as an equality polynomial in
some coordinates times a product of others, is bounded coordinate by coordinate; the weight of a
point off the cube, one affine factor per coordinate, has degree `1` in each (`prodWeight`). Over
an arbitrary commutative ring; nothing here transcribes a source.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval Polynomial

section

variable {R : Type*} [CommRing R] {n : ℕ}

namespace DegreeLEAt

variable {f g : Vector R n → R} {k d e : ℕ}

end DegreeLEAt

end
end LeanVM.Protocol
end
-- ===== end of `LvmCpIndividualDegree` =====

-- ===== merged from `LvmFrontBusPhase` (GOLF module merge: `LvmFrontBusPhase.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusPhase.lean` (formal rev 40f877dc) as `LvmFrontBusPhase` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.BusPhase

  The verifier program's bus phase (`verify_bus_balance`) specified on the oracle protocol's
  relations: the fingerprint challenges, the roots, the grand-product walk and the boundary
  values, from the commitment's doom to doom on the bus seam.
-/

/-! lvm (WP-2): the verifier program's `verifyBusBalance` takes the table list as its first argument
(`LvmVCore`: leanISA's `tables` is cut), so `refBusResult`, `BusWit.result`,
`verifyBusBalance_bind_eq`, `BusPost`, `busThenSpec` and `busPhaseSpec` take `tables : List
Verifier.Table` (the source's are at leanISA's `tables`). `ab_card_le`, `roots_keep`,
`values_keep` are proved from the count and reflections the source's typed securities were
built from (`Bus.card_afterChallenge_le`, `Bus.roots_reflect`, `Bus.values_reflect`), the
statements unchanged. -/

/-!
# The bus phase on doom

`verifyBusBalance layout` (`crates/verifier/src/bus.rs:106-213`) is the oracle protocol's `busPhase`
(`LeanVM.Protocol.Bus`) on the wire. This module specifies its parts on the protocol's
relations, in the calculus of verifier programs:

* `alwaysSpec`: a sub-program from a fact that already decides its postcondition (the count root
  `0`, which the later `require` rejects);
* `gkrSpec`: `verify_gkr_grand_products` (`bus.rs:14-51`), from doom on the relation after
  the fingerprint challenges (`Bus.afterChallenge`) to "the count root is `0`, or doom on the
  argument's output relation": the roots' message is the protocol's (`Bus.rootsSecurity`), the
  roots are the layer-`0` statement (`Gkr.relIn_iff_layerRel_zero`), and the walk, each step
  drawing its own combiner, is `gkrLayersSpec`.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

section

variable {εmax : ℝ≥0∞}

/-! ## Several challenges in a row -/

/-- The fingerprint challenges `(α, β)` as the wire draws them: four, then one. -/
def abProg : VerifierProgram (List E × E) :=
  (VerifierProgram.sampleChallenges 4).bind fun as ↦ VerifierProgram.sampleChallenge.bind fun b ↦
      VerifierProgram.ret (as, b)

section Challenges

variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i)) (input : I.Stmt)

variable {εmax : ℝ≥0∞}

end Challenges

section Gkr

variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i))
  (data : Bus.Data I)

variable {εmax : ℝ≥0∞}

end Gkr

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (tables : List Verifier.Table) (layout : Verifier.Layout)

variable {εmax : ℝ≥0∞}

end Phase

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontBusPhase` =====

-- ===== merged from `LvmSumcheck` (GOLF module merge: `LvmSumcheck.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean` (formal rev 40f877dc) as `LvmSumcheck` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.Sumcheck

  The sumcheck of a virtual polynomial (a formula in the values of tables the verifier does not
  evaluate) over a weighted cube, binding the highest variable first, with the tables' values at
  the final point as its last message: the plain variant (unit weights) and the normalized one
  (the weights of an equality polynomial). Definition, perfect completeness, round-by-round
  knowledge soundness, and the decoding of a round message sent without one coefficient.
  Candidate for ArkLib.
-/

/-! lvm (WP-2): the ArkLib-typed components (`rounds`, `final`, `slot`, `weighted`, `plain`,
`normalized`, `transport`) and their typed completeness and security (`roundsComplete`,
`finalComplete`, `weightedComplete`, `finalSecurity`, `roundsSecurity`, `weightedSecurity`,
`finalSecurityInv`, `roundsSecurityInv`), built on `ToArkLib.Typed.*` outside lvm's imports, are
cut. Kept: the virtual polynomial, the claims, the family and its honesty and consistency, the
relations, the final check with its completeness (`final_honest`) and reflection
(`final_reflect`, `final_reflect_inv`), and the wire decoding. Added: `family_sound`, the
soundness fact the cut `roundsSecurity` fed to the round's count. The honest round polynomial is
Mathlib's `Lagrange.interpolate` (leanVM: CompPoly's `CLagrange.interpolate`, outside lvm's
imports), so `roundPoly` is noncomputable. -/

/-!
# The sumcheck of a virtual polynomial

A *virtual polynomial* on `n` variables (`Virtual`) is `m` tables on the cube, read off the
public data, the oracles' contents and the witness, and a formula: the *summand* at a point `z`
is the formula at `z` and at the values of the tables' multilinear extensions there
(`Virtual.summand`). The verifier never evaluates a table; the formula it evaluates itself, so
factors such as an equality polynomial or a padding product belong to the formula. A weight per
coordinate (`CoordWeights`, the weights of the values `0` and `1`) weighs the cube, and the
claim is `Σ_x (∏_k w_k(x_k)) · summand(x) = T` (`relIn`), beside a side condition on the context
that the sumcheck carries unchanged, for a protocol that has more to say of its statement and
oracles than the claim. Two choices of weights:

* *plain* (`plain`, `unitWeights`): unit weights, the claim `Σ_x summand(x) = T`;
* *normalized* (`normalized`, `eqWeights pt`): the weights `(1 - p_k, p_k)` of a point `p` of the
  public data, the claim `Σ_x eq(p, x) · summand(x) = T`. The round message is then the cofactor
  of the equality factor, and the final check has none.

The sumcheck (`weighted`) binds the highest variable first. After `j` rounds the challenges
`c_0, …, c_{j-1}` hold the top `j` coordinates, `c_0` the highest (`point`), and the running
claim (`claim`) is the weighted sum, over the free coordinates only, of the summand at the point
they complete. Each round is `SumcheckRound.round`: the prover sends the `d + 1` coefficients of
the round polynomial, and the verifier checks `w_k(0) · q(0) + w_k(1) · q(1)` against the running
claim, `k` the coordinate the round binds (`domain`), and moves to `q(c)`. The honest round
polynomial (`roundPoly`) interpolates the next claim at `d + 1` distinct nodes (`nodes`, a
parameter: a field of characteristic two has no `0, 1, …, d`). The last message (`final`) is the
tables' values at the final point, the challenges in coordinate order; the verifier checks that
the formula at the point and the values is the running claim, and outputs them through an output
map, by default the point and the values as claims on the tables (`finalOut`, `relOut`).

Completeness (`weightedComplete`) holds when the summand has degree at most `d` in each variable
(`IndividualDegreeLE`): the round polynomial is then a polynomial of degree at most `d`, which
`d + 1` nodes determine. Knowledge soundness (`weightedSecurity`, for either weights) holds under
the same hypotheses, at `d / |F|` on each round's challenge and with the extractor that keeps the
witness, which carries no information: a recorded polynomial that passes the check at a wrong
claim is not the true one, and two polynomials of degree `d` agree at `d` points at most; values
that pass the final check and are the tables' values make the running claim the summand at the
point. Without the final check the last message has no security at any error
(`final_unchecked_no_security`).

*The wire.* A round sent with `d` of its `d + 1` coefficients (the coefficients but coefficient
`k`: `encodeWire`) is decoded by deriving the missing one from the running claim, the
value that makes the round's check hold (`decodeRound`, `decodeWire`); this needs the coefficient's
weight in the check, `Σ_x w(x) · x^k` (`coeffWeight`), to be invertible, which is why a plain round
drops `c_1` (the weight of `c_0` is `1 + 1`, zero in characteristic two) and a normalized round
`c_0`. The decoding is injective (`encodeWire_decodeWire`), and every message that passes the
check is the decoding of its wire (`decodeWire_encodeWire`), so the honest prover's message
survives. `transport`: the round reading its message on the wire and decoding it
(`Typed.Def.decode`) is knowledge sound at the round's errors, with the extractor read on the
decoded message (`Typed.Security.decode`).
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval
open scoped Polynomial

section

namespace Sumcheck

section Def

variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type} {n m : ℕ}

/-! ## Virtual polynomials -/

/-- A virtual polynomial on `n` variables: `m` tables on the cube, read off the public data, the
oracles' contents and the witness, and a formula giving the summand at a point from the public
data, the point and the tables' values there. -/
structure Virtual (F X : Type) {ι : Type} (O : ι → Type) (W : Type) (n m : ℕ) [Field F] where
  /-- The tables. -/
  tables : SumcheckRound.Ctx X O W → Fin m → CMlPolynomialEval F n
  /-- The formula: the summand from the public data, the point and the tables' values. -/
  formula : X → Vector F n → Vector F m → F

namespace Virtual

variable (V : Virtual F X O W n m)

end Virtual

/-- The weights of the values `0` and `1` of each coordinate, from the public data. -/
abbrev CoordWeights (F X : Type) (n : ℕ) : Type := X → Fin n → F × F

variable [DecidableEq F]

end Def

section Complete

variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type} {n m : ℕ}
  (V : Virtual F X O W n m) (wt : CoordWeights F X n)

variable {d : ℕ} (nodes : Fin (d + 1) → F)

variable (side : SumcheckRound.Ctx X O W → Prop)

variable [DecidableEq F]

end Complete

section Security

variable {F : Type} [Field F] [DecidableEq F]
  {X : Type} {ι : Type} {O : ι → Type} {W : Type}
  {n m : ℕ} (V : Virtual F X O W n m) (wt : CoordWeights F X n) {d : ℕ}
  (nodes : Fin (d + 1) → F) (side : SumcheckRound.Ctx X O W → Prop)

variable (inv : SumcheckRound.Ctx X O W → (j : ℕ) → Vector F j → Prop)

end Security

section Wire

variable {F : Type} [Field F] {d : ℕ}

variable {X : Type} {ι : Type} {O : ι → Type}

end Wire

end Sumcheck

end
end LeanVM.Protocol
end
-- ===== end of `LvmSumcheck` =====

-- ===== merged from `LvmTableSumcheck` (GOLF module merge: `LvmTableSumcheck.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/TableSumcheck.lean` (formal rev 40f877dc) as `LvmTableSumcheck` for lvm (WP-2).
/-
  LeanVM.Protocol.TableSumcheck

  The table sumcheck phase: the batching challenge `ξ`, one plain sumcheck over the rows of the
  sumcheck tables, and the values of their columns at the final point. Definition, perfect
  completeness and round-by-round knowledge soundness.
-/

/-! lvm (WP-2): cut, as ArkLib's typed front (`ToArkLib.Typed.*`): `batchStep`, `tableSumcheck`,
`tableSumcheckComplete`, `xiSecurity`, `finalValuesSecurity`, `roundsSecurity`,
`tableSumcheckSecurity` (and the `Spine.Slots` they are typed at). Kept: every definition and
fact they are built from. Added: the counts the cut securities stood for, `card_xi_le` (the
batching challenge, `B + 2`) and `card_round_badChallenge_le` (each round, `3`). Row polynomials are
Mathlib `MvPolynomial`s (see `LvmSpineInstance`). -/

/-!
# The table sumcheck phase

Specification §5.5 (`doc/leanvm/body/05-arithmetization.tex:125-150` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`), over an abstract instance `I`.

The bus phase ends at a point `ζ` and leaves two kinds of claim on the rows of the *sumcheck
tables* (those with a constraint, a flush or a count column): every constraint `C_{t,i}` of table
`t` has extension zero at `ζ_{<τ_t}`, and for each side `s` of the bus the forms `B^s_t` of the
tables sum to the side's total at `ζ` (`Seam.bus`). Each is a sum over one table's rows weighted
by `eq(ζ_{<τ_t}, ·)` of a polynomial of degree at most `d` in the table's columns, and one
sumcheck proves them all:

1. the verifier draws `ξ` and batches the claims by its powers (`batchStep`, `Typed.batch`):
   constraint `i` of table `t` gets `ξ^{o_t + i}`, with the constraints numbered table by table
   (`constraintPos`), and side `s` gets `ξ^{B + s}`, the three powers shared by the tables, so the
   target `Σ_s ξ^{B+s} · total_s` is derived by the verifier and never sent;
2. a plain sumcheck of degree three on `τ_max` variables, highest first, of the virtual polynomial
   `tableSummand`: its tables are the sumcheck tables' columns, each read on `τ_max` variables as
   the same in every slice of the coordinates its table does not have (`table`), and its formula
   is §5.5's `F`, `Σ_t eq(ζ_{<τ_t}, X_{<τ_t}) · ∏_{k ≥ τ_t} X_k · (Σ_i ξ^{o_t+i} C_{t,i} +
   Σ_s ξ^{B+s} B^s_t)` at the tables' values (`formula`), the factor of table `t` the
   multilinear weight of its coordinates (`tableWeights`), `eq` below `τ_t` and the padding
   `X_k` above, so that table `t` joins at round `τ_max − τ_t`;
3. the prover sends one value per column of each sumcheck table, table by table (`columnPos`);
   the verifier checks the formula at the final point against the running claim, and hands on
   the bus phase's column claims followed by one claim per column at the final point's low
   coordinates (`tableOut`).

The sum of the summand over the cube is the batch of the true values, each constraint's extension
at `ζ` and each side's forms summed (`sum_tableSummand`), so it is the target exactly when the bus
seam's two claims hold (`tableSummand_target`). In characteristic two the factor
`(1 − r)(1 − ζ) + rζ` of `eq` is the deployed `1 + ζ + r`.

Perfect completeness (`tableSumcheckComplete`), from `Seam.bus` to `Seam.table`, needs the
degree bound `d ≤ 2`: the slot's rounds are cubic, and the summand has degree `d + 1` in each
variable (`tableSummand_degree`). The bus phase's column claims, the public lines and the Keccak
predicate ride through the sumcheck as its side condition (`side`), and the Keccak predicate holds
along every point (`M3Instance.auxAt_of_aux`), so at the final one.

Round-by-round knowledge soundness (`tableSumcheckSecurity`), between the same seams and under the
same bound, is at the slot's error: `(B + 2)/|E|` on `ξ`, since a false claim among the `B + 3`
batched survives only at a root of a nonzero polynomial of degree at most `B + 2` in `ξ`, the
true values being fixed before it (`trueValues`); `3/|E|` on each round's challenge; nothing on
the final values, which the table seam determines (`finalClaims_holds_iff`). The Keccak predicate
is not checked by any challenge of its own: the table seam asks it at the final point
(`M3Instance.auxAt`), and the rounds carry it as an invariant along the challenges
(`inv`, `M3Instance.auxStage`), the zero test of `Spine/KeccakZero.lean` with the high coordinates
bound first, as the rounds draw them. A round that restores a broken invariant does so at one
challenge at most (`inv_sound`), within the round's own `3/|E|`: a candidate alive after the round
had a true claim and a true invariant before it, or a challenge among the round polynomial's three
agreements with the honest one or the zero test's one root.

Written from the specification; the order of the powers, the shared side powers, the weights and
the order of the final values are checked against `crates/leanvm_core/src/cpu/mod.rs:388-406`,
`crates/verifier/src/lib.rs:231-249` and `crates/verifier/src/bus.rs:211-260` at the pin.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal

noncomputable section

namespace TableSumcheck

variable (I : M3Instance)

/-! ## Positions, table by table -/

/-- A family of sizes over the tables, kept on the sumcheck tables and zero on the others. -/
def onSumcheck (f : Fin I.ntab → ℕ) (j : Fin I.ntab) : ℕ := if I.SumcheckTable j then f j else 0

/-- Summing the kept sizes over every table is summing the sizes over the sumcheck tables. -/
theorem sum_onSumcheck (f : Fin I.ntab → ℕ) :
    ∑ j, onSumcheck I f j = ∑ j : I.SumcheckTables, f j.1 := by
  simp only [onSumcheck]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun j ↦ by simp) f

variable {I} in
/-- A position below a kept size is on a sumcheck table. -/
theorem sumcheckTable_of_lt {f : Fin I.ntab → ℕ} {j : Fin I.ntab} {i : ℕ}
    (hi : i < onSumcheck I f j) : I.SumcheckTable j := by
  by_contra h
  simp [onSumcheck, h] at hi

/-- The items of a family over the sumcheck tables are the items over every table of the kept
sizes. -/
def sigmaOnSumcheck (f : Fin I.ntab → ℕ) :
    (Σ j : I.SumcheckTables, Fin (f j.1)) ≃ Σ j : Fin I.ntab, Fin (onSumcheck I f j) where
  toFun p := ⟨p.1.1, Fin.cast (by simp [onSumcheck, p.1.2]) p.2⟩
  invFun p := ⟨⟨p.1, sumcheckTable_of_lt p.2.isLt⟩,
    Fin.cast (by simp [onSumcheck, sumcheckTable_of_lt p.2.isLt]) p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The position of each item of a family over the sumcheck tables, numbered table by table:
item `i` of table `t` is at `i` plus the sizes of the sumcheck tables before `t`
(`position_val`). -/
def position (f : Fin I.ntab → ℕ) :
    (Σ j : I.SumcheckTables, Fin (f j.1)) ≃ Fin (∑ j : I.SumcheckTables, f j.1) :=
  (sigmaOnSumcheck I f).trans (finSigmaFinEquiv.trans (finCongr (sum_onSumcheck I f)))

/-- The columns of the sumcheck tables, table by table: the order of the final values. -/
abbrev columnPos : (Σ t : I.SumcheckTables, Fin (I.width t.1)) ≃ Fin I.tableColumns :=
  position I I.width

/-! ## The virtual polynomial -/

/-- The public data of the sumcheck: the statement, the bus phase's output, and `ξ`. -/
abbrev Data : Type := (I.Stmt × BusOut I) × E

variable {I} in
/-- A row polynomial at values in `E` of its table's columns. -/
noncomputable def evalRow {j : Fin I.ntab} (P : MvPolynomial (Fin (I.width j)) K)
    (e : Fin (I.width j) → E) : E :=
  MvPolynomial.eval₂ (algebraMap K E) e P

variable {I} in
/-- A form at values in `E` of its table's columns. -/
def formAt {j : Fin I.ntab} (f : I.Form j) (e : Fin (I.width j) → E) : E :=
  (f.map fun p ↦ p.1 * evalRow p.2.1 e).sum

/-! ## The phase -/

/-- The final claim on column `k` of the sumcheck tables: its value at the final point's low
coordinates is value `k`. -/
def finalClaim (r : Vector E I.τmax) (v : Vector E I.tableColumns) (k : Fin I.tableColumns) :
    ColumnClaim I :=
  ⟨⟨((columnPos I).symm k).1.1, ((columnPos I).symm k).2⟩, I.lowPoint r ((columnPos I).symm k).1,
    v[k]⟩

/-- The final claims: one per column of each sumcheck table, table by table. -/
def finalClaims (r : Vector E I.τmax) (v : Vector E I.tableColumns) :
    Vector (ColumnClaim I) I.tableColumns :=
  Vector.ofFn (finalClaim I r v)

/-- The phase's output: the bus phase's column claims carried forward, then the final claims at
the final point in coordinate order. -/
def tableOut (s : SumcheckRound.Stmt (Data I) E I.τmax) (v : Vector E I.tableColumns) :
    I.Stmt × TableOut I :=
  (s.1.1.1, ⟨s.1.1.2.columns ++ finalClaims I s.2.1.reverse v, s.2.1.reverse⟩)

end TableSumcheck

end
end LeanVM.Protocol
end
-- ===== end of `LvmTableSumcheck` =====

-- ===== merged from `LvmFrontTableArk` (GOLF module merge: `LvmFrontTableArk.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/TableArk.lean` (formal rev 40f877dc) as `LvmFrontTableArk` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.TableArk

  The table sumcheck's components, read off as statements about their relations: the batching
  challenge's escape from the bus seam, the rounds' family, and the final values' hand-over to
  the table seam.
-/

/-! lvm (WP-2): `xi_escape` and `finalValues_keep` are proved from the counts and reflections the
source's typed securities `xiSecurity` and `finalValuesSecurity` were built from (`card_xi_le`,
`Sumcheck.final_reflect_inv`), the statements unchanged. -/

/-!
# The table sumcheck's relations

The table sumcheck phase's security on the typed framework (`tableSumcheckSecurity`,
`LeanVM.Protocol.TableSumcheck`) appends three securities, the first and the last of them public
(`xiSecurity`, `finalValuesSecurity`). This module reads them as doom transitions:

* `xi_escape`: the batching challenge `ξ` escapes doom on the bus seam with probability at most
  `L₀ · (B + 2) / |E|`;
* `tableFamily_sound`: the rounds' family (`Sumcheck.familyInv` of `tableSummand`, with the
  invariant `TableSumcheck.inv`: the side condition, the Keccak predicate along the challenges)
  is sound, a challenge restoring a broken invariant at one value at most;
* `finalValues_keep`: values that pass the final check carry doom on the rounds' last stage to doom
  on the table seam at `tableOut`.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

section

variable (I : M3Instance)

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontTableArk` =====

-- ===== merged from `LvmFrontTableTerms` (GOLF module merge: `LvmFrontTableTerms.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/TableTerms.lean` (formal rev 40f877dc) as `LvmFrontTableTerms` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.TableTerms

  The final loop of the verifier program's table sumcheck (`table_sumcheck`'s per-table reads) as
  reads followed by a pure computation, specified on any property the reads keep.
-/

/-! lvm (WP-2): over a table list `tables` (`refTableTerms`, `tableTermsSpec` take it; the
source's are at leanISA's `tables`), with `tableTermsClaims` from `LvmBTableClaims`. -/

/-!
# The table sumcheck's final values

`tableTerms` (`crates/verifier/src/bus.rs:239-257`) reads each table's row evaluations, in table
order, and accumulates the final check's value and the column claims. `refTableTerms` is the same
computation on the evaluations read, a pure function; `tableTermsSpec` says the loop reads them (one
list per table, of the table's width) and returns `refTableTerms` of them, keeping any property of
the history that reads keep.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped ENNReal

section

variable {εmax : ℝ≥0∞}

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontTableTerms` =====

-- ===== merged from `LvmFrontTablePhase` (GOLF module merge: `LvmFrontTablePhase.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/TablePhase.lean` (formal rev 40f877dc) as `LvmFrontTablePhase` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.TablePhase

  The verifier program's table sumcheck specified on the oracle protocol's relations: from the bus
  seam at what the bus phase read to the table seam at the protocol's output, given the algebraic
  identities between the program's computations and the protocol's verdicts.
-/

/-! lvm (WP-2): over a table list `tables` (the source's are at leanISA's `tables`): `nCons`,
`cpsOf`, `fpsOf`, `rowsOf`, `TableFid`, `TableSumcheckPost`, `tableSumcheckSpec`, `tablePhaseSpec`
take it, and the last two the hypothesis `htw : ∀ t ∈ tables, 0 < t.width` (leanISA's
`tables_width_pos`, decided there, is not a fact of an arbitrary list). -/

/-!
# The table sumcheck on doom

`tablePhase layout bus` (`crates/verifier/src/lib.rs:242-266` and `bus.rs:218-259`) is the oracle
protocol's `tableSumcheck` (`LeanVM.Protocol.TableSumcheck`) on the wire: the batching challenge
`ξ`, the plain sumcheck of four coefficients per round (one left out on the wire), the evaluations
of every table's columns, and the final check. Its doom is stated on the protocol's relations at the
protocol's statement `(input, busOut …)` of what the bus phase read (`BusWit`):

* `ξ`: from the bus seam to the sumcheck's input relation, charged `L₀ · (B + 2) / |E|`
  (`xi_escape`);
* the rounds: `wireSumcheckSpec` on the protocol's family, each charged `L₀ · 3 / |E|`;
* the evaluations and the check: the protocol's last message and its check (`finalValues_keep`),
  to the table seam at `tableOut`.

The program computes the target, the final check's value and the claims its own way. The four
identities that make them the protocol's are `TableFid` (the number of rounds is `τ_max`; the
target is the protocol's batched claim; the final check's value is the protocol's formula; every
claim of the protocol's output is among the program's, through a column numbering `colOf`); they
are statements about the instance and the layout only, discharged for leanISA separately.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

section

variable (tables : List Table)

variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (layout : Verifier.Layout)

variable {εmax : ℝ≥0∞}

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontTablePhase` =====

-- ===== merged from `LvmFrontBusTable` (GOLF module merge: `LvmFrontBusTable.lean` is now a stub importing `LvmM3Fid`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusTable.lean` (formal rev 40f877dc) as `LvmFrontBusTable` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.BusTable

  The bus phase followed by the table sumcheck, specified from the commitment's doom to the table
  seam on the wire, and the commitment's doom as the bus phase's.
-/

/-! lvm (WP-2): over a table list `tables` with `htw : ∀ t ∈ tables, 0 < t.width` (see
`LvmFrontTablePhase`). Cut: the section `LeanIsa` (`candsOf`, `candsL`, `candsL_mem`,
`candsOf_ncard`, `exists_pushBlock`, `rows_of_mem_pushBlocks`, `verifierLayout_injective`,
`commitDoom_hdoom`): the commitment's doom at the leanISA instance and layout (`leanIsaInstance`,
`verifierLayout`, `Complete.BusLayout`, `EndToEnd.Candidates`), a leanISA seam; an instantiation
supplies its own `HDoom cands (Seam.commit I) input` at the bus phase's start. -/

/-!
# The bus phase and the table sumcheck

`busTableSpec` composes `busThenSpec` with `tablePhaseSpec` for the program's
`do let bus ← verifyBusBalance computedBytecodeValue layout; tablePhase layout bus`, from the commitment's doom
(`Seam.commit` on the candidates) to the table seam on the wire (`TablePost`). It needs the table phase's
identities (`TableFid`) for every read of the right shape.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open scoped NNReal ENNReal

section

variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (tables : List Table) (layout : Verifier.Layout) {εmax : ℝ≥0∞}

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontBusTable` =====

-- ===== merged from `LvmM3Phase` (GOLF module merge: `LvmM3Phase.lean` is now a stub importing `LvmM3Fid`) =====
section
-- adapted from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusPhase.lean` (WP-2's port
-- `LvmFrontBusPhase`, formal rev 40f877dc): `busTailSpec`/`busThenSpec` for an instance with no boundary
-- block (no framework fingerprint, no boundary value read); and from `.../Front/TablePhase.lean`
-- (`LvmFrontTablePhase`): `TableFid`, `tableSumcheckSpec`, `tablePhaseSpec`, generalised from leanISA's
-- `BusWit` result to any bus result and statement (`TableFidG`, `tableSumcheckSpecG`, `tablePhaseSpecG`);
-- new for lvm (WP-9): `Bus.Conditions` of the lvm instance, `lvmBusTableSpec`.

/-!
# The bus phase of the lvm instance

**Side conditions** (`inst_conditions`): the lvm instance satisfies leanVM's `Bus.Conditions`
when every constrained table reads or seeds (so it has a push flush, of its own height): each
table pushes and pulls the same number of flushes (a read's push and pull, a seed and its
finalize), so the pull side has the push side's leaves, and the count side (one block per read)
has at most that many.

**The phase on the wire** (`lvmBusProg`): leanVM's `verify_bus_balance` without its framework
blocks: the fingerprint challenges `(α, β)` (`abProg`), the grand-product GKR at the push side's
depth `μ_bus` (`verifyGkrGrandProducts`), the count root nonzero. The instance has no boundary
block, so the bus phase reads no boundary value (`busClaims = 0`): the leaf decomposition is pure.
**`lvmBusSpec`**: from the commitment's doom (`Seam.commit`, no candidate satisfies `M3Holds`) to
doom on the bus seam at the protocol's output on what was read (`Bus.busOut`), with leanVM's
errors: `abError L₀ = L₀·4·2^{μ_bus}/|E|` for `(α, β)`, `roundError L₀ 4` per GKR round,
`lambdaError L₀` per combiner.
-/

namespace Lvm.M3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

section Conditions

variable (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ)

end Conditions

/-! ## The bus phase on the wire -/

/-- What the lvm bus phase read: the fingerprint challenges, the GKR point and values. -/
structure LBus where
  /-- The four `α`. -/
  alphas : List E
  /-- `β`. -/
  beta : E
  /-- The grand product's point. -/
  point : List E
  /-- The three trees' values there. -/
  values : List E

/-- **The lvm bus phase**: `(α, β)`, the grand product at depth `μ`, the count root nonzero, then one
prover scalar that must be zero. The instance has no boundary value to read; this scalar stands
where leanVM reads them, so that the grand product's last challenges and the table sumcheck's `ξ`
are separated by a prover move as in leanVM (the lead calculus of `gkrSpec` ends at allowance `0`).
Cost: one `E` scalar. -/
def lvmBusProg (μ : ℕ) : VerifierProgram LBus :=
  abProg.bind fun ab ↦ (verifyGkrGrandProducts μ).bind fun r ↦
    (VerifierProgram.require (r.1 ≠ 0)).bind fun _ ↦ VerifierProgram.readScalar.bind fun z ↦
      (VerifierProgram.require (z = 0)).bind fun _ ↦ VerifierProgram.ret ⟨ab.1, ab.2, r.2.1, r.2.2⟩

section Bus

variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt)

variable {εmax : ℝ≥0∞}

end Bus

section Table

open LeanVM.Protocol.TableSumcheck

variable (tables : List Verifier.Table) (I : M3Instance) (hI : Bus.Conditions I)
  (cands : Word → Set (∀ i, TheOracle I i)) (layout : Verifier.Layout)

variable {εmax : ℝ≥0∞}

end Table

/-! ## The bus phase, then the table sumcheck -/

section Compose

variable (tables : List Verifier.Table) (I : M3Instance) (hI : Bus.Conditions I)
  (cands : Word → Set (∀ i, TheOracle I i)) (input : I.Stmt) (layout : Verifier.Layout)
  {εmax : ℝ≥0∞}

/-- **The lvm bus phase, then the table sumcheck**, on the wire: `busRes` computes the bus result
(forms, totals, claims) from what the bus phase read. -/
def lvmBusTableProg (μ : ℕ) (busRes : LBus → BusResult) : VerifierProgram (List Verifier.ColumnClaim) :=
  (lvmBusProg μ).bind fun b ↦ tablePhaseClaims tables layout (busRes b)

end Compose

section Errors

end Errors

end Lvm.M3
end
-- ===== end of `LvmM3Phase` =====

/-!
# The lvm table phase's program objects

leanVM's `busTableSpec` (`LvmM3Phase.lvmBusTableSpec`) is stated for a list of verifier tables,
a layout and a bus result computed from what the bus phase read. For the lvm instance
`inst L tabs hτ` they are:

* `vTables tabs`: table `j` has opcode `j`, the table's width in columns, and its constraints
  evaluated at the row's values (`CPoly.evalV`); `vLayout tabs`: only the log-heights;
* `busFinalV tabs` (`busResV` on an `LBus`): the leaf decomposition, as the executable
  `busFinalR` computes it (the same lists in the same order, over `E`): each side's blocks in the
  protocol's order (`sideBlocksV`), stacked largest first (`stackBlocksV`), weighted by
  `eq_above` of their placement (`blockWeightV`), bucketed by table (each table's blocks in
  reverse order, as the executable fold prepends them); the totals `v + 1 + Σ_b w_b`;
* `colOfL tabs`: the protocol's column `⟨j, i⟩` is global column `6 + Σ_{j' < j} w_{j'} + i`, the
  number the table phase's claims carry (`globalColumnBases`);
* `tableCheckVB tabs claims`: every claim on a fixed column has its closed form's value
  (`fixedEvalV`, the executable evaluator through `FE.toExt3`).

`AllSc tabs`: every table reads or seeds (every lvm table does: LoopIR pieces, input arrays,
`BITS`), so every table is a sumcheck table and the executable decision's filter is the identity.
-/

namespace Lvm.M3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

/-! ## Polynomials over `E` -/

/-- An `FK` coefficient as an element of `E`. -/
def kE (c : FK) : E := ofK (FK.toBF64 c)

/-- The value of a `CPoly` at a row of `E` values (the executable `CPoly.evalE` over `E`). -/
def CPoly.evalV (v : ℕ → E) (P : CPoly) : E :=
  (P.map fun m ↦ kE m.1 * (m.2.map v).foldl (· * ·) 1).foldl (· + ·) 0

/-! ## Tables and layout -/

/-- Every table reads or seeds: every table is a sumcheck table. -/
def AllSc (tabs : List Tab) : Prop := ∀ t ∈ tabs, t.reads ≠ [] ∨ t.seeds ≠ []

/-- The verifier table of lvm table `t`, numbered `j`. -/
def vTable (j : ℕ) (t : Tab) : Table where
  opcode := j
  columns := List.replicate t.w ""
  flushes := {}
  constraints ev := t.cons.map (CPoly.evalV fun i ↦ ev.getD i 0)
  padding := []

/-- The verifier tables of the lvm tables, in order. -/
def vTables (tabs : List Tab) : List Table := tabs.zipIdx.map fun (t, j) ↦ vTable j t

/-- The verifier layout: the table phase reads only the log-heights. -/
def vLayout (tabs : List Tab) : Layout where
  logMemory := 0
  logBytecode := 0
  bytecode := []
  push := []
  pull := []
  count := []
  placements := []
  stackLog := 0
  tableLogHeights := tabs.map (·.τ)

/-- **The global column numbering**: column `i` of table `j` is the table phase's claim number
(`globalColumnBases`). -/
noncomputable def colOfL (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ) :
    (inst L tabs hτ).ColumnId → ℕ :=
  fun c ↦ (globalColumnBases (vTables tabs)).getD c.1.val 0 + c.2.val

/-! ## The bus result (the executable `busFinalR` over `E`) -/

/-- `w·P` as a form. -/
def cpolyFormV (w : E) (P : CPoly) : Form := ⟨P.map fun m ↦ (m.2, w * kE m.1)⟩

/-- The sum of forms (terms concatenated). -/
def formSumV (fs : List Form) : Form := ⟨fs.flatMap (·.terms)⟩

/-- The leaf form of a message `⟨sep, addr, cnt, val⟩` at unit weight:
`β + Σ_i eq(α, i)·coord_i`. -/
def leafFormV (eqα : List E) (β : E) (k : Key) (cnt : CPoly) : Form :=
  formSumV ([Form.const (β + eqα.getD 0 0 * kE k.sep), cpolyFormV (eqα.getD 1 0) k.addr,
    cpolyFormV (eqα.getD 2 0) cnt] ++ k.val.zipIdx.map fun (P, l) ↦ cpolyFormV (eqα.getD (3 + l) 0) P)

/-- A block of a bus side: its table, its log-height, its form at unit weight. -/
structure VBlock where
  /-- The table. -/
  tab : ℕ
  /-- The log-height. -/
  κ : ℕ
  /-- The form at unit weight. -/
  form : Form

/-- The blocks of the three sides, in the protocol's order (`Bus.sideSources`, `countSources`). -/
def sideBlocksV (tabs : List Tab) (eqα : List E) (β : E) : List (List VBlock) :=
  let ts := tabs.zipIdx
  [ts.flatMap fun (t, j) ↦
      t.reads.map (fun r ↦ ⟨j, t.τ, leafFormV eqα β r.1 [(FK.x, [r.2])]⟩) ++
        t.seeds.map (fun s ↦ ⟨j, t.τ, leafFormV eqα β s.1 (CPoly.const 1)⟩),
   ts.flatMap fun (t, j) ↦
      t.reads.map (fun r ↦ ⟨j, t.τ, leafFormV eqα β r.1 (CPoly.var r.2)⟩) ++
        t.seeds.map (fun s ↦ ⟨j, t.τ, leafFormV eqα β s.1 (CPoly.var s.2)⟩),
   ts.flatMap fun (t, j) ↦ t.counts.map fun c ↦ ⟨j, t.τ, Form.col c.val⟩]

/-- The blocks stacked largest first (stable), with their offsets. -/
def stackBlocksV (bs : List VBlock) : List (VBlock × ℕ) :=
  let sorted := bs.mergeSort fun a b ↦ decide (b.κ ≤ a.κ)
  (sorted.foldl (fun (acc : List (VBlock × ℕ) × ℕ) b ↦ (acc.1 ++ [(b, acc.2)], acc.2 + 2 ^ b.κ))
    ([], 0)).1

/-- Block weight of a block at offset `off`: `eq_above` of its placement. -/
def blockWeightV (ζ : List E) (κ off : ℕ) : E := ({ variableCount := κ, index := off } : Placement).eqAbove ζ

/-- The sides' blocks with their weights at `ζ`. -/
def sidesV (tabs : List Tab) (alphas : List E) (β : E) (ζ : List E) : List (List (VBlock × E)) :=
  (sideBlocksV tabs (eqKernel alphas) β).map fun bs ↦
    (stackBlocksV bs).map fun (b, off) ↦ (b, blockWeightV ζ b.κ off)

/-- Table `j`'s terms on a side: its blocks' weighted terms, the last block first (the executable
fold prepends). -/
def bucketV (s : List (VBlock × E)) (j : ℕ) : List (List ℕ × E) :=
  ((s.filter fun bw ↦ bw.1.tab == j).reverse).flatMap fun bw ↦
    bw.1.form.terms.map fun t ↦ (t.1, bw.2 * t.2)

/-- **The bus leaf decomposition** of the lvm tables over `E`: no framework claim, the GKR point,
each table's three forms, each side's total `v + 1 + Σ_b w_b`. -/
def busFinalV (tabs : List Tab) (alphas : List E) (β : E) (ζ values : List E) : BusResult :=
  let sides := sidesV tabs alphas β ζ
  ⟨[], ζ, (List.range tabs.length).map (fun j ↦ sides.map fun s ↦ (⟨bucketV s j⟩ : Form)),
    (List.range 3).map fun k ↦ values.getD k 0 + 1 + sumE ((sides.getD k []).map (·.2))⟩

/-- The bus result of what the lvm bus phase read. -/
def busResV (tabs : List Tab) (b : LBus) : BusResult := busFinalV tabs b.alphas b.beta b.point b.values

/-! ## The fixed-column check -/

/-- **Every fixed column's closed form is its cells' multilinear extension** (executable, at every
point of the table's height). -/
def FixOk (tabs : List Tab) : Prop :=
  ∀ t ∈ tabs, ∀ f ev, ColSrc.fix f ev ∈ t.cols → ∀ r : List FE, r.length = t.τ →
    ev r = Loop.mle r fun x ↦ FE.ofK (f x)

end Lvm.M3
