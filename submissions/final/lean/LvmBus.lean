-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Bus.lean` (formal rev 40f877dc) as `LvmBus` for lvm (WP-2).
/-
  LeanVM.Protocol.Bus

  The bus phase: the fingerprint challenges, the roots of the three product trees, the
  grand-product argument down to their leaves, and the boundary columns' values, after which the
  leaf claims are owed by the tables' forms. Definition and perfect completeness.
-/
import PackedBundle0095Part1

import LvmGrandProduct
import PackedBundle0059
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import PackedBundle0041
import LvmCpAmbientStacking
import Mathlib.Basic.ENNReal.Inv
import LvmSpineInstance

-- (GOLF2: 16 declarations that `certified` does not use moved verbatim to `LvmM3MidOff`, outside its import closure.)

-- ===== merged from `LvmGrandProductPoly` (GOLF module merge: `LvmGrandProductPoly.lean` is now a stub importing `LvmBus`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/GrandProductPoly.lean` (formal rev 40f877dc) as `LvmGrandProductPoly` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.GrandProductPoly

  The grand-product polynomial of a multiset of tuples: it determines the multiset, and two
  different multisets give equal values at few points of a finite field. Candidate for ArkLib.
-/

/-!
# Grand products of multilinear fingerprints

A tuple is a table on `n` variables, and its fingerprint is the symbolic multilinear extension
`fingerprintPoly` (`LeanVM.Protocol.ToCompPoly.Fingerprint`). The grand product of a multiset
`M` of tuples is `grandProductPoly M = Π_{t ∈ M} (X − fingerprint(t))`, a polynomial in the `n`
fingerprint variables and one more, `X`, indexed by `none`.

* Over an integral domain the polynomial determines the multiset, multiplicities included
  (`grandProductPoly_injective`): read as a polynomial in `X` over the fingerprint variables, it
  is monic and its roots are the fingerprints, and fingerprints determine their tuples. No bound
  relates the characteristic to the multiset's size.
* Each factor has total degree at most `max 1 n`, so two different multisets of at most `cap`
  tuples differ by a nonzero polynomial of degree at most `max 1 n · cap`, which vanishes at no
  more than `max 1 n · cap · |F|ⁿ` of the `|F|ⁿ⁺¹` points over a finite field `F`
  (`card_grandProduct_collision_le`, by the counting Schwartz-Zippel). The multisets are
  fixed before the point.

lvm (WP-2): ArkLib's counting Schwartz-Zippel (`ArkLib.Data.MvPolynomial.SchwartzZippelCounting`,
outside lvm's imports) is restated here from Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`
(`card_zeros_mul_card_le_fin`, `card_zeros_le_of_totalDegree_le_fin`,
`card_zeros_le_of_totalDegree_le`, in `LeanVM.Protocol`, same statements as ArkLib's
`MvPolynomial.card_zeros_le_of_totalDegree_le{,_fin}`).

The fingerprint is derived from leanth PR 16, revision
`23929f8c922cd4461ab22dbfaa6520f3ad23a3b2`, as attributed in `ToCompPoly/Fingerprint.lean`; the
product argument is new and uses Mathlib's `Polynomial.roots_multiset_prod_X_sub_C`. Requested
upstream as [ArkLib #901](https://github.com/Verified-zkEVM/ArkLib/issues/901).
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

section ZeroCount

open Finset

end ZeroCount

variable {R : Type*} [CommRing R] {n : ℕ}

section Domain

variable [IsDomain R]

end Domain

section FiniteField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

end FiniteField

end
end LeanVM.Protocol
end
-- ===== end of `LvmGrandProductPoly` =====

-- ===== merged from `LvmFingerprint` (GOLF module merge: `LvmFingerprint.lean` is now a stub importing `LvmBus`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Fingerprint.lean` (formal rev 40f877dc) as `LvmFingerprint` for lvm (WP-2).
/-
  LeanVM.Protocol.Fingerprint

  The fingerprint of a bus tuple and the product of one side of the bus at the challenges
  `(α, β)`, with the two facts the bus rests on: the product polynomial determines the multiset
  of tuples (Lemma 5.2), and unequal multisets of at most `N` tuples give equal products at no
  more than a `4·N / |E|` fraction of the challenges (Theorem 5.1).
-/

/-! lvm (WP-2): `sideProduct_collision`, a VCVio probability `Pr{let ab ← $ᵗ …}[…]` in the
source, is restated as the fraction of challenges over the finite set `(Fin 4 → E) × E` (the
probability of a uniform draw, which is what VCVio's `prEvent_uniformSample_le_div_iff` unfolds
it to); the bound is unchanged. -/

/-!
# Fingerprints and the products of the bus

Specification §5.2 (`doc/leanvm/body/05-arithmetization.tex:22-59` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). A bus tuple is sixteen elements of `K`. The verifier
draws `α ∈ E⁴` and maps a tuple `t` to `π_α(t) = Σ_{i<16} eq(α, i)·t_i` (`fingerprint`), where
`eq(α, i)` is the equality kernel at `α` and the four bits of `i`, low bit first: the tuple read
as a table on four variables and evaluated at `α`. The bit order is the one §5.2 now states
(`:24-26`), the specification's convention for an integer's bits (Annex D,
`d-novel-basis.tex:6`; §8, `08-end-to-end-protocol.tex:9`), and that of the deployed weights (the
prover's `crates/leanvm_core/src/leaf.rs:81-90`, the verifier's `eq_kernel`,
`crates/verifier/src/multilinear.rs:7-19`, at `crates/verifier/src/bus.rs:114`). It then draws
`β ∈ E`, and a side of the bus with the multiset `P` of tuples has the product
`Π_{t ∈ P} (β − π_α(t))` (`sideProduct`).

Over the five formal variables `A_0, …, A_3, X` the product is the polynomial
`Π_P = grandProductPoly P` of `LeanVM.Protocol.ToArkLib.GrandProductPoly`, with coefficients in
`K`; `sideProduct` is its value at `(α, β)` (`sideProduct_eq_eval₂`).

* Lemma 5.2 (`sideProduct_poly_eq_iff`): `Π_P = Π_Q` exactly when `P = Q`, multiplicities
  included. The specification leaves its proof `TODO`; it is unique factorization, carried out
  on the roots of `Π_P` as a polynomial in `X`.
* Theorem 5.1 (`card_sideProduct_collision_le`, `sideProduct_collision`): for `P ≠ Q` of at most
  `N` tuples each, at most `4·N·|E|⁴` of the `|E|⁵` challenges give equal products, so a uniform
  challenge does with probability at most `4·N / |E|`. The `4` is the total degree of a factor
  `β − π_α(t)` in `(α, β)`: `π_α` is multilinear in the four coordinates of `α`, and `β` is a
  separate term of degree one. The bound is nearly attained: a tuple whose fingerprint is
  `α_0 α_1 α_2 α_3` and the zero tuple collide at more than `3·|E|⁴` challenges. The multisets
  are fixed before the challenge is drawn.
* Proposition `prop:pad` (`card_paddedSideProduct_collision_le`): a side whose padding rows add
  leaves `π_α(u)` (`padProduct`) for tuples `u` that are not zero collides with another at no
  more than the same `4·N·|E|⁴` challenges when its tuples `P ≠ Q`, `N` now counting the padding
  leaves too: a padded product is a nonzero polynomial in `α` times `Π_P`, so it still determines
  `P` (`paddedProductPoly_eq`). The padding tuples may be anything else, chosen by the prover.

Written from the specification; the bit order of the weights was then checked against the
deployed verifier.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped ENNReal

section

end
end LeanVM.Protocol
end
-- ===== end of `LvmFingerprint` =====

-- ===== merged from `LvmStack` (GOLF module merge: `LvmStack.lean` is now a stub importing `LvmBus`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Stack.lean` (formal rev 40f877dc) as `LvmStack` for lvm (WP-2).
/-
  LeanVM.Protocol.Stack

  Aligned stacking on leanVM's columns: `K`-columns stacked into one committed column, read back
  block by block, and evaluated at points of `E`.
-/

/-!
# The stack of columns

The generic stacking of `ToCompPoly/Stacking.lean`, specialised to the two fields of leanVM: the
blocks are columns over `K`, the stack is the one committed column, and every evaluation is at a
point of `E` (specification §4.1).

* `Blocks.stackColumn` is the witness stack: block `b` at its window, zero past the last block.
* `Blocks.readColumn` reads block `b` off *any* column of the stack's height, honest or not.
  `Blocks.readColumn_eval` is the stacking identity `q̃(z, sel_b) = P̃_b(z)`, for every `q`.
* `Blocks.layout` packages the lift of a point and that identity as a `Layout`, the reading law
  an `M3Instance` carries; the reader is derived from the lift. A layout is sizes only, so it
  names no table.
  `Layout.comap` renames its columns, which is how a layout indexed by blocks becomes one
  indexed by the columns of an instance.
* `Blocks.stridedLayout` reads the strided slots of one block: the low `k` coordinates of the
  block are frozen to the bits of a column's slot, and a point `z` of the column lifts to
  `(slot bits, z, sel_b)`. `Layout.piecewise` joins two layouts on the sum of their column
  types, which is how the aligned columns and the strided slots become one layout.
* `Blocks.stack_eval_ambient_one` is the one-padded stack over `E` at an arbitrary point, with
  the padding term written as the specification writes it in characteristic two,
  `1 + Σ_b eq(sel_b, ζ_hi)` (§5.4, equation (2)).

Written from the specification, except the strided slots, whose shape is the
Rust's (`crates/pcs/src/stack_open.rs:74-87`, `crates/leanvm_core/src/cpu/mod.rs:718-724` at
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). Which columns the blocks are, and in which order
equal sizes come, is the instance's to say, not this module's.

## Wrong readings excluded

* The reading law quantifies over every column `q`, not only over honest stacks: a knowledge
  extractor reads the blocks off whatever the prover committed.
* The padding term of the one-padded stack is the weight of the *uncovered* part of the cube,
  not the constant `1`; it vanishes when the blocks fill the stack.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval

section

namespace Blocks

section Columns

variable (B : Blocks) {μ : ℕ}

end Columns

end Blocks

end
end LeanVM.Protocol
end
-- ===== end of `LvmStack` =====

/-! lvm (WP-2): cut, as ArkLib's typed front (`ToArkLib.Typed.*`): `challengeStep`, `rootsStep`,
`valuesStep`, their completeness `challengeComplete`, `rootsComplete`, `valuesComplete`, the phase
`busPhase` and `busComplete` (typed at `Spine.Slots`' `busSlot`). Kept: every definition and fact
they are built from, the honest steps `challenge_honest`, `roots_honest`, `values_honest`
included. Row polynomials are Mathlib `MvPolynomial`s (see `LvmSpineInstance`). -/

/-!
# The bus phase

Specification §5.2 to §5.4 and §8.3 (`doc/leanvm/body/05-arithmetization.tex`,
`08-end-to-end-protocol.tex` at leanVM `3a37fb6e1c7423e36b67d1cac4eda70c3ad4dd45`), over an
abstract instance `I`.

The bus has three sides: the pushed tuples, the pulled tuples, and the count columns. Each side's
tuples come in *blocks*: a boundary block's `2 ^ κ` tuples, one flush of one table (a tuple per
row), one count column (a cell per row) (`Source`). A block's *leaves* are `β − π_α(t)` for its
tuples `t`, with `π_α` the fingerprint, and a count column's leaves are its cells; on a padding
row of a table (§8.3) a leaf is `φ(x) + 1 − φ(p)` instead, `φ` the executed leaf and `p` the
public padding row, so `1` on an honest one and in general the fingerprint of
`1 − t + t(p)`, a nonzero tuple when the separator is constant (`Conditions.separator`). The
verifier evaluates `(1 − φ(p))·pad_{rows}(z)` itself (`Source.padTerm`, part of
`Source.publicValue`), `pad_n` the extension of `[x ≥ n]` (`padWeight`). Each side's
blocks are stacked largest first at aligned offsets, ties in the order of `sources` (on the
push or pull side, its boundary blocks, then each table's flushes of that side; on the count
side, each table's count columns), and padded with `1` to the depth `μ_bus` of the push side
(`sideLeaves`; `pushLeaves`, `pullLeaves`, `countLeaves`). The product of a side's leaves is the
product of its blocks' leaves (`Blocks.prod_stackAt`), so the push and pull roots agree when the
bus balances, and the count root is nonzero when every count cell is.

The phase (`busPhase`), a typed front component at the slot `busSlot I`:

1. the verifier draws `(α, β)`;
2. the prover sends the roots `(R, R_c)`: one scalar for push and pull, which share their root,
   and the count root; the verifier rejects `R_c = 0`;
3. the grand-product argument `gkr` on the three leaf stacks, read off the stack and `(α, β)`,
   ends at a point `ζ` with one claim per side, `Ṽ_s(ζ) = v_s`;
4. the prover sends the values at `ζ` of the boundary columns (`I.boundaryColumns`), and the
   verifier hands on (`busOut`): the point `ζ_{<τ_max}`, the boundary columns' claims, and per
   side the *forms* and their *total*. By the stacking identity at `ζ` (`leaf_decomposition`,
   equation (2) of §5.4) a side's claim is the sum over its blocks of the selector weight
   `eq(sel_b, ζ_{≥κ_b})` times the block's leaf extension at `ζ_{<κ_b}`, plus the pad's weight.
   The verifier evaluates the boundary blocks' part from the values sent and subtracts it and the
   pad's from `v_s`: the remainder is the total, `rem_s` of §5.4. The tables' blocks are owed as
   forms, one per side and sumcheck table: for a flush block, the weight times `β` against the
   constant row polynomial `1` and the weight times `−eq(α, i)` against coordinate `i`'s flush
   polynomial; for a count column, the weight against the column's variable.

The grand-product argument carries the constraint polynomials of the tables as *riders*, tables
whose extension must vanish at the final point (`riders`): that is how the zerocheck of §5.5 is
paid inside the bus phase (`ζ` is drawn after the stack is committed). One more rider, on no
variable, is zero exactly when the public lines and the Keccak predicate hold of the statement and
the stack (`linesRider`): the predicates the grand-product argument does not touch travel through
it this way.

The phase's side conditions (`Conditions`): the degree bound is at least one (a count column's
form is its variable); a table with a constraint fits in the leaf stacks' depth, so that `ζ` has
a point for it (the verifier reads `ζ` at every variable below the tallest table's height,
`crates/verifier/src/bus.rs:221-230`; its explicit rejection of a shorter `ζ`,
`crates/lean_vm/src/constraints.rs:250-253` at `a386121f`, is removed at `127510d1`); and the pull
and count sides fit in `2 ^ μ_bus`, the push side's depth, which the deployed prover asserts of
its layouts (`crates/leanvm_core/src/leaf.rs:115-130`, called at `:628`; the verifier's own call,
`leaf.rs:875` at `a386121f`, is removed at `127510d1`).

Perfect completeness (`busComplete`), from `Seam.commitHonest` to `Seam.bus`: on a stack
satisfying `M3Holds` with honest padding rows (their leaves `1`), the products of the push and
pull sides agree at every `(α, β)` (balance is a permutation), the count root is nonzero (counts
are nonzero), every rider is zero (constraints vanish, lines and Keccak predicate hold), and at
the end the honest values make every claim true and the forms sum to the totals.

Written from the specification; the layout and its tie order, the count blocks and the order of
the messages are transcribed from `crates/leanvm_core/src/leaf.rs` at the pin (the layout
`:141-148`, the leaves `:179-255`, the decomposition `:381-451`), the verifier
`crates/verifier/src/bus.rs:107-209` (`verify_bus_balance`), the prover's grand product
`crates/leanvm_core/src/gkr.rs:299-418` and its verifier `crates/verifier/src/bus.rs:12-49`.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal

noncomputable section

namespace Bus

variable (I : M3Instance)

/-! ## Blocks of leaves -/

/-- Where a block of leaves comes from: a boundary block, one flush of one table (its index among
the table's flushes), or one count column of one table. -/
inductive Source
  | boundary (b : BoundaryBlock I.toShape)
  | flush (j : Fin I.ntab) (f : Fin (I.flushes j).length)
  | count (j : Fin I.ntab) (c : Fin (I.width j))

variable {I}

/-- A block's log-height: its boundary block's, or its table's. -/
def Source.κ : Source I → ℕ
  | .boundary b => b.κ
  | .flush j _ => I.τ j
  | .count j _ => I.τ j

/-- The sixteen coordinate polynomials of flush `f` of table `j`. -/
abbrev flushPolys (j : Fin I.ntab) (f : Fin (I.flushes j).length) :
    Vector (MvPolynomial (Fin (I.width j)) K) 16 :=
  (I.flushes j)[f].2

variable (I)

/-- The blocks of a side of the bus (`Side.push` or `Side.pull`): the side's boundary blocks in
order, then every table's flushes of that side, table by table, in order. -/
def sideSources (s : Side) : List (Source I) :=
  (I.boundary.filter fun b ↦ decide (b.side = s)).map .boundary ++
    (List.finRange I.ntab).flatMap fun j ↦
      ((List.finRange (I.flushes j).length).filter fun f ↦ decide ((I.flushes j)[f].1 = s)).map
        (.flush j)

/-- The blocks of the count side: every table's count columns, table by table, in order. -/
def countSources : List (Source I) :=
  (List.finRange I.ntab).flatMap fun j ↦ (I.counts j).map (.count j)

/-- The blocks of the three sides: push, pull, count. -/
def sources (k : Fin 3) : List (Source I) :=
  ![sideSources I .push, sideSources I .pull, countSources I] k

/-- The number of leaves of a side, before padding. -/
def leafCount (k : Fin 3) : ℕ := ((sources I k).map fun src ↦ 2 ^ src.κ).sum

/-- The bus phase's side conditions: the degree bound is at least one, a table with a constraint
fits in the leaf stacks' depth, and the pull and count sides fit in it. -/
structure Conditions : Prop where
  /-- A count column's form is its variable, of degree one. -/
  one_le_d : 1 ≤ I.d
  /-- A table with a constraint has a zerocheck point among the coordinates of `ζ`. -/
  constrained : ∀ j, I.constraints j ≠ [] → I.τ j ≤ I.μBus
  /-- The pull side fits in the push side's depth. -/
  pull_fits : leafCount I 1 ≤ 2 ^ I.μBus
  /-- The count side fits in the push side's depth. -/
  count_fits : leafCount I 2 ≤ 2 ^ I.μBus
  /-- A flush's first coordinate, its domain separator, takes one value on every row (§5.1): a
  padding row's leaf is then the fingerprint of a nonzero tuple (Proposition `prop:pad`). -/
  separator : ∀ j (f : Fin (I.flushes j).length) (r r' : Fin (I.width j) → K),
    MvPolynomial.eval r ((flushPolys j f)[0]) = MvPolynomial.eval r' ((flushPolys j f)[0])

end Bus

namespace Bus

variable (I : M3Instance)

variable {I}

variable (I)

variable {I}

variable (I)

variable {I}

/-! ## Riders -/

variable (I)

/-- The public data of the grand-product argument: the statement and the fingerprint challenges
`(α, β)`. -/
abbrev Data : Type := I.Stmt × ((Fin 4 → E) × E)

variable {I}

variable (I)

variable {I}

variable (I)

end Bus

namespace Bus

variable {I : M3Instance}

variable (I)

variable {I}

end Bus

end
end LeanVM.Protocol
