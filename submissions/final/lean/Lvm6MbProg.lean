import PackedBundle0134
-- New for lvm6 Y1 (2026-11-22): the mini-bus at `E = GF(2^128)`: its programs, its three claims and the frozen
-- statement `MiniSpecL6` (docs/lvm6/design/MB-decision.md §6, docs/lvm6/stages/Y1-typed.md §2). Definitions only;
-- the proofs are in `Lvm6MbSample`, `Lvm6MbBus`, `Lvm6MbGkr`, `Lvm6MbFid`, `Lvm6MbLin`, `Lvm6MbMid`.
import PackedBundle0149

/-!
# The mini-bus at `E2` (definitions and the frozen statement)

Season 1's mini-bus (`LvmM3Fid.lvmBusProg` at `E3`, roll #32's tableless ending `LvmS2GLLin.mbClaimsL`) moves to
`E2 = GF(2^128)` with a proof of work on every group (FORMAT6 §4):

* **`e2SampleN g n`** (the group rule): one nonce, then `n` draws; the proof of work `powOK g` on the first draw
  only. `n = 0` is the empty group (no nonce).
* **The GKR walk at `E2`** (`gkrStepG`, `gkrLayersG`, `verifyGkrGrandProductsG`): S1's `gkrStep` with every
  challenge ground: the combiner `λ` (`G(2)`), every round challenge (`G(3)`), the step's point `y` as one group
  (`G(2)`, at the last step `G(3)`).
* **`lvmBusProgG μ`**: `(α, β)` as one group of five draws (`G(16)`), the roots, the walk, the count root nonzero.
  S1's trailing zero scalar is dropped: every group opens with a nonce.
* **The three claims** (`mbClaimsG`): the bus result over `E2` (`busFinalG`, `busFinalV`'s twin) and, per side,
  one sum claim on `C_main` (`mbClaimL`'s twin); fixed columns enter through their multilinear extension
  (`mleFixG`), not through an executable evaluator.
* **`miniBusLProg6`**: the bus phase, then the three claims on the stack; **`MiniSpecL6`**: the frozen statement.
-/

set_option autoImplicit false

namespace Lvm6.Mb

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.M3
open scoped ENNReal

/-! ## Claims at `E2` -/

/-- **A claim at `E2` on a column of `2^μ` words**: a weight on points and a value. -/
abbrev ClaimE : Type := (List E2 → E2) × E2

/-- `Placement::eq_above` at `E2`: the equality weight of the coordinates above the window. -/
def eqAboveG (p : LeanVM.Protocol.Verifier.Placement) (pt : List E2) : E2 :=
  eqEvalF (selPtF (p.index >>> p.variableCount) (pt.length - p.variableCount)) (pt.drop p.variableCount)

/-- A block claim at `E2`: a block of the stack, a weight on the block's own variables, a value. -/
structure BClaimG where
  /-- The block. -/
  block : LeanVM.Protocol.Verifier.Placement
  /-- The weight on the block's variables. -/
  weight : List E2 → E2
  /-- The value. -/
  value : E2

/-! ## The bus result at `E2` (`busFinalV`'s twin) -/

/-- `K` in `E2`. -/
def kG (a : Lvm.FK) : E2 := Lvm.FE2.toE2 (Lvm.FE2.ofK a)

end Lvm6.Mb
