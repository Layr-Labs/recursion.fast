-- New for every H(0) (Δ6 R-B, statements only): S9′ closed at the deployed H(0) base, `Stmt.node6VH_final`: C1's
-- `Stmt.node6VH_deployed` at the H(0) guard's instance `inst6H base6H` and relation `rest6H base6H` (R-A). Prop-valued
-- definition: no proof here. Additive: no existing definition changes. R-B2: `ProgTie6H` moved here from
-- `Lvm6NodeFactsAtH` (this module already reads `base6H`).
-- Δ6 swap: the leader modules named here as sources (`Lvm6VGuard6`) were removed in the swap.
import Lvm6StmtH
import Lvm6VGuardAtH
import Lvm6NodeFactsAtH

/-!
# S9′ at the deployed H(0) base (Δ6 R-B)

* **`Stmt.node6VH_final`** (statement; ← `node6V_base6`, `Lvm6VGuard6`): if the deployed H(0) guard holds, S9′
  `Stmt.node6VH_deployed` holds at the instance and the relation built from its facts `guard6H_ok h`.

It is closed at the named base `base6H`, not over every `B` with `StaticOk6H B`: the guard's facts do not say that
`B.Ti.Q` is the node circuit, so that form is not expected to hold. `base6H`'s instance is
`tiOfLH layQ6H` (`base6H_Ti`, proved), whose program is `progQ6H layQ6H`; a proof can generalise over any base with
`B.Ti = tiOfLH B.Ti.lay`, so no reference base `tyBaseOfH` with a `base6H_eq` is needed for the statement.

If `guard6H = false` the statement holds vacuously; `guard6H = true` is a compiled-evaluation fact (gate G5), as
the leader's `guard6 = true` is for `node6V_base6`.

* **`Node.Dep.ProgTie6H`** (statement, RB-r1; here since R-B2): the deployed H(0) base's program is `progQ6H` at
  its layout.

Since cone 3 (bc8b0947) this module's closure passes the gate. The other R-B H(0) statements are in
`Lvm6NodeFactsAtH`.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast Lvm.T
open Lvm6.V (guard6H base6H guard6H_ok inst6H rest6H)

/-- **R-B, S9′ at the deployed H(0) base** (statement; `node6V_base6` at H(0)): from `guard6H = true`, T6 `node6`
at H(0) holds for the H(0) child's verifier at V's phases of `inst6H base6H`, the relation `rest6H base6H` (both at
the guard's facts `guard6H_ok h`), the H(0) child and `σ_leaf` read off the stack. -/
def Stmt.node6VH_final : Prop :=
  ∀ h : guard6H = true, Stmt.node6VH_deployed (inst6H base6H (guard6H_ok h)) (rest6H base6H (guard6H_ok h))

end Lvm6

namespace Lvm6.Node.Dep

/-- **RB-r1, the H(0) program tie** (statement): the deployed H(0) base's program is the H(0) node program
`progQ6H` at the base's layout. -/
def ProgTie6H : Prop :=
  ProgTie progQ6H Lvm6.V.base6H

end Lvm6.Node.Dep
