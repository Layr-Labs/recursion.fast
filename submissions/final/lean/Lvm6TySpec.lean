import Lvm6TySpecP
import Lvm6MbMid
/-!
# `typedSpecE`
The frozen statement `TypedSpecEStmt` (Lvm6TyProg), with the mini-bus's frozen statement `MiniSpecL6Stmt`
(Lvm6MbProg) discharged by `Lvm6.Mb.miniSpecL6`.
-/
set_option autoImplicit false
namespace Lvm6.Ty
/-- **T4: the typed phases at `E2`** (zerocheck, wiring, relayout, A23 at `Φ_Q` in 43 variables, the mini-bus). -/
theorem typedSpecE : TypedSpecEStmt := typedSpecE_of_mini Lvm6.Mb.miniSpecL6
end Lvm6.Ty
