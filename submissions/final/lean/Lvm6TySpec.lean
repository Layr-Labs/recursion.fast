import Lvm6TySpecP
/-!
# `typedSpecE`
The frozen statement `TypedSpecEStmt` (Lvm6TyProg), discharged directly by `typedSpecE_direct`.
-/
set_option autoImplicit false
namespace Lvm6.Ty
/-- **T4: the typed phases at `E2`** (zerocheck, wiring, A23 at `Φ_Q` in 43 variables). -/
theorem typedSpecE : TypedSpecEStmt := typedSpecE_direct
end Lvm6.Ty
