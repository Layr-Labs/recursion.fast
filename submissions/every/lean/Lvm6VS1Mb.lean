-- New for lvm6 (VS1): pass-through alias for `fTypedPhase6X` after removing the mini-bus.
import Lvm6VPhiReg

/-!
# VS1: typed phase pass-through

With the mini-bus removed, `fTypedPhase6XH` is `fTypedPhase6X`.
-/

set_option autoImplicit false

namespace Lvm6.V

open Lvm6.Ty (TyInst6)

/-- **`fTypedPhase6X` pass-through** (no mini-bus). -/
def fTypedPhase6XH (sh : Lvm6.Shape) (i : TyInst6) (tab : List Lvm.FE2 → Lvm.FE2) : VF (List FClaim) :=
  fTypedPhase6X sh i tab

theorem fTypedPhase6XH_eq : fTypedPhase6XH = fTypedPhase6X := rfl

end Lvm6.V
