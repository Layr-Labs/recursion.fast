import Lvm6VTwBFast
import Lvm6VBWrap
/-!
# The deployed shape-B runner
* **`VSBdeployed := VB.bOneB VSBfastB`** (computable), **`VSBspecDep := VB.bOneB (VSBspec (guard6 && PhBTab.capInB &&
  regChkB base6.Ti) iBdep tyCdep)`**, **`VSBdeployed_eq : VSBdeployed = VSBspecDep`**.
-/
set_option autoImplicit false
namespace Lvm6.V
/-- **The deployed computable shape-B runner** (L1e's `bOneB` around `VSBfastB`). -/
def VSBdeployed : Lvm.T.SProg := VB.bOneB VSBfastB
/-- The specified shape-B runner (L1's VSB). -/
noncomputable def VSBspecDep : Lvm.T.SProg :=
  VB.bOneB (VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep)
theorem VSBdeployed_eq : VSBdeployed = VSBspecDep := by
  rw [VSBdeployed, VSBfastB_spec, VSBspecDep]
end Lvm6.V
