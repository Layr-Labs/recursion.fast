import Lvm6VPhiReg
set_option autoImplicit false
namespace Lvm6.V
open Lvm6.Ty (TyInst6)
def fTypedPhase6XH (sh:Lvm6.Shape) (i:TyInst6) (tab:List Lvm.FE2→Lvm.FE2):VF (List FClaim) :=
  fTypedPhase6X sh i tab
theorem fTypedPhase6XH_eq:fTypedPhase6XH=fTypedPhase6X:=rfl
end Lvm6.V
