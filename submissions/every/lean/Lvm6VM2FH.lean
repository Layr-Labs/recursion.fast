-- Wave 1A deployed fast decision theorem: behind `guard6H`, `FBH` is `F6H`.
import Lvm6VTwFH
import Lvm6VGuard6H

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The deployed Wave 1A fast decision is the specification's**: behind `guard6H`, `FBH` at the H(0) instance and
class table is `F6H` at `P17H` with `inst6H base6H` and `Whir.whirP`. -/
theorem fastDecisionH_eq (h : guard6H = true) (vk : Digest) :
    FBH (inst6FH base6H (guard6H_ok h)) phiFast6H P17H =
      F6H (inst6H base6H (guard6H_ok h)) (fun _ cl => Whir.whirP cl) P17H vk := by
  rw [inst6FH_eq, phiFast6H_eq]
  funext π acc
  have o := guard6H_ok h
  exact FBH_F6H (inst6H base6H (guard6H_ok h)) phiP6H.eval (fun _ => o.tyLay) (fun _ => phiChk_ok o.lay o.phi)
    P17H rfl vk π acc

end Lvm6.V
