-- Shape B direct accumulator check follows empty schedule `[]` and commits nothing.
import Lvm6Fold3
import Lvm6TyFollows
import Lvm6TyNoCommit

set_option autoImplicit false

namespace Lvm6.Fold3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Ty
open Lvm6 (Op Follows opsOf)

/-- The program's operations: none (pure deterministic check of `Φ_Q(a) = y_A`). -/
def accOpsB : List Op := []

theorem follows_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (yA : E2) (a pB : List E2) :
    Follows (accProgB Q lay yA a pB) accOpsB :=
  (FollowsP.bind (Q := fun _ ↦ True) (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial)).follows

theorem nc_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (yA : E2) (a pB : List E2) :
    (accProgB Q lay yA a pB).NoCommit :=
  nc_bind (nc_require _) fun _ ↦ trivial

end Lvm6.Fold3
