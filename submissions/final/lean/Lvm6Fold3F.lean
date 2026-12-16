-- Direct accumulator check (`Lvm6Fold3.accProgB`) follows `accOpsB = []` and commits nothing.
import Lvm6Fold3
import Lvm6TyFollows
import Lvm6TyNoCommit

set_option autoImplicit false

namespace Lvm6.Fold3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Ty
open Lvm6 (Op Follows opsOf)

/-- The program's operations: none (zero `p_B`, zero `y_B`, zero `vs`, zero `κ`). -/
def accOpsB : List Op := []

theorem follows_accProgB (Q0 : Lvm.Loop.Program) (lay0 : Lvm.Typed.Lay) (yA : E2) (a : List E2) :
    Follows (accProgB Q0 lay0 yA a) accOpsB :=
  (FollowsP.bind (Q := fun _ ↦ True) (fp_require _) fun _ _ ↦
    fp_ret (P := fun _ ↦ True) _ trivial).follows

theorem nc_accProgB (Q0 : Lvm.Loop.Program) (lay0 : Lvm.Typed.Lay) (yA : E2) (a : List E2) :
    (accProgB Q0 lay0 yA a).NoCommit :=
  nc_bind (nc_require _) fun _ ↦ trivial

end Lvm6.Fold3
