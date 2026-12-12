-- New for H6 (shape B): the three-claim check follows its part of the schedule (`G(1), G(1)`: SPEC-B §2 row 6's
-- tail, `no-fold`) and commits nothing.
import Lvm6Fold3
import Lvm6TyFollows
import Lvm6TyNoCommit

/-!
# `accProgB` follows `accOpsB` and commits nothing

* `accOpsB`: `κ` (two ground groups); the checks and `y_B = Φ_Q(p_B)` read nothing.
* **`follows_accProgB`**, **`nc_accProgB`**.
-/

set_option autoImplicit false

namespace Lvm6.Fold3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Ty
open Lvm6 (Op Follows opsOf)

/-- The program's operations: `κ` only. -/
def accOpsB : List Op := (List.replicate selBitsE gOps).flatten ++ ([] ++ [])

theorem follows_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (F yA : E2) (a pB rxy vs : List E2) :
    Follows (accProgB Q lay F yA a pB rxy vs) accOpsB :=
  (FollowsP.bind (Q := fun _ ↦ True) (fp_e2Samples gKappa selBitsE) (fun _ _ ↦
    FollowsP.bind (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial))).follows

theorem nc_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (F yA : E2) (a pB rxy vs : List E2) :
    (accProgB Q lay F yA a pB rxy vs).NoCommit :=
  nc_bind (nc_e2Samples _ _) fun _ ↦ nc_bind (nc_require _) fun _ ↦ trivial

end Lvm6.Fold3
