-- New for H6 (shape B): the three-claim fold follows its part of the schedule (`G(1), G(1)`, `E(44)`, `G(6)`:
-- SPEC-B §2 row 6's tail, `one-fold`) and commits nothing.
import Lvm6Fold3
import Lvm6TyFollows
import Lvm6TyNoCommit

/-!
# `accProgB` follows `accOpsB` and commits nothing

* `accOpsB`: `κ` (two ground groups), `h₁` (44 reads), `t₁` (a ground group).
* **`follows_accProgB`**, **`nc_accProgB`**.
-/

set_option autoImplicit false

namespace Lvm6.Fold3

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Ty
open Lvm6 (Op Follows opsOf)

/-- The fold's operations with `n` scalars in the line polynomial: `κ`, `h₁`, `t₁`. -/
def accOpsBn (n : ℕ) : List Op :=
  (List.replicate selBitsE gOps).flatten ++ (List.replicate n .rd ++ (gOps ++ ([] ++ [])))

/-- The fold's operations (`n = 41`: `top3` derives `h₁`'s coefficients 41–43). -/
abbrev accOpsB : List Op := accOpsBn (h1Lo + 1)

/-- `accOpsB` is `accOps 41`. -/
theorem accOpsB_eq : accOpsB = accOps (h1Lo + 1) := by
  simp [accOpsBn, accOps]

theorem follows_accShapeB (n : ℕ) (P : List E2 → List E2 → E2 → Prop)
    (dec : ∀ a b c, Decidable (P a b c)) (r : List E2 → E2) :
    Follows (e2Samples gKappa selBitsE >>= fun κ ↦ e2Reads n >>= fun h1 ↦ e2Sample gT >>= fun t1 ↦
        @VerifierProgram.require (P κ h1 t1) (dec κ h1 t1) >>= fun _ ↦ pure (r h1)) (accOpsBn n) :=
  (FollowsP.bind (Q := fun _ ↦ True) (fp_e2Samples gKappa selBitsE) (fun _ _ ↦
    FollowsP.bind (fp_e2Reads n) (fun _ _ ↦
    FollowsP.bind (fp_e2Sample gT) (fun _ _ ↦
    FollowsP.bind (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) _ trivial))))).follows

theorem follows_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (F yA : E2) (a pB rxy vs : List E2) :
    Follows (accProgB Q lay F yA a pB rxy vs) accOpsB :=
  follows_accShapeB (h1Lo + 1) _ _ _

theorem nc_accShapeB (n : ℕ) (P : List E2 → List E2 → E2 → Prop)
    (dec : ∀ a b c, Decidable (P a b c)) (r : List E2 → E2) :
    (e2Samples gKappa selBitsE >>= fun κ ↦ e2Reads n >>= fun h1 ↦ e2Sample gT >>= fun t1 ↦
        @VerifierProgram.require (P κ h1 t1) (dec κ h1 t1) >>= fun _ ↦ pure (r h1)).NoCommit :=
  nc_bind (nc_e2Samples _ _) fun _ ↦ nc_bind (nc_e2Reads n) fun _ ↦ nc_bind (nc_e2Sample _) fun _ ↦
    nc_bind (nc_require _) fun _ ↦ trivial

theorem nc_accProgB (Q : Lvm.Loop.Program) (lay : Lvm.Typed.Lay) (F yA : E2) (a pB rxy vs : List E2) :
    (accProgB Q lay F yA a pB rxy vs).NoCommit :=
  nc_accShapeB (h1Lo + 1) _ _ _

end Lvm6.Fold3
