-- Shape B accumulator check (`no-fold`, zero `vs` / zero `κ`): V checks `Φ_Q(a) = y_A` directly and returns
-- `y_B := Φ_Q(p_B)`. The wiring's own 4-matrix batch is evaluated directly via `phiG4E`/`phiFast6G`.
import Lvm6TySpecP
import Lvm6Q2Factor

/-!
# Direct `Φ_Q` accumulator check (`accProgB`, `accSpecB`)

* `accProgB Q lay yA a pB`: checks `Φ_Q(a) = y_A` deterministically and returns `y_B = Φ_Q(p_B)`.
* `GoodB`: `Φ_Q(a) = y_A`.
* **`accSpecB`**: from `¬GoodB ∨ M (Φ_Q p_B)` to `M y_B` (zero random challenges, zero soundness error).
-/

set_option autoImplicit false

namespace Lvm6.Fold3

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (PhiQE)
open scoped ENNReal

variable (Q : Program) (lay : Lay) (yA : E2) (a pB : List E2)

/-- **The direct accumulator check**: requires `Φ_Q(a) = y_A` and returns `y_B = Φ_Q(p_B)`. -/
def accProgB : VerifierProgram E2 :=
  VerifierProgram.require (PhiQE Q lay a = yA) >>= fun _ ↦ pure (PhiQE Q lay pB)

/-- `acc_A` is true (`Φ_Q(a) = y_A`). -/
def GoodB : Prop := PhiQE Q lay a = yA

variable {Q lay yA a pB} {εmax : ℝ≥0∞}

/-- **The direct accumulator check's specification**: deterministic (`0` escapes, lead `0`). -/
noncomputable def accSpecB (M : E2 → List Ev → Prop) :
    Spec (accProgB Q lay yA a pB) (fun h ↦ ¬ GoodB Q lay yA a ∨ M (PhiQE Q lay pB) h)
      (fun y h ↦ M y h) εmax 0 0 :=
  (Spec.require (Pre := fun h ↦ ¬ GoodB Q lay yA a ∨ M (PhiQE Q lay pB) h)
    (Post := fun _ h ↦ M (PhiQE Q lay pB) h) (c := PhiQE Q lay a = yA)
    fun _ hp hc ↦ hp.resolve_left (not_not.mpr hc)).bind' fun _ ↦
  Spec.ret (Post := fun y h ↦ M y h) (PhiQE Q lay pB)

end Lvm6.Fold3
