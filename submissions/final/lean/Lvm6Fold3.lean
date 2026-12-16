-- Shape B accumulator check (`Phi_two`, zero `p_B`, zero `y_B`, zero `vs`, zero `κ`):
-- V checks `Φ_{Q0}(a) = y_A` directly (deterministic, zero soundness error). The wiring's own 4-matrix
-- batch is evaluated directly via `fac0·phiG4E Q0 + fac1·phiG4E Q1` (`phiFast6G` / `phiFastLeafG`).
import Lvm6TySpecP
import Lvm6Q2Factor

set_option autoImplicit false

namespace Lvm6.Fold3

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (PhiQE)
open scoped ENNReal

variable (Q0 : Program) (lay0 : Lay) (yA : E2) (a : List E2)

/-- **The direct accumulator check** (zero `p_B`, zero `vs`, zero `κ`): requires `Φ_{Q0}(a) = y_A`. -/
def accProgB : VerifierProgram Unit :=
  VerifierProgram.require (PhiQE Q0 lay0 a = yA) >>= fun _ ↦ pure ()

/-- **Accumulator claim holds**: `Φ_{Q0}(a) = y_A`. -/
def GoodB : Prop := PhiQE Q0 lay0 a = yA

variable {Q0 lay0 yA a} {εmax : ℝ≥0∞}

open Classical in
/-- **The direct check's specification**: from `¬GoodB ∨ M` to `M`, with zero random challenges and zero error. -/
noncomputable def accSpecB (M : List Ev → Prop) :
    Spec (accProgB Q0 lay0 yA a)
      (fun h ↦ ¬ GoodB Q0 lay0 yA a ∨ M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  (Spec.require (Pre := fun h ↦ ¬ GoodB Q0 lay0 yA a ∨ M h) (Post := fun _ h ↦ M h)
    (c := PhiQE Q0 lay0 a = yA) fun _ hp hc ↦ hp.resolve_left (not_not.mpr hc)).bind' fun _ ↦
    Spec.ret (Post := fun _ h ↦ M h) ()

end Lvm6.Fold3
