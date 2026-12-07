-- New for P17F (LEAN stream, milestone 3): the shared definitions of the two-shape certificate. The opening
-- program, the phases and the program of a statement dispatch on the shape (`P17`'s opening constants, or the
-- final shape `P17H`'s), so that the union scheme's program is one family `prog6 Φ (shOf x)`.
import Lvm6P17FV
import Lvm6WhirProgG
import Lvm6UnionCongr

/-!
# The two-shape definitions

* **`openKeyG sh`**: `sh` has `P17H`'s opening constants (`openKeyAt P17H`); `openKeyG_P17H`, `openKeyG_P17` (false),
  `openKey_P17H` (false).
* **`whirAtU`**: `whirP` on `P17`'s opening constants, `whirPG` on `P17H`'s, rejection elsewhere.
  **`whirAtU_P17`**, **`whirAtU_P17H`**.
* **`phasesWU inst`**, **`Φ6U B h`**: the certificate's phases with `whirAtU`; **`phasesVU inst`**: the twin's
  (`whirPG` on `P17H`'s constants, `whirP` elsewhere). At `P17` every one of them runs `prog6 (Φ6 B h) P17`
  (`prog6_Φ6U_P17`, `VSasm_phasesVU_P17`).
* **`shOf x`**: `P17H` on a version-2 statement, `P17` otherwise; **`progU Φ vk x = prog6 Φ (shOf x) vk x`**;
  `schemeU_P` (the union scheme's program is `progU`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`sh` has the final shape's opening constants.** -/
def openKeyG (sh : Shape) : Bool := openKeyAt P17H sh

theorem openKeyG_P17H : openKeyG P17H = true := openKeyAt_self P17H

theorem openKeyG_P17 : openKeyG P17 = false := by decide +kernel

theorem openKey_P17H : openKey P17H = false := by decide +kernel

/-- **The opening at every shape**: `P17`'s ladder on `P17`'s opening constants, `P17H`'s on `P17H`'s. -/
noncomputable def whirAtU (sh : Shape) : StackClaim6 → VerifierProgram Bool :=
  fun cl => if openKey sh = true then Whir.whirP cl else if openKeyG sh = true then Whir.whirPG cl else .fail

theorem whirAtU_P17 : whirAtU P17 = whirAt Whir.whirP P17 := by
  funext cl
  simp only [whirAtU, whirAt, openKey_P17, if_true]

theorem whirAtU_key {sh : Shape} (hk : openKey sh = true) : whirAtU sh = whirAt Whir.whirP sh := by
  funext cl
  simp only [whirAtU, whirAt, hk, if_true]

theorem whirAtU_P17H : whirAtU P17H = fun cl => Whir.whirPG cl := by
  funext cl
  simp only [whirAtU, openKey_P17H, openKeyG_P17H, if_true, Bool.false_eq_true, if_false]

/-- **The certificate's phases with the two-shape opening.** -/
noncomputable def phasesWU (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6 (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 whirAtU

/-- `phasesWU` at the guard's instance. -/
noncomputable def Φ6U (B : V.TyBase6) (h : V.staticOk6 B = true) : Phases := phasesWU (V.inst6 B h)

/-- **The twin's phases with the two-shape opening**: `whirPG` on `P17H`'s opening constants, `whirP` elsewhere. -/
noncomputable def phasesVU (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6 (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6
    (fun sh cl => if openKeyG sh = true then Whir.whirPG cl else Whir.whirP cl)

theorem Φ6U_eq (B : V.TyBase6) (h : V.staticOk6 B = true) : Φ6U B h = { V.Φ6 B h with whir := whirAtU } := rfl

/-- **At `P17` the two-shape phases run `Φ6`'s program.** -/
theorem prog6_Φ6U_P17 (B : V.TyBase6) (h : V.staticOk6 B = true) : prog6 (Φ6U B h) P17 = prog6 (V.Φ6 B h) P17 := by
  rw [Φ6U_eq]
  exact V.prog6_whir (V.Φ6 B h) whirAtU whirAtU_P17

theorem phasesVU_eq (inst : Hdr → Ty.TyInst6) :
    phasesVU inst = { V.phasesV inst with
      whir := fun sh cl => (if openKeyG sh = true then Whir.whirPG cl else Whir.whirP cl) } := rfl

/-- At `P17` the twin's two-shape phases give `phasesV`'s `V_S`. -/
theorem VSasm_phasesVU_P17 (inst : Hdr → Ty.TyInst6) : VSasm (phasesVU inst) P17 = VSasm (V.phasesV inst) P17 := by
  rw [phasesVU_eq]
  refine V.VSasm_whir (V.phasesV inst) _ ?_
  funext cl
  simp only [openKeyG_P17, Bool.false_eq_true, if_false]
  rfl

/-- At `P17H` the certificate's and the twin's two-shape phases give the same `V_S` (both open with `whirPG`). -/
theorem VSasm_phasesU_P17H (inst : Hdr → Ty.TyInst6) :
    VSasm (phasesVU inst) P17H = VSasm (phasesWU inst) P17H := by
  have e : VSasm (phasesWU inst) P17H = VSasm { phasesVU inst with whir := whirAtU } P17H := rfl
  rw [e, V.VSasm_whir (phasesVU inst) whirAtU (by
    rw [whirAtU_P17H]; funext cl; simp only [phasesVU, phases6, openKeyG_P17H, if_true])]

/-- **The shape of a statement**: the final shape on a version-2 header, `P17` otherwise. -/
def shOf (x : List UInt8) : Shape := if V.isFH x = true then P17H else P17

/-- **The two-shape program** of a statement. -/
noncomputable def progU (Φ : Phases) (vk : Digest) (x : List UInt8) : VerifierProgram Bool := prog6 Φ (shOf x) vk x

/-- **The union scheme's program is `progU`.** -/
theorem schemeU_P (Φ : Phases) (vk : Digest) (x : List UInt8) : (Cert.schemeU Φ vk).P x = progU Φ vk x := by
  show (if V.isFH x = true then prog6 Φ P17H vk x else prog6 Φ P17 vk x) = _
  rw [progU, shOf]
  split <;> rfl

end Lvm6
