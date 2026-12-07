-- New for P17F (LEAN stream, W): the two-shape phases `phasesWU` follow the schedule at `P17` and at `P17H`.
import Lvm6CertPhases
import Lvm6UnionDefs
import Lvm6FWFollow

/-!
# The two-shape phases follow the schedule

* `whirAtU_followsG`, `whirAtU_follows17`: the two-shape opening follows §6.6 at `P17H` and `P17`.
* **`phasesFollowWU`** (`PhasesFollow (phasesWU inst) P17H`), **`phasesFollowWU17`** (at `P17`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- `whirAtU` follows §6.6 of `P17H`'s schedule. -/
theorem whirAtU_followsG (cl : StackClaim6) :
    Follows (whirAtU P17H cl) (opsOf P17H.levs P17H.openPart) := by
  rw [whirAtU_P17H]
  exact Whir.whirPG_follows cl

/-- `whirAtU` follows §6.6 of `P17`'s schedule. -/
theorem whirAtU_follows17 (cl : StackClaim6) :
    Follows (whirAtU P17 cl) (opsOf P17.levs P17.openPart) := by
  rw [whirAtU_P17]
  exact whirAt_follows cl

/-- **`PhasesFollow` at `P17H`** for the two-shape phases at every instance map. -/
theorem phasesFollowWU (inst : Hdr → Ty.TyInst6) : PhasesFollow (phasesWU inst) P17H :=
  SP.phases6_follows (fun x => Ty.typedPhase6_follows P17H rfl (inst x)) (ringPhase6_follows P17H)
    whirAtU_followsG

/-- **`PhasesFollow` at `P17`** for the two-shape phases at every instance map. -/
theorem phasesFollowWU17 (inst : Hdr → Ty.TyInst6) : PhasesFollow (phasesWU inst) P17 :=
  SP.phases6_follows (fun x => Ty.typedPhase6_follows P17 rfl (inst x)) (ringPhase6_follows P17)
    whirAtU_follows17

end Lvm6.V
