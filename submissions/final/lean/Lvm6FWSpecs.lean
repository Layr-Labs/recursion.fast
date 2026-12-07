-- New for P17F (LEAN stream, W): `PhaseSpecs` for the two-shape phases `phasesWU` with the two-shape seam `I6U`
-- (twin of `Lvm6CertPhases`'s `phaseSpecsW`).
import Lvm6CertPhases
import Lvm6FWCommit

/-!
# `PhaseSpecs` for `phasesWU`

* **`phaseSpecsWU inst`**: `PhaseSpecs (phasesWU inst) I6U (SGood6) (TGood6 (inst x))`, from `commitSpec6_U`,
  `openSpec6_U`, `listL_I6U` and the typed, ring and MA statements of `phaseSpecsW`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`PhaseSpecs`** for the two-shape phases at every instance map (sponge relation `SGood6`, typed relation
`TGood6 (inst x)`), with the two-shape seam `I6U`. -/
theorem phaseSpecsWU (inst : Hdr → Ty.TyInst6) :
    PhaseSpecs (phasesWU inst) Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst x) q) :=
  SP.phases6_specs Whir.commitSpec6_U (fun sh x => Ty.typedSpec6 sh (inst x)) ringSpec6_asm Whir.openSpec6_U
    Whir.listL_I6U (fun sh x => Ty.typedPhase6_noCommit sh (inst x)) ringPhase6_noCommit (typedPhase6_ma_at inst)

end Lvm6.V
