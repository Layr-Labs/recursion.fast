import Lvm6CertPhases
import Lvm6NodeFinal

set_option autoImplicit false

namespace Lvm6

open RecursionFast Lvm.T

/-- **`node6V` reads its verifier only at `P17`**: it moves along an equality of the verifiers at `P17`. -/
theorem Stmt.node6V_of_eq {VS VS' : Shape → SProg} (e : VS P17 = VS' P17) {rest : Hdr → Stack → Prop}
    {childOf : Stack → Signed} {sigLeafOf : Stack → Sig} (H : Stmt.node6V VS rest childOf sigLeafOf) :
    Stmt.node6V VS' rest childOf sigLeafOf := fun vk => e ▸ H vk

end Lvm6

namespace Lvm6.V

open RecursionFast Lvm.T Lvm6.Node Lvm6.Node.Asm Lvm6.Node.Ti Multiproof.SmallCaps

theorem fallbackVS_whirAtD (inst : Hdr → Ty.TyInst6) :
    fallbackVS (phasesV inst) = fallbackVS (phasesW inst) := by
  funext vk c π
  unfold fallbackVS F6
  have h : prog6 (phasesW inst) P17 = prog6 (phasesV inst) P17 :=
    prog6_whir (phasesV inst) (whirAt Whir.whirP) (whirAt_key openKey_P17)
  rw [h]

theorem fallbackVS_Φ6 (B : TyBase6) (h : staticOk6 B = true) :
    fallbackVS (phasesV (inst6 B h)) = fallbackVS (Φ6 B h) :=
  fallbackVS_whirAtD (inst6 B h)

/-- **`node6V` at the shape-keyed phases** for `fallbackVS`, any layout and class table. -/
theorem node6V_phasesW (lay : Lvm.Typed.Lay) (P : PT) (h : staticOk6 (tyBaseOf lay P) = true) :
    Stmt.node6V (fun _ => fallbackVS (phasesW (inst6 (tyBaseOf lay P) h))) (Node.Asm.rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  Stmt.node6V_of_eq (fallbackVS_whirAtD _) (node6V_final_fallback lay P h)

/-- **`node6V` at `Φ6`** for `fallbackVS` on the deployed base `tiOf6 P`. -/
theorem node6V_Φ6 (P : PT) (h : staticOk6 (tiOf6 P) = true) :
    Stmt.node6V (fun _ => fallbackVS (Φ6 (tiOf6 P) h)) (Node.Asm.rest6 (tiOf6 P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  Stmt.node6V_of_eq (fallbackVS_Φ6 _ h) (node6V_tiOf6_fallback P h)

end Lvm6.V
