-- Wave 1A: `NodeFacts6H` on the deployed Wave 1A guard.
import Lvm6NodeFactsGPf
import Lvm6NodeFactsPfH

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open Lvm6.Node.Dep Lvm6.V

/-- The Wave 1A stack reader is the Wave 1A physical trace of the stack's words. -/
theorem trOfSH_fun : trOfSH = fun q ↦ physicalTraceH (wsS q) := by
  funext q
  rw [trOfSH, physicalPlanH_eq]
  rfl

/-- **The Wave 1A node facts on the deployed Wave 1A guard**. -/
theorem nodeFacts6H_deployed (hF : PlanFacts6H) (hL : LeafCopy6H)
    (inst : Hdr → Lvm6.Ty.TyInst6)
    (whir : Lvm6.Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (h : guard6H = true)
    (x : Hdr) (q : Stack) (hb : x.b = 1) (hr : rest6H base6H (guard6H_ok h) x q)
    (hdec : DecAtH inst whir base6H x q) :
    NodeFacts6H inst whir trOfSH σOfS σlOfS x q := by
  rw [trOfSH_fun]
  have hS := slotsCoh6H
  have hP := progTie6H
  unfold SlotsCoh6H at hS
  unfold ProgTie6H at hP
  unfold PlanFacts6H at hF
  unfold LeafCopy6H at hL
  have hr' : rest6Of SP.contRows6H base6H ((staticOk6H_at base6H).mp (guard6H_ok h)) x q := by
    unfold rest6H SGood6H at hr
    exact hr
  have hdec' : DecAtWith P6H (F6H inst whir P17H) (accOfH P17H) semanticTraceH base6H x q := by
    unfold DecAtH at hdec
    exact hdec
  have G := nodeFactsG_proof base6H ((staticOk6H_at base6H).mp (guard6H_ok h)) hS hP hF hL
    (F6H inst whir P17H) (accOfH P17H) semanticTraceH physicalTraceH x q hb hr' hdec'
  unfold NodeFactsAt at G
  unfold NodeFacts6H
  exact G

end Lvm6.Node.Asm
