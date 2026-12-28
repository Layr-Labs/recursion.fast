-- New for every H(0) (Δ6 step 4): the H(0) node facts `NodeFacts6H` on the deployed H(0) guard, the generic node
-- theorem `nodeFactsG_proof` at the H(0) slots (`slotsCoh6H`, `progTie6H`), from the two per-instance step-4
-- obligations `PlanFacts6H` and `LeafCopy6H`. The proof of `Lvm6ControlsRBH.nodeFactsG_H`, without the controls
-- (closure gate).
import Lvm6NodeFactsGPf
import Lvm6NodeFactsPfH

/-!
# `NodeFacts6H` on the deployed H(0) guard (Δ6 step 4)

* **`nodeFacts6H_deployed`**: `PlanFacts6H`, `LeafCopy6H`, `guard6H = true`, node mode, `rest6H` and the H(0)
  decision `DecAtH` give `NodeFacts6H … trOfSH σOfS σlOfS x q` (`nodeFactsG_H` at `nodeFactsG_proof`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open Lvm6.Node.Dep Lvm6.V

/-- The H(0) stack reader is the H(0) physical trace of the stack's words (`trOfSH_eq`). -/
theorem trOfSH_fun : trOfSH = fun q ↦ physicalTraceH (wsS q) := by
  funext q
  rw [trOfSH, physicalPlanH_eq]
  rfl

/-- **The H(0) node facts on the deployed H(0) guard**: the generic node theorem at the H(0) slots, from the two
step-4 obligations `PlanFacts6H` (the H(0) plan's static facts) and `LeafCopy6H` (`progQ6H`'s `σ_leaf` copy). -/
theorem nodeFacts6H_deployed (hF : PlanFacts6H) (hL : LeafCopy6H)
    (typed : Lvm6.Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (h : guard6H = true)
    (x : Hdr) (q : Stack) (hb : x.b = 1) (hr : rest6H base6H (guard6H_ok h) x q)
    (hdec : DecAtH typed ring whir base6H x q) :
    NodeFacts6H typed ring whir trOfSH σOfS σlOfS x q := by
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
  have hdec' : DecAtWith P6H (F6H typed ring whir P17H) (accOfH P17H) semanticTraceH base6H x q := by
    unfold DecAtH at hdec
    exact hdec
  have G := nodeFactsG_proof base6H ((staticOk6H_at base6H).mp (guard6H_ok h)) hS hP hF hL
    (F6H typed ring whir P17H) (accOfH P17H) semanticTraceH physicalTraceH x q hb hr' hdec'
  unfold NodeFactsAt at G
  unfold NodeFacts6H
  exact G

end Lvm6.Node.Asm
