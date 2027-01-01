-- Wave 1A H(0) statements S6–S9 and S6′, S8′, S9′.
import Lvm6HeadH
import Lvm6NodeStmt
import Lvm6Stmt
import SmallCapsSignedChild
import SmallCapsReaderL
import SmallCapsLayerStaticH
import Lvm6NodeReaders
import Lvm6VTwF

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q

/-- **The plan of the Wave 1A child proofs** (`planOfH P17H`, `2,413` entries). -/
abbrev P6H : List PE6 := planOfH P17H

/-- **S6, what the node circuit establishes about a Wave 1A child**. -/
structure ChildOkH (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)
    (vk c : Digest) (tr : Trace) (σ : Sig) : Prop where
  link : LinkOk6 P6H c tr
  hdr : ChildHdr6 vk c tr
  pow : PowOK6 P6H tr
  dec : F6H inst whir P17H vk (reassemble6 P6H tr) (accOfH P17H (reassemble6 P6H tr) tr) = true
  sig : SigOk vk (traceDigest tr) σ = true

/-- **S7, CA3 open item 1 at Wave 1A**. -/
def Stmt.hdrOk_of_childHdr6H : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P6H c tr → ChildHdr6 vk c tr →
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17H.logN) vk c ((reassemble6 P6H tr).extract 0 (hdrLen P17H)) = true

/-- **S7, CA3 open item 2 at Wave 1A**. -/
def Stmt.isS_of_childHdr6H : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P6H c tr → ChildHdr6 vk c tr → isS (reassemble6 P6H tr) = true

end Lvm6.Node

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Multiproof.Plan

/-- **S8, the Wave 1A child's verifier**: `runSmallCapsFastL layoutH (toVH P17H)` deciding by `F6H`. -/
noncomputable def layeredVSH (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) : SProg := fun vk c =>
  runSmallCapsFastL layoutH (toVH P17H) (F6H inst whir P17H vk) vk c

/-- **S8, `ChildOkH` on the signed stream `ws`**. -/
structure LayerChildOkH (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)
    (vk c : Digest) (ws : List Word) (σ : Sig) : Prop where
  size : hashedLen6 signedPlanH ≤ 8 * ws.length
  link : LinkOk6 P6H c (semanticTraceH ws)
  hdr : ChildHdr6 vk c (semanticTraceH ws)
  pow : PowOK6 P6H (semanticTraceH ws)
  dec : F6H inst whir P17H vk (reassemble6 P6H (semanticTraceH ws))
    (accOfH P17H (reassemble6 P6H (semanticTraceH ws)) (semanticTraceH ws)) = true
  auth : SigOk vk (traceDigest (physicalTraceH ws)) σ = true

end Multiproof.SmallCaps

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters

/-- **S9, node soundness at Wave 1A**, key pinned. -/
def NodeSound6VH (VS : SProg) (vk : Digest) (Good : Hdr → Stack → Prop) (child : Stack → Signed)
    (sigLeaf : Stack → Sig) : Prop :=
  ∀ c x q, HdrWF P17H x → stmtOk c x = true → x.vk = vk → Good x q →
    Rel (accV VS vk) c (witOf6 x q (child q) (sigLeaf q))

/-- **S9, the header bridge at Wave 1A**. -/
def Stmt.hdrView_okVH : Prop :=
  ∀ (vk c : Digest) (x : List UInt8), x.length = hdrLen P17H →
    V.hdrOkWith leafStmt nodeStmt (2 ^ P17H.logN) vk c ⟨x.toArray⟩ = true →
    HdrWF P17H (hdrView P17H x) ∧ stmtOk c (hdrView P17H x) = true ∧ (hdrView P17H x).vk = vk

/-- **S9, T6 `node6` at Wave 1A, key pinned**. -/
def Stmt.node6VH (VS : Shape → SProg) (rest : Hdr → Stack → Prop) (childOf : Stack → Signed)
    (sigLeafOf : Stack → Sig) : Prop :=
  ∀ vk, NodeSound6VH (VS P17H) vk (Good6 rest) childOf sigLeafOf

end Lvm6

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Multiproof.Plan

noncomputable def canonicalOrderH (tr : Trace) : Trace := toCanonical planP17H.length toSignedH tr

noncomputable def layeredChildH (ws : List Word) (σ : Sig) : Signed :=
  ⟨encodeFallback (reassemble6 P6H (semanticTraceH ws)) (semanticTraceH ws), physicalTraceH ws, σ⟩

noncomputable def childFromPhysicalH (tr : Trace) (σ : Sig) : Signed :=
  let canonical := canonicalOrderH tr
  ⟨encodeFallback (reassemble6 P6H canonical) canonical, tr, σ⟩

/-- **S8′, the Wave 1A child is accepted**. -/
def Stmt.layeredChild_accH : Prop :=
  ∀ (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (vk c : Digest) (ws : List Word)
    (σ : Sig), LayerChildOkH inst whir vk c ws σ →
      accV (layeredVSH inst whir) vk c (layeredChildH ws σ) = true

end Multiproof.SmallCaps

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q

/-- **S6′, a Wave 1A child is accepted by V1's front**. -/
def Stmt.accV_of_childOkH : Prop :=
  ∀ (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (vk c : Digest) (tr : Trace)
    (σ : Sig), ChildOkH inst whir vk c tr σ →
      accV (VSasmH inst whir P17H) vk c ⟨reassemble6 P6H tr, tr, σ⟩ = true

end Lvm6.Node

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps Multiproof.Plan RecursionFast Lvm6.Q Lvm.Replay

def trOfSH (q : Stack) : Trace := decode6 physicalPlanH (wsS q)

end Lvm6.Node.Asm

namespace Lvm6.V

open RecursionFast LeanVM.Protocol.Compile

noncomputable def typedV (inst : Hdr → Ty.TyInst6) : Shape → Hdr → VerifierProgram (List StackClaim6) :=
  fun sh x ↦ Ty.typedPhase6 sh (inst x)

noncomputable def whirV : Shape → StackClaim6 → VerifierProgram Bool := fun _ cl ↦ Whir.whirP cl

end Lvm6.V

namespace Lvm6

open RecursionFast Lvm.T

/-- **S9′, T6 `node6` at Wave 1A at its deployed arguments**. -/
def Stmt.node6VH_deployed (inst : Hdr → Ty.TyInst6) (rest : Hdr → Stack → Prop) : Prop :=
  Stmt.node6VH (fun _ ↦ Multiproof.SmallCaps.layeredVSH inst V.whirV) rest
    (fun q ↦ Multiproof.SmallCaps.childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q)) Node.Asm.σlOfS

end Lvm6
