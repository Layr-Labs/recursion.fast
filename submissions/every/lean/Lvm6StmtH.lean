-- New for every H(0) (Δ5 C1): the H(0) statements S1–S9 (S10 `PhasesFollowH` is in `Lvm6HeadH`), each the
-- leader's frozen statement with the child's H(0) format substituted. Prop-valued definitions: no proof here.
-- Δ6 swap: the leader modules named here as sources (`Lvm6NodeAsmG`, `Lvm6NodeFinal`) were removed in the swap.
import Lvm6HeadH
import Lvm6StmtQH
import Lvm6QKClaimH
import Lvm6NodeStmt
import Lvm6Stmt
import SmallCapsSignedChild
import SmallCapsReaderL
import SmallCapsLayerStaticH
import Lvm6NodeReaders
import Lvm6VTwF

/-!
# The H(0) statements (Δ5 C1; proofs are Δ6)

Each is a new `def … : Prop`, the H(0) version of a live leader statement; no leader statement changes.

* **S1 `LayerHHarStmt G`** (← `layer6G_har'`, `Lvm6QKLay`): the layer gadget re-executes `layer6H κ step` on
  `layerTapeH κ`'s lanes, from and to an H(0) carried claim (`ClaimRepH`, `LyS`).
* **S2 `LtToLyStmt`** (new): `ltToLy` keeps a represented `lt` claim represented, in the H(0) form.
* **S3 `TreeEndHHarStmt G`** (← `TreeEndHarStmt`, `Lvm6QKClaim`): the tree's input end on an H(0) carried claim.
* **S4 `TreeHarStmtH G`** (← `TreeHarStmt`, `Lvm6QKStmt`): the tree gadget re-executes `treeProgH κ` on
  `treeItemsH κ`.
* **S5 `TreeSpecStmtH κ`**, **`TreeBridgeStmtH`** (← `TreeSpecStmt`, `TreeBridgeStmt`, `Lvm6KStmt`): T2 for
  `treeProgH`, and its bridge to WP S's `Stmt.treeSpec` of the installed phase `treeProgS6H` (C1-r1:
  `κ ≤ 26`, the leader's `treeSpec` range).
* **S6 `Node.P6H`**, **`Node.ChildOkH`** (← `P6`, `ChildOk`, `Lvm6NodeStmt`): what the node circuit establishes
  about an H(0) child: its trace meets the H(0) plan, its grinds pass, `F6H` accepts on `accOfH`.
* **S7 `Node.Stmt.hdrOk_of_childHdr6H`**, **`Node.Stmt.isS_of_childHdr6H`** (← CA3's two open items).
* **S8 `layeredVSH`**, **`LayerChildOkH`** (← `layeredVS`, `LayerChildOk`, `SmallCapsSignedChild`): the H(0)
  child's decoder (`runSmallCapsFastL layoutH`) and the signed-trace form of `ChildOkH`.
* **S9 `NodeSound6VH`**, **`Stmt.node6VH`**, **`Stmt.hdrView_okVH`** (← `NodeSound6V`, `Stmt.node6V`,
  `Stmt.hdrView_okV`, `Lvm6Stmt`): T6 `node6` at the H(0) shape `P17H`.

The statement set closed (C1-r1):
* the H(0) child objects `canonicalOrderH`, `layeredChildH`, `childFromPhysicalH` (← `canonicalOrder`,
  `layeredChild`, `childFromPhysical`, `SmallCapsTraceOrder`, `SmallCapsSignedChild`) and the stack reader
  `Node.Asm.trOfSH` (← `trOfS`, `Lvm6NodeAsmG`);
* **S6′ `Node.Stmt.accV_of_childOkH`** (← `accV_of_childOk`, `Lvm6NodeChild`) and **S8′
  `Stmt.layeredChild_accH`** (← `layeredChild_acc`): the propositions joining `ChildOkH` and `LayerChildOkH` to the
  contract's `accV`;
* **S9′ `Stmt.node6VH_deployed inst rest`** (← `node6V_final`, `Lvm6NodeFinal`): `Stmt.node6VH` at its deployed
  arguments, V's typed, ring and opening phases at `inst` (`V.typedV`, `ringPhase6`, `V.whirV`: `phasesV`'s
  fields), the H(0) child read off the stack. `inst` is the H(0) guard's `inst6H B h` (C4); `rest` (the node's own
  sponge rows at `Bh`) is Δ6's `rest6H`, not yet written. Both stay parameters here, and S9′ stays unfrozen at its
  deployed arguments until `rest6H` is written and reviewed.
-/

set_option autoImplicit false

/-! ## S1–S5: moved, unchanged, to the leaf module `Lvm6StmtQH` (Δ6 cone; it imports no leader node module) -/


/-! ## S6, S7: what the node circuit establishes about an H(0) child -/

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q

/-- **The plan of the H(0) child proofs** (`planOfH P17H`, 3,294 entries). -/
abbrev P6H : List PE6 := planOfH P17H

/-- **S6, what the node circuit establishes about an H(0) child** (decoded trace `tr`, signature `σ`, statement `c`,
key `vk`), the H(0) program `prog6H typed ring whir` deciding. -/
structure ChildOkH (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)
    (vk c : Digest) (tr : Trace) (σ : Sig) : Prop where
  /-- The trace meets the H(0) plan for `c` (`Q_link`, CA-2). -/
  link : LinkOk6 P6H c tr
  /-- Its header passes `V_S`'s parse for `vk` and `c` (`Q_sig`'s header copy, CA-3). -/
  hdr : ChildHdr6 vk c tr
  /-- Every grind of the H(0) plan passes (the PoW range rows). -/
  pow : PowOK6 P6H tr
  /-- V1's H(0) decision on V1's H(0) transcript (the phase HARs along `prog6H`). -/
  dec : F6H typed ring whir P17H vk (reassemble6 P6H tr) (accOfH P17H (reassemble6 P6H tr) tr) = true
  /-- `σ` signs the trace's digest (`Q_sig` and CB's trace digest). -/
  sig : SigOk vk (traceDigest tr) σ = true

/-- **S7, CA3 open item 1 at H(0)**: on a trace linked to the H(0) plan, `ChildHdr6` is `V_S`'s header check on the
reassembled `HDR`. -/
def Stmt.hdrOk_of_childHdr6H : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P6H c tr → ChildHdr6 vk c tr →
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17H.logN) vk c ((reassemble6 P6H tr).extract 0 (hdrLen P17H)) = true

/-- **S7, CA3 open item 2 at H(0)**: the reassembled proof of a trace linked to the H(0) plan whose header passes
starts with `'S'`. -/
def Stmt.isS_of_childHdr6H : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P6H c tr → ChildHdr6 vk c tr → isS (reassemble6 P6H tr) = true

end Lvm6.Node

/-! ## S8: the H(0) child as the decoder and the signed trace see it -/

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Multiproof.Plan

/-- **S8, the H(0) child's verifier**: the decoder at `layoutH` (`runSmallCapsFastL`) over `toVH P17H`, deciding by
`F6H`. -/
def layeredVSH (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) : SProg := fun vk c =>
  runSmallCapsFastL layoutH (toVH P17H) (F6H typed ring whir P17H vk) vk c

/-- **S8, `ChildOkH` on the signed stream** `ws`: its size, link, header, grinds and decision on the semantic trace,
and the signature on the physical trace's digest. -/
structure LayerChildOkH (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)
    (vk c : Digest) (ws : List Word) (σ : Sig) : Prop where
  /-- The stream holds the H(0) signed plan's hashed bytes. -/
  size : hashedLen6 signedPlanH ≤ 8 * ws.length
  /-- The semantic trace meets the H(0) plan for `c`. -/
  link : LinkOk6 P6H c (semanticTraceH ws)
  /-- Its header passes `V_S`'s parse for `vk` and `c`. -/
  hdr : ChildHdr6 vk c (semanticTraceH ws)
  /-- Every grind of the H(0) plan passes. -/
  pow : PowOK6 P6H (semanticTraceH ws)
  /-- The H(0) decision on the reassembled proof and its decision reads. -/
  dec : F6H typed ring whir P17H vk (reassemble6 P6H (semanticTraceH ws))
    (accOfH P17H (reassemble6 P6H (semanticTraceH ws)) (semanticTraceH ws)) = true
  /-- `σ` signs the physical trace's digest. -/
  auth : SigOk vk (traceDigest (physicalTraceH ws)) σ = true

end Multiproof.SmallCaps

/-! ## S9: T6 `node6` at the H(0) shape -/

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters

/-- **S9, node soundness at H(0)**, key pinned: `NodeSound6V` with the H(0) shape's header facts (`HdrWF P17H`, which
reads only `logN` and `phiVars`, `P17`'s). -/
def NodeSound6VH (VS : SProg) (vk : Digest) (Good : Hdr → Stack → Prop) (child : Stack → Signed)
    (sigLeaf : Stack → Sig) : Prop :=
  ∀ c x q, HdrWF P17H x → stmtOk c x = true → x.vk = vk → Good x q →
    Rel (accV VS vk) c (witOf6 x q (child q) (sigLeaf q))

/-- **S9, the header bridge at H(0)**: a header the scheme accepts has a well-formed `P17H` view whose statement is
`c` and whose key is `vk`. -/
def Stmt.hdrView_okVH : Prop :=
  ∀ (vk c : Digest) (x : List UInt8), x.length = hdrLen P17H →
    V.hdrOkWith leafStmt nodeStmt (2 ^ P17H.logN) vk c ⟨x.toArray⟩ = true →
    HdrWF P17H (hdrView P17H x) ∧ stmtOk c (hdrView P17H x) = true ∧ (hdrView P17H x).vk = vk

/-- **S9, T6 `node6` at H(0), key pinned** (statement): at the H(0) shape `P17H`, for the circuit's relation `rest`
and readers of `STREAM`. -/
def Stmt.node6VH (VS : Shape → SProg) (rest : Hdr → Stack → Prop) (childOf : Stack → Signed)
    (sigLeafOf : Stack → Sig) : Prop :=
  ∀ vk, NodeSound6VH (VS P17H) vk (Good6 rest) childOf sigLeafOf

end Lvm6

/-! ## S6′, S8′, S9′: the H(0) child objects and the propositions joining them to `accV` (C1-r1) -/

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Multiproof.Plan

/-- **The H(0) canonical order of a physical trace** (`canonicalOrder` over the H(0) plan and `toSignedH`). -/
noncomputable def canonicalOrderH (tr : Trace) : Trace := toCanonical planP17H.length toSignedH tr

/-- **The H(0) child as `Rel` sees it** (`layeredChild` at H(0)): the fallback encoding of the reassembled semantic
trace, the physical trace and `σ`. -/
noncomputable def layeredChildH (ws : List Word) (σ : Sig) : Signed :=
  ⟨encodeFallback (reassemble6 P6H (semanticTraceH ws)) (semanticTraceH ws), physicalTraceH ws, σ⟩

/-- **The H(0) child from its physical trace** (`childFromPhysical` at H(0)). -/
noncomputable def childFromPhysicalH (tr : Trace) (σ : Sig) : Signed :=
  let canonical := canonicalOrderH tr
  ⟨encodeFallback (reassemble6 P6H canonical) canonical, tr, σ⟩

/-- **S8′, the H(0) child is accepted** (statement; `layeredChild_acc` at H(0)): an H(0) child on the signed stream
`ws` is accepted by `layeredVSH`, as the contract's `accV` reads it. -/
def Stmt.layeredChild_accH : Prop :=
  ∀ (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (vk c : Digest) (ws : List Word)
    (σ : Sig), LayerChildOkH typed ring whir vk c ws σ →
      accV (layeredVSH typed ring whir) vk c (layeredChildH ws σ) = true

end Multiproof.SmallCaps

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q

/-- **S6′, an H(0) child is accepted by V1's H(0) front** (statement; `accV_of_childOk` at H(0)). -/
def Stmt.accV_of_childOkH : Prop :=
  ∀ (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (vk c : Digest) (tr : Trace)
    (σ : Sig), ChildOkH typed ring whir vk c tr σ →
      accV (VSasmH typed ring whir P17H) vk c ⟨reassemble6 P6H tr, tr, σ⟩ = true

end Lvm6.Node

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps Multiproof.Plan RecursionFast Lvm6.Q Lvm.Replay

/-- **The H(0) child's trace read off a stack** (`trOfS` over the H(0) physical plan). -/
def trOfSH (q : Stack) : Trace := decode6 physicalPlanH (wsS q)

end Lvm6.Node.Asm

namespace Lvm6.V

open RecursionFast LeanVM.Protocol.Compile

/-- V's typed phase at an instance map (`phasesV`'s typed field). -/
noncomputable def typedV (inst : Hdr → Ty.TyInst6) : Shape → Hdr → VerifierProgram (List StackClaim6) :=
  fun sh x ↦ Ty.typedPhase6 sh (inst x)

/-- V's opening phase (`phasesV`'s field). -/
noncomputable def whirV : Shape → StackClaim6 → VerifierProgram Bool := fun _ cl ↦ Whir.whirP cl

end Lvm6.V

namespace Lvm6

open RecursionFast Lvm.T

/-- **S9′, T6 `node6` at H(0) at its deployed arguments** (statement; `node6V_final` at H(0)): `Stmt.node6VH` with
the H(0) child's verifier at V's phases for the instance map `inst`, the H(0) child read off the stack's `STREAM`
slot and `σ_leaf` as stored. `inst` is the H(0) guard's `inst6H` (C4); `rest` is Δ6's `rest6H` (not yet written). -/
def Stmt.node6VH_deployed (inst : Hdr → Ty.TyInst6) (rest : Hdr → Stack → Prop) : Prop :=
  Stmt.node6VH (fun _ ↦ Multiproof.SmallCaps.layeredVSH (V.typedV inst) ringPhase6 V.whirV) rest
    (fun q ↦ Multiproof.SmallCaps.childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q)) Node.Asm.σlOfS

end Lvm6
