-- New for every H(0) (Δ6 R-B, statements only): the H(0) node statements over the generic R-B templates
-- (`Lvm6NodeFactsAt`): `NodeFacts6H`, `DecAtH`, the H(0) slot coherence `SlotsCoh6H`, the H(0) compiled scheme
-- `schemeOfH` with `Stmt.refines6H`, `Stmt.VS_queriesH`, `Open6H`, and link 7 at H(0) `Stmt.vsasmH_whirAt`.
-- Prop-valued definitions: no proof here. Additive: no existing definition changes. RB-r1: `SlotsCoh6H` binds the
-- H(0) openings, `Q_sig`'s pointer and `BITS` classes. R-B2: `ProgTie6H` moved to `Lvm6NodeStmtRBH` (this module no
-- longer reads the layout data); the H(0) instances `PlanFacts6H`, `LeafCopy6H` of the generic theorem's
-- per-instance hypotheses. Proofs: `Lvm6NodeFactsPfH`.
-- Δ6 swap: the leader modules named here as sources (`Lvm6NodeAsm`) were removed in the swap.
import Lvm6NodeFactsAt
import Lvm6HeadH
import Lvm6NodeSlotsH
import Lvm6NodeKSH
import Lvm6NodeBitsH
import Lvm6QLinkP17H
import SmallCapsLayerStaticH

/-!
# The H(0) node statements (Δ6 R-B)

Each is the leader's object with the H(0) child substituted: the node program `progQ6H`, `Q_sig`'s pointer `pSH`,
the plan `planOfH P17H` (3,294 entries; `P6H` in `Lvm6StmtH`), the openings `opensP17H`, the physical plan
`physicalPlanH`, the PoW answers `powAnsH`, the decision `F6H … P17H` and its reads `accOfH P17H`, the traces
`semanticTraceH`, `physicalTraceH`, the schedule `sched6H` (`toVH`).

* **`NodeFacts6H typed ring whir`** (← `NodeFacts6`, `Lvm6NodeFacts`): what the circuit's relation gives at an H(0)
  node; `NodeFactsAt` at the H(0) slots (`nodeFacts6H_at`).
* **`Asm.DecAtH typed ring whir`** (← `DecAt`, `Lvm6NodeAsm`): the decision `hdec` at H(0).
* **`SlotsCoh6H`** (statement): the H(0) guard's slots (`StaticOk6At powAnsH (planOfH P17H) bitsSpecs6H …
  KSAliasOkH`), `SGood6H`'s rows (`contRows6H`), the openings `opensP17H` and `Q_sig`'s pointer `pSH` agree with
  the H(0) child plan of `P17H` under `sched6H`.
* **`PlanFacts6H`**, **`LeafCopy6H`** (statements, R-B2): the H(0) child plan's static facts (`planOfH P17H`,
  `opensP17H`) and `progQ6H`'s `σ_leaf` copy, the per-instance hypotheses of `Asm.Stmt.nodeFactsG` at H(0).
* **`schemeOfH`** (← `schemeOf`): the compiled scheme of the H(0) schedule. `schemeOf prog P17H` is not it: its read
  widths are `sched6 P17H`'s.
* **`Stmt.refines6H`** (← `refines6_asm`'s statement): `VSasmH` refines `schemeOfH (prog6H …)` at every shape.
* **`Stmt.VS_queriesH`** (← `queries_VSasm`): `VSasmH` asks at most `P17H.qS = 3,294` queries at `P17H`.
* **`Open6H`** (← `Open6`): the certificate's six obligations at `P17H` and `sched6H` (`Open6At`).
* **`Stmt.vsasmH_whirAt`** (← link 7, `VSasm_whirAtD`): at `P17H`, `VSasmH` with V's opening is `VSasmH` with the
  certificate's shape-keyed opening (`phasesWH`'s).

S9′ closed at the deployed H(0) base (`Stmt.node6VH_final`) is in `Lvm6NodeStmtRBH`: it names `Lvm6StmtH`'s S9′.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **What the circuit's relation gives at an H(0) node** (`x`, `q`; `NodeFacts6` at H(0)), for the H(0) decision of
the phases `typed`, `ring`, `whir` and the readers. -/
def NodeFacts6H (typed : Lvm6.Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool)
    (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) : Prop :=
  ∃ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (ws : List Word) (N B : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K),
    -- the H(0) program, the guard's static facts, the relation
    Ti.Q = progQ6H Ti.lay ∧ Ti.Q.wf = true ∧ Ti.Q.twinsOk = true ∧ NoE3 Ti.Q Ti.lay ∧ Ti.Ok ∧
    ReaddOk Ti.Q (memTi Ti L pw p) ∧ TGoodE Ti L pw p ∧
    -- `childLink6`'s inputs over the H(0) physical plan and openings
    QIn6 physicalPlanH opensP17H lay6 ws (memTi Ti L pw p) ∧ ws.length = 2 ^ 16 ∧ GInj N ∧
    (ctxOf Ti.Q).cells .K ≤ N ∧ sbC + 2 ^ 16 ≤ N ∧
    (∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) ∧
    (memTi Ti L pw p).k sigI.flag = 1 ∧ SigKSin sigI (memTi Ti L pw p).k ∧
    SigBits sigI (qsig6 sigI sigIl sbC (pSH Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L pw p).k ∧
    (memTi Ti L pw p).k sigIl.flag = 1 ∧ SigKSinC sigIl (memTi Ti L pw p).k ∧
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pSH Ti.lay ⟨nK, 0⟩)).1.2.pa (memTi Ti L pw p).k ∧
    Multiproof.Plan.ProjectedLinks physicalPlanH lay6 opensP17H (memTi Ti L pw p) ∧
    -- the PoW rows of the H(0) plan's answers
    PowRowsHoldAt powAnsH Ti.lay (Ti.zOf L pw p.1 p.2) ∧
    -- the node's sponge rows and digest cells over the H(0) child trace's blocks
    B ≤ 3072 ∧ Lvm.KG.OutRel 12 25 ks Yl ∧
    Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X) ∧
    B = Lvm.KSponge.nBlk (hashedLen6 (planOfH P17H)) ∧
    (∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l)) ∧
    (∀ l < 4, (memTi Ti L pw p).k (sigI.md + l) = FK.ofBF64 (Yl l (B - 1))) ∧
    -- the H(0) decision
    F6H typed ring whir P17H (digAt (memTi Ti L pw p).k sigI.vk) (reassemble6 (planOfH P17H) (semanticTraceH ws))
      (accOfH P17H (reassemble6 (planOfH P17H) (semanticTraceH ws)) (semanticTraceH ws)) = true ∧
    -- the readers
    digAt (memTi Ti L pw p).k sigI.vk = x.vk ∧ digAt (memTi Ti L pw p).k sigI.cL = x.c' ∧
    trOf q = physicalTraceH ws ∧ σOf q = sigAt' (memTi Ti L pw p).k sigI.sg ∧
    σlOf q = sigAtP (memTi Ti L pw p).k sigIl.sg

/-- **R-B, the H(0) slots agree** (statement): the H(0) guard's slots and the H(0) sponge rows are the H(0) child
plan's, `planOfH P17H` = the plan of `sched6H P17H`, `opensP17H` = its openings, its PoW answers `powAnsH`, the
`BITS` classes `bitsSpecs6H` = the template's at `opensP17H`, the plan, `physicalPlanH` and `pSH lay ⟨nK, 0⟩`,
its `2,967` blocks (rows `contRows6H`), and `KSAliasOkH` puts the digest at block `2,966`. -/
def SlotsCoh6H : Prop :=
  SlotsCoh P17H sched6H (planOfH P17H) opensP17H pSH powAnsH (planOfH P17H) bitsSpecs6H SP.contRows6H KSAliasOkH

/-- **R-B2, the H(0) child plan's static facts** (statement): `PlanFacts` at `planOfH P17H` and `opensP17H`. -/
def PlanFacts6H : Prop :=
  PlanFacts (planOfH P17H) opensP17H

/-- **R-B2, the H(0) program copies `σ_leaf`** (statement): `LeafCopy` at `progQ6H`. -/
def LeafCopy6H : Prop :=
  LeafCopy progQ6H

end Lvm6.Node.Dep

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay Lvm.QSig
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (toPair L6)
open Lvm6.Node.Dep
open Lvm6.V (TyBase6)

/-- **The H(0) decision `hdec`** (`DecAt` at H(0)): `F6H` at `P17H` on the H(0) plan's reassembly of the H(0)
semantic trace, with `accOfH`'s reads, at the memory of the pair `toPair q` with the header's public words. -/
def DecAtH (typed : Lvm6.Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool) (B : TyBase6) (x : Hdr) (q : Stack) : Prop :=
  F6H typed ring whir P17H (digAt (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)).k sigI.vk)
    (reassemble6 (planOfH P17H) (semanticTraceH (wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)))))
    (accOfH P17H
      (reassemble6 (planOfH P17H) (semanticTraceH (wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)))))
      (semanticTraceH (wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q))))) = true

end Lvm6.Node.Asm

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The H(0) compiled scheme** of `prog` (`schemeOf` at H(0)): V1's specified scheme of the H(0) schedule
`toVH sh` with `P := prog sh vk`. -/
def schemeOfH (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape) (vk : Digest) :
    Lvm.FS.Scheme :=
  V.schemeP (toVH sh) vk (prog sh vk)

/-- **R-B, T7 `refines6` at H(0)** (statement; `refines6_asm` at H(0)): for all phases, `VSasmH` refines the H(0)
scheme of `prog6H` at every shape. -/
def Stmt.refines6H : Prop :=
  ∀ (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape),
      Refines (VSasmH typed ring whir sh) (schemeV (schemeOfH (prog6H typed ring whir) sh))

/-- **R-B, `VS_queries` at H(0)** (statement; `queries_VSasm` at H(0)): for all phases, `VSasmH` at `P17H` asks at
most `P17H.qS = 3,294` queries, on every proof and oracle. Proved (`VS_queriesH_holds`); off the ship's path since
R-C route (b), which bounds the wire verifier by `qVlvm` (`Stmt.layered_queriesH`). -/
def Stmt.VS_queriesH : Prop :=
  ∀ (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (vk c : Digest) (π : Proof) (H : ByteArray → Digest),
      ((VSasmH typed ring whir P17H vk c π).queries H).length ≤ P17H.qS

/-- **The certificate's six obligations at H(0)** (`Open6` at H(0)): `Open6At` at the shape `P17H` and the H(0)
schedule `sched6H`. -/
def Open6H (VS : Shape → SProg) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Prop :=
  Open6At P17H sched6H VS prog EX extX

/-- **R-B, link 7 at H(0)** (statement; `VSasm_whirAtD` at H(0)): for every instance map, `VSasmH` at `P17H` with
V's typed phase and opening (S9′'s `V.typedV`, `V.whirV`) is `VSasmH` with the certificate's shape-keyed opening
`whirAt whirP` (`phasesWH`'s). -/
def Stmt.vsasmH_whirAt : Prop :=
  ∀ inst : Hdr → Ty.TyInst6,
    VSasmH (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl ↦ Whir.whirP cl) P17H =
      VSasmH (fun sh x ↦ Ty.typedPhase6 sh (inst x)) ringPhase6 (whirAt Whir.whirP) P17H

end Lvm6
