-- Wave 1A R-B node statements over `Lvm6NodeFactsAt`.
import Lvm6NodeFactsAt
import Lvm6HeadH
import Lvm6NodeSlotsH
import Lvm6NodeKSH
import Lvm6NodeBitsH
import Lvm6QLinkP17H
import SmallCapsLayerStaticH

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **What the circuit's relation gives at a Wave 1A node**. -/
def NodeFacts6H (inst : Hdr → Ty.TyInst6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool)
    (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) : Prop :=
  ∃ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (ws : List Word) (N B : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K),
    Ti.Q = progQ6H Ti.lay ∧ Ti.Q.wf = true ∧ Ti.Q.twinsOk = true ∧ NoE3 Ti.Q Ti.lay ∧ Ti.Ok ∧
    ReaddOk Ti.Q (memTi Ti L pw p) ∧ TGoodE Ti L pw p ∧
    QIn6 physicalPlanH opensP17H lay6 ws (memTi Ti L pw p) ∧ ws.length = 2 ^ 16 ∧ GInj N ∧
    (ctxOf Ti.Q).cells .K ≤ N ∧ sbC + 2 ^ 16 ≤ N ∧
    (∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) ∧
    (memTi Ti L pw p).k sigI.flag = 1 ∧ SigKSin sigI (memTi Ti L pw p).k ∧
    SigBits sigI (qsig6 sigI sigIl sbC (pSH Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L pw p).k ∧
    (memTi Ti L pw p).k sigIl.flag = 1 ∧ SigKSinC sigIl (memTi Ti L pw p).k ∧
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pSH Ti.lay ⟨nK, 0⟩)).1.2.pa (memTi Ti L pw p).k ∧
    Multiproof.Plan.ProjectedLinks physicalPlanH lay6 opensP17H (memTi Ti L pw p) ∧
    PowRowsHoldAt powAnsH Ti.lay (Ti.zOf L pw p.1 p.2) ∧
    B ≤ 3072 ∧ Lvm.KG.OutRel 12 25 ks Yl ∧
    Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X) ∧
    B = Lvm.KSponge.nBlk (hashedLen6 (planOfH P17H)) ∧
    (∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l)) ∧
    (∀ l < 4, (memTi Ti L pw p).k (sigI.md + l) = FK.ofBF64 (Yl l (B - 1))) ∧
    F6H inst whir P17H (digAt (memTi Ti L pw p).k sigI.vk) (reassemble6 (planOfH P17H) (semanticTraceH ws))
      (accOfH P17H (reassemble6 (planOfH P17H) (semanticTraceH ws)) (semanticTraceH ws)) = true ∧
    digAt (memTi Ti L pw p).k sigI.vk = x.vk ∧ digAt (memTi Ti L pw p).k sigI.cL = x.c' ∧
    trOf q = physicalTraceH ws ∧ σOf q = sigAt' (memTi Ti L pw p).k sigI.sg ∧
    σlOf q = sigAtP (memTi Ti L pw p).k sigIl.sg

def SlotsCoh6H : Prop :=
  SlotsCoh P17H sched6H (planOfH P17H) opensP17H pSH powAnsH (planOfH P17H) bitsSpecs6H SP.contRows6H KSAliasOkH

def PlanFacts6H : Prop :=
  PlanFacts (planOfH P17H) opensP17H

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

/-- **The Wave 1A decision `hdec`**. -/
def DecAtH (inst : Hdr → Ty.TyInst6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool) (B : TyBase6) (x : Hdr) (q : Stack) : Prop :=
  F6H inst whir P17H (digAt (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)).k sigI.vk)
    (reassemble6 (planOfH P17H) (semanticTraceH (wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)))))
    (accOfH P17H
      (reassemble6 (planOfH P17H) (semanticTraceH (wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)))))
      (semanticTraceH (wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q))))) = true

end Lvm6.Node.Asm

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

def schemeOfH (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape) (vk : Digest) :
    Lvm.FS.Scheme :=
  V.schemeP (toVH sh) vk (prog sh vk)

def Stmt.refines6H : Prop :=
  ∀ (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape),
      Refines (VSasmH inst whir sh) (schemeV (schemeOfH (prog6H inst whir) sh))

def Stmt.VS_queriesH : Prop :=
  ∀ (inst : Hdr → Ty.TyInst6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (vk c : Digest) (π : Proof) (H : ByteArray → Digest),
      ((VSasmH inst whir P17H vk c π).queries H).length ≤ P17H.qS

def Open6H (VS : Shape → SProg) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Prop :=
  Open6At P17H sched6H VS prog EX extX

def Stmt.vsasmH_whirAt : Prop :=
  ∀ inst : Hdr → Ty.TyInst6,
    VSasmH inst (fun _ cl ↦ Whir.whirP cl) P17H =
      VSasmH inst (whirAt Whir.whirP) P17H

end Lvm6
