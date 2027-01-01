import Lvm6NodeSlots

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **What the circuit's relation gives at a node** (`x`, `q`), for the phases `Φ` and the readers. -/
def NodeFacts6 (dec : RecursionFast.Digest → ByteArray → List Lvm6.V.NV → Bool) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) : Prop :=
  ∃ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (ws : List Word) (N B : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K),
    -- the program, the guard's static facts, the relation
    Ti.Q = progQ6 Ti.lay ∧ Ti.Q.wf = true ∧ Ti.Q.twinsOk = true ∧ NoE3 Ti.Q Ti.lay ∧ Ti.Ok ∧
    ReaddOk Ti.Q (memTi Ti L pw p) ∧ TGoodE Ti L pw p ∧
    -- `childLink6`'s inputs
    QIn6 physicalPlan opensP17 lay6 ws (memTi Ti L pw p) ∧ ws.length = 2 ^ 16 ∧ GInj N ∧
    (ctxOf Ti.Q).cells .K ≤ N ∧ sbC + 2 ^ 16 ≤ N ∧
    (∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) ∧
    (memTi Ti L pw p).k sigI.flag = 1 ∧ SigKSin sigI (memTi Ti L pw p).k ∧
    SigBits sigI (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L pw p).k ∧
    (memTi Ti L pw p).k sigIl.flag = 1 ∧ SigKSinC sigIl (memTi Ti L pw p).k ∧
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.2.pa (memTi Ti L pw p).k ∧
    Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi Ti L pw p) ∧
    -- the PoW rows
    PowRowsHold Ti.lay (Ti.zOf L pw p.1 p.2) ∧
    -- the node's sponge rows and digest cells (CB-4)
    B ≤ 3072 ∧ Lvm.KG.OutRel 12 25 ks Yl ∧
    Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X) ∧
    B = Lvm.KSponge.nBlk (hashedLen6 P6) ∧
    (∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l)) ∧
    (∀ l < 4, (memTi Ti L pw p).k (sigI.md + l) = FK.ofBF64 (Yl l (B - 1))) ∧
    -- the decision
    dec (digAt (memTi Ti L pw p).k sigI.vk) (reassemble6 P6 (semanticTrace ws))
      (accOfV Multiproof.SmallCaps2.vS2 (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws)) = true ∧
    -- the readers
    digAt (memTi Ti L pw p).k sigI.vk = x.vk ∧ digAt (memTi Ti L pw p).k sigI.cL = x.c' ∧
    trOf q = physicalTrace ws ∧ σOf q = sigAt' (memTi Ti L pw p).k sigI.sg ∧
    σlOf q = sigAtP (memTi Ti L pw p).k sigIl.sg

end Lvm6.Node.Dep
