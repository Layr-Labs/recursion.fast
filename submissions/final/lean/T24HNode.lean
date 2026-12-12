/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the node extraction of
  the T24 shape-B branch (PR #78's `NodeB.nodeB`, `VB.hdrB_of_ok`, `CompactB.extractB_compact` and `KBcompactG` at
  T24), stated over one named premise: Codex's per-copy node soundness `CopyAcc24`.

  * `CopyIn24`, **`CopyAcc24`**: PR #78's `Node.Asm.copyAcc` at T24 as a proposition: a copy header `y` (`b = 1`,
    43 coordinates) and a copy stack `v` with the T24 node's sponge relation `SGood24`, its wiring relation at the
    header's public words `pwOf Ti (hdrBytes y)`, the `hbus` premise of `readdOk_of_chk24` (so `ReaddOk`) and
    `AccOkE` give `accV (VSc24N Ti P) y.vk y.c' (signedChild24 v)`. To be proved by the G3 child-certificate owner
    (the `TGoodE`-free form of `nodeSound24_native`'s child step).
  * `witOfB24`: the T24 shape-B witness: the node of `c'` and `leafStmt h n` with the two copies' T24 children
    `signedChild24 (viewB24 t q)`.
  * **`nodeB24`**, `hdrB_of_ok24`, **`extractB_compact24`**: an accepted T24 shape-B history's candidate is a
    witness of `Rel (accV (VScU3T24 Ti P) vk)` (`capInB24` from `ok₂24` itself).
  * **`KBfinal24`**: `KBcompact24` into `Rel (accV (VScU3T24 Ti P) vk)`, ε = 0, εB = εI6.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HUnion
import G3R24Read

set_option autoImplicit false

namespace Lvm6.NodeB.T24H

open RecursionFast LeanVM.Parameters Lvm Lvm.FS Lvm.T Lvm6.Ty Lvm6.Node.Mb
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Node.T24 (seedBlocks24 capTaus24 mbTOf24 streamIdx24 recOff24)
open Lvm6.V.T24B (capInB24)
open Lvm6.Ty.TInst6 (comCell)
open scoped NNReal ENNReal

/-- The per-copy facts the T24 shape-B branch establishes (PR #78's `copyAcc` inputs at T24). -/
def CopyIn24 (Ti : TInst6) (Pm : MbPar) (wa wv : ℕ → ℕ) (y : Hdr) (v : Stack) : Prop :=
  y.b = 1 ∧ y.accIn.1.length = phiVarsE ∧ SP.SGood24 v ∧
    WiringRelE Ti.Q Ti.lay (Ti.zOf L6 (QD.pwOf Ti (hdrBytes y))
      (PhB.T24H.toPairB24 v).1 (PhB.T24H.toPairB24 v).2) ∧
    (∀ k (hk : k < capTaus24.length), ∀ z < 2 ^ capTaus24[k],
      ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
        comCell L6 (colOf 24 v) (colOf 18 fun n ↦ v (recOff24 + n)) false (alignW Pm capTaus24[k] (wa k) + z) =
          FK.toBF64 (FK.x ^ (Pm.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
        comCell L6 (colOf 24 v) (colOf 18 fun n ↦ v (recOff24 + n)) false (alignW Pm capTaus24[k] (wv k) + z) =
          comCell L6 (colOf 24 v) (colOf 18 fun n ↦ v (recOff24 + n)) false
            (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x')) ∧
    AccOkE Ti (V.accFix y)

/-- **The per-copy node soundness at T24** (PR #78's `copyAcc` at T24): the named premise of this module. -/
def CopyAcc24 (Ti : TInst6) (P : V.PT) (Pm : MbPar) (wa wv : ℕ → ℕ) : Prop :=
  ∀ (y : Hdr) (v : Stack), CopyIn24 Ti Pm wa wv y v →
    accV (V.T24N.VSc24N Ti P) y.vk y.c' (Cert.signedChild24 v) = true

/-- **The T24 shape-B witness of a stack**: the node of `c'` (copy A) and `leafStmt h n` (copy B), with the copies'
T24 children. -/
def witOfB24 (x : Hdr) (q : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (Cert.signedChild24 (viewB24 0 q)) (Cert.signedChild24 (viewB24 1 q))

theorem pw0_24 (Ti : TInst6) (x : Hdr) (pB : List E2) :
    PhB.pwOfB Ti (V.T24B.iBfast24 Ti x).pwA ((V.T24B.iBfast24 Ti x).pwB pB) pB 0 = QD.pwOf Ti (hdrBytes x) := by
  simp only [PhB.pwOfB, V.T24B.iBfast24, if_true]
  rw [Cert.pwOfW_eq, Cert.pwOfA_toArray]

theorem pw1_24 (Ti : TInst6) (x : Hdr) (pB : List E2) :
    PhB.pwOfB Ti (V.T24B.iBfast24 Ti x).pwA ((V.T24B.iBfast24 Ti x).pwB pB) pB 1 =
      QD.pwOf Ti (hdrBytes (PhB.hdrBOf x pB (PhiQE Ti.Q Ti.lay pB))) := by
  simp only [PhB.pwOfB, one_ne_zero, if_false, V.T24B.iBfast24]
  rw [Cert.pwOfW_eq, Cert.pwOfA_toArray]

/-- **The node theorem at T24 shape B** (PR #78's `NodeB.nodeB`), over `CopyAcc24`. -/
theorem nodeB24 (Ti : TInst6) (P : V.PT) (Pm : MbPar) (wa wv : ℕ → ℕ) (hacc : CopyAcc24 Ti P Pm wa wv)
    (hT : Ti.mbT = mbTOf24 Pm wa wv) (hsb : Pm.sb = Lvm6.Node.Dep.sbC) (hG : capInB24 Ti = true)
    (vk c : Digest) (x : Hdr) {h : List Ev} (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE) (hE : VB.T24H.ExtB (V.T24B.iBfast24 Ti x) h) :
    Rel (accV (V.T24B.VScU3T24 Ti P) vk) c (witOfB24 x (X.pick6 Whir.IDB h)) := by
  obtain ⟨q, -, hpick, pB, hlen, hA, hcp⟩ := extB24_copies hE Pm wa wv hT hsb hG
  rw [hpick]
  obtain ⟨hs0, hw0, hb0⟩ := hcp 0 (by norm_num)
  obtain ⟨hs1, hw1, hb1⟩ := hcp 1 (by norm_num)
  rw [pw0_24] at hw0
  rw [pw1_24] at hw1
  have a0 := hacc x (viewB24 0 q) ⟨hb, hx, hs0, hw0, hb0, hA⟩
  have a1 := hacc (PhB.hdrBOf x pB (PhiQE Ti.Q Ti.lay pB)) (viewB24 1 q)
    ⟨(b_hdrB _ _ _).trans hb, (len_hdrB _ _ _).trans hlen, hs1, hw1, hb1, accOk_hdrB Ti x pB hlen⟩
  have a0' := Cert.T24H.accV_mono3_24 Ti P _ _ _ a0
  have a1' := Cert.T24H.accV_mono3_24 Ti P _ _ _ a1
  rw [hvk] at a0'
  rw [c_hdrB, vk_hdrB, hvk] at a1'
  unfold witOfB24
  rw [RecursionFast.Rel]
  exact ⟨hc, a0', a1'⟩

private theorem nodeStmt_of_hdr24 (h : Hdr) (hb : h.b = 1) :
    stmtOf h = nodeStmt h.c' (leafStmt h.h h.n.toNat) := by
  have hne : h.b ≠ 0 := fun he => (by decide : (1 : UInt64) ≠ 0) (hb.symm.trans he)
  simp only [stmtOf, if_neg hne, leafStmtF_eq, nodeStmtF_eq]

private theorem stmtOk_eq24 (h : Hdr) (c : Digest) (ok : stmtOk c h = true) : c = stmtOf h := by
  unfold stmtOk at ok
  exact of_decide_eq_true (p := c = stmtOf h) ok

private theorem hdrView_nodeBit24 (sh : Shape) (x : List UInt8)
    (h : (Lvm.u64At ⟨x.toArray⟩ 8 == 1) = true) : (hdrView sh x).b = 1 := by
  change rdU64 x 8 = 1
  exact (rdU64_eq_one x 8).mpr (Nat.eq_of_beq_eq_true h)

/-- **What the T24 header check gives** (PR #78's `hdrB_of_ok` at `ok₂24`): `capInB24`, a node header of statement
`c`, key `vk`, 43 point coordinates. -/
theorem hdrB_of_ok24 {Ti : TInst6} {vk c : Digest} {x : List UInt8} (hok : VB.R11F.ok₂24 Ti vk c x = true) :
    capInB24 Ti = true ∧ (hdrView P17B x).b = 1 ∧
      c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk = vk ∧ (hdrView P17B x).accIn.1.length = phiVarsE := by
  unfold VB.R11F.ok₂24 at hok
  obtain ⟨hfields, hhdr⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨hcap, hb1⟩ := Bool.and_eq_true_iff.mp hfields
  unfold V.hdrOkWithM at hhdr
  obtain ⟨hwf, hst, hvk⟩ := hdrView_of_checks P17B vk c x hhdr
  have hb := hdrView_nodeBit24 P17B x hb1
  have hc := stmtOk_eq24 (hdrView P17B x) c hst
  exact ⟨hcap, hb, hc.trans (nodeStmt_of_hdr24 (hdrView P17B x) hb), hvk, hwf.pt_len⟩

/-- **The T24 shape-B extraction** (PR #78's `extractB_compact` at T24), over `CopyAcc24`. -/
theorem extractB_compact24 (Ti : TInst6) (P : V.PT) (Pm : MbPar) (wa wv : ℕ → ℕ) (hacc : CopyAcc24 Ti P Pm wa wv)
    (hT : Ti.mbT = mbTOf24 Pm wa wv) (hsb : Pm.sb = Lvm6.Node.Dep.sbC) (vk : Digest)
    {c : Digest} {x : List UInt8} {h : List Ev} (hok : VB.R11F.ok₂24 Ti vk c x = true)
    (hE : VB.T24H.ExtB (V.T24B.iBfast24 Ti (hdrView P17B x)) h) :
    Rel (accV (V.T24B.VScU3T24 Ti P) vk) c (witOfB24 (hdrView P17B x) (X.pick6 Whir.IDB h)) := by
  obtain ⟨hcap, hb, hc, hvk, hx⟩ := hdrB_of_ok24 hok
  exact nodeB24 Ti P Pm wa wv hacc hT hsb hcap vk c (hdrView P17B x) hc hvk hb hx hE

/-- **The T24 shape-B knowledge certificate into the final relation** (PR #78's `KBcompactG` at T24), over
`CopyAcc24` and the static facts. -/
noncomputable def KBfinal24 (Ti : TInst6) (P : V.PT) (Pm : MbPar) (wa wv : ℕ → ℕ) (hacc : CopyAcc24 Ti P Pm wa wv)
    (hT : Ti.mbT = mbTOf24 Pm wa wv) (hsb : Pm.sb = Lvm6.Node.Dep.sbC) (Φ : Phases) (vk : Digest)
    (hs : ∀ x : Hdr, PhB.StaticB (V.T24B.iBfast24 Ti x).Ti (V.T24B.iBfast24 Ti x).tabs (V.T24B.iBfast24 Ti x).acc) :
    KCert (Cert.schemeBU Φ vk (VB.R11F.P₂24 Ti) (VB.R11F.ok₂24 Ti vk)) (Rel (accV (V.T24B.VScU3T24 Ti P) vk)) :=
  VB.T24H.KBcompact24 Ti Φ vk hs (Rel (accV (V.T24B.VScU3T24 Ti P) vk))
    (fun _ x h ↦ witOfB24 (hdrView P17B x) (X.pick6 Whir.IDB h))
    (fun hok hE ↦ extractB_compact24 Ti P Pm wa wv hacc hT hsb vk hok hE)

end Lvm6.NodeB.T24H
