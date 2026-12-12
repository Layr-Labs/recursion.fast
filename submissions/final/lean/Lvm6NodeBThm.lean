-- New for H6 (shape B, helper L1d): the node theorem at shape B. Each copy `t` of a good shape-B stack is a P17 node
-- step on its view `viewB t q` (header `x` for copy A, `hdrBOf x p_B Φ_Q(p_B)` for copy B): `NodeFacts6` and the
-- decision by copies of `nodeFacts6_deployed`/`decAt_deployed` with the table-free instance (`noMb`) and `ReaddOk`
-- supplied directly (`readdView`), then `accV_of_childOk` and `VSc6 = VSasm` (`VSc6_asm`).
import Lvm6NodeBCopy
import Lvm6UnionAsm
import Lvm6UnionBV

/-!
# The node theorem at shape B

* `childOk_of_facts`: `NodeFacts6 ⇒ ChildOk` (`node6V_Q`'s core).
* `nodeFactsCopy`, `decAtCopy`: `nodeFacts6_deployed`/`decAt_deployed` with the wiring relation, `ReaddOk` and the
  sponge relation as separate inputs (no mini-bus relation on the view).
* `copyAcc`: such a copy's child is accepted by `VSasm (Φ6 B h) P17`.
* **`nodeB`**: `staticOk6 base6`, `capInB`, the header facts (`c = nodeStmt x.c' (leafStmt x.h x.n)`, `x.vk = vk`,
  `x.b = 1`, `|x.accIn.1| = phiVarsE`) and `Good_B x q` ⟹ `Rel (accV (VScU3 VSB) vk) c (witOfB x q)`, every `VSB`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **`NodeFacts6` gives the child** (`node6V_Q`'s core). -/
theorem childOk_of_facts {Φ : Phases} {trOf : Stack → Trace} {σOf σlOf : Stack → Sig} {x : Hdr} {q : Stack}
    (h : NodeFacts6 Φ trOf σOf σlOf x q) : ChildOk Φ x.vk x.c' (trOf q) (σOf q) := by
  obtain ⟨Ti, L, hτ, pw, p, ws, N, B, ks, Yl, Mx, X, hQ, hwf, htw, hE3, hok, hrd, hg, hin, hwl, hinj, hN, hNs,
    hinj', hfl, hks, hbits, hfl', hksL, hbitsL, hrows, hB, hout, hlink, hBL, hM, hmd, hdec, hvk, hcL, htr, hσ,
    -⟩ := h
  have hQ' : Ti.Q = Lvm.VF.toProgramF nK 0 (famQ6 Ti.lay) := hQ
  have hOk : OkAt (ctxOf Ti.Q) (memTi Ti L pw p) (famQ6 Ti.lay) ⟨nK, 0⟩ :=
    segs_of_tgoodE (famQ6 Ti.lay) nK 0 Ti L hτ pw p hQ' hwf htw hE3 hok hrd hg
  have hl := famQ6_link hOk hin hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have hpow : PowLanes6 P6 ws := powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) hl.2.1.size hwl.le
  have hco := childOk_of_node (Φ := Φ) (I := sigI) ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩ hB hout hlink hBL hM
    hmd hpow hdec
  rw [hvk, hcL, ← htr, ← hσ] at hco
  exact hco

end Lvm6.Node.Dep

namespace Lvm6.Node.Asm

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6 WiringRelE AccOkE)
open Lvm6.Node.Dep Lvm6.Node.Mb
open Lvm6.Node.Ti (tyBaseOf tiOfL tiOfL_τ tiOf6)
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 inst6 phasesV)
open Lvm6.NodeB (noMb noMb_τ tgoodE_noMb)
open Lvm.T (accV)
open LeanVM.Parameters

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

section Copy

variable (lay : Lay) (P : Lvm6.V.PT) (h : staticOk6 (tyBaseOf lay P) = true)
include h

/-- **`NodeFacts6` of a copy**: `nodeFacts6_deployed` with the wiring relation, `ReaddOk` and the sponge relation
as inputs (the instance's `TGoodE` is the table-free one's). -/
theorem nodeFactsCopy (Φ : Phases) (x : Hdr) (q : Stack) (hb : x.b = 1) (hS : SP.SGood6 q)
    (hW : WiringRelE (tiOfL lay).Q (tiOfL lay).lay
      ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hrd : ReaddOk (tiOfL lay).Q (memTi (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q)))
    (hdec : DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q := by
  have hS6 := staticOk6_ok h
  have hok : (noMb (tiOfL lay)).Ok := ⟨hS6.lay, hS6.one⟩
  have hg := tgoodE_noMb (tiOfL lay) (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) hW
  have hrow : ∀ blk ∈ (tiOfL lay).lay.aux, ∀ r ∈ blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (noMb (tiOfL lay)) L6 (noMb_τ _ _) _ (toPair q) hok hS6.node.grd.noE3 hg hblk
  have hfl := flag_cell hS6.node.pub L6 x (toPair q) hb
  obtain ⟨htr, hσ, hσl⟩ := readers6 h (pwOf (tiOfL lay) (hdrBytes x)) q
  have hσl' := hσl.trans (sigLeaf_of_tgoodE (noMb (tiOfL lay)) L6 (noMb_τ _ _) _ (toPair q) rfl hS6.node.grd.wf
    hS6.node.grd.twinsOk hS6.node.grd.noE3 hok hrd hg hfl).symm
  exact nodeFacts6_of_cells Φ trOfS σOfS σlOfS x q hb (noMb (tiOfL lay)) L6 (noMb_τ _ _) (toPair q)
    (max ((ctxOf (tiOfL lay).Q).cells .K) (sbC + 2 ^ 18)) (SP.spOf q) (SP.yOf q) (SP.mOf q) (SP.xOf q)
    rfl hS6.node.grd.wf hS6.node.grd.twinsOk hS6.node.grd.noE3 hok hrd hg (ginj6 hS6.asm) (le_max_left _ _)
    (le_max_right _ _) pow_inj1024 hS6.node.pow hS6.node.cst hS6.node.pub (ksAlias6 h _ q)
    (posBits6_of hS6.node.bits hrow) (sigBits6P hS6.node.bits hrow) (sigBitsC6P hS6.node.bits hrow)
    (outRel6 hS) (spongeLink6 hS) (hM6 h _ q) hdec (key_cells hS6.node.pub L6 x (toPair q))
    (cp_cells hS6.node.pub L6 x (toPair q)) htr hσ hσl'

/-- **The decision of a copy**: `decAt_deployed` with the wiring relation, `ReaddOk`, the sponge relation and the
accumulator as inputs. -/
theorem decAtCopy (x : Hdr) (q : Stack) (hb : x.b = 1) (hx : x.accIn.1.length = Ty.phiVarsE) (hS : SP.SGood6 q)
    (hW : WiringRelE (tiOfL lay).Q (tiOfL lay).lay
      ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hrd : ReaddOk (tiOfL lay).Q (memTi (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q)))
    (hacc : AccOkE (tiOfL lay) (V.accFix x)) :
    DecAt (phasesV (inst6 (tyBaseOf lay P) h)) (tyBaseOf lay P) x q := by
  have hS6 := staticOk6_ok h
  have hok : (noMb (tiOfL lay)).Ok := ⟨hS6.lay, hS6.one⟩
  have hA := hS6.asm
  have hg := tgoodE_noMb (tiOfL lay) (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) hW
  have hrow : ∀ blk ∈ (tiOfL lay).lay.aux, ∀ r ∈ blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (noMb (tiOfL lay)) L6 (noMb_τ _ _) _ (toPair q) hok hS6.node.grd.noE3 hg hblk
  have hQ' : (noMb (tiOfL lay)).Q = Lvm.VF.toProgramF nK 0 (famQ6 (tiOfL lay).lay) := rfl
  have hOk := segs_of_tgoodE (famQ6 (tiOfL lay).lay) nK 0 (noMb (tiOfL lay)) L6 (noMb_τ _ _) _ (toPair q) hQ'
    hS6.node.grd.wf hS6.node.grd.twinsOk hS6.node.grd.noE3 hok hrd hg
  set M := memTi (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) with hMdef
  have hfl : M.k (pbC + 1) = 1 := flag_cell hS6.node.pub L6 x (toPair q) hb
  have hgate : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [hfl]
    rfl
  have hks := sigKS_of_alias (outRel6 hS) (spongeLink6 hS) (ksAlias6 h (pwOf (tiOfL lay) (hdrBytes x)) q)
  have hin : QIn6 P6 opensP17 lay6 (wsOf M) M :=
    ⟨hfl, fun j hj ↦ (laneK_wsOf M hj).symm, fun _ hx ↦ qlt_of_cst hS6.node.cst _ hx,
      posBits6_of hS6.node.bits hrow⟩
  exact Fin.dec_of_node_deployed h rfl hOk hin (wsOf_length M) (ginj6 hA) (le_max_left _ _) (le_max_right _ _)
    pow_inj1024 hfl hks.1 (sigBits6P hS6.node.bits hrow) hfl hks.2 (sigBitsC6P hS6.node.bits hrow)
    (powRowsHold_of_tgoodE (noMb (tiOfL lay)) L6 (noMb_τ _ _) _ (toPair q) hok hS6.node.grd.noE3 hg hS6.node.pow)
    hx hacc (Fin.outShape_n6 hOk hgate) (mbT_tyBaseOf lay P)

end Copy

/-- **A copy's child is accepted** by `VSasm (Φ6 B h) P17`, at a deployed base `B = tiOf6 P`. -/
theorem copyAcc (P : Lvm6.V.PT) {B : TyBase6} (e : B = tiOf6 P) (h : staticOk6 B = true) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hx : x.accIn.1.length = Ty.phiVarsE) (hS : SP.SGood6 q)
    (hW : WiringRelE B.Ti.Q B.Ti.lay (B.Ti.zOf L6 (pwOf B.Ti (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hrd : ReaddOk B.Ti.Q (memTi B.Ti L6 (pwOf B.Ti (hdrBytes x)) (toPair q)))
    (hacc : AccOkE B.Ti (V.accFix x)) :
    accV (VSasm (V.Φ6 B h) P17) x.vk x.c' (childOf6 trOfS σOfS q) = true := by
  subst e
  have hf := nodeFactsCopy Lvm6.Node.LayQ.layQ6 P h (phasesV (inst6 _ h)) x q hb hS hW hrd
    (decAtCopy Lvm6.Node.LayQ.layQ6 P h x q hb hx hS hW hrd hacc)
  have hacc' := accV_of_childOk (childOk_of_facts hf)
  rwa [V.VSasm_Φ6] at hacc'

end Lvm6.Node.Asm

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.PhBTab
open Lvm.T (accV)
open Lvm6.QD (pwOf)

theorem childB_15 (q : Stack) :
    XB.childB q 15 = Lvm6.Node.childOf6 Lvm6.Node.Asm.trOfS Lvm6.Node.Asm.σOfS (viewB 0 q) :=
  childB_view (t := 0) (by norm_num) q

theorem childB_24 (q : Stack) :
    XB.childB q 24 = Lvm6.Node.childOf6 Lvm6.Node.Asm.trOfS Lvm6.Node.Asm.σOfS (viewB 1 q) :=
  childB_view (t := 1) (by norm_num) q

/-- Copy `t`'s wiring relation on its view, from `TGoodB`'s. -/
theorem wire_view {pwA : ℕ → FK} {pwB : E2 → ℕ → FK} {pB : List E2} {q : Stack}
    (hW : ∀ t < 2, WiringRelE V.base6.Ti.Q V.base6.Ti.lay (PhB.zzB V.base6.Ti pwA pwB pB (toPairB q) t))
    {t : ℕ} (ht : t < 2) :
    WiringRelE V.base6.Ti.Q V.base6.Ti.lay (V.base6.Ti.zOf L6 (PhB.pwOfB V.base6.Ti pwA pwB pB t)
      (toPair (viewB t q)).1 (toPair (viewB t q)).2) := by
  have := hW t ht
  unfold PhB.zzB PhB.pOfB at this
  rwa [view_sOfB ht] at this

theorem accOk_hdrB (Ti : TInst6) (x : Hdr) (pB : List E2) (hlen : pB.length = phiVarsE) :
    AccOkE Ti (V.accFix (PhB.hdrBOf x pB (PhiQE Ti.Q Ti.lay pB))) := by
  unfold AccOkE V.accFix PhB.hdrBOf
  dsimp only
  rw [← hlen, List.take_left]

theorem c_hdrB (x : Hdr) (pB : List E2) (y : E2) : (PhB.hdrBOf x pB y).c' = leafStmt x.h x.n.toNat := by
  unfold PhB.hdrBOf; dsimp only; rw [leafStmtF_eq]

theorem vk_hdrB (x : Hdr) (pB : List E2) (y : E2) : (PhB.hdrBOf x pB y).vk = x.vk := rfl
theorem b_hdrB (x : Hdr) (pB : List E2) (y : E2) : (PhB.hdrBOf x pB y).b = x.b := rfl
theorem len_hdrB (x : Hdr) (pB : List E2) (y : E2) : (PhB.hdrBOf x pB y).accIn.1.length = pB.length := rfl

/-- **The node theorem at shape B**: a good shape-B stack's witness satisfies the relation, for every `VSB`
(children are `'S'` proofs of shape `P17`, accepted by `VSc6`). -/
theorem nodeB (hB : V.staticOk6 V.base6 = true) (hG : capInB = true) (VSB : Lvm.T.SProg) (vk c : RecursionFast.Digest)
    (x : Hdr) (q : Stack) (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (hx : x.accIn.1.length = phiVarsE) (hg : Good_B x q) :
    Rel (accV (Cert.VScU3 VSB) vk) c (XB.witOfB x q) := by
  obtain ⟨pB, hlen, hS, ⟨hW, hM⟩, hA⟩ := hg
  -- copy A
  have acc0 := Lvm6.Node.Asm.copyAcc V.phiP6 V.base6_eq hB x (viewB 0 q) hb hx (sGood6_view hS (by norm_num))
    (wire_view hW (t := 0) (by norm_num)) (readdView hB hG (by norm_num) _ q (wire_view hW (t := 0) (by norm_num)) hM)
    hA
  -- copy B
  have acc1 := Lvm6.Node.Asm.copyAcc V.phiP6 V.base6_eq hB
    (PhB.hdrBOf x pB (PhiQE V.base6.Ti.Q V.base6.Ti.lay pB)) (viewB 1 q) ((b_hdrB _ _ _).trans hb)
    ((len_hdrB _ _ _).trans hlen) (sGood6_view hS (by norm_num)) (wire_view hW (t := 1) (by norm_num))
    (readdView hB hG (by norm_num) _ q (wire_view hW (t := 1) (by norm_num)) hM) (accOk_hdrB _ x pB hlen)
  rw [← Cert.VSc6_asm hB] at acc0 acc1
  have a0 := Cert.accV_mono3 VSB _ _ _ acc0
  have a1 := Cert.accV_mono3 VSB _ _ _ acc1
  rw [← childB_15, hvk] at a0
  rw [← childB_24, c_hdrB, vk_hdrB, hvk] at a1
  exact ⟨hc, a0, a1⟩

end Lvm6.NodeB
