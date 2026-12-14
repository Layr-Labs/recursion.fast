-- One arithmetic implication feeds both the direct step and each terminal copy.
-- Adapted from #140 G3CopyAcc24 and G3C24NodeCert.
import R16Half
import R16Driver
import R16K
import R16End
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
namespace Lvm6.H19
open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty Lvm6.Node.R14
open Lvm6.Node Deploy Terminal Linked
open Lvm6.Subfield32.Snd (ExtB GoodPB)
open Lvm6.Subfield32.Deployed (IDB)
open LeanVM.Protocol.Compile (Ev)
attribute [local irreducible] P6T24 progMbT24 Cert.trace24

noncomputable def cells (d : Payload) (x : Hdr) (q : Stack) :=
  Node.memTi d.ti L6 (pwOf d.ti (Lvm6.hdrBytes x)) (toPair24 q)
def Routed (d : Payload) (x : Hdr) (q : Stack) :=
  WiringRelE d.ti.Q d.lay (d.ti.zOf L6 (pwOf d.ti (Lvm6.hdrBytes x)) (toPair24 q).1 (toPair24 q).2)
def Rows (d : Payload) (x : Hdr) (q : Stack) :=
  OkAt (ctxOf d.ti.Q) (cells d x q) (famQ24 d.lay d.ti.mbT) ⟨nK,0⟩

def CheckRows (d : Payload) : Prop :=
  ∀ (x : Hdr) (q : Stack), x.b = 1 → x.accIn.1.length = phiVarsE → AccOkE d.ti (V.accFix x) →
    Rows d x q → QIn6 P6T24 opens24 lay6 (wsOf (cells d x q)) (cells d x q) →
    PowLanes6 P6T24 (wsOf (cells d x q)) → LinkOk6 P6T24 x.c' (Cert.trace24 q) →
    ChildHdr6 x.vk x.c' (Cert.trace24 q) →
    finish (data d) (Fold.eval d) P17T24 (Cert.signedChild24 q).π
      (driverAcc24 (Cert.signedChild24 q).π (Cert.trace24 q)) = true

variable {d : Payload}

theorem accepted_copy (h : baseOK d = true) (check : CheckRows d)
    (x : Hdr) (q : Stack) (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hs : SP.SGood24 q) (hw : Routed d x q) (ho : Rows d x q) (ha : AccOkE d.ti (V.accFix x)) :
    accV (verify d) x.vk x.c' (Cert.signedChild24 q) = true := by
  have hg := (bound d h).1
  obtain ⟨hin,hpow,hl,hh,hsig,hpw⟩ := copyLinked24 d.lay d.pt hg x q hb hs hw ho
  have hdec := check x q hb hx ha ho hin hpow hl hh
  apply accV_of_link24 (F := finish (data d) (Fold.eval d) P17T24)
    (isS_of_childHdr24 hl hh) hl (hdrOk_of_childHdr24 hl hh) hpw hdec
  · exact (X.childFits24 q).1
  · exact hsig

theorem node (h : baseOK d = true) (check : CheckRows d) :
    NodeSound (verify d) (instanceOf d h) := by
  have hg := (bound d h).1
  intro vk c x q hwf hok hvk good
  obtain ⟨htree,hs,ht⟩ := good
  rcases hwf.b_le with hb | hb
  · have hc : c = stmtOf x := of_decide_eq_true hok
    rw [witOf6, ite_eq_left hb]
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound htree, hc, stmtOf, ite_eq_left hb, leafStmtF_eq, hwf.n_eq]
    rfl
  · subst vk
    have hp : (instanceOf d h x).pw = pwOf d.ti (Lvm6.hdrBytes x) := by
      change Cert.pwOfW (QD.pubBase d.ti) (Lvm6.hdrBytes x).toArray = _
      rw [Cert.pwOfW_eq, Cert.pwOfA_toArray]
    have ht' : TGoodE d.ti L6 (typedBusFacts_progMbT24 d.lay).depth
        (pwOf d.ti (Lvm6.hdrBytes x)) (toPair24 q) := hp ▸ ht.1
    have rows := nodeRows24 d.lay d.pt hg _ q ht'
    have hsl := (nodeLinked24 d.lay d.pt hg x q hb hs ht').2.2.2.1
    have hchild := accepted_copy h check x q hb hwf.pt_len hs ht'.1 rows ht.2
    have hc : c = stmtOf x := of_decide_eq_true hok
    have hb0 : x.b ≠ 0 := by rw [hb]; decide
    rw [witOf6, ite_eq_right hb0]
    have hR : Rel (accV (verify d) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
      refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
      rw [length_blocksOfAt, treeOk_sound htree, hwf.n_eq]
      rfl
    refine ⟨?_,hchild,?_⟩
    · rw [hc, stmtOf, ite_eq_right hb0, leafStmtF_eq, nodeStmtF_eq]
    · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
      refine ⟨⟨⟨⟨?_,by simp⟩,by simp⟩,hsl⟩,?_⟩
      · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
        norm_num
      · rw [V_encode _ hR]
        rfl

theorem terminal_rel (ho : actual = some d) (h : Fold.valid d = true) (check : CheckRows d)
    (vk c : Digest) (x : Hdr) {l : List Ev}
    (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE) (he : ExtB (Fold.specInst d x) l) :
    Rel (accV (verify d) vk) c (terminalWit x (X.pick6 IDB l)) := by
  let q := X.pick6 IDB l
  obtain ⟨p,hlen,⟨hs,⟨ht,hw⟩,ha⟩,rows⟩ := selected_rows ho h he
  have wires (t : ℕ) (ht : t < 2) :
      WiringRelE d.ti.Q d.lay (d.ti.zOf L6
        (PhB.pwOfB d.ti (PhB.pwAOf d.ti x) (PhB.pwBOf d.ti x p) p t)
        (toPair24 (view page t q)).1 (toPair24 (view page t q)).2) := by
    have w := hw.1 t ht
    unfold PhB.zzB PhB.pOfB PhB.viewB at w
    have e : view page t (PhB.sOfB (PhB.toPairBS q)) = view page t q := view_sOfB page ht q
    rw [e] at w
    exact w
  let y := PhB.hdrBOf x p (PhiQE d.ti.Q d.ti.lay p)
  have hy : y.accIn.1.length = phiVarsE := hlen
  have hb' : AccOkE d.ti (V.accFix y) := by rw [Node.Hdr.accFix_eq y hy]; rfl
  have g := (Fold.parts h).1
  have a := accepted_copy g check x (view page 0 q) hb hx
    (sGood24_view hs (by decide)) (wires 0 (by decide)) (rows 0 (by decide)) ha
  have b := accepted_copy g check y (view page 1 q) hb hy
    (sGood24_view hs (by decide)) (wires 1 (by decide)) (rows 1 (by decide)) hb'
  change accV (verify d) x.vk (leafStmtF x.h x.n.toNat) _ = true at b
  rw [leafStmtF_eq] at b
  subst vk
  rw [terminalWit, RecursionFast.Rel]
  exact ⟨hc,a,b⟩

#print axioms accepted_copy
#print axioms node
#print axioms terminal_rel
end Lvm6.H19
