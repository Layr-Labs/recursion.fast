-- Node theorem at shape B (`M = 22`, zero Hotwire, zero mini-bus, `fallbackChild_acc` + `VSc6` + `VScU3`).
import Lvm6NodeBCopy
import Lvm6UnionBV

/-!
# The node theorem at shape B (`M = 22`)

Each copy `t` of a good shape-B stack is a P17 node step on its view `viewB t q` (header `x` for copy A,
`hdrBOf x p_B Φ_Q(p_B)` for copy B): `nodeFacts6_noTree` + `decAt_deployed` + `childOk_of_nodeFacts6` +
`fallbackChild_acc` + `fallbackVS_Φ6` + `VSc6_on` + `accV_mono3` give `Rel (accV (VScU3 VSB) vk) c (witOfB x q)`.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty
open Multiproof.SmallCaps
open Lvm.T (accV)
open Lvm6.QD (pwOf)

theorem childB_30 (q : Stack) :
    XB.childB q 30 = childFromPhysical (Lvm6.Node.Asm.trOfS (viewB 0 q)) (Lvm6.Node.Asm.σOfS (viewB 0 q)) :=
  childB_view (t := 0) (by norm_num) q

theorem childB_31 (q : Stack) :
    XB.childB q 31 = childFromPhysical (Lvm6.Node.Asm.trOfS (viewB 1 q)) (Lvm6.Node.Asm.σOfS (viewB 1 q)) :=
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

private theorem copyAcc_of_eq {lay : Lvm.Typed.Lay} {B : V.TyBase6} {P : V.PT}
    (e : B = Lvm6.Node.Ti.tyBaseOf lay P) (hB : V.staticOk6 B = true) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hS : SP.SGood6 q)
    (hW : WiringRelE B.Ti.Q B.Ti.lay
      (B.Ti.zOf L6 (pwOf B.Ti (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hacc : AccOkE B.Ti (V.accFix x)) :
    accV (fallbackVS (V.Φ6 B hB)) x.vk x.c'
      (childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q)) = true := by
  subst e
  have hr : Lvm6.Node.Asm.rest6 (Lvm6.Node.Ti.tyBaseOf lay P) hB x q := ⟨hS, hW, hacc⟩
  have hdec := Lvm6.Node.Asm.decAt_deployed lay P hB x q hb hx hr
  have hf := Lvm6.Node.Asm.nodeFacts6_noTree lay P hB
    (V.phasesV (V.inst6 (Lvm6.Node.Ti.tyBaseOf lay P) hB)) x q hb hr hdec
  obtain ⟨⟨ws, htr, hlc⟩, -⟩ := Lvm6.Node.Dep.childOk_of_nodeFacts6 hf
  have hfb := fallbackChild_acc hlc
  have hch : layeredChild ws (Lvm6.Node.Asm.σOfS q) =
      childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q) := by
    unfold layeredChild childFromPhysical
    rw [htr, canonicalOrder_semantic ws]
  rw [hch, V.fallbackVS_Φ6 (Lvm6.Node.Ti.tyBaseOf lay P) hB] at hfb
  exact hfb

/-- **A copy's `childFromPhysical` is accepted by `VSc6`** whenever `SGood6`, `WiringRelE`, and `AccOkE` hold. -/
theorem copyAcc_VSc6 (hB : V.staticOk6 V.base6 = true) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hS : SP.SGood6 q)
    (hW : WiringRelE V.base6.Ti.Q V.base6.Ti.lay
      (V.base6.Ti.zOf L6 (pwOf V.base6.Ti (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hacc : AccOkE V.base6.Ti (V.accFix x)) :
    accV Cert.VSc6 x.vk x.c' (childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q)) = true := by
  have hfb := copyAcc_of_eq (lay := Lvm6.Node.LayQ.layQ6) V.base6_eq hB x q hb hx hS hW hacc
  rwa [← Cert.VSc6_on hB] at hfb

/-- **The node theorem at shape B**: a good shape-B stack's witness satisfies the relation, for every `VSB`. -/
theorem nodeB (hB : V.staticOk6 V.base6 = true) (VSB : Lvm.T.SProg) (vk c : RecursionFast.Digest)
    (x : Hdr) (q : Stack) (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (hx : x.accIn.1.length = phiVarsE) (hg : Good_B x q) :
    Rel (accV (Cert.VScU3 VSB) vk) c (XB.witOfB x q) := by
  obtain ⟨pB, hlen, hS, hW, hA⟩ := hg
  have acc0 := copyAcc_VSc6 hB x (viewB 0 q) hb hx (sGood6_view hS (by norm_num))
    (wire_view hW (t := 0) (by norm_num)) hA
  have acc1 := copyAcc_VSc6 hB
    (PhB.hdrBOf x pB (PhiQE V.base6.Ti.Q V.base6.Ti.lay pB)) (viewB 1 q) ((b_hdrB _ _ _).trans hb)
    ((len_hdrB _ _ _).trans hlen) (sGood6_view hS (by norm_num)) (wire_view hW (t := 1) (by norm_num))
    (accOk_hdrB _ x pB hlen)
  have a0 := Cert.accV_mono3 VSB _ _ _ acc0
  have a1 := Cert.accV_mono3 VSB _ _ _ acc1
  rw [← childB_30, hvk] at a0
  rw [← childB_31, c_hdrB, vk_hdrB, hvk] at a1
  exact ⟨hc, a0, a1⟩

end Lvm6.NodeB
