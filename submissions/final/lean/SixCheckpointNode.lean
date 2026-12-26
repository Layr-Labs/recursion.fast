import SixCheckpointTyped
import Lvm6NodeBThm

set_option autoImplicit false

namespace Lvm6.KBB.Six
open RecursionFast Lvm LeanVM.Protocol LeanVM.Protocol.KeccakGkr LeanVM.Parameters Lvm6.Ty
open Multiproof.SmallCaps Lvm6.NodeB Lvm6.SPB Lvm6.KsH Lvm6.SP Lvm6.PhB
open Lvm.T (accV)
open Lvm6.QD (pwOf)

def ioGood (q : Stack) : Prop :=
  Lvm.KG.OutRel 13 25 (Dup.dupS q) (yOfB (Dup.dupS q)) ∧ LinkRelB (Dup.dupS q)

theorem viewIO_of {q : Stack} (h : ioGood q) {t : ℕ} (ht : t < 2) :
    Lvm.KG.OutRel 12 25 (SP.spOf (viewB t q)) (SP.yOf (viewB t q)) ∧ SP.LinkRel (viewB t q) := by
  obtain ⟨ho,hl0⟩ := h
  have hl : Lvm.KG.SpongeLink 13 contRowsB (spOfB (Dup.dupS q)) (fun i l ↦ yOfB (Dup.dupS q) l i)
      (msgH 12 10 (mOfB q) (xOfB q)) := by
    have h' := hl0
    rw [LinkRelB, mOfB_dup, xOfB_dup] at h'
    exact h'
  constructor
  · -- `OutRel 12 25 (spOf (viewB t q)) (yOf (viewB t q))`
    intro l hl' x hx
    rw [yOf_view t q hl' hx, view_inState q (t := t) (m := 0) (by norm_num) hx]
    exact ho l hl' (x + 2 ^ 12 * t) (by omega)
  · -- `LinkRel (viewB t q)`
    have hhalf := spongeLink_half 12 10 (by norm_num) contRows6 contRows6_bounds (spOfB (Dup.dupS q))
      (fun i l ↦ yOfB (Dup.dupS q) l i) (mOfB q) (xOfB q) hl t ht
    intro i hi l hl'
    have e := hhalf i hi l hl'
    rw [spOf_view_in t q hi hl', e]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with hm
      · exact (yOf_view t q hl' (by have := contRows6_bounds i hm; omega)).symm
      · rfl
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hs
        · exact (mOf_view t q hs h17).symm
        · exact (xOf_view t q (by omega) h17).symm
      · rfl

theorem viewIO {q : Stack} (h : spongeGood q) {t : ℕ} (ht : t < 2) :
    Lvm.KG.OutRel 12 25 (SP.spOf (viewB t q)) (SP.yOf (viewB t q)) ∧ SP.LinkRel (viewB t q) := viewIO_of h.2 ht

private theorem copyAcceptIO {lay : Lvm.Typed.Lay} {B : V.TyBase6} {P : V.PT}
    (e : B = Lvm6.Node.Ti.tyBaseOf lay P) (hB : V.staticOk6 B = true) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hS : (Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) ∧ SP.LinkRel q))
    (hW : WiringRelE B.Ti.Q B.Ti.lay
      (B.Ti.zOf L6 (pwOf B.Ti (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hacc : AccOkE B.Ti (V.accFix x)) :
    accV (fallbackVS (V.Φ6 B hB)) x.vk x.c'
      (childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q)) = true := by
  subst e
  have hr : Lvm6.Node.Asm.restIO (Lvm6.Node.Ti.tyBaseOf lay P) hB x q := ⟨hS, hW, hacc⟩
  have hdec := Lvm6.Node.Asm.decAt_io lay P hB x q hb hx hr
  have hf := Lvm6.Node.Asm.nodeFacts6_io lay P hB
    (V.phasesV (V.inst6 (Lvm6.Node.Ti.tyBaseOf lay P) hB)) x q hb hr hdec
  obtain ⟨⟨ws, htr, hlc⟩, -⟩ := Lvm6.Node.Dep.childOk_of_nodeFacts6 hf
  have hfb := fallbackChild_acc hlc
  have hch : layeredChild ws (Lvm6.Node.Asm.σOfS q) =
      childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q) := by
    unfold layeredChild childFromPhysical
    rw [htr, canonicalOrder_semantic ws]
  rw [hch, V.fallbackVS_Φ6 (Lvm6.Node.Ti.tyBaseOf lay P) hB] at hfb
  exact hfb

/-- The stored signed child passes its certified verifier. -/
theorem copyAccept (hB : V.staticOk6 V.base6 = true) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hS : (Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) ∧ SP.LinkRel q))
    (hW : WiringRelE V.base6.Ti.Q V.base6.Ti.lay
      (V.base6.Ti.zOf L6 (pwOf V.base6.Ti (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hacc : AccOkE V.base6.Ti (V.accFix x)) :
    accV Cert.VSc6 x.vk x.c' (childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q)) = true := by
  have hfb := copyAcceptIO (lay := Lvm6.Node.LayQ.layQ6) V.base6_eq hB x q hb hx hS hW hacc
  rwa [← Cert.VSc6_on hB] at hfb


private theorem accAtA (Ti : TInst6) (x : Hdr) (p : List E2)
    (hlen : p.length = phiVarsE) (hy : x.accIn.2 = PhiQE Ti.Q Ti.lay p) :
    AccOkE Ti (V.accFix (hdrAOf x p)) := by
  unfold AccOkE V.accFix hdrAOf
  dsimp only
  rw [← hlen, List.take_left]
  exact hy.symm

private theorem accAtB (Ti : TInst6) (x : Hdr) (p : List E2) (y : E2)
    (hlen : p.length = phiVarsE) (hy : y = PhiQE Ti.Q Ti.lay p) :
    AccOkE Ti (V.accFix (hdrBOf x p y)) := by
  rw [hy]
  exact accOk_hdrB Ti x p hlen


theorem nodeIO {x : Hdr} {q : Stack} {yB : E2} (hB : V.staticOk6 V.base6 = true) (VSB : Lvm.T.SProg)
    (vk c : RecursionFast.Digest) (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (hsp : ioGood q) (hty : childRelation V.base6.Ti x yB q) :
    Rel (accV (Cert.VScU3 VSB) vk) c (XB.witOfB x q) := by
  obtain ⟨hw,ha,hy⟩ := hty
  let a := hdrAOf x (accPtOf 0 q)
  let b := hdrBOf x (accPtOf 1 q) yB
  have accA := accAtA V.base6.Ti x (accPtOf 0 q) (accPtOf_length 0 q) ha
  have accB := accAtB V.base6.Ti x (accPtOf 1 q) yB (accPtOf_length 1 q) hy
  have hwa := wire_view (pwA := pwAq V.base6.Ti x q) (pwB := fun _ ↦ pwBq V.base6.Ti x yB q)
    (pB := []) (q := q) hw (t := 0) (by norm_num)
  have hwb := wire_view (pwA := pwAq V.base6.Ti x q) (pwB := fun _ ↦ pwBq V.base6.Ti x yB q)
    (pB := []) (q := q) hw (t := 1) (by norm_num)
  have ca := copyAccept hB a (viewB 0 q) hb (accPtOf_length 0 q) (viewIO_of hsp (by norm_num)) hwa accA
  have cb := copyAccept hB b (viewB 1 q) hb (accPtOf_length 1 q) (viewIO_of hsp (by norm_num)) hwb accB
  have aa := Cert.accV_mono3 VSB _ _ _ ca
  have ab := Cert.accV_mono3 VSB _ _ _ cb
  change accV _ x.vk x.c' _ = true at aa
  change accV _ x.vk b.c' _ = true at ab
  rw [← childB_30,hvk] at aa
  rw [← childB_31,show b.c' = leafStmt x.h x.n.toNat from c_hdrB ..,hvk] at ab
  exact ⟨hc,aa,ab⟩

theorem node {x : Hdr} {q : Stack} {yB : E2} (hB : V.staticOk6 V.base6 = true) (VSB : Lvm.T.SProg)
    (vk c : RecursionFast.Digest) (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (hsp : spongeGood q) (hty : childRelation V.base6.Ti x yB q) :
    Rel (accV (Cert.VScU3 VSB) vk) c (XB.witOfB x q) :=
  nodeIO hB VSB vk c hc hvk hb hsp.2 hty

end Lvm6.KBB.Six
