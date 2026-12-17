-- Node theorem at shape B (`A3b`: `M = 21` / `M_32 = 22`, zero `p_B`, Copy 0 `P17` `VSc6` + Copy 1 `Pure-Leaf_16` `VLeaf`, `VScU4`).
import Lvm6NodeBCopy
import Lvm6UnionBV

/-!
# The node theorem at shape B (`A3b`, `M = 21` / `M_32 = 22`)

* Copy 0 (`P17`): `viewB 0 (unpackStack32 q32)` satisfies `SGood6`, `WiringRelE` at `V.base6.Ti`, and `AccOkE`,
  giving `accV VSc6 x.vk x.c' (childB0 q32) = true` → `accV (VScU4 VSB)`.
* Copy 1 (`Pure-Leaf_16`): `viewB 1 (unpackStack32 q32)` satisfies `SGoodLeaf` and `WiringRelE` at `tiLeaf`,
  giving `accV VLeaf x.vk (leafStmt x.h x.n) (childB1 q32) = true` → `accV (VScU4 VSB)` (zero `p_B`, zero `K_2`).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Multiproof.SmallCaps
open Lvm.T (accV)
open Lvm6.QD (pwOf)

/-- Copy 0's wiring relation on `viewB 0 (unpackStack32 q32)`, from `TGoodB`. -/
theorem wire_view0 {Ti0 Ti1 : TInst6} {pwA pwB : ℕ → FK} {q32 : Stack}
    (hW : PhB.TGoodB Ti0 Ti1 pwA pwB (PhB.toPairBS q32)) :
    WiringRelE Ti0.Q Ti0.lay
      (Ti0.zOf L6 pwA (toPair (viewB 0 (unpackStack32 q32))).1 (toPair (viewB 0 (unpackStack32 q32))).2) := by
  have h := hW.1
  unfold PhB.zzB PhB.tiOfB PhB.pwOfB PhB.pOfB at h
  simp only [↓reduceIte] at h
  rwa [view_sOfB (t := 0) (by norm_num) q32] at h

/-- Copy 1's wiring relation on `viewB 1 (unpackStack32 q32)`, from `TGoodB`. -/
theorem wire_view1 {Ti0 Ti1 : TInst6} {pwA pwB : ℕ → FK} {q32 : Stack}
    (hW : PhB.TGoodB Ti0 Ti1 pwA pwB (PhB.toPairBS q32)) :
    WiringRelE Ti1.Q Ti1.lay
      (Ti1.zOf L6 pwB (toPair (viewB 1 (unpackStack32 q32))).1 (toPair (viewB 1 (unpackStack32 q32))).2) := by
  have h := hW.2
  unfold PhB.zzB PhB.tiOfB PhB.pwOfB PhB.pOfB at h
  simp only [Nat.one_ne_zero, ↓reduceIte] at h
  rwa [view_sOfB (t := 1) (by norm_num) q32] at h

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

/-- **Copy 0's `childFromPhysical` is accepted by `VSc6`** whenever `SGood6`, `WiringRelE`, and `AccOkE` hold. -/
theorem copyAcc_VSc6 (hB : V.staticOk6 V.base6 = true) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hx : x.accIn.1.length = phiVarsE)
    (hS : SP.SGood6 q)
    (hW : WiringRelE V.base6.Ti.Q V.base6.Ti.lay
      (V.base6.Ti.zOf L6 (pwOf V.base6.Ti (hdrBytes x)) (toPair q).1 (toPair q).2))
    (hacc : AccOkE V.base6.Ti (V.accFix x)) :
    accV Cert.VSc6 x.vk x.c' (childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q)) = true := by
  have hfb := copyAcc_of_eq (lay := Lvm6.Node.LayQ.layQ6) V.base6_eq hB x q hb hx hS hW hacc
  rwa [← Cert.VSc6_on hB] at hfb

/-- **The node theorem at shape B (`A3b`)**: a good `GF(2^32)` shape-B stack's witness satisfies the 3-format relation,
for every `VSB` (Copy 0 `P17` via `VSc6`, Copy 1 `Pure-Leaf_16` via `VLeaf`, zero `p_B`). -/
theorem nodeB (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true)
    (VSB : Lvm.T.SProg) (vk c : RecursionFast.Digest)
    (x : Hdr) (q32 : Stack) (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (hx : x.accIn.1.length = phiVarsE) (hg : Good_B x q32) :
    Rel (accV (Cert.VScU4 VSB) vk) c (XB.witOfB x q32) := by
  obtain ⟨hS, hW, hA⟩ := hg
  have acc0 := copyAcc_VSc6 hB x (viewB 0 (unpackStack32 q32)) hb hx (sGood6_view0 hS) (wire_view0 hW) hA
  have acc1 := Lvm6.Leaf.Asm.copyAcc_VLeaf hG x (viewB 1 (unpackStack32 q32)) hb (sGoodLeaf_view1 hS) (wire_view1 hW)
  have a0 := Cert.accV_mono4_P17 VSB _ _ _ acc0
  have a1 := Cert.accV_mono4_Leaf VSB _ _ _ acc1
  rw [← childB0_view, hvk] at a0
  rw [← childB1_view, hvk] at a1
  exact ⟨hc, a0, a1⟩

end Lvm6.NodeB
