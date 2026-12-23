import Lvm6NodeBReloc
import Lvm6PhBTySpec
import Lvm6PhBProg
import Lvm6NodeFinal
import Lvm6XBOut
import Lvm6UnionBV

section
-- Lvm6NodeBCopy
section
-- Lvm6NodeBGood
-- Shape B node relation `Good_B` (`M = 22`, zero Hotwire, zero mini-bus).

/-!
# `Good_B`: what a good shape-B stack satisfies (`M = 22`)

* `toPairB q`: the candidate pair of a B stack (`Column 22 × Column 16`).
* **`Good_B x q := ∃ pB, pB.length = phiVarsE ∧ SGoodD q ∧ TGoodB base6.Ti (pwAOf base6.Ti x) (pwBOf base6.Ti x pB) pB (toPairB q) ∧ AccOkA base6.Ti (accFix x)`**.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty

/-- **The candidate pair of a B stack** (`C_main` = the B stack, `2^22` words; `C_rec` unused, zero). -/
def toPairB (q : Stack) : Column 22 × Column 16 := (colOf 22 q, colOf 16 fun _ ↦ 0)

/-- **The node relation of a shape-B stack** at header `x`. -/
def Good_B (x : Hdr) (q : Stack) : Prop :=
  ∃ pB : List E2, pB.length = phiVarsE ∧ SPB.SGoodD q ∧
    PhB.TGoodB V.base6.Ti (PhB.pwAOf V.base6.Ti x) (PhB.pwBOf V.base6.Ti x pB) pB (toPairB q) ∧
    PhB.AccOkA V.base6.Ti (V.accFix x)

end Lvm6.NodeB

end

-- Per-copy facts of a good shape-B stack on copy `t`'s P17 view (`M = 22`, zero mini-bus, zero Hotwire):
-- `view_sOfB` and `childB_view` (each copy's child is `childFromPhysical (trOfS (viewB t q)) (σOfS (viewB t q))`).

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty
open Multiproof.SmallCaps

theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) : o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

/-- `sOfB (toPairB q)` is `q` on the B stack. -/
theorem sOfB_toPairB_lt (q : Stack) {i : ℕ} (hi : i < 2 ^ 22) : PhB.sOfB (toPairB q) i = q i := by
  show (colOf 22 q).values.getD i 0 = q i
  exact colOf_getD q hi

/-- The logical stack of `sOfB (toPairB q)` is `q`'s on the B stack. -/
theorem dupS_sOfB (q : Stack) {i : ℕ} (hi : i < 2 ^ 22) :
    Dup.dupS (PhB.sOfB (toPairB q)) i = Dup.dupS q i :=
  Dup.dupS_congr_lt (fun _ hj ↦ sOfB_toPairB_lt q hj) hi

/-- `yOfB` of the logical stack reads the B stack only. -/
theorem yOfB_sOfB (q : Stack) {l x : ℕ} (hl : l < 25) (hx : x < 2 ^ 13) :
    SPB.yOfB (Dup.dupS (PhB.sOfB (toPairB q))) l x = SPB.yOfB (Dup.dupS q) l x := by
  have e1 := dupS_sOfB q (i := x + 1 + 2 ^ 13 * l) (by omega)
  have e2 := dupS_sOfB q (i := x + 2 ^ 13 * (200 + l)) (by omega)
  have e3 := dupS_sOfB q (i := 17 * (x % 4096 + 1) + l + 2 ^ 16 * SPB.streamSlotB (x / 4096))
    (by unfold SPB.streamSlotB; split_ifs <;> omega)
  unfold SPB.yOfB SPB.mOfB
  rw [e1, e2, e3]

theorem view_sOfB {t : ℕ} (ht : t < 2) (q : Stack) : viewB t (PhB.sOfB (toPairB q)) = viewB t q := by
  funext w
  by_cases hv : yVirtW w
  · obtain ⟨h4a, h4b, -⟩ := hv
    have h1 : ¬(2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12) := by omega
    have h2 : ¬(2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10) := by omega
    have h3 : ¬(45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16) := by omega
    have h4 : 2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12 := ⟨h4a, h4b⟩
    unfold viewB
    simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
    exact yOfB_sOfB q (Nat.div_lt_of_lt_mul (by omega))
      (by have := Nat.mod_lt (w - (2 ^ 21 + 224 * 2 ^ 12)) (show 0 < 2 ^ 12 by norm_num); omega)
  rw [viewB_eq_vB_add_wViewB _ _ hv, viewB_eq_vB_add_wViewB _ _ hv]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine elim_congr fun i hv ↦ ?_
    show (colOf 22 q).values.getD i 0 = q i
    exact colOf_getD q (vB_lt ht hv)
  · unfold wViewB
    split_ifs with h
    · refine elim_congr fun j _ ↦ ?_
      unfold wBit
      have hlt : 42 * 2 ^ 16 + (w - 3 * 2 ^ 20) % 2 ^ 16 < 2 ^ 22 := by
        have := Nat.mod_lt (w - 3 * 2 ^ 20) (show 0 < 2 ^ 16 by norm_num)
        omega
      have hq : PhB.sOfB (toPairB q) (42 * 2 ^ 16 + (w - 3 * 2 ^ 20) % 2 ^ 16) =
          q (42 * 2 ^ 16 + (w - 3 * 2 ^ 20) % 2 ^ 16) :=
        colOf_getD q hlt
      rw [hq]
    · rfl

/-- **Child `t` of a shape-B stack is `childFromPhysical` of copy `t`'s view.** -/
theorem childB_view {t : ℕ} (ht : t < 2) (q : Stack) :
    XB.childB q (SPB.streamSlotB t) =
      childFromPhysical (Lvm6.Node.Asm.trOfS (viewB t q)) (Lvm6.Node.Asm.σOfS (viewB t q)) := by
  rw [← storedLeft_stack (viewB t q)]
  have hw : ∀ j < 2 ^ 16, Lvm6.X.stW q (SPB.streamSlotB t * XB.halfStrideB + j) = Lvm6.Cert.Ws (viewB t q) j := by
    intro j hj
    unfold Lvm6.Cert.Ws Lvm6.X.stW
    have e2 : SPB.streamSlotB t * XB.halfStrideB + j = stB t j := by
      unfold stB XB.halfStrideB; ring
    rw [e2, ← viewB_rec t q hj]
  have hs : Lvm6.X.sigOf (Lvm6.X.stW q) (SPB.streamSlotB t * XB.halfStrideB + 31 * 2 ^ 11) =
      Lvm6.Node.Asm.σOfS (viewB t q) := by
    rw [← Lvm6.Cert.sigOf_child (viewB t q)]
    refine Lvm6.X.sigOf_congr fun j hj ↦ ?_
    have e := hw (31 * 2 ^ 11 + j) (by omega)
    rw [← Nat.add_assoc] at e
    simpa only [Lvm6.Cert.Ws, Lvm6.X.stW, Nat.add_assoc] using e
  have hraw : Lvm6.X.readTrace6 Lvm6.X.lensD (fun j ↦ Lvm6.X.stW q (SPB.streamSlotB t * XB.halfStrideB + physicalWord j)) =
      Lvm6.X.readTrace6 Lvm6.X.lensD (fun j ↦ Lvm6.Cert.Ws (viewB t q) (physicalWord j)) := by
    refine Lvm6.X.readTrace6_congr Lvm6.X.lensD fun j hj ↦ hw _ ?_
    exact physicalWord_bounds (size := 2 ^ 16) (j := j) (by decide) (by rw [Lvm6.X.lanesD] at hj; omega)
  have hphys : Lvm6.X.readTrace6 physicalLens (fun j ↦ Lvm6.X.stW q (SPB.streamSlotB t * XB.halfStrideB + j)) =
      Lvm6.X.readTrace6 physicalLens (Lvm6.Cert.Ws (viewB t q)) := by
    refine Lvm6.X.readTrace6_congr physicalLens fun j hj ↦ hw _ ?_
    rw [physicalLens_size] at hj; omega
  unfold XB.childB storedLeft
  simp only [hraw, hphys, hs]

end Lvm6.NodeB

end

-- Node theorem at shape B (`M = 22`, zero Hotwire, zero mini-bus, `fallbackChild_acc` + `VSc6` + `VScU3`).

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
