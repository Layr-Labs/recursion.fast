-- Per-copy facts of a good shape-B stack on copy `t`'s P17 view (`M = 22`, zero mini-bus, zero Hotwire):
-- `view_sOfB` and `childB_view` (each copy's child is `childFromPhysical (trOfS (viewB t q)) (σOfS (viewB t q))`).
import Lvm6NodeBGood
import Lvm6NodeFinal
import Lvm6XBOut

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty
open Multiproof.SmallCaps

theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) : o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

theorem view_sOfB {t : ℕ} (ht : t < 2) (q : Stack) : viewB t (PhB.sOfB (toPairB q)) = viewB t q := by
  funext w
  refine (viewB_eq_vB _ _ _).trans ((elim_congr fun i hv ↦ ?_).trans (viewB_eq_vB _ _ _).symm)
  show (colOf 22 q).values.getD i 0 = q i
  exact colOf_getD q (vB_lt ht hv)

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
    rw [e2, ← viewB_of_vB q (vB_rec t hj)]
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
