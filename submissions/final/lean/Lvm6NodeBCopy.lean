-- Per-copy facts of a good shape-B stack on copy `t`'s P17 view (`M = 22`, zero mini-bus, zero Hotwire):
-- `view_sOfB` and `childB_view` (each copy's child is `childFromPhysical (trOfS (viewB t q)) (σOfS (viewB t q))`).
import Lvm6NodeBReloc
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
