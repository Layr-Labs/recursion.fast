import TypedCells76
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
open Lvm.T Packed674.Columns14.Internal
open RecursionFast
theorem scalar_scale : ((FE2.ofK ⟨3⟩)⁻¹).toE2 = invOnePlusG := by
  rw [← toE2_invOnePlusGFE2, show (FE2.ofK ⟨3⟩)⁻¹ = invOnePlusGFE2 by decide +kernel]
variable (z : Idx → E2) (f : ByteArray) (c : Digest) (r : Result)
def scalarDefect : E2 :=
  invOnePlusG * (r.core.wire.value.toE2 + r.core.wire.wEval.toE2 +
    (known f r.core.wire.ry).toE2 + (spans.map (unscaled z r.core.wire.ry)).sum)
def shift : E2 :=
  scalarDefect z f r + ((linkTarget c r.link r.rho).toE2 + linkValue z r)
theorem scalar_sound (len : r.core.wire.ry.length = 21)
    (bits_ok : point r.core.wire.ry (bits (Bridge.unpack z)) = r.core.wire.wEval.toE2)
    (h : scalarDefect z f r = 0) :
    point r.core.wire.ry (view z f) = r.core.wire.value.toE2 := by
  unfold point at bits_ok
  rw [point_view _ _ _ len,bit_value _ _ len,bits_ok]
  unfold scalarDefect at h
  have zero := (mul_eq_zero.mp h).resolve_left invOnePlusG_ne_zero
  rw [← add_zero r.core.wire.value.toE2,← zero,← add_assoc,← add_assoc,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]
  ac_rfl
private theorem balance (a b w v l t : E2) (h : t + w + l = b + v + a) :
    b + (w + v + (l + a)) = t := by
  rw [show b + (w + v + (l + a)) = b + v + a + l + w by ac_rfl,
    ← h,add_assoc _ l l,CharTwo.add_self_eq_zero,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem settle_shift (h : (target c f r).toE2 = Public.decoded z r) :
    (∑ k : Fin 32, (r.core.state.weights k).toE2 * combinedSlice z r k) +
      shift z f c r = r.core.state.target.toE2 := by
  rw [target,FE2.toE2_add,FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_add,FE2.toE2_add,
    scalar_scale,combined_final] at h
  unfold shift scalarDefect
  rw [mul_add,mul_comm invOnePlusG (_ + _ + _)]
  exact balance _ _ _ _ _ _ h
end
end Trial.Entry.Capture
