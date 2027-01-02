import TypedView76
import Sponge76Scalar
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
open Lvm.T Packed674.Columns14.Internal
variable (z : Idx → E2) (f : ByteArray)
private theorem upper (y : Nat) (hy : 2^20 ≤ y) :
    view z f y = scalarView z spans y + fixed f y := by
  have hn : ¬ isBit y := by unfold isBit page; omega
  rw [view,bits,ite_eq_right hn,add_zero]
private theorem gaps : ∀ s ∈ spans,
    (s.src+s.count ≤ publicStart ∨ publicStart+1024 ≤ s.src) ∧ s.src+s.count ≤ oneAt ∧
    (s.src+s.count ≤ 2^20+34643 ∨ 2^20+34646 ≤ s.src) := by decide +kernel
theorem view_public (i : Nat) (hi : i < 1024) :
    view z f (publicStart+i) =
      if i < 15 then ⟨(Layer.little f (8*i) 8).toUInt64⟩ else 0 := by
  have bounds : publicStart = 1116160 ∧ oneAt = 1127940 := by decide
  have miss := Sponge.scalar_miss z spans (publicStart+i)
    (fun s hs => by have := gaps s hs; omega)
  rw [upper _ _ _ (by omega),miss,zero_add]
  unfold fixed atom
  rw [window_read,ite_eq_right (by omega),
    ite_eq_right (show publicStart+i ≠ 2^20+34643 by omega),
    ite_eq_right (show publicStart+i ≠ 2^20+34645 by omega),zero_add,add_zero,add_zero,
    Nat.add_sub_cancel_left]
  simp
theorem view_one : view z f oneAt = 1 := by
  have bounds : publicStart = 1116160 ∧ oneAt = 1127940 := by decide
  have miss := Sponge.scalar_miss z spans oneAt (fun s hs => by have := gaps s hs; omega)
  rw [upper _ _ _ (by omega),miss,zero_add]
  unfold fixed atom
  rw [window_read,ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),add_zero,add_zero,add_zero]
theorem view_pad (i : Nat) (hi : i < 3) :
    view z f (2^20+34643+i) = (if i = 0 then 1 else 0) +
      (if i = 2 then ⟨0x8000000000000000⟩ else 0) := by
  have bounds : publicStart = 1116160 ∧ oneAt = 1127940 := by decide
  have miss := Sponge.scalar_miss z spans (2^20+34643+i) (fun s hs => by have := gaps s hs; omega)
  rw [upper _ _ _ (by omega),miss,zero_add]
  unfold fixed atom
  rw [window_read,ite_eq_right (by omega),ite_eq_right (by omega),zero_add,zero_add]
  split_ifs <;> first | rfl | omega
end
end Trial.Entry.Capture
