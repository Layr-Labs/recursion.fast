import Scalar76
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
open Lvm.T Packed674.Columns14.Internal
def fixed (f : ByteArray) (y : Nat) : K :=
  atom oneAt 1 y +
  window publicStart 15 (fun i => ⟨(Layer.little f (8*i) 8).toUInt64⟩) y +
  atom (2^20+34643) 1 y + atom (2^20+34645) ⟨0x8000000000000000⟩ y
def view (z : Idx → E2) (f : ByteArray) (y : Nat) :=
  scalarView z spans y + bits (Bridge.unpack z) y + fixed f y
theorem point_fixed (p : List FE2) (f : ByteArray) :
    point p (fixed f) = (known f p).toE2 := by
  unfold fixed
  rw [point_add,point_add,point_add,point_atom _ _ _ (by decide),
    point_window _ _ _ _ (by decide),point_atom _ _ _ (by decide),point_atom _ _ _ (by decide)]
  simp only [known,FE2.toE2_add,sumRangeFE2_eq,toE2_sum,m2B_mul,FE2.fe2_mul_eq,
    FE2.toE2_ofK,ofK2,map_one,mul_one]
  rfl
theorem point_view (z : Idx → E2) (p : List FE2) (f : ByteArray) (len : p.length = 21) :
    point p (view z f) = (spans.map (unscaled z p)).sum +
      Sponge.evaluate (bitSlice z p) + (known f p).toE2 := by
  unfold view
  rw [point_add,point_add,point_scalar _ _ _ span_bounds,point_fixed,bit_value _ _ len]
private theorem high : ∀ s ∈ spans.tail, 2^20 ≤ s.src := by decide +kernel
private theorem scalar_cons (z : Idx → E2) (s : Span) (ss : List Span) (y : Nat) :
    scalarView z (s::ss) y = window s.src s.count (fun j => stack z (s.dst+j)) y +
      scalarView z ss y := by rw [scalarView,List.map_cons,List.sum_cons]; rfl
theorem view_committed (z : Idx → E2) (f : ByteArray) (y : Nat) (hy : y < 2^20) :
    view z f y = committed (Bridge.unpack z) y := by
  have fix : fixed f y = 0 := by
    have hs : 2^20 ≤ publicStart := by decide
    have ho : 2^20 ≤ oneAt := by decide
    unfold fixed atom
    rw [window_read,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero,add_zero,add_zero]
  have rest : scalarView z spans.tail y = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    rw [window_read,ite_eq_right (by have := high s hs; omega)]
  have first : scalarView z spans y = window 0 154602 (fun j => stack z (393216+j)) y +
      scalarView z spans.tail y := scalar_cons z ⟨0,393216,154602⟩ spans.tail y
  rw [view,fix,add_zero,first,rest,add_zero,window_read,committed,moved]
  apply congrArg (· + bits (Bridge.unpack z) y)
  simp only [page,Nat.zero_le,true_and,zero_add,Nat.sub_zero]
  by_cases a : y < 17*16384
  · simp only [a,↓reduceIte]
    by_cases b : y < 154602
    · rw [ite_eq_left b]; rfl
    · rw [ite_eq_right b]
      have hz := omitted_zero z y (by omega)
      rw [ite_eq_left a] at hz
      exact hz.symm
  · simp only [a,show ¬y < 154602 by omega,↓reduceIte]
    by_cases b : 48*16384 ≤ y ∧ y < 53*16384
    · simp only [b]
      have hz := omitted_zero z y (Or.inr b)
      rw [ite_eq_right a,show y-7*16384=41*16384+(y-48*16384) by omega] at hz
      exact hz.symm
    · simp only [b,↓reduceIte]; rfl
end
end Trial.Entry.Capture
