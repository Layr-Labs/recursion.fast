import LinkPoly76
import Shift76
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000
noncomputable section
open RecursionFast Finset Inner4Ary.Ty2
namespace LinkFold
private theorem series (n : Nat) (f : Nat → FE2) :
    ((List.range n).map f).sum.toE2 = ∑ i ∈ range n, (f i).toE2 := by
  induction n with
  | zero => simp [FE2.toE2_zero]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      FE2.toE2_add,ih,sum_range_succ]
private theorem sums (n : Nat) (f : Nat → E2) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
def column (z : Idx → E2) (c : Digest) (l : Link) (a : E2) (i : Nat) :=
  if i = 0 then a
  else if i = 1 then (linkEndpoint l).toE2 + endpoint z l
  else if i < 8 then (l.groups.getD (i-2) 0 + linkConstant l (linkBlock (i-2))).toE2 +
    row z l (i-2)
  else (FE2.ofK (digWordK c (i-8))).toE2 + laneValue z (i-8)
variable (z : Idx → E2) (c : Digest) (l : Link) (a : E2) (rho : FE2)
theorem split_batch :
    Columns14.Internal.batch (column z c l a) rho.toE2 =
      a + rho.toE2 * ((linkEndpoint l).toE2 + endpoint z l) +
      (∑ i ∈ range 6, rho.toE2^(i+2) *
        ((l.groups.getD i 0 + linkConstant l (linkBlock i)).toE2 + row z l i)) +
      (∑ i ∈ range 4, rho.toE2^(i+8) *
        ((FE2.ofK (digWordK c i)).toE2 + laneValue z i)) := by
  rw [Columns14.Internal.batch,show 12=8+4 by decide,sum_range_add,show 8=2+6 by decide,sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [sum_range_succ,column]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.add_comm 2,column,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel]
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm (2+6),column,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),Nat.add_sub_cancel]
theorem combined :
    a + ((linkTarget c l rho).toE2 + emitted z (linkTerms l rho)) =
      Columns14.Internal.batch (column z c l a) rho.toE2 := by
  rw [linkTarget_eq,terms_eq,split_batch,FE2.toE2_add,FE2.toE2_add,
    series,series,sums,sums]
  simp only [FE2.fe2_mul_eq,FE2.toE2_npow]
  simp only [mul_add,sum_add_distrib]
  ac_rfl
theorem shift_batch (f : ByteArray) (r : Result) :
    shift z f c r = Columns14.Internal.batch (column z c r.link (scalarDefect z f r)) r.rho.toE2 :=
  combined z c r.link _ r.rho
end LinkFold
end
end Trial.Entry.Capture
