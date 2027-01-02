import BitValue76
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
def atom (a : Nat) (v : K) (y : Nat) : K := if y = a then v else 0
def window (s n : Nat) (v : Nat → K) (y : Nat) : K :=
  ∑ j ∈ range n, atom (s+j) (v j) y
theorem window_read (s n : Nat) (v : Nat → K) (y : Nat) :
    window s n v y = if s ≤ y ∧ y < s+n then v (y-s) else 0 := by
  unfold window atom
  split
  · rw [sum_eq_single_of_mem (y-s) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro i _ ne
      rw [ite_eq_right (by omega)]
  · exact sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
variable (p : List FE2)
abbrev point := atPoint (2^21) (p.map FE2.toE2)
theorem point_add (u v : Nat → K) :
    point p (fun y => u y + v y) = point p u + point p v := by
  simp only [point,atPoint,map_add,mul_add,sum_add_distrib]
theorem point_atom (a : Nat) (v : K) (h : a < 2^21) :
    point p (atom a v) = (eqAtFB p a).toE2 * ofK2 v := by
  unfold point atPoint
  rw [sum_eq_single_of_mem a (mem_range.mpr h)]
  · simp [atom,eqAtFB_eq,toE2_eqAtF,ofK2]
  · intro j _ ne
    simp [atom,ne]
theorem point_window (s n : Nat) (v : Nat → K) (h : s+n ≤ 2^21) :
    point p (window s n v) = ∑ j ∈ range n, (eqAtFB p (s+j)).toE2 * ofK2 (v j) := by
  simp only [point,atPoint,window,map_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => point_atom p _ _ (by have := mem_range.mp hj; omega)
def scalarView (z : Idx → E2) (ss : List Span) (y : Nat) :=
  (ss.map fun s => window s.src s.count (fun j => stack z (s.dst+j)) y).sum
theorem point_scalar (z : Idx → E2) (ss : List Span)
    (h : ∀ s ∈ ss, s.src+s.count ≤ 2^21) :
    point p (scalarView z ss) = (ss.map (unscaled z p)).sum := by
  induction ss with
  | nil => simp [point,atPoint,scalarView]
  | cons s ss ih =>
    rw [show scalarView z (s::ss) = fun y =>
          window s.src s.count (fun j => stack z (s.dst+j)) y + scalarView z ss y by
            funext y; simp [scalarView],point_add,point_window _ _ _ _ (h s (by simp)),
          ih (fun i hi => h i (by simp [hi]))]
    simp only [List.map_cons,List.sum_cons,unscaled,eqAtFB_eq,toE2_eqAtF]
theorem span_bounds : ∀ s ∈ spans, s.src+s.count ≤ 2^21 := by decide +kernel
end
end Trial.Entry.Capture
