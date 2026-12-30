import TensorStack

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

theorem factor_append (a c x y : List E2) (h : x.length = a.length) :
    factor (a++c) [] (x++y) = factor a [] x * factor c [] y := by
  induction a generalizing x with
  | nil => simp [List.eq_nil_of_length_eq_zero h,factor]
  | cons u a ih =>
    cases x with
    | nil => simp at h
    | cons t x =>
      simp only [List.cons_append,factor,List.tail_nil,ih x (by simpa using h),mul_assoc]

variable (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (ok : ZeroOnF (rawDelta (table (augment base physical) z)) [] xVars)
include low ok

theorem valid_phase (ds : List Block) (members : ∀ d ∈ ds, d ∈ blocks.toList)
    (p : List E2) (h : p.length = (ds.flatMap (pointOf z)).length) :
    tensor (masks z ds) [] p = factor (ds.flatMap (pointOf z)) [] p := by
  induction ds generalizing p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h
    simp [this,tensor,factor,masks]
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,point_size] at h
    have e : (p.take d.width).length = d.width := by simp [h]
    have t := tensor_join (p.take d.width) (p.drop d.width) []
      (readCell (pairAt z) d) (masks z ds)
    rw [e,List.take_append_drop,List.drop_nil] at t
    have f := factor_append (pointOf z d) (ds.flatMap (pointOf z)) (p.take d.width)
      (p.drop d.width) (e.trans (point_size z d).symm)
    rw [List.take_append_drop] at f
    rw [masks,t,List.flatMap_cons,f,valid_block base low z ok d (members d List.mem_cons_self) _ e,
      ih (fun s hs => members s (List.mem_cons_of_mem _ hs)) _ (by rw [List.length_drop]; omega)]

def leftBlocks := blocks.toList.take 3
def rightBlocks := blocks.toList.drop 3

omit low ok in
theorem phase_sizes : sizeOfBlocks leftBlocks = 23 ∧ sizeOfBlocks rightBlocks = 21 := by
  rw [sizeOfBlocks,sizeOfBlocks,leftBlocks,rightBlocks,List.map_take,List.map_drop,physical_layout.1]
  decide

theorem genuine (F : List E2 → E2) (hF : Linear F) :
    functional 23 (masks z leftBlocks)
      (fun r => functional 21 (masks z rightBlocks) (fun u => F (r++u))) =
      F (blocks.toList.flatMap (pointOf z)) := by
  have l := valid_phase base low z ok leftBlocks (fun _ h => List.mem_of_mem_take h)
  have r := valid_phase base low z ok rightBlocks (fun _ h => List.mem_of_mem_drop h)
  have e := functional_exact _ _ l _ (conditional_linear F hF (masks z rightBlocks) 21)
  rw [flat_size,phase_sizes.1] at e
  rw [e]
  have h : Linear (fun u => F (leftBlocks.flatMap (pointOf z) ++ u)) := by
    intro pre post
    simpa only [List.append_assoc] using hF (leftBlocks.flatMap (pointOf z) ++ pre) post
  have f := functional_exact _ _ r _ h
  rw [flat_size,phase_sizes.2,← List.flatMap_append,leftBlocks,rightBlocks,List.take_append_drop] at f
  exact f

end
end Packed674.Columns14.Internal.Algebra
