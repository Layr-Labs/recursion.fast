import TensorSplit

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

def dot (cs : List E2) (w : Weights) :=
  (cs.zipWith (· * ·) ((List.range cs.length).map w)).sum

theorem dot_aux (cs ds : List E2) (c : E2) (h : cs.length = ds.length) :
    ((cs.map (· * c)).zipWith (· * ·) ds).sum = c * (cs.zipWith (· * ·) ds).sum := by
  induction cs generalizing ds with
  | nil => simp
  | cons x cs ih =>
    cases ds with
    | nil => simp at h
    | cons y ds =>
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih ds (by simpa using h)]
      ring

theorem dot_double (cs : List E2) (v : Coord) (w : Weights) :
    dot (double cs v) w = v.1 * dot cs w + v.2.1 * dot cs (fun i => w (cs.length+i)) := by
  simp only [dot,double,List.length_append,List.length_map,List.range_add,List.map_append,
    List.map_map,Function.comp_def]
  rw [List.zipWith_append (by simp),List.sum_append,dot_aux _ _ _ (by simp),dot_aux _ _ _ (by simp)]

theorem coords_snoc (a b p : List E2) (u t : E2) (h : a.length = p.length) :
    let f := forms (b.drop p.length).head? t
    coords (a++[u]) b (p++[t]) = coords a b p ++ [(f.1,f.2,u)] := by
  induction a generalizing b p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [this,coords]
  | cons x a ih =>
    cases p with
    | nil => simp at h
    | cons y p =>
      have drop : b.tail.drop p.length = b.drop (p.length+1) := by cases b <;> simp
      simp only [List.cons_append,List.length_cons,coords,ih b.tail p (by simpa using h),drop]

/-- Holds for every stack, including stacks whose product constraints fail. -/
theorem tensor_dot (a b p : List E2) (h : a.length = p.length) (w : Weights) :
    dot (coefficients (coords a b p)) w = tensor w b p := by
  induction a using List.reverseRecOn generalizing p w with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [this,coords,coefficients,tensor,dot,List.range_succ]
  | append_singleton a x ih =>
    cases p using List.reverseRecOn with
    | nil => simp at h
    | append_singleton p t =>
      have hp : a.length = p.length := by simpa using h
      rw [coords_snoc a b p _ _ hp,coefficients,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ← coefficients,dot_double,(count _).1,coords_size a b p hp,ih p hp,ih p hp,tensor_snoc]

end
end Packed674.Columns14.Internal.Algebra
