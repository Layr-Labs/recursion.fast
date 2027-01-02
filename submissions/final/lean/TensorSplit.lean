import TensorFamily
import SharedGate
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
def join : Nat → Weights → Weights → Weights
  | 0, u, v => fun i => u 0 * v i
  | n+1, u, v => fun i => join n (fun j => u (2*j+i%2)) v (i/2)
theorem tensor_mul (a : E2) (w : Weights) (b p : List E2) :
    tensor (fun i => a*w i) b p = a * tensor w b p := by
  induction p generalizing w b with
  | nil => rfl
  | cons x p ih =>
    rw [tensor,tensor,ih (fun i => w (2*i)) b.tail,ih (fun i => w (2*i+1)) b.tail]
    ring
theorem tensor_join (x y b : List E2) (u v : Weights) :
    tensor (join x.length u v) b (x++y) =
      tensor u b x * tensor v (b.drop x.length) y := by
  induction x generalizing b u with
  | nil => exact tensor_mul (u 0) v b y
  | cons t x ih =>
    have even : (fun i => join (x.length+1) u v (2*i)) =
        join x.length (fun j => u (2*j)) v := by
      funext i
      simp only [join,add_zero,show 2*i%2 = 0 by omega,show 2*i/2 = i by omega]
    have odd : (fun i => join (x.length+1) u v (2*i+1)) =
        join x.length (fun j => u (2*j+1)) v := by
      funext i
      simp only [join,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega]
    rw [List.cons_append,List.length_cons,tensor,even,odd,ih,ih,tensor]
    have drop : b.tail.drop x.length = b.drop (x.length+1) := by cases b <;> simp
    rw [drop]
    ring
theorem tensor_snoc (w : Weights) (b p : List E2) (t : E2) :
    let f := forms (b.drop p.length).head? t
    tensor w b (p++[t]) = f.1*tensor w b p +
      f.2*tensor (fun i => w (2^p.length+i)) b p := by
  induction p generalizing w b with
  | nil => simp [tensor]
  | cons x p ih =>
    have drop : b.tail.drop p.length = b.drop (p.length+1) := by cases b <;> simp
    dsimp only [List.cons_append,List.length_cons]
    rw [tensor,ih,ih,tensor,tensor]
    simp only [drop,pow_succ,mul_add,mul_comm (2^p.length) 2,add_assoc]
    ring
end
end Packed674.Columns14.Internal.Algebra
end
section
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
end
