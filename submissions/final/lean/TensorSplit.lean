import TensorFamily
import BlockRead

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

/-- Concatenation of two independent mask tables, taking the low bits first. -/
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
