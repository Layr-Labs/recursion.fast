import SparsePages
import PackedBundle0338
import SparsePack021
section
namespace Packed674.Machine.Sparse
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open SparsePages
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
def logical (q : Stack) : Stack := fun i => q (move dst 8192 i)
theorem logical_low (z : Idx → E2) (i : Nat) :
    logical (stackOf z) i ∈ Lvm6.Subfield32.low := stackOf_low _ _
def column (d b : Nat) := 2*(d/4%16)+b
def row (d j : Nat) := 8192*(d%4)+d/64+4*j
theorem at_page (T : Tup E2 4) (d b j : Nat) (hd : d < 256) (hb : b < 2) (hj : j < 2048) :
    unpackStack32 (stackOf (stackPacked T)) (4096*d + 2*j + b) =
      gridValue 0 (decoded 0 T) (column d b) (row d j) := by
  let i : Idx := ⟨64*(2048*(d%4)+j)+d/4,by omega⟩
  have e := stackOf_word (stackPacked T) i b hb
  have a : i.val%64 = d/4 := by unfold i; simp only; omega
  have c : i.val/64 = 2048*(d%4)+j := by unfold i; simp only; omega
  have r : i.val%16 = d/4%16 := by unfold i; simp only; omega
  have s : i.val/16 = row d j := by unfold i row; simp only; omega
  rw [a,c,show 2*(8192*(d/4)+(2048*(d%4)+j))+b = 4096*d+2*j+b by omega] at e
  rw [e]
  simp only [stackPacked,interleaved,r,s,column]
  split <;> congr 1 <;> omega
structure Routing where
  dst : Nat → Nat
  bound : ∀ i < 256, dst i < 256
namespace Routing
variable (r : Routing)
def stack (q : Stack) : Stack := fun i => q (move r.dst 8192 i)
theorem unpack_logical (q : Stack) (i : Nat) :
    unpackStack32 (r.stack q) i = unpackStack32 q (move r.dst 4096 i) := by
  unfold unpackStack32 stack move
  rw [show 2*i/8192 = i/4096 by omega, show (2*i+1)/8192 = i/4096 by omega,
    show r.dst (i/4096)*8192 + 2*i%8192 = 2*(r.dst (i/4096)*4096+i%4096) by omega,
    show r.dst (i/4096)*8192 + (2*i+1)%8192 = 2*(r.dst (i/4096)*4096+i%4096)+1 by omega]
theorem child_page (T : Tup E2 4) (p b j : Nat) (hp : p < 16) (hb : b < 2) (hj : j < 2048) :
    unpackStack32 (r.stack (stackOf (stackPacked T))) (29*32768+4096*p + 2*j + b) =
      gridValue 0 (decoded 0 T) (column (r.dst (232+p)) b) (row (r.dst (232+p)) j) := by
  have hd : r.dst (232+p) < 256 := r.bound _ (by omega)
  rw [unpack_logical,move,
    show (29*32768+4096*p+2*j+b)/4096 = 232+p by omega,
    show (29*32768+4096*p+2*j+b)%4096 = 2*j+b by omega,
    Nat.mul_comm,← Nat.add_assoc]
  exact at_page T _ b j hd hb hj
end Routing
def routing : Routing := ⟨dst,fun i h => (pages ⟨i,h⟩).1⟩
end Packed674.Machine.Sparse
end
section
namespace Packed674.Machine.Sparse
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters SparsePages Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
def limbEquiv : Fin (2^21) ≃ Fin (2^21) where
  toFun i := ⟨move dst 8192 i,by
    have h : dst (i.val / 8192) < 256 := (pages ⟨i.val/8192,by omega⟩).1
    unfold move; omega⟩
  invFun i := ⟨move src 8192 i,by
    have h : src (i.val / 8192) < 256 := (pages ⟨i.val/8192,by omega⟩).2.1
    unfold move; omega⟩
  left_inv i := Fin.ext (SparsePages.restore 8192 i (by decide) i.isLt)
  right_inv i := by
    have h : dst (src (i.val / 8192)) = i.val / 8192 := (pages ⟨i.val/8192,by omega⟩).2.2.2.1
    apply Fin.ext
    change move dst 8192 (move src 8192 i) = i.val
    unfold move
    rw [show (src (i.val/8192)*8192 + i.val%8192)/8192 = src (i.val/8192) by omega,h]
    omega
theorem logical_holds (c : FClaim) (q : Stack) :
    (physical c).dec.Holds 21 q ↔ c.dec.Holds 21 (logical q) := by
  unfold StackClaim6.Holds
  rw [← limbEquiv.sum_comp]
  have e (i : Fin (2^21)) :
      (physical c).dec.1 (boolPt 21 (limbEquiv i)) = c.dec.1 (boolPt 21 i) := by
    rw [physical_cube _ _ (limbEquiv i).isLt]
    exact congrArg (fun j => c.dec.1 (boolPt 21 j)) (SparsePages.restore 8192 i (by decide) i.isLt)
  simp only [e]
  rfl
end Packed674.Machine.Sparse
end
