import LvmDecideV0
import LvmQSumcheck
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop
def eqStep (out:List FE) (r:FE):List FE:=out.map (· * (1 + r)) ++ out.map (· * r)
theorem eqKernel_foldl (a:List FE):eqKernel a=a.foldl eqStep [1]:=rfl
theorem sub_eq_add' (a b:FE):a - b=a + b:=CharTwo.sub_eq_add a b
theorem eqStep_length (out:List FE) (r:FE):(eqStep out r).length=2 * out.length:=by
  simp [eqStep]; omega
theorem eqStep_getD (out:List FE) (r:FE) {w:Nat} (hw:w < 2 * out.length) :
    (eqStep out r).getD w 0 =
      if w < out.length then out.getD w 0 * (1 + r) else out.getD (w - out.length) 0 * r:=by
  unfold eqStep
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rename_i h
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; (clear * - h; omega))]
    simp only [List.length_map,List.getElem?_map]
    rw [List.getD_eq_getElem?_getD]
    cases out[w - out.length]? <;> simp
theorem foldl_eqStep_length : ∀ (a acc:List FE),(a.foldl eqStep acc).length=acc.length * 2 ^ a.length
  | [],acc => by simp
  | r :: rs,acc => by
    rw [List.foldl_cons,foldl_eqStep_length rs,eqStep_length,List.length_cons,pow_succ]; ring
theorem foldl_eqStep_getD : ∀ (a acc:List FE) (z:Nat),z < acc.length * 2 ^ a.length →
    (a.foldl eqStep acc).getD z 0=acc.getD (z % acc.length) 0 * eqW a (z / acc.length)
  | [],acc,z,hz => by
    simp only [List.foldl_nil,List.length_nil,pow_zero,Nat.mul_one] at hz ⊢
    rw [Nat.mod_eq_of_lt hz]; simp [eqW]
  | r :: rs,acc,z,hz => by
    have hN:0 < acc.length:=by
      rcases Nat.eq_zero_or_pos acc.length with h | h
      · rw [h] at hz; simp at hz
      · exact h
    rw [List.foldl_cons,foldl_eqStep_getD rs (eqStep acc r) z
      (by rw [eqStep_length]; simp [pow_succ] at hz ⊢; nlinarith),eqStep_length]
    have hw:z % (2 * acc.length) < 2 * acc.length:=Nat.mod_lt _ (by (clear * - hN; omega))
    rw [eqStep_getD acc r hw,eqW]
    have hdiv:z / (2 * acc.length)=z / acc.length / 2:=by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm]
    rw [hdiv]
    have key:z % (2 * acc.length)=z % acc.length + acc.length * (z / acc.length % 2):=by
      rw [Nat.mul_comm 2 acc.length,Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (z / acc.length) with h0 | h1
    · rw [key,h0,Nat.mul_zero,Nat.add_zero,if_pos (Nat.mod_lt _ hN),if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))]
      rw [sub_eq_add']; ring
    · rw [key,h1,Nat.mul_one,if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),if_pos rfl,Nat.add_sub_cancel]
      ring
theorem eqKernel_getD (a:List FE) {z:Nat} (hz:z < 2 ^ a.length) :
    (eqKernel a).getD z 0=eqW a z:=by
  rw [eqKernel_foldl,foldl_eqStep_getD a [1] z (by simpa using hz)]
  simp [Nat.mod_one]
theorem eqKernel_length_lk (a:List FE):(eqKernel a).length=2 ^ a.length:=by
  rw [eqKernel_foldl,foldl_eqStep_length]; simp
theorem eqKernelA_foldl : ∀ (a acc:List FE),
    a.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) acc.toArray =
      (a.foldl eqStep acc).toArray
  | [],acc => rfl
  | r :: rs,acc => by
    rw [List.foldl_cons,List.foldl_cons,← eqKernelA_foldl rs]
    congr 1
    simp [eqStep]
theorem eqKernelA_eq (a:List FE):eqKernelA a=(eqKernel a).toArray :=
  eqKernelA_foldl a [1]
theorem arr_getD (l:List FE) (i:Nat):l.toArray.getD i 0=l.getD i 0:=by
  simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
theorem eqKernelA_getD (a:List FE) {z:Nat} (hz:z < 2 ^ a.length) :
    (eqKernelA a).getD z 0=eqW a z:=by
  rw [eqKernelA_eq,arr_getD,eqKernel_getD a hz]
theorem list_sum_range (f:Nat→FE) : ∀ n,((List.range n).map f).sum = ∑ i∈Finset.range n,f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ,List.map_append,List.sum_append,list_sum_range f n,Finset.sum_range_succ]
    simp
theorem foldl_mul (a:FE) (l:List FE):l.foldl (· * ·) a=a * l.prod:=by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih,mul_assoc]
theorem eqEval_cons (x0 y0:FE) (x y:List FE):eqEval (x0 :: x) (y0 :: y)=(1 + x0 + y0) * eqEval x y:=by
  unfold eqEval
  rw [List.zipWith_cons_cons,List.foldl_cons,foldl_mul,foldl_mul]
  ring
end Lvm.Q1
