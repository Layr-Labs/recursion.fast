import LvmE2Grind
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

-- LvmE2VBase.lean
section
set_option autoImplicit false
namespace Lvm.E2V
open Polynomial
section
variable {F:Type} [Field F]
def sumF (values:List F):F:=values.foldl (· + ·) 0
def prodF (values:List F):F:=values.foldl (· * ·) 1
def dotF (left right:List F):F:=(List.zipWith (· * ·) left right).foldl (· + ·) 0
def powersFromF (acc base:F):ℕ→List F
  | 0 => []
  | count + 1 => acc :: powersFromF (acc * base) base count
def powersF (base:F) (count:ℕ):List F:=powersFromF 1 base count
def polyEvalF (coefficients:List F) (point:F):F :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0
def eqKernelF (point:List F):List F :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]
def foldPairsF (r:F):List F→List F
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairsF r rest
  | _ => []
def multilinearEvalF (mle point:List F):F :=
  (point.foldl (fun cur r ↦ foldPairsF r cur) mle).headD 0
def eqEvalF (left right:List F):F :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1
def eqAtF:List F→ℕ→F
  | [],_ => 1
  | r :: rs,w => (if w % 2=1 then r else 1 + r) * eqAtF rs (w / 2)
def selPtF (selector length:ℕ):List F :=
  (List.range length).map fun bit ↦ if (selector >>> bit) % 2=1 then 1 else 0
def PolyLEF (d:ℕ) (f:F→F):Prop :=
  ∃ P:F[X],P.natDegree≤d ∧ ∀ x,f x=P.eval x
def RoundSplitF (mode:Option F) (claim v0 v1:F):Prop :=
  match mode with
  | none => v0 + v1=claim
  | some r => (1 + r) * v0 + r * v1=claim
def PlainFamilyF {β:Type} (Fm:β→List F→F) (d N:ℕ):Prop :=
  ∀ q acc,acc.length < N →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x]))∧Fm q acc=Fm q (acc ++ [0]) + Fm q (acc ++ [1])
def EqFamilyF {β:Type} (Fm:β→List F→F) (r:List F) (d:ℕ):Prop :=
  ∀ q acc,(h:acc.length < r.length) →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧
      Fm q acc=(1 + r[acc.length]) * Fm q (acc ++ [0]) + r[acc.length] * Fm q (acc ++ [1])
end
end Lvm.E2V
end

-- LvmE2VBaseLemmas.lean
section
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters Polynomial
section
variable {F:Type} [Field F]
namespace PolyLEF
variable {d d':ℕ} {f g:F→F}
theorem const (d:ℕ) (a:F):PolyLEF d fun _ ↦ a :=
  ⟨C a,by simp,fun x ↦ by simp⟩
theorem id:PolyLEF 1 fun x:F ↦ x :=
  ⟨X,natDegree_X_le,fun x ↦ by simp⟩
theorem affine (a b:F):PolyLEF 1 fun x ↦ a + b * x :=
  ⟨C a + C b * X,natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le),fun x ↦ by simp⟩
theorem mono (h:PolyLEF d f) (hd:d≤d'):PolyLEF d' f:=by
  obtain ⟨P,hP,hf⟩:=h
  exact ⟨P,hP.trans hd,hf⟩
theorem congr (h:PolyLEF d f) (hfg : ∀ x,f x=g x):PolyLEF d g:=by
  obtain ⟨P,hP,hf⟩:=h
  exact ⟨P,hP,fun x ↦ (hfg x).symm.trans (hf x)⟩
theorem add (hf:PolyLEF d f) (hg:PolyLEF d g):PolyLEF d fun x ↦ f x + g x:=by
  obtain ⟨P,hP,hfP⟩:=hf
  obtain ⟨Q,hQ,hgQ⟩:=hg
  exact ⟨P + Q,natDegree_add_le_of_degree_le hP hQ,fun x ↦ by simp [hfP,hgQ]⟩
theorem mul (hf:PolyLEF d f) (hg:PolyLEF d' g):PolyLEF (d + d') fun x ↦ f x * g x:=by
  obtain ⟨P,hP,hfP⟩:=hf
  obtain ⟨Q,hQ,hgQ⟩:=hg
  exact ⟨P * Q,natDegree_mul_le_of_le hP hQ,fun x ↦ by simp [hfP,hgQ]⟩
theorem const_mul (hf:PolyLEF d f) (a:F):PolyLEF d fun x ↦ a * f x :=
  ((mul (const 0 a) hf).mono (by omega)).congr fun _ ↦ rfl
end PolyLEF
theorem sumF_eq_sum (l:List F):sumF l=l.sum:=by
  unfold sumF
  suffices h : ∀ a:F,l.foldl (· + ·) a=a + l.sum by simpa using h 0
  induction l with
  | nil => simp
  | cons x l ih => intro a; rw [List.foldl_cons,ih,List.sum_cons,add_assoc]
theorem polyEvalF_eq_sum : ∀ (l:List F) (x:F),
    polyEvalF l x = ∑ i∈Finset.range l.length,l.getD i 0 * x ^ i
  | [],x => by simp [polyEvalF]
  | c :: l,x => by
    have h:polyEvalF (c :: l) x=polyEvalF l x * x + c:=rfl
    rw [h,polyEvalF_eq_sum l x,List.length_cons,Finset.sum_range_succ',Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [List.getD_cons_succ,pow_succ]; ring
    · rw [List.getD_cons_zero,pow_zero,mul_one]
theorem polyEvalF_zero_cons (c:F) (l:List F):polyEvalF (c :: l) 0=c:=by
  show polyEvalF l 0 * 0 + c=c
  simp
theorem polyEvalF_one : ∀ l:List F,polyEvalF l 1=l.sum
  | [] => rfl
  | c :: l => by
    show polyEvalF l 1 * 1 + c=_
    rw [mul_one,polyEvalF_one l,List.sum_cons,add_comm]
noncomputable def listPolyF (l:List F):F[X] :=
  ∑ c∈Finset.range l.length,C (l.getD c 0) * X ^ c
theorem eval_listPolyF (l:List F) (x:F):(listPolyF l).eval x=polyEvalF l x:=by
  rw [polyEvalF_eq_sum,listPolyF,eval_finsetSum]
  simp
theorem natDegree_listPolyF (l:List F):(listPolyF l).natDegree≤l.length - 1:=by
  unfold listPolyF
  refine natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
  have:=Finset.mem_range.1 hc
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
variable [CharP F 2]
theorem split_noneF (c0 claim:F) (tail:List F) :
    RoundSplitF none claim (polyEvalF (c0 :: (claim + sumF tail) :: tail) 0)
      (polyEvalF (c0 :: (claim + sumF tail) :: tail) 1):=by
  rw [RoundSplitF,polyEvalF_zero_cons,polyEvalF_one,sumF_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R:=F)) * (c0 + tail.sum)
theorem split_someF (r claim:F) (tail:List F) :
    RoundSplitF (some r) claim (polyEvalF ((claim + r * sumF tail) :: tail) 0)
      (polyEvalF ((claim + r * sumF tail) :: tail) 1):=by
  rw [RoundSplitF,polyEvalF_zero_cons,polyEvalF_one,sumF_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R:=F)) * (r * claim + r * r * tail.sum + r * tail.sum)
end
instance charP_E2:CharP E2 2:=charP_of_injective_algebraMap (algebraMap K E2).injective 2
end Lvm.E2V
end
