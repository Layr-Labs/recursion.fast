import HiddenFamily
import SharedGate

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset Packed674.Shared Lvm6.Inner4Ary.Ty2
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

theorem interpolate {g : E2 → E2} (h : PolyLEF 1 g) (a : E2) :
    (1+a)*g 0 + a*g 1 = g a := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨l,r,hr⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  simp only [e,hr,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,mul_zero,zero_add,mul_one]
  rw [add_mul,one_mul,mul_add,add_assoc,add_comm (a*l),← add_assoc (a*r),
    CharTwo.add_self_eq_zero,zero_add,add_comm,mul_comm a l]

theorem interpolate_cube (G : List E2 → E2) (h : Linear G) (a : List E2) :
    mleYE a (fun i => G (bitsF i a.length)) = G a := by
  induction a generalizing G with
  | nil => simp [mleYE,bitsF]
  | cons x a ih =>
    have step (b : E2) : Linear (fun p => G (b::p)) :=
      fun pre post => h (b::pre) post
    have e := interpolate (h [] a) x
    change (1+x)*G (0::a) + x*G (1::a) = G (x::a) at e
    rw [← e,← ih _ (step 0),← ih _ (step 1)]
    simp only [mleYE,List.length_cons,sum_cube_succW,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eqAtF_succ,eqAtF_succ,bitsF_two_mul,bitsF_two_mul_add_one,
      ite_eq_right (by omega : ¬ 2*i%2 = 1),ite_eq_left (by omega : (2*i+1)%2 = 1),
      show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega,mul_assoc,mul_assoc]

theorem start_value (a b : List E2) (G : List E2 → E2) (h : Linear G)
    (y : E2) (hb : b.length ≤ a.length) :
    eqCubeSumF b a.length (integrand a b G y) [] = wireScale b * (G a + y) := by
  rw [start a b G y hb,interpolate_cube G h]

theorem phi_linear (Q : Program) (ly : Lay) : Linear (PhiQE Q ly) := by
  intro pre post
  simp only [phiQE_eq_sum]
  exact polyLEF_listSumE 1 _ _ fun _ _ => PolyLEF.const_mul (polyLEF_eqAtF pre post _) _

theorem both_linear (P : Program) (p : Lay) (L : Program) (l : Lay) :
    Linear (phiBothE P p L l) := by
  intro pre post
  cases pre with
  | nil =>
    simp only [List.nil_append,phiBothE,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero]
    exact (((PolyLEF.const 1 1).add PolyLEF.id).mul (PolyLEF.const 0 _)).add
      (PolyLEF.id.mul (PolyLEF.const 0 _))
  | cons s pre =>
    simp only [List.cons_append,phiBothE,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero]
    exact ((phi_linear P p pre post).const_mul _).add ((phi_linear L l pre post).const_mul _)

theorem first_claim (a b : List E2) (P : Program) (p : Lay) (L : Program) (l : Lay)
    (u : E2) (ha : a.length = 44) (hb : b.length = 15) (nz : wireScale b ≠ 0) :
    eqCubeSumF b 23 (integrand (a.take 23) b
      (fun r => phiBothE P p L l (r ++ a.drop 23)) u) [] = 0 ↔
      phiBothE P p L l a = u := by
  have n : (a.take 23).length = 23 := by simp [ha]
  have h : Linear (fun r => phiBothE P p L l (r ++ a.drop 23)) := by
    intro pre post
    simpa only [List.append_assoc,List.cons_append] using
      both_linear P p L l pre (post ++ a.drop 23)
  have e := start_value (a.take 23) b _ h u (by omega)
  rw [n,List.take_append_drop] at e
  rw [e,mul_eq_zero,or_iff_right nz]
  constructor
  · intro eq
    exact (cancelTail _ _ _ eq).trans (zero_add _)
  · intro eq
    rw [eq,CharTwo.add_self_eq_zero]

theorem second_claim (a b r : List E2) (G : List E2 → E2) (h : Linear G)
    (u v : E2) (ha : a.length = 21) (hb : b.length = 15) :
    eqCubeSumF b 21 (integrand a b (fun t => v * G (r++t)) u) [] =
      wireScale b * (v * G (r++a) + u) := by
  have h' : Linear (fun t => v * G (r++t)) := by
    intro pre post
    simpa only [List.append_assoc] using (h (r++pre) post).const_mul v
  simpa only [ha] using start_value a b _ h' u (by omega)

end
end Packed674.Columns14.Internal.Algebra
