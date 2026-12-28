import AccumulatorAlgebra
import SharedWire

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

/-- Each prefix uses the weighted affine form until b runs out. -/
def factor : List E2 → List E2 → List E2 → E2
  | a::as, b, t::ts =>
      let f := forms b.head? t
      (f.1+f.2*a)*factor as b.tail ts
  | _,_,_ => 1

theorem degree_factor (a b pre post : List E2) :
    PolyLEF 1 fun x => factor a b (pre ++ x::post) := by
  induction pre generalizing a b with
  | nil =>
    cases a with
    | nil => exact PolyLEF.const _ _
    | cons h a =>
      cases b with
      | nil =>
        refine (PolyLEF.affine ((1+h)*factor a [] post) (factor a [] post)).congr ?_
        intro x
        simp [factor,forms]
        ring
      | cons w b =>
        refine (PolyLEF.affine ((w+w*h)*factor a b post) ((w+h)*factor a b post)).congr ?_
        intro x
        simp [factor,forms]
        ring
  | cons t pre ih =>
    cases a with
    | nil => exact PolyLEF.const _ _
    | cons h a =>
      simp only [List.cons_append,factor]
      exact PolyLEF.const_mul (ih a b.tail) _

/-- Multiplying by the verifier's equality weight cancels the change
    of coordinates at each Boolean point. -/
theorem factor_cube (a b : List E2) (hb : b.length ≤ a.length) (i : Nat) :
    eqAtF b i * factor a b (bitsF i a.length) = wireScale b * eqAtF a i := by
  induction a generalizing b i with
  | nil =>
    have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
    subst b
    simp [factor,wireScale]
  | cons h a ih =>
    cases b with
    | nil =>
      specialize ih [] (by simp) (i/2)
      simp only [eqAtF_nil,one_mul,show wireScale [] = 1 by rfl] at ih
      rw [List.length_cons,bitsF,factor,eqAtF_succ,List.tail_nil,ih]
      split <;> simp [forms,wireScale,CharTwo.add_self_eq_zero]
    | cons w b =>
      specialize ih b (by simpa using hb) (i/2)
      rw [List.length_cons,bitsF,factor,eqAtF_succ,eqAtF_succ,
        show wireScale (w::b) = w*(1+w)*wireScale b by simp [wireScale]]
      split
      · simp only [forms,List.head?_cons,List.tail_cons,Option.getD_some,
          CharTwo.add_self_eq_zero,mul_zero,zero_add]
        linear_combination w*(w+1)*h*ih
      · simp only [forms,List.head?_cons,List.tail_cons,Option.getD_some,add_zero,mul_one]
        linear_combination (1+w)*(w+w*h)*ih

def Linear (G : List E2 → E2) :=
  ∀ pre post : List E2, PolyLEF 1 fun x => G (pre ++ x::post)

def integrand (a b : List E2) (G : List E2 → E2) (y : E2) (p : List E2) :=
  factor a b p * G p + factor (bitsF 0 a.length) b p * y

theorem degree_integrand (a b : List E2) {G : List E2 → E2} (h : Linear G)
    (y : E2) (pre post : List E2) :
    PolyLEF 2 fun x => integrand a b G y (pre ++ x::post) :=
  ((degree_factor a b pre post).mul (h pre post)).add
    ((degree_factor (bitsF 0 a.length) b pre post).mul (PolyLEF.const 1 y))

theorem start (a b : List E2) (G : List E2 → E2) (y : E2) (hb : b.length ≤ a.length) :
    eqCubeSumF b a.length (integrand a b G y) [] =
      wireScale b * (mleYE a (fun i => G (bitsF i a.length)) + y) := by
  have hz : 0 < 2 ^ a.length := by positivity
  have zero := sum_eqAtF_bitsF hz (fun _ => y)
  rw [eqCubeSumF_nil,mleYE]
  conv_rhs => rhs; rhs; rw [← zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := factor_cube (bitsF 0 a.length) b (by simpa using hb) i
  rw [bitsF_length] at hd
  rw [integrand,mul_add,← mul_assoc,factor_cube _ _ hb,← mul_assoc,hd]
  ring

variable {β : Type} (a : β → List E2) (b : List E2) (G : β → List E2 → E2)
    (y : β → E2) (hG : ∀ q, Linear (G q))

include hG in
theorem prefix_family (n : Nat) (hb : b.length ≤ n) :
    EqFamilyF (fun q => eqCubeSumF b n (integrand (a q) b (G q) (y q))) b 2 :=
  shortFamily b n 2 hb _ (fun q => degree_integrand (a q) b (hG q) (y q))

include hG in
theorem suffix_family (x : List E2) (m : Nat) :
    PlainFamilyF (fun q => tCubeSumF m (fun p => integrand (a q) b (G q) (y q) (x++p))) 2 m := by
  refine tCubeSumF_plainFamily m 2 _ fun q pre post => ?_
  simpa only [List.append_assoc] using degree_integrand (a q) b (hG q) (y q) (x++pre) post

theorem switch (x : List E2) (m : Nat) (hx : x.length = b.length) (q : β) :
    eqCubeSumF b (b.length+m) (integrand (a q) b (G q) (y q)) x =
      tCubeSumF m (fun p => integrand (a q) b (G q) (y q) (x++p)) [] := by
  rw [eqCubeSumF,tCubeSumF_nil,hx,List.drop_length]
  simp [eqAtF]

end
end Packed674.Columns14.Internal.Algebra
