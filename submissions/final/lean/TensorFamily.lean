import Tensor

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

theorem mixed_degree (n : Nat) (w : Weights) (b : List E2)
    {G : List E2 → E2} (h : Linear G) (y : E2) (pre post : List E2) :
    PolyLEF 2 fun x => mixed n w b G y (pre ++ x::post) :=
  ((tensor_linear w b pre post).mul (h pre post)).add
    ((degree_factor (bitsF 0 n) b pre post).mul (PolyLEF.const 1 y))

theorem conditional_linear (G : List E2 → E2) (h : Linear G) (w : Weights) (n : Nat) :
    Linear (fun r => functional n w (fun s => G (r++s))) := by
  intro pre post
  refine PolyLEF.sum _ fun i _ => ?_
  simpa only [List.append_assoc,List.cons_append] using
    (h pre (post ++ bitsF i n)).const_mul (tensor w [] (bitsF i n))

theorem scale_functional (n : Nat) (w : Weights) (v : E2) (G : List E2 → E2) :
    functional n w (fun s => v * G s) = v * functional n w G := by
  simp only [functional,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem functional_exact (a : List E2) (w : Weights)
    (matchesTable : ∀ p : List E2, p.length = a.length → tensor w [] p = factor a [] p)
    (G : List E2 → E2) (h : Linear G) :
    functional a.length w G = G a := by
  rw [← interpolate_cube G h a, functional,cube_eq,mleYE]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := factor_cube a [] (by simp) i
  simp only [eqAtF_nil,one_mul,show wireScale [] = 1 by rfl] at e
  rw [matchesTable _ (bitsF_length _ _),e]

variable {β : Type} (w : β → Weights) (b : List E2) (G : β → List E2 → E2)
    (y : β → E2) (hG : ∀ q, Linear (G q))

include hG in
theorem mixed_prefix (n : Nat) (hb : b.length ≤ n) :
    EqFamilyF (fun q => eqCubeSumF b n (mixed n (w q) b (G q) (y q))) b 2 :=
  shortFamily b n 2 hb _ (fun q => mixed_degree n (w q) b (hG q) (y q))

include hG in
theorem mixed_suffix (n : Nat) (x : List E2) (m : Nat) :
    PlainFamilyF (fun q => tCubeSumF m (fun p => mixed n (w q) b (G q) (y q) (x++p))) 2 m := by
  refine tCubeSumF_plainFamily m 2 _ fun q pre post => ?_
  simpa only [List.append_assoc] using mixed_degree n (w q) b (hG q) (y q) (x++pre) post

theorem mixed_switch (n : Nat) (x : List E2) (m : Nat) (hx : x.length = b.length) (q : β) :
    eqCubeSumF b (b.length+m) (mixed n (w q) b (G q) (y q)) x =
      tCubeSumF m (fun p => mixed n (w q) b (G q) (y q) (x++p)) [] := by
  rw [eqCubeSumF,tCubeSumF_nil,hx,List.drop_length]
  simp [eqAtF]

end
end Packed674.Columns14.Internal.Algebra
