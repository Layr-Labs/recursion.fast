import HiddenPhi

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

/-- A table of subset values, without assuming the multiplication gates. -/
abbrev Weights := Nat → E2

def tensor (w : Weights) (b : List E2) : List E2 → E2
  | [] => w 0
  | t::ts =>
      let f := forms b.head? t
      f.1 * tensor (fun i => w (2*i)) b.tail ts +
      f.2 * tensor (fun i => w (2*i+1)) b.tail ts

theorem tensor_linear (w : Weights) (b : List E2) : Linear (tensor w b) := by
  intro pre post
  induction pre generalizing w b with
  | nil =>
    simp only [List.nil_append,tensor]
    have c : PolyLEF 1 (fun t => (forms b.head? t).1) :=
      ((PolyLEF.const 1 1).add PolyLEF.id).const_mul (b.head?.getD 1)
    have d : PolyLEF 1 (fun t => (forms b.head? t).2) := by
      cases b with
      | nil => exact PolyLEF.const 1 1
      | cons s b => exact (PolyLEF.const 1 s).add PolyLEF.id
    exact (c.mul (PolyLEF.const 0 _)).add (d.mul (PolyLEF.const 0 _))
  | cons t pre ih =>
    simp only [List.cons_append,tensor]
    exact ((ih _ _).const_mul _).add ((ih _ _).const_mul _)

theorem tensor_cube (n : Nat) (w : Weights) (b : List E2) (hb : b.length ≤ n) (i : Nat) :
    eqAtF b i * tensor w b (bitsF i n) = wireScale b * tensor w [] (bitsF i n) := by
  induction n generalizing w b i with
  | zero =>
    have : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,wireScale]
  | succ n ih =>
    cases b with
    | nil => simp [wireScale]
    | cons h b =>
      have hl := ih (fun j => w (2*j)) b (by simpa using hb) (i/2)
      have hr := ih (fun j => w (2*j+1)) b (by simpa using hb) (i/2)
      rw [bitsF,tensor,tensor,eqAtF_succ,
        show wireScale (h::b) = h*(1+h)*wireScale b by simp [wireScale]]
      split
      · simp only [forms,List.head?_cons,List.tail_cons,List.head?_nil,List.tail_nil,
          Option.getD_some,Option.getD_none,CharTwo.add_self_eq_zero,mul_zero,
          zero_mul,one_mul,zero_add]
        linear_combination h*(1+h)*hr
      · simp only [forms,List.head?_cons,List.tail_cons,List.head?_nil,List.tail_nil,
          Option.getD_some,Option.getD_none,add_zero,mul_one,one_mul]
        linear_combination h*(1+h)*hl + h*(1+h)*hr

/-- Keep the concrete Boolean cube out of definitional equality checks.
    Rewrites expose exactly the usual finite sum when needed. -/
private theorem cube_exists (n : Nat) : ∃ s : Finset Nat, s = range (2^n) :=
  ⟨_,rfl⟩

def cube (n : Nat) : Finset Nat := Classical.choose (cube_exists n)

theorem cube_eq (n : Nat) : cube n = range (2^n) :=
  Classical.choose_spec (cube_exists n)

def functional (n : Nat) (w : Weights) (G : List E2 → E2) :=
  ∑ i ∈ cube n, tensor w [] (bitsF i n) * G (bitsF i n)

def mixed (n : Nat) (w : Weights) (b : List E2) (G : List E2 → E2) (y : E2) (p : List E2) :=
  tensor w b p * G p + factor (bitsF 0 n) b p * y

theorem mixed_start (n : Nat) (w : Weights) (b : List E2) (G : List E2 → E2) (y : E2)
    (hb : b.length ≤ n) :
    eqCubeSumF b n (mixed n w b G y) [] = wireScale b * (functional n w G + y) := by
  have hz : 0 < 2 ^ n := by positivity
  have zero := sum_eqAtF_bitsF hz (fun _ => y)
  rw [eqCubeSumF_nil,functional,cube_eq]
  conv_rhs => rhs; rhs; rw [← zero]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := factor_cube (bitsF 0 n) b (by simpa using hb) i
  rw [bitsF_length] at hd
  rw [mixed,mul_add,← mul_assoc,tensor_cube _ _ _ hb,← mul_assoc,hd]
  ring

end
end Packed674.Columns14.Internal.Algebra
