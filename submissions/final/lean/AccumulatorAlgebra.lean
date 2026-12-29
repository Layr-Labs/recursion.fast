import SharedSpec

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section

/-- Per-coordinate factors for the equality polynomial and the delta at zero. -/
def forms (w : Option E2) (t : E2) : E2 × E2 :=
  (w.getD 1 * (1+t), match w with | some b => b+t | none => 1)

def term (w : Option E2) (a t v y : E2) : E2 :=
  let f := forms w t
  (f.1 + f.2*a)*v + f.1*y

theorem weighted (b a l r y : E2) :
    (1+b)*term (some b) a 0 l y + b*term (some b) a 1 r y =
      b*(1+b)*(((1+a)*l + a*r) + y) := by
  simp only [term,forms,Option.getD_some,add_zero,CharTwo.add_self_eq_zero]
  ring

theorem ordinary (a l r y : E2) :
    term none a 0 l y + term none a 1 r y = ((1+a)*l + a*r) + y := by
  simp only [term,forms,Option.getD_none,add_zero,CharTwo.add_self_eq_zero]
  ring

/-- Both protocols use at most a quadratic message for this contribution. -/
theorem quadratic (w : Option E2) (a t l r y : E2) :
    let b := w.getD 1
    let d := match w with | some x => x+a | none => (1:E2)
    let h := b*(1+a)
    term w a t (l+t*(l+r)) y =
      (h*l+b*y) + t*(h*(l+r)+d*l+b*y) + t^2*(d*(l+r)) := by
  cases w <;> simp [term, forms] <;> ring

/-- Expand a product of affine forms into the linear combination of
    committed subset products, including the empty subset. -/
def expand : List (E2 × E2 × E2) → List (E2 × E2)
  | [] => [(1,1)]
  | (c,d,a)::xs =>
    let q := expand xs
    q.map (fun p => (c*p.1,p.2)) ++ q.map (fun p => (d*p.1,a*p.2))

def eval (q : List (E2 × E2)) : E2 := (q.map fun p => p.1*p.2).sum

theorem scale (q : List (E2 × E2)) (c a : E2) :
    eval (q.map fun p => (c*p.1,a*p.2)) = c*a*eval q := by
  induction q with
  | nil => simp [eval]
  | cons p q ih =>
    simp only [eval,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem expansion (xs : List (E2 × E2 × E2)) :
    eval (expand xs) = (xs.map fun p => p.1+p.2.1*p.2.2).prod := by
  induction xs with
  | nil => simp [eval,expand]
  | cons x xs ih =>
    obtain ⟨c,d,a⟩ := x
    have h := scale (expand xs) c 1
    simp only [one_mul,mul_one] at h
    have append (u v : List (E2 × E2)) : eval (u++v) = eval u + eval v := by
      simp [eval]
    simp only [expand,append,h,scale,ih,List.map_cons,List.prod_cons]
    ring

end
end Packed674.Columns14.Internal.Algebra
