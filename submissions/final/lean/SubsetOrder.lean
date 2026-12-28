import HiddenLink

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section

/-- At each step the new bit is the highest bit of the current mask. -/
def double (cs : List E2) (p : Coord) :=
  cs.map (· * p.1) ++ cs.map (· * p.2.1)

def coefficients (xs : List Coord) := xs.foldl double [1]

def products (xs : List Coord) :=
  xs.foldl (fun v p => v ++ v.map (· * p.2.2)) [1]

theorem coeff_order (xs : List Coord) :
    coefficients xs = (expand xs.reverse).map Prod.fst := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    rw [coefficients,List.foldl_append,List.foldl_cons,List.foldl_nil,← coefficients,ih]
    simp [double,expand,List.map_map,Function.comp_def,mul_comm]

theorem product_order (xs : List Coord) :
    products xs = (expand xs.reverse).map Prod.snd := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    unfold products at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    simp [expand,List.map_map,Function.comp_def,mul_comm]

theorem dot_eval (v : List (E2 × E2)) :
    ((v.map Prod.fst).zipWith (· * ·) (v.map Prod.snd)).sum = eval v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [eval,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at *
    rw [ih]

theorem dot_group (xs : List Coord) :
    ((coefficients xs).zipWith (· * ·) (products xs)).sum = groupEval xs := by
  rw [coeff_order,product_order,dot_eval,expansion,groupEval,expansion,
    List.map_reverse,List.prod_reverse]

theorem count (xs : List Coord) :
    (coefficients xs).length = 2^xs.length ∧ (products xs).length = 2^xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [coefficients,products]
  | append_singleton xs p ih =>
    unfold coefficients products at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,double,List.length_append,
      List.length_map,ih.1,ih.2,List.length_singleton,pow_succ,mul_two,and_self]

end
end Packed674.Columns14.Internal.Algebra
