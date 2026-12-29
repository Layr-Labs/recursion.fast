import HiddenPhi

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared
set_option autoImplicit false
noncomputable section

abbrev Coord := E2 × E2 × E2

def coords : List E2 → List E2 → List E2 → List Coord
  | a::as, b, t::ts =>
      let f := forms b.head? t
      (f.1,f.2,a)::coords as b.tail ts
  | _,_,_ => []

def delta (q : List Coord) := (q.map Prod.fst).prod

theorem coords_prod (a b r : List E2) :
    eval (expand (coords a b r)) = factor a b r := by
  rw [expansion]
  induction a generalizing b r with
  | nil => simp [coords,factor]
  | cons x a ih =>
    cases r with
    | nil => simp [coords,factor]
    | cons t r => simp only [coords,factor,List.map_cons,List.prod_cons,ih]

theorem coords_delta (a b r : List E2) :
    delta (coords a b r) = factor (bitsF 0 a.length) b r := by
  induction a generalizing b r with
  | nil => simp [coords,delta,bitsF,factor]
  | cons x a ih =>
    cases r with
    | nil => simp [coords,delta,factor]
    | cons t r =>
      simp only [delta,coords,List.map_cons,List.prod_cons,List.length_cons,bitsF,
        factor,Nat.zero_mod, Nat.zero_div, ite_eq_right (by decide : ¬ (0:Nat) = 1),
        mul_zero,add_zero] at *
      rw [ih]

def groupEval (g : List Coord) := eval (expand g)
def partition : List Nat → List Coord → List (List Coord)
  | [], _ => []
  | n::ns, l => l.take n :: partition ns (l.drop n)

theorem partition_cover (ns : List Nat) (l : List Coord) (h : ns.sum = l.length) :
    (partition ns l).flatten = l ∧ (partition ns l).map List.length = ns := by
  induction ns generalizing l with
  | nil =>
    have : l = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [partition,this]
  | cons n ns ih =>
    rw [List.sum_cons] at h
    obtain ⟨e,f⟩ := ih (l.drop n) (by rw [List.length_drop]; omega)
    simp only [partition,List.flatten_cons,e,List.take_append_drop,List.map_cons,
      List.length_take,min_eq_left (by omega : n ≤ l.length),f,and_self]

theorem coords_size (a b r : List E2) (h : a.length = r.length) :
    (coords a b r).length = r.length := by
  induction a generalizing b r with
  | nil => simp [coords,← h]
  | cons x a ih =>
    cases r with
    | nil => simp at h
    | cons t r => simp only [coords,List.length_cons,ih _ r (by simpa using h)]

theorem six_groups (a b r c d s : List E2)
    (ha : a.length = 23) (hr : r.length = 23) (hc : c.length = 21) (hs : s.length = 21) :
    let l := coords a b r ++ coords c d s
    let gs := partition [8,8,7,7,7,7] l
    gs.flatten = l ∧ gs.map List.length = [8,8,7,7,7,7] := by
  apply partition_cover
  rw [List.length_append,coords_size a b r (ha.trans hr.symm),
    coords_size c d s (hc.trans hs.symm),hr,hs]
  decide


theorem group_prod (gs : List (List Coord)) :
    (gs.map groupEval).prod = groupEval gs.flatten := by
  induction gs with
  | nil => simp [groupEval,expansion]
  | cons x gs ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatten_cons]
    simp only [groupEval,expansion,List.map_append,List.prod_append]

/-- At the phase boundary the second equality weight multiplies the
    entire intermediate claim, including the zero-point contribution. -/
theorem carry (a b r c d : List E2) (G : List E2 → E2) (h : Linear G)
    (u : E2) (hc : c.length = 21) (hd : d.length = 15) :
    eqCubeSumF d 21 (integrand c d (fun t => factor a b r * G (r++t))
      (factor (bitsF 0 a.length) b r * u)) [] =
      wireScale d * integrand a b (fun t => G (t++c)) u r :=
  second_claim c d r G h _ _ hc hd

/-- The batched terminal relation recovers the full second-phase value.
    Groups may straddle the phase boundary. -/
theorem endpoint (a b r c d s : List E2) (G : List E2 → E2) (u : E2)
    (gs : List (List Coord)) (groups : List E2) (last : E2)
    (cover : gs.flatten = coords a b r ++ coords c d s)
    (valid : groups = gs.map groupEval)
    (bound : last = groups.prod * G (r++s) + delta gs.flatten * u) :
    last = integrand c d (fun t => factor a b r * G (r++t))
      (factor (bitsF 0 a.length) b r * u) s := by
  rw [bound,valid,group_prod,cover]
  have prod (v w : List Coord) : groupEval (v++w) = groupEval v * groupEval w := by
    simp [groupEval,expansion]
  have zero (v w : List Coord) : delta (v++w) = delta v * delta w := by
    simp [delta]
  rw [prod,zero,coords_delta,coords_delta]
  simp only [groupEval,coords_prod,integrand]
  ring

end
end Packed674.Columns14.Internal.Algebra
