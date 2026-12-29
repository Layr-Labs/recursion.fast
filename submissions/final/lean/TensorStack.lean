import TensorDot
import PhysicalBridge

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

def pointOf (z : Nat → K) (b : Block) : List E2 :=
  (List.range b.width).map fun i => pairAt z (accStart+2*(b.offset+i))

def masks (z : Nat → K) : List Block → Weights
  | [] => fun _ => 1
  | d::ds => join d.width (readCell (pairAt z) d) (masks z ds)

def sizeOfBlocks (ds : List Block) : Nat := (ds.map Block.width).sum

def values (z : Nat → K) : List Block → List E2 → List E2 → List E2
  | [], _, _ => []
  | d::ds, b, p =>
    dot (coefficients (coords (pointOf z d) b (p.take d.width))) (readCell (pairAt z) d) ::
    values z ds (b.drop d.width) (p.drop d.width)

theorem point_size (z : Nat → K) (d : Block) : (pointOf z d).length = d.width := by
  simp [pointOf]

theorem flat_size (z : Nat → K) (ds : List Block) :
    (ds.flatMap (pointOf z)).length = sizeOfBlocks ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [point_size,sizeOfBlocks] at *

theorem values_eq (z : Nat → K) (ds : List Block) (b p : List E2)
    (h : p.length = sizeOfBlocks ds) :
    (values z ds b p).prod = tensor (masks z ds) b p := by
  induction ds generalizing b p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h
    simp [this,values,masks,tensor]
  | cons d ds ih =>
    change p.length = d.width + sizeOfBlocks ds at h
    have e : (p.take d.width).length = d.width := by simp [h]
    have t := tensor_join (p.take d.width) (p.drop d.width) b
      (readCell (pairAt z) d) (masks z ds)
    rw [e,List.take_append_drop] at t
    rw [values,List.prod_cons,masks,t,tensor_dot _ _ _ ((point_size z d).trans e.symm),
      ih _ _ (by rw [List.length_drop]; omega)]

theorem coord_at (a b p : List E2) (h : a.length = p.length) (i : Nat) (hi : i < a.length) :
    (((coords a b p)[i]?).getD (0,0,0)).2.2 = a[i] := by
  induction a generalizing b p i with
  | nil => simp at hi
  | cons x a ih =>
    cases p with
    | nil => simp at h
    | cons t p =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [coords,List.getElem?_cons_succ,List.getElem_cons_succ]
        exact ih b.tail p (by simpa using h) i (by simpa using hi)

theorem valid_block (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (ok : ZeroOnF (rawDelta (table (augment base physical) z)) [] xVars)
    (d : Block) (hd : d ∈ blocks.toList) (p : List E2) (hp : p.length = d.width) :
    tensor (readCell (pairAt z) d) [] p = factor (pointOf z d) [] p := by
  have n := (point_size z d).trans hp.symm
  have correctD := physical_layout.2.2.1 d hd
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at correctD
  have h := physical_group base low z ok d hd (coords (pointOf z d) [] p)
    ((coords_size _ _ _ n).trans hp) (by
      intro i hi
      have l : i < (pointOf z d).length := by rw [coords_size _ _ _ n,← n] at hi; exact hi
      rw [coord_at _ _ _ n i l]
      simp [pointOf])
  rw [← tensor_dot _ _ _ n,dot,(count _).1,coords_size _ _ _ n,hp,← correctD.1.1,h]
  exact coords_prod _ _ _

end
end Packed674.Columns14.Internal.Algebra
