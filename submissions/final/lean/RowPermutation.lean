import CompactRows
import PrivateRows
namespace Packed674.Compact
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm6 Lvm6.V LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {M : Type} [AddCommMonoid M]

theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem any_row_sum (Q : Program) (lay : Lay) (f : EntT → M) :
    ((Ty.entsE Q lay).map f).sum = (((rowIs Q lay).flatMap (rowE Q lay)).map f).sum := by
  rw [Ty.entsE,entsT,List.filter_flatMap,sum_flat]
  rw [Lvm.Typed.KT.w_ents_rows Q lay (fun e => (((splitEnt e).filter fun e => decide (e.o < 4)).map f).sum)]
  rw [sum_flat,rowIs,sum_flat]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun jf _ => ?_)
  simp only [Function.comp_apply,rowE,List.filter_flatMap,sum_flat]

theorem rows_sum (Q : Program) (lay : Lay) (ok : lay.Ok Q) (f : Entry → M) :
    ((rows Q lay).toList.map f).sum =
      (((Matrix.substitute columns (Ty.entsE Q lay)).map keyE).map f).sum := by
  simp only [rows,Array.toList_flatMap,rowsKG_eq,rowsK_toList Q lay ok,
    List.flatMap_map,Matrix.substitute,List.map_map,sum_flat]
  rw [← sum_flat,← any_row_sum]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨ho,hx,_⟩ := Ty.entsE_fit Q lay ok e he
  have div : Ty.EntT.idxE e / 4194304 = e.y := by unfold Ty.EntT.idxE; change e.x < 1048576 at hx; change (e.o + 4*(e.x+1048576*e.y))/4194304 = e.y; omega
  have rem : Ty.EntT.idxE e % 4194304 = e.o + 4*e.x := by unfold Ty.EntT.idxE; change e.x < 1048576 at hx; change (e.o + 4*(e.x+1048576*e.y))%4194304 = _; omega
  simp only [replaceColumn,keyE,div,rem,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply]
  congr 2
  change _ = e.o + 4*(e.x+1048576*j)
  omega

theorem singleton_sum {α : Type} (l : List α) :
    (l.map (fun x => ({x} : Multiset α))).sum = (l : Multiset α) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; rfl

theorem rows_perm (Q : Program) (lay : Lay) (ok : lay.Ok Q) :
    (rows Q lay).toList.Perm ((Matrix.substitute columns (Ty.entsE Q lay)).map keyE) := by
  have e := rows_sum Q lay ok (fun x => ({x} : Multiset Entry))
  rw [singleton_sum,singleton_sum] at e
  exact Quotient.exact e

end Packed674.Compact
