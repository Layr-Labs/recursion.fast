import DynamicMatrix76Substitute
import Child76Guard
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6 Lvm6.Node.Asm Lvm6.Ty
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace ReadGuard
def distinct : Bool :=
  [1,2,3,4].all fun l => !(0 == Build.gpow l + 1) && !(1 == Build.gpow l + 1)
private def accepts (cs : Nat → Option FK) (j : List Nat) (rk a e : Nat) (r : Row) : Bool :=
  match r.op, r.args with
  | .lin k k', [α₀, α₁] =>
    r.ty == .K && k' == 0 && α₀.ty == .K && α₁.ty == .K && α₀.at j == α₁.at j &&
    rk == a && [1, 2, 3, 4].any fun l => decide (l ≤ e) && k == Build.gpow l + 1 &&
      cs (α₀.at j) == some (Build.gpow (e - l))
  | _, _ => false
private theorem misses (ok : distinct = true) (cs : Nat → Option FK) (i e : Nat) (k : FK)
    (h : k = 0 ∨ k = 1) :
    ([1, 2, 3, 4].any fun l => decide (l ≤ e) && k == Build.gpow l + 1 &&
      cs i == some (Build.gpow (e - l))) = false := by
  apply List.any_eq_false.mpr
  intro l hl
  have hn := List.all_eq_true.mp ok l hl
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at hn
  rcases h with rfl|rfl <;> simp only [hn.1,hn.2,Bool.and_false,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
private theorem accepts_eq (s : Pins) (ok : distinct = true) (cs : Nat → Option FK)
    (j : List Nat) (rk a e : Nat) (r : Tag) :
    accepts cs j rk a e (read s r) = accepts cs j rk a e (read blank r) := by
  cases r with
  | digest =>
    simp only [read,accepts,misses ok cs _ e 0 (Or.inl rfl),Bool.and_false]
  | route =>
    simp only [read,accepts,misses ok cs _ e 1 (Or.inr rfl),Bool.and_false]
  | _ => rfl
theorem rank_eq (s : Pins) (b : Batch) (t : Nat) :
    (block s b).rank .K t = (block blank b).rank .K t := by
  simp only [Block.rank,block,← List.map_take,List.map_map,Function.comp_def,weight s]
private theorem linear_def (s : Pins) (cs : Nat → Option FK) (b : Batch) (st tw jf a e : Nat) :
    linOkP cs (block s b) st tw jf a e =
      ((block s b).tpl.zipIdx.any fun x =>
        accepts cs (unflat b.1 jf) (st + tw*jf + (block s b).rank .K x.2) a e x.1) := by
  unfold linOkP
  congr 1
theorem linear_eq (s : Pins) (ok : distinct = true) (cs : Nat → Option FK)
    (b : Batch) (st tw jf a e : Nat) :
    linOkP cs (block s b) st tw jf a e = linOkP cs (block blank b) st tw jf a e := by
  have tpl (z : Pins) : (block z b).tpl = b.2.map (read z) := rfl
  simp only [linear_def,tpl,List.zipIdx_map,List.any_map,Function.comp_def,Prod.map,
    rank_eq s,accepts_eq s ok]
end ReadGuard
end Trial.Entry.DynamicMatrix.Child.Shape
