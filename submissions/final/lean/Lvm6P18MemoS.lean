import Lvm6Format
set_option autoImplicit false
namespace Lvm6
namespace Memo
theorem eq_of_beq {α:Type} [BEq α] [LawfulBEq α] {l m:List α} (h:List.beq l m=true):l=m :=
  LawfulBEq.eq_of_beq h
theorem decide_le (a b:ℕ):decide (a≤b)=Nat.ble a b:=by
  rw [Bool.eq_iff_iff,decide_eq_true_iff,Nat.ble_eq]
theorem decide_lt (a b:ℕ):decide (a < b)=Nat.blt a b:=by
  rw [Bool.eq_iff_iff,decide_eq_true_iff,Nat.blt_eq]
theorem beq_nat (a b:ℕ):(a == b)=Nat.beq a b:=by
  rw [Bool.eq_iff_iff,beq_iff_eq,Nat.beq_eq]
def beqBy {α:Type} (f:α→α→Bool):List α→List α→Bool
  | [],[] => true
  | a :: l,b :: m => f a b && beqBy f l m
  | _,_ => false
theorem beqBy_eq_decide {α:Type} [DecidableEq α] {f:α→α→Bool} (hf : ∀ a b,f a b=true↔a=b) :
    ∀ l m:List α,beqBy f l m=decide (l=m)
  | [],[] => rfl
  | [],_ :: _ => rfl
  | _ :: _,[] => rfl
  | a :: l,b :: m => by
    rw [beqBy,beqBy_eq_decide hf l m,Bool.eq_iff_iff,Bool.and_eq_true,hf,decide_eq_true_iff,
      decide_eq_true_iff,List.cons.injEq]
end Memo
end Lvm6
