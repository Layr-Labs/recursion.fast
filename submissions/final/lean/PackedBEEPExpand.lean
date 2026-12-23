import PackedBundle0335
import PackedBundle0333

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def stretch {α : Type} [Inhabited α] [Mul α] (xs : Array α) (f : α) (n : Nat) :=
  (List.range n).foldl (fun ys k => ys.push (ys[k]! * f)) xs

theorem stretch_read {α : Type} [Inhabited α] [Mul α] (xs : Array α) (f : α) (n : Nat) (hn : n ≤ xs.size) :
    (stretch xs f n).size = xs.size+n ∧
    (∀ i < xs.size, (stretch xs f n)[i]! = xs[i]!) ∧
    ∀ i < n, (stretch xs f n)[xs.size+i]! = xs[i]! * f := by
  induction n with
  | zero => simp [stretch]
  | succ n ih =>
    obtain ⟨len,lo,hi⟩ := ih (by omega)
    have h : stretch xs f (n+1) = (stretch xs f n).push (xs[n]! * f) := by
      rw [← lo n hn]
      simp only [stretch,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [h]
    refine ⟨by rw [Array.size_push,len]; omega,?_,?_⟩
    · intro i lt
      rw [getElem!_pos _ _ (by rw [Array.size_push,len]; omega),Array.getElem_push,
        dite_eq_left (by omega),← getElem!_pos]
      exact lo i lt
    · intro i lt
      rw [getElem!_pos _ _ (by rw [Array.size_push,len]; omega),Array.getElem_push]
      by_cases h : i < n
      · rw [dite_eq_left (by omega),← getElem!_pos]
        exact hi i h
      · have : i = n := by omega
        subst i
        rw [dite_eq_right (by omega)]

def expand (fs : Array FE2) (skip n : Nat) : Array FE2 :=
  (List.range n).foldl (fun xs j => stretch xs fs[skip+j]! xs.size) #[1]

def evalN (n : Nat) (fs : Array FE2) (skip : Nat) (poly : Array FE2) : FE2 := Id.run do
  let mut xs := #[ (1 : FE2) ]
  for j in [:n] do
    let f := fs[skip+j]!
    for k in [:xs.size] do xs := xs.push (xs[k]! * f)
  let mut acc : FE2 := 0
  for x in xs, c in poly do acc := acc + x*c
  return acc

private def zipFE2 (x : FE2) (st : FE2 × Subarray FE2) : Id (ForInStep (FE2 × Subarray FE2)) :=
  match Std.Stream.next? st.2 with
  | none => pure (.done st)
  | some (c,s') => pure (.yield (st.1 + x * c,s'))

private theorem zipFE2_eq : zipFE2 = zipStep (· * ·) := by
  funext x st
  unfold zipFE2 zipStep
  cases h : Std.Stream.next? st.2 with
  | none => rfl
  | some a => cases a; rfl

theorem evalN_eq (n : Nat) (fs : Array FE2) (skip : Nat) (poly : Array FE2) :
    evalN n fs skip poly = (Id.run (forIn (expand fs skip n).toList
      ((0 : FE2),stream poly 0 (Nat.zero_le _)) (zipStep (· * ·)))).1 := by
  have initialFact : (Std.toStream poly : Subarray FE2) = stream poly 0 (Nat.zero_le _) := by
    change poly.toSubarray 0 poly.size = _
    simp [Array.toSubarray,stream]
  rw [← zipFE2_eq]
  simp only [evalN,initialFact,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,← Array.forIn_toList,← List.range_eq_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rfl

theorem evaluate_eq (fs : Array FE2) (skip : Nat) (poly : Array FE2) :
    evaluate7 fs skip poly = (Id.run (forIn (expand fs skip 7).toList
      ((0 : FE2),stream poly 0 (Nat.zero_le _)) (zipStep (· * ·)))).1 :=
  by
    rw [← evalN_eq 7 fs skip poly]
    simp only [evaluate7,evalN,Lvm6.V.m2B_mul]
    rfl

end Packed674.BEEP
