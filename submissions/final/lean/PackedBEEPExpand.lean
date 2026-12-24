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

private theorem evaluateSlow_eq (fs : Array FE2) (skip : Nat) (poly : Array FE2) :
    evaluate7Slow fs skip poly = (Id.run (forIn (expand fs skip 7).toList
      ((0 : FE2),stream poly 0 (Nat.zero_le _)) (zipStep (· * ·)))).1 :=
  evalN_eq 7 fs skip poly

private theorem basisMul_eq (f a : FE2) : basisMul f a = f * a := by
  unfold basisMul
  split
  · next h =>
      have hf : f = FE2.ofK f.re := by cases f; simp_all [FE2.ofK]
      apply FE2.toE2_injective
      rw [FE2.toE2_mulK,FE2.fe2_mul_eq,congrArg FE2.toE2 hf,FE2.toE2_ofK,mul_comm]
  · rfl

private theorem tree_eq (fs : Array FE2) (skip n : Nat) (poly : Array FE2) (j : Nat) :
    (expand fs skip n).size = 2^n ∧
    (evalTree fs skip poly n j (2^n)).toE2 =
      ∑ i ∈ Finset.range (2^n), (expand fs skip n)[i]!.toE2 * poly[j+i]!.toE2 := by
  induction n generalizing j with
  | zero => simp [evalTree,expand]
  | succ n ih =>
    let xs := expand fs skip n
    let f := fs[skip+n]!
    have step : expand fs skip (n+1) = stretch xs f xs.size := by
      simp only [expand,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,xs,f]
    obtain ⟨len,lo,hi⟩ := stretch_read xs f xs.size le_rfl
    have hx : xs.size = 2^n := (ih j).1
    rw [step,len,pow_succ,mul_two]
    refine ⟨by rw [hx],?_⟩
    rw [evalTree,show (2^n+2^n) / 2 = 2^n by omega,basisMul_eq,FE2.toE2_add,
      FE2.fe2_mul_eq,(ih j).2,(ih (j+2^n)).2,Finset.sum_range_add,Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i h => ?_
      rw [lo i (by rw [hx];exact Finset.mem_range.mp h)]
    · refine Finset.sum_congr rfl fun i h => ?_
      have hhi : (stretch xs f xs.size)[2^n+i]! = xs[i]! * f := by
        rw [← hx]; exact hi i (by rw [hx]; exact Finset.mem_range.mp h)
      rw [hhi,FE2.fe2_mul_eq,Nat.add_assoc]
      dsimp only [xs,f]
      rw [mul_left_comm,← mul_assoc]

private theorem evaluate7_eq (fs : Array FE2) (skip : Nat) (poly : Array FE2) :
    evaluate7 fs skip poly = evaluate7Slow fs skip poly := by
  unfold evaluate7
  split
  · next hp =>
      apply FE2.toE2_injective
      obtain ⟨len,h⟩ := tree_eq fs skip 7 poly 0
      rw [show (2:Nat)^7 = 128 by rfl] at h len
      rw [h,evaluateSlow_eq,zip_sum (· * ·) FE2.toE2 FE2.fe2_mul_eq _ _ 0 (by rw [Array.length_toList,len]; exact hp)]
      rw [FE2.toE2_zero,zero_add,Array.length_toList,len]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Array.getElem!_toList]
  · rfl

theorem evaluate_eq (fs : Array FE2) (skip : Nat) (poly : Array FE2) :
    evaluate7 fs skip poly = (Id.run (forIn (expand fs skip 7).toList
      ((0 : FE2),stream poly 0 (Nat.zero_le _)) (zipStep (· * ·)))).1 :=
  by rw [evaluate7_eq,evaluateSlow_eq]

end Packed674.BEEP
