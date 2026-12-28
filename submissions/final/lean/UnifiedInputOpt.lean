import SparsePack017
import Lvm6PhiStr

namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm.Typed.K Lvm.Typed.KT Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

private theorem list_range_sum (f : Nat → FE2) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

/-- Pair a complete row cube with a strided interval of the stack. The
    carry automaton consumes both low-digit tables; the final state is
    the high part of the stack address. -/
def stride (r p : List FE2) (a step n : Nat) : FE2 :=
  if n ≤ r.length ∧ n ≤ p.length then
    let s : SRun := ⟨0,n,step,#[]⟩
    let post := p.drop n
    (runAuto2 ⟨#[],r.toArray,p.toArray⟩ s.xs step #[(a,eqAtFB (r.drop n) 0)]).foldl
      (fun z v => z + v.2 * eqAtFB post v.1) 0
  else sumRangeFE2 (2^n) fun i => eqAtFB r i * eqAtFB p (a+step*i)

theorem stride_eq (r p : List FE2) (a step n : Nat) :
    stride r p a step n = ∑ i ∈ range (2^n), eqAtF r i * eqAtF p (a+step*i) := by
  rw [stride]
  split
  next h =>
    let s : SRun := ⟨0,n,step,#[]⟩
    have hrx : (s.xs.toList.map fun i => r.toArray.getD i 0) = r.take n := by
      exact xs_map s r (by simpa only [s,zero_add] using h.1)
    have hxs : s.xs.size = n := by simp [SRun.xs,s]
    have hs : (#[ (a,eqAtFB (r.drop n) 0) ] : Array (Nat × FE2)).toList.Pairwise
        (fun a b => a.1 < b.1) := by simp
    dsimp only
    rw [← Array.foldl_toList, foldl_sumF, zero_add,runAuto2_eqG,
      runAuto_eq _ _ _ _ hs]
    rw [hrx,hxs,sub_take _ _ h.2]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,eqWG_eqAtF,eqAtFB_eq]
    rw [list_range_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have lt := mem_range.mp hi
    have hx := eq_ysplit r n i h.1
    rw [Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt] at hx
    rw [← hx, ← eq_ysplit p n (a+step*i) h.2]
    ring
  · simp only [sumRangeFE2_eq,eqAtFB_eq]

private def continuation (r p : List FE2) (l x : Nat) :=
  if cont x then eqAtF r x * eqAtFB p (yAddr (physical (x-1)) l) else 0

def continuationOpt (r p : List FE2) (l : Nat) :=
  let a := yAddr 0 l - 1
  stride r p a 1 11 - eqAtFB r 0 * eqAtFB p a +
    sumRangeFE2 4 (fun i => eqAtFB r (2048+i) * eqAtFB p (a+(2048+i))) +
    sumRangeFE2 31 (fun i => eqAtFB r (2452+i) * eqAtFB p (a+(2452+i)))

private theorem cont_at (r p : List FE2) (l x : Nat) (hx : x < 2501) :
    continuation r p l x =
      if (1 ≤ x ∧ x < 2052) ∨ (2452 ≤ x ∧ x < 2483) then
        eqAtF r x * eqAtF p (yAddr 0 l - 1+x)
      else 0 := by
  simp only [continuation,cont,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,eqAtFB_eq]
  split
  next h =>
    have ha : yAddr (physical (x-1)) l = yAddr 0 l - 1+x := by
      unfold yAddr physical rows states; omega
    rw [ha]
  · rfl

theorem continuationOpt_eq (r p : List FE2) (l : Nat) :
    continuationOpt r p l = ∑ x ∈ range 3712, continuation r p l x := by
  let a := yAddr 0 l-1
  let f := fun x => eqAtF r x * eqAtF p (a+x)
  have initialChunk : ∑ x ∈ range 2048, continuation r p l x =
      (∑ x ∈ range 2048, f x) - f 0 := by
    rw [show 2048 = 2047+1 by decide, sum_range_succ', sum_range_succ' f]
    have h : continuation r p l 0 = 0 := by simp [continuation,cont]
    rw [h,add_zero,add_sub_cancel_right]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [cont_at _ _ _ _ (by omega),ite_eq_left (by omega)]
  have late : ∑ x ∈ range 1660, continuation r p l (2052+x) =
      ∑ i ∈ range 31, f (2452+i) := by
    rw [show 1660 = 400 + (31 + 1229) by decide, sum_range_add,sum_range_add]
    have z1 : ∑ i ∈ range 400, continuation r p l (2052+i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have := mem_range.mp hi
      rw [cont_at _ _ _ _ (by omega),ite_eq_right (by omega)]
    have z2 : ∑ i ∈ range 1229, continuation r p l (2052+(400+(31+i))) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp only [continuation,cont,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        ite_eq_right (by omega : ¬ ((1 ≤ 2052+(400+(31+i)) ∧ 2052+(400+(31+i)) < 2052) ∨
          (2452 ≤ 2052+(400+(31+i)) ∧ 2052+(400+(31+i)) < 2483)))]
    rw [z1,z2,zero_add,add_zero]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [cont_at _ _ _ _ (by omega),ite_eq_left (by omega),
      show 2052+(400+i) = 2452+i by omega]
  have tail : ∑ i ∈ range 4, continuation r p l (2048+i) =
      ∑ i ∈ range 4, f (2048+i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [cont_at _ _ _ _ (by omega),ite_eq_left (by omega)]
  rw [show 3712 = 2052 + 1660 by decide,sum_range_add,late,
    show 2052 = 2048 + 4 by decide,sum_range_add,initialChunk,tail]
  simp only [continuationOpt,stride_eq,sumRangeFE2_eq,eqAtFB_eq,one_mul,f,a,add_zero,show (2:Nat)^11 = 2048 by decide]

private def messageTerm (r p : List FE2) (l x : Nat) :=
  eqAtF r x * (messageRead x l).linear p

def messageOpt (r p : List FE2) (l : Nat) :=
  stride r p (streamBase+l) 17 11 +
    sumRangeFE2 4 (fun i => eqAtFB r (2048+i) * (messageRead (2048+i) l).linear p) +
    Grid.pairedRun 32 r p 2052 (xAddr 0 l) 449

private theorem messageOpt_eq (r p : List FE2) (l : Nat) (hl : l < 17) :
    messageOpt r p l = ∑ x ∈ range 3712, messageTerm r p l x := by
  have initialChunk : ∑ i ∈ range 2048, messageTerm r p l i = stride r p (streamBase+l) 17 11 := by
    rw [stride_eq,show (2:Nat)^11 = 2048 by decide]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [messageTerm,messageRead,ite_eq_left (show i < 2052 by omega),
      ite_eq_left (show 17*i+l < 34875 by omega),Read.linear,eqAtFB_eq]
    rw [show streamBase+(17*i+l) = streamBase+l+17*i by omega]
  have chunk : ∑ i ∈ range 449, messageTerm r p l (2052+i) =
      Grid.pairedRun 32 r p 2052 (xAddr 0 l) 449 := by
    rw [Grid.pairedRun_eq]
    change _ = sumRangeFE2 449 (fun i => eqAtFB r (2052+i)*eqAtFB p (xAddr 0 l+i))
    rw [sumRangeFE2_eq]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [messageTerm,messageRead,ite_eq_right (show ¬ 2052+i < 2052 by omega),
      ite_eq_left (show 2052+i < 2501 by omega),Nat.add_sub_cancel_left,Read.linear,eqAtFB_eq,
      xAddr,add_zero]
  have tail : ∑ i ∈ range 1211, messageTerm r p l (2501+i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp only [messageTerm,messageRead,ite_eq_right (show ¬ 2501+i < 2052 by omega),
      ite_eq_right (show ¬ 2501+i < 2501 by omega),Read.linear,mul_zero]
  rw [show 3712 = 2501+1211 by decide,sum_range_add,tail,add_zero,
    show 2501 = 2052+449 by decide,sum_range_add,chunk,
    show 2052 = 2048+4 by decide,sum_range_add, initialChunk]
  simp only [messageOpt,sumRangeFE2_eq,messageTerm,eqAtFB_eq]

/-- Only the 17 rate lanes absorb a message. The other eight lanes
    carry the previous state on continuation rows. -/
def inputOpt (r p : List FE2) (l : Nat) :=
  continuationOpt r p l + if l < 17 then messageOpt r p l else 0

theorem inputOpt_eq (r p : List FE2) (l : Nat) (hl : l < 25) :
    inputOpt r p l = laneSum false r p l := by
  rw [inputOpt,continuationOpt_eq,laneSum]
  by_cases hm : l < 17
  · rw [ite_eq_left hm,messageOpt_eq _ _ _ hm, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.mp hx
    have hu : (x+4096*l)%4096 = x := by omega
    have hv : (x+4096*l)/4096 = l := by omega
    simp only [readAt,Bool.false_eq_true,↓reduceIte,hu,hv,hl,hm,Read.linear,
      continuation,messageTerm,mul_add]
    split <;> simp [Read.linear]
  · rw [ite_eq_right hm,add_zero]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.mp hx
    have hu : (x+4096*l)%4096 = x := by omega
    have hv : (x+4096*l)/4096 = l := by omega
    simp only [readAt,Bool.false_eq_true,↓reduceIte,hu,hv,hl,hm,Read.linear,
      continuation,add_zero]
    split <;> simp [Read.linear]

end Packed674.Unified.Terminal.Placement
