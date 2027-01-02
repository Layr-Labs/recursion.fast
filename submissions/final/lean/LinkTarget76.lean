import Capture76
import EndpointBatch
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Lvm6.Inner4Ary.Ty2
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
noncomputable section
attribute [local irreducible] blocks TwinRuns.paired digWordK
def linkBlock (i : Nat) := blocks.getD i ⟨0,0,#[]⟩
def linkEndpoint (l : Link) : FE2 :=
  let q := TwinRuns.paired l.point.tail
  let phi := q.1 + l.point.headD 0 * (q.1 + q.2)
  l.last + l.groups.foldl (· * ·) phi
def linkFactor (l : Link) (j : Nat) : FE2 :=
  let w := if j < 15 then l.weights.getD j 0
           else if 23 ≤ j ∧ j < 38 then l.weights.getD (j-8) 0 else 1
  (1+l.point.getD j 0)*w
def linkConstant (l : Link) (b : Block) : FE2 :=
  (List.range' b.offset b.width).foldl (fun x j => x * linkFactor l j) 1
theorem link_blocks : blocks.toList = (List.range 6).map linkBlock := by
  have n := congrArg List.length Algebra.physical_layout.1
  rw [List.length_map] at n
  have m : blocks.toList.length = 6 := n
  refine List.ext_getElem (by simp [m]) fun i hi _ => ?_
  rw [Array.length_toList] at hi
  simp only [List.getElem_map,List.getElem_range,linkBlock,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi,Option.getD_some,Array.getElem_toList]
private def groupStep (l : Link) (rho : FE2) (t : FE2 × FE2 × Nat) (b : Block) :=
  let scale := t.2.1*rho
  (t.1 + scale * (l.groups.getD t.2.2 0 + linkConstant l b),scale,t.2.2+1)
private def digestStep (c : Digest) (rho : FE2) (t : FE2 × FE2) (i : Nat) :=
  let scale := t.2*rho
  (t.1 + scale * FE2.ofK (digWordK c i),scale)
private theorem loop (c : Digest) (l : Link) (rho : FE2) :
    linkTarget c l rho =
      let u := blocks.toList.foldl (groupStep l rho) (rho*linkEndpoint l,rho,0)
      ((List.range 4).foldl (digestStep c rho) (u.1,u.2.1)).1 := by
  simp only [linkTarget,Id.run,← Array.forIn_toList,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.div_one,
    Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.sub_zero,List.range_eq_range']
  rfl
private theorem group_fold (l : Link) (rho : FE2) (n : Nat) :
    ((List.range n).map linkBlock).foldl (groupStep l rho) (rho*linkEndpoint l,rho,0) =
      (rho * linkEndpoint l + ((List.range n).map fun i =>
        rho^(i+2) * (l.groups.getD i 0 + linkConstant l (linkBlock i))).sum,
        rho^(n+1),n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,ih,
      List.map_singleton,List.foldl_cons,List.foldl_nil,groupStep]
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,← add_assoc]
    rw [pow_succ rho (n+1)]
private theorem digest_fold (c : Digest) (rho y : FE2) (n : Nat) :
    (List.range n).foldl (digestStep c rho) (y,rho^7) =
      (y + ((List.range n).map fun i => rho^(i+8) * FE2.ofK (digWordK c i)).sum,
        rho^(n+7)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,digestStep,
      List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,← add_assoc]
    rw [pow_succ rho (n+7)]
theorem linkTarget_eq (c : Digest) (l : Link) (rho : FE2) :
    linkTarget c l rho = rho * linkEndpoint l +
      ((List.range 6).map fun i =>
        rho^(i+2) * (l.groups.getD i 0 + linkConstant l (linkBlock i))).sum +
      ((List.range 4).map fun i => rho^(i+8) * FE2.ofK (digWordK c i)).sum := by
  rw [loop,link_blocks,group_fold]
  dsimp only
  rw [digest_fold]
end
end Trial.Entry.Capture
