import PrivateCapture
import S2ColumnProjection
section ScopeExtraLinear

namespace Packed674.Columns14.Internal.Extra
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Finset
open Packed674.S2.Projection2L (cubeWeight kernel_eq)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

abbrev Form := (Nat → E2) →ₗ[E2] E2

def readLimb (i : Nat) : Form := LinearMap.proj i

def readWord (a : Nat) : Form :=
  let i := 2*(393216+a)
  readLimb i + (FE2.ofK FK.x).toE2 • readLimb (i+1)

def readPair (a : Nat) : Form := readWord a + yUnit.toE2 • readWord (a+1)

def linear (e : Extra) : Form :=
  (e.terms.toList.map (fun t => t.2.toE2 • readPair t.1)).sum +
  (e.raw.toList.map (fun t => t.2.toE2 • readLimb t.1)).sum

def indicator (i j : Nat) : E2 := if i = j then 1 else 0

def weight (e : Extra) (pt : List E2) :=
  ∑ i ∈ range (2^21), e.linear (indicator i) * eqAtF pt i

def claim (e : Extra) : FClaim :=
  ⟨fun p => FE2.ofE2 (e.weight (p.map FE2.toE2)),e.target⟩

-- Keep the 2^21-term weight opaque to the field round-trip proof.
private theorem decodeFn (f : List E2 → E2) (t : FE2) :
    (FClaim.mk (fun p => FE2.ofE2 (f (p.map FE2.toE2))) t).dec.1 = f := by
  funext p
  simp only [FClaim.dec,map_toE2_ofE2,FE2.toE2_ofE2]

theorem decoded (e : Extra) : e.claim.dec.1 = e.weight :=
  decodeFn e.weight e.target

theorem mle (e : Extra) : Ring.Claim.Mle 21 e.claim.dec := by
  apply (multiaffine_iff_mle _ _).mp
  apply IsMA.multiaffine
  rw [decoded]
  have ma (u : Finset Nat) : IsMA 21 (fun p => ∑ i ∈ u, e.linear (indicator i) * eqAtF p i) := by
    induction u using Finset.induction with
    | empty => simpa using isMA_const (0:E2) 21
    | insert i u hi ih =>
      simp only [sum_insert hi]
      exact ((isMA_eqAtF 21 i).smul _).add ih
  unfold weight
  exact ma (range (2^21))

theorem cube (e : Extra) (i : Nat) (hi : i < 2^21) :
    cubeWeight e.claim i = e.linear (indicator i) := by
  rw [cubeWeight,decoded,weight,Ty.boolPt_eq_bitsF,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [eqAtF_bitsF_lt hi hi,ite_eq_left rfl,mul_one]
  · intro j hj ne
    rw [eqAtF_bitsF_lt hi (mem_range.mp hj),ite_eq_right ne,mul_zero]

def restrict (v : Nat → E2) (j : Nat) := if j < 2^21 then v j else 0

theorem expand (n : Nat) (v : Nat → E2) :
    (fun j => if j < n then v j else 0) = ∑ i ∈ range n, v i • indicator i := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,indicator,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_range]

theorem expand_form (n : Nat) (l : Form) (w v : Nat → E2)
    (h : ∀ i, i < n → w i = l (indicator i)) :
    l (fun j => if j < n then v j else 0) = ∑ i ∈ range n, w i * v i := by
  rw [expand n v,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,smul_eq_mul,h i (mem_range.mp hi),mul_comm]

theorem apply_sum (e : Extra) (v : Nat → E2) :
    e.linear (restrict v) = ∑ i ∈ range (2^21), cubeWeight e.claim i * v i := by
  exact expand_form (2^21) e.linear (cubeWeight e.claim) v e.cube

theorem on_stack (e : Extra) (s : Stack) :
    sdef 21 e.claim.dec s =
      e.linear (restrict (fun i => algebraMap K E2 (s i))) - e.target.toE2 := by
  rw [apply_sum]
  exact congrArg (fun x : E2 => x - e.target.toE2)
    (Fin.sum_univ_eq_sum_range (fun i => cubeWeight e.claim i * algebraMap K E2 (s i)) (2^21))

end
end Packed674.Columns14.Internal.Extra
end ScopeExtraLinear

section ScopeExtraPages

namespace Packed674.Columns14.Internal.Extra
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Packed674.S2.Projection2L (cubeWeight kernel_eq)
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open Packed674.S2.Projection2L (cubeWeight kernel_eq)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def pairAt (v : Nat → FE2) (a : Nat) : FE2 :=
  let word := fun a =>
    let i := 2*(393216+a)
    v i + FE2.ofK FK.x * v (i+1)
  word a + yUnit * word (a+1)

def run (e : Extra) (v : Nat → FE2) : FE2 :=
  let acc := e.terms.toList.foldl (fun z t => z + t.2 * pairAt v t.1) 0
  e.raw.toList.foldl (fun z t => z + t.2 * v t.1) acc

theorem fold_decode (f : Nat → FE2) (l : Nat → Form) (z : Nat → E2)
    (h : ∀ i, (f i).toE2 = l i z) (ts : List (Nat × FE2)) (init : FE2) :
    (ts.foldl (fun a t => a + t.2 * f t.1) init).toE2 =
      init.toE2 + ((ts.map (fun t => t.2.toE2 • l t.1)).sum : Form) z := by
  induction ts generalizing init with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,toE2_add',toE2_mul',h,add_assoc]

theorem run_decode (e : Extra) (v : Nat → FE2) :
    (e.run v).toE2 = e.linear (fun i => (v i).toE2) := by
  unfold run linear
  rw [fold_decode _ readLimb (fun i => (v i).toE2) (fun _ => rfl),
    fold_decode (pairAt v) readPair (fun i => (v i).toE2) _,toE2_zero',zero_add,LinearMap.add_apply]
  intro i
  simp only [pairAt,readPair,readWord,readLimb,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,toE2_add',toE2_mul',LinearMap.proj_apply]

def pages (e : Extra) (lo : List FE2) (p : Array FE2) :=
  e.run (fun i => eqAtFB lo i * p.getD (i/256) 0)

theorem expanded (e : Extra) (lo : List FE2) (p : Array FE2) (hp : p.size = 8192) :
    (e.pages lo p).toE2 =
      ∑ i ∈ range (2^21), cubeWeight e.claim i * kernel lo i * (p.getD (i/256) 0).toE2 := by
  rw [pages,run_decode]
  let v := fun i => (eqAtFB lo i * p.getD (i/256) 0).toE2
  have hr : v = restrict v := by
    funext j
    by_cases hj : j < 2^21
    · exact (ite_eq_left hj).symm
    · have h : p.size ≤ j/256 := by omega
      simp only [restrict,ite_eq_right hj,v,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none h,
        Option.getD_none,toE2_mul',toE2_zero',mul_zero]
  rw [show (fun i => (eqAtFB lo i * p.getD (i/256) 0).toE2) = restrict v from hr,apply_sum]
  simp only [v,toE2_mul',eqAtFB_eq,toE2_eqAtF,kernel_eq,mul_assoc]


end Packed674.Columns14.Internal.Extra
end ScopeExtraPages
