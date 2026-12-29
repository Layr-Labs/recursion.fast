import PrivateLoops
section ScopePrivateDigest

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Inner4Ary.Ty2 Lvm6.Ring
open Packed674.Columns14.Internal Packed674.Unified.Terminal Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks TwinRuns.paired Packed674.Columns14.Internal.parentTerms

def digestPart (stmt : Digest) (s : Stack) (ρ : E2) (n : Nat) :=
  ∑ i ∈ range n, ρ^(8+i) * (algebraMap K E2 (Placement.Y s 2501 i) -
    algebraMap K E2 (digWordK stmt i).toBF64)

def digestValue (s : Stack) (t : DigestState) :=
  evalTerms s Extra.readLimb t.2.2 - t.1.toE2

theorem digest_step (stmt : Digest) (s : Stack) (ρ : FE2) (t : DigestState) (i : Nat)
    (hi : i < 4) (scale : t.2.1.toE2 = ρ.toE2^(7+i)) :
    digestValue s (digestStep stmt ρ t i) = digestValue s t +
      ρ.toE2^(8+i) * (algebraMap K E2 (Placement.Y s 2501 i) -
        algebraMap K E2 (digWordK stmt i).toBF64) := by
  simp only [digestValue,digestStep,output_push s _ i hi,toE2_add',toE2_mul',FE2.toE2_ofK,scale]
  rw [show 8+i = 7+i+1 by omega,pow_succ,mul_sub]
  abel

theorem digest_fold (stmt : Digest) (s : Stack) (ρ : FE2) (t : DigestState)
    (scale : t.2.1.toE2 = ρ.toE2^7) (n : Nat) (hn : n ≤ 4) :
    let d := (List.range n).foldl (digestStep stmt ρ) t
    d.2.1.toE2 = ρ.toE2^(7+n) ∧ digestValue s d = digestValue s t + digestPart stmt s ρ.toE2 n := by
  induction n with
  | zero => simp [scale,digestPart]
  | succ n ih =>
    obtain ⟨pow,ev⟩ := ih (by omega)
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨?_,?_⟩
    · simp only [digestStep,toE2_mul',pow,Nat.add_succ,pow_succ]
    · rw [digest_step _ _ _ _ n (by omega) pow,ev,add_assoc]
      simp only [digestPart,sum_range_succ]

def groupValue (s : Stack) (t : GroupState) :=
  evalTerms s Extra.readPair t.2.2.1 - t.1.toE2

theorem finish_value (r : Packed674.Compact.Result) (stmt : Digest) (s : Stack)
    (pub : Nat → K) (ρ : FE2) (t : GroupState) (scale : t.2.1.toE2 = ρ.toE2^7) :
    let e := finishGroups r stmt ρ t
    e.linear (stackLimbs s) - e.target.toE2 =
      (∑ k, (r.state.weights k).toE2 * parentTerms s r.sp.1.dec k) +
      (groupValue s t + ρ.toE2*t.2.2.2.2.toE2*(acc (Placement.view s pub)).2) +
      digestPart stmt s ρ.toE2 4 := by
  have h := (digest_fold stmt s ρ (t.1,t.2.1,Packed674.Columns14.Internal.parentTerms r)
    scale 4 le_rfl).2
  simp only [digestValue,parent_eval] at h
  simp only [finishGroups,eval_extra,eval_push,acc_pair s pub,toE2_mul',groupValue]
  rw [add_sub_assoc,h]
  abel

def groupPart (p : HiddenEnd) (x : Hdr) (s : Stack) (ρ : E2) :=
  ∑ i ∈ range 6, ρ^(2+i) *
    (p.groups.getD i 0 - (groupValues p (Placement.view s (publicWords x))).getD i 0)

def endpointPart (p : HiddenEnd) (x : Hdr) (s : Stack) (ρ : E2) :=
  ρ * (p.last - (p.groups.prod * phi x p.point +
    correction p * (acc (Placement.view s (publicWords x))).2))

theorem split_tail (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :
    tailDefect p x stmt s ρ =
      endpointPart p x s ρ + groupPart p x s ρ + digestPart stmt s ρ 4 := by
  unfold tailDefect Packed674.Columns14.Internal.batch
  rw [show 12 = 8+4 by decide,sum_range_add,show 8 = 2+6 by decide,sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [sum_range_succ,residual,endpointPart]
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [residual]
    simp only [ite_eq_right (show 2+i ≠ 0 by omega),ite_eq_right (show 2+i ≠ 1 by omega),
      ite_eq_left (show 2+i < 8 by omega),Nat.add_sub_cancel_left]
  · refine sum_congr rfl fun i hi => ?_
    simp only [residual,ite_eq_right (show 2+6+i ≠ 0 by omega),ite_eq_right (show 2+6+i ≠ 1 by omega),
      ite_eq_right (show ¬ 2+6+i < 8 by omega),show 2+6+i-8 = i by omega]

def groupResult (l : Link) (ρ : FE2) :=
  blocks.toList.foldl (groupStep l ρ) (groupStart l ρ)

private theorem finish_reduced (x : Hdr) (stmt : Digest) (s : Stack) (r : Output)
    (ρ μ : FE2) (a : Halving.State FE2) (t : GroupState)
    (e : Extra) (he : e = finishGroups (pack r μ a) stmt ρ t)
    (scale : t.2.1.toE2 = ρ.toE2^7)
    (groups : groupValue s t +
      ρ.toE2*t.2.2.2.2.toE2*(acc (Placement.view s (publicWords x))).2 =
      endpointPart (decodeEnd r) x s ρ.toE2 + groupPart (decodeEnd r) x s ρ.toE2) :
    e.linear (Extra.restrict (fun i => algebraMap K E2 (s i))) - e.target.toE2 =
      extraDefect (decodeEnd r) x stmt s ρ.toE2 (Packed674.Compact.Batch.decode a) := by
  subst e
  have h := finish_value (pack r μ a) stmt s (publicWords x) ρ t scale
  rw [groups,add_assoc] at h
  rw [extraDefect,split_tail]
  exact h

theorem reduced_of_groups (x : Hdr) (stmt : Digest) (s : Stack) (r : Output)
    (ρ μ : FE2) (a : Halving.State FE2)
    (scale : (groupResult r.link ρ).2.1.toE2 = ρ.toE2^7)
    (groups : groupValue s (groupResult r.link ρ) +
      ρ.toE2*(groupResult r.link ρ).2.2.2.2.toE2*(acc (Placement.view s (publicWords x))).2 =
      endpointPart (decodeEnd r) x s ρ.toE2 + groupPart (decodeEnd r) x s ρ.toE2) :
    Reduced x stmt s r ρ μ a := by
  unfold Reduced
  exact finish_reduced x stmt s r ρ μ a (groupResult r.link ρ)
    (Packed674.Columns14.Internal.reduce (pack r μ a) stmt r.link ρ)
    (by unfold groupResult; exact reduce_eq (pack r μ a) stmt r.link ρ) scale groups

end
end Packed674.Shared.PrivateGrid
end ScopePrivateDigest

section ScopePrivateScale

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] blocks TwinRuns.paired groupStart

theorem group_scale (l : Link) (ρ : FE2) (bs : List Block) (t : GroupState) :
    (bs.foldl (groupStep l ρ) t).2.1.toE2 = t.2.1.toE2 * ρ.toE2^bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    change ((_ * ρ) : FE2).toE2 = _
    rw [toE2_mul',ih,pow_succ,mul_assoc]

theorem scale_seven (l : Link) (ρ : FE2) : (groupResult l ρ).2.1.toE2 = ρ.toE2^7 := by
  have n := congrArg List.length Algebra.physical_layout.1
  rw [List.length_map] at n
  have m : blocks.toList.length = 6 := n
  rw [groupResult,group_scale,m,groupStart]
  exact (pow_succ' ρ.toE2 6).symm

end Packed674.Shared.PrivateGrid
end ScopePrivateScale

section ScopePrivateEndpoint

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Inner4Ary.Ty2
open Lvm6.PhB Lvm6.Subfield32.Fast Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks TwinRuns.paired phiFastPure4 phiFastLeaf4 iBdep
  groupResult liveOk checkedData liveCache liveLay

theorem paired_phi (x : Hdr) (flag : Lvm6.V.flagB = true) (p : List FE2) :
    let q := TwinRuns.paired p.tail
    (q.1 + p.headD 0 * (q.1 + q.2)).toE2 = phi x (p.map FE2.toE2) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  have hs : (p.map FE2.toE2).getD 0 0 = (p.headD 0).toE2 := by
    rw [← toE2_getD]
    cases p <;> rfl
  have ht : p.drop 1 = p.tail := by cases p <;> rfl
  simp only [TwinRuns.paired_eq,phiFastInner4Pair_eq,phi,phiBothE,hs,← List.map_drop,ht,
    hi.phi0 p.tail,hi.phi1 p.tail,Lvm6.Ty.PhiQE,map_tofE2_toE2,toE2_add',toE2_mul']
  ring

theorem fold_product (p : List FE2) (z : FE2) :
    (p.foldl (· * ·) z).toE2 = (p.map FE2.toE2).prod * z.toE2 := by
  induction p generalizing z with
  | nil => simp
  | cons a p ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.prod_cons,toE2_mul']
    ring

theorem start_value (x : Hdr) (flag : Lvm6.V.flagB = true) (r : Output) (s : Stack) (ρ : FE2) :
    groupValue s (groupStart r.link ρ) =
      ρ.toE2 * ((decodeEnd r).last - (decodeEnd r).groups.prod * phi x (decodeEnd r).point) := by
  have h := paired_phi x flag r.link.point
  simp only [groupValue,groupStart,evalTerms,Array.toList_empty,List.map_nil,List.sum_nil,
    LinearMap.zero_apply,toE2_mul',toE2_add',fold_product,decodeEnd,sub_eq_add_neg,CharTwo.neg_eq,zero_add]
  dsimp only at h
  rw [toE2_add',toE2_mul',toE2_add'] at h
  rw [h]

def GroupEquations (x : Hdr) (s : Stack) (r : Output) (ρ : FE2) :=
  let t := groupResult r.link ρ
  t.2.2.2.2.toE2 = correction (decodeEnd r) ∧
  groupValue s t = groupValue s (groupStart r.link ρ) + groupPart (decodeEnd r) x s ρ.toE2

theorem reduced_of_equations (x : Hdr) (flag : Lvm6.V.flagB = true)
    (stmt : Digest) (s : Stack) (r : Output) (ρ μ : FE2) (a : Halving.State FE2)
    (h : GroupEquations x s r ρ) : Reduced x stmt s r ρ μ a := by
  apply reduced_of_groups x stmt s r ρ μ a (scale_seven r.link ρ)
  rw [h.1,h.2,start_value x flag,endpointPart]
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  ring

theorem opening_holds (x : Hdr) (flag : Lvm6.V.flagB = true) (stmt : Digest) (s : Stack)
    (raw : ByteArray) (out : Packed674.Compact.Result × Extra)
    (groups : ∀ (r : Output) (ρ : FE2), Shape (decodeEnd r) → GroupEquations x s r ρ)
    (ok : (out.2.combined (out.1.claim x)).dec.Holds 21 s) :
    ∀ e, captured stmt raw out e → Shape e.p → e.holds x stmt s :=
  captured_holds x stmt s raw out (fun r ρ μ a shape =>
    reduced_of_equations x flag stmt s r ρ μ a (groups r ρ shape)) ok

end
end Packed674.Shared.PrivateGrid
end ScopePrivateEndpoint

section ScopePrivateMasks

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
noncomputable section

theorem mask_bounds :
    blocks.toList.all (fun b => b.addr.toList.all (fun a => decide (a+1 < 278528))) = true := by
  decide +kernel

attribute [local irreducible] blocks

theorem mask_bound (b : Block) (hb : b ∈ blocks.toList) (m : Nat) (hm : m < b.addr.size) :
    b.addr[m]! + 1 < 278528 := by
  have h := List.all_eq_true.mp mask_bounds b hb
  rw [getElem!_pos b.addr m hm]
  exact of_decide_eq_true (List.all_eq_true.mp h b.addr[m] (by simp))

def pushMasks (b : Block) (c : Array FE2) (scale : FE2) (ts : Terms) (n : Nat) :=
  (List.range' 1 n).foldl (fun (t : Terms) m => t.push (b.addr[m]!,scale*c[m]!)) ts

def maskTerm (z : Nat → K) (b : Block) (c : Array FE2) (i : Nat) :=
  c[i]!.toE2 * Algebra.readCell (pairAt z) b i

theorem push_sum (s : Stack) (pub : Nat → K) (b : Block) (hb : b ∈ blocks.toList)
    (c : Array FE2) (scale : FE2) (ts : Terms) (n : Nat) (hn : n < b.addr.size) :
    evalTerms s Extra.readPair (pushMasks b c scale ts n) =
      evalTerms s Extra.readPair ts +
      scale.toE2 * ∑ i ∈ range n, maskTerm (Placement.view s pub) b c (i+1) := by
  induction n with
  | zero => simp [pushMasks]
  | succ n ih =>
    have h := ih (by omega)
    rw [pushMasks,List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ← pushMasks,eval_push,h,show 1+n = n+1 by omega,private_pair s pub _ (mask_bound b hb _ hn),
      toE2_mul',sum_range_succ,mul_add,add_assoc,mul_assoc]
    have hi : n+1 < b.addr.size := hn
    simp only [maskTerm,Algebra.readCell,Nat.succ_ne_zero,ite_false,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi,Option.getD_some,getElem!_pos b.addr (n+1) hi]

theorem dot_sum (z : Nat → K) (b : Block) (c : Array FE2) :
    Algebra.dot (c.toList.map FE2.toE2) (Algebra.readCell (pairAt z) b) =
      ∑ i ∈ range c.size, maskTerm z b c i := by
  let w := Algebra.readCell (pairAt z) b
  have h : (c.toList.map FE2.toE2).zipWith (· * ·) ((List.range c.size).map w) =
      List.ofFn (fun i : Fin c.size => maskTerm z b c i.val) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have lt : i < c.size := by simpa using hj
    simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range,
      Array.getElem_toList,List.getElem_ofFn,maskTerm,getElem!_pos c i lt,w]
  rw [Algebra.dot,List.length_map,Array.length_toList,h,List.sum_ofFn,Fin.sum_univ_eq_sum_range]

theorem mask_dot (s : Stack) (pub : Nat → K) (b : Block) (hb : b ∈ blocks.toList)
    (c : Array FE2) (hc : c.size = b.addr.size) (scale y target : FE2) (ts : Terms) :
    evalTerms s Extra.readPair (pushMasks b c scale ts (b.addr.size-1)) -
      (target + scale*(y+c[0]!)).toE2 =
    (evalTerms s Extra.readPair ts - target.toE2) + scale.toE2 *
      (y.toE2 - Algebra.dot (c.toList.map FE2.toE2)
        (Algebra.readCell (pairAt (Placement.view s pub)) b)) := by
  have good := Algebra.physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at good
  have pos : 0 < b.addr.size := good.1.1.symm ▸ Nat.two_pow_pos _
  rw [push_sum s pub b hb c scale ts _ (by omega),dot_sum,hc]
  have h (f : Nat → E2) : ∑ i ∈ range b.addr.size, f i =
      (∑ i ∈ range (b.addr.size-1), f (i+1)) + f 0 := by
    exact (congrArg (fun n => ∑ i ∈ range n, f i) (show b.addr.size = b.addr.size-1+1 by omega)).trans
      (sum_range_succ' f _)
  rw [h (maskTerm _ _ _),show maskTerm (Placement.view s pub) b c 0 = c[0]!.toE2 by
    simp [maskTerm,Algebra.readCell]]
  simp only [toE2_add',toE2_mul',sub_eq_add_neg,CharTwo.neg_eq]
  ring

end
end Packed674.Shared.PrivateGrid
end ScopePrivateMasks

section ScopePrivateCoords

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def weightAt (l : Link) (j : Nat) : Option FE2 :=
  if j < 15 then some (l.weights.getD j 0)
  else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none

def aligned (l : Link) (off : Nat) (b p : List E2) :=
  ∀ i < p.length, (l.point.getD (off+i) 0).toE2 = p.getD i 0 ∧
    (weightAt l (off+i)).map FE2.toE2 = (b.drop i).head?

def decodedTable (v : FE2 × Array FE2) := (v.1.toE2,v.2.toList.map FE2.toE2)

theorem coord_step (l : Link) (t : FE2 × Array FE2) (j : Nat) (u : E2) :
    let f := forms ((weightAt l j).map FE2.toE2) (l.point.getD j 0).toE2
    decodedTable (coordStep l t j) =
      ((decodedTable t).1 * f.1,double (decodedTable t).2 (f.1,f.2,u)) := by
  unfold coordStep
  rw [← weightAt]
  simp only [decodedTable,forms,double,Array.toList_append,
    Array.toList_map,List.map_append,List.map_map,Function.comp_def,toE2_mul',toE2_add',toE2_one']
  cases h : weightAt l j <;> simp [mul_comm]

theorem coord_fold (l : Link) (off : Nat) (a b p : List E2) (d : FE2)
    (len : a.length = p.length) (ok : aligned l off b p) (n : Nat) (hn : n ≤ p.length) :
    let v := (List.range' off n).foldl (coordStep l) (d,#[1])
    let cs := coords (a.take n) b (p.take n)
    decodedTable v = (d.toE2 * delta cs,Algebra.coefficients cs) := by
  induction n with
  | zero => simp [decodedTable,delta,coords,Algebra.coefficients]
  | succ n ih =>
    have hp : n < p.length := hn
    have ha : n < a.length := by omega
    obtain ⟨e,g⟩ := ok n hp
    rw [show p.getD n 0 = p[n] by simp [List.getD_eq_getElem?_getD,hp]] at e
    dsimp only
    rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
      coord_step _ _ _ a[n],ih (by omega),e,g,List.take_succ_eq_append_getElem ha,
      List.take_succ_eq_append_getElem hp,coords_snoc _ _ _ _ _ (by simp [len])]
    simp only [List.length_take,min_eq_left hp.le,delta,Algebra.coefficients,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one,List.foldl_append,
      List.foldl_cons,List.foldl_nil,mul_assoc]

attribute [local irreducible] blocks Algebra.coefficients coords Algebra.factor pointOf coordStep

theorem table_spec (l : Link) (d : Block) (hd : d.addr.size = 2^d.width)
    (z : Nat → K) (b p : List E2) (len : d.width ≤ p.length) (ok : aligned l d.offset b p)
    (u : FE2) :
    let v := (List.range' d.offset d.width).foldl (coordStep l) (u,#[1])
    v.2.size = d.addr.size ∧
    v.1.toE2 = u.toE2 * Algebra.factor (bitsF 0 d.width) b (p.take d.width) ∧
    v.2.toList.map FE2.toE2 = Algebra.coefficients (coords (pointOf z d) b (p.take d.width)) := by
  have n : (p.take d.width).length = d.width := by rw [List.length_take,min_eq_left len]
  have h := coord_fold l d.offset (pointOf z d) b (p.take d.width) u
    ((point_size z d).trans n.symm) (by
      intro i hi
      have m : i < d.width := lt_of_lt_of_eq hi n
      obtain ⟨e,g⟩ := ok i (lt_of_lt_of_le m len)
      refine ⟨?_,g⟩
      rw [e]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left m])
    d.width n.ge
  dsimp only [decodedTable] at h
  rw [List.take_of_length_le (point_size z d).le,List.take_of_length_le n.le,
    Prod.mk.injEq,coords_delta,point_size] at h
  refine ⟨?_,h.1,h.2⟩
  have t := congrArg List.length h.2
  rw [List.length_map,Array.length_toList,(Algebra.count _).1,
    coords_size _ _ _ ((point_size z d).trans n.symm),n] at t
  exact t.trans hd.symm

end
end Packed674.Shared.PrivateGrid
end ScopePrivateCoords

section ScopePrivateGroup

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks

def blockValue (z : Nat → K) (d : Block) (b p : List E2) :=
  Algebra.dot (Algebra.coefficients (coords (pointOf z d) b (p.take d.width)))
    (readCell (pairAt z) d)

theorem one_group (l : Link) (ρ : FE2) (t : GroupState) (d : Block) (hd : d ∈ blocks.toList)
    (s : Stack) (pub : Nat → K) (b p : List E2) (len : d.width ≤ p.length)
    (ok : aligned l d.offset b p) :
    let next := groupStep l ρ t d
    next.2.2.2.2.toE2 = t.2.2.2.2.toE2 * Algebra.factor (bitsF 0 d.width) b (p.take d.width) ∧
    groupValue s next = groupValue s t + (t.2.1.toE2 * ρ.toE2) *
      ((l.groups.map FE2.toE2).getD t.2.2.2.1 0 -
        blockValue (Placement.view s pub) d b p) := by
  let v := (List.range' d.offset d.width).foldl (coordStep l) (t.2.2.2.2,#[1])
  have good := physical_layout.2.2.1 d hd
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨len,delta,table⟩ := table_spec l d good.1.1 (Placement.view s pub) b p len ok t.2.2.2.2
  refine ⟨delta,?_⟩
  have h := mask_dot s pub d hd v.2 len (t.2.1*ρ) (l.groups.getD t.2.2.2.1 0) t.1 t.2.2.1
  change v.2.toList.map FE2.toE2 = _ at table
  rw [table,toE2_mul',toE2_getD] at h
  exact h

end
end Packed674.Shared.PrivateGrid
end ScopePrivateGroup

section ScopePrivateSegments

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks

def weighted (l : Link) (ρ : E2) : Nat → List E2 → E2
  | _, [] => 0
  | j, v::vs => ρ^(2+j) * ((l.groups.map FE2.toE2).getD j 0 - v) + weighted l ρ (j+1) vs

theorem weighted_append (l : Link) (ρ : E2) (j : Nat) (vs ws : List E2) :
    weighted l ρ j (vs++ws) = weighted l ρ j vs + weighted l ρ (j+vs.length) ws := by
  induction vs generalizing j with
  | nil => simp [weighted]
  | cons v vs ih =>
    rw [List.cons_append,weighted,weighted,ih,add_assoc (_ : E2),List.length_cons,
      show j+1+vs.length = j+(vs.length+1) by omega]

theorem weighted_sum (l : Link) (ρ : E2) (j : Nat) (vs : List E2) :
    weighted l ρ j vs = ∑ i ∈ range vs.length, ρ^(2+(j+i)) *
      ((l.groups.map FE2.toE2).getD (j+i) 0 - vs.getD i 0) := by
  induction vs generalizing j with
  | nil => simp [weighted]
  | cons v vs ih =>
    rw [weighted,List.length_cons,sum_range_succ',ih,add_comm]
    simp only [Nat.add_zero,List.getD_cons_zero,List.getD_cons_succ]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    rw [show j+1+i = j+(i+1) by omega]

theorem split_zero (n m : Nat) (b p : List E2) (h : p.length = n+m) :
    Algebra.factor (bitsF 0 (n+m)) b p =
      Algebra.factor (bitsF 0 n) b (p.take n) *
        Algebra.factor (bitsF 0 m) (b.drop n) (p.drop n) := by
  induction n generalizing b p with
  | zero => simp [bitsF,Algebra.factor]
  | succ n ih =>
    cases p with
    | nil => simp at h; omega
    | cons t p =>
      rw [Nat.succ_add,bitsF,Algebra.factor,List.take_succ_cons,bitsF,Algebra.factor,
        List.drop_succ_cons]
      rw [Nat.zero_div,ih _ _ (by simp only [List.length_cons] at h; omega),mul_assoc]
      cases b <;> simp

theorem aligned_drop (l : Link) (off n : Nat) (b p : List E2) (ok : aligned l off b p) :
    aligned l (off+n) (b.drop n) (p.drop n) := by
  intro i hi
  rw [List.length_drop] at hi
  obtain ⟨e,g⟩ := ok (n+i) (by omega)
  rw [Nat.add_assoc,e,g,List.drop_drop]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop,and_self]

def sequential : Nat → List Block → Prop
  | _, [] => True
  | off, d::ds => d.offset = off ∧ sequential (off+d.width) ds

theorem values_length (z : Nat → K) (ds : List Block) (b p : List E2) :
    (values z ds b p).length = ds.length := by
  induction ds generalizing b p with
  | nil => rfl
  | cons d ds ih => rw [values,List.length_cons,ih,List.length_cons]

theorem segment (l : Link) (ρ : FE2) (s : Stack) (pub : Nat → K)
    (ds : List Block) (members : ∀ d ∈ ds, d ∈ blocks.toList)
    (off : Nat) (seq : sequential off ds) (b p : List E2)
    (len : p.length = sizeOfBlocks ds) (ok : aligned l off b p)
    (t : GroupState) (j : Nat) (idx : t.2.2.2.1 = j) (scale : t.2.1.toE2 = ρ.toE2^(1+j)) :
    let v := ds.foldl (groupStep l ρ) t
    v.2.2.2.1 = j+ds.length ∧ v.2.1.toE2 = ρ.toE2^(1+(j+ds.length)) ∧
    v.2.2.2.2.toE2 = t.2.2.2.2.toE2 * Algebra.factor (bitsF 0 (sizeOfBlocks ds)) b p ∧
    groupValue s v = groupValue s t + weighted l ρ.toE2 j (values (Placement.view s pub) ds b p) := by
  induction ds generalizing off b p t j with
  | nil => simp [idx,scale,sizeOfBlocks,bitsF,Algebra.factor,values,weighted]
  | cons d ds ih =>
    rw [sequential] at seq
    obtain ⟨rfl,seq⟩ := seq
    change p.length = d.width + sizeOfBlocks ds at len
    obtain ⟨del,ev⟩ := one_group l ρ t d (members d (by simp)) s pub b p (by omega) ok
    have sc : (groupStep l ρ t d).2.1.toE2 = ρ.toE2^(1+(j+1)) := by
      change (t.2.1*ρ).toE2 = _
      rw [toE2_mul',scale,← pow_succ,Nat.add_assoc]
    have ix : (groupStep l ρ t d).2.2.2.1 = j+1 := congrArg (· + 1) idx
    obtain ⟨a,c,g,h⟩ := ih (fun e he => members e (List.mem_cons_of_mem _ he))
      _ seq _ _ (by rw [List.length_drop]; omega) (aligned_drop l d.offset d.width b p ok)
      _ (j+1) ix sc
    rw [List.foldl_cons,List.length_cons,show j+(ds.length+1) = j+1+ds.length by omega]
    refine ⟨a,c,?_,?_⟩
    · change _ = _ * Algebra.factor (bitsF 0 (d.width + sizeOfBlocks ds)) b p
      rw [g,del,split_zero _ _ _ _ len,mul_assoc]
    · rw [h,ev,scale,idx,← pow_succ,show 1+j+1 = 2+j by omega,values,weighted,add_assoc]
      rfl

end
end Packed674.Shared.PrivateGrid
end ScopePrivateSegments

section ScopePrivateAlignment

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks

def offsets : Nat → List Nat → List Nat
  | _, [] => []
  | off, n::ns => off :: offsets (off+n) ns

theorem sequential_of_offsets (off : Nat) (ds : List Block)
    (h : ds.map Block.offset = offsets off (ds.map Block.width)) : sequential off ds := by
  induction ds generalizing off with
  | nil => trivial
  | cons d ds ih =>
    simp only [List.map_cons,offsets,List.cons.injEq] at h
    exact ⟨h.1,ih _ h.2⟩

theorem both_sequential : sequential 0 leftBlocks ∧ sequential 23 rightBlocks := by
  constructor
  · apply sequential_of_offsets
    rw [leftBlocks,List.map_take,List.map_take,physical_layout.1,physical_layout.2.1]
    rfl
  · apply sequential_of_offsets
    rw [rightBlocks,List.map_drop,List.map_drop,physical_layout.1,physical_layout.2.1]
    rfl

theorem left_aligned (r : Output) (h : Shape (decodeEnd r)) :
    aligned r.link 0 ((decodeEnd r).weights.take 15) ((decodeEnd r).point.take 23) := by
  obtain ⟨_,_,_,hp,hw,_⟩ := h
  intro i hi
  rw [List.length_take,hp] at hi
  have lt : i < 23 := by omega
  constructor
  · rw [Nat.zero_add,toE2_getD]
    simp only [decodeEnd,List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left lt]
  · rw [List.head?_drop,List.getElem?_take,Nat.zero_add,weightAt]
    by_cases b : i < 15
    · have le : i < r.link.weights.length := by simpa [decodeEnd] using
        (show i < (decodeEnd r).weights.length by omega)
      simp [decodeEnd,b,List.getD_eq_getElem?_getD,le]
    · simp [b,show ¬ 23 ≤ i by omega]

theorem right_aligned (r : Output) (h : Shape (decodeEnd r)) :
    aligned r.link 23 ((decodeEnd r).weights.drop 15) (decodeEnd r).ry := by
  obtain ⟨_,hr,_,_,hw,drop⟩ := h
  intro i hi
  rw [hr] at hi
  constructor
  · rw [← drop,toE2_getD]
    simp only [decodeEnd,List.getD_eq_getElem?_getD,List.getElem?_drop]
  · rw [List.head?_drop,List.getElem?_drop,weightAt,ite_eq_right (by omega)]
    by_cases b : i < 15
    · have le : 15+i < r.link.weights.length := by simpa [decodeEnd] using
        (show 15+i < (decodeEnd r).weights.length by omega)
      rw [ite_eq_left (by omega),show 23+i-8 = 15+i by omega]
      simp [decodeEnd,List.getD_eq_getElem?_getD,le]
    · rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega)]
      rfl

end
end Packed674.Shared.PrivateGrid
end ScopePrivateAlignment

section ScopePrivateOpening

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks groupStep groupStart groupValue
  checkedData liveCache liveLay liveOk

theorem group_equations (x : Hdr) (s : Stack) (r : Output) (ρ : FE2)
    (shape : Shape (decodeEnd r)) : GroupEquations x s r ρ := by
  let p := decodeEnd r
  let l := r.link
  let pub := publicWords x
  let z := Placement.view s pub
  let t := groupStart l ρ
  have n : (p.point.take 23).length = sizeOfBlocks leftBlocks := by
    rw [List.length_take,phase_sizes.1,show p.point.length = 44 from shape.2.2.2.1]
    rfl
  have m : p.ry.length = sizeOfBlocks rightBlocks := shape.2.1.trans phase_sizes.2.symm
  have first : t.2.2.2.1 = 0 ∧ t.2.1.toE2 = ρ.toE2^(1+0) ∧ t.2.2.2.2.toE2 = 1 := by
    simp [t,groupStart]
  obtain ⟨ix,sc,del₁,val₁⟩ := segment l ρ s pub leftBlocks (fun _ h => by rw [leftBlocks] at h; exact List.mem_of_mem_take h)
    0 both_sequential.1 _ _ n (left_aligned r shape) t 0 first.1 first.2.1
  obtain ⟨_,_,del₂,val₂⟩ := segment l ρ s pub rightBlocks (fun _ h => by rw [rightBlocks] at h; exact List.mem_of_mem_drop h)
    23 both_sequential.2 _ _ m (right_aligned r shape) _ _ ix sc
  have split : blocks.toList = leftBlocks ++ rightBlocks := by
    rw [leftBlocks,rightBlocks,List.take_append_drop]
  have total : weighted l ρ.toE2 0 (groupValues p z) = groupPart p x s ρ.toE2 := by
    rw [weighted_sum,group_count]
    simp only [Nat.zero_add,groupPart,p,decodeEnd,z,pub,l]
  rw [groupValues,weighted_append,values_length] at total
  unfold GroupEquations groupResult
  rw [split,List.foldl_append]
  constructor
  · rw [del₂,del₁,first.2.2,one_mul,phase_sizes.1,phase_sizes.2]
    rfl
  · rw [val₂,val₁,add_assoc,← total]

theorem final_opening (x : Hdr) (flag : Lvm6.V.flagB = true) (stmt : Digest) (s : Stack)
    (raw : ByteArray) (out : Packed674.Compact.Result × Extra)
    (ok : (out.2.combined (out.1.claim x)).dec.Holds 21 s) :
    ∀ e, captured stmt raw out e → Shape e.p → e.holds x stmt s :=
  opening_holds x flag stmt s raw out (group_equations x s) ok

end
end Packed674.Shared.PrivateGrid
end ScopePrivateOpening
