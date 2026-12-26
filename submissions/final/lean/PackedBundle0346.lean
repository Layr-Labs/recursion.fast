import PackedBundle0345
import Batteries.Tactic.OpenPrivate
import PackedBundle0342
import PackedBundle0341
import PackedBundle0338
import CompactBVerify

section ScopePackedBEEPRound


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor} {price : Nat} {s : RState} {out : ForInStep RState}

structure Round.Layout {n : Nat} (e : Round n) (L : Log) (j : Nat) (c t : Cursor)
    (ss : Array Packed674.Sample) : Prop where
  chain : Machine.Chain L e.segment.query
  finish : Finish L e.segment.query t.st e.segment.draw
  payload : ∃ v nonce : ByteArray, v.size = (10+j)*16 ∧ nonce.size = 8 ∧
    e.segment.query = digestBytes c.st ++ ((c.pending ++ v) ++ nonce) ∧ e.data = BEEP.data ss v

structure StepResult {n : Nat} (e : Round n) (L : Log) (price j : Nat) (c t : Cursor)
    (s z : RState) : Prop where
  seen : e.segment.Observed L price
  layout : e.Layout L j c t s.2.1
  next : z.2.2.2 = [j+1:4]
  pair : z.1 = s.1.push e.pairFE
  checks : e.data.cs = s.2.1.toList
  claim : z.2.2.1.toE2 = e.data.next s.2.2.1.toE2 (e.a.toE2,e.b.toE2)

def Fresh {m : Nat} (e : Round (m+2)) (ss : List Check) :=
  ∃ fresh, ss = e.out ++ fresh ∧
    ∀ i, readIn fresh (packProbes m 1 (fun j => (Fin.tail (Fin.tail e.segment.fields)) (Fin.cast (one_mul _) j)) i)

-- The full fresh check is determined by the previous answer vector
-- and the sixteen pending bytes in the following query.
def Round.fresh {m : Nat} (e : Round (m+2)) (bytes : ByteArray) : Packed674.Sample :=
  let v := Fin.tail (Fin.tail e.segment.draw)
  ⟨val (v 0),List.ofFn (val ∘ Fin.tail v),readE bytes 0⟩

theorem live_round {j m : Nat} (run : Success L (roundStep price s) c out t)
    (ha : Anchored L c.st) (range : s.2.2.2 = [j:4]) (small : j < 3) (hm : 3-j = m+1) :
    ∃ (z : RState) (e : Round (m+2)), out = .yield z ∧ StepResult e L price j c t s z ∧
      Fresh e z.2.1.toList ∧ t.pending.size = 16 ∧
      z.2.1.toList = e.out ++ [e.fresh t.pending] := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,len,rfl⟩ := take_ok hu
  obtain ⟨sz,mem,paid,eq,_,_,emp⟩ := group_ok hw
  obtain ⟨md,rfl⟩ := advance_ok hd
  rw [emp,ByteArray.append_empty] at md
  rw [ite_eq_left small] at run
  obtain ⟨f,b,hb,run⟩ := success_bind run
  obtain ⟨x,g,hx,run⟩ := success_bind run
  obtain ⟨y,p,hy,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mf,rfl⟩ := advance_ok hb
  rw [ByteArray.append_empty] at mf
  rw [hm] at hx
  obtain ⟨ds,fin,eg,ex,wx,_⟩ := BEEP.sample rfl hx
  unfold Wire.field at hy
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hy
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,_,size,rfl⟩ := take_ok hq
  let nonce := c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : Segment (m+2+2) := ⟨query,consDraw w.st (consDraw d (consDraw f ds))⟩
  let e : Round (m+2) := ⟨data s.2.1 v,z,a,val d,Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query g.st z.draw :=
    finish_cons mem (finish_cons md (finish_cons mf fin))
  refine ⟨_,e,rfl,⟨⟨endDraw.record,paid⟩,⟨ha.extend _,endDraw,
    v,nonce,len,?_,rfl,rfl⟩,rfl,rfl,rfl,update_correct _ _ _ _⟩,?_,?_,?_⟩
  · dsimp only at sz
    unfold nonce
    rw [ByteArray.size_extract]
    omega
  · refine ⟨[{x with target := readE bytes 0}],?_,?_⟩
    · dsimp only
      rw [Array.toList_push,advance_eq]
      rfl
    · exact fresh_probe f ds _ ex wx
  · dsimp only
    rw [ByteArray.size_append,eg,size]; rfl
  · dsimp only
    rw [Array.toList_push,advance_eq,eg,ByteArray.empty_append]
    simp only [Round.fresh,e,z,consDraw,Fin.tail_cons,Fin.cons_zero]
    cases x
    simp only at ex wx
    subst_vars
    rfl

end
end Packed674.BEEP

end ScopePackedBEEPRound

section ScopePackedBEEPSix

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

variable {L : Log} {q : ByteArray} {endState : Digest}

def flatten (u : Fin 6 → Draw 5) : Draw 30 := fun j =>
  u ⟨j.val/5,by omega⟩ ⟨j.val%5,by omega⟩

theorem pack_flatten (u : Fin 6 → Draw 5) (i : Fin 6) :
    packProbes 3 6 (Wire.fieldOf ∘ flatten u) i =
      (Wire.fieldOf (u i 0),fun j => Wire.fieldOf (u i ⟨2+j.val,by omega⟩)) := by
  refine Prod.ext ?_ ?_
  · change Wire.fieldOf (u ⟨(i.val * 5)/5,_⟩ ⟨(i.val * 5)%5,_⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  · funext j
    change Wire.fieldOf (u ⟨(i.val * 5+2+j.val)/5,_⟩ ⟨(i.val * 5+2+j.val)%5,_⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega

theorem join_five {n : Nat} {e : Digest} {ds : Draw 5} {xs : Draw (n+5)}
    (head : Finish L q e ds)
    (pref : ∀ i : Fin 5, xs ⟨i.val,by omega⟩ = ds i)
    (tail : Finish L (digestBytes e) endState (fun i : Fin n => xs ⟨5+i.val,by omega⟩)) :
    Finish L q endState xs := by
  simp only [Finish] at head ⊢
  obtain ⟨h0,h1,h2,h3,h4,last⟩ := head
  change digestBytes (ds 4) = digestBytes e at last
  rw [← last] at tail
  change (q,xs ⟨0,_⟩) ∈ L ∧ (digestBytes (xs ⟨0,_⟩),xs ⟨1,_⟩) ∈ L ∧
    (digestBytes (xs ⟨1,_⟩),xs ⟨2,_⟩) ∈ L ∧ (digestBytes (xs ⟨2,_⟩),xs ⟨3,_⟩) ∈ L ∧
    (digestBytes (xs ⟨3,_⟩),xs ⟨4,_⟩) ∈ L ∧
      Finish L (digestBytes (xs ⟨4,_⟩)) endState (fun i : Fin n => xs ⟨i.val+5,by omega⟩)
  have tail_eq : (fun i : Fin n => xs ⟨i.val+5,by omega⟩) =
      fun i : Fin n => xs ⟨5+i.val,by omega⟩ := by funext i; congr 1; apply Fin.ext; dsimp; omega
  have hp (j : Nat) (hj : j < 5) : xs ⟨j,by omega⟩ = ds ⟨j,hj⟩ := pref ⟨j,hj⟩
  rw [hp 0 (by decide),hp 1 (by decide),hp 2 (by decide),hp 3 (by decide),hp 4 (by decide),tail_eq]
  exact ⟨h0,h1,h2,h3,h4,tail⟩

theorem six_finish (u : Fin 6 → Draw 5) (e₀ e₁ e₂ e₃ e₄ : Digest)
    (h₀ : Finish L q e₀ (u 0))
    (h₁ : Finish L (digestBytes e₀) e₁ (u 1))
    (h₂ : Finish L (digestBytes e₁) e₂ (u 2))
    (h₃ : Finish L (digestBytes e₂) e₃ (u 3))
    (h₄ : Finish L (digestBytes e₃) e₄ (u 4))
    (h₅ : Finish L (digestBytes e₄) endState (u 5)) :
    Finish L q endState (flatten u) := by
  refine join_five (n := 25) h₀ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 20) h₁ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 15) h₂ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 10) h₃ (by intro i; fin_cases i <;> rfl) ?_
  refine join_five (n := 5) h₄ (by intro i; fin_cases i <;> rfl) ?_
  convert h₅ using 1
  funext i
  fin_cases i <;> rfl

end
end Packed674.BEEP

end ScopePackedBEEPSix

section ScopePackedDispatch

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot LeanVM.Parameters
open Future
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

abbrev Dispatch := Log → ByteArray → Log → Test

def demands (f : Dispatch) : Demand := fun pre q t =>
  -- Only terminal transcript queries may reserve terminal test capital.
  -- In particular, an absent history must not trigger the grid fallback.
  t = if q.size = 69 ∨ q.size = 261 then Test.skip
      else if Chain pre q then f pre q (history pre q) else Test.skip

variable {L t : Log} {q : ByteArray} {a : Digest}

theorem History.prefix (h : History L q t) (clean : ¬FullBad L)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail) : History pre q t := by
  subst L
  have hp := h.earlier clean pre.length (by simp)
    (by simp) pre.length le_rfl
  simpa only [List.append_assoc,List.take_left] using hp

theorem History.issued (h : History L q t) (clean : ¬FullBad L) (f : Dispatch)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail)
    (size : q.size ≠ 69 ∧ q.size ≠ 261) :
    pre ≠ [] ∧ (schedule (demands f)).issue pre q = (f pre q t).run := by
  have hp := h.prefix clean eq
  subst L
  have ok := not_fullBad_of_append (not_fullBad_of_append clean)
  refine ⟨hp.ne,schedule_issues ?_ hp.chain ok⟩
  have e : demands f pre q (f pre q t) := by
    unfold demands
    rw [hp.canonical ok,ite_eq_right (not_or.mpr size),ite_eq_left hp.chain]
  exact ⟨e,fun _ e' => congrArg Test.run (Eq.trans e' (Eq.symm e))⟩

theorem History.fields {n : Nat} {s : BEEP.Segment (n+1)} (h : History L s.query t)
    (clean : ¬FullBad L) (f : Dispatch) (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (size : s.query.size ≠ 69 ∧ s.query.size ≠ 261)
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1))
    (fixed : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (f pre s.query t).run = (Test.fields price bad bound).run) :
    s.Assigned L (schedule (demands f)) price bad := by
  intro pre tail eq
  obtain ⟨ne,issue⟩ := h.issued clean f eq size
  exact ⟨ne,issue.trans (fixed pre tail eq)⟩

end
end Packed674.Machine
end ScopePackedDispatch

section ScopePackedRaggedParentHitKey


open private Lvm.Bip.dg_toList_append_mchg from BipartiteMerkle
open private Lvm.Bip.dg_drop_32_append_mchg from BipartiteMerkle

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}

theorem pair_length (l : Layer) (i : Nat) (a b : Digest) :
    (l.pair i a b).size = 69 := by
  simp [Layer.pair,Layer.header,ByteArray.size]

theorem classify_request (pos : 0 < i) (hi : i < 2*l.count) (req : l.NodeRequest i q) :
    classify q = some (decide (q.size = 69), l.idx, i.log2, offset i, bytes l.idx i.log2) := by
  rcases req with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
  · exact classify_key pos hi (.inl (pair_length l i x y)) (index_keys l i hi _).1
  · apply classify_key pos hi _ (index_keys l i hi _).1
    right
    rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [Layer.header,ByteArray.size]]

theorem pair_child (l : Layer) (p : Nat) (a b : Digest) (bit : Nat) :
    childMchg (l.width (2*p)) (l.pair p a b) bit =
      trimMchg (l.width (2*p)) (if bit = 0 then a else b) := by
  let x := trimMchg (l.width (2*p)) a
  let y := trimMchg (l.width (2*p)) b
  have eq : Lvm.FS.qb (l.pair p a b) = x.toList ++ y.toList ++ (l.header p).data.toList := by
    simp [Lvm.FS.qb,Layer.pair,x,y,ByteArray.data_append]; rfl
  unfold childMchg Lvm.FS.win
  rw [eq]
  by_cases hb : bit = 0
  · rw [ite_eq_left hb,ite_eq_left hb,List.drop_zero,List.append_assoc,Lvm.Bip.dg_toList_append_mchg]
    exact trimMchg_idempotent _ _
  · rw [ite_eq_right hb,ite_eq_right hb,Lvm.Bip.dg_drop_32_append_mchg]
    exact trimMchg_idempotent _ _

end
end Packed674.Binding

end ScopePackedRaggedParentHitKey

section ScopePackedRaggedParentHitCut


namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p s cutoff : Nat} {q : ByteArray} {L R : Log} {a root : Digest}

theorem unique_cut (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬Lvm.FS.FullBad L)
    (hp : p < l.count) (miss : p ∉ exceptions l R) (root : Digest) :
    l.Unambiguous (L.take cutoff) root p := by
  obtain ⟨suffix,rfl⟩ := sub
  rw [List.take_append_of_le_length le]
  have ok := Lvm.FS.not_fullBad_of_append (Lvm.FS.not_fullBad_of_append
    (show ¬Lvm.FS.FullBad ((R.take cutoff ++ R.drop cutoff) ++ suffix) by
      rwa [List.take_append_drop]))
  apply unique_path ok hp _ root
  intro bad
  obtain ⟨h,hh⟩ := mem_filter.mp bad
  refine miss (mem_filter.mpr ⟨h,?_⟩)
  obtain ⟨n,hn,hn'⟩ := mem_biUnion.mp hh
  obtain ⟨j,hj,hpos⟩ := mem_biUnion.mp hn'
  refine mem_biUnion.mpr ⟨n,hn,mem_biUnion.mpr ⟨j,?_,hpos⟩⟩
  have more := ragMchgHitNodes_subset_append l.idx (n+1) (suffix := R.drop cutoff) hj
  rwa [List.take_append_drop] at more

theorem narrow_hit (top : ¬ragBadTop28 L) (hi : 1 < i) (hit : Hit l L i) : l.width i < 31 := by
  have dep : 1 ≤ i.log2 := by
    have hu := ((Nat.log2_eq_iff (by omega : i ≠ 0)).mp rfl).2
    by_contra! h
    rw [show i.log2 = 0 by omega] at hu
    omega
  by_contra! wide
  have bound : bytes l.idx i.log2 ≤ 31 := by
    rw [bytes, ite_eq_right (by omega : ¬ i.log2 = 0)]
    have htab : (List.range 26).all (fun r => decide (Layer.widthByRem l.idx r ≤ 31)) = true := by
      cases l <;> decide
    have hr : height l.idx - i.log2 < 26 := by unfold height; split_ifs <;> omega
    exact of_decide_eq_true (List.all_eq_true.mp htab _ (List.mem_range.mpr hr))
  have eq : bytes l.idx i.log2 = mchgTopBytes :=
    Nat.le_antisymm bound (by rw [node_width]; exact wide)
  obtain ⟨_,t,ht,hm⟩ := mem_filter.mp hit
  rw [List.getElem?_eq_getElem ht] at hm
  obtain ⟨isInt,key,seen⟩ := hm
  exact top ⟨t,ht,l.idx,i.log2,dep,eq,isInt,offset i,key,seen⟩

end
end Packed674.Binding

end ScopePackedRaggedParentHitCut

section ScopePackedBEEPWeights


-- Endpoint projection and transfer, adapted from #901 BalancedProof4 and 5.
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

abbrev PolyWeight := E2[X] →ₗ[E2] E2
abbrev Recode := Tup E2 4 →ₗ[E2] E2[X]

def atField (z : E2) : PolyWeight where
  toFun P := P.eval z
  map_add' := by intros; simp
  map_smul' := by intros; simp [smul_eq_C_mul]

def powerChecks (lam : E2) : List Check → PolyWeight
  | [] => 0
  | c::cs => atField c.z.toE2 + lam • powerChecks lam cs

def transfer (enc : Recode) (W : PolyWeight) (lam : E2) (cs : List Check) :
    Tup E2 4 →ₗ[E2] E2 := (W + lam • powerChecks lam cs).comp enc

theorem power_eval (lam : E2) (cs : List Check) (T : E2[X]) :
    powerChecks lam cs T = (batchPoly (fun c => T.eval c.z.toE2) cs).eval lam := by
  induction cs with
  | nil => simp [powerChecks,batchPoly]
  | cons c cs ih =>
    simp only [powerChecks,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ih,
      batchPoly,eval_add,eval_C,eval_mul,eval_X]
    rfl

theorem transfer_eval (enc : Recode) (W : PolyWeight) (lam : E2) (cs : List Check)
    (P : Tup E2 4) :
    transfer enc W lam cs P =
      (batchWith (W (enc P)) (fun c => (enc P).eval c.z.toE2) cs).eval lam := by
  simp only [transfer,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,power_eval,batchWith,eval_add,eval_C,eval_mul,eval_X]

def constantTuple : E2[X] →ₗ[E2] Tup E2 0 where
  toFun T := fun _ => T
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def laneProduct {m : Nat} (ws : List FE2) (v : Fin m → Bool) : E2 :=
  ∏ i : Fin m, if v i then (ws.getD i.val 0).toE2 else 1 - (ws.getD i.val 0).toE2

theorem lane_product_cons {m : Nat} (w : FE2) (ws : List FE2) (v : Fin (m+1) → Bool) :
    laneProduct (w :: ws) v =
      (if v 0 then w.toE2 else 1 - w.toE2) * laneProduct ws (Fin.tail v) := by
  rw [laneProduct,Fin.prod_univ_succ,laneProduct]
  simp only [Fin.val_zero,Fin.val_succ,List.getD_cons_zero,List.getD_cons_succ]
  rfl

theorem fold_weight_expand {m : Nat} (W : Tup E2 (m+1) →ₗ[E2] E2)
    (α : E2) (P : Tup E2 m) :
    foldFn W α P =
      W (fun v => (if v 0 then α else 1 - α) • P (Fin.tail v)) := by
  have e : (fun v : Fin (m+1) → Bool => (if v 0 then α else 1 - α) • P (Fin.tail v)) =
      joinT ((1 - α) • P) (α • P) := by
    funext v
    simp only [joinT,Pi.smul_apply]
    split <;> rfl
  rw [e,map_joinT,foldFn_apply]
  simp only [map_smul,smul_eq_mul]

def Block.alphas (b : Block) := [b.first.a,b.second.a,b.third.a,b.last.a]

def projected (b : Block) (W : Tup E2 4 →ₗ[E2] E2) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W b.first.a.toE2) b.second.a.toE2) b.third.a.toE2)
    b.last.a.toE2).comp constantTuple

theorem projected_eq {k : Fin 3} (x : Position k → Word) (s : LayerState x 4) (b : Block) (T : E2[X]) :
    (endpoint x s b).weight (fun _ => T) = projected b s.weight T := rfl

theorem projected_expand (b : Block) (W : Tup E2 4 →ₗ[E2] E2) (T : E2[X]) :
    projected b W T = W (fun v => laneProduct b.alphas v • T) := by
  simp only [projected,LinearMap.comp_apply,constantTuple,LinearMap.coe_mk,AddHom.coe_mk,
    fold_weight_expand]
  apply congrArg W
  funext v
  rw [Block.alphas,lane_product_cons,lane_product_cons,lane_product_cons,lane_product_cons]
  simp [laneProduct,mul_smul]

theorem transfer_message (b : Block) (W : Tup E2 4 →ₗ[E2] E2) (l : Fin 3)
    (n : Nat) (r : E2) (ss : List Check) (T : Tup E2 4) :
    transfer (lowRecode 4 (bits l) n) (projected b W) r ss T =
      (batchWith (projected b W (message n (interleaved l T)))
        (fun s => (message n (interleaved l T)).eval s.z.toE2) ss).eval r := by
  rw [transfer_eval,recode_eq]

end
end Packed674.BEEP

end ScopePackedBEEPWeights

section ScopePackedBEEPLast


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor} {price : Nat} {s : RState} {out : ForInStep RState}

theorem last_round (run : Success L (roundStep price s) c out t)
    (ha : Anchored L c.st) (range : s.2.2.2 = [3:4]) :
    ∃ (z : RState) (e : Round 0), out = .yield z ∧ StepResult e L price 3 c t s z ∧
      z.2.1.toList = e.out ∧ t.pending = .empty := by
  have nxt : Std.Stream.next? s.2.2.2 = some (3,[3+1:4]) := by rw [range]; rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,len,rfl⟩ := take_ok hu
  obtain ⟨sz,mem,paid,eq,_,_,emp⟩ := group_ok hw
  obtain ⟨md,rfl⟩ := advance_ok hd
  rw [emp,ByteArray.append_empty] at md
  rw [ite_eq_right (by decide : ¬3 < 3)] at run
  obtain ⟨rfl,rfl⟩ := pure_ok run
  let nonce := c.pi.extract (c.k+(10+3)*16) (c.k+(10+3)*16+8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : Segment 2 := ⟨query,consDraw w.st (consDraw d Fin.elim0)⟩
  let e : Round 0 := ⟨data s.2.1 v,z,a,val d,Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query d z.draw :=
    finish_cons mem (finish_cons md (show Finish L (digestBytes d) d Fin.elim0 from rfl))
  refine ⟨_,e,rfl,⟨⟨endDraw.record,paid⟩,⟨ha.extend _,endDraw,
    v,nonce,len,?_,rfl,rfl⟩,rfl,rfl,rfl,update_correct _ _ _ _⟩,advance_eq _ _ _ _,rfl⟩
  dsimp only at sz
  unfold nonce
  rw [ByteArray.size_extract]
  omega

theorem Finish.anchor {n : Nat} {q : ByteArray} {d : Digest} {ds : Draw (n+1)}
    (chain : Machine.Chain L q) (h : Finish L q d ds) : Anchored L d := by
  induction n generalizing q with
  | zero =>
    rw [Finish,Finish] at h
    have e : ds 0 = d := by
      have hh := congrArg ByteArray.data h.2
      exact Vector.toArray_injective hh
    exact ⟨_,chain,by rw [← e]; exact h.1⟩
  | succ n ih =>
    rw [Finish] at h
    have a : Anchored L (ds 0) := ⟨q,chain,h.1⟩
    exact ih (by simpa using a.extend ByteArray.empty) h.2

end
end Packed674.BEEP

end ScopePackedBEEPLast

section ScopePackedBEEPSeeds



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}

def axes4 (s : Packed674.Sample) : Probe 4 := (s.z.toE2,axes 4 s.weights)
def probeFull (d : Draw 5) : Probe 4 :=
  (Wire.fieldOf (d 0),Fin.cons (Wire.fieldOf (d 1)) fun j => Wire.fieldOf (d ⟨2+j.val,by omega⟩))

def fullRead (cs : List Packed674.Sample) (p : Probe 4) :=
  ∃ s ∈ cs, p = axes4 s

theorem full_to_read {cs : List Packed674.Sample} {fields : Fin 30 → E2} {i : Fin 6}
    (h : fullRead cs (fullProbes fields i)) : readIn cs (packProbes 3 6 fields i) := by
  obtain ⟨s,hs,eq⟩ := h
  refine ⟨s,hs,Prod.ext ?_ ?_⟩
  · simpa only [fullProbes,axes4] using congrArg Prod.fst eq
  · simpa only [fullProbes,axes4,axes,Fin.tail_cons] using congrArg Fin.tail (congrArg Prod.snd eq)

theorem full_flatten (u : Fin 6 → Draw 5) (i : Fin 6) :
    fullProbes (Wire.fieldOf ∘ flatten u) i = probeFull (u i) := by
  have one : packPadding 3 6 (Wire.fieldOf ∘ flatten u) i = Wire.fieldOf (u i 1) := by
    change Wire.fieldOf (u ⟨(i.val * 5+1)/5,_⟩ ⟨(i.val * 5+1)%5,_⟩) = _
    congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  rw [fullProbes,probeFull,pack_flatten,one]

def sampleOf (d : Draw 5) : Packed674.Sample := ⟨val (d 0),List.ofFn (val ∘ Fin.tail d),0⟩

theorem sample5 {q : ByteArray} {z : FE2} {s : Packed674.Sample}
    (mem : (q,c.st) ∈ L) (empty : c.pending = .empty) (he : Wire.fieldOf c.st = z.toE2)
    (run : Success L (Wire.sample z 4) c s t) :
    ∃ ds : Draw 5, Finish L q t.st ds ∧ t.pending = .empty ∧
      axes4 s = probeFull ds ∧ ds 0 = c.st ∧ s = sampleOf ds := by
  obtain ⟨d,h,emp,zs,ws,zero⟩ := BEEP.sample empty run
  refine ⟨consDraw c.st d,finish_cons mem h,emp,?_,rfl,?_⟩
  case refine_2 =>
    have e : z = val c.st := FE2.toE2_injective he.symm
    rw [sampleOf,consDraw,Fin.cons_zero,Fin.tail_cons,← e,← ws,← zs,← zero]
  rw [axes4,probeFull,zs,ws,← he]
  refine Prod.ext rfl ?_
  change axes 4 (List.ofFn (val ∘ d)) = _
  rw [axes]
  apply congrArg₂ Fin.cons
  · rw [List.ofFn_succ,List.headD_cons]
    rfl
  funext j
  rw [axis_val]
  have idx : (⟨2+j.val,by omega⟩ : Fin 5) = j.succ.succ := Fin.ext (by simp; omega)
  rw [idx,consDraw,Fin.cons_succ]

def seedStep (_ : Nat) (ss : Array Packed674.Sample) : Read (ForInStep (Array Packed674.Sample)) := do
  let d ← Wire.advance
  let s ← Wire.sample (val d) 4
  return .yield (ss.push s)

theorem one_seed {ss : Array Packed674.Sample} {out : ForInStep (Array Packed674.Sample)}
    {j : Nat} (empty : c.pending = .empty) (h : Success L (seedStep j ss) c out t) :
    ∃ s ds, out = .yield (ss.push s) ∧ Finish L (digestBytes c.st) t.st ds ∧
      t.pending = .empty ∧ axes4 s = probeFull ds ∧ s = sampleOf ds := by
  unfold seedStep at h
  obtain ⟨d,u,hd,h⟩ := success_bind h
  obtain ⟨s,w,hs,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [empty,ByteArray.append_empty] at mem
  obtain ⟨ds,fin,emp,axis,_,exactSample⟩ := sample5 (c := {c with st := d,pending := .empty}) (z := val d) mem rfl rfl hs
  exact ⟨s,ds,rfl,fin,emp,axis,exactSample⟩

end
end Packed674.BEEP

end ScopePackedBEEPSeeds

section ScopePackedSeedView




namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS
set_option maxRecDepth 6000

theorem seed_suffix (c : Cursor) (hn : c.k + 40 ≤ c.pi.size) :
    win (seedQuery c) ((seedQuery c).size-40) = seedRoot c := by
  let cap := c.pi.extract c.k (c.k+32)
  let nonce := c.pi.extract (c.k+32) (c.k+40)
  have hc : cap.size = 32 := by unfold cap; rw [ByteArray.size_extract]; omega
  have h8 : nonce.size = 8 := by unfold nonce; rw [ByteArray.size_extract]; omega
  have root : (seedRoot c).toList = cap.data.toList := by
    apply List.ext_getElem
    · simp [show cap.data.size = 32 from hc]
    intro i hi hj
    have hl : i < cap.size := by simpa using hj
    simp only [seedRoot,Vector.getElem_toList,Vector.getElem_ofFn]
    exact getElem!_pos cap i hl
  let pre := digestBytes c.st ++ c.pending
  have eq : seedQuery c = pre ++ (cap ++ nonce) := by
    simp only [seedQuery,pre,cap,nonce,ByteArray.append_assoc]
  have len : pre.data.toList.length = pre.size := by simp
  rw [eq,ByteArray.size_append,@ByteArray.size_append cap nonce,hc,h8,
    show pre.size + (32+8) - 40 = pre.data.toList.length by omega]
  unfold win qb
  rw [@ByteArray.data_append pre (cap ++ nonce),Array.toList_append,List.drop_left,ByteArray.data_append,
    Array.toList_append,← root,Scheme.dg_toList_append]

end Packed674.Wire

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

def frozenPrefix (pre : Log) (root : Digest) :=
  pre.take ((pre.map Prod.snd).idxOf root + 1)

variable {L pre tail : Log} {j : Fin L.length} {l : Layer} {root a : Digest} {q : ByteArray}

theorem frozen_prefix (e : RootEntry l L root j) (eq : L = (pre ++ [(q,a)]) ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.append_assoc,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]

end
end Packed674.Machine

end ScopePackedSeedView

section ScopePackedHistoryAt



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L : Log} {v : Proof} {p : Nat} {s : Digest}

theorem At.prev (a : At L v (p+1) s) :
    ∃ d, fmPrev (target v) zeroDL L p = some d ∧ (target v p d,s) ∈ L := by
  have h := a.answer
  rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,found⟩ := h
  obtain ⟨⟨q,x⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some eq
  simp only [decide_eq_true_eq] at same
  change q = target v p d at same
  subst q
  exact ⟨d,hd,List.mem_of_find?_eq_some eq⟩

theorem size_target (v : Proof) (p : Nat) (s : Digest) :
    (digestBytes s ++ piece v (span p)).size ≤ queryCap := by
  have limit := (span_valid p).2.2
  have h : (digestBytes s).size = 32 := s.size_toArray
  rw [ByteArray.size_append,h,piece,ByteArray.size_extract]
  unfold queryCap
  omega

attribute [local irreducible] span
theorem At.history (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ t.length = p := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      exact ⟨_,.start mem ver (size_target v 1 s),rfl⟩
    | succ p =>
      obtain ⟨t,h,len⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      exact ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ len⟩

theorem At.extends (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (b : ByteArray) (cap : (digestBytes s ++ b).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ b) t ∧ t.length = p := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨d,prev,mem⟩ := a.prev
    obtain ⟨t,h,len⟩ := At.history (p := p) (L := L) (v := v) (s := d)
      ⟨a.unique,by omega,prev⟩ ver
    exact ⟨_,.next h mem cap,congrArg Nat.succ len⟩

end Packed674.Machine.Chain

end ScopePackedHistoryAt

section ScopePackedBEEPGrid


-- Grid interpolation and vanishing high coefficients, adapted from #901.
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem high_message_split {k n : Nat} (hk : k < 64) (hn : n ≤ 2^k)
    (a : Nat → E2) :
    Basis.message (2^k+n) a =
      Basis.message (2^k) a + Basis.message n (fun j => a (2^k+j)) *
        (normVanishing k).map (algebraMap K E2) := by
  unfold Basis.message
  rw [sum_range_add,sum_mul]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun i hi => ?_
  rw [Lvm6.Subfield32.X.novel_two_pow_add hk ((mem_range.mp hi).trans_le hn),
    Polynomial.map_mul,mul_assoc]
theorem message_grid_value (n : Nat) (hn : n ≤ 64) (v : Nat → E2) (i : Nat) :
    Lvm.Nb.encN Lvm6.Subfield32.point (fun j : Fin (2^n) => v j.val) i =
      (message (2^n) v).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) := by
  rw [Lvm.Nb.encN,message,← Fin.sum_univ_eq_sum_range
    (fun j => C (v j) * (novel j).map (algebraMap K E2)) (2^n),eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val < 2^64 := j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)
  rw [Lvm6.Subfield32.X.novelX_ptK hj,eval_mul,eval_C,eval_map,eval₂_at_apply]

theorem inverse_message_tail (n : Nat) (hn : n ≤ 16) (v : Nat → E2) (T : E2[X])
    (zero : ∀ i < 2^n, (T - message (2^n) v).eval
      (algebraMap K E2 (Lvm6.Subfield32.point i)) = 0)
    (j : Nat) (hj : j < 2^n) :
    coeffsAt Lvm6.Subfield32.point 16 n 0
      (fun i => T.eval (algebraMap K E2 (Lvm6.Subfield32.point i))) j = v j := by
  let c : Fin (2^n) → E2 := fun j => v j.val
  let y := fun i => T.eval (algebraMap K E2 (Lvm6.Subfield32.point i))
  have hc : ∀ i < 2^n, Lvm.Nb.encN Lvm6.Subfield32.point c i = y i := by
    intro i hi
    have e := zero i hi
    rw [eval_sub,sub_eq_zero] at e
    exact (message_grid_value n (by omega) v i).trans e.symm
  exact congrFun (Lvm.Nb.coeffs_unique Lvm6.Subfield32.point_xor
    (Lvm6.Subfield32.point_injOn_N (by decide : 16 ≤ 64)) hn y c hc) ⟨j,hj⟩

theorem high_zero (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n) (v : Nat → E2)
    (i : Nat) (hi : i < 2^n) :
    (message (2^n+4) v - message (2^n) v).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) = 0 := by
  have vanish : vanishingAt n (Lvm6.Subfield32.point i) = 0 :=
    (vanishingAt_eq_zero_iff _ _).mpr (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  rw [high_message_split (by omega) hs,add_sub_cancel_left,eval_mul,eval_map,eval₂_at_apply,
    eval_normVanishing,normVanishingAt,vanish,zero_mul,map_zero,mul_zero]

theorem lane_inverse (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n)
    (v : Nat → E2) (w : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < 2^n) :
    laneCoefficient 4 n r j (fun x => w x • message (2^n+4) v) =
      w (laneBits 4 r) * v j := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,inverse_message_tail n hn _ _ (high_zero n hn hs v) j hj]

theorem recode_lane (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n) (v : Nat → E2)
    (w : (Fin 4 → Bool) → E2) :
    lowRecode 4 n (2^(4+n)) (fun x => w x • message (2^n+4) v) =
      message (2^(4+n)) (fun i => w (laneBits 4 (i%16)) * v (i/16)) := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [pow_add,show (2:Nat)^4=16 by decide] at h
  exact congrArg (fun t => C t * (novel i).map (algebraMap K E2))
    (lane_inverse n hn hs v w (i%16) (i/16) (by omega))

theorem lane_exact (n : Nat) (hn : n ≤ 16) (v : Nat → E2)
    (w : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < 2^n) :
    laneCoefficient 4 n r j (fun x => w x • message (2^n) v) =
      w (laneBits 4 r) * v j := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,inverse_message_tail n hn v (message (2^n) v) (by simp) j hj]

theorem recode_exact (n : Nat) (hn : n ≤ 16) (v : Nat → E2) (w : (Fin 4 → Bool) → E2) :
    lowRecode 4 n (2^(4+n)) (fun x => w x • message (2^n) v) =
      message (2^(4+n)) (fun i => w (laneBits 4 (i%16)) * v (i/16)) := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [pow_add,show (2:Nat)^4=16 by decide] at h
  exact congrArg (fun t => C t * (novel i).map (algebraMap K E2))
    (lane_exact n hn v w (i%16) (i/16) (by omega))

end
end Packed674.BEEP

end ScopePackedBEEPGrid

section ScopePackedBEEPCapture



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

open Adaptive.DensePruning

def Block.Layout (b : Block) (L : Log) (c t : Cursor) (ss : Array Packed674.Sample) :=
  ∃ (u v w : Cursor) (s₁ s₂ s₃ : Array Packed674.Sample),
    b.first.Layout L 0 c u ss ∧ b.second.Layout L 1 u v s₁ ∧
    b.third.Layout L 2 v w s₂ ∧ b.last.Layout L 3 w t s₃ ∧
    u.pending.size = 16 ∧ v.pending.size = 16 ∧ w.pending.size = 16 ∧ t.pending = .empty ∧
    b.second.data.cs = b.first.out ++ [b.first.fresh u.pending] ∧
    b.third.data.cs = b.second.out ++ [b.second.fresh v.pending] ∧
    b.last.data.cs = b.third.out ++ [b.third.fresh w.pending]

def Block.claim (b : Block) (initial : E2) :=
  let step := fun {n : Nat} (e : Round n) σ => e.data.next σ (e.a.toE2,e.b.toE2)
  step b.last (step b.third (step b.second (step b.first initial)))

theorem endpoint_claim {k : Fin 3} (x : Position k → Word) (s : LayerState x 4) (b : Block) :
    (endpoint x s b).claim = b.claim s.claim := rfl

theorem capture {L : Log} {c t : Cursor} {k : Fin 3}
    {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample} {y target : FE2}
    (h : Success L (folds (Machine.tree k) samples target) c (cs,ss,y) t) (ha : Anchored L c.st)
    (seg : Segment 30) (seen : seg.Observed L (seedPrice (Machine.tree k)))
    (read : ∀ i, readIn samples.toList (packProbes 3 6 seg.fields i)) :
    ∃ b : Block, b.Observed L k ∧ b.Layout L c t samples ∧ b.seed = seg ∧
      b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 := by
  let l := Machine.tree k
  unfold folds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Wire.prices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,e₀,rfl,a₀,f₀,p₀⟩ := live_round h₀ ha (j := 0) (m := 2) rfl (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,e₁,rfl,a₁,f₁,p₁⟩ := live_round h₁ (a₀.layout.finish.anchor a₀.layout.chain)
    (j := 1) (m := 1) a₀.next (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,e₂,rfl,a₂,f₂,p₂⟩ := live_round h₂ (a₁.layout.finish.anchor a₁.layout.chain)
    (j := 2) (m := 0) a₁.next (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,e₃,rfl,a₃,end₃,p₃⟩ := last_round h₃ (a₂.layout.finish.anchor a₂.layout.chain) a₂.next
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨eqOut,eqLast⟩ := pure_ok loop
  subst out last
  have cfg := (pure_ok ret).1
  have eq : cs = s₃.1 := congrArg Prod.fst cfg
  have st : ss = s₃.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = s₃.2.2.1 := congrArg (fun z => z.2.2) cfg
  rw [(pure_ok ret).2,eq,st,et]
  have probe : ∀ i, readAt e₀.data (packProbes 3 6 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact read i
  have first : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have second : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have third : Joined (m := 0) e₂ e₃ := by rw [Joined,a₃.checks]; exact f₂
  let b : Block := ⟨seg,e₀,e₁,e₂,e₃,probe,first,second,third⟩
  refine ⟨b,⟨seen,a₀.seen,a₁.seen,a₂.seen,a₃.seen⟩,
    ⟨u,v,w,_,_,_,a₀.layout,a₁.layout,a₂.layout,a₃.layout,p₀.1,p₁.1,p₂.1,p₃,
     a₁.checks.trans p₀.2,a₂.checks.trans p₁.2,a₃.checks.trans p₂.2⟩,rfl,a₀.checks,?_,end₃.symm,?_⟩
  · rw [a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl

end
end Packed674.BEEP

end ScopePackedBEEPCapture

section ScopePackedBEEPLoop


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}


def five (ds : Draw 30) (i : Fin 6) : Draw 5 := fun j =>
  ds ⟨i.val * 5 + j.val,by omega⟩

theorem five_flatten (u : Fin 6 → Draw 5) : five (flatten u) = u := by
  funext i j
  unfold five flatten
  congr 2 <;> dsimp <;> omega

def rawSamples (ds : Draw 30) : Array Packed674.Sample :=
  let f := sampleOf ∘ five ds
  #[f 0,f 1,f 2,f 3,f 4,f 5]

theorem seed_loop {q : ByteArray} {s₀ : Packed674.Sample} {d₀ : Draw 5}
    (start : Finish L q c.st d₀) (empty : c.pending = .empty) (head : axes4 s₀ = probeFull d₀) (exact₀ : s₀ = sampleOf d₀)
    {out : Array Packed674.Sample}
    (h : Success L (forIn [:5] #[s₀] seedStep) c out t) :
    ∃ ds : Draw 30, Finish L q t.st ds ∧ t.pending = .empty ∧ ds 0 = d₀ 0 ∧ out = rawSamples ds ∧
      ∀ i, fullRead out.toList (fullProbes (Wire.fieldOf ∘ ds) i) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  change Success L (forIn [0,1,2,3,4] #[s₀] seedStep) c out t at h
  rw [List.forIn_cons] at h
  obtain ⟨y₁,u₁,h₁,h⟩ := success_bind h
  obtain ⟨s₁,d₁,rfl,a₁,p₁,z₁,exact₁⟩ := one_seed empty h₁
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₂,u₂,h₂,h⟩ := success_bind h
  obtain ⟨s₂,d₂,rfl,a₂,p₂,z₂,exact₂⟩ := one_seed p₁ h₂
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₃,u₃,h₃,h⟩ := success_bind h
  obtain ⟨s₃,d₃,rfl,a₃,p₃,z₃,exact₃⟩ := one_seed p₂ h₃
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₄,u₄,h₄,h⟩ := success_bind h
  obtain ⟨s₄,d₄,rfl,a₄,p₄,z₄,exact₄⟩ := one_seed p₃ h₄
  dsimp only at h
  rw [List.forIn_cons] at h
  obtain ⟨y₅,u₅,h₅,h⟩ := success_bind h
  obtain ⟨s₅,d₅,rfl,a₅,p₅,z₅,exact₅⟩ := one_seed p₄ h₅
  dsimp only at h
  rw [List.forIn_nil] at h
  obtain ⟨eq,eqt⟩ := pure_ok h
  subst out t
  let seq : Fin 6 → Draw 5 := ![d₀,d₁,d₂,d₃,d₄,d₅]
  have fin := six_finish seq c.st u₁.st u₂.st u₃.st u₄.st start a₁ a₂ a₃ a₄ a₅
  refine ⟨flatten seq,fin,p₅,rfl,?_,?_⟩
  · rw [rawSamples,five_flatten,exact₀,exact₁,exact₂,exact₃,exact₄,exact₅]
    rfl
  intro i
  rw [full_flatten]
  fin_cases i
  · exact ⟨s₀,by simp,head.symm⟩
  · exact ⟨s₁,by simp,z₁.symm⟩
  · exact ⟨s₂,by simp,z₂.symm⟩
  · exact ⟨s₃,by simp,z₃.symm⟩
  · exact ⟨s₄,by simp,z₄.symm⟩
  · exact ⟨s₅,by simp,z₅.symm⟩
end
end Packed674.BEEP

end ScopePackedBEEPLoop

section ScopePackedSeedTest


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

theorem History.capped {L t : Log} {q : ByteArray} (h : History L q t) : q.size ≤ queryCap := by
  cases h <;> assumption

variable {k : Fin 3} (x : Position k → Word) (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (R : Finset (Position k))

def seedWord (pre : Log) (root : Digest) :=
  lanesWord (Charts.rows x (fun j => ((tree k).prefixRow (frozenPrefix pre root)
    root j.val).getD .empty) R)

def seedTest (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) (R : Finset (Position k)) :
    Dispatch := fun pre q _ =>
  let word := seedWord x R pre (win q (q.size-40))
  Test.fields (Wire.seedPrice (tree k)) (BEEP.seedWindow x word (BEEP.floor k 0))
    (BEEP.seed_card x hm hr word _ (by unfold BEEP.floor; omega))

variable {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Reader d pi L}

attribute [local irreducible] seedWord BEEP.seedWindow Charts.rows rawRow Wire.seedRoot Wire.seedQuery tree
include hm hr in
theorem seed_assigned (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r.cutoff = j.val+1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (∃ a b, ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre) →
      f pre s.query t = seedTest x hm hr R pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.seedWindow x (lanesWord (Charts.rows x (rawRow k r (Wire.seedRoot c)) R))
        (BEEP.floor k 0)) := by
  refine History.fields (n := 29) (s := s) hist clean f (Wire.seedPrice (tree k)) _ sep (BEEP.seed_card x hm hr (lanesWord (Charts.rows x (rawRow k r (Wire.seedRoot c)) R)) (BEEP.floor k 0) (by unfold BEEP.floor; omega)) ?_
  intro pre tail eq
  have cap : s.query.size ≤ queryCap := hist.capped
  have here : pre.length < L.length := by rw [eq]; simp
  have get : L[pre.length].1 = Wire.seedQuery c := by
    have e : L[pre.length]? = some (s.query,s.draw 0) := by rw [eq]; simp
    rw [List.getElem?_eq_getElem here,Option.some.injEq] at e
    rw [e,query]
  obtain ⟨a,b,e⟩ := root.query
  have mem := Wire.seed_before c size (query ▸ cap) clean ⟨pre.length,here⟩ get
    (List.mem_iff_getElem.mpr ⟨j.val,j.isLt,e⟩)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hi
  change i < min pre.length L.length at hi
  rw [List.getElem_take] at he
  have same := congrArg Fin.val (root.unique ⟨i,by omega⟩ (congrArg Prod.snd he))
  change i = j.val at same
  have early : j.val < pre.length := by omega
  have word : seedWord x R pre (win s.query (s.query.size-40)) =
      lanesWord (Charts.rows x (rawRow k r (Wire.seedRoot c)) R) := by
    rw [query,Wire.seed_suffix c size]
    unfold seedWord rawRow
    rw [cut,frozen_prefix root eq early]
  have sub : L.take pre.length = pre := by rw [eq,List.append_assoc,List.take_left]
  have hearly : ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre := by
    rw [← sub]
    exact List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_take]; omega,by rw [List.getElem_take,e]⟩
  rw [select _ _ eq ⟨a,b,hearly⟩]
  simp only [seedTest,word]

end
end Packed674.Machine

end ScopePackedSeedTest

section ScopePackedHistoryTrail


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L t : Log} {v : Proof} {p : Nat} {s : Digest}

-- The prior requests determine every already absorbed proof slice.
structure Trail (L : Log) (v : Proof) (t : Log) (p : Nat) (s : Digest) : Prop where
  len : t.length = p
  last : ∃ q, t.head? = some (q,s)
  data : ∀ i < p, ∃ d a, t.reverse[i]? = some (target v i d,a) ∧ fmAns (target v) zeroDL L i = some a

attribute [local irreducible] span
theorem At.trail (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ Trail L v t p s := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      refine ⟨_,.start mem ver (size_target v 1 s),rfl,⟨_,rfl⟩,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨d,s,rfl,a.answer⟩
    | succ p =>
      obtain ⟨t,h,tr⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      refine ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ tr.len,⟨_,rfl⟩,?_⟩
      intro i hi
      rw [List.reverse_cons]
      by_cases lt : i < p+1
      · rw [List.getElem?_append_left (by rw [List.length_reverse,tr.len]; exact lt)]
        exact tr.data i lt
      · have : i = p+1 := by omega
        subst i
        refine ⟨d,s,?_,a.answer⟩
        rw [List.getElem?_append_right (by rw [List.length_reverse,tr.len]),List.length_reverse,
          tr.len,Nat.sub_self]; rfl

theorem Trail.pieces {R : Log} {w : Proof} {q : Nat} {d : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (lo : 0 < i) (hi : i < p) :
    piece v (span i) = piece w (span i) := by
  obtain ⟨x,y,h,_⟩ := a.data i hi
  obtain ⟨z,u,g,_⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  have eq := g.1
  rw [target,target,ite_eq_right lo.ne',ite_eq_right lo.ne'] at eq
  exact (previous_eq eq).2

end Packed674.Machine.Chain

end ScopePackedHistoryTrail

section ScopePackedBEEPLane


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open Lvm6.Subfield32.Whir
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem atom_gap (z : E2) (k i r : Nat) (hr : r < 2^k) :
    atom z (2^k*i+r) = atom z r * atom z (2^k*i) := by
  have split : novel (2^k*i+r) = novel r * novel (2^k*i) := by
    unfold novel
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have h := Nat.testBit_two_pow_mul_add i (by positivity : 0 < 2^k) j
    rw [Nat.add_zero] at h
    rw [Nat.testBit_two_pow_mul_add _ hr,h]
    by_cases hj : j < k
    · simp [hj]
    · have hlt : r < 2^j := hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hj,Nat.testBit_lt_two_pow hlt]
  rw [atom,split,Polynomial.map_mul,eval_mul]
  rfl

def laneScale (z : E2) (p : Nat) (ws : List FE2) :=
  ∏ i ∈ range ws.length, (1 + (ws.getD i 0).toE2 + (ws.getD i 0).toE2 * factorVal z (p+i))

theorem laneScale_cons (z : E2) (p : Nat) (u : FE2) (ws : List FE2) :
    laneScale z p (u::ws) = (1 + u.toE2 + u.toE2 * factorVal z p) * laneScale z (p+1) ws := by
  rw [laneScale,List.length_cons,prod_range_succ',laneScale,mul_comm]
  simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero]
  refine congrArg (fun t => _ * t) (prod_congr rfl fun i _ => ?_)
  rw [show p+(i+1) = p+1+i by omega]

theorem lane_pair (z : E2) (p : Nat) (hp : p < 64) (u : FE2) (ws : List FE2) (m i : Nat) :
    atom z (2^p*(2*i)) * laneProduct (u::ws) (laneBits (m+1) (2*i)) +
    atom z (2^p*(2*i+1)) * laneProduct (u::ws) (laneBits (m+1) (2*i+1)) =
    (1+u.toE2+u.toE2*factorVal z p) * (atom z (2^(p+1)*i) * laneProduct ws (laneBits m i)) := by
  have f : atom z (2^p) = factorVal z p := by
    simpa only [Nat.add_zero,atom_zero,one_mul] using atom_add z hp (by positivity : 0 < 2^p)
  have bits (a : Nat) : laneBits (m+1) a =
      Fin.cons (decide (a%2 = 1)) (laneBits m (a/2)) := rfl
  have hp2 : 2^p < 2^(p+1) := by
    rw [pow_succ]
    have : 0 < 2^p := by positivity
    omega
  rw [show 2^p*(2*i+1) = 2^(p+1)*i+2^p by rw [pow_succ]; ring,
    show 2^p*(2*i) = 2^(p+1)*i by rw [pow_succ]; ring,
    atom_gap _ _ _ _ hp2,f,
    lane_product_cons,lane_product_cons,bits (2*i),bits (2*i+1),
    show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]
  simp [CharTwo.sub_eq_add]
  ring

theorem lane_dot (z : E2) (p m : Nat) (hp : p+m ≤ 64) (ws : List FE2) (len : ws.length = m) :
    (∑ i ∈ range (2^m), atom z (2^p*i) * laneProduct ws (laneBits m i)) = laneScale z p ws := by
  induction m generalizing p ws with
  | zero => simp [laneScale,atom_zero,laneProduct,List.length_eq_zero_iff.mp len]
  | succ m ih =>
    cases ws with
    | nil => simp at len
    | cons u ws =>
      rw [pow_succ,E2V.sum_range_mulK,laneScale_cons,← ih (p+1) (by omega) ws (by simpa using len),mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
      exact lane_pair z p (by omega) u ws m i

end
end Packed674.BEEP

end ScopePackedBEEPLane

section ScopePackedBEEPTrail



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

def trail (q : ByteArray) (t : Log) : {n : Nat} → Draw n → Log
  | 0,_ => t
  | _+1,x => trail (digestBytes (x 0)) ((q,x 0)::t) (Fin.tail x)

variable {n : Nat} {q p : ByteArray} {L t u : Log} {x y : Draw n} {d : Digest}

theorem trail_length : (trail q t x).length = n + t.length := by
  induction n generalizing q t with
  | zero => rw [trail,zero_add]
  | succ n ih => rw [trail,ih,List.length_cons]; omega

theorem trail_inj (h : trail q t x = trail p u y) : t = u ∧ x = y ∧ (0 < n → q = p) := by
  induction n generalizing q p t u with
  | zero =>
    simp only [trail] at h
    exact ⟨h,funext fun i => Fin.elim0 i,by omega⟩
  | succ n ih =>
    rw [trail,trail] at h
    obtain ⟨heads,tails,_⟩ := ih h
    simp only [List.cons.injEq,Prod.mk.injEq] at heads
    refine ⟨heads.2,?_,fun _ => heads.1.1⟩
    funext i
    cases i using Fin.cases with
    | zero => exact heads.1.2
    | succ i => exact congrFun tails i

def behind (n : Nat) (t : Log) : Segment n × Log :=
  if h : ∃ w : Segment n × Log, trail w.1.query w.2 w.1.draw = t then h.choose
  else (⟨.empty,fun _ => default⟩,[])

theorem behind_trail (s : Segment (n+1)) (t : Log) :
    behind (n+1) (trail s.query t s.draw) = (s,t) := by
  have ex : ∃ w : Segment (n+1) × Log, trail w.1.query w.2 w.1.draw = trail s.query t s.draw :=
    ⟨(s,t),rfl⟩
  rw [behind,dite_eq_left ex]
  obtain ⟨a,b,c⟩ := trail_inj ex.choose_spec
  apply Prod.ext _ a
  exact congrArg₂ Segment.mk (c (by omega)) b

theorem Finish.history (finish : Finish L q d x) (h : History L q t) {buf : ByteArray}
    (cap : (digestBytes d ++ buf).size ≤ queryCap) (pos : 0 < n) :
    History L (digestBytes d ++ buf) (trail q t x) := by
  induction n generalizing q t with
  | zero => omega
  | succ n ih =>
    rw [Finish] at finish
    rw [trail]
    cases n with
    | zero =>
      have eq := finish.2
      rw [Finish] at eq
      rw [trail,← eq]
      exact .next h finish.1 (by rwa [eq])
    | succ n =>
      refine ih finish.2 ?_ (by omega)
      have small : (digestBytes (x 0) ++ ByteArray.empty).size ≤ queryCap := by
        rw [ByteArray.append_empty,show (digestBytes (x 0)).size = 32 from (x 0).size_toArray]
        decide
      simpa only [ByteArray.append_empty] using History.next h finish.1 small

end
end Packed674.BEEP

end ScopePackedBEEPTrail

section ScopePackedBEEPTargets



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive Lvm6.CompactB
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}

def putTarget (j : Nat) (ss : Array Packed674.Sample) :
    Read (ForInStep (Array Packed674.Sample)) := do
  let y ← Wire.field
  return .yield (ss.modify j fun s => {s with target := y})

def targets : List Nat → Array Packed674.Sample → ByteArray → Array Packed674.Sample
  | [],ss,_ => ss
  | j::js,ss,v => targets js (ss.modify j fun s => {s with target := readE (v.extract 0 16) 0})
    (v.extract 16 v.size)

theorem targets_cons (js : List Nat) (ss : Array Packed674.Sample) (j : Nat)
    (a b : ByteArray) (ha : a.size = 16) :
    targets (j::js) ss (a ++ b) = targets js (ss.modify j fun s => {s with target := readE a 0}) b := by
  rw [targets,ByteArray.extract_append_left_exact _ _ _ _ ha.ge,
    ByteArray.extract_append_right_exact _ _ _ _ ha.le,ByteArray.size_append,← ha,Nat.sub_self,
    Nat.add_sub_cancel_left,ByteArray.extract_zero_size,ByteArray.extract_zero_size]

theorem targets_exact (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss putTarget) c out t) :
    ∃ buf, t.pending = c.pending ++ buf ∧ out = targets js ss buf := by
  induction js generalizing c ss with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := pure_ok h
    exact ⟨.empty,ByteArray.append_empty.symm,rfl⟩
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,h⟩ := success_bind h
    unfold putTarget at hv
    obtain ⟨y,e,hy,ret⟩ := success_bind hv
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    unfold Wire.field at hy
    obtain ⟨bs,a,ha,ret⟩ := success_bind hy
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,len,rfl⟩ := take_ok ha
    obtain ⟨buf,same,eq⟩ := ih _ h
    exact ⟨bs ++ buf,same.trans ByteArray.append_assoc,eq.trans (targets_cons _ _ _ _ _ len).symm⟩

def seedSamples (ds : Draw 30) (buf : ByteArray) :=
  targets (List.range' 0 6) (rawSamples ds) buf

end
end Packed674.BEEP

end ScopePackedBEEPTargets
