import SparseDiagonal
import SparseLocality
import Lvm6VPhiInner4

/- A stride-two run with the two exact atoms below lists the even words
   followed by the odd words of a contiguous twin interval. The existing
   RCov evaluator sums that interval using prefix differences. Adjacent
   intervals share an endpoint and can be evaluated as a single interval.
   The proof works for arbitrary entry weights and requires no shape
   assumption on the tables or on the verifier input. -/
namespace Lvm6.V.TwinRuns
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.Typed.KT
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev Span := Nat × Nat

def twin (x : Nat) : Array (Nat × Array (FE2 × Nat × Nat)) :=
  #[(2*x,#[(1,3,x)]), (2*x+1,#[(xF,3,x)])]

private theorem pairSum (r : SRunF) (x : Nat)
    (h : r.p = 0 ∧ r.R = 2 ∧ r.toSRun.grp = twin x) (f : Q4 → FE2) :
    (r.ents.map f).sum = ((runEnts (x,x+2^r.n)).map f).sum := by
  have hp : r.toSRun.p = 0 := h.1
  have hr : r.toSRun.R = 2 := h.2.1
  have hn : r.toSRun.n = r.n := rfl
  simp only [SRunF.ents,SRun.ents,h.2.2,hp,hr,hn,twin,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,
    List.map_map, Nat.pow_zero,one_mul,runEnts,Nat.add_sub_cancel_left,
    List.range'_eq_map_range,List.flatMap_map,sum_map_flatMap]
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp [Nat.mul_add,Nat.add_assoc,Nat.add_comm]

def prepend (x n : Nat) : List Span → List Span
  | [] => [(x,x+n)]
  | (a,b)::t => if x+n = a ∧ a ≤ b then (x,b)::t else (x,x+n)::(a,b)::t

private theorem prepend_eq (x n : Nat) (rs : List Span) :
    (prepend x n rs).flatMap runEnts = runEnts (x,x+n) ++ rs.flatMap runEnts := by
  cases rs with
  | nil => simp [prepend]
  | cons r t =>
    obtain ⟨a,b⟩ := r
    rw [prepend]
    split
    · rename_i h
      rw [List.flatMap_cons,List.flatMap_cons,← List.append_assoc]
      have e : List.range' x (b-x) = List.range' x (x+n-x) ++ List.range' a (b-a) := by
        obtain ⟨rfl,hle⟩ := h
        rw [Nat.add_sub_cancel_left,List.range'_append_1,show n + (b-(x+n)) = b-x by omega]
      simp only [runEnts,e,List.flatMap_append]
    · rfl

/-- The nonmatching strided runs retain their original evaluator. -/
def splitRuns : List SRunF → List SRunF × List Span
  | [] => ([],[])
  | r :: rs =>
    let t := splitRuns rs
    let x := (r.grp.getD 0 default).1 / 2
    if r.p = 0 ∧ r.R = 2 ∧ r.toSRun.grp = twin x then
      (t.1, prepend x (2^r.n) t.2)
    else (r :: t.1,t.2)

private theorem split_ok (rs : List SRunF) (h : rs.all SRunF.okB = true) :
    (splitRuns rs).1.all SRunF.okB = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [splitRuns]
    split <;> simp only [List.all_cons,h.1,ih h.2,Bool.and_self]

private theorem split_sum (rs : List SRunF) (f : Q4 → FE2) :
    ((rs.flatMap SRunF.ents).map f).sum =
      (((splitRuns rs).1.flatMap SRunF.ents).map f).sum +
      (((splitRuns rs).2.flatMap runEnts).map f).sum := by
  induction rs with
  | nil => simp [splitRuns]
  | cons r rs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp only [splitRuns]
    split
    · rename_i h
      rw [pairSum r _ h f]
      simp only [prepend_eq,List.map_append,List.sum_append]
      ac_rfl
    · simp only [List.flatMap_cons,List.map_append,List.sum_append,add_assoc]

def foldPT (P : PT) : PT :=
  let t := splitRuns P.str.toList
  { P with str := t.1.toArray, rest := { P.rest with wr := P.rest.wr ++ t.2.toArray } }

private theorem fold_ok (P : PT) (h : P.okB = true) : (foldPT P).okB = true := by
  simp only [foldPT,PT.okB,PT.kok,Bool.and_eq_true,List.toList_toArray] at h ⊢
  exact ⟨h.1,⟨⟨⟨h.2.1.1.1,split_ok _ h.2.1.1.2⟩,h.2.1.2⟩,h.2.2⟩⟩

private theorem fold_sum (P : PT) (f : Q4 → FE2) :
    ((foldPT P).ents.map f).sum = (P.ents.map f).sum := by
  simp only [foldPT,PT.ents,PT.kents,RCov.ents,List.toList_toArray,Array.toList_append,
    List.flatMap_append,List.map_append,List.sum_append]
  rw [split_sum P.str.toList f]
  ac_rfl

private theorem ptSum (P : PT) (ok : P.okB = true) (ks : PTKs)
    (fa : Nat → FE2) (m b : List FE2) (hm : m.length = 20) (hb : b.length = 21) :
    let sm := mkSEqF m
    let st := mkSEqF b.tail
    let sb := mkSEqF b
    P.evalW8With m b fa (fun x => sm.atI m x) (fun c => st.atI b.tail c)
      (fun y => sb.atI b y) (mkPTTabs ks m b sm.lo st.lo sb.lo sm.hi sb.hi)
      sb.lo sm.hi sb.hi = (P.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  dsimp only
  apply P.evalW8With_eq_sum ok ks m b hm hb
  · intro; rw [SEq.atI_eq,mkSEqF_eq,mkSEq_at]
  · intro; rw [SEq.atI_eq,mkSEqF_eq,mkSEq_at]
  · intro; rw [SEq.atI_eq,mkSEqF_eq,mkSEq_at]
  · rfl
  · show kerF (b.tail.take 11) = kerF (b.take 12).tail
    cases b <;> simp
  · rfl
  · rfl
  · rfl

attribute [local irreducible] Diagonal.plan Diagonal.evaluate Diagonal.tables foldPT
private theorem folded (P : PT) (ok : P.okB = true) (ks : PTKs)
    (pg : GK) (pp : GK2L) (eg : GK) (ep : GK2L) (og : GK)
    (fa : Nat → FE2) (r : List FE2) (hr : r.length = 41) (lp le : Array GatherFactor) :
    let ctx := mkPaired2LFaCtx r
    let tabs := mkPTTabs ks ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    evalPaired2LFaCtxSharedWithLoBothTabs (Diagonal.plan (foldPT P)).1 pg pp eg ep og [] fa ctx tabs lp le +
      Diagonal.evaluate (Diagonal.plan (foldPT P)).2 ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi
        (Diagonal.fromTabs ctx.m ctx.b tabs) =
      evalPaired2LFaCtxSharedWithLoBothTabs P pg pp eg ep og [] fa ctx tabs lp le := by
  have hm : (r.take 20).length = 20 := by simp [hr]
  have hb : (r.drop 20).length = 21 := by simp [hr]
  dsimp only [evalPaired2LFaCtxSharedWithLoBothTabs,mkPaired2LFaCtx]
  rw [Diagonal.fromTabs_eq ks _ _ (by omega) (by omega),
    ptSum _ (Diagonal.plan_ok _ (fold_ok P ok)) ks fa _ _ hm hb,ptSum _ ok ks fa _ _ hm hb,
    ← fold_sum P,← Diagonal.evaluate_eq (foldPT P) _ _ _ (by omega) (by omega)]
  exact Diagonal.reorder _ _ _ _ _ _

/-- These two fixed data transforms run once when the verifier starts. -/
def foldedNode := Diagonal.plan (foldPT phiPlainNoGKPure4)
def foldedLeaf := Diagonal.plan (foldPT phiPlainNoGKLeaf4)
def localPlainPure4 := Locality.arrange plainPlan2LPure4
def localPlainLeaf4 := Locality.arrange plainPlan2LLeaf4
def localEvenPure4 := Locality.arrange evenPlan2LPure4
def localEvenLeaf4 := Locality.arrange evenPlan2LLeaf4

/- The two diagonals can have different high weights and still share
the same dot product. Index by both table selectors and all low taps. -/
namespace Shared
open Diagonal
abbrev Dot := Nat × Nat × Array Low
abbrev Entry := Key × Array Low

def key (e : Entry) : Dot := (e.1.1,e.1.2.2.2.2.2,e.2)

def pool (xs ys : Rows) : Array Dot × Std.HashMap Dot Nat := Id.run do
  let mut bank := #[]
  let mut ids : Std.HashMap Dot Nat := {}
  for e in xs ++ ys do
    let d := key e
    if !ids.contains d then
      ids := ids.insert d bank.size
      bank := bank.push d
  return (bank,ids)

/-- Check every proposed index when building the plan. -/
def encode (p : Array Dot × Std.HashMap Dot Nat) (e : Entry) : Key × (Fin p.1.size ⊕ Dot) :=
  let j := p.2.getD (key e) p.1.size
  (e.1, if h : j < p.1.size then
    if p.1[j] = key e then .inl ⟨j,h⟩ else .inr (key e)
   else .inr (key e))

def tab (m b : List FE2) (ts : Array Tab) (i j : Nat) :=
  let t := select m b ts i
  if j = 0 then (⟨t.x,(select m b ts 0).y,1⟩ : Tab) else t

def dot (m b : List FE2) (ts : Array Tab) (d : Dot) :=
  sumArrU d.2.2 (loTerm (tab m b ts d.1 d.2.1))

structure Cache (n : Nat) where
  get : Fin n ⊕ Dot → FE2

def cached (p : Array Dot × Std.HashMap Dot Nat) (f : Dot → FE2) : Cache p.1.size :=
  let vals := p.1.map f
  ⟨fun d : Fin p.1.size ⊕ Dot =>
    match d with
    | .inl i => vals[i.val]'(by simp [vals])
    | .inr x => f x⟩

theorem cached_eq (p : Array Dot × Std.HashMap Dot Nat) (f : Dot → FE2) (e : Entry) :
    (cached p f).get (encode p e).2 = f (key e) := by
  dsimp only [encode]
  split_ifs <;> simp_all [cached]

def run {n : Nat} (xs : List (Key × (Fin n ⊕ Dot))) (get : Fin n ⊕ Dot → FE2)
    (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (ts : Array Tab) :=
  (xs.map fun e =>
    let t := choose (select m b ts e.1.1) (select m b ts 0) e.1
    m2B (weight m b fa mh bh t e.1) (get e.2)).sum

theorem run_eq (p : Array Dot × Std.HashMap Dot Nat) (rs : Rows)
    (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (ts : Array Tab) :
    run (rs.toList.map (encode p)) (cached p (dot m b ts)).get m b fa mh bh ts =
      evaluate rs m b fa mh bh ts := by
  unfold evaluate
  simp only [run,List.map_map,Function.comp_def,cached_eq]
  rfl

def bank := pool foldedNode.2 foldedLeaf.2
def nodes := foldedNode.2.toList.map (encode bank)
def leaves := foldedLeaf.2.toList.map (encode bank)
end Shared

def paired (pt : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if pt.length == 43 && pairFast2LOk4 then
    let a := pt.take 2
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
    let ctx := mkPaired2LFaCtx (pt.drop 2)
    let tabs := mkPTTabs ksPlainNoGKBoth4 ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let ds := Diagonal.fromTabs ctx.m ctx.b tabs
    let get := (Shared.cached Shared.bank (Shared.dot ctx.m ctx.b ds)).get
    let loPlainPure := buildLoVals ctx.wLoPlain localPlainPure4.loPats
    let loPlainLeaf := buildLoValsReuse ctx.wLoPlain localPlainLeaf4.loPats plainReuse4 loPlainPure
    let loEvenPure := buildLoVals ctx.wLoEven localEvenPure4.loPats
    let loEvenLeaf := buildLoValsReuse ctx.wLoEven localEvenLeaf4.loPats evenReuse4 loEvenPure
    (evalPaired2LFaCtxSharedWithLoBothTabs foldedNode.1 phiPlainGKPure4 localPlainPure4
       phiEvenPure4 localEvenPure4 phiOddPure4 [] fa ctx tabs loPlainPure loEvenPure +
       Shared.run Shared.nodes get ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi ds,
     evalPaired2LFaCtxSharedWithLoBothTabs foldedLeaf.1 phiPlainGKLeaf4 localPlainLeaf4
       phiEvenLeaf4 localEvenLeaf4 phiOddLeaf4 [] fa ctx tabs loPlainLeaf loEvenLeaf +
       Shared.run Shared.leaves get ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi ds)
  else (phiFastPure4 pt, phiFastLeaf4 pt)

theorem paired_eq : paired = phiFastInner4Pair := by
  funext pt
  unfold paired phiFastInner4Pair
  simp only [localPlainPure4,localPlainLeaf4,localEvenPure4,localEvenLeaf4,Locality.arrange_eq]
  split
  · rename_i h
    simp only [pairFast2LOk4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨hFastP, hFastL⟩, _⟩, _⟩ := h
    have hg (P : PT) (ok : P.okB = true) : ({ P with gk := #[] } : PT).okB = true := by
      simp only [PT.okB, PT.kok, Bool.and_eq_true] at ok ⊢
      exact ⟨ok.1, ⟨⟨⟨ok.2.1.1.1, ok.2.1.1.2⟩, by simp⟩, ok.2.2⟩⟩
    have hp : phiPlainNoGKPure4.okB = true := by
      simp only [fast2LOkPure4, Bool.and_eq_true] at hFastP
      exact hg phiPlainTablePure4 hFastP.1.1.1.1.2
    have hl : phiPlainNoGKLeaf4.okB = true := by
      simp only [fast2LOkLeaf4, Bool.and_eq_true] at hFastL
      exact hg phiPlainTableLeaf4 hFastL.1.1.1.1.2
    have hr : (pt.drop 2).length = 41 := by simp [hlen]
    simp only [Shared.nodes,Shared.leaves,Shared.run_eq]
    dsimp only [foldedNode,foldedLeaf]
    rw [folded _ hp ksPlainNoGKBoth4 _ _ _ _ _ _ _ hr,folded _ hl ksPlainNoGKBoth4 _ _ _ _ _ _ _ hr]
  · rfl

end Lvm6.V.TwinRuns
