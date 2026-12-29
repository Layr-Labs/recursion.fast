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

-- The fixed plans are stored backwards once. The left fold then visits
-- the last entry first, matching the original right-associated List.sum
-- without constructing a fresh mapped list for each verification.
def runRev {n : Nat} (xs : List (Key × (Fin n ⊕ Dot))) (get : Fin n ⊕ Dot → FE2)
    (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (ts : Array Tab) :=
  xs.foldl (fun (acc : FE2) e =>
    let t := choose (select m b ts e.1.1) (select m b ts 0) e.1
    m2B (weight m b fa mh bh t e.1) (get e.2) + acc) 0

theorem runRev_eq (p : Array Dot × Std.HashMap Dot Nat) (rs : Rows)
    (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (ts : Array Tab) :
    runRev (rs.toList.map (encode p)).reverse (cached p (dot m b ts)).get m b fa mh bh ts =
      evaluate rs m b fa mh bh ts := by
  unfold evaluate
  simp only [runRev,List.foldl_reverse,List.foldr_map,List.sum_eq_foldr,cached_eq]
  rfl

def bank := pool foldedNode.2 foldedLeaf.2
def nodesRev := (foldedNode.2.toList.map (encode bank)).reverse
def leavesRev := (foldedLeaf.2.toList.map (encode bank)).reverse
end Shared

/- The two fixed even tables use only unit coefficients. A single array holds
   pairs of 13-bit indices, row endings and reuse entries. The accumulator is
   reset at every row boundary. The original builders handle other layouts. -/
namespace EvenReads

open private Lvm6.V.buildLoValsReuseGo_eq Lvm6.V.buildLoValsReuseUGo_eq from Lvm6VPhi2L

private def pairs : List Nat → List Nat
  | [] => [67117056]
  | [a] => [67108864 + a]
  | a :: b :: rest => (a + 8192 * b) :: pairs rest

private def emit (ps : Array LoPat2L) (reuse : Array Nat) (n i : Nat) : List Nat :=
  let j := reuse.getD i n
  if j < n then [67117057 + j] else pairs (ps.getD i default).unitIdx.toList

private def table (ps : Array LoPat2L) (reuse : Array Nat) (n : Nat) : List Nat :=
  (List.range' 0 ps.size).flatMap (emit ps reuse n)

private def valid (p : LoPat2L) : Bool :=
  p.coeffGrps.size == 0 && p.unitIdx.all (fun j => decide (j < 8192))

private inductive Plan (ps : Array LoPat2L) (reuse : Array Nat) (n : Nat) where
  | original
  | packed (a : Array Nat) (ha : a.size < 1073741824)
      (ok : ps.all valid = true)
      (correct : a.toList.reverse = table ps reuse n)

private def compile (ps : Array LoPat2L) (reuse : Array Nat) (n : Nat) : Plan ps reuse n :=
  if ok : ps.all valid = true then
    let a := (table ps reuse n).reverse.toArray
    if ha : a.size < 1073741824 then .packed a ha ok (by simp [a])
    else .original
  else .original

/-- Sequential specification of the packed reads with an arbitrary initial value. -/
private def replay (w : Array FE2) (src : Array GatherFactor) (v : FE2) :
    List Nat → List GatherFactor
  | [] => []
  | k :: rest =>
    if k < 67108864 then
      replay w src (v + w.getD (k % 8192) 0 + w.getD (k / 8192) 0) rest
    else if k < 67117056 then
      prepareGatherFactor (v + w.getD (k - 67108864) 0) :: replay w src 0 rest
    else if k = 67117056 then
      prepareGatherFactor v :: replay w src 0 rest
    else src.getD (k - 67117057) defaultGF :: replay w src 0 rest

private theorem pairReads (w : Array FE2) (src : Array GatherFactor) (rest : List Nat) :
    ∀ (is : List Nat) (v : FE2), (∀ i ∈ is, i < 8192) →
      replay w src v (pairs is ++ rest) =
        prepareGatherFactor (v + (is.map (fun i => w.getD i 0)).sum) :: replay w src 0 rest
  | [], v, _ => by simp [pairs,replay]
  | [i], v, ok => by
    have hi := ok i (by simp)
    rw [pairs,List.singleton_append,replay,ite_eq_right (by omega),ite_eq_left (by omega)]
    simp
  | i :: j :: xs, v, ok => by
    have hi := ok i (by simp)
    have hj := ok j (by simp)
    rw [pairs,List.cons_append,replay,ite_eq_left (by omega),
        show (i+8192*j) % 8192 = i by omega, show (i+8192*j) / 8192 = j by omega,
        pairReads w src rest xs _ (fun n hn => ok n (by simp [hn]))]
    simp only [List.map_cons,List.sum_cons,add_assoc]

private def entry (w : Array FE2) (ps : Array LoPat2L) (reuse : Array Nat)
    (src : Array GatherFactor) (i : Nat) : GatherFactor :=
  let j := reuse.getD i src.size
  if h : j < src.size then src[j] else prepareGatherFactor (evalLoPat w (ps.getD i default))

private theorem replay_eq (w : Array FE2) (ps : Array LoPat2L) (reuse : Array Nat)
    (src : Array GatherFactor) (ok : ps.all valid = true)
    (is : List Nat) (fit : ∀ i ∈ is, i < ps.size) :
    replay w src 0 (is.flatMap (emit ps reuse src.size)) = is.map (entry w ps reuse src) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := fit i (by simp)
    have tail := ih (fun j hj => fit j (by simp [hj]))
    rw [List.flatMap_cons,List.map_cons,emit,entry]
    by_cases h : reuse.getD i src.size < src.size
    · rw [ite_eq_left h,dite_eq_left h,List.singleton_append,replay,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),tail]
      rw [Nat.add_sub_cancel_left,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h,Option.getD_some]
    · have validI := Array.all_eq_true.mp ok i hi
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at validI
      have hp : ps.getD i default = ps[i] := by simp [Array.getD_eq_getD_getElem?,hi]
      have bounds : ∀ j ∈ ps[i].unitIdx.toList, j < 8192 := by
        intro j hj
        obtain ⟨m,hm,hmj⟩ := List.mem_iff_getElem.mp hj
        rw [← hmj,Array.getElem_toList]
        exact of_decide_eq_true (Array.all_eq_true.mp validI.2 m (by simpa using hm))
      rw [ite_eq_right h,dite_eq_right h,hp,pairReads w src _ _ _ bounds,tail,zero_add]
      simp only [evalLoPat,validI.1,ite_true,sumXorIdx_eq]

private theorem low_eq (k : Nat) (h : k < 67108864) :
    (USize.ofNat k &&& 8191).toNat = k % 8192 := by
  rw [USize.toNat_and,usize_toNat_ofNat_lt k (by omega),
    show (8191 : USize).toNat = 8191 from usize_toNat_ofNat_lt 8191 (by decide)]
  simpa using Nat.and_two_pow_sub_one_eq_mod k 13

private theorem high_eq (k : Nat) (h : k < 67108864) :
    (USize.ofNat k >>> 13).toNat = k / 8192 := by
  have hs : (13 : USize).toNat = 13 := usize_toNat_ofNat_lt 13 (by decide)
  rw [usize_toNat_shr_lt _ _ (by rw [hs];decide),hs,usize_toNat_ofNat_lt k (by omega)]
  simpa using Nat.shiftRight_eq_div_pow k 13

/-- Run through the reversed array in forward logical order. Each completed
    row contributes one result, including rows supplied by the reuse map. -/
private def read (w : @& Array FE2) (hw : 8192 ≤ w.size)
    (src : @& Array GatherFactor) (a : @& Array Nat)
    (i : USize) (hi : i.toNat ≤ a.size) (r im : UInt64) (acc : Array GatherFactor) :
    Array GatherFactor :=
  if hz : i = 0 then acc
  else
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact hz (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    let k := a.uget (i-1) (by omega)
    if pair : k < 67108864 then
      let x := w.uget (USize.ofNat k &&& 8191) (by rw [low_eq k pair];omega)
      let y := w.uget (USize.ofNat k >>> 13) (by rw [high_eq k pair];omega)
      read w hw src a (i-1) (by omega)
        (r ^^^ x.re.val ^^^ y.re.val) (im ^^^ x.im.val ^^^ y.im.val) acc
    else if last : k < 67117056 then
      let x := w[k-67108864]'(by omega)
      let v := prepareGatherFactor ⟨⟨r ^^^ x.re.val⟩,⟨im ^^^ x.im.val⟩⟩
      read w hw src a (i-1) (by omega) 0 0 (acc.push v)
    else if k = 67117056 then
      read w hw src a (i-1) (by omega) 0 0 (acc.push (prepareGatherFactor ⟨⟨r⟩,⟨im⟩⟩))
    else
      read w hw src a (i-1) (by omega) 0 0 (acc.push (src.getD (k-67117057) defaultGF))
termination_by i.toNat

private theorem uget_eq (w : Array FE2) (j : USize) (h : j.toNat < w.size) :
    w.uget j h = w.getD j.toNat 0 := by
  simp [Array.uget,Array.getD_eq_getD_getElem?,h]

private theorem read_eq (w : Array FE2) (hw : 8192 ≤ w.size)
    (src : Array GatherFactor) (a : Array Nat)
    (i : USize) (hi : i.toNat ≤ a.size) (r im : UInt64) (acc : Array GatherFactor) :
    (read w hw src a i hi r im acc).toList =
      acc.toList ++ replay w src ⟨⟨r⟩,⟨im⟩⟩ (a.toList.take i.toNat).reverse := by
  rw [read]
  split
  · subst i; simp [replay]
  · rename_i hz
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact hz (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    let k := a.uget (i-1) (by omega)
    have ht : (a.toList.take i.toNat).reverse =
        k :: (a.toList.take (i-1).toNat).reverse := by
      conv_lhs => rw [show i.toNat = (i-1).toNat + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by simp; omega),List.reverse_append,
        Array.getElem_toList,List.reverse_singleton,List.singleton_append]
      rfl
    rw [ht,replay]
    dsimp only
    by_cases h : k < 67108864
    · rw [dite_eq_left h,ite_eq_left h,read_eq]
      rw [uget_eq w (USize.ofNat k &&& 8191),uget_eq w (USize.ofNat k >>> 13),low_eq k h,high_eq k h]
      rfl
    rw [dite_eq_right h,ite_eq_right h]
    by_cases h1 : k < 67117056
    · rw [dite_eq_left h1,ite_eq_left h1,read_eq,Array.toList_push,List.append_assoc,
          List.singleton_append]
      have hw' : k-67108864 < w.size := by omega
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hw',Option.getD_some]
      rfl
    rw [dite_eq_right h1,ite_eq_right h1]
    by_cases h2 : k = 67117056
    · rw [ite_eq_left h2,ite_eq_left h2,read_eq,Array.toList_push,List.append_assoc,List.singleton_append]
      rfl
    · rw [ite_eq_right h2,ite_eq_right h2,read_eq,Array.toList_push,List.append_assoc,List.singleton_append]
      rfl
termination_by i.toNat

private theorem builder_eq (w : Array FE2) (ps : Array LoPat2L) (reuse : Array Nat)
    (src : Array GatherFactor) :
    (buildLoValsReuse w ps reuse src).toList =
      (List.range' 0 ps.size).map (entry w ps reuse src) := by
  have hg : buildLoValsReuse w ps reuse src =
      buildLoValsReuseGo w ps reuse src 0 (Array.mkEmpty ps.size) := by
    unfold buildLoValsReuse
    split
    · rename_i hs
      have hsz : (USize.ofNat ps.size).toNat = ps.size := usize_toNat_ofNat_lt ps.size (by omega)
      rw [Lvm6.V.buildLoValsReuseUGo_eq w ps reuse src hs.1 hs.2.1 hs.2.2 ps.size 0 (USize.ofNat ps.size)
        (by rw [USize.toNat_zero,hsz,Nat.zero_add]) _ hsz,USize.toNat_zero]
    · rfl
  rw [hg,Lvm6.V.buildLoValsReuseGo_eq _ _ _ _ ps.size 0 _ (Nat.sub_zero ps.size) (Nat.zero_le _)]
  simp only [Array.mkEmpty_eq,Array.toList_empty,List.nil_append,Nat.sub_zero]
  rfl

private theorem empty_eq (w : Array FE2) (ps : Array LoPat2L) :
    buildLoVals w ps = buildLoValsReuse w ps #[] #[] := by
  apply Array.ext'
  rw [builder_eq,buildLoVals_eq,Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < ps.size := by simpa using h1
    simp [entry,Array.getD_eq_getD_getElem?,hi]

@[inline] private def readPlan {ps : Array LoPat2L} {reuse : Array Nat} {n : Nat}
    (pl : Plan ps reuse n) (w : Array FE2) (src : Array GatherFactor)
    (slow : Unit → Array GatherFactor) : Array GatherFactor :=
  match pl with
  | .original => slow ()
  | .packed a ha _ _ =>
    if h : 8192 ≤ w.size ∧ n = src.size then
      read w h.1 src a (USize.ofNat a.size) (by rw [usize_toNat_ofNat_lt _ (by omega)])
        0 0 (Array.mkEmpty ps.size)
    else slow ()

private theorem readPlan_eq {ps : Array LoPat2L} {reuse : Array Nat} {n : Nat}
    (pl : Plan ps reuse n) (w : Array FE2) (src : Array GatherFactor)
    (slow : Unit → Array GatherFactor) (hs : slow () = buildLoValsReuse w ps reuse src) :
    readPlan pl w src slow = buildLoValsReuse w ps reuse src := by
  cases pl with
  | original => exact hs
  | packed a ha ok correct =>
    rw [readPlan]
    split
    · rename_i h
      apply Array.ext'
      rw [read_eq,builder_eq,usize_toNat_ofNat_lt a.size (by omega),
          Array.mkEmpty_eq,Array.toList_empty,List.nil_append]
      rw [List.take_of_length_le (by simp : a.toList.length ≤ a.size),correct,h.2,table]
      exact replay_eq w ps reuse src ok _ (by intro i hi; rw [List.mem_range'] at hi; omega)
    · exact hs

private def purePlan := compile localEvenPure4.loPats #[] 0
private def leafPlan := compile localEvenLeaf4.loPats evenReuse4 localEvenPure4.loPats.size

def pureRows (w : Array FE2) : Array GatherFactor :=
  readPlan purePlan w #[] (fun _ => buildLoVals w localEvenPure4.loPats)

def leafRows (w : Array FE2) (src : Array GatherFactor) : Array GatherFactor :=
  readPlan leafPlan w src (fun _ => buildLoValsReuse w localEvenLeaf4.loPats evenReuse4 src)

theorem pureRows_eq (w : Array FE2) : pureRows w = buildLoVals w localEvenPure4.loPats := by
  rw [pureRows,readPlan_eq _ _ _ _ (empty_eq w _),← empty_eq]

theorem leafRows_eq (w : Array FE2) (src : Array GatherFactor) :
    leafRows w src = buildLoValsReuse w localEvenLeaf4.loPats evenReuse4 src :=
  readPlan_eq leafPlan w src _ rfl

end EvenReads

/- The fixed Plain tables contain long rows of singleton coefficient groups.
   A homogeneous row needs one tap and one shift or coefficient per entry.
   Keep the original equation order and the original reader for mixed rows. -/
namespace PlainReads

open private Lvm6.V.ctz64 Lvm6.V.sumPow2GrpsGF Lvm6.V.sumPow2GrpsGF_go
   Lvm6.V.sumMulGrpsGF Lvm6.V.sumMulGrpsGF_go Lvm6.V.prepGF2
   Lvm6.V.sumMulFinish from Lvm6VPhi2L

private abbrev Group := FE2 × Array Nat

private def solo (g : Group) : Bool :=
  g.2.size == 1 && decide (g.2.getD 0 0 < 8192) && g.1.im.val == 0 && g.1.re.val != 1

private def power (g : Group) : Bool :=
  (g.1.im.val == 0) && (g.1.re.val != 0) && ((g.1.re.val &&& (g.1.re.val - 1)) == 0)

private def shiftOK (g : Group) : Bool :=
  power g && decide ((Lvm6.V.ctz64 g.1.re.val).toNat < 64)

private def encode (g : Group) : Nat :=
  g.2.getD 0 0 + 8192 * (Lvm6.V.ctz64 g.1.re.val).toNat

private structure Entry where
  idx : Fin 8192
  c : UInt64

private def cell (g : Group) : Entry :=
  ⟨⟨g.2.getD 0 0 % 8192,by omega⟩,g.1.re.val⟩

private inductive Row where
  | ordinary (p : LoPat2L)
  | shifts (unitIdx : Array Nat) (a : Array Nat)
  | general (unitIdx : Array Nat) (a : Array Entry)

private def layout (p : LoPat2L) : Row :=
  if p.coeffGrps.size = 0 then .ordinary p
  else if p.coeffGrps.all solo then
    if p.coeffGrps.all shiftOK then .shifts p.unitIdx (p.coeffGrps.map encode)
    else if p.coeffGrps.all (fun g => !power g) then .general p.unitIdx (p.coeffGrps.map cell)
    else .ordinary p
  else .ordinary p

private theorem low_lt (k : Nat) : (USize.ofNat k &&& 8191).toNat < 8192 := by
  rw [USize.toNat_and,show (8191 : USize).toNat = 8191 from usize_toNat_ofNat_lt 8191 (by decide)]
  have he : (USize.ofNat k).toNat &&& 8191 = (USize.ofNat k).toNat % 8192 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (USize.ofNat k).toNat 13
  rw [he]
  omega

@[inline] private def tap (w : @& Array FE2) (hw : 8192 ≤ w.size) (k : Nat) :=
  w.uget (USize.ofNat k &&& 8191) (lt_of_lt_of_le (low_lt k) hw)

@[inline] private def shiftOf (k : Nat) :=
  UInt64.ofNat (USize.ofNat k >>> 13).toNat

private def shifts (w : @& Array FE2) (hw : 8192 ≤ w.size) (a : @& Array Nat) (i : Nat)
    (r im rh ih : UInt64) : GatherFactor :=
  if h : i < a.size then
    let k := a[i]
    let s := tap w hw k
    let n := shiftOf k
    shifts w hw a (i+1) (r ^^^ (s.re.val <<< n)) (im ^^^ (s.im.val <<< n))
      (rh ^^^ (s.re.val >>> (64-n))) (ih ^^^ (s.im.val >>> (64-n)))
  else Lvm6.V.prepGF2 (FK.reduce r rh) (FK.reduce im ih)
termination_by a.size - i

@[inline] private def fetch (w : @& Array FE2) (hw : 8192 ≤ w.size) (e : @& Entry) :=
  w[e.idx.val]'(lt_of_lt_of_le e.idx.isLt hw)

private def general (w : @& Array FE2) (hw : 8192 ≤ w.size) (a : @& Array Entry) (i : Nat)
    (r im l0 l1 lm h0 h1 hm : UInt64) : GatherFactor :=
  if h : i < a.size then
    let e := a[i]
    let u := m2UK e.c (fetch w hw e)
    general w hw a (i+1) r im (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
      (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
  else Lvm6.V.sumMulFinish r im l0 l1 lm h0 h1 hm
termination_by a.size - i

private theorem solo_eq (g : Group) (ok : solo g = true) :
    g.2.size = 1 ∧ g.2.getD 0 0 < 8192 ∧ (g.1.im.val == 0) = true ∧ ¬ (g.1.re.val == 1) = true := by
  simp only [solo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at ok ⊢
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

private theorem zero_get (g : Group) (h : g.2.size = 1) :
    g.2.getD 0 0 = g.2[0]'(by omega) := by
  simp [Array.getD_eq_getD_getElem?,show 0 < g.2.size by omega]

private theorem decode (w : Array FE2) (hw : 8192 ≤ w.size) (g : Group)
    (hi : g.2.getD 0 0 < 8192) (ok : shiftOK g = true) :
    tap w hw (encode g) = w.getD (g.2.getD 0 0) 0 ∧ shiftOf (encode g) = Lvm6.V.ctz64 g.1.re.val := by
  rw [shiftOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hs := ok.2
  have h : encode g < 67108864 := by unfold encode; omega
  constructor
  · rw [tap,EvenReads.uget_eq,EvenReads.low_eq _ h]
    unfold encode
    rw [show (g.2.getD 0 0 + 8192 * (Lvm6.V.ctz64 g.1.re.val).toNat) % 8192 = g.2.getD 0 0 by omega]
  · rw [shiftOf,EvenReads.high_eq _ h]
    unfold encode
    rw [show (g.2.getD 0 0 + 8192 * (Lvm6.V.ctz64 g.1.re.val).toNat) / 8192 =
        (Lvm6.V.ctz64 g.1.re.val).toNat by omega]
    simp

private theorem shifts_eq (w : Array FE2) (hw : 8192 ≤ w.size) (gs : Array Group)
    (hs : gs.all solo = true) (hp : gs.all shiftOK = true) :
    ∀ d i r im rh ih, gs.size - i = d →
      shifts w hw (gs.map encode) i r im rh ih =
        Lvm6.V.sumPow2GrpsGF w gs i r im rh ih
  | 0, i, r, im, rh, ih, hd => by
    rw [shifts,dite_eq_right (by simp; omega),Lvm6.V.sumPow2GrpsGF,dite_eq_right (by omega)]
  | d+1, i, r, im, rh, ih, hd => by
    have hi : i < gs.size := by omega
    have hi' : i < (gs.map encode).size := by simpa using hi
    obtain ⟨h1,hj,_,hn⟩ := solo_eq _ (Array.all_eq_true.mp hs i hi)
    have hok := Array.all_eq_true.mp hp i hi
    obtain ⟨ht,ht'⟩ := decode w hw _ hj hok
    rw [shiftOK,Bool.and_eq_true] at hok
    have hpow := hok.1
    unfold power at hpow
    have hj' : gs[i].2[0]'(by omega) < w.size := by
      rw [← zero_get _ h1]
      omega
    rw [shifts,dite_eq_left hi',Lvm6.V.sumPow2GrpsGF,dite_eq_left hi]
    simp only [Array.getElem_map]
    rw [dite_eq_left hpow,dite_eq_left h1,dite_eq_left hj',ite_eq_right hn,
        ht,ht',zero_get _ h1,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hj',Option.getD_some]
    exact shifts_eq w hw gs hs hp d (i+1) _ _ _ _ (by omega)

private theorem general_eq (w : Array FE2) (hw : 8192 ≤ w.size) (gs : Array Group)
    (hs : gs.all solo = true) :
    ∀ d i r im l0 l1 lm h0 h1 hm, gs.size - i = d →
      general w hw (gs.map cell) i r im l0 l1 lm h0 h1 hm =
        Lvm6.V.sumMulGrpsGF w gs i r im l0 l1 lm h0 h1 hm
  | 0, i, r, im, l0, l1, lm, h0, h1, hm, hd => by
    rw [general,dite_eq_right (by simp; omega),Lvm6.V.sumMulGrpsGF,dite_eq_right (by omega)]
  | d+1, i, r, im, l0, l1, lm, h0, h1, hm, hd => by
    have hi : i < gs.size := by omega
    have hi' : i < (gs.map cell).size := by simpa using hi
    obtain ⟨hsize,hj,hz,hn⟩ := solo_eq _ (Array.all_eq_true.mp hs i hi)
    have hj' : gs[i].2[0]'(by omega) < w.size := by
      rw [← zero_get _ hsize]
      omega
    have ht : fetch w hw (cell gs[i]) = w[gs[i].2[0]'(by omega)] := by
      unfold fetch cell
      dsimp only
      congr 1
      rw [Nat.mod_eq_of_lt hj,zero_get _ hsize]
    rw [general,dite_eq_left hi',Lvm6.V.sumMulGrpsGF,dite_eq_left hi]
    simp only [Array.getElem_map]
    rw [dite_eq_left hsize,dite_eq_left hj',ite_eq_left hz,ite_eq_right hn,ht]
    exact general_eq w hw gs hs d (i+1) _ _ _ _ _ _ _ _ (by omega)

private def value (w : @& Array FE2) (hw : 8192 ≤ w.size) (row : @& Row) : GatherFactor :=
  match row with
  | .ordinary p => evalLoPatGF w p
  | .shifts units a =>
    let u := sumXorIdx w units 0 0 0
    shifts w hw a 0 u.re.val u.im.val 0 0
  | .general units a =>
    let u := sumXorIdx w units 0 0 0
    general w hw a 0 u.re.val u.im.val 0 0 0 0 0 0

private theorem eval_eq (w : Array FE2) (p : LoPat2L) (h : p.coeffGrps.size ≠ 0) :
    evalLoPat w p = sumXorIdx w p.unitIdx 0 0 0 +
       (p.coeffGrps.toList.map fun cg => cg.1 * sumXorIdx w cg.2 0 0 0).sum := by
  unfold evalLoPat
  dsimp only
  symm
  rw [ite_eq_right h,sumArrU_eq]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun cg _ => ?_)
  obtain ⟨⟨r, im⟩, idxs⟩ := cg
  obtain ⟨rv⟩ := r
  obtain ⟨iv⟩ := im
  dsimp only
  split
  · rename_i hi; subst hi
    split
    · rename_i hr; subst hr; rw [fin_ofE]; exact one_mul _
    · exact (fin_m2UK_eq rv _).symm
  · split
    · rename_i hx; obtain ⟨rfl,rfl⟩ := hx; rw [fin_ofE]; exact (KT.mX_eq _).symm
    · exact (fin_m2U_eq _ _).symm

private theorem value_eq (w : Array FE2) (hw : 8192 ≤ w.size) (p : LoPat2L) :
    value w hw (layout p) = prepareGatherFactor (evalLoPat w p) := by
  unfold layout
  split
  · exact evalLoPatGF_eq w p
  rename_i h
  split
  · rename_i hs
    split
    · rename_i hp
      rw [value,shifts_eq w hw _ hs hp _ _ _ _ _ _ rfl,
        Lvm6.V.sumPow2GrpsGF_go w p.coeffGrps _ 0 _ _ _ _ rfl,
        List.drop_zero,reduce_lo,reduce_lo,eval_eq w p h]
    · split
      · rw [value,general_eq w hw _ hs _ _ _ _ _ _ _ _ _ _ rfl,
          Lvm6.V.sumMulGrpsGF_go w p.coeffGrps _ 0 _ _ _ _ _ _ _ _ rfl,
          List.drop_zero,show U6.mk 0 0 0 0 0 0 = U6.zero from rfl,
          fin_zero,add_zero,eval_eq w p h]
      · exact evalLoPatGF_eq w p
  · exact evalLoPatGF_eq w p

private def rowsGo (w : @& Array FE2) (hw : 8192 ≤ w.size) (plan : @& Array Row)
    (reuse : @& Array Nat) (src : @& Array GatherFactor) (i : Nat)
    (out : Array GatherFactor) : Array GatherFactor :=
  if h : i < plan.size then
    let j := reuse.getD i src.size
    let next := if hj : j < src.size then src[j] else value w hw plan[i]
    rowsGo w hw plan reuse src (i+1) (out.push next)
  else out
termination_by plan.size - i

private theorem rowsGo_eq (w : Array FE2) (hw : 8192 ≤ w.size) (ps : Array LoPat2L)
    (reuse : Array Nat) (src : Array GatherFactor) :
    ∀ d i out, ps.size - i = d →
      (rowsGo w hw (ps.map layout) reuse src i out).toList =
        out.toList ++ (List.range' i (ps.size - i)).map (EvenReads.entry w ps reuse src)
  | 0, i, out, hd => by
    rw [rowsGo,dite_eq_right (by simp; omega),hd,List.range'_zero]
    simp
  | d+1, i, out, hd => by
    have hi : i < ps.size := by omega
    have hi' : i < (ps.map layout).size := by simpa using hi
    have hg : ps.getD i default = ps[i] := by simp [Array.getD_eq_getD_getElem?,hi]
    rw [rowsGo,dite_eq_left hi',rowsGo_eq w hw ps reuse src d (i+1) _ (by omega),
      Array.toList_push,List.append_assoc,show ps.size-i = ps.size-(i+1)+1 by omega,
      List.range'_succ,List.map_cons,List.singleton_append]
    simp only [Array.getElem_map,value_eq,EvenReads.entry,hg]

private def rows (w : Array FE2) (hw : 8192 ≤ w.size) (plan : Array Row)
    (reuse : Array Nat) (src : Array GatherFactor) : Array GatherFactor :=
  rowsGo w hw plan reuse src 0 (Array.mkEmpty plan.size)

private theorem rows_eq (w : Array FE2) (hw : 8192 ≤ w.size) (ps : Array LoPat2L)
    (reuse : Array Nat) (src : Array GatherFactor) :
    rows w hw (ps.map layout) reuse src = buildLoValsReuse w ps reuse src := by
  apply Array.ext'
  rw [rows,EvenReads.builder_eq,rowsGo_eq w hw ps reuse src _ _ _ rfl]
  simp

private def purePlan := localPlainPure4.loPats.map layout
private def leafPlan := localPlainLeaf4.loPats.map layout

def pureRows (w : Array FE2) : Array GatherFactor :=
  if h : 8192 ≤ w.size then rows w h purePlan #[] #[]
  else buildLoVals w localPlainPure4.loPats

def leafRows (w : Array FE2) (src : Array GatherFactor) : Array GatherFactor :=
  if h : 8192 ≤ w.size then rows w h leafPlan plainReuse4 src
  else buildLoValsReuse w localPlainLeaf4.loPats plainReuse4 src

theorem pureRows_eq (w : Array FE2) : pureRows w = buildLoVals w localPlainPure4.loPats := by
  unfold pureRows
  split
  · rw [purePlan,rows_eq,← EvenReads.empty_eq]
  · rfl

theorem leafRows_eq (w : Array FE2) (src : Array GatherFactor) :
    leafRows w src = buildLoValsReuse w localPlainLeaf4.loPats plainReuse4 src := by
  unfold leafRows
  split
  · rw [leafPlan,rows_eq]
  · rfl

end PlainReads

def paired (pt : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if pt.length == 43 && pairFast2LOk4 then
    let a := pt.take 2
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
    let ctx := mkPaired2LFaCtx (pt.drop 2)
    let tabs := mkPTTabs ksPlainNoGKBoth4 ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let ds := Diagonal.fromTabs ctx.m ctx.b tabs
    let get := (Shared.cached Shared.bank (Shared.dot ctx.m ctx.b ds)).get
    let loPlainPure := PlainReads.pureRows ctx.wLoPlain
    let loPlainLeaf := PlainReads.leafRows ctx.wLoPlain loPlainPure
    let loEvenPure := EvenReads.pureRows ctx.wLoEven
    let loEvenLeaf := EvenReads.leafRows ctx.wLoEven loEvenPure
    (evalPaired2LFaCtxSharedWithLoBothTabs foldedNode.1 phiPlainGKPure4 localPlainPure4
       phiEvenPure4 localEvenPure4 phiOddPure4 [] fa ctx tabs loPlainPure loEvenPure +
       Shared.runRev Shared.nodesRev get ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi ds,
     evalPaired2LFaCtxSharedWithLoBothTabs foldedLeaf.1 phiPlainGKLeaf4 localPlainLeaf4
       phiEvenLeaf4 localEvenLeaf4 phiOddLeaf4 [] fa ctx tabs loPlainLeaf loEvenLeaf +
       Shared.runRev Shared.leavesRev get ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi ds)
  else (phiFastPure4 pt, phiFastLeaf4 pt)

theorem paired_eq : paired = phiFastInner4Pair := by
  funext pt
  unfold paired phiFastInner4Pair
  simp only [EvenReads.leafRows_eq,EvenReads.pureRows_eq,PlainReads.leafRows_eq,PlainReads.pureRows_eq]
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
    simp only [Shared.nodesRev,Shared.leavesRev,Shared.runRev_eq]
    dsimp only [foldedNode,foldedLeaf]
    rw [folded _ hp ksPlainNoGKBoth4 _ _ _ _ _ _ _ hr,folded _ hl ksPlainNoGKBoth4 _ _ _ _ _ _ _ hr]
  · rfl

end Lvm6.V.TwinRuns
