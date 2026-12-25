import SparseBank
import SparsePack022
import SparsePack021
import UnifiedDotDirect

section ScopeSparseTables
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

namespace Tables

/-- Returning a record separates construction of the tables from their
    application. A partially applied function alone recomputes its lets
    under the final argument in the generated verifier. -/
structure Built (α : Type) where
  read : α

def eqTable (p : List FE2) : Built Pages :=
  if p.length ≤ 7 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

theorem eqTable_eq (p : List FE2) : (eqTable p).read = cacheEq p := by
  unfold eqTable cacheEq
  split <;> rfl

/- Cache only the page ranges used repeatedly. The general evaluation
   stays available outside all three ranges. -/
def memo (f : Pages) : Built Pages :=
  let states := Array.ofFn fun i : Fin 512 => f (2496+i.val)
  let typed := Array.ofFn fun i : Fin 640 => f (5248+i.val)
  let stream := Array.ofFn fun i : Fin 768 => f (7424+i.val)
  ⟨fun j =>
    let i := j%8192
    if h : 7424 ≤ i ∧ i < 8192 then stream[i-7424]'(by simp [stream];omega)
    else if h : 2496 ≤ i ∧ i < 3008 then states[i-2496]'(by simp [states];omega)
    else if h : 5248 ≤ i ∧ i < 5888 then typed[i-5248]'(by simp [typed];omega)
    else f i⟩

private theorem memo_eq (f : Pages) : (memo f).read = fun j => f (j%8192) := by
  funext i
  simp only [memo,Array.getElem_ofFn]
  split_ifs <;> exact congrArg f (by omega)

def makeContext (lo : List FE2) (vs : Array FE2) (high : Pages) : DotContext :=
  let pages := memo fun i =>
    let k := SparsePages.move SparsePages.dst 32 i
    m2B (high (k/128)) (vs.getD (k%128) 0)
  ⟨(eqTable lo).read,pages.read⟩

def context (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  makeContext lo vs (eqTable hi).read

theorem context_eq (lo hi : List FE2) (vs : Array FE2) :
    context lo hi vs = sparseContext lo hi vs := by
  simp only [context,makeContext,eqTable_eq,cacheEq_eq,sparseContext_eq,
    memo_eq,m2B_mul]
  rfl

/- Pair identity coefficients in characteristic two. Once either list
   ends each remaining digit contributes one, unless both are empty. -/
def digitPair : Nat → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | _+1, [], [] => 0
  | n+1, [], _::p => digitPair n [] p
  | n+1, _::r, [] => digitPair n r []
  | n+1, x::r, y::p => m2B (1+x+y) (digitPair n r p)

theorem digitPair_eq (n : Nat) (r p : List FE2) :
    digitPair n r p = lowPair id n r p := by
  induction n generalizing r p with
  | zero => rfl
  | succ n ih =>
    cases r <;> cases p <;>
      simp [digitPair,lowPair,ih,eqAtF_succ,m2B_mul,CharTwo.add_self_eq_zero]
    all_goals
      ring_nf
      simp [show (2 : FE2) = 0 by simpa using CharP.cast_eq_zero FE2 2]

structure State where
  rows : Array (FE2 × FE2)
  high : Pages

def stateRows (p : List FE2) (b : Periodic.Basis) (low tail : FE2) :=
  if 2 ≤ p.length then
    Periodic.blockRows (eqTable (p.take 2)).read (eqTable (p.drop 2)).read b low tail
  else Periodic.scaled (prepareGather 20 (eqTable p).read) b low tail

private theorem stateRows_eq (p : List FE2) (b : Periodic.Basis) (low tail : FE2) :
    stateRows p b low tail = Periodic.scaled (prepareGather 20 (cacheEq p)) b low tail := by
  simp only [stateRows,eqTable_eq,cacheEq_eq]
  split
  next h => exact Periodic.blockRows_eq p h b low tail
  · rfl

def makeState (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : State :=
  let v := (eqTable (r.drop 7)).read
  let tail := m2B (sumRangeFE2 9 (fun j => v (20+j))) (ctx.low 127)
  ⟨stateRows (r.drop 7) b (digitPair 7 r lo) tail,b.high⟩

private theorem lastRows (r : List FE2) :
    sumRangeFE2 9 (fun j => (eqTable (r.drop 7)).read (20+j)) = repeated r := by
  simp only [eqTable_eq,cacheEq_eq,repeated]

def State.get (s : State) (r lo : List FE2) (g : Prepared) (l : Nat) :=
  if l < 150 then
    Periodic.fastRow s.rows s.high l
  else stateRuns r lo g.ctx l

theorem state_eq (r lo : List FE2) (g : Prepared) (b : Periodic.Basis)
    (hb : Periodic.Supports b g.ctx) :
    (makeState r lo g.ctx b).get r lo g = stateRuns r lo g.ctx := by
  funext l
  by_cases h : l < 150
  · simp only [makeState,digitPair_eq,State.get,h,↓reduceIte,↓lastRows,stateRows_eq,Periodic.scaled_eq b g.ctx hb _ _ _ l h,
      Periodic.row_eq b g.ctx hb _ _ h,
      stateRuns,sumRangeFE2_eq,m2B_mul]
  · simp only [State.get,h,↓reduceIte]

def compact (ctx : DotContext) : Prepared := ⟨ctx,Strides.band ctx,prepareGather 128 ctx.low⟩

def message (r lo : List FE2) (v : Pages) (ctx : DotContext) : Built Pages :=
  let full := fun l => messageRuns (eqAtFB r) v ctx (streamBase+l)
  if 4 ≤ r.length ∧ 4 ≤ lo.length then
    let p := Array.ofFn fun q : Fin 18 =>
      sumRangeFE2 16 fun t => m2B (v t) (ctx.page (streamBase/128+q.val+17*t))
    let t := Strides.core (eqTable (r.drop 4)).read (eqTable (lo.drop 4)).read p
    let a := (eqTable (r.take 4)).read
    let b := (eqTable (lo.take 4)).read
    ⟨fun l => if l < 17 then Strides.useCore a b t l else full l⟩
  else ⟨full⟩

theorem message_eq (r lo : List FE2) (v : Pages) (ctx : DotContext) (h : ctx.low = eqAtFB lo) :
    (message r lo v ctx).read =
      messageGather (cacheEq r) v ctx (prepareGather 128 ctx.low) := by
  funext l
  rw [messageGather_eq,cacheEq_eq]
  unfold message
  by_cases hp : 4 ≤ r.length ∧ 4 ≤ lo.length
  · rw [ite_eq_left hp]
    simp only [eqTable_eq,cacheEq_eq]
    by_cases hl : l < 17
    · rw [ite_eq_left hl,Strides.useCore_eq r lo hp.1 hp.2 _ _ hl]
      simp only [messageRuns,h]
    · rw [ite_eq_right hl]
  · rw [ite_eq_right hp]

/-- Materialize the four end-of-stream reads before traversing the conjugates.
    The original function handles arbitrary out-of-range indices. -/
def padRows (ctx : DotContext) : Built (Nat → Nat → FE2) :=
  let f := fun l i => pageRead ctx (messageRead (2048+i) l)
  let a := Array.ofFn fun l : Fin 17 => Array.ofFn fun i : Fin 4 => f l.val i.val
  ⟨fun l i => if h : l < 17 ∧ i < 4 then
    (a[l]'(by simpa only [a,Array.size_ofFn] using h.1))[i]'(by
      simpa only [a,Array.getElem_ofFn,Array.size_ofFn] using h.2)
    else f l i⟩

theorem padRows_eq (ctx : DotContext) :
    (padRows ctx).read = fun l i => pageRead ctx (messageRead (2048+i) l) := by
  funext l i
  simp only [padRows,Array.getElem_ofFn,dite_eq_ite,ite_self]

def padWords (w : Pages) : Built Pages :=
  let a := Array.ofFn fun i : Fin 4 => w (2048+i.val)
  ⟨fun i => if h : i < 4 then a[i]'(by simpa only [a,Array.size_ofFn] using h) else w (2048+i)⟩

theorem padWords_eq (w : Pages) :
    (padWords w).read = fun i => w (2048+i) := by
  funext i
  simp only [padWords,Array.getElem_ofFn,dite_eq_ite,ite_self]

def fourTerms (f : Nat → FE2) : FE2 := f 0 + f 1 + f 2 + f 3

theorem fourTerms_eq (f : Nat → FE2) : fourTerms f = ∑ q : Fin 4, f q.val := by
  rw [Fin.sum_univ_eq_sum_range]
  simp [fourTerms,sum_range_succ]

structure Input where
  w0 : FE2
  v : Pages
  pad : Pages
  sig : Array FE2
  msg : Pages
  weights : Array GatherFactor
  c0 : FE2
  c1 : FE2
  v0 : FE2
  v1 : FE2
  v2 : FE2

def makeInput (digits : Array GatherFactor) (msg u v : Pages) (n : Nat) (ctx : DotContext) : Input :=
  let w := fun i => m2B (u i) (v (i/n))
  let row := prepareGather 128 u
  let sig := Strides.sigBand u v ctx.low row digits n
  let c := m2B (u 0) (ctx.low 127)
  let d := dotGFArr row digits 1 0 127
  ⟨w 0,v,(padWords w).read,sig,msg,Strides.weights v c d,c,d,m2B (w 2048) (ctx.low 127),
    sumRangeFE2 3 (fun i => m2B (w (2049+i)) (ctx.low i)),
    sumRangeFE2 31 (fun i => m2B (w (2452+i)) (ctx.low (19+i)))⟩

def input (r lo : List FE2) (ctx : DotContext) (digits : Array GatherFactor) : Input :=
  let u := (eqTable (r.take 7)).read
  let v := (eqTable (r.drop 7)).read
  let n := 2^(r.take 7).length
  makeInput digits (message (r.take 7) lo v ctx).read u v n ctx

namespace Carry

@[inline] private def bits : List FE2 → FE2 × FE2
  | [] => (1,1)
  | a::_ => (1+a,a)

private theorem bits_eq (r : List FE2) :
    bits r = (eqAtF (r.take 1) 0,eqAtF (r.take 1) 1) := by
  cases r <;> simp [bits,eqAtF_succ]

/- Track both aligned and successor products. A carry either stops at the
   current digit or increments the remaining digits. -/
def pair : Nat → List FE2 → List FE2 → FE2 × FE2
  | 0, r, p => (m2B (eqAtFB r 0) (eqAtFB p 0), 0)
  | n+1, r, p =>
    let t := pair n (r.drop 1) (p.drop 1)
    let (u,v) := bits r
    let (x,y) := bits p
    (m2B (m2B u x + m2B v y) t.1, m2B (m2B v x) t.1 + m2B (m2B u y) t.2)

private theorem odds (f : Nat → FE2) (n : Nat) :
    (∑ i ∈ range (2^(n+1)-1), f i) =
      (∑ j ∈ range (2^n), f (2*j)) + ∑ j ∈ range (2^n-1), f (2*j+1) := by
  have hp : 0 < 2^n := by positivity
  rw [show 2^(n+1)-1 = 2*(2^n-1)+1 by rw [pow_succ]; omega,
    sum_range_succ,sum_range_two_mulW,sum_add_distrib,add_right_comm]
  exact congrArg (· + _) ((sum_range_succ (fun j => f (2*j)) (2^n-1)).symm.trans (by
    rw [Nat.sub_add_cancel hp]))

theorem pair_eq (n : Nat) (r p : List FE2) :
    pair n r p = ((∑ i ∈ range (2^n), eqAtF r i * eqAtF p i),
      ∑ i ∈ range (2^n-1), eqAtF r (i+1) * eqAtF p i) := by
  induction n generalizing r p with
  | zero => simp [pair,m2B_mul,eqAtFB_eq]
  | succ n ih =>
    rw [pair,ih,sum_cube_succW,odds]
    simp only [bits_eq,m2B_mul,mul_sum]
    rw [Prod.mk.injEq]
    constructor
    · refine sum_congr rfl fun i _ => ?_
      rw [eqEven,eqEven,eqOdd,eqOdd]
      ring
    · refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
      · rw [eqOdd,eqEven]; ac_rfl
      · rw [show 2*i+1+1=2*(i+1) by omega,eqEven,eqOdd]; ac_rfl

theorem next_eq (r p : List FE2) :
    (pair 7 r p).2 =
      dotGFArr (prepareGather 128 (eqAtFB r)) (prepareGather 128 (eqAtFB p)) 1 0 127 := by
  rw [pair_eq,gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
  simp only [eqAtFB_eq,Nat.zero_add,Nat.add_comm 1]
  rfl

/- The signature slice uses two 8-aligned windows. The shorter slices
   discard just four leading or three trailing terms of the first window. -/
@[inline] def aligned (r p : List FE2) (a b n : Nat) :=
  let v := (eqTable (r.drop 3)).read
  let w := (eqTable (p.drop 3)).read
  m2B (digitPair 3 r p) (sumRangeFE2 n fun i => m2B (v (a+i)) (w (b+i)))

theorem aligned_eq (r p : List FE2) (a b n : Nat) :
    aligned r p a b n =
      ∑ i ∈ range (8*n), eqAtFB r (8*a+i) * eqAtFB p (8*b+i) := by
  simp only [aligned,digitPair_eq,eqTable_eq,cacheEq_eq,m2B_mul,sumRangeFE2_eq,eqAtFB_eq]
  rw [mul_sum,sum_range_mulW]
  refine sum_congr rfl fun j _ => ?_
  have h := lowPair_eq id (fun _ _ => rfl) 3 (a+j) (b+j) r p
  simp only [id_eq] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [show i+2^3*(a+j)=8*a+(i+8*j) by omega,show i+2^3*(b+j)=8*b+(i+8*j) by omega]

def sig (r p : List FE2) (u v low : Pages) :=
  let z := aligned r p 0 7 9
  let y := aligned r p 9 0 7
  let x := z - sumRangeFE2 4 (fun i => m2B (u i) (low (56+i)))
  let t := z - sumRangeFE2 3 (fun i => m2B (u (69+i)) (low (125+i)))
  Array.ofFn fun q : Fin 4 =>
    if q.val = 0 then m2B (v 16) x else
      m2B (v (15+q.val)) y + m2B (v (16+q.val)) (if q.val = 3 then t else z)

theorem sig_eq (r p : List FE2) (v : Pages) :
    sig r p (eqAtFB r) v (eqAtFB p) =
      Strides.sigBand (eqAtFB r) v (eqAtFB p) (prepareGather 128 (eqAtFB r))
        (prepareGather 128 (eqAtFB p)) 128 := by
  let f := fun i => eqAtFB r i * eqAtFB p (56+i)
  have hz : aligned r p 0 7 9 = ∑ i ∈ range 72, f i := by
    rw [aligned_eq]
    simp [f]
  have hx : aligned r p 0 7 9 - sumRangeFE2 4 (fun i => m2B (eqAtFB r i) (eqAtFB p (56+i))) =
      ∑ i ∈ range 68, eqAtFB r (4+i) * eqAtFB p (60+i) := by
    rw [hz,show 72 = 4+68 by decide,sum_range_add,sumRangeFE2_eq]
    simp only [f,m2B_mul,← Nat.add_assoc,add_sub_cancel_left]
  have ht : aligned r p 0 7 9 - sumRangeFE2 3 (fun i => m2B (eqAtFB r (69+i)) (eqAtFB p (125+i))) =
      ∑ i ∈ range 69, eqAtFB r (0+i) * eqAtFB p (56+i) := by
    rw [hz,show 72 = 69+3 by decide,sum_range_add,sumRangeFE2_eq]
    simp only [f,m2B_mul,← Nat.add_assoc,Nat.zero_add,add_sub_cancel_right]
  unfold sig Strides.sigBand
  dsimp only [↓reduceIte]
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide),hx,ht,hz,aligned_eq]
  simp only [f,Nat.zero_add,show 8*7 = 56 by decide,show 8*9 = 72 by decide,Nat.mul_zero,ite_true]

def suffix (u v low : Pages) :=
  m2B (v 19) (sumRangeFE2 31 fun i => m2B (u (2452+i)) (low (19+i)))

private theorem suffix_eq (u v low : Pages) :
    suffix u v low =
      sumRangeFE2 31 (fun i => m2B (m2B (u (2452+i)) (v ((2452+i)/128))) (low (19+i))) := by
  simp only [suffix,m2B_mul,sumRangeFE2_eq,mul_sum]
  refine sum_congr rfl fun i h => ?_
  have := mem_range.mp h
  rw [show (2452+i)/128 = 19 by omega]
  ac_rfl

/- The shifted low digit is the summation index. At most one of three
   carries applies to each position, and all 17 lanes share its products. -/
def windows (n stride : Nat) (u v : Pages) (p : Array FE2) : Array FE2 :=
  let w := prepareGather (16+n) fun i =>
    m2B (u (i%n)) (p.getD (stride*(i%n)+(16/n-i/n)) 0)
  let d := prepareGather n v
  Array.ofFn fun l : Fin 17 => dotGFArr w d (16-l.val) 0 n

private theorem windows_eq (n s : Nat) (hn : n = 8 ∨ n = 16) (u v : Pages) (p : Array FE2)
    (l : Nat) (hl : l < 17) :
    (windows n s u v p).getD l 0 =
      sumRangeFE2 n fun i => m2B (m2B (u i) (v ((i+l)%n))) (p.getD (s*i+(i+l)/n) 0) := by
  rw [windows]
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hl,Option.getD_some,
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sumRangeFE2_eq]
  symm
  refine sum_bij (fun i _ => (i+l)%n) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi j hj h
    have := mem_range.mp hi
    have := mem_range.mp hj
    rcases hn with rfl | rfl <;> omega
  · intro j hj
    have := mem_range.mp hj
    refine ⟨(16-l+j)%n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
    rcases hn with rfl | rfl <;> omega
  · intro i hi
    have := mem_range.mp hi
    have h₀ : (16-l+(i+l)%n)%n = i := by rcases hn with rfl | rfl <;> omega
    have h₁ : 16/n-(16-l+(i+l)%n)/n = (i+l)/n := by rcases hn with rfl | rfl <;> omega
    simp only [h₀,h₁,Nat.zero_add,m2B_mul]
    ac_rfl

def inner (u v : Pages) (p : Array FE2) :=
  let w := windows 8 2 u v p
  Array.ofFn fun i : Fin 17 => w.getD i.val 0

private theorem inner_eq (u v : Pages) (p : Array FE2) :
    inner u v p = Strides.core u v p := by
  unfold inner Strides.core
  dsimp only
  refine congrArg Array.ofFn (funext fun q => ?_)
  rw [windows_eq 8 2 (Or.inl rfl) _ _ _ _ q.isLt]
  refine congrArg (sumRangeFE2 8) (funext fun j => ?_)
  rw [show 2*j+(j+q.val)/8=(q.val+17*j)/8 by omega, Nat.add_comm j q.val]

/-- Precompute the strided stream window and the final plane once per
    evaluation point. All conjugates use exactly the same two arrays. -/
structure Shared where
  stream : Array GatherFactor
  plane : Array GatherFactor

def shared (ctx : DotContext) : Shared :=
  ⟨prepareGather 288 (fun i => ctx.page (streamBase/128+i/16+17*(i%16))),
   prepareGather 64 (fun i => ctx.page (8128+i))⟩

def messageDots (d : Shared) (v : Pages) : Array FE2 :=
  let w := prepareGather 16 v
  Array.ofFn fun q : Fin 18 => dotGFArr w d.stream 0 (16*q.val) 16

private theorem messageDots_eq (ctx : DotContext) (v : Pages) :
    messageDots (shared ctx) v = Array.ofFn fun q : Fin 18 =>
      sumRangeFE2 16 fun i => m2B (v i) (ctx.page (streamBase/128+q.val+17*i)) := by
  unfold messageDots shared
  dsimp only
  refine congrArg Array.ofFn (funext fun q => ?_)
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega),sumRangeFE2_eq]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [Nat.zero_add,show (16*q.val+i)/16 = q.val by omega,
    show (16*q.val+i)%16 = i by omega,m2B_mul]

def planeWeights (w : Array FE2) := prepareGather 64 fun i => w.getD i 0

private theorem planeDot_eq (ctx : DotContext) (w : Array FE2) :
    dotGFArr (planeWeights w) (shared ctx).plane 0 0 64 =
      sumRangeFE2 64 (fun i => m2B (w.getD i 0) (ctx.page (8128+i))) := by
  rw [planeWeights,shared,gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
  simp only [Nat.zero_add,sumRangeFE2_eq,m2B_mul]

def fastMessage (r lo : List FE2) (v : Pages) (ctx : DotContext) (d : Shared) : Built Pages :=
  let full := fun l => messageRuns (eqAtFB r) v ctx (streamBase+l)
  if 4 ≤ r.length ∧ 4 ≤ lo.length then
    let p := messageDots d v
    let t := inner (eqTable (r.drop 4)).read (eqTable (lo.drop 4)).read p
    let h := windows 16 1 (eqTable (r.take 4)).read (eqTable (lo.take 4)).read t
    ⟨fun l => if l < 17 then h.getD l 0 else full l⟩
  else ⟨full⟩

private theorem fastMessage_eq (r lo : List FE2) (v : Pages) (ctx : DotContext) :
    (fastMessage r lo v ctx (shared ctx)).read = (message r lo v ctx).read := by
  funext l
  unfold fastMessage message
  by_cases h : 4 ≤ r.length ∧ 4 ≤ lo.length
  · simp only [ite_eq_left h]
    by_cases hl : l < 17
    · simp only [ite_eq_left hl,messageDots_eq,inner_eq,windows_eq 16 1 (Or.inr rfl) _ _ _ _ hl,
        Strides.useCore,Nat.one_mul]
    · simp only [ite_eq_right hl]
  · simp only [ite_eq_right h]

def buildRows (dShared : Shared) (r lo : List FE2) (ctx : DotContext) (u v : Pages) : Input :=
  let w := fun i => m2B (u i) (v (i/128))
  let msg := (fastMessage (r.take 7) lo v ctx dShared).read
  let s := sig (r.take 7) lo u v ctx.low
  let c := m2B (u 0) (ctx.low 127)
  let d := (pair 7 (r.take 7) lo).2
  ⟨w 0,v,(padWords w).read,s,msg,Strides.weights v c d,c,d,m2B (w 2048) (ctx.low 127),
    sumRangeFE2 3 (fun i => m2B (w (2049+i)) (ctx.low i)),
    suffix u v ctx.low⟩

def build (dShared : Shared) (r lo : List FE2) (ctx : DotContext) (digits : Array GatherFactor) : Input :=
  if (r.take 7).length = 7 then
    buildRows dShared r lo ctx (eqTable (r.take 7)).read (eqTable (r.drop 7)).read
  else input r lo ctx digits

theorem build_eq (r lo : List FE2) (ctx : DotContext) (h : ctx.low = eqAtFB lo) :
    build (shared ctx) r lo ctx (compact ctx).digits = input r lo ctx (compact ctx).digits := by
  unfold build
  split
  next hr =>
    simp only [input,makeInput,hr,show (2 : Nat)^7 = 128 by rfl,compact,h,eqTable_eq,cacheEq_eq,
      buildRows,sig_eq,next_eq,suffix_eq,fastMessage_eq]
  · rfl

end Carry

def Input.get (x : Input) (g : Prepared) (pads : Nat → Nat → FE2) (l : Nat) : FE2 :=
  let a := yAddr 0 l - 1
  let cont := Strides.cont x.weights g.rows x.v g.ctx x.c0 x.c1 (a/128)
  let tails := m2B x.v0 (g.ctx.page (a/128+16)) + m2B x.v1 (g.ctx.page (a/128+17)) +
    m2B x.v2 (g.ctx.page (a/128+20))
  cont - m2B x.w0 (m2B (g.ctx.low a) (g.ctx.page (a/128))) + tails +
    if l < 17 then
      let sig := fourTerms fun q => m2B (x.sig.getD q 0) (g.ctx.page (7936+4*l+q))
      x.msg l + sumRangeFE2 4 (fun i => m2B (x.pad i) (pads l i)) +
        sig
    else 0

theorem input_eq (r lo : List FE2) (ctx : DotContext) (h : ctx.low = eqAtFB lo) :
    (Carry.build (Carry.shared ctx) r lo ctx (compact ctx).digits).get (compact ctx) (padRows ctx).read = inputPages r (compact ctx) := by
  rw [Carry.build_eq r lo ctx h]
  funext l
  simp only [input,eqTable_eq,message_eq _ _ _ _ h,makeInput,Input.get,inputPages,compact,padRows_eq,padWords_eq,fourTerms_eq,
    Strides.sigBand_eq,Strides.cont_eq,splitEq,continueRuns,suffixGather,sigCache,Stripes.slice_eq,
    Strides.bucket0,Strides.bucket1,
    Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,Fin.isLt,dite_true,Option.getD_some,Array.getElem_ofFn]
  simp only [m2B_mul]

/-- For nonempty low points the two coefficients are complementary.
    Keep the general formula for all other cases. -/
@[inline] private def blend (complement : Bool) (a b x y : FE2) : FE2 :=
  if complement then x + m2B (x+y) b else m2B x a + m2B y b

private theorem blend_eq (a b x y : FE2) :
    blend (decide (a = 1+b)) a b x y = m2B x a + m2B y b := by
  simp only [blend,decide_eq_true_eq]
  split
  next h => simp only [h,m2B_mul,mul_add,add_mul,mul_one,add_assoc]
  · rfl

/-- Blend the two columns once, then apply their 25 coefficients to all six
    segments before weighting the six segment sums. -/
private def laneContract (col : LaneRow) (a b : FE2) (eval : Pages) : FE2 :=
  let complement := decide (a = 1+b)
  let w := prepareGather 25 fun l => blend complement a b (col.left.getD l 0) (col.right.getD l 0)
  sumRangeFE2 6 fun s => m2B (col.seg.getD s 0)
    (sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (eval (j+25*s)))) 0 25)

private theorem laneContract_eq (col : LaneRow) (a b : FE2) (eval : Pages) :
    laneContract col a b eval =
    sumRangeFE2 150 fun l => m2B (m2B (col.read 0 l) a + m2B (col.read 1 l) b) (eval l) := by
  have help (f : Nat → FE2) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  have get (f : Nat → FE2) (j : Nat) (hj : j < 25) :
      (prepareGather 25 f).getD j gf0 = prepareGatherFactor (f j) := by
    rw [prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]
  simp only [laneContract,sumRangeFE2_eq,sumU_eq,Nat.sub_zero,← List.range_eq_range',help,m2B_mul]
  conv_rhs => rw [show 150 = 25*6 by decide,sum_range_mulW]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have := mem_range.mp hs
  rw [get _ _ h,multiplyGatherFactors_eq,fin_m2U_eq,blend_eq]
  simp only [LaneRow.read,ite_eq_left (show j+25*s < 150 by omega),
    show (j+25*s)%25 = j by omega,show (j+25*s)/25 = s by omega,one_ne_zero,↓reduceIte,m2B_mul]
  ring

def lanes (col : LaneRow) (lo : List FE2) (state : Pages) (first : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let eval := match first with
    | none => state
    | some bottom => fun l => if l < 25 then bottom l else state (l-25)
  laneContract col a b eval

private theorem lanes_eq (col : LaneRow) (lo : List FE2) (state : Pages) (first : Option Pages) :
    lanes col lo state first =
      let eval := match first with
        | none => state
        | some bottom => fun l => if l < 25 then bottom l else state (l-25)
      sumRangeFE2 150 fun l => m2B (scaleRuns col.read lo l) (eval l) := by
  simp only [lanes,laneContract_eq,scaleRuns]

def physical (col : LaneRow) (top : Bool) (r : List FE2) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  let state := (makeState r lo.tail g.ctx b).get r lo.tail g
  lanes col lo state (if top then none else some ((Carry.build d r lo.tail g.ctx g.digits).get g pads))

theorem physical_eq (col : LaneRow) (top : Bool) (c : KClaimF) (k : Fin 32)
    (ctx : DotContext) (lo : List FE2) (b : Periodic.Basis) (hb : Periodic.Supports b ctx) (hl : ctx.low = eqAtFB lo.tail) :
    physical col top (coeffRow c k) (compact ctx) lo b (padRows ctx).read (Carry.shared ctx) =
      physicalPages col.read top c k (prepPages ctx) lo := by
  have he (r : List FE2) : inputPages r (compact ctx) = inputPages r (prepPages ctx) := rfl
  have hs (r : List FE2) :
      (makeState r lo.tail (compact ctx).ctx b).get r lo.tail (compact ctx) =
      stateGather r lo.tail (prepPages ctx).ctx (prepPages ctx).rows :=
    (state_eq r lo.tail (compact ctx) b hb).trans (stateGather_eq r lo.tail ctx).symm
  have hi (r : List FE2) : (Carry.build (Carry.shared ctx) r lo.tail (compact ctx).ctx (compact ctx).digits).get (compact ctx) (padRows ctx).read = inputPages r (compact ctx) := input_eq r lo.tail ctx hl
  cases top <;> simp only [physical,hs,hi,he,lanes_eq,physicalPages,scaleRuns] <;> rfl

private theorem orbitEq (k : Nat) (r : List FE2) (i : Nat) :
    eqAtF (r.map (invFrobFE2 k)) i = invFrobFE2 k (eqAtF r i) := by
  apply FE2.toE2_injective
  simp only [Lvm6.V.toE2_eqAtF,toE2_invFrobFE2,invFrobE2_eqAtF,List.map_map]
  congr 2
  exact funext fun x => toE2_invFrobFE2 k x

private theorem orbitPair (k n : Nat) (r p : List FE2) :
    lowPair id n (r.map (invFrobFE2 k)) p = lowPair (invFrobFE2 k) n r p := by
  induction n generalizing r p with
  | zero => rfl
  | succ n ih =>
    rw [lowPair,lowPair,← List.map_take,← List.map_drop,ih]
    simp only [orbitEq,id_eq]

/-- Cache the equality tables that depend only on an endpoint, before
    contracting against each of the four evaluation points. -/
structure Endpoint where
  top : Bool
  point : List FE2
  digit : Pages
  page : Pages
  chunk : Pages
  block : Pages
  tail : FE2

def endpoint (top : Bool) (r : List FE2) : Endpoint :=
  let p := r.drop 7
  let v := (eqTable p).read
  ⟨top,r,(eqTable (r.take 7)).read,
    v,(eqTable (p.take 2)).read,(eqTable (p.drop 2)).read,
    sumRangeFE2 9 (fun j => v (20+j))⟩

def Endpoint.state (x : Endpoint) (lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : State :=
  let low := digitPair 7 x.point lo
  let tail := m2B x.tail (ctx.low 127)
  let rows := if 2 ≤ (x.point.drop 7).length then
      Periodic.blockRows x.chunk x.block b low tail
    else Periodic.scaled (prepareGather 20 x.page) b low tail
  ⟨rows,b.high⟩

def Endpoint.run (x : Endpoint) (col : LaneRow) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  let state := (x.state lo.tail g.ctx b).get x.point lo.tail g
  lanes col lo state (if x.top then none else
    let row := if (x.point.take 7).length = 7 then
        Carry.buildRows d x.point lo.tail g.ctx x.digit x.page
      else input x.point lo.tail g.ctx g.digits
    some (row.get g pads))

private theorem runEndpoint_eq (col : LaneRow) (top : Bool) (r : List FE2) (g : Prepared)
    (lo : List FE2) (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :
    (endpoint top r).run col g lo b pads d = physical col top r g lo b pads d := by
  cases top <;> simp only [endpoint,Endpoint.run,Endpoint.state,physical,makeState,stateRows,
    Carry.build,↓reduceIte,Bool.false_eq_true] <;> rfl

/-- Each state row is a pair of contributions. The second can be
    nonzero only where a 20-word lane crosses the 128-word boundary. -/
private def compressed (s : State) :=
  prepareGather 32 fun j => (s.rows.getD j (0,0)).1

/-- Contract consecutive weights sharing a high page. A block covers
    rows from `base+j` to the earlier of the next page and the end
    of this 25-lane segment. Only the last row can have a second part.
    Six iterations cover the segment at every possible starting offset. -/
private def regroup (s : State) (w d : Array GatherFactor) (base : Nat) :
    Nat → Nat → FE2
  | 0, _ => 0
  | n+1, j =>
    if j < 25 then
      let l := base + j
      let q := 5*l/32
      let stop := min 25 ((32*q+36)/5-base)
      let off := stop-1
      let head := m2B (s.high q) (dotGFArr w d j (l%32) (stop-j))
      let z := (s.rows.getD ((base+off)%32) (0,0)).2
      let part := if z = 0 then head else
        head + m2B (s.high (q+1)) (multiplyGatherFactors (w.getD off gf0) (prepareGatherFactor z)).fin
      part + regroup s w d base n stop
    else 0

private def fastSeg (s : State) (col : LaneRow) (lo : List FE2) (input : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let d := compressed s
  let comp := decide (a = 1+b)
  let w := prepareGather 25 fun l =>
    let x := col.left.getD l 0
    let y := col.right.getD l 0
    if comp then x + m2B (x+y) b else m2B x a + m2B y b
  sumRangeFE2 6 fun t =>
    let v := match input with
      | none => regroup s w d (25*t) 6 0
      | some first => if t = 0 then
          sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (first j))) 0 25
        else regroup s w d (25*(t-1)) 6 0
    m2B (col.seg.getD t 0) v


private def Tails (s : State) : Prop :=
  ∀ i < 32, 5*i%32 < 28 → (s.rows.getD i (0,0)).2 = 0

private theorem wGet (f : Pages) {j : Nat} (hj : j < 25) :
    (prepareGather 25 f).getD j gf0 = prepareGatherFactor (f j) := by
  rw [prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]

private theorem regroup_eq (s : State) (hs : Tails s) (f : Pages) (base n j : Nat)
    (bound : j < 25 → 5*(base+24)/32 < 5*(base+j)/32+n) :
    regroup s (prepareGather 25 f) (compressed s) base n j =
      ∑ i ∈ range (25-j), f (j+i) * Periodic.fastRow s.rows s.high (base+(j+i)) := by
  induction n generalizing j with
  | zero =>
    have : 25-j=0 := by omega
    simp [regroup,this]
  | succ n ih =>
    rw [regroup]
    split
    next hj =>
      let q := 5*(base+j)/32
      let stop := min 25 ((32*q+36)/5-base)
      have js : j < stop := by unfold stop q; omega
      have sl : stop ≤ 25 := min_le_left _ _
      have same : 5*(base+(stop-1))/32 = 5*(base+j)/32 := by unfold stop q at *; omega
      have coarse (k : Nat) : 5*k/32/5 = k/32 := by
        rw [Nat.div_div_eq_div_mul,show 32*5=5*32 by decide,Nat.mul_div_mul_left _ _ (by decide : 0 < 5)]
      have big := congrArg (· / 5) same
      rw [coarse,coarse] at big
      have len : (base+j)%32 + (stop-j) ≤ 32 := by omega
      have bn : stop < 25 → 5*(base+24)/32 < 5*(base+stop)/32+n := by unfold stop q; omega
      let F := fun i => f i * Periodic.fastRow s.rows s.high (base+i)
      have part : (∑ i ∈ range (25-j), F (j+i)) =
          (∑ i ∈ range (stop-j), F (j+i)) + ∑ i ∈ range (25-stop), F (stop+i) := by
        rw [show 25-j = (stop-j)+(25-stop) by omega,sum_range_add]
        simp only [← Nat.add_assoc,show j+(stop-j) = stop by omega]
      dsimp only
      rw [ih stop bn,part]
      apply congrArg (· + _)
      rw [compressed,gather_sum _ _ _ _ _ _ _ (by omega) len]
      let z := (s.rows.getD ((base+(stop-1))%32) (0,0)).2
      have E : ∀ i < stop-j, F (j+i) =
          s.high q * (f (j+i) * (s.rows.getD ((base+j)%32+i) (0,0)).1) +
          s.high (q+1) * (f (j+i) * (s.rows.getD ((base+(j+i))%32) (0,0)).2) := by
        intro i hi
        have hq : 20*(base+(j+i))/128 = q := by unfold stop q at *; omega
        have hx : (base+(j+i))%32=(base+j)%32+i := by omega
        unfold F
        rw [Periodic.fastRow_eq,Periodic.row]
        simp only [hq,hx,m2B_mul]; simp only [mul_add]; ac_rfl
      rw [sum_congr rfl (fun i hi => E i (mem_range.mp hi)),sum_add_distrib,← mul_sum,← mul_sum]
      have last : ∑ i ∈ range (stop-j), f (j+i) * (s.rows.getD ((base+(j+i))%32) (0,0)).2 =
          f (stop-1) * z := by
        rw [sum_eq_single_of_mem (stop-j-1) (mem_range.mpr (by omega))]
        · rw [show j+(stop-j-1)=stop-1 by omega]
        · intro i hi hne
          have := mem_range.mp hi
          have hnext : i+1 < stop-j := by omega
          have hco : 5*(base+(j+i)+1)/32 = 5*(base+(j+i))/32 := by
            refine le_antisymm ?_ (Nat.div_le_div_right (by omega))
            exact (Nat.div_le_div_right (by omega : 5*(base+(j+i)+1) ≤ 5*(base+(stop-1)))).trans
              (same.le.trans (Nat.div_le_div_right (by omega)))
          have hc : 5 * ((base+(j+i))%32) % 32 < 28 := by
            rw [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod]
            unfold stop q at *; omega
          rw [hs _ (by omega) hc,mul_zero]
      rw [last,wGet f (j:=stop-1) (by omega),multiplyGatherFactors_eq,fin_m2U_eq]
      simp only [m2B_mul]
      split
      · rename_i h; change z = 0 at h; rw [h,mul_zero,mul_zero,add_zero]
      · rfl
    next hj =>
      simp [show 25-j=0 by omega]


private theorem lane_sum (f v : Pages) :
    sumU (fun j => multiplyGatherFactors ((prepareGather 25 f).getD j gf0) (prepareGatherFactor (v j))) 0 25 =
      ∑ i ∈ range 25, f i * v i := by
  have help (p : Nat → FE2) (n : Nat) : ((List.range n).map p).sum = ∑ i ∈ range n, p i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  rw [sumU_eq,Nat.sub_zero,← List.range_eq_range',help]
  refine sum_congr rfl fun i hi => ?_
  rw [wGet f (mem_range.mp hi),multiplyGatherFactors_eq,fin_m2U_eq]

private theorem fastSeg_eq (s : State) (hs : Tails s) (col : LaneRow) (lo : List FE2)
    (first : Option Pages) (r : List FE2) (g : Prepared) :
    fastSeg s col lo first = lanes col lo (s.get r lo.tail g) first := by
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let f := fun l =>
    let x := col.left.getD l 0
    let y := col.right.getD l 0
    if decide (a = 1+b) then x + m2B (x+y) b else m2B x a + m2B y b
  let eval := match first with
    | none => s.get r lo.tail g
    | some bottom => fun l => if l < 25 then bottom l else s.get r lo.tail g (l-25)
  have rg (base : Nat) : regroup s (prepareGather 25 f) (compressed s) base 6 0 =
      ∑ i ∈ range 25, f i * Periodic.fastRow s.rows s.high (base+i) := by
    simpa only [Nat.zero_add,Nat.sub_zero] using regroup_eq s hs f base 6 0 (by omega)
  change _ = sumRangeFE2 6 (fun t => m2B (col.seg.getD t 0)
    (sumU (fun j => multiplyGatherFactors ((prepareGather 25 f).getD j gf0)
      (prepareGatherFactor (eval (j+25*t)))) 0 25))
  rw [fastSeg,sumRangeFE2_eq,sumRangeFE2_eq]
  refine sum_congr rfl fun t ht => ?_
  dsimp only
  apply congrArg (m2B _)
  rw [lane_sum f (fun j => eval (j+25*t))]
  have := mem_range.mp ht
  cases first with
  | none =>
    rw [rg]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [eval,State.get,ite_eq_left (show 25*t+i < 150 by omega),Nat.add_comm i (25*t)]
  | some bottom =>
    by_cases hz : t = 0
    · subst t
      simp only [ite_true,Nat.mul_zero,Nat.add_zero]
      rw [lane_sum f bottom]
      refine sum_congr rfl fun i hi => ?_
      simp only [eval,ite_eq_left (mem_range.mp hi)]
    · simp only [ite_eq_right hz]
      rw [rg]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      simp only [eval,ite_eq_right (show ¬ i+25*t < 25 by omega),State.get,
        ite_eq_left (show 25*(t-1)+i < 150 by omega),show i+25*t-25=25*(t-1)+i by omega]

private theorem stateTails (x : Endpoint) (h : 2 ≤ (x.point.drop 7).length)
    (lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : Tails (x.state lo ctx b) := by
  intro i hi ht
  simp only [Endpoint.state,ite_eq_left h,Periodic.blockRows,
    Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,
    show min 5 (32-(5*i%32)) = 5 by omega,↓reduceIte]

def Endpoint.runByPage (x : Endpoint) (col : LaneRow) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  if 2 ≤ (x.point.drop 7).length then
    fastSeg (x.state lo.tail g.ctx b) col lo (if x.top then none else
      let row := if (x.point.take 7).length = 7 then
          Carry.buildRows d x.point lo.tail g.ctx x.digit x.page
        else input x.point lo.tail g.ctx g.digits
      some (row.get g pads))
  else x.run col g lo b pads d

theorem Endpoint.runByPage_eq (x : Endpoint) (col : LaneRow) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :
    x.runByPage col g lo b pads d = x.run col g lo b pads d := by
  unfold Endpoint.runByPage
  split
  next h => exact fastSeg_eq _ (stateTails _ h _ _ _) _ _ _ x.point g
  · rfl

structure Part where
  cols : LaneRow × LaneRow
  bottom : Endpoint
  top : Endpoint
  a : FE2
  c : FE2
  fixed : FE2
  planePoint : List FE2
  weights : Array GatherFactor

def makePart (cols : LaneColumns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) : Part :=
  let f := invFrobFE2 k.val
  ⟨cols k, endpoint false (coeffRow sp.1 k), endpoint true (coeffRow sp.2 k), f μ, f (μ*μ),
    sumRangeFE2 128 (planePage k (o.ry.drop 14)),
    (o.ry.take 14).map f,
    Carry.planeWeights (Array.ofFn fun i : Fin 64 => f (eqAtFB ((o.ry.take 14).drop 8) i.val))⟩

def Part.get (t : Part) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  let plane := m2B (m2B (digitPair 8 t.planePoint lo) t.fixed)
    (dotGFArr t.weights d.plane 0 0 64)
  t.bottom.runByPage t.cols.1 g lo b pads d + t.a * t.top.runByPage t.cols.2 g lo b pads d + t.c * plane

theorem part_eq (cols : LaneColumns) (sp : KClaimF × KClaimF) (o : Wire.FastResult)
    (μ : FE2) (k : Fin 32) (ctx : DotContext) (lo : List FE2) (b : Periodic.Basis)
    (hb : Periodic.Supports b ctx) (hl : ctx.low = eqAtFB lo.tail) :
    (makePart cols sp o μ k).get (compact ctx) lo b (padRows (compact ctx).ctx).read (Carry.shared (compact ctx).ctx) =
      partPages (laneView cols) sp o μ k (prepPages ctx) lo := by
  rw [show Carry.shared (compact ctx).ctx = Carry.shared ctx by rfl,
      show (padRows (compact ctx).ctx).read = (padRows ctx).read by rfl]
  simp only [makePart,Part.get,Endpoint.runByPage_eq,runEndpoint_eq,Carry.planeDot_eq,digitPair_eq,orbitPair,physical_eq _ _ _ _ ctx lo b hb hl,partPages,planePages]
  rfl

/- The first seventeen typed pages preserve the low seven address bits.
   Their table therefore contracts against the digit weights just once. -/
def Rect (ctx : DotContext) (b : Periodic.Basis) : Prop :=
  ∀ q < 17, ∀ i < 128, ctx.page (3072+(i+128*q)) = b.digit i * b.high (24+q)

private theorem rect (lo hi : List FE2) (vs : Array FE2) :
    Rect (compact (sparseContext lo hi vs)).ctx (Periodic.basis (eqAtFB hi) vs) := by
  intro q hq i hi'
  simp only [compact,sparseContext_eq,sparsePage,pageDot,Periodic.basis]
  have move : SparsePages.move SparsePages.dst 32 ((3072+(i+128*q))%8192) =
      128*(SparsePages.dst (4*(24+q))/4)+i := by
    unfold SparsePages.move SparsePages.dst SparsePages.packed SparsePages.transpose
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
    omega
  rw [move,Nat.mul_add_div (by decide : 0 < 128),Nat.div_eq_of_lt hi',Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi',mul_comm]

def prefixRun (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) (v t : Pages) :=
  if ((r.drop 7).take 7).length = 7 then
    let d := sumRangeFE2 128 fun i => m2B (v i) (b.digit i)
    let h := sumRangeFE2 17 fun j => m2B (t j) (b.high (24+j))
    m2B (digitPair 7 r lo) (m2B d h)
  else pairCache r lo ctx 0 (24*page) (17*page)

private theorem prefixRun_eq (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis)
    (h : Rect ctx b) :
    prefixRun r lo ctx b (eqAtFB ((r.drop 7).take 7)) (eqAtFB ((r.drop 7).drop 7)) =
      pairCache r lo ctx 0 (24*page) (17*page) := by
  unfold prefixRun
  split
  next hr =>
    unfold pairCache
    dsimp only
    rw [ite_eq_left (by decide : 0%128=0 ∧ (24*page)%128=0)]
    simp only [show 17*page%128 = 0 by decide,show 17*page/128 = 128*17 by decide,
      show 24*page/128 = 3072 by decide, Nat.zero_div,Nat.zero_add,splitEq,cacheEq_eq,
      hr,digitPair_eq,show (2 : Nat)^7 = 128 by rfl,m2B_mul,sumRangeFE2_eq,range_zero,sum_empty,add_zero]
    rw [sum_range_mulW 128 17]
    refine congrArg (lowPair id 7 r lo * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have iq := mem_range.mp hi
    rw [h q (mem_range.mp hq) i iq,Stripes.eq_period _ hr (i+128*q),
      show (i+128*q)%128 = i by omega,show (i+128*q)/128 = q by omega]
    ac_rfl
  · rfl

/-- Materialize all three equality factors before visiting typed addresses. -/
def typed (basis : Periodic.Basis) (r lo : List FE2) (ctx : DotContext) (u v t : Pages) : FE2 :=
  let n := 2^(r.take 7).length
  let m := 2^((r.drop 7).take 7).length
  let upper := fun i => m2B (v i) (t (i/m))
  let w := fun i => m2B (u i) (upper (i/n))
  let low := digitPair 7 r lo
  let cell := fun a b => m2B (w a) (m2B (ctx.low b) (ctx.page (b/128)))
  let run := fun a b len =>
    if a%128 = 0 ∧ b%128 = 0 then
      m2B low (sumRangeFE2 (len/128) (fun i => m2B (upper (a/128+i)) (ctx.page (b/128+i)))) +
        sumRangeFE2 (len%128) (fun j => cell (a+(128*(len/128)+j)) (b+(128*(len/128)+j)))
    else sumRangeFE2 len fun i => cell (a+i) (b+i)
  let slot := fun i => eqAtFB r i * (address i).elim 0 (fun j => ctx.low j * ctx.page (j/128))
  prefixRun r lo ctx basis v t +
  (run (48*page) (41*page) (5*page) +
  (run trY streamBase 34875 +
  (run sigY sigBase 597 +
  (Stripes.reads u ctx.low upper ctx.page n lo.length
    (sumRangeFE2 4 (fun i => slot (mdY+i)))))))

def scalar (b : Periodic.Basis) (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :=
  if o.coeff = 0 then 0 else
    (1+betaFE2+lo.headD 0) * typed b o.ry lo.tail ctx (eqTable (o.ry.take 7)).read
      (eqTable ((o.ry.drop 7).take 7)).read (eqTable ((o.ry.drop 7).drop 7)).read

theorem scalar_eq (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2)
    (h : ctx.low = eqAtFB lo.tail) (b : Periodic.Basis) (hs : Rect ctx b) :
    scalar b o ctx lo = scalarCache o ctx lo := by
  have hx (l : Nat) : (xsY+512*l+60)%128 ≠ 0 := by unfold xsY pubY sigY trY; omega
  have hy (l : Nat) : (ysY+512*l+60)%128 ≠ 0 := by unfold ysY xsY pubY sigY trY; omega
  simp only [scalar,digitPair_eq,eqTable_eq,scalarCache,typed,typedCache,pairCache,splitEq,tripleEq,
    h,cacheEq_eq,prefixRun_eq _ _ _ _ hs,Stripes.reads_eq,Stripes.full,hx,hy,false_and,↓reduceIte,m2B_mul]

structure Ready where
  factor : FE2
  rows : Array (FE2 × Part)
  size : rows.size = 32

def build (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : LaneColumns) : Ready :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, makePart cols sp o μ k)
  ⟨out.2,cache,Array.size_ofFn ..⟩

def Ready.run (t : Ready) (o : Wire.FastResult) (g : Prepared) (lo : List FE2) (b : Periodic.Basis) :=
  let pads := (padRows g.ctx).read
  let d := Carry.shared g.ctx
  scalar b o g.ctx lo + t.factor * (∑ i : Fin 4, ∑ j : Fin 8,
    let k : Fin 32 := ⟨8*i.val+j.val,by omega⟩
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    term.1 * term.2.get g lo b pads d)

theorem run_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : LaneColumns) (lo hi : List FE2) (vs : Array FE2) :
    (build sp o μ ds cols).run o (compact (context lo.tail hi vs)) lo
      (Periodic.basis (eqTable hi).read vs) =
      byPages sp o μ ds (laneView cols) (sparseContext lo.tail hi vs) lo := by
  have hl : (compact (sparseContext lo.tail hi vs)).ctx.low = eqAtFB lo.tail := by
    rw [sparseContext_eq]; rfl
  simp only [build,Ready.run,scalar_eq _ _ _ hl _ (rect lo.tail hi vs),byPages,Array.getElem_ofFn,context_eq,eqTable_eq,cacheEq_eq,
    part_eq _ _ _ _ _ _ _ _ (Periodic.supports lo.tail hi vs) hl]
  rfl

def launch (o : Wire.FastResult) (t : Ready) : Built Dot7 :=
  ⟨fun lo hi _ vs => t.run o (compact (context lo.tail hi vs)) lo
    (Periodic.basis (eqTable hi).read vs)⟩

end Tables

open Tables in
def dotBuilt (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : LaneColumns) : Built Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    launch o (build sp o μ ds cols)
  else ⟨dotBasis x sp o μ ts ds (laneView cols)⟩

open Tables in
def dotTables (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : LaneColumns) : Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    (launch o (build sp o μ ds cols)).read
  else dotBasis x sp o μ ts ds (laneView cols)

theorem dotTables_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : LaneColumns) :
    dotTables x sp o μ ts ds cols = dotFused x sp o μ ts ds (laneView cols) := by
  simp only [dotTables,Tables.launch,Tables.run_eq,dotFused]

theorem dotBuilt_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : LaneColumns) :
    (dotBuilt x sp o μ ts ds cols).read = dotTables x sp o μ ts ds cols := by
  unfold dotBuilt dotTables
  split <;> rfl

end Packed674.Unified.Terminal.Grid
end ScopeSparseTables

section ScopeSparseCached
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

namespace Tables

/- Exactly the thirteen slots [32,45) contribute to every fixed plane.
   Generate their conjugates together before constructing the 32 parts. -/
def planeWeight (row : Array FE2) :=
  sumRangeFE2 13 fun i => m2B (row.getD i 0) (FE2.ofK (tau32FK.getD i 0))

theorem planeWeight_eq (r : List FE2) (k : Fin 32) :
    planeWeight (Array.ofFn fun i : Fin 13 => invFrobFE2 k.val (eqAtFB r (32+i.val))) =
      sumRangeFE2 128 (planePage k r) := by
  have before : ∑ i ∈ range 32, planePage k r i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [planePage,dite_eq_right (by omega)]
  have after : ∑ i ∈ range 83, planePage k r (32+(13+i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [planePage,dite_eq_right (by omega)]
  rw [planeWeight,sumRangeFE2_eq,sumRangeFE2_eq,show 128 = 32+(13+83) by decide,
    sum_range_add,sum_range_add,before,after,zero_add,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h,Option.getD_some,
    planePage,dite_eq_left (by omega),m2B_mul]
  simp only [tau32FE2,Nat.add_sub_cancel_left]

/-- Generate the 32 conjugates once before evaluating the four twisted points. -/
def cachedBuild (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : LaneColumns) : Ready :=
  let out := ringOutB1F ds
  let bottom := powerRows sp.1.point.toArray
  let top := powerRows sp.2.point.toArray
  let points := powerRows (o.ry.take 14).toArray
  let weights := powerRows (Array.ofFn fun i : Fin 64 =>
    eqAtFB ((o.ry.take 14).drop 8) i.val)
  let plane := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (o.ry.drop 14) (32+i.val))
  let cache := Array.ofFn fun k : Fin 32 =>
    let f := invFrobFE2 k.val
    let row : Part := ⟨cols k, endpoint false ((bottom.getD k.val #[]).toList.take 12),
      endpoint true ((top.getD k.val #[]).toList.take 12), f μ, f (μ*μ),
      planeWeight (plane.getD k.val #[]), (points.getD k.val #[]).toList,
      Carry.planeWeights (weights.getD k.val #[])⟩
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, row)
  ⟨out.2,cache,Array.size_ofFn ..⟩

theorem cachedBuild_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : LaneColumns) :
    cachedBuild sp o μ ds cols = build sp o μ ds cols := by
  simp only [cachedBuild,build,makePart,powerRows_eq,Array.toList_map,
    coeffRow,Array.map_ofFn,Function.comp_def,planeWeight_eq]

def cachedDot (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : LaneColumns) : Built Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    launch o (cachedBuild sp o μ ds cols)
  else ⟨dotBasis x sp o μ ts ds (laneView cols)⟩

theorem cachedDot_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : LaneColumns) :
    cachedDot x sp o μ ts ds cols = dotBuilt x sp o μ ts ds cols := by
  simp only [cachedDot,dotBuilt,cachedBuild_eq]

end Tables
end Packed674.Unified.Terminal.Grid
end ScopeSparseCached

section ScopeSparseFront
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Replay
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

def Captured.sparseDot (x : Hdr) (a : Captured) : Dot7 :=
  dotFused x a.sp a.o a.μ a.ts a.ds (bank a.sp)

theorem Captured.sparse_agrees (x : Hdr) (a : Captured) (lo hi : List FE2) (vs : Array FE2)
    (hl : lo.length = 8) (hh : hi.length = 6) :
    a.sparseDot x lo hi vs.toList vs = dot7 (physical (a.claim x)).f lo hi vs.toList := by
  rw [sparseDot, dotFused_eq x a.sp a.o a.μ a.ts a.ds lo hi vs hl hh, bundleBank_eq]
  rfl

def Captured.sparseOut (x : Hdr) (a : Captured) : FE2 × Dot7 :=
  let data := materializeBank a.sp
  let cols := lookupBank data
  let fb := bundleBank a.sp a.o a.μ a.ts (laneView cols)
  let cl := claimOfBHF fb [scalarOpt x a.o] (ringOutB1F a.ds)
  (cl.v, (Tables.cachedDot x a.sp a.o a.μ a.ts a.ds cols).read)

theorem Captured.sparseOut_eq (x : Hdr) (a : Captured) :
    a.sparseOut x = ((a.claim x).v, a.sparseDot x) := by
  simp only [sparseOut, lookupBank_eq, Tables.cachedDot_eq, dotBuilt_eq, dotTables_eq, bundleBank_eq, claim, sparseDot]

def sparseObserved (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (capture x) fun a => VF.pure (a.sparseOut x)

def sparseDirect (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (captureDirect x) fun a => VF.pure (a.sparseOut x)

theorem sparseDirect_eq (x : Hdr) : sparseDirect x = sparseObserved x := by
  by_cases h : liveOk = true
  · have hc : captureDirect x = capturePaired x := by
      simp only [captureDirect,capturePaired,wireDirect_eq h,wireLookup_eq,TwinRuns.paired_eq]
    rw [sparseDirect,sparseObserved,hc,capturePaired_eq x h]
  · funext π tr
    simp [sparseDirect,sparseObserved,VF.guard,h]

def sparseRetained (x : Hdr) : VF (FClaim × Dot7) :=
  VF.guard liveOk <| VF.bind (capture x) fun a =>
    VF.pure (physical (a.claim x), a.sparseDot x)

theorem retained_original {x : Hdr} {raw : ByteArray} {tr : List NV} {cl : FClaim} {dot : Dot7}
    (checked : liveOk = true) (ok : sparseRetained x raw tr = some ((cl,dot),[])) :
    ∃ c : FClaim, cl = physical c ∧
      fastOpt liveCache.eval phiFastPure4 phiFastLeaf4 x raw tr = some (c,[]) := by
  unfold sparseRetained VF.guard at ok
  rw [ite_eq_left checked] at ok
  unfold VF.bind at ok
  cases e : capture x raw tr with
  | none => rw [e] at ok; cases ok
  | some z =>
    rw [e] at ok
    simp only [Option.bind_some,VF.pure,Option.some.injEq,Prod.mk.injEq] at ok
    refine ⟨z.1.claim x,ok.1.1.symm,?_⟩
    rw [← captured_eq,VF.bind,e]
    exact congrArg (fun r => some (z.1.claim x,r)) ok.2

end Packed674.Unified.Terminal.Grid
end ScopeSparseFront
