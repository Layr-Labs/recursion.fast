import ColumnProjection

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The stream and low-coordinate weights are shared by all conjugates.
structure CarryPlan where
  data : Carry.Shared
  low : List FE2
  digit : Array GatherFactor
  page : Array GatherFactor
  sig : Pages

def carryPlan (d : Carry.Shared) (lo : List FE2) : CarryPlan :=
  ⟨d,lo,prepareGather 16 (eqTable (lo.take 4)).read,
    prepareGather 8 (eqTable (lo.drop 4)).read,(eqTable (lo.drop 3)).read⟩

-- The conjugate depends only on the circuit endpoint, so its prepared
-- equality kernels are reusable at all four opening coordinates.
structure CarryRow where
  point : List FE2
  digit : Pages
  page : Pages
  msg : Array GatherFactor
  first : Pages
  rest : Pages
  sig : Pages
  pad : Pages

def carryRow (r : List FE2) : CarryRow :=
  let t := r.take 7
  let u := (eqTable t).read
  let v := (eqTable (r.drop 7)).read
  ⟨r,u,v,prepareGather 16 v,(eqTable (t.take 4)).read,(eqTable (t.drop 4)).read,
    (eqTable (t.drop 3)).read,(padWords (fun i => m2B (u i) (v (i/128)))).read⟩

-- Adjacent windows share the same equality weights. Contract the high
-- bits first, keeping the overlapping sums for all 17 offsets.
private def slide (f : Pages) (n s : Nat) : List FE2 → Array FE2
  | [] => Array.ofFn fun i : Fin n => f i
  | r :: rs =>
    let t := slide f (n+s) (s*2) rs
    Array.ofFn fun i : Fin n =>
      let a := t.getD i.val 0
      a + m2B r (a + t.getD (i.val+s) 0)

private theorem pairs_sum (f : Nat → FE2) (n : Nat) :
    ∑ i ∈ range (n*2), f i = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ, Nat.mul_comm n 2, add_assoc]

private theorem slide_eq (f : Pages) (rs : List FE2) (n s i : Nat) (hi : i < n) :
    (slide f n s rs).getD i 0 =
      ∑ j ∈ range (2^rs.length), f (i+s*j) * Lvm.E2V.eqAtF rs j := by
  induction rs generalizing n s i with
  | nil =>
    simp [slide,Array.getD_eq_getD_getElem?,hi,Lvm.E2V.eqAtF]
  | cons r rs ih =>
    rw [slide,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some]
    dsimp only
    rw [ih _ _ _ (by omega),ih _ _ _ (by omega),m2B_mul,List.length_cons,pow_succ,pairs_sum,
      ← sum_add_distrib,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Lvm.E2V.eqAtF,Lvm.E2V.eqAtF,show 2*j%2 = 0 by omega,show (2*j+1)%2 = 1 by omega,
      show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega,
      show i+s*(2*j+1) = i+s+s*2*j by ring,← Nat.mul_assoc]
    simp only [zero_ne_one,↓reduceIte]
    ring

private def slideWindow (n stride : Nat) (u : Pages) (p : Array FE2) (rs : List FE2) :=
  let f := fun i => m2B (u (i%n)) (p.getD (stride*(i%n)+(16/n-i/n)) 0)
  let t := slide f 17 1 rs
  Array.ofFn fun l : Fin 17 => t.getD (16-l.val) 0

private theorem slideWindow_eq (n stride : Nat) (u : Pages) (p : Array FE2)
    (rs : List FE2) (h : 2^rs.length = n) :
    slideWindow n stride u p rs = Carry.windows n stride u (eqTable rs).read p := by
  unfold slideWindow Carry.windows
  dsimp only
  refine congrArg Array.ofFn (funext fun l => ?_)
  rw [slide_eq _ _ _ _ _ (by omega),h,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  simp only [eqTable_eq,cacheEq_eq,eqAtFB_eq,Nat.one_mul,Nat.zero_add]

private def preparedWindow (n stride : Nat) (u : Pages) (p : Array FE2)
    (d : Array GatherFactor) : Array FE2 :=
  let w := prepareGather (16+n) fun i =>
    m2B (u (i%n)) (p.getD (stride*(i%n)+(16/n-i/n)) 0)
  Array.ofFn fun l : Fin 17 => dotGFArr w d (16-l.val) 0 n

private def messageAt (a : CarryPlan) (b : CarryRow) (ctx : DotContext) : Built Pages :=
  let r := b.point.take 7
  let full := fun l => messageRuns (eqAtFB r) b.page ctx (streamBase+l)
  if 4 ≤ r.length ∧ 4 ≤ a.low.length then
    let p := Array.ofFn fun q : Fin 18 => dotGFArr b.msg a.data.stream 0 (16*q.val) 16
    if a.low.length = 7 then
      let t := slideWindow 8 2 b.rest p (a.low.drop 4)
      let h := slideWindow 16 1 b.first t (a.low.take 4)
      ⟨fun l => if l < 17 then h.getD l 0 else full l⟩
    else
      let t := preparedWindow 8 2 b.rest p a.page
      let h := preparedWindow 16 1 b.first t a.digit
      ⟨fun l => if l < 17 then h.getD l 0 else full l⟩
  else ⟨full⟩

private theorem refetch (x : Array FE2) (h : x.size = 17) :
    (Array.ofFn fun i : Fin 17 => x.getD i.val 0) = x := by
  ext i hi hj
  · simp [h]
  · simp [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hj]

private theorem messageAt_eq (d : Carry.Shared) (r lo : List FE2) (ctx : DotContext) :
    messageAt (carryPlan d lo) (carryRow r) ctx =
      Carry.fastMessage (r.take 7) lo (eqTable (r.drop 7)).read ctx d := by
  have inner (u v : Pages) (p : Array FE2) : Carry.inner u v p = Carry.windows 8 2 u v p :=
    refetch _ (by simp [Carry.windows])
  by_cases hl : lo.length = 7
  · simp only [messageAt,Carry.fastMessage,carryRow,carryPlan,inner,
      Carry.messageDots,↓reduceIte,hl,slideWindow_eq 8 2 _ _ (lo.drop 4) (by simp [hl]),
      slideWindow_eq 16 1 _ _ (lo.take 4) (by simp [hl])]
  · simp only [messageAt,Carry.fastMessage,carryRow,carryPlan,inner,preparedWindow,
      Carry.windows,Carry.messageDots,↓reduceIte,hl]

private def sigAt (a : CarryPlan) (b : CarryRow) (low : Pages) :=
  let common := digitPair 3 (b.point.take 7) a.low
  let z := m2B common (sumRangeFE2 9 fun i => m2B (b.sig (0+i)) (a.sig (7+i)))
  let y := m2B common (sumRangeFE2 7 fun i => m2B (b.sig (9+i)) (a.sig (0+i)))
  let x := z - sumRangeFE2 4 (fun i => m2B (b.digit i) (low (56+i)))
  let t := z - sumRangeFE2 3 (fun i => m2B (b.digit (69+i)) (low (125+i)))
  Array.ofFn fun q : Fin 4 =>
    if q.val = 0 then m2B (b.page 16) x else
      m2B (b.page (15+q.val)) y + m2B (b.page (16+q.val)) (if q.val = 3 then t else z)

def fastCarry (a : CarryPlan) (b : CarryRow) (ctx : DotContext) (digits : Array GatherFactor) : Input :=
  if (b.point.take 7).length = 7 then
    let w := fun i => m2B (b.digit i) (b.page (i/128))
    let c := m2B (b.digit 0) (ctx.low 127)
    let d := (Carry.pair 7 (b.point.take 7) a.low).2
    ⟨w 0,b.page,b.pad,sigAt a b ctx.low,(messageAt a b ctx).read,
      Strides.weights b.page c d,c,d,m2B (w 2048) (ctx.low 127),
      sumRangeFE2 3 (fun i => m2B (w (2049+i)) (ctx.low i)),
      Carry.suffix b.digit b.page ctx.low⟩
  else input b.point a.low ctx digits

theorem fastCarry_eq (d : Carry.Shared) (r lo : List FE2) (ctx : DotContext) (digits : Array GatherFactor) :
    fastCarry (carryPlan d lo) (carryRow r) ctx digits = Carry.build d r lo ctx digits := by
  unfold fastCarry
  rw [messageAt_eq]
  rfl

def carryRows (t : Tables.Ready) : Built (Fin 32 → CarryRow) :=
  let cache := Array.ofFn fun k : Fin 32 =>
    carryRow (t.rows[k.val]'(by rw [t.size]; exact k.isLt)).2.bottom.point
  ⟨fun k => cache[k.val]'(by rw [show cache.size = 32 from Array.size_ofFn ..]; exact k.isLt)⟩

theorem carryRows_eq (t : Tables.Ready) (k : Fin 32) :
    (carryRows t).read k = carryRow (t.rows[k.val]'(by rw [t.size]; exact k.isLt)).2.bottom.point := by
  simp only [carryRows,Array.getElem_ofFn]

end Packed674.Columns14
