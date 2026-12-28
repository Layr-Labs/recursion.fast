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
  simp only [messageAt,Carry.fastMessage,carryRow,carryPlan,inner,preparedWindow,Carry.windows,
    Carry.messageDots]
  rfl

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
