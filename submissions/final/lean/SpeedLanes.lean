import ColumnProjection

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

-- The repeated final page is the last limb of the fifth tile. Incorporate
-- its coefficient once per endpoint instead of multiplying at every lane.
private def mergedGather (top : Pages) (tiles : Array GatherFactor)
    (r lo : List FE2) (ctx : DotContext) : Built Pages :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (eqTable (p.take 2)).read
    let v := (eqTable (p.drop 2)).read
    let common := m2B (lowPair id 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let rep := sumRangeFE2 9 (fun j => m2B (u (j%4)) (v (5+j/4)))
    let last := m2B (m2B rep (ctx.low 127)) (top 3)
    let weights := prepareGather 5 (fun j =>
      let w := m2B common (v j)
      if j = 4 then w + last else w)
    ⟨fun l => if l < 150 then dotGFArr weights tiles 0 (5*l) 5 else stateRuns r lo ctx l⟩
  else gather14 r lo ctx (prepareGather 3000 ctx.page)

private theorem repeated_split (r : List FE2) (hp : 2 ≤ (r.drop 7).length) :
    sumRangeFE2 9 (fun j => m2B ((eqTable ((r.drop 7).take 2)).read (j%4))
      ((eqTable ((r.drop 7).drop 2)).read (5+j/4))) = repeated r := by
  simp only [repeated,eqTable_eq,cacheEq_eq,sumRangeFE2_eq,m2B_mul,eqAtFB_eq]
  refine sum_congr rfl fun j _ => ?_
  have ht : ((r.drop 7).take 2).length = 2 := by rw [List.length_take,Nat.min_eq_left hp]
  conv_rhs => rw [← List.take_append_drop 2 (r.drop 7),eqAtF_append,eqAtF_mod ((r.drop 7).take 2),ht]
  rw [show (20+j)%2^2 = j%4 by omega,show (20+j)/2^2 = 5+j/4 by omega]

private theorem last_sum (w f : Pages) (a b : FE2) :
    (∑ j ∈ range 5, (if j = 4 then w j + a*b else w j) * f j) =
      (∑ j ∈ range 5, w j * f j) + a * (b * f 4) := by
  rw [show 5 = 4+1 from rfl,sum_range_succ _ 4,sum_range_succ _ 4,ite_eq_left rfl,
    add_mul,mul_assoc a b,add_assoc (∑ j ∈ range 4, w j * f j)]
  refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
  rw [ite_eq_right (mem_range.mp hj).ne]

private theorem merged_eq (top tile : Pages) (r lo : List FE2) (ctx : DotContext)
    (h : ∀ l < 150, ctx.page (20*l+19) = top 3 * tile (5*l+4)) :
    mergedGather top (prepareGather 750 tile) r lo ctx =
      factoredGather top (prepareGather 750 tile) r lo ctx := by
  unfold mergedGather factoredGather
  dsimp only
  split
  · rename_i hp
    rw [repeated_split r hp]
    congr 1
    funext l
    split
    · rename_i hl
      rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega),
        gather_sum _ _ _ _ _ _ _ (by decide) (by omega),h l hl]
      simp only [Nat.zero_add,m2B_mul]
      exact last_sum _ (fun j => tile (5*l+j)) _ (top 3)
    · rfl
  · rfl

def fastFactorWith (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) : FE2 :=
  let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
  let tile := tileWeight ls vals
  if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
    let tiles := prepareGather 750 tile
    runTables r t lo ctx fun u v =>
      ((mergedGather top tiles u lo.tail ctx).read, (mergedGather top tiles v lo.tail ctx).read)
  else factorWith r t lo ls top vals p

theorem fastFactorWith_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) :
    fastFactorWith r t lo ls top vals p = factorWith r t lo ls top vals p := by
  unfold fastFactorWith
  dsimp only
  split
  · rename_i h
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq,m2B_mul] at h
    unfold factorWith
    let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
    have e (u : List FE2) := merged_eq top (tileWeight ls vals) u lo.tail ctx h
    simp only [e,ctx]
  · rfl

end Packed674.Columns14
