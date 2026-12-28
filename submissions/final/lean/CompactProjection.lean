import CompactVerifier

namespace Packed674.Compact
open RecursionFast Lvm6.Subfield32.Fast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (x : Hdr) (sp : KClaimF × KClaimF) (o : Unified.Terminal.Wire.FastResult)
  (μ : FE2) (a : Halving.State FE2)

theorem weighted_fuses (lo : List FE2) (low : Pages) :
    Fuses (fun p => weighted sp o μ a ⟨low,p⟩ lo) := by
  intro rows
  simp only [weighted,Array.getElem_ofFn,sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Fuses.scalar o lo low rows)
  rw [sum_comm (s := range 64)]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum]
  exact congrArg (_ * ·) (Fuses.part (bank sp) sp o μ k lo low rows)

theorem weighted_eq (lo hi : List FE2) (vs : Array FE2)
    (hb : sp.1.point.length = 15) (ht : sp.2.point.length = 15)
    (hl : lo.length = 8) (hh : hi.length = 6) :
    weighted sp o μ a ⟨eqAtFB lo.tail,pageDot hi vs⟩ lo =
      dot7 (Grid.Compact.combineF sp o μ x a).f lo hi vs.toList := by
  rw [← dotContext_eq,← dotRunsContext_eq]
  have hp : prepPages (dotRunsContext lo.tail hi vs) = prepared lo.tail hi vs := rfl
  simp only [weighted,Array.getElem_ofFn,hp,partPages_eq _ _ _ _ _ _ _ _ hb ht,
    partPrepared_eq _ _ _ _ _ lo hi vs hl,partBank_eq]
  simp only [dotRunsContext_eq,partCache_eq,
    scalarCache_eq x o lo hi vs hl,projectDot_eq,scalarOpt_eq,
    Grid.Compact.combineF,dot7_add]
  refine congrArg (· + _) ?_
  simp only [partDot_eq sp o μ [] _ lo hi vs hl hh,bundleOpt_eq,bundleF,
    Grid.Compact.weightF,dot7,sumR_eq_sum',sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem evaluate_eq (lo hi : List FE2) (vs : Array FE2)
    (hb : sp.1.point.length = 15) (ht : sp.2.point.length = 15)
    (hl : lo.length = 8) :
    evaluate sp o μ a lo hi vs.toList vs =
      dot7 (Remap.weight SparsePages.dst (Grid.Compact.combineF sp o μ x a).f) lo hi vs.toList := by
  let rows := fun q => pageDot (bitsF q 6) (Remap.sparseRow SparsePages.dst hi vs q)
  have hp : Remap.sparsePage SparsePages.dst hi vs = fun j => ∑ q ∈ range 64, rows q j :=
    funext (Remap.sparsePage_eq SparsePages.dst hi vs)
  rw [Remap.sparse_projection _ _ _ _ _ hl]
  simp only [evaluate,dotRunsContext_eq,dotContext_eq]
  change weighted sp o μ a ⟨eqAtFB lo.tail,Remap.sparsePage SparsePages.dst hi vs⟩ lo = _
  rw [hp]
  exact (weighted_fuses sp o μ a lo (eqAtFB lo.tail) rows).trans
    (sum_congr rfl fun q _ => weighted_eq x sp o μ a lo _ _ hb ht hl (bitsF_length q 6))

private theorem bind_assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr
  unfold VF.bind
  cases m π tr <;> rfl

def Result.claim (x : Hdr) (r : Result) : FClaim :=
  Grid.Compact.combineF r.sp r.wire r.μ x r.state

theorem capture_eq (ev : FE2 → List FE2 → FE2) :
    VF.bind (capture ev x) (fun r => VF.pure (r.claim x)) =
      Grid.Compact.fast ev phiFastPure4 phiFastLeaf4 x := by
  simp only [capture,Grid.Compact.fast,Grid.Compact.finishF,Grid.Compact.incomingF,
    fSpongeBodyBB_eq,TwinRuns.paired_eq,
    fAccProgBothPair_eq phiFastPure4 phiFastLeaf4 phiFastInner4Pair phiFastInner4Pair_eq,
    bind_assoc,Result.claim,adjustedOpt,adjusted,Placement.paddingOpt_eq]
  rfl

open Tables in
theorem launch_eq (cols : LaneColumns) (hc : laneView cols = bank sp) :
    (launch o (cachedBuild sp o μ a.weights cols)).read = evaluate sp o μ a := by
  funext lo hi _ vs
  have hl : (compact (sparseContext lo.tail hi vs)).ctx.low = eqAtFB lo.tail := by
    rw [sparseContext_eq]; rfl
  simp only [launch,cachedBuild_eq,build,Ready.run,Tables.scalar_eq _ _ _ hl,Array.getElem_ofFn,context_eq,
    eqTable_eq,cacheEq_eq,part_eq _ _ _ _ _ _ _ _ (Periodic.supports lo.tail hi vs) hl,
    hc,evaluate,weighted]
  rfl

theorem Result.agrees (r : Result) (lo hi : List FE2) (vs : Array FE2)
    (hl : lo.length = 8) (_hh : hi.length = 6) :
    r.dot x lo hi vs.toList vs = dot7 (physical (r.claim x)).f lo hi vs.toList := by
  rw [Result.dot]
  split
  next h =>
    rw [launch_eq r.sp r.wire r.μ r.state _ (lookupBank_eq r.sp)]
    exact evaluate_eq x r.sp r.wire r.μ r.state lo hi vs h.1 h.2 hl
  · exact projectDot_eq _ _ _ _

theorem Result.outputs_eq (r : Result) : r.outputs x = ((r.claim x).v,r.dot x) := by
  simp only [outputs,claim,Grid.Compact.combineF,scalarOpt_eq]

end Packed674.Compact
