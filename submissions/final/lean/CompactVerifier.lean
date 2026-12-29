import SparsePack023
import CompactFrontFast

namespace Packed674.Compact
open RecursionFast Lvm Lvm.T Lvm.E2V Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open LeanVM.Parameters Finset
set_option autoImplicit false

def weighted (sp : KClaimF × KClaimF) (o : Unified.Terminal.Wire.FastResult)
    (μ : FE2) (a : Halving.State FE2) : DotContext → List FE2 → FE2 :=
  let cols := bank sp
  let parts := Array.ofFn fun k : Fin 32 => (a.weights k, partPages cols sp o μ k)
  fun ctx lo =>
    let prepared := prepPages ctx
    (∑ k : Fin 32, let p := parts[k.val]'(by simp [parts])
                   p.1 * p.2 prepared lo) + scalarCache o ctx lo

def evaluate (sp : KClaimF × KClaimF) (o : Unified.Terminal.Wire.FastResult)
    (μ : FE2) (a : Halving.State FE2) : Dot7 :=
  let eval := weighted sp o μ a
  fun lo hi _ vs =>
    let base := dotRunsContext lo.tail hi vs
    eval ⟨base.low,fun j => base.page (SparsePages.move SparsePages.dst 32 (j%8192))⟩ lo

structure Result where
  sp : KClaimF × KClaimF
  wire : Unified.Terminal.Wire.FastResult
  μ : FE2
  state : Halving.State FE2

def capture (ev : FE2 → List FE2 → FE2) (x : Hdr) : VF Result :=
  VF.bind fSpongeBodyBB fun sp =>
  VF.bind (Grid.Compact.wireF ev) fun o =>
  VF.bind (fAccProgBothPair TwinRuns.paired
    (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (fE2Sample 2) fun μ =>
  let c := adjustedOpt false sp.1 + μ * adjustedOpt true sp.2 + (μ*μ)*o.wEval
  VF.bind (Batch.verify c) fun a =>
  VF.pure ⟨sp,o,μ,a⟩

def Result.dot (x : Hdr) (r : Result) : Dot7 :=
  if r.sp.1.point.length = 15 ∧ r.sp.2.point.length = 15 then
    let cols := lookupBank (materializeBank r.sp)
    (Tables.launch r.wire (Tables.cachedBuild r.sp r.wire r.μ r.state.weights cols)).read
  else
    let f := (Grid.Compact.combineF r.sp r.wire r.μ x r.state).f
    fun lo hi _ vs => projectDot (reindex f) lo hi vs

def Result.outputs (x : Hdr) (r : Result) : FE2 × Dot7 :=
  (r.state.target + (scalarOpt x r.wire).v,r.dot x)

def observe (ev : FE2 → List FE2 → FE2) (x : Hdr) : VF (FE2 × Dot7) :=
  VF.bind (capture ev x) fun r => VF.pure (r.outputs x)

end Packed674.Compact
