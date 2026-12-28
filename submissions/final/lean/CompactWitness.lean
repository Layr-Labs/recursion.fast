import CompactEval
namespace Packed674.Compact
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Result.mle (x : Hdr) (r : Result) : Ring.Claim.Mle 21 (r.claim x).dec := by
  rw [claim,Grid.Compact.combine_decode]
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  apply IsMA.add
  · apply Grid.ma_sum
    intro k
    apply IsMA.smul
    exact ((Placement.physical_ma false _ k).add ((Placement.physical_ma true _ k).smul _)).add
      ((Placement.plane_ma (2^21) _ k).smul _)
  · exact Grid.from_mle ((multiaffine_iff_mle 21 _).mp (Grid.scalar_ma x r.wire.decode))

def retained (x : Hdr) : VF (FClaim × Dot7) :=
  VF.guard liveOk <| VF.bind (capture eval x) fun a =>
    VF.pure (physical (a.claim x), a.dot x)

theorem retained_original {x : Hdr} {raw : ByteArray} {tr : List NV} {cl : FClaim} {dot : Dot7}
    (checked : liveOk = true) (ok : retained x raw tr = some ((cl,dot),[])) :
    ∃ c : FClaim, cl = physical c ∧
      Grid.Compact.fast eval phiFastPure4 phiFastLeaf4 x raw tr = some (c,[]) := by
  unfold retained VF.guard at ok
  rw [ite_eq_left checked] at ok
  unfold VF.bind at ok
  cases e : capture eval x raw tr with
  | none => rw [e] at ok; cases ok
  | some z =>
    rw [e] at ok
    simp only [Option.bind_some,VF.pure,Option.some.injEq,Prod.mk.injEq] at ok
    refine ⟨z.1.claim x,ok.1.1.symm,?_⟩
    rw [← capture_eq,VF.bind,e]
    exact congrArg (fun r => some (z.1.claim x,r)) ok.2
end Packed674.Compact
