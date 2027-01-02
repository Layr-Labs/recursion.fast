import LinkSpec76
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Packed674.Halving Packed674.Compact.Batch
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
namespace LinkFold
variable (z : Idx → E2) (f : ByteArray) (c : Digest) (r : Result)
def finishProgram : VerifierProgram (E2 × E2 × State E2) :=
  e2Sample 4 >>= fun rho =>
  Sponge.batched r.core.sp.1 r.core.sp.2 r.core.wire.wEval.toE2 >>= fun a =>
  pure (rho,a)
def holds (e : E2 × E2 × State E2) :=
  Sponge.close (Sponge.sliceAt z r.core.sp.1 r.core.sp.2 r.core.wire.ry e.2.1)
    (Columns14.Internal.batch (residual z f c r) e.1) e.2.2
def finishSpec (len : r.core.wire.ry.length = 21) :
    Spec (finishProgram r) (fun _ => ¬ ready z f c r) (fun e _ => ¬ holds z f c r e)
      Params17BS.εIB_enn 0 0 := by
  unfold finishProgram
  refine (mixSpec z f c r len).bind' fun rho => ?_
  refine ((Sponge.batchedSpec z r.core.sp.1 r.core.sp.2 r.core.wire.ry r.core.wire.wEval.toE2
    (Columns14.Internal.batch (residual z f c r) rho) len).mono ?_ (fun _ _ h => h)
    le_rfl le_rfl le_rfl).bind' fun a => ?_
  · intro _ h t
    exact h ⟨t.2.2,t.1,t.2.1⟩
  · exact Spec.ret (εmax := Params17BS.εIB_enn) (T := 0)
      (Post := fun e _ => ¬ holds z f c r e) (rho,a)
def result := (r.rho.toE2,r.core.μ.toE2,decode r.core.state)
theorem final_check (h : (target c f r).toE2 = Public.decoded z r) :
    holds z f c r (result r) := by
  have eq := settle_shift z f c r h
  rw [shift_batch] at eq
  exact eq
theorem accepted_close (T : Tup E2 4) (v : ByteArray) (lambda : E2)
    (sizes : shape r)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (Public.allTerms r)) (target c f r).toE2 v)
    (h : firstBatch (target c f r).toE2 v lambda =
      frontWeight (Bridge.placed (Public.allTerms r)) lambda T) :
    holds (Packed674.Machine.stackPacked T) f c r (result r) :=
  final_check _ f c r (Public.settle T r _ v lambda sizes safe h)
end LinkFold
end
end Trial.Entry.Capture
