import LinkSpec76
namespace Trial.Entry.Capture
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.FS Lvm.Replay
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.Tower32
open Packed674 Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Packed674.Columns14.Internal Packed674.Shared
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Packed674.Halving Lvm6.Ty Lvm.Typed Lvm.Loop
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
def startValue (p : HiddenEnd) (mu : E2) :=
  p.sp.1.value + (Sponge.parentPad p.sp.1 + Sponge.tracePad p.sp.1) +
    mu * p.sp.2.value + mu*mu*p.bits
def front (es : List EntT) : VerifierProgram PrivateGrid.EndClaim :=
  hiddenJoined es >>= fun p =>
  e2Sample 4 >>= fun rho =>
  e2Sample 2 >>= fun mu =>
  Packed674.Compact.Batch.program 5 (initial (startValue p mu)) >>= fun a =>
  pure ⟨p,rho,mu,a⟩
def captured (_ : ByteArray) (result : Result) (e : PrivateGrid.EndClaim) : Prop :=
  ∃ (r : Output) (rho mu : FE2) (a : Halving.State FE2),
    result = ⟨PrivateGrid.pack r mu a,r.link,rho⟩ ∧
    e = ⟨decodeEnd r,rho.toE2,mu.toE2,Packed674.Compact.Batch.decode a⟩
theorem twin {es : List EntT} {m : MatrixEval} (ok : Grid.Compact.CoefficientOk es m) :
    Twin captured (front es) (shared m) := by
  unfold front shared
  rw [fastBatch_eq]
  refine tw_bindG (joined_eq (es := es) (fn := m) ok) fun r => ?_
  refine tw_bindG (tw_e2Sample 4) fun rho => ?_
  refine tw_bindG (tw_e2Sample 2) fun mu => ?_
  let c := r.sp.1.value + padding r.sp.1 + mu*r.sp.2.value + (mu*mu)*r.wEval
  have eq : c.toE2 = startValue (decodeEnd r) mu.toE2 := by
    simp only [c,startValue,decodeEnd,toE2_add',toE2_mul',Sponge.padding_eq,KClaimF.dec]
  rw [← eq]
  refine tw_bindG (Packed674.Compact.Batch.verify_twin c) fun a => ?_
  exact twin_ret captured (b := fun _ => (⟨PrivateGrid.pack r mu a,r.link,rho⟩ : Result))
    fun _ => ⟨r,rho,mu,a,rfl,rfl⟩
theorem dynamic_twin (t : DynamicMatrix.Template) (a b : Array Nat) :
    Twin captured (front (DynamicMatrix.entries76 t a b)) (shared (DynamicMatrix.evaluate t a b)) :=
  twin (DynamicMatrix.evaluate_ok t a b)
end
end Trial.Entry.Capture
