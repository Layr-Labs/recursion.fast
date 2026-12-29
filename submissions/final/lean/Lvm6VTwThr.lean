import Lvm6VTwO2
import Lvm6WhirSR
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def e2SampleT (T:ℕ):VerifierProgram E2 :=
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenge >>= fun c ↦
    VerifierProgram.require (powOKT T c) >>= fun _ ↦ pure (e2OfE c)
theorem grp6T_eq (T k:ℕ) :
    grp6T T k=e2SampleT T >>= fun c ↦ drawsE2 k >>= fun cs ↦ pure (c :: cs):=by
  show VerifierProgram.read _=VerifierProgram.read _
  congr 1; funext x
  show VerifierProgram.sample _=VerifierProgram.sample _
  congr 1; funext c
  show _=((if powOKT T c then VerifierProgram.ret () else VerifierProgram.fail).bind
      fun _ ↦ VerifierProgram.ret (e2OfE c)).bind fun c' ↦
        (drawsE2 k).bind fun cs ↦ VerifierProgram.ret (c' :: cs)
  by_cases hp:powOKT T c
  · simp only [hp,↓reduceIte]
    exact drawN_eq (fun cs ↦ VerifierProgram.ret (e2OfE c :: cs)) k
  · simp only [hp,↓reduceIte]
    rfl
def fE2SampleT (T:ℕ):VF FE2 :=
  VF.bind fRead fun _ => VF.bind fSample fun a => VF.guard (powOK6T T a) (VF.pure (fe2OfAns a))
theorem tw_e2SampleT (T:ℕ):TwinF FE2.toE2 (e2SampleT T) (fE2SampleT T) :=
  tw_skipRead (tw_sample fun a =>
    tw_guard _ _ (powOK6T_iff T a).symm (tw_pure (e2OfE_chal a).symm))
def fGrpT (T k:ℕ):VF (List FE2) :=
  VF.bind (fE2SampleT T) fun c => VF.bind (fDraws k) fun cs => VF.pure (c :: cs)
theorem tw_grpT (T k:ℕ):TwinF (List.map FE2.toE2) (Whir.chalE2T.grpT T k) (fGrpT T k):=by
  show TwinF _ (grp6T T k) _
  rw [grp6T_eq]
  exact tw_bind (f:=fun c => drawsE2 k >>= fun cs => pure (c :: cs)) (tw_e2SampleT T) fun _ =>
    tw_bind (tw_draws k) fun _ => tw_pure rfl
def fRoundT (T:ℕ):VF RndF :=
  VF.bind fReadF fun u₀ => VF.bind fReadF fun w => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₁ =>
    VF.bind (fGrpT T 1) fun v => VF.pure ⟨u₀,w,c₀,c₁,v.getD 0 0,v.getD 1 0⟩
theorem tw_roundT (T:ℕ):TwinF RndF.dec (Whir.roundPT Whir.chalE2T T) (fRoundT T):=by
  unfold Whir.roundPT fRoundT
  exact tw_bind tw_readF fun _ => tw_bind tw_readF fun _ => tw_bind tw_readF fun _ =>
    tw_bind tw_readF fun _ => tw_bind (tw_grpT T 1) fun _ => tw_pure (by simp only [RndF.dec,toE2_getD])
def fRoundsT (T:ℕ):ℕ→VF (List RndF)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fRoundT T) fun r => VF.bind (fRoundsT T n) fun rs => VF.pure (r :: rs)
theorem tw_roundsT (T:ℕ) : ∀ n,TwinF (List.map RndF.dec) (Whir.roundsPT Whir.chalE2T T n) (fRoundsT T n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f:=fun r => Whir.roundsPT Whir.chalE2T T n >>= fun rs => pure (r :: rs)) (tw_roundT T)
      fun _ => tw_bind (tw_roundsT T n) fun _ => tw_pure rfl
def powHeadT (T:ℕ):List Digest→Bool
  | a :: _ => powOK6T T a
  | [] => decide (powOKT T 0)
theorem powHeadT_iff (T:ℕ) (as:List Digest) :
    powOKT T ((as.map chalOf).headD 0)↔powHeadT T as=true:=by
  cases as with
  | nil => simp [powHeadT]
  | cons a as => exact (powOK6T_iff T a).symm
end Lvm6.V
