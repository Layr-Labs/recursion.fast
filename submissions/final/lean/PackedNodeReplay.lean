import PackedBundle0353

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Subfield32.Fast Lvm6.PhB Lvm6.Tower32
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

private theorem assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

private theorem guard_bind {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

private theorem pure_bind {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

-- Project the retained stack claim out of the optimized pair evaluator.
theorem frontWitness_fast (x : Hdr) :
    VF.bind (frontWitness x) (fun p => VF.pure p.1) = frontFast x := by
  have ht :
      fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4 ksConstPiecesLeaf4
          phiFastInner4Pair phiFastInner4PairG x =
      fTypedProgB (iBdep x).Ti0 (iBdep x).Ti1 phiFastPure4 phiFastLeaf4
        (iBdep x).pwA (iBdep x).pwB ((iBdep x).acc.1.map FE2.ofE2,FE2.ofE2 (iBdep x).acc.2) := by
    rw [← fTypedProgBB_eq]
    exact fTypedProgBBDHdr_eq tiPure4 tiLeaf4Copy1 phiFastPure4 phiFastLeaf4
      phiFastInner4Pair phiFastInner4PairG phiFastInner4Pair_eq
      (fun γ rxy => by rw [phiFastInner4PairG_eq, phiFastPure4G_eq, phiFastLeaf4G_eq]; rfl) x
  unfold frontWitness frontFast
  dsimp only
  rw [← fSpongeBodyBB_eq]
  unfold fSpongeBodyBB fFrobEndB fRingPhaseB
  simp only [ht,assoc,guard_bind,pure_bind]
  exact VBMulti.fSpCaller6MultiBF_bind 12 _ _ fun _ => rfl

theorem frontWitness_replay {x : Hdr} {raw : ByteArray} {tr : List NV}
    {cl : FClaim} {dot : Dot7} (flag : Lvm6.V.flagB = true)
    (ok : frontWitness x raw tr = some ((cl,dot),[])) :
    replayP (frontProgram x) (tr.map (NV.val raw)) = some (cl.dec,[]) := by
  have fast : frontFast x raw tr = some (cl,[]) := by
    rw [← frontWitness_fast]
    unfold VF.bind
    rw [ok]
    rfl
  have rel := tw_front x flag raw tr
  rw [fast] at rel
  generalize replayP (frontProgram x) (tr.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some e => exact congrArg some (Prod.ext e.1.symm e.2)

end Packed674.BEEP
