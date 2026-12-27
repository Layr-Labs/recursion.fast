import SharedMatrixTwin


namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk

open Lvm6.Ring Lvm6.PhB Lvm6.Subfield32.Fast
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open LeanVM.Protocol.Whir

def gridFast (x : Hdr) : VF FClaim :=
  VF.bind (VBMulti.Shared.verify (localCache.direct productBank)) fun r =>
  let o : Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fAccProgBoth phiFastPure4 phiFastLeaf4
    (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (endF r.sp o) fun fb =>
  fRingPhaseB P17B fb [scalarF x o]

theorem gridTwin (x : Hdr) (flag : Lvm6.V.flagB = true) (checked : liveOk = true) :
    TwinF FClaim.dec (gridFront liveLay x) (gridFast x) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  unfold gridFront gridFast
  refine tw_bind (joinedTwin checked) fun r => ?_
  let o : Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  have ho : o.decode = (endDecode r).wire := by
    simp only [o,Wire.FastResult.decode,EndOut.wire,endDecode,toE2_one']
  have h := tw_accProgBoth hi.phi0 hi.phi1 (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)
  dsimp only at h
  rw [map_toE2_ofE2, FE2.toE2_ofE2, Prod.mk.eta] at h
  refine tw_bind h fun _ => ?_
  rw [← ho]
  refine tw_bind (end_twin r.sp o) fun fb => ?_
  have e := tw_ringPhaseB P17B fb [scalarF x o]
  rwa [List.map_singleton, scalarF_dec] at e

private theorem assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

private theorem guard_bind {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

private theorem pure_bind {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

theorem captured (x : Hdr) :
    VF.bind (sharedCapture x) (fun a => VF.pure (a.claim x)) = gridFast x := by
  simp only [sharedCapture,gridFast,TwinRuns.paired_eq,
    fAccProgBothPair_eq phiFastPure4 phiFastLeaf4 phiFastInner4Pair phiFastInner4Pair_eq,
    endF,fRingPhaseB,assoc,guard_bind,pure_bind,Captured.claim,bundleOpt_eq,scalarOpt_eq]

def retained (x : Hdr) : VF (FClaim × Dot7) :=
  VF.guard liveOk <| VF.bind (sharedCapture x) fun a =>
    VF.pure (Grid.physical (a.claim x), a.sparseDot x)

theorem retained_grid {x : Hdr} {raw : ByteArray} {tr : List NV} {cl : FClaim} {dot : Dot7}
    (checked : liveOk = true) (ok : retained x raw tr = some ((cl,dot),[])) :
    ∃ c : FClaim, cl = Grid.physical c ∧ gridFast x raw tr = some (c,[]) := by
  unfold retained VF.guard at ok
  rw [ite_eq_left checked] at ok
  unfold VF.bind at ok
  cases e : sharedCapture x raw tr with
  | none => rw [e] at ok; cases ok
  | some z =>
    rw [e] at ok
    simp only [Option.bind_some,VF.pure,Option.some.injEq,Prod.mk.injEq] at ok
    refine ⟨z.1.claim x,ok.1.1.symm,?_⟩
    rw [← captured,VF.bind,e]
    exact congrArg (fun r => some (z.1.claim x,r)) ok.2

end Packed674.Shared

