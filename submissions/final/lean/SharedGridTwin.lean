-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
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
  VF.bind (VBMulti.Shared.verify Packed674.Compact.eval) fun r =>
  let o : Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fAccProgBoth phiFastPure4 phiFastLeaf4
    (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)) fun _ =>
  Grid.Compact.finishF r.sp o x

theorem gridTwin (x : Hdr) (flag : Lvm6.V.flagB = true) (checked : liveOk = true) :
    TwinF FClaim.dec (gridFront Packed674.Compact.columns liveLay x) (gridFast x) := by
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
  exact Grid.Compact.finish_twin r.sp o x

private theorem bind_assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr
  unfold VF.bind
  cases m π tr <;> rfl

theorem captured (x : Hdr) :
    VF.bind (Packed674.Columns14.SharedLayout.capture x)
      (fun r => VF.pure (r.claim x)) = gridFast x := by
  simp only [Packed674.Columns14.SharedLayout.capture, gridFast, Grid.Compact.finishF,
    Grid.Compact.incomingF, TwinRuns.paired_eq,
    fAccProgBothPair_eq phiFastPure4 phiFastLeaf4 phiFastInner4Pair phiFastInner4Pair_eq,
    bind_assoc, Packed674.Compact.Result.claim,adjustedOpt,adjusted,Placement.paddingOpt_eq]
  rfl

theorem capture_twin (x : Hdr) (flag : Lvm6.V.flagB = true) (checked : liveOk = true) :
    TwinF FClaim.dec (gridFront Packed674.Compact.columns liveLay x)
      (VF.bind (Packed674.Columns14.SharedLayout.capture x) (fun r => VF.pure (r.claim x))) := by
  rw [captured]
  exact gridTwin x flag checked

end Packed674.Shared
