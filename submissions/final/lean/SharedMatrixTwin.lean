-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedGateTwin

namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk

def matrixDecode (m : VBMulti.Shared.Mid) : MatrixOut :=
  ⟨m.layer.dec,m.ry.map FE2.toE2,m.full.toE2⟩

theorem matrixRem (h : liveOk = true) (g v b full : FE2) (rx a y : List FE2) :
    let p := changePoint (a.map FE2.toE2) (y.map FE2.toE2)
    let u := VBMulti.Shared.shift a y
    v.toE2 + b.toE2 * (p.1 * Lvm6.PhB.wireMES (Packed674.Compact.Matrix.substitute Packed674.Compact.columns (Lvm6.Ty.entsE program liveLay)) Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) p.2 *
      full.toE2) = (v + b * u.1 * Packed674.Compact.eval g (rx ++ u.2) * full).toE2 := by
  dsimp only
  rw [← shift_decode]
  simp only [toE2_add',toE2_mul',matrix_decode h,mul_assoc]

theorem matrixTwin (h : liveOk = true) (t : VBMulti.Shared.Top) (g : FE2) :
    TwinF matrixDecode (matrixStage Packed674.Compact.columns program liveLay (gateDecode t) g.toE2)
      (VBMulti.Shared.middle (Packed674.Compact.eval) t g) := by
  simp only [matrixStage,gateDecode,VBMulti.Shared.middle,eqKernelAFB_eq,
    fSumcheckB_eq,WRep.dotB_eq,fLayerTailMultiWB_eq]
  let c := t.layer
  have hval : c.dec.value + iotaSB 12 2 c.dec =
      FE2.toE2 (c.value + iotaGB 12 2 c.point c.W.rc) := by
    have hiota : iotaSB 12 2 c.dec = iotaGB 12 2 c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota,toE2_add',LClaim.dec]
    congr 1
    rw [← coe_tE,VBMulti.map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  have hs : wireScale t.layer.dec.point = (VBMulti.Shared.scale t.layer.point).toE2 := (scale_decode _).symm
  have hs' : wireScale c.dec.point * Lvm6.Ty.wBatchE g.toE2 (t.abc.map FE2.toE2) =
      (VBMulti.Shared.scale c.point * wBatchF g t.abc).toE2 := by dsimp only [c]; rw [hs,toE2_mul',toE2_wBatchF]
  rw [hval,hs']
  refine twP_bind (blockLengths c.point 2 2 3 6 _ _) fun b hb => ?_
  have hu : b.2.2.1.length = 6 := hb.2
  refine tw_guard _ _ ?_ ?_
  · simp only [decodeBlock,hs,nzDecode,decide_eq_true_iff]
  refine tw_bind tw_e2Read fun full => ?_
  dsimp only [decodeBlock]
  simp only [← List.map_append]
  refine tw_guard _ _ ?_ ?_
  · simp only [LClaim.dec,← shift_decode,nzDecode,decide_eq_true_iff]
  rw [show t.layer.dec.point = t.layer.point.map FE2.toE2 from rfl,matrixRem h]
  refine twP_bind (tw_sumcheckPlainL gC3 4 3 _) fun v hv => ?_
  let y := b.2.2.1 ++ v.1
  have hy : y.length = 9 := by simp [y,hu,hv]
  dsimp only [scD]
  simp only [← List.map_append]
  refine tw_bind (tw_layerTailMultiW _ _ (fun x hx => ?_) b.2.1 (y,v.2) hy)
    fun p => tw_pure (by simp [matrixDecode])
  have hl : (y.map FE2.toE2).length = 9 := by simp [hy]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
    Option.map_some, Option.getD_some]
  rw [toE2_dot _ _ (z6_length _), z6_eq (by change 6 ≤ y.length; omega),
    wt9_weightedRef _ _ hl hx]
  simp only [← coe_tE, map_eqLx9, map_eqKernelAF, y, LClaim.dec, List.map_take, List.map_drop]

def endDecode (m : VBMulti.Shared.Output) : EndOut :=
  ⟨(m.sp.1.dec,m.sp.2.dec),m.ry.map FE2.toE2,m.wEval.toE2,m.full.toE2⟩

theorem joinedTwin (h : liveOk = true) :
    TwinF endDecode (joined Packed674.Compact.columns program liveLay) (VBMulti.Shared.verify (Packed674.Compact.eval)) := by
  unfold joined VBMulti.Shared.verify
  refine twP_bind (tw_gPointL gMitmStartB 26) fun r hr => ?_
  refine tw_bind (tw_e2Samples 1 5) fun tau => ?_
  simp only [← List.map_take,← List.map_drop,VBMulti.fLayerMultiB_eq]
  refine twP_bind (gateTwin r tau hr) fun t _ => tw_bind (tw_e2Sample 2) fun g => ?_
  refine tw_bind (matrixTwin h t g) fun m => tw_bind (VBMulti.tw_layer6Multi 12 3 m.layer) fun bot => ?_
  exact tw_bind tw_e2Read fun bits => tw_pure (by simp only [endDecode,matrixDecode,gateDecode,toKFB_eq,toKF_dec])
end Packed674.Shared

