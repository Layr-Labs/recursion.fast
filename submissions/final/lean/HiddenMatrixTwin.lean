-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import HiddenGateTwin
import HiddenMatrix

namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk

open Packed674.Columns14.Internal Lvm6.Ty Lvm.Typed Lvm.Loop Lvm6.PhB Packed674.Compact.Matrix

def hiddenMatrixDecode (m : Packed674.Columns14.Internal.Mid) : HiddenMatrixOut :=
  ⟨m.layer.dec,m.ry.map FE2.toE2,m.full.toE2,m.link.last.toE2,m.link.groups.map FE2.toE2⟩

def MatrixCorrect (es : List EntT) (fn : MatrixEval) : Prop :=
  ∀ (g : FE2) (rx y : List FE2), (fn g (rx++y)).toE2 =
    Lvm6.PhB.wireMES es Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) (y.map FE2.toE2)

variable {es : List EntT} {fn : MatrixEval}

theorem hiddenMatrixRem (h : MatrixCorrect es fn) (g v b full : FE2) (rx a y : List FE2) :
    let p := changePoint (a.map FE2.toE2) (y.map FE2.toE2)
    let u := Packed674.Columns14.Internal.shift a y
    v.toE2 + b.toE2 * (p.1 * Lvm6.PhB.wireMES es Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) p.2 *
      full.toE2) = (v + b * u.1 * fn g (rx ++ u.2) * full).toE2 := by
  dsimp only
  rw [← shift_eq_spec]
  simp only [toE2_add',toE2_mul',h g rx (Packed674.Columns14.Internal.shift a y).2,mul_assoc]

theorem hiddenMatrixTwin (h : MatrixCorrect es fn) (t : Packed674.Columns14.Internal.Top) (g : FE2) :
    TwinP (fun m => m.link.point = t.firstPoint ++ m.ry ∧
      m.link.weights = t.firstWeights ++ t.layer.point) hiddenMatrixDecode (hiddenMatrixStage es (hiddenGateDecode t) g.toE2)
      (Packed674.Columns14.Internal.middle (fn) t g) := by
  simp only [hiddenMatrixStage,hiddenGateDecode,Packed674.Columns14.Internal.middle,eqKernelAFB_eq,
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
  have hs : wireScale t.layer.dec.point = (Packed674.Columns14.Internal.scale t.layer.point).toE2 := (scale_eq _).symm
  have hs' : wireScale c.dec.point * Lvm6.Ty.wBatchE g.toE2 (t.abc.map FE2.toE2) =
      (Packed674.Columns14.Internal.scale c.point * wBatchF g t.abc).toE2 := by dsimp only [c]; rw [hs,toE2_mul',toE2_wBatchF]
  have hc : wireScale t.layer.dec.point * t.partialValue.toE2 =
      (Packed674.Columns14.Internal.scale c.point * t.partialValue).toE2 := by rw [hs,toE2_mul']
  rw [hval,hs',hc]
  refine twP_bind (tripleLengths c.point 2 2 3 6 _ _ _) fun mix hb => ?_
  let b := mix.2
  have hu : b.2.2.1.length = 6 := hb.2
  refine tw_guardG _ _ ?_ ?_
  · simp only [decodeTriple,decodeBlock,hs,nzDecode,decide_eq_true_iff]
  refine tw_bindG tw_e2Read fun full => ?_
  refine tw_bindG tw_e2Read fun last => ?_
  refine tw_bindG (tw_e2Reads 6) fun groups => ?_
  dsimp only [decodeTriple,decodeBlock]
  simp only [← List.map_append]
  refine tw_guardG _ _ ?_ ?_
  · simp only [LClaim.dec,← shift_eq_spec,nzDecode,decide_eq_true_iff]
  rw [show t.layer.dec.point = t.layer.point.map FE2.toE2 from rfl,← toE2_mul',← toE2_add',hiddenMatrixRem h]
  refine twP_bind (tw_sumcheckPlainL gC3 4 3 _) fun v hv => ?_
  let y := b.2.2.1 ++ v.1
  have hy : y.length = 9 := by simp [y,hu,hv]
  dsimp only [scD]
  simp only [← List.map_append]
  refine tw_bindG (tw_layerTailMultiW _ _ (fun x hx => ?_) b.2.1 (y,v.2) hy)
    fun p => twP_pure (by simp [hiddenMatrixDecode]) ⟨rfl,rfl⟩
  have hl : (y.map FE2.toE2).length = 9 := by simp [hy]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
    Option.map_some, Option.getD_some]
  rw [toE2_dot _ _ (z6_length _), z6_eq (by change 6 ≤ y.length; omega),
    wt9_weightedRef _ _ hl hx]
  simp only [← coe_tE, map_eqLx9, map_eqKernelAF, y, b, LClaim.dec, List.map_take, List.map_drop]

end Packed674.Shared
