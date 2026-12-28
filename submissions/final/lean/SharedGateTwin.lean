-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedGrid
import SharedTwin

namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk

theorem blockLengths (r : List FE2) (d g e m : ℕ) (u v : FE2) :
    TwinP (fun p => p.2.1.length = r.length ∧ p.2.2.1.length = m) decodeBlock
      (block (r.map FE2.toE2) d g e m u.toE2 v.toE2)
      (VBMulti.Shared.fastBlock r d g e m u v) := by
  unfold VBMulti.Shared.fastBlock block
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample 1) fun b => ?_
  have h := tw_sumcheckL 2 (d+1) (r.map some) (u+b*v)
  rw [toE2_add',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine twP_bind h fun x hx => twP_bind (tw_sumcheckPlainL g (e+1) m x.2) fun t ht => ?_
  exact twP_pure rfl ⟨by simpa using hx,ht⟩

def gateDecode (t : VBMulti.Shared.Top) : GateOut :=
  ⟨t.layer.dec,t.endpoint.dec,t.rx.map FE2.toE2,t.abc.map FE2.toE2⟩

theorem nzDecode (a : FE2) : a.toE2 ≠ 0 ↔ a ≠ 0 := by
  simp only [ne_eq,← toE2_zero',toE2_eq_iff,decide_eq_true_iff]

theorem gateRem (tau u abc : List FE2) (v b : FE2) :
    v.toE2 + b.toE2 * (eqPtPoly (tau.map FE2.toE2) (u.map FE2.toE2) *
      Lvm6.Ty.zfinE (abc.map FE2.toE2)) =
    (v + b * eqPtPoly tau u * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)).toE2 := by
  simp only [Lvm6.Ty.zfinE, toE2_add',toE2_mul',toE2_getD,mul_assoc]
  rw [← coe_tE,map_eqPtPoly]

theorem gateTwin (r tau : List FE2) (hr : r.length = 27) :
    TwinP (fun t => t.rx.length = 20) gateDecode
      (gateStage ((r.take 15).map FE2.toE2) (tau.map FE2.toE2)
        (((r.drop 15).take 9).map FE2.toE2) ((r.drop 24).map FE2.toE2))
      (VBMulti.Shared.top r tau) := by
  simp only [gateStage,firstValue,firstWeight,VBMulti.Shared.top,eqKernelAFB_eq,laneWMitmB_eq,
    fSumcheckB_eq,WRep.dotB_eq,eqPtPolyB_eq,fMitmTailBB_eq,eqAtFB_eq]
  set rxm := r.take 15
  set rzy := (r.drop 15).take 9
  set rc := r.drop 24
  have hrxm : rxm.length = 15 := by simp [rxm,hr]
  have hrzy : rzy.length = 9 := by simp [rzy,hr]
  have hrc : rc.length = 3 := by simp [rc,hr]
  set wFwd : WRep := .tro (z6 rzy) (eqKernelAF (z6 rzy))
    (laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)) (z6_length _) rfl
  have hwDec : wFwd.dec = linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)) := by
    change linearTransposeF (outerUGF ((eqKernelAF (z6 rzy)).map FE2.toE2)
        ((laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)).map FE2.toE2)) =
      linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))
    refine congrArg linearTransposeF ?_
    rw [z6_eq (by omega), mitmOutWt_outer _ _ (by simp [hrzy]) (by simp [hrc]),
      ← coe_tE, map_laneWMitm, map_eqKernelAF, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]
  have hinit : iotaSB 12 1 ⟨0, [], rxm.map FE2.toE2, linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))⟩ =
      FE2.toE2 (iotaGB 12 1 rxm wFwd.rc) := by
    change iotaGB 12 1 (rxm.map tE) (rcRefF (linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)))) =
      tE (iotaGB 12 1 rxm wFwd.rc)
    rw [VBMulti.map_iotaGB]
    refine congrArg (iotaGB 12 1 _) (funext fun rc_ => ?_)
    rw [← hwDec]
    exact (toE2_rc wFwd rc_).symm

  rw [hinit]
  refine twP_bind (blockLengths rxm 3 3 4 5 _ 0) fun b hb => ?_
  have hx : b.2.1.length = 15 := hb.1.trans hrxm
  have hu : b.2.2.1.length = 5 := hb.2
  refine tw_guardG _ _ ((nzDecode b.1).trans decide_eq_true_iff.symm) ?_
  refine tw_bindG (tw_e2Reads 3) fun abc => ?_
  dsimp only [decodeBlock]
  rw [gateRem]
  refine twP_bind (tw_sumcheckPlainL gC4B 5 4 _) fun v hv => ?_
  let y := b.2.2.1 ++ v.1
  have hy : y.length = 9 := by simp [y,hu,hv]
  dsimp only [scD]
  simp only [← List.map_append]
  refine tw_bindG (tw_mitmTailB 12 _ _ _ _ (fun x hx => ?_) (fun x _ => ?_)
    b.2.1 (y,v.2) hy) fun p => twP_pure (by simp [gateDecode]) (by simp [hx,hu])
  · have hl : (y.map FE2.toE2).length = 9 := by simp [hy]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
      Option.map_some, Option.getD_some]
    rw [toE2_dot _ _ (z6_length _), z6_eq (by change 6 ≤ y.length; omega),
      wt9_weightedRef _ _ hl hx, hwDec]
    simp only [← coe_tE, map_eqLx9, map_eqKernelAF, y, rzy, List.map_take, List.map_drop]
  · rw [toE2_mul', ← coe_tE, map_eqPtPoly, map_eqAtF]

end Packed674.Shared

