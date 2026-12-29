-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
import HiddenMatrixTwin
import SharedJoined

namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

structure HiddenEnd where
  sp : SpOutB
  ry : List E2
  bits : E2
  full : E2
  point : List E2
  weights : List E2
  last : E2
  groups : List E2

def hiddenJoined (es : List EntT) : VerifierProgram HiddenEnd :=
  gPoint 6 26 >>= fun r =>
  e2Samples 1 5 >>= fun tau =>
  hiddenGateStage (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) >>= fun t =>
  e2Sample 2 >>= fun g =>
  hiddenMatrixStage es t g >>= fun m =>
  layer6Multi 12 3 m.layer >>= fun bot =>
  e2Read >>= fun bits =>
  pure ⟨(bot,t.endpoint),m.ry,bits,m.full,t.firstPoint++m.ry,
    r.take 15 ++ t.layer.point,m.finalValue,m.groups⟩

open RecursionFast Lvm.FS Lvm.Replay Lvm Lvm6 Lvm6.V Lvm6.VBMulti Lvm6.Tower32

def decodeEnd (m : Packed674.Columns14.Internal.Output) : HiddenEnd :=
  ⟨(m.sp.1.dec,m.sp.2.dec),m.ry.map FE2.toE2,m.wEval.toE2,m.full.toE2,
    m.link.point.map FE2.toE2,m.link.weights.map FE2.toE2,
    m.link.last.toE2,m.link.groups.map FE2.toE2⟩

theorem joined_eq {es : List EntT} {fn : MatrixEval} (h : MatrixCorrect es fn) :
    TwinF decodeEnd (hiddenJoined es) (Packed674.Columns14.Internal.rounds fn) := by
  unfold hiddenJoined Packed674.Columns14.Internal.rounds
  refine twP_bind (tw_gPointL gMitmStartB 26) fun r hr => ?_
  refine tw_bind (tw_e2Samples 1 5) fun tau => ?_
  simp only [← List.map_take,← List.map_drop,VBMulti.fLayerMultiB_eq]
  refine twP_bind (hiddenGateTwin r tau hr) fun t ht => tw_bind (tw_e2Sample 2) fun g => ?_
  refine twP_bind (hiddenMatrixTwin h t g) fun m hm =>
    tw_bind (VBMulti.tw_layer6Multi 12 3 m.layer) fun bot => ?_
  exact tw_bind tw_e2Read fun bits => tw_pure (by
    simp only [decodeEnd,hiddenMatrixDecode,hiddenGateDecode,toKFB_eq,toKF_dec,
      hm.1,hm.2,ht.2,List.map_append,LClaim.dec])

end
end Packed674.Shared
