import SparsePack023
import SharedRounds

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
attribute [local irreducible] liveCache liveLay program liveOk

def sharedCapture (x : Hdr) : VF Captured :=
  VF.bind (VBMulti.Shared.verify (localCache.direct productBank)) fun r =>
  let o : Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fAccProgBothPair TwinRuns.paired
    (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun ds =>
  VF.guard (powHeadT Params17BS.batchT ds) (VF.pure ⟨r.sp,o,μ,ts,ds⟩)

def sharedDirect (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (sharedCapture x) fun a => VF.pure (a.sparseOut x)
end Packed674.Unified.Terminal.Grid

namespace Packed674.Shared
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

def schedule : List Lvm6.V.Item :=
  [.G 6, .D 26] ++ V.rep 6 [.G 1] ++
  V.rep 15 (rnd 3 2) ++ V.rep 5 (rnd 4 3) ++ [.E 3] ++
  V.rep 4 (rnd 4 3) ++ [.E 9,.G 3,.G 2,.G 1] ++
  V.rep 15 (rnd 2 2) ++ V.rep 6 (rnd 3 2) ++ [.E 1] ++
  V.rep 3 (rnd 3 2) ++ [.E 4,.G 3] ++
  V.rep 15 (rnd 2 2) ++ V.rep 9 (rnd 3 2) ++
  [.E 4,.G 3,.E 1,.G 2,.E 31,.B,.G 0,.D 12]

def packedSize := 4864
def dataEnd := 4792
def logicalSize := 5496

set_option maxRecDepth 10000 in
theorem layout : Lvm6.hdrLen P17B = 840 ∧ 840 + V.bytesOf [] schedule = logicalSize ∧
    824 + SharedCodec.fields * 16 = dataEnd ∧
    6 + (packedSize - dataEnd) = SharedCodec.nonceBytes.length ∧
    Params17BS.batchT = 1350901668993603 := by decide +kernel

end Packed674.Shared
