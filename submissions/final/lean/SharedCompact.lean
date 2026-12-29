import SharedCore
import SharedLayout

namespace Packed674.Columns14.SharedLayout
open RecursionFast Lvm Lvm.T Lvm.E2V Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open LeanVM.Parameters
set_option autoImplicit false

def capture (x : Hdr) : VF Packed674.Compact.Result :=
  VF.bind (VBMulti.Shared.verify Packed674.Compact.eval) fun r =>
  let o : Unified.Terminal.Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fAccProgBothPair TwinRuns.paired
    (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (fE2Sample 2) fun μ =>
  let c := adjustedOpt false r.sp.1 + μ * adjustedOpt true r.sp.2 + (μ*μ)*o.wEval
  VF.bind (Packed674.Compact.Batch.verify c) fun a =>
  VF.pure ⟨r.sp,o,μ,a⟩

def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  guard (pi[0]! == 0x53 && pi[7]! == 3)
  let stream := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  guard (extractBitsU64 stream 659 29 == 0)
  let mut out := ByteArray.mk Cert.magicB.toArray
  out := pushU64LE (pushU64LE out 1) 131072
  out := out ++ pi.extract 8 824
  let mut off := 824
  let mut bit := 0
  for (n,w) in slots do
    if n != 0 then
      out := out ++ pi.extract off (off+16*n)
      off := off+16*n
    if w != 0 then
      out := pushU64LE out (extractBitsU64 stream bit w)
      bit := bit+w
  guard (off = dataEnd ∧ bit = widths.sum ∧ out.size = logicalSize)
  return out

end Packed674.Columns14.SharedLayout
