import SpeedMatrix
import SpeedFront
import LoweredProjection
import PrivateDispatch

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.Bip Packed674.Wire Columns14.Reader Trial
open Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def quickAfter (stmt : Digest) (token front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  afterWith (Unified.Terminal.liveOk && checkedData.1 && V.flagB) (fastCapture fastMatrix stmt)
    (fun r e => (r.outputs (headerView front)).1 + e.target)
    (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
       eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
       Lowered.evaluate r e eq == eq.required)
    token front c initial

def quickTrial (token : ByteArray) (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  if pi.size < 17296 then .ret false else
  match expand pi with
  | some front =>
    let hdr := front.extract 0 120
    if Lvm.digestAt hdr 24 == stmt && Lvm.digestAt hdr 56 == Lvm.zeroDigest &&
        Lvm.digestAt hdr 88 == vk then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr.extract 0 56) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := pi, st, k := packedSize, path := packedSize+13768 }
      ((trialSeed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => quickAfter stmt token front r.2 initial
        | none => .ret false
    else .ret false
  | _ => .ret false

def quickVerify (vk stmt : Digest) (pi : Proof) : OProg Bool :=
  let packed := unpackHeader vk stmt pi
  if packed.size < omitted + 32 then .ret false else
  let tag := packed.extract omitted (omitted+32)
  let placeholder := tag ++ ByteArray.mk (Array.replicate 112 0)
  match Trial.decode packedSize (spliceShared packed placeholder 32) with
  | none => .ret false
  | some logical => limit qVlvm (quickTrial tag vk stmt logical)


theorem quickAfter_eq : quickAfter = afterSeed := by
  funext stmt token front c initial
  have hm : fastMatrix = checkedMatrix := funext fun g => funext (fastMatrix_eq g)
  simp only [quickAfter, afterSeed, hm, fastCapture_eq, Lowered.evaluate_eq, together_eq]

theorem quickTrial_eq : quickTrial = trialVerifyWith := by
  funext token vk stmt pi
  simp only [quickTrial, trialVerifyWith, quickAfter_eq]
  rfl

theorem quickVerify_eq : quickVerify = verify := by
  funext vk stmt pi
  unfold quickVerify verify
  dsimp only
  rw [quickTrial_eq]
  generalize unpackHeader vk stmt pi = a
  split
  · rfl
  · generalize Trial.decode _ _ = d
    cases d <;> rfl

end Packed674.Columns14.Internal

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip Lvm6.CombinedCert Lvm6.CompactB Lvm.Nb
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def quickDispatch : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ layout vk c pi = true then Internal.quickVerify vk c pi
    else .ret false
  else Unified.dispatch vk c pi

theorem quickDispatch_eq : quickDispatch = dispatch := by
  unfold quickDispatch dispatch
  rw [Internal.quickVerify_eq]

end Packed674.Columns14.PrivateEntry
