import PrivateOpened
import PrivateKey
import PrivateTrail

-- The grid test may depend on the fixed verification key and the prior
-- transcript. The parent digest comes from the first seeded message.
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open Packed674.Shared.PrivateGrid Packed674.Columns14.Internal
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

def privateBytes (vk : Digest) (t : Log) : ByteArray :=
  restoredHeader vk ((queryAt t 1).extract 32 88)

def privateHeader (vk : Digest) (t : Log) : Hdr :=
  hdrView P17B (hdrBytesB (privateBytes vk t ++ ByteArray.mk (Array.replicate 720 0)))

def privateStatement (vk : Digest) (t : Log) : Digest :=
  Lvm.digestAt (privateBytes vk t) 24

attribute [local irreducible] checkedData Unified.Terminal.liveOk

def privateChoose (x : Hdr) (stmt : Digest) (s : Stack) : List Ev → Nat → Test :=
  if valid : Unified.Terminal.liveOk = true then
    if check : checkedData.1 = true then
      if low : IsLowB s then sampleTest (frontSpec valid check x stmt s low)
      else fun _ _ => .skip
    else fun _ _ => .skip
  else fun _ _ => .skip

end
end Packed674.BEEP.Grid

namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.CompactB
open Machine BEEP.Grid
open Machine.Chain (piece queryAt)
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

theorem header_read {vk stmt st : Digest} {π front v : Proof} {L more t : Log}
    (view : View π front v) (tr : Trail L v t 32 st)
    (key : matchesHeader vk stmt front = true) :
    privateHeader vk (more ++ t) = headerView front ∧
    privateStatement vk (more ++ t) = stmt := by
  obtain ⟨d,y,get,_⟩ := tr.data 1 (by decide)
  have size : (digestBytes d).size = 32 := d.size_toArray
  have hdr : privateBytes vk (more ++ t) = front.extract 0 120 := by
    rw [privateBytes,queryAt,BEEP.Grid.lookup tr.len _ (by decide),get,Option.getD_some,
      target,ite_eq_right (by decide),piece,schedule_fit.header]
    change restoredHeader vk ((digestBytes d ++ v.extract 0 56).extract 32 88) = _
    rw [view.header,ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    change restoredHeader vk (((front.extract 0 120).extract 0 56).extract 0 56) = _
    rw [ByteArray.extract_extract]
    exact (restore_header view.hf key).symm
  rw [privateHeader,privateStatement,hdr]
  simp only [matchesHeader,Bool.and_eq_true,beq_iff_eq] at key
  exact ⟨rfl,key.1.1⟩

end Packed674.Columns14.SharedChain
