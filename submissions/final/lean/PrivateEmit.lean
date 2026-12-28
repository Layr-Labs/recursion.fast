import PrivatePacket
import ColumnProgram

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.V Lvm6.X Lvm6.CompactB
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Unified.Terminal Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node
open Packed674.Shared.PrivateGrid (good checked_packet)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

attribute [local irreducible] liveLay liveOk Install.finish semXIR decodeWit Unified.Emit.packet

theorem private_emit {x : Hdr} {vk stmt : Digest}
    (valid : liveOk = true) (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (key : x.vk = vk)
    (I : Array Word) (s : X.St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    (result : stmt = Lvm.KSponge.stDigest (Placement.st (recover (extend (extract T))) 2501))
    (h : good x (recover (extend (extract T)))) :
    ∃ w, Rel (accV Unified.dispatch vk) stmt w ∧
      decodeWit (semXIR I Install.finish s).o.toList = some w := by
  obtain ⟨header,checked⟩ := checked_packet valid gs ks key result h
  exact ⟨_,checked.rel,Install.finish_sem I s hs hz empty T hd atMem checked⟩

end Packed674.Columns14
