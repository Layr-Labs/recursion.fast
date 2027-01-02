import SparsePack001
import UnifiedFast
import Lvm6XBOut

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
set_option autoImplicit false

/-- Two consecutive 32,768-word slots hold one trace and one signature. -/
def lane (q : Stack) (j : Nat) := stW (unpackStack32 q) (29 * XB.halfStrideB + j)

def packet (q : Stack) : Signed :=
  let tr := readTrace6 (blkLens spec.trBlks) (lane q)
  ⟨reassemble4 plan tr, tr, sigOf (lane q) 34875⟩

end Packed674.Unified.Emit

namespace Packed674.Unified.Terminal
open RecursionFast Lvm6
set_option autoImplicit false

/-- Only links to the public BEEP header are needed from the typed circuit.
    The public front check already hashes the final ordered pair. -/
structure Links (h : Header) (x : Hdr) : Prop where
  key : h.vk = x.vk
  previous : h.A = x.c'
  fresh : h.B = leafStmt x.h (2^17)

end Packed674.Unified.Terminal
