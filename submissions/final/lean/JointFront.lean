import Lvm6Inner4XFront

namespace Packed674.JointInner.Front
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

/-- Both projections scan the same log. Only proof-relative addresses move.
    The leading five tape words contain the statement and proof length. -/
def logWord : Nat := 5 + 225256 / 8

def shift (right : Bool) : Nat := if right then 95808 / 8 else 1

-- The scanner uses the full packet length even when a component is short.
end Packed674.JointInner.Front
