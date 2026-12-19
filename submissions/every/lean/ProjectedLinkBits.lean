import MultiproofPlan
import LvmBitsTab

set_option autoImplicit false

namespace Multiproof.Plan

open Lvm Lvm.Loop Lvm.Bits Lvm.BitsTab Lvm6.Q

/-- **The parent lane a Merkle node is linked to**: lane `lane` of the previous answer in the opening's
table. At 256-bit labels every lane, the fourth included, is compared in full (no projection cell). -/
def pathParentLane (P : List PE6) (lay : Layout6) (o : Open6Q) (row level lane : Nat) : Nat :=
  entryAnswer (lay.sb + eLane6 P o.i0) o row level + lane

end Multiproof.Plan
