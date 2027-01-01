-- Wave 1A (RideH1 + FROB6 + P17 WHIR): unified ridden node circuit stream gadget `node6EH`.
import Lvm6NodeLaneH
import Lvm6QRideH1

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QD
open Lvm6.Ty (TInst6)
open Lvm6.RideH1.Q (RidePreOutC ridePrefixGH1)

/-- **The Wave 1A child trace sponge blocks** (`nBlk` of the hashed length of the Wave 1A plan; `2,027`). -/
def Bh : ℕ := Lvm.KSponge.nBlk (Lvm6.Q.hashedLen6 (Lvm6.Q.planOfH P17H))

/-- **The unified Wave 1A stream gadget**: `ridePrefixGH1` over `preFrobItems` at `aTreeH` with `Bh` blocks. -/
def node6EH (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM RidePreOutC :=
  ridePrefixGH1 Ti pubC ain yIn own ownY Bh 3471 3936 aTreeH gate

end Lvm6.Node
