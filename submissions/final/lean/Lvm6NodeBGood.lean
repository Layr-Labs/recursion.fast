-- Shape B node relation `Good_B` (`1-SP` `T0-3L-S6D4`: `M_32 = 21` `GF(2^32)`-stack `q32`,
-- Copy 0 = `Pure4` (`tiPure4`) + Copy 1 = `Leaf4` (`tiLeaf4Copy1`), 44-var `Φ_both` acc check).
import Lvm6PhBTySpec
import Lvm6PhBProg
import Lvm6PhBSpecTy

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

/-- **The node relation of a Step-16 `1-SP` `GF(2^32)` stack `q32`** at parent header `x`:
`SGoodB q32` (`29/32` `SP-NO-SEG0` sponge), `TGoodB` (`Pure4 ⊕ Leaf4` wiring on `viewB`), and `AccOkBoth` (`Φ_both`). -/
def Good_B (x : Lvm6.Hdr) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧
    PhB.TGoodB tiPure4 tiLeaf4Copy1
      (PhB.pwAOf tiPure4 x) (PhB.pwBOf tiLeaf4Copy1 x) (PhB.toColBS q32) ∧
    PhB.AccOkBoth tiPure4.Q tiPure4.lay tiLeaf4Copy1.Q tiLeaf4Copy1.lay x.accIn

end Lvm6.NodeB
