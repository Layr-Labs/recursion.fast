-- Shape B node relation `Good_B` (`A3b`: `M_32 = 22` `GF(2^32)`-stack `q32`, `Phi_two` Copy 0 `P17` + Copy 1 `Pure-Leaf_16`, zero `p_B`).
import Lvm6PhBTySpec
import Lvm6PhBProg
import Lvm6PhBSpecTy

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty Lvm6.Tower32

/-- **The node relation of a shape-B `GF(2^32)` stack `q32`** at parent header `x` (zero `p_B`). -/
def Good_B (x : Hdr) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧
    PhB.TGoodB V.base6.Ti Lvm6.Leaf.Asm.tiLeaf
      (PhB.pwAOf V.base6.Ti x) (PhB.pwBOf Lvm6.Leaf.Asm.tiLeaf x) (PhB.toPairBS q32) ∧
    PhB.AccOkA V.base6.Ti (V.accFix x)

end Lvm6.NodeB
