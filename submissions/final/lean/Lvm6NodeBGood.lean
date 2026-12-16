-- Shape B node relation `Good_B` (`M = 22`, zero Hotwire, zero mini-bus).
import Lvm6PhBTySpec
import Lvm6PhBProg

/-!
# `Good_B`: what a good shape-B stack satisfies (`M = 22`)

* `toPairB q`: the candidate pair of a B stack (`Column 22 × Column 16`).
* **`Good_B x q := ∃ pB, pB.length = phiVarsE ∧ SGoodB q ∧ TGoodB base6.Ti (pwAOf base6.Ti x) (pwBOf base6.Ti x pB) pB (toPairB q) ∧ AccOkA base6.Ti (accFix x)`**.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty

/-- **The candidate pair of a B stack** (`C_main` = the B stack, `2^22` words; `C_rec` unused, zero). -/
def toPairB (q : Stack) : Column 22 × Column 16 := (colOf 22 q, colOf 16 fun _ ↦ 0)

/-- **The node relation of a shape-B stack** at header `x`. -/
def Good_B (x : Hdr) (q : Stack) : Prop :=
  ∃ pB : List E2, pB.length = phiVarsE ∧ SPB.SGoodB q ∧
    PhB.TGoodB V.base6.Ti (PhB.pwAOf V.base6.Ti x) (PhB.pwBOf V.base6.Ti x pB) pB (toPairB q) ∧
    PhB.AccOkA V.base6.Ti (V.accFix x)

end Lvm6.NodeB
