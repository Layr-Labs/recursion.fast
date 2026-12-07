-- New for H6 (shape B, helper L1e): the `b = 1` wrapper of shape B's S-branch decision. `hdrOkWith` admits `b ∈ {0,1}`,
-- but a shape-B proof is a pure node (`nodeB` needs `x.b = 1`), so the deployed `VSB` rejects every proof whose header
-- word `b` (bytes 8..15) is not 1, before running the guarded runner. L3's computable `VSBfast` uses the same wrapper.
import Lvm6VTwBF

/-!
# `bOneB`

* **`bOneB VS vk c π := if Lvm.u64At π 8 == 1 then VS vk c π else .ret false`**; `bOneB_of`, `bOneB_off`.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast

/-- **The `b = 1` wrapper**: run `VS` only on proofs whose header word `b` (bytes 8..15) is 1. -/
def bOneB (VS : Lvm.T.SProg) : Lvm.T.SProg := fun vk c π =>
  if Lvm.u64At π 8 == 1 then VS vk c π else OProg.ret false

theorem bOneB_of {VS : Lvm.T.SProg} {vk c : Digest} {π : Proof} (h : (Lvm.u64At π 8 == 1) = true) :
    bOneB VS vk c π = VS vk c π := by
  unfold bOneB; rw [if_pos h]

theorem bOneB_off {VS : Lvm.T.SProg} {vk c : Digest} {π : Proof} (h : ¬ (Lvm.u64At π 8 == 1) = true) :
    bOneB VS vk c π = OProg.ret false := by
  unfold bOneB; rw [if_neg h]

end Lvm6.VB
