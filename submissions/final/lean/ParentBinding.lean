import UnifiedSponge

namespace Packed674.Columns14.Internal
open RecursionFast RecursionFast.Keccak Lvm.KSponge LeanVM.Parameters
open Packed674.Unified.Terminal.Placement (cont)
set_option autoImplicit false

def parentBytes (a b : Digest) (i : Nat) : UInt8 :=
  if i = 0 then tagNode
  else if i < 33 then a[(i-1)%32]
  else if i < 65 then b[(i-33)%32]
  else padAt 65 i

/-- Only the digest of the final permutation is compared with the
    statement. Its two inputs come from earlier rows in the same sponge. -/
theorem parent_binding (ks : Nat → K) (out msg : Nat → Nat → K)
    (s : Lvm.KG.SpongeRel 12 ks out msg cont)
    (input : ∀ i < rate, Lvm.KG.msgBytes msg 2501 i =
      parentBytes (stDigest (Lvm.KG.yState out 2499)) (stDigest (Lvm.KG.yState out 2500)) i) :
    stDigest (Lvm.KG.yState out 2501) =
      nodeStmt (stDigest (Lvm.KG.yState out 2499)) (stDigest (Lvm.KG.yState out 2500)) := by
  have perm := Lvm.KG.row_perm 12 ks out msg cont s (i := 2501) (by decide)
  rw [Lvm.KG.prevState,ite_eq_right (by decide : ¬ cont 2501 = true)] at perm
  refine nodeStmt_block _ _ _ _ ?_ ?_ ?_ ?_ perm
  · rw [input 0 (by decide)]
    rfl
  · intro j hj
    rw [input _ (by unfold rate; omega), parentBytes, ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [show 1+j-1 = j by omega, Nat.mod_eq_of_lt hj]
  · intro j hj
    rw [input _ (by unfold rate; omega), parentBytes, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 33+j-33 = j by omega,
      Nat.mod_eq_of_lt hj]
  · intro j hj h
    rw [input _ h,parentBytes,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

end Packed674.Columns14.Internal
