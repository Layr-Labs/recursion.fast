import SmallCapsVirtualTape
import ShortFrontChainModel
import Lvm6XTop

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape denseChain denseBase denseWords logicalFront)

theorem chainEntry_length (p : Nat) : (chainEntry p).length = 4 := by
  unfold chainEntry
  split <;> rfl

theorem chainTable_length : chainTable.length = 4*(nCh6 P17+1) := by
  rw [chainTable, List.length_flatMap]
  simp only [chainEntry_length,List.map_const',List.length_range,List.sum_replicate,smul_eq_mul]
  ring

theorem chainEntry_getD {p k : Nat} (hp : p ≤ nCh6 P17) (hk : k < 4) :
    chainTable.getD (4*p+k) 0 = (chainEntry p).getD k 0 :=
  getD_flatMap4 chainEntry chainEntry_length _ p k (by omega) hk


end Multiproof.SmallCaps
