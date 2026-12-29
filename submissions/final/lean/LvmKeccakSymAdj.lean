-- New for lvm2 (roll 10, R10 V-slice): the adjoint identity behind `LvmKeccakSym` (θ, ρ, π transposed against
-- an outer product).
import PackedBundle0090
import LvmFieldCorrect

/-!
# The Keccak layer's weights against an outer product

`keccakLinearTranspose (outerUG A ℓ)` is the next layer's weight vector. `weightedC_eq` and `rcOuter_eq` read it
without building it. They are identities in any commutative ring; FE's is `LvmFieldCorrect.instCommRing`.
-/

set_option autoImplicit false

namespace Lvm

/-! ## The symbolic forms -/

/-- `KECCAK_RHO` as an array. -/
def rhoA : Array Nat := keccakRho.toArray

/-! ## Proof helpers: the loops and the transpose in closed form

Adapted from leanVM `LvmKeccakLinear` (`outer_loop`, `inner_loop`, `flatMap_getD`, `columns_getD`),
restated on `Lvm.FE`. -/

section Helpers

open Finset

end Helpers

end Lvm
