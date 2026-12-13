import ByteCoordinates65

namespace Semilinear65
open Finset LeanVM.Parameters

/-- Applying the Frobenius to a binary-coordinate sum amounts to selecting its fixed columns. -/
theorem from_bits {ι : Type*} [Fintype ι] (bits : ι → Bool) (basis : ι → E2) :
    twist (∑ i, if bits i then basis i else 0) =
      ∑ i, if bits i then twist (basis i) else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h : bits i <;> simp [h]

end Semilinear65
