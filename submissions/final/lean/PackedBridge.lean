import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Equiv

namespace Packed674
open Finset
variable {F : Type} [CommRing F] {ι : Type} [Fintype ι]

/-- Pull four trace components of a packed claim back through their respective
automorphisms. The caller supplies the trace-dual reconstruction identity. -/
theorem packed_claim (σ : Fin 4 → F ≃+* F) (dual : Fin 4 → F)
    (z : ι → F) (w : ι → Fin 4 → F) (a : ι → Fin 4 → F)
    (trace : ∀ j i, a j i = ∑ k, σ k (dual i * z j)) :
    (∑ j, ∑ i, w j i * a j i) =
      ∑ k, σ k (∑ j, (∑ i, (σ k).symm (w j i) * dual i) * z j) := by
  simp only [trace, mul_sum, sum_mul, map_sum, map_mul, RingEquiv.apply_symm_apply, mul_assoc]
  rw [sum_comm (f := fun k j => ∑ i, w j i * (σ k (dual i) * σ k (z j)))]
  exact sum_congr rfl fun j _ => sum_comm

/-- Batching the inferred zeroth sum with the three supplied sums is linear. -/
theorem batch (w : ι → Fin 4 → F) (z : ι → F) (rho : F) :
    (∑ j, (∑ k : Fin 4, rho ^ k.val * w j k) * z j) =
    ∑ k : Fin 4, rho ^ k.val * ∑ j, w j k * z j := by
  simp only [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end Packed674
