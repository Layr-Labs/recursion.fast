import Semilinear33

namespace Semilinear33
open Finset LeanVM.Parameters

/-- On an embedded GF(256) element, the deployed field power is one squaring. -/
theorem byte_square (u : E2) (h : u ^ (256 : ℕ) = u) : twist u = u ^ 2 := by
  have fixed (n : ℕ) : u ^ (256 ^ n : ℕ) = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, h]
  change u ^ (2 ^ 33 : ℕ) = u ^ 2
  rw [show (2 ^ 33 : ℕ) = 256 ^ 4 * 2 by decide, pow_mul, fixed 4]

/-- The byte-coordinate implementation evaluates exactly the weight used in the two-root theorem. -/
theorem from_bytes {K : Type*} [Field K] [Fintype K] (cardK : Fintype.card K = 256)
    (emb : K →+* E2) (coordinates : Fin 16 → K) (basis : Fin 16 → E2) :
    twist (∑ i, emb (coordinates i) * basis i) =
      ∑ i, emb (coordinates i ^ 2) * twist (basis i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (emb (coordinates i)) ^ (256 : ℕ) = emb (coordinates i) := by
    rw [← map_pow, ← cardK, FiniteField.pow_card]
  rw [map_mul, byte_square _ h, map_pow]
end Semilinear33
