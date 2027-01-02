import LvmSumcheckRound
import Mathlib.SetTheory.Cardinal.NatCard
import LvmCpAmbientStacking
import Mathlib.Tactic.LinearCombination
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type}
variable [CommRing R]
end
end LeanVM.Protocol
end
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
namespace Gkr
variable {F : Type}
variable [Field F] [Finite F] [DecidableEq F] {X : Type} {ι : Type} {O : ι → Type}
  (nside μ : ℕ) (leaves : X → (∀ i, O i) → Fin nside → CMlPolynomialEval F μ)
  (riders : X → (∀ i, O i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval F τ))
structure RiderTrack [Finite F] (ρ m : ℕ) where
  inv : X → (∀ i, O i) → (j : ℕ) → Vector F j → Prop
  invU : X → (∀ i, O i) → Vector F m → (i : ℕ) → Vector F i → Prop
  out : X → (∀ i, O i) → Vector F (m + ρ) → Prop
  inv_zero : ∀ x o (v : Vector F 0), inv x o 0 v ↔ RidersZero μ riders x o
  inv_escape : ∀ x o j (χ : Vector F j), ¬ inv x o j χ →
    Nat.card {c // inv x o (j + 1) (χ.push c)} ≤ 1
  invU_zero : ∀ x o (χ : Vector F m) (v : Vector F 0), invU x o χ 0 v ↔ inv x o m χ
  invU_escape : ∀ x o (χ : Vector F m) i (u : Vector F i), ¬ invU x o χ i u →
    Nat.card {c // invU x o χ (i + 1) (u.push c)} ≤ 1
  out_iff : ∀ x o (χ : Vector F m) (u : Vector F ρ),
    out x o (Vector.cast (Nat.add_comm ρ m) (u ++ χ)) ↔ invU x o χ ρ u
section Layer
variable (ρ m : ℕ)
variable {S : Type} (inp : S → LayerStmt X F nside m)
end Layer
end Gkr
end
end LeanVM.Protocol
