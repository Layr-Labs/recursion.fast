import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import PackedBundle0059
import LvmCpAmbientStacking
import PackedBundle0095Part1
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import PackedBundle0041
import Mathlib.Basic.ENNReal.Inv
import LvmSpineInstance
section
namespace LeanVM.Protocol
section
namespace SumcheckRound
section Data
variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type}
abbrev Message (F : Type) (d : ℕ) : Type := Vector F (d + 1)
abbrev WeightedDomain (F : Type) : Type := List (F × F)
abbrev Ctx (X : Type) {ι : Type} (O : ι → Type) (W : Type) : Type := (X × ∀ i, O i) × W
abbrev Polys (F X : Type) {ι : Type} (O : ι → Type) (W : Type) (d : ℕ) : Type :=
  Ctx X O W → (j : ℕ) → Vector F j → Message F d
abbrev Weights (F X : Type) : Type := X → ℕ → WeightedDomain F
structure Family (F X : Type) [Field F] {ι : Type} (O : ι → Type) (W : Type) (d : ℕ) where
  claim : Ctx X O W → (j : ℕ) → Vector F j → F
  poly : Polys F X O W d
  weight : Weights F X
  inv : Ctx X O W → (j : ℕ) → Vector F j → Prop
variable {d : ℕ}
abbrev Stmt (X F : Type) (j : ℕ) : Type := X × (Vector F j × F)
variable (j : ℕ)
variable [DecidableEq F] (wt : Weights F X)
variable [Finite F] [Subsingleton W]
end Data
end SumcheckRound
end
end LeanVM.Protocol
end
section
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type*} [CommRing R]
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type*} [CommRing R]
end
end LeanVM.Protocol
end
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
open scoped Polynomial
section
namespace Gkr
variable {F : Type} [Field F]
  {X : Type} {ι : Type} {O : ι → Type}
abbrev LayerStmt (X F : Type) (nside m : ℕ) : Type := X × (Vector F m × (Fin nside → F))
variable (nside μ : ℕ) (leaves : X → (∀ i, O i) → Fin nside → CMlPolynomialEval F μ)
  (riders : X → (∀ i, O i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval F τ))
def RidersZero (x : X) (o : ∀ i, O i) : Prop :=
  ∀ r ∈ riders x o, ∀ i : Fin (2 ^ (r.1 : ℕ)), r.2[i] = 0
section Layer
variable (ρ m : ℕ)
variable [DecidableEq F]
end Layer
end Gkr
end
end LeanVM.Protocol
end
section
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
section ZeroCount
open Finset
end ZeroCount
variable {R : Type*} [CommRing R] {n : ℕ}
section Domain
variable [IsDomain R]
end Domain
section FiniteField
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
end FiniteField
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped ENNReal
section
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
section
namespace Blocks
section Columns
variable (B : Blocks) {μ : ℕ}
end Columns
end Blocks
end
end LeanVM.Protocol
end
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal
noncomputable section
namespace Bus
variable (I : M3Instance)
inductive Source
  | boundary (b : BoundaryBlock I.toShape)
  | flush (j : Fin I.ntab) (f : Fin (I.flushes j).length)
  | count (j : Fin I.ntab) (c : Fin (I.width j))
variable {I}
def Source.κ : Source I → ℕ
  | .boundary b => b.κ
  | .flush j _ => I.τ j
  | .count j _ => I.τ j
abbrev flushPolys (j : Fin I.ntab) (f : Fin (I.flushes j).length) :
    Vector (MvPolynomial (Fin (I.width j)) K) 16 :=
  (I.flushes j)[f].2
variable (I)
def sideSources (s : Side) : List (Source I) :=
  (I.boundary.filter fun b ↦ decide (b.side = s)).map .boundary ++
    (List.finRange I.ntab).flatMap fun j ↦
      ((List.finRange (I.flushes j).length).filter fun f ↦ decide ((I.flushes j)[f].1 = s)).map
        (.flush j)
def countSources : List (Source I) :=
  (List.finRange I.ntab).flatMap fun j ↦ (I.counts j).map (.count j)
def sources (k : Fin 3) : List (Source I) :=
  ![sideSources I .push, sideSources I .pull, countSources I] k
def leafCount (k : Fin 3) : ℕ := ((sources I k).map fun src ↦ 2 ^ src.κ).sum
structure Conditions : Prop where
  one_le_d : 1 ≤ I.d
  constrained : ∀ j, I.constraints j ≠ [] → I.τ j ≤ I.μBus
  pull_fits : leafCount I 1 ≤ 2 ^ I.μBus
  count_fits : leafCount I 2 ≤ 2 ^ I.μBus
  separator : ∀ j (f : Fin (I.flushes j).length) (r r' : Fin (I.width j) → K),
    MvPolynomial.eval r ((flushPolys j f)[0]) = MvPolynomial.eval r' ((flushPolys j f)[0])
end Bus
namespace Bus
variable (I : M3Instance)
variable {I}
variable (I)
variable {I}
variable (I)
variable {I}
variable (I)
abbrev Data : Type := I.Stmt × ((Fin 4 → E) × E)
variable {I}
variable (I)
variable {I}
variable (I)
end Bus
namespace Bus
variable {I : M3Instance}
variable (I)
variable {I}
end Bus
end
end LeanVM.Protocol
end
