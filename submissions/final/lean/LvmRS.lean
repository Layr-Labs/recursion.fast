import Mathlib.LinearAlgebra.Lagrange
namespace LeanVM.Protocol.Whir
open Finset Polynomial
section RS
variable {F : Type*} [Field F] {ι : Type*}
noncomputable def evalOnPoints (domain : ι ↪ F) : F[X] →ₗ[F] (ι → F) where
  toFun p x := p.eval (domain x)
  map_add' p q := by funext x; simp
  map_smul' c p := by funext x; simp
noncomputable def rsCode (domain : ι ↪ F) (k : ℕ) : Submodule F (ι → F) :=
  (Polynomial.degreeLT F k).map (evalOnPoints domain)
end RS
variable {F : Type*} {ι ρ : Type*}
def AgreeOn (O U : ρ → ι → F) (S : Finset ι) : Prop :=
  ∀ r, ∀ x ∈ S, O r x = U r x
section Code
variable [Field F]
def IsInterleavedCodeword (C : Submodule F (ι → F)) (U : ρ → ι → F) : Prop :=
  ∀ r, U r ∈ C
end Code
def IsClose (A : ℕ) (O U : ρ → ι → F) : Prop :=
  ∃ S : Finset ι, A ≤ S.card ∧ AgreeOn O U S
section List
variable [Field F] [Fintype F] [Fintype ι] [Fintype ρ]
open Classical in
noncomputable def iList (C : Submodule F (ι → F)) (A : ℕ) (O : ρ → ι → F) :
    Finset (ρ → ι → F) :=
  univ.filter fun U ↦ IsInterleavedCodeword C U ∧ IsClose A O U
end List
section Uniqueness
variable [Field F]
end Uniqueness
section UniqueDecoding
variable [Field F] [Fintype ι]
end UniqueDecoding
section Sub
variable {K : Type*} [Field K] [Field F] {ι : Type*}
end Sub
end LeanVM.Protocol.Whir
