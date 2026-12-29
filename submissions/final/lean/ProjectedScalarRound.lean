import ProjectedStage
namespace ProjectedScalar
open Finset Probe Fold Gain Claim SoundFold
noncomputable section
variable {F:Type} [Field F] {m b:ℕ}
def stepMessage (t:Draws F m b) (w₀ w₁:Table F m) (σ:F)
    (a:Fin b→Fin 2→F) (g:Fin 2→F):Round F (Table F m) b where
  L:=form w₀
  R:=form w₁
  sigma:=σ
  c0:=g 0
  c1:=g 1
  probe i:=form (mleWeight (t i))
  first i:=a i 0
  second i:=a i 1
def stepTarget (σ:F) (a:Fin b→Fin 2→F) (g:Fin 2→F) (x β:F) :=
  g 0 + x * (g 1 + x * (σ + g 0)) +
    ∑ j,β^(j.val+1) * (a j 0 + x * a j 1)
def stepWeight (t:Draws F m b) (w₀ w₁:Table F m) (x β:F):Table F m :=
  fun i => (w₀ i + x * w₁ i) + ∑ j,β^(j.val+1) * mleWeight (t j) i
theorem stepWeight_dot (t:Draws F m b) (w₀ w₁ u:Table F m) (x β:F) :
    dot (stepWeight t w₀ w₁ x β) u =
      (dot w₀ u + x * dot w₁ u) + ∑ j,β^(j.val+1) * dot (mleWeight (t j)) u:=by
  simp only [dot,stepWeight,add_mul,sum_add_distrib,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => β^(j.val+1) * (mleWeight (t j) i * u i))]
variable [CharP F 2]
theorem stepWire (t:Draws F m b) (w₀ w₁ u:Table F m) (σ:F)
    (a:Fin b→Fin 2→F) (g:Fin 2→F) (x β:F) :
    dot (stepWeight t w₀ w₁ x β) u=stepTarget σ a g x β ↔
    outgoing (stepMessage t w₀ w₁ σ a g) x β u:=by
  rw [stepWeight_dot,outgoing,in_characteristic_two,eq_comm]
  rfl
end
end ProjectedScalar
