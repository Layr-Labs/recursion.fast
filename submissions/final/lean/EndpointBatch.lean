import SharedBlock

namespace Packed674.Columns14.Internal
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm.E2T Lvm.ASM
open Polynomial Finset
open scoped ENNReal
set_option autoImplicit false
noncomputable section

/-- Coefficient zero carries the original opening. Coefficient one
    carries the endpoint, two through seven the groups, and eight
    through eleven the four lanes of the statement digest. -/
def batch (v : Nat → E2) (ρ : E2) := ∑ i ∈ range 12, ρ^i * v i

theorem batch_escape (v : Nat → E2) (bad : ¬ ∀ i < 12, v i = 0) :
    avgE (fun c => indE (powOK 4 c ∧ batch v (e2OfE c) = 0)) ≤ errG 4 11 := by
  let p : E2[X] := ∑ i ∈ range 12, C (v i) * X^i
  have hp : p ≠ 0 := by
    intro h
    apply bad
    intro i hi
    have hc := congrArg (AddMonoidAlgebra.coeff · i) h
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero, coeff_zero, Finset.sum_ite_eq, ite_eq_left (mem_range.mpr hi)] at hc
    exact hc
  have hd : p.natDegree ≤ 11 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  refine (avgE_mono fun c => indE_mono fun h => ⟨h.1, ?_⟩).trans
    (sampleG_escape (by decide : 4 ≤ 64) hp hd (by simp))
  rw [eval_zero,show p = ∑ i ∈ range 12, C (v i) * X^i from rfl,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h.2

theorem batch_price : ((1:ℕ) : ℝ≥0∞) * errG 4 11 + 0 ≤ εS :=
  errG_le_εS (by unfold grpEps epsS; norm_num)

def batchSpec {β : Type} [Finite β] {cand : List Ev → Set β}
    (hst : Stable cand) (hcard : ∀ h, (cand h).ncard ≤ 1) (v : β → Nat → E2) :
    Spec (e2Sample 4) (Doomed cand fun q => ∀ i < 12, v q i = 0)
      (fun ρ => Doomed cand fun q => batch (v q) ρ = 0) εS 0 0 :=
  doomE2SampleSpec hst hcard _ _ (errG 4 11)
    (fun q h => batch_escape (v q) h) batch_price

end
end Packed674.Columns14.Internal
