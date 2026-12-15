import RecursionFast.Contract
import Conditional180

/- Addressed 180, experimental. The certificate depends on an unproved
   knowledge statement for the succinct branch. The contract requires
   an unconditional theorem, so this entry cannot be scored. -/
namespace RecursionFast.Challenge
open RecursionFast
open scoped NNReal

/-- The declared claim (rendered): the knowledge error, the completeness error, the verifier query
bound and the fuel `fuel_base + fuel_per_word · t` for an input tape of `t` words. -/
noncomputable def declared : Declared where
  ε := ((1 : ℝ≥0) / 340282366920938463463374607431768211456)
  δ := ((0 : ℝ≥0) / 1)
  qV := 16384
  fuel t := 281474976710656 + 8192 * t

def submission : Submission := Lvm6.Terminal180.proposal

theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- Conditional only. OpenSoundness has not been established. -/
theorem certified (hS : Lvm6.Terminal180.OpenSoundness) : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.Terminal180.conditional hS

#check certified
#print axioms certified
end RecursionFast.Challenge
