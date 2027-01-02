-- Modified by the submitting authors to select the two-tree submission and its certificate.
/- Two-tree Step H + H-PQ2 submission (`Lvm6.StepH.Seam.submissionStepH`). -/
import RecursionFast.Contract
import StepHSeam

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

/-- The submission: two-tree Step H (`Lvm6.StepH.Seam.submissionStepH`). -/
def submission : Submission := Lvm6.StepH.Seam.submissionStepH

/-- The rendered claim is `Lvm6.XB.declared6B`. -/
theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.StepH.Seam.certifiedStepH

end RecursionFast.Challenge
