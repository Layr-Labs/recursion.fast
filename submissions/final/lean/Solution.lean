import RecursionFast.Contract
import RecursionFast.Library.Trace
import ProjectedExecFinal

namespace RecursionFast.Challenge
open RecursionFast
open scoped NNReal

/-- The declared claim (rendered): the knowledge error, the completeness error, the verifier query
bound and the fuel `fuel_base + fuel_per_word · t` for an input tape of `t` words. -/
noncomputable def declared : Declared where
  ε := ((1 : ℝ≥0) / 340282366920938463463374607431768211456)
  δ := ((0 : ℝ≥0) / 1)
  qV := 16384
  fuel t := 281474976710656 + 65536 * t

/-- The submission (provided by the solution). -/
def submission : Submission := Lvm6.ProjectedWorker.Core.implementation

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission :=
  Lvm6.ProjectedWorker.Core.implementation_certified

end RecursionFast.Challenge
