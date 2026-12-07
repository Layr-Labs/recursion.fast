/-
  The solution of the challenge (`harness/challenge/Challenge.lean.in`, rendered from this entry's
  `claim.json` by `harness/render-challenge.py`) for lvm6. Everything except `submission`,
  `certified` and the check `declared_eq` is the rendered stub, copied verbatim.

  `submission` is `Lvm6.Cert.submissionB Lvm6.V.VSBdeployed` (module `Lvm6CertB`): the witness-sending branch and the
  final SNARK branch `VScU3` (version-3 headers, `MAGIC_B`: the pure-node final step's shape B, decided by the
  computable `VSBdeployed`; every other `S` proof: today's `VSc6` at `P17`) behind the guard `guard6`, run as the
  byte-level twin behind the kind test (`VwithS`); its extractor `extXU3` decodes `P17` and shape B (two signed
  children from the stack's stream slots 14 and 15). `certified` is `Lvm6.VB.certifiedFinalB` along
  `VSBdeployed_VSB` (`Lvm6.Cert.certifiedB_of_eq`).
-/
import RecursionFast.Contract
import Lvm6CertB
import Lvm6VBFin
import Lvm6VTwBDep

namespace RecursionFast.Challenge
open RecursionFast
open scoped NNReal

/-- The declared claim (rendered): the knowledge error, the completeness error, the verifier query
bound and the fuel `fuel_base + fuel_per_word · t` for an input tape of `t` words. -/
noncomputable def declared : Declared where
  ε := ((1 : ℝ≥0) / 340282366920938463463374607431768211456)
  δ := ((0 : ℝ≥0) / 1)
  qV := 16384
  fuel t := 140737488355328 + 8192 * t

/-- The submission: `Lvm6.Cert.submissionB` at the deployed shape-B decision. -/
def submission : Submission := Lvm6.Cert.submissionB Lvm6.V.VSBdeployed

/-- The rendered claim is `Lvm6.declared6`. -/
theorem declared_eq : declared = Lvm6.declared6 := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.Cert.certifiedB_of_eq Lvm6.VB.VSBdeployed_VSB Lvm6.VB.hBoff Lvm6.VB.hqB Lvm6.VB.obligL1

end RecursionFast.Challenge
