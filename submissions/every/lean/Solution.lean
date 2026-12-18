/-
  The solution of the challenge (`harness/challenge/Challenge.lean.in`, rendered from this entry's
  `claim.json` by `harness/render-challenge.py`) for lvm6. Everything except `submission`,
  `certified` and the check `declared_eq` is the rendered stub, copied verbatim.

  The entry uses the three-level P17 proof with layer-major Merkle openings, stage 2 ("rider rounds":
  145,152-byte step proofs, the stage-2 transcript `vS2`).
-/
import RecursionFast.Contract
import SmallCapsTop2
import SmallCapsDescent2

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

/-- The submission: `Multiproof.SmallCapsX2.submissionLayered2`. -/
def submission : Submission := Multiproof.SmallCapsX2.submissionLayered2

/-- The rendered claim is `Lvm6.declared6`. -/
theorem declared_eq : declared = Lvm6.declared6 := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Multiproof.SmallCapsX2.layeredCertifiedOfEden2 Multiproof.SmallCapsX2.edenLayered2

end RecursionFast.Challenge
