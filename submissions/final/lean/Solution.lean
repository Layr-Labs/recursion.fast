/-
  The solution of the challenge (`harness/challenge/Challenge.lean.in`, rendered from this entry's
  `claim.json` by `harness/render-challenge.py`) for lvm6. Everything except `submission`,
  `certified` and the check `declared_eq` is the rendered stub, copied verbatim.

  `submission` is `Lvm6.CombinedCert.submissionCompact`: the witness-sending branch and the final SNARK
  branch `VScU3 VSBcompact` (version-3 headers, `MAGIC_B`: the pure-node final step's compact 3-level
  rate-jump Shape B with a quartic terminal combiner, a GF(2³²) code domain and pruned 228-bit truncated Merkle multiproofs, `lv = [0, 0, 0]`, `|π| = 76,217…76,808 B`,
  decided by `VSBcompact`; every other `S` proof: `VSc6` at `P17`) behind the guard `guard6`, run as the
  byte-level twin behind the kind test (`VwithS`); its extractor `extXU3C` decodes `P17` and compact
  Shape B (two signed children from the stack's stream slots 14 and 15).
-/
import RecursionFast.Contract
import CombinedDescent
import Subfield32Wire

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

/-- The submission: compact Shape-B (`P17` + pruned-multiproof 3-level `P17B`). -/
def submission : Submission := Lvm6.CombinedCert.submissionCompact

/-- The rendered claim is `Lvm6.XB.declared6B`. -/
theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.CombinedCert.certificate

end RecursionFast.Challenge
