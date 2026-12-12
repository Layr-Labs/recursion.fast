/-
  The solution of the challenge (`harness/challenge/Challenge.lean.in`, rendered from this entry's
  `claim.json` by `harness/render-challenge.py`) for lvm6. Everything except `submission`,
  `certified` and the check `declared_eq` is the rendered stub, copied verbatim.

  `submission` is `Lvm6.CompactB.T24U.submissionT24U`: PR #78's entry with the depth-24 tree GKR (T24) in the
  recursive node. Its step verifier is `VSD`: `VScU3T24` (the T24 child verifier `VSc24N` and the compact Shape B
  final step `VSBcompact24`) on the compiled-in T24 instance (layout and class table `Lvm6Data24*`), behind the
  start-up flag (the 11 T24 guard conjuncts, `capInB24`, `regChkB24`), run as the byte-level twin behind the kind
  test (`VwithS`); its extractor `extXT24` decodes T24 children and compact Shape B. The certificate
  `certifiedT24U` is PR #78's `certifiedCompactG` at T24, by cases on the deployed runtime flag.
-/
import RecursionFast.Contract
import T24UCert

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

/-- The submission: PR #78 with the T24 recursive node. -/
def submission : Submission := Lvm6.CompactB.T24U.submissionT24U

/-- The rendered claim is `Lvm6.XB.declared6B`. -/
theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.CompactB.T24U.certifiedT24U

end RecursionFast.Challenge
