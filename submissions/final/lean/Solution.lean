/- EV544-C5-232221: M = 22 Zero-Midstate 16:1 RMFE P17 (EV-KING-544) + M = 22 sp_log = 13
   Subfield32 Compact Shape B (60 lanes, fold = [6, 4, 4], ht = [23, 22, 21], R = [7, 10, 13],
   q = [31, 22, 17], NO B_ONEFOLD, bipartite 224-bit Merkle, εIB = 2047·2^-139, 2^-128 knowledge error). -/
import RecursionFast.Contract
import CombinedCert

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

/-- The submission: compact Shape-B (`M = 22` P17 fallback + pruned-multiproof 3-level `P17B`). -/
def submission : Submission := Lvm6.CombinedCert.submissionCompact

/-- The rendered claim is `Lvm6.XB.declared6B`. -/
theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.CombinedCert.certifiedCompact

end RecursionFast.Challenge
