/- Wave 3 `43L-ZeroQ-MCHG` (`26x25x23-MCHG-28/26/25/24B`, `340 B` wire / `344 B` raw 3-perm `B=64` com repacking +
   `W = h42` 16-plane Subfield32 + Front Diet + Dynamic-pL `tightExact` + `DirectDot8` `FBcBD`): M = 22 Zero-Midstate
   16:1 RMFE P17 + M = 22 sp_log = 13 Subfield32 Compact Shape B (43 lanes: 42F/1S, fold = [6, 4, 4], ht = [26, 25, 23],
   q = [21, 16, 14], tail = 0, J₀ = 8, height-graded MCHG-Merkle + zero-drift supermartingale, εIB = 2046·2^-139,
   2^-128 knowledge error). -/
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
