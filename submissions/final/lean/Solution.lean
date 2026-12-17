/- Unified 2-format submission (`0x03` Step-16 `1-SP` + `0x02` 3-mode 4-ary `VInner4`):
   * Step-16 `1-SP` (`0x03`, `T0-3L-S6D4-Mid`, `M_32 = 21`, `κs = 12`, `S = 6, D = 4` `eqMask29`, `W-9-PLANES`,
     `ht = [25, 24, 24]`, `q = [22, 17, 13]`, DIET-Wire v2 + MCHG-Merkle + `DirectDot7`),
   * Steps 1..15 `VInner4` (`0x02`, 4-ary `lv = 6`, `ht = [22, 20]`, `fold = [7, 5]`, `κ = [14, 9]`, `q = [27, 20]`,
     3 modes: `Leaf4` `b = 0` + Step-2 `Pure4` `b = 1` + Steps-3..15 `Pure4` `b = 2`),
   * Unified joint supermartingale `μUnified` (`≤ 2^-128` at BOTH `logCap = 2^96` and `logCap = 2^120`),
     unified XRAM extractor `extXFinal` (`≤ 2^20` stmts, `fuel = 2^48 + 8192·t`). -/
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

/-- The submission: unified 2-format Step-16 `1-SP` (`0x03`) + 3-mode `VInner4` (`0x02`). -/
def submission : Submission := Lvm6.CombinedCert.submissionCompact

/-- The rendered claim is `Lvm6.XB.declared6B`. -/
theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.CombinedCert.certifiedCompact

end RecursionFast.Challenge
