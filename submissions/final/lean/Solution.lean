/- Wave 6+7A `A3b-W6+7A` (`M = 21` / `M_32 = 22` `GF(2^32)` direct stack + `D = 4, S = 6` `MITM-TOP` 3-layer Keccak +
   `Direct-Frob-SP + Merged-W-Frob` + `21`-rd folded wiring + `Pure-Leaf_16` `0x04` `Q_leaf` + `open-before-lam` +
   `CANON-RETRO` + `PHI-DISJ-E1` + `CSUM-RECOVER` + `gFold = 16` + `Dynamic-pL` + `DirectDot8` `FBcBD`):
   `P17` (`0x02`) + `Pure-Leaf_16` (`0x04`) + Compact Shape B (`0x03`, `64` `u32`-lanes = `256 B` L0,
   `W = h31` `13` planes, `fold = [6, 4, 4]`, `ht = [26, 25, 24]`, `q = [21, 17, 14]`, `tail = 0`, `J₀ = 5`,
   MCHG-Merkle `28/26/25/24/23 B` + `H_C` + Coupled`(d, d+1)` + `L_rat`, `εIB = 2046·2^-139`, `2^-128` knowledge error). -/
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
