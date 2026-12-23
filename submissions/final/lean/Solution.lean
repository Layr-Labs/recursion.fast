/- H-PQ2: shape B with the PQ last WHIR level (FORMAT-HPQ2), its decoder's back half
   `fill ; bld ; descPQ x2PD`, with CN-BLD's builder `bld = scan ; wr ; mat`. -/
import RecursionFast.Contract
import HPQ2VS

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

/-- The submission: H-PQ2 (`Lvm6.Whir.PQ.VS.submissionHPQ2`). -/
def submission : Submission := Lvm6.Whir.PQ.VS.submissionHPQ2

/-- The rendered claim is `Lvm6.XB.declared6B`. -/
theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission := by
  rw [declared_eq]
  exact Lvm6.Whir.PQ.VS.certifiedHPQ2

end RecursionFast.Challenge
