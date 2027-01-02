/-
  The challenge stub (organiser data; TRUSTED). `harness/evaluate.py` renders it with
  `harness/render-challenge.py` from the entry's `claim.json`; the entry supplies no stub.
  Everything except `submission` and `certified` is the declared claim (`Declared`,
  `Contract/Certificate.lean`): the knowledge error, the completeness error, the verifier query
  bound and the affine extractor fuel. A solution defines `submission` and proves `certified`; the
  comparator checks that it proves exactly this `certified` with `submission` its only changed
  definition (`declared` copied verbatim).
-/
import RecursionFast.Contract
import S2Submission
import S2LoweredDispatch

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

/-- The submission (provided by the solution). -/
def submission : Submission :=
  { Packed674.S2.Submission2L.submission2L with
    V := Lvm6.VTw.VwithS Packed674.S2.Verifier2L.fastDispatch2L }

/-- **The certificate against the rendered claim** (`Contract/Certificate.lean`). -/
theorem certified : CertificateR declared submission :=
  by
    unfold submission
    rw [Packed674.S2.Verifier2L.fastDispatch2L_eq]
    exact Packed674.S2.Submission2L.certified2L

end RecursionFast.Challenge
