/- Strict terminal proof bound of 51,199 bytes.
   Shape B has 43 lanes, fold [6, 4, 4], heights [26, 26, 24], queries [20, 14, 13], J₀ = 7.
   The graded sibling widths and fractional thresholds are checked by Lvm6Params17BS.
   The compact front is 12,857 bytes. Opening payloads have at most 38,342 bytes. -/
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



namespace Lvm6.CompactB

theorem strict50 (n : Nat) (h : SizeBC n) : n < 50 * 1024 := by
  have he : pzBC = 51199 := by decide
  have hle := h.2
  omega

end Lvm6.CompactB

namespace Lvm6.CombinedWire
open Lvm6.CompactB RecursionFast

theorem rejectAt50 (vk c : Digest) (π : Proof) (h : 50 * 1024 ≤ π.size) :
    VSBcompact vk c π = .ret false := by
  have hfalse : isSizeBC π.size = false := by
    apply decide_eq_false
    intro hs
    exact (Nat.not_lt.mpr h) (strict50 π.size hs)
  simp [VSBcompact, VSBcompactRaw, hfalse]

end Lvm6.CombinedWire

#print axioms Lvm6.CombinedWire.rejectAt50
#print axioms RecursionFast.Challenge.certified
