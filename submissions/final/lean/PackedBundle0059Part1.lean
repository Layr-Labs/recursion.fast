import LvmKeccakRmfeLit
import PackedBundle0041
import PackedBundle0059
import LvmCpAmbientStacking

section ScopeLvmClaims
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Claims.lean` (formal rev 40f877dc),
-- with, from `Protocol/Verifier/Claims.lean`, `ColumnClaim.stackClaim` (lines 36-39) and the
-- `AllRet` machinery (lines 109-187), and, from `Statement/LeanVmVerifier.lean`, `ringSwitchClaim`
-- (lines 1974-1978), as `LvmClaims` for lvm (WP-2). The rest of `Verifier/Claims` (the claim-list
-- form of the leanISA verifier, `buildLayout_ok`, ...) is leanISA-specific and not ported.

-- (GOLF2: 6 declarations that `certified` does not use moved verbatim to `LvmMPMidTOff`, outside its import closure.)

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics LeanVM.Protocol.Compile

section

/-! ## Every value a program returns -/

namespace Claims

end Claims

end

end LeanVM.Protocol.Verifier

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Protocol.Verifier

section

/-- The cube point of index `x` on `μ` coordinates, bit `0` first, with coordinates `0`/`1`
in `E`. -/
def boolPoint (μ x : ℕ) : List E :=
  (List.range μ).map fun i ↦ if x.testBit i then 1 else 0

end
end LeanVM.Protocol.EndToEnd

end ScopeLvmClaims

section ScopeLvmWhirSumcheck
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Sumcheck.lean` (formal rev 40f877dc) as `LvmWhirSumcheck` for lvm (WP-7; base: WP-2's 4.34.1 port, branch lvm/PB-whir).
/-
  LeanVM.Protocol.Whir.Sound.Sumcheck

  Weighted claims about messages on a cube, multiaffine weight functions on lists of field
  elements, and the sumcheck step of WHIR's round-by-round soundness: binding the first
  coordinate of a violated claim at a challenge keeps it violated except at two challenges.
-/

/-!
# Weighted claims and the sumcheck step

The deployed verifier (`LeanVM.Protocol.Verifier.verifyWhir`, a transcription of
`verify_whir`, `crates/verifier/src/whir.rs:141-265` at leanVM `40f877dc`) holds its weights as
functions `List E → E`, evaluated at points of the remaining variables (`GluedClaim.weightAt`,
`evaluate_basis`), and its running claim as a value. This module gives these the meaning of Annex B
(`doc/leanvm/body/b-polynomial-commitment-scheme.tex`, Theorem `thm:rbr`):

* `bitsL p` is the cube point `p : Fin n → Bool` as a list of `0`/`1` elements of `E`, coordinate
  `0` first.
* `IsMultiaffine n Φ`: on lists of length `n`, `Φ` is affine in each coordinate. This is what the
  sumcheck needs of a weight: its extension in one variable at a time.
* `claimSum Φ g`: the inner product of the weight `Φ` with a message `g` whose variables are split
  into `m` *lane* variables (rows of an interleaved word, bound first) and `κ` *message* variables:
  `Σ_u Σ_x Φ(u ++ x)·g(u, x)`. A claim `(Φ, σ)` holds of `g` when `claimSum Φ g = σ`.
* `foldRows s g`: the message with its first lane variable bound to `s`,
  `(1 − s)·g(0, ·) + s·g(1, ·)`, the decoded form of folding an interleaved word.

The sumcheck step (`card_sumcheck_bad_le`): if `g` violates `(Φ, σ)` and the prover's round
polynomial `h = [c₀, c₁, c₂]` satisfies `h(0) + h(1) = σ`, then at most `2` challenges `s` give
`h(s) = claimSum Φ(s, ·) (foldRows s g)`, i.e. let the folded message satisfy the folded claim
`(Φ(s, ·), h(s))`. The honest round polynomial `H` of `g` is quadratic (`honest`), has
`H(0) + H(1) = claimSum Φ g` and `H(s) = claimSum Φ(s, ·) (foldRows s g)`, so it differs from `h`,
and two distinct quadratics agree at at most two points.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

section

/-! ## Multiaffine weights -/

/-- `Φ` is affine in each coordinate on lists of length `n`. -/
def IsMultiaffine (n : ℕ) (Φ : List E → E) : Prop :=
  ∀ l : List E, l.length = n → ∀ k < n, ∀ X : E,
    Φ (l.set k X) = (1 - X) * Φ (l.set k 0) + X * Φ (l.set k 1)

namespace IsMultiaffine

variable {n : ℕ} {Φ Ψ : List E → E}

end IsMultiaffine

section Honest

variable {m κ : ℕ} (Φ : List E → E) (g : (Fin (m + 1) → Bool) → (Fin κ → Bool) → E)

end Honest

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirSumcheck
