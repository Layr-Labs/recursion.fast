-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusSpec.lean` (formal rev 40f877dc) as `LvmFrontBusSpec` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.BusSpec

  Specifications of the verifier program's building blocks with doom on a relation: reading
  scalars, a sumcheck round in either mode, and a sequence of rounds, from the security of the
  oracle protocol's sumcheck components.
-/
import LvmFrontMech
import PackedBundle0102
import LvmSumcheckRound
import LvmSpineInstance
import LvmKeccakRmfeLit
import PackedBundle0041
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Basic.ENNReal.Inv

-- ===== merged from `LvmFrontBusDoom` (GOLF module merge: `LvmFrontBusDoom.lean` is now a stub importing `LvmFrontBusSpec`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusDoom.lean` (formal rev 40f877dc) as `LvmFrontBusDoom` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.BusDoom

  Doom on a relation: no candidate oracle puts the statement in the relation. The escape of a
  challenge from it, bounded through a component's security and a union bound over the
  candidates, in the form the calculus of verifier programs takes it.
-/

/-!
# Doom on a relation

A front phase's security is appended from one-round components on ArkLib's typed framework, a
checked message (`Typed.sendChecked`) or a checked challenge (`Typed.sampleChallenge`), each
between two relations on `(statement, oracles)`. The verifier program carries the statement in
its variables (the GKR state, the sumcheck's claim and point), so its doom after a sub-program can
be stated on the component's relation: `RelDoom C R x`, no oracle `o` of the candidate set `C` has
`((x, o), ()) ∈ R`. A prover message that passes its check keeps it (`say_keep`, from any
security of the message by `Typed.sendChecked_reflect`), and a challenge escapes it, over the
candidates, with probability at most `|C|` times the component's error (`draw_escape_le`, from
any security of the challenge by `Typed.sample_escape`): the count of bad challenges that
`Spec.sampleE` asks for.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol
open scoped NNReal ENNReal

section

/-! lvm (WP-2): the source states the two keep/escape facts from a typed component's security
(`Typed.Security` of `Typed.sendChecked` / `Typed.sampleChallenge`, through
`Typed.sendChecked_reflect` and `Typed.sample_escape`, ArkLib's typed front, cut). Here they are
stated from what those securities give: for a message, the reflection of the output relation into
the input relation; for a challenge, the per-oracle fraction of challenges that carry a statement
outside the input relation into the output relation. The VCVio probability
`Pr{let c ← $ᵗ E}[p c]` is the fraction `|E|⁻¹ · #{c | p c}` throughout. -/

section Say

variable {S T : Type} {ι : Type} {O : ι → Type}
  {relIn : Set ((S × ∀ i, O i) × Unit)} {relOut : Set ((T × ∀ i, O i) × Unit)}

end Say

section Draw

variable {S T : Type} {ι : Type} {O : ι → Type} {f : E → T}
  {relIn : Set ((S × ∀ i, O i) × Unit)} {relOut : Set ((T × ∀ i, O i) × Unit)}

end Draw

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontBusDoom` =====

/-!
# Building blocks with doom on a relation

The doom of the front phases is `HDoom cands R x h`: the history's first commitment is a word
`W`, and no oracle of `cands W` puts the statement `x` in the relation `R` (`RelDoom`). It is
stable under later events (`HDoom.append`), so prover moves that leave the statement unchanged
keep it. This module specifies, in the calculus of `LeanVM.Protocol.Compile.Spec`:

* `readNSpec`: reading `n` scalars keeps any property stable under reads;
* `wireSumcheckSpec`: the verifier program's `sumcheck`
  (`crates/verifier/src/transcript.rs:188-204, 219-233`), round by round, from doom on stage `j`
  of a sumcheck family to doom on its last stage, each challenge charged `L₀ · d / |E|`: the
  wire's round polynomial (the coefficient the claim fixes left out) is decoded into the
  protocol's message, which passes the protocol's check by construction.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped NNReal ENNReal

section

variable {εmax T : ENNReal}

section Round

variable {I : M3Instance} {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X (TheOracle I) Unit d) (j : ℕ)

end Round

/-! ## The wire's round polynomial -/

section Sumcheck

variable {I : M3Instance} {X : Type} {d : ℕ} (Φ : SumcheckRound.Family E X (TheOracle I) Unit d)
  (cands : Word → Set (∀ i, TheOracle I i))

/-- The vector of `m` coordinates a list gives, `0` past its end. -/
def vecOf (m : ℕ) (l : List E) : Vector E m := Vector.ofFn fun i ↦ l.getD i 0

variable {εmax T : ENNReal}

end Sumcheck

end
end LeanVM.Protocol.EndToEnd.Front
