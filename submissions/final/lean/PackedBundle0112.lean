import LvmWhirWeights
import LvmFrontMech
import PackedBundle0102
import PackedBundle0059

section ScopeLvmKeccakRounds
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Rounds.lean` (formal rev 40f877dc) as `LvmKeccakRounds` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Rounds

  Sumcheck rounds of the verifier program as specifications over doom "no candidate is alive":
  the round polynomial's reads, Schwartz–Zippel for its challenge, the plain rounds
  (`sumcheck … none`) and the equality-mode rounds of `keccakPackRounds`.
-/

/-!
# Sumcheck rounds as specifications

A sumcheck is stated for a family `F q acc` of claims, one per candidate `q` and per list `acc`
of challenges drawn so far: the running claim should be `F q acc`. The family is a valid
sumcheck family when, for each `acc`, `x ↦ F q (acc ++ [x])` is a polynomial of degree `d`
(`PolyLE`) and splits `F q acc` as the round's check reads it.

* `sz_escape`: two distinct polynomials of degree `d` agree at `d` points at most:
  `avgE [p(c) = q(c)] ≤ d/|E|` (`errE d`).
* `roundSpec`: the reads of `sumcheckRoundPoly` keep doom and return a message that passes
  the round's check (`RoundSplit`, by construction: the derived coefficient).
* `sumcheckSpec` (plain rounds, `crates/verifier/src/transcript.rs:219-233`): from doom of
  `claim = F q acc`, to doom
  of `final = F q (acc ++ point)`; each challenge escapes at `L₀ · d/|E|`.
* `packSpec` (`keccakPackRounds`, `crates/verifier/src/keccak.rs:152-161`): the equality-mode
  rounds, the value
  scaled by `1 + r + c` each round: from doom of `value = scale · F q acc` to doom of
  `value' = scale' · F q (acc ++ point)`; each challenge escapes at `L₀ · (d + 1)/|E|`, the
  scale `1 + r + c` adding a root.

A candidate alive after a round's message is one whose message is its true round polynomial;
the check then makes the claim before the message true, which is the contrapositive the reads
need.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Polynomial
open scoped ENNReal

section

/-! ## Schwartz–Zippel -/

/-- The error of a degree-`d` check: `d/|E|`. -/
noncomputable def errE (d : ℕ) : ℝ≥0∞ := d * (Fintype.card E : ℝ≥0∞)⁻¹

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

variable [Finite β] {L₀ : ℕ}

end
end LeanVM.Protocol.KeccakGkr

end ScopeLvmKeccakRounds

section ScopeLvmWhirFolds
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Folds.lean` (formal rev 40f877dc) as `LvmWhirFolds` for
-- lvm (WP-7). Changed: `foldRoundsSpec` reads the invariant on a view `V` of the commitments (lvm: the opening's
-- `viewC`; leanVM: `id`).
/-
  LeanVM.Protocol.Whir.Sound.Folds

  The specification of a WHIR level's fold rounds: the invariant `A(i, j)` (every member of the
  list of the level's oracle folded by its first `j` challenges violates the running claim) is
  kept by each round except at `2·L + 2^(ℓ−j)·E_mca` challenges.
-/

-- ===== merged from `LvmWhirEscape` (GOLF module merge: `LvmWhirEscape.lean` is now a stub importing `LvmWhirFolds`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Escape.lean` (formal rev 40f877dc) as `LvmWhirEscape`
-- for lvm (WP-7). Changed for the unique-decoding regime: the out-of-domain separation (`oodVal`, `OodSep`,
-- `card_oodSep_bad_le` and its helpers) and the three-term glue are cut with the step; `QueryGood`/`exists_agreeSet`
-- become `QueryGoodUd`/`exists_agreeSet_ud`, whose one candidate comes from the list bound (`card ≤ 1`) instead of
-- the out-of-domain answer; new: `mem_iList_of_close`, `FinViol` (the final level's doom after the residual) and
-- `exists_agreeSet_finViol`. The batching sums, `viol_of_close` and the final level's step are leanVM's.
/-
  LeanVM.Protocol.Whir.Sound.Escape

  The escape counts of a WHIR level interface in the unique-decoding regime: the query positions
  catch the one candidate of the next oracle's list unless they all land in an agreement set of
  fewer than `A` columns; and the level's batching challenge `λ` keeps every list member violating
  the glued claim except at `t·L` values (`t` on the final level, no list).
-/

/-!
# Escapes at the level interface

Annex B of the leanVM specification (leanVM `127510d14c98ade4e8a97646c44fa7f1ff5e752d`,
`doc/leanvm/body/b-polynomial-commitment-scheme.tex`), proof of Theorem `thm:rbr`, "Query
message" and "Batching challenge", for lvm's order of messages (`whirLevelsUd`): commitment of the
next oracle `O'`, the query positions, `λ`, the openings, the query intro polynomial. The level's
claims are glued with powers of `λ`: the running claim with `λ⁰`, the `t` consistency claims with
`λ^(1+q)`. On the final level the residual `f` is sent instead of `O'`. There is no out-of-domain
step: in the unique-decoding regime the next list has at most one member (`listMax = 1`).

* `QueryGoodUd`: after positions `qs`, every member `V` of the next list violates the running
  claim or the consistency claim at some queried column. `exists_agreeSet_ud`: under the doom
  before the positions and a list of at most one member, there is a set `A` of at most `thr − 1`
  columns such that positions breaking `QueryGoodUd` all lie in `A`: the one candidate `V*`
  either is close to the folded word, then it violates the running claim by the doom, or agrees
  with it on fewer than `thr` columns.
* `card_glue_bad_le_final`: a nonzero discrepancy polynomial of degree `t` in `λ` has at most `t`
  roots (the glue of a mid level and of the final level alike).
* The final level: `exists_agreeSet_final`, and `FinViol P C Φ σ G` (the residual `G` violates the
  running claim, or its encoding is not in the list of the folded word `C`), which the doom of every
  member implies (`finViol_of_viol`) and which suffices for the query step
  (`exists_agreeSet_finViol`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset CompPoly
  CMlPolynomialEval

section

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirEscape` =====

-- ===== merged from `LvmWhirState` (GOLF module merge: `LvmWhirState.lean` is now a stub importing `LvmWhirFolds`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/State.lean` (formal rev 40f877dc) as `LvmWhirState` for
-- lvm (WP-7). Cut: `glue_two` (the out-of-domain glue).
/-
  LeanVM.Protocol.Whir.Sound.State

  The meaning of the WHIR verifier's running state: the running weight it owes at the terminal
  point (`runW`), the shape of its round polynomial, the effect of a fold and of gluing a level's
  claims, and the lane oracles the committed words define.
-/

/-!
# The running state of `verify_whir`

`LeanVM.Protocol.Verifier.WhirState` (`verify_whir`'s locals `running_target`, `running_quad`,
`folds`, `glued`, leanVM `40f877dc`, `crates/verifier/src/whir.rs:141-265`) holds the running
claim as a target value and a list of glued claims whose weights are only evaluated at the
terminal point. This module reads it as a
weighted claim:

* `runW w ℓ₀ s x`: the running weight at the point `x` of the remaining variables. It is literally
  the terminal check's `weight` at `x = tail_folds`: the opening weight `w` at the rotated point
  `(folds ++ x)[ℓ₀:] ++ (folds ++ x)[:ℓ₀]`, plus each glued claim's scalar times its weight at
  `folds[fold_start:] ++ x`.
* `runW_fold`: a fold challenge `c` binds the first remaining variable,
  `runW (s with folds ++ [c]) x = runW s (c :: x)`; `isMultiaffine_runW`: the running weight is
  multiaffine in the remaining variables.
* `QuadOK quad σ`: the round polynomial has three coefficients and `q(0) + q(1) = σ`, which
  `sumcheckRoundPoly 3 σ none` guarantees by construction (`quadOK_roundPoly`).
* `glue`: gluing claims adds their weights with the powers of `λ` to the running weight and their
  values to the target, and keeps `QuadOK` (`glue_one`; lvm glues one claim per level).
* `laneO i cs`: the lane oracle of commitment `i` of the commitments `cs`: lane `j` of column `v`
  is entry `j` of the reversed leaf (level `0`, `row.reverse.map ofK`) or of the leaf regrouped
  into `E` (deeper levels, `ext_row`). `enforcedSum_eq`: the verifier's `enforcedSum` of the
  opened rows is `Σ_q λ^q c[x_q]` with `c` the oracle folded by the level's challenges.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset

section

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirState` =====

-- ===== merged from `LvmWhirGeneric` (GOLF module merge: `LvmWhirGeneric.lean` is now a stub importing `LvmWhirFolds`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Generic.lean` (formal rev 40f877dc) as `LvmWhirGeneric` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Generic

  Specifications of the verifier's prover moves for doom predicates that are functions of the
  commitments of the history: scalars, round polynomials, proofs of work and commitments keep
  them.
-/

/-!
# Moves under a commitment invariant

The WHIR doom predicates (`LeanVM.Protocol.Whir.Sound.Level`) depend on a history only through
its commitments (the oracles' words) and on values the program carries (its state, the
challenges). A scalar, a proof of work, a sample and an opening commit nothing, so such a
predicate is kept by every move but a commitment, where the new word is appended.

* `readInv`, `readNInv`, `roundPolyInv`: scalars and the round polynomial
  `sumcheckRoundPoly 3 σ none` keep the invariant; the round polynomial comes out in the form
  `QuadOK q σ`.
* `grindInv`: a proof of work keeps it, the follower's lead discounted by `2^-b`.
* `commitInv`: a commitment appends its word.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

section

variable {εmax T : ENNReal}

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirGeneric` =====

/-!
# The fold rounds

`foldRounds ℓ s []` (`LeanVM.Protocol.Verifier.foldRounds`, `verify_whir`'s inner loop,
`crates/verifier/src/whir.rs:158-165` at leanVM `40f877dc`)
samples a challenge `c`, moves the running claim to `q(c)` and reads the next round polynomial.

`FoldInv` is the doom of the design note's `A(i, j)`, together with the bookkeeping the step needs:
the state has `pre + j` folds, `j ≤ ℓ`, the level's code has `κ = μ − pre − ℓ` message variables,
the glued claims are well formed (`GluedOK`), the round polynomial sums to the target
(`QuadOK`), and every member of the list of the level's oracle `laneO i cs` folded by the level's
`j` challenges (`foldsN lf`, `ℓ − j` lanes left) violates the running claim
`(runW w ℓ₀ s, s.target)`.

* `card_foldBad_le_eFold`: one round's escape count, `2·listMax + 2^(ℓ−j−1)·mcaMax`
  (`card_foldStep_bad_le`), at most `eFold P ℓ · |E|`.
* `foldRoundsSpec`: the rounds keep `FoldInv` with lead `eFold P ℓ` (the first round's escape;
  the later rounds' are smaller), and return in `FoldInv` with all `ℓ` challenges.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

section

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ)

variable {μ ℓ₀ w i P ℓ pre}

variable (μ ℓ₀ w i P ℓ pre)

end

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirFolds
