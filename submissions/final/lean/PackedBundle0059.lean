import LvmCpAmbientStacking
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import LvmKeccakRmfeLit
import PackedBundle0041
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Operations
import RecursionFast.Library.Security
import RecursionFast.Contract.Relation
import PackedBundle0043

section ScopeLvmCpPowerBatching
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/PowerBatching.lean` (formal rev 40f877dc) as `LvmCpPowerBatching` for lvm (WP-2).
/-
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Derived-source notice:
Copyright (c) 2026 Leanth Contributors. All rights reserved.
-/

/-
  LeanVM.Protocol.ToCompPoly.PowerBatching

  Power batching of weighted claims, with exponents starting at zero.
-/

-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmTypedVEqPhasesXOff`, outside its import closure.)

/-!
# Power batching

A family of `J` values or tables is combined with powers `ρ^j`, starting at zero.
The difference polynomial has degree at most `J - 1`. A false singleton remains false
at every challenge, including zero. The empty family is handled separately.

Candidate for CompPoly: finite power combinations, their multilinear table pairing and
extension, and the finite-field root count. The values are fixed before the challenge is
chosen.

Derived from the zero-based scalar-batching results in Verified-zkEVM/leanth at
23929f8c922cd4461ab22dbfaa6520f3ad23a3b2, by Aristotle (Harmonic), Stefano Rocca and
Elias Judin: `Leanth/ProofSystem/ZeroCheck.lean:670-697`, `scalarBatch_rejection` and
`scalarBatch_eq_zero`. The current API takes separate actual and claimed values, exposes the
difference polynomial, and includes the empty case. `Leanth/ProofSystem/Stacking.lean:779-804`
uses positive powers in `BatchedAccepts` and `batchPoly`; that distinct convention has an
additional automatic root at zero and a `J` bound.

-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R] {J μ : ℕ}

/-- A finite power combination, with coefficient zero weighted by one. -/
def powerBatch (a : Fin J → R) (ρ : R) : R := ∑ j : Fin J, a j * ρ ^ j.val

/-- The polynomial whose coefficients are the differences of the individual claims. -/
noncomputable def batchDifference (a v : Fin J → R) : Polynomial R :=
  ∑ j : Fin J, Polynomial.monomial j.val (a j - v j)

/-- The coefficient at index `j` is precisely the difference of claim `j`. -/
theorem coeff_batchDifference (a v : Fin J → R) (j : Fin J) :
    (batchDifference a v).coeff j.val = a j - v j := by
  classical
  simp only [batchDifference, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A false component makes the difference polynomial nonzero. -/
theorem batchDifference_ne_zero (a v : Fin J → R) (h : ∃ j, a j ≠ v j) :
    batchDifference a v ≠ 0 := by
  obtain ⟨j, hj⟩ := h
  intro hp
  have hc := coeff_batchDifference a v j
  rw [hp, Polynomial.coeff_zero] at hc
  exact hj (sub_eq_zero.mp hc.symm)

/-- Evaluation of the difference polynomial is the difference of the two batches. -/
theorem eval_batchDifference (a v : Fin J → R) (ρ : R) :
    (batchDifference a v).eval ρ = powerBatch a ρ - powerBatch v ρ := by
  simp [batchDifference, powerBatch, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.sum_sub_distrib]

/-- The zero polynomial convention makes the same natural-degree bound valid when `J = 0`. -/
theorem natDegree_batchDifference_le (a v : Fin J → R) :
    (batchDifference a v).natDegree ≤ J - 1 := by
  unfold batchDifference
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (Polynomial.natDegree_monomial_le (a j - v j)).trans (by have := j.isLt; omega)

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At most `J - 1` challenges make a false family appear true after power batching. -/
theorem card_false_batch_le (a v : Fin J → F) (h : ∃ j, a j ≠ v j) :
    (Finset.univ.filter fun ρ ↦ powerBatch a ρ = powerBatch v ρ).card ≤ J - 1 := by
  have hp := batchDifference_ne_zero a v h
  calc
    _ ≤ (batchDifference a v).roots.toFinset.card := by
      apply Finset.card_le_card
      intro ρ hρ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact (eval_batchDifference a v ρ).trans
        (sub_eq_zero.mpr (Finset.mem_filter.mp hρ).2)
    _ ≤ (batchDifference a v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (batchDifference a v).natDegree := Polynomial.card_roots' _
    _ ≤ J - 1 := natDegree_batchDifference_le a v

end FiniteField

end
end LeanVM.Protocol

end ScopeLvmCpPowerBatching

section ScopeLvmWhirCounting
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean` (formal rev 40f877dc) as `LvmWhirCounting` for lvm (WP-7).
/-
  LeanVM.Protocol.ToArkLib.Whir.Counting

  Small counts for a round-by-round soundness analysis: independent queries landing in a set, a
  union bound over a list, power batching of a nonzero discrepancy, and agreement of two distinct
  low-degree polynomials. Candidate for ArkLib.
-/

/-!
# Counting lemmas for WHIR

Count forms of the elementary steps of the proof of Annex B, `thm:rbr`, of the leanVM
specification (leanVM `127510d1`, `doc/leanvm/body/b-polynomial-commitment-scheme.tex`):

* `card_forall_mem`, `card_forall_mem_fin`: the query step. Of the `|ι|^t` query vectors
  `x : Fin t → ι`, exactly `|A|^t` land in `A` at every query, the count behind the error
  `(1 - γ)^t` when `A` is the agreement set of a far word.
* `card_filter_exists_le`: the union bound over a finite list, used for the batching and fold
  challenges with one bad set per list member.
* `card_powerBatch_eq_zero_le`: the batching step. A discrepancy vector `d : Fin J → F` that is
  not identically zero has `Σ_t λ^t d_t = 0` at at most `J - 1` values `λ`, from
  `card_false_batch_le` of `LeanVM.Protocol.ToCompPoly.PowerBatching`.
* `card_polyEval_eq_le`, `card_quadratic_eq_le`: the fold step's sumcheck part. Two distinct
  coefficient vectors of length `d + 1` agree as polynomials at at most `d` points; for degree
  `2` in Horner form `c₀ + x (c₁ + x c₂)`, at at most `2` points. The sumcheck round's message
  form is `LeanVM.Protocol.SumcheckRound.card_filter_evaluate_eq_le`.
-/

namespace LeanVM.Protocol.Whir

open Finset

section

/-! ## Polynomial agreement -/

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Batching count.** A discrepancy vector `d : Fin J → F` that is not identically zero has
`Σ_t d_t λ^t = 0` at at most `J - 1` values of `λ`. -/
theorem card_powerBatch_eq_zero_le {J : ℕ} (d : Fin J → F) (h : ∃ t, d t ≠ 0) :
    (univ.filter fun l : F ↦ ∑ t : Fin J, d t * l ^ t.val = 0).card ≤ J - 1 := by
  have := card_false_batch_le d 0 (by simpa using h)
  simpa [powerBatch] using this

/-- **Low-degree agreement count.** Two distinct coefficient vectors of length `d + 1` give
polynomials agreeing at at most `d` points. -/
theorem card_polyEval_eq_le {d : ℕ} (c c' : Fin (d + 1) → F) (hne : c ≠ c') :
    (univ.filter fun x : F ↦ ∑ i : Fin (d + 1), c i * x ^ i.val =
        ∑ i : Fin (d + 1), c' i * x ^ i.val).card ≤ d := by
  have h : ∃ i, c i ≠ c' i := by
    by_contra hall
    exact hne (funext fun i ↦ not_not.mp fun hi ↦ hall ⟨i, hi⟩)
  have hb := card_false_batch_le c c' h
  simp only [powerBatch, Nat.add_sub_cancel] at hb
  refine le_of_eq_of_le ?_ hb
  congr 1

end Field

end
end LeanVM.Protocol.Whir

end ScopeLvmWhirCounting

section ScopeLvmDslProg
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/Prog.lean` (formal rev 40f877dc) as `LvmDslProg` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.Prog

  The interactive-oracle reading of the verifier language of `Statement.LeanVmVerifier`: histories
  of prover messages, challenges and committed words, and the round-by-round certificate whose
  escape probabilities the random-oracle theorem sums.
-/

/-!
# The interactive reading of the verifier language

The language (`VerifierProgram`, its five operations, and the compiled reading `runProof` on a proof
with a hash function) is defined with the verifier, in `Statement.LeanVmVerifier` (Part 2). This
module gives the second reading of the same programs: a public-coin protocol in which the prover
sends field elements and whole matrices (`Word`s), and the verifier draws uniform challenges and
reads rows of the matrices directly. A run is a history (`List Ev`).

Soundness is stated on the interactive reading by a *doom certificate* (`Cert`): a predicate
`D` on histories ("the prover has lost") that prover moves keep, that the verdict refutes, and
that each *group* of challenges (the maximal run of samples and openings between two prover
moves) leaves with probability at most `ε` (`esc`). This is round-by-round soundness
([CCHLRR19]) with the challenges between two prover messages taken together, the form in which
a run of squeezes with no absorb in between (the query positions of a WHIR level) has its
escape probability. The random-oracle theorem turns a certificate into a bound on the compiled
verifier.

## Conventions

* A committed matrix is a `Word`: position `p` holds the row `word (p % 2^height)`, the reading
  the Merkle path gives a position (its low `height` bits pick the leaf,
  `crates/verifier/src/merkle.rs:30-35`).
* A history records a commitment with its shape and word, an opening with the rows the words
  give (`answer`); `Reachable P h` says `h` is a run of `P` with every opening answered from the
  words committed before it, and every committed word well shaped.
* The nonce of a proof of work is not recorded: no interactive reading depends on it.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

section

namespace VerifierProgram

variable {α β γ : Type}

@[simp] theorem pure_eq (a : α) : (pure a : VerifierProgram α) = ret a := rfl

@[simp] theorem bind_eq (p : VerifierProgram α) (f : α → VerifierProgram β) : p >>= f = p.bind
    f := rfl

@[simp] theorem ret_bind (a : α) (f : α → VerifierProgram β) : (ret a).bind f = f a := rfl

theorem bind_ret (p : VerifierProgram α) : p.bind ret = p := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind b k ih => simp only [bind, ih]
  | commit h w k ih => simp only [bind, ih]
  | query i ps k ih => simp only [bind, ih]

theorem bind_assoc (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind b k ih => simp only [bind, ih]
  | commit h w k ih => simp only [bind, ih]
  | query i ps k ih => simp only [bind, ih]

instance : LawfulMonad VerifierProgram := LawfulMonad.mk'
  (id_map := fun p ↦ bind_ret p)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := fun p f g ↦ bind_assoc p f g)

end VerifierProgram

-- lvm (WP-2): leanVM's `Fintype Digest` and `Fintype KeccakState` instances (random-oracle side,
-- they need `Fintype UInt64`, absent at the contract's pins) are not ported.

/-! ## The interactive reading -/

-- `Word`, a committed matrix (the row at each position), is the statement's
-- (`Statement/Prover/Script.lean`).

/-- Every row of a word has `width` entries. -/
def WellShaped (width : ℕ) (word : Word) : Prop := ∀ p, (word p).length = width

/-- An event of an interactive run. -/
inductive Ev where
  /-- The prover sent the scalar `x`. -/
  | read (x : E)
  /-- The verifier drew the challenge `c`. -/
  | sample (c : E)
  /-- The prover passed (or skipped) a proof of work of `bits` bits. -/
  | grind (bits : ℕ)
  /-- The prover committed `word`, a matrix of `2^height` rows of `width` words. -/
  | commit (height width : ℕ) (word : Word)
  /-- The verifier opened rows and read `rows`. -/
  | query (rows : List (List K))

/-- The commitments of a history, in order, with their shapes. -/
def commits : List Ev → List (ℕ × ℕ × Word)
  | [] => []
  | Ev.commit h w word :: es => (h, w, word) :: commits es
  | _ :: es => commits es

/-- The rows the `i`-th commitment of `h` holds at `positions`, if there is such a commitment. -/
def answer (h : List Ev) (i : ℕ) (positions : List ℕ) : Option (List (List K)) :=
  (commits h)[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)

namespace VerifierProgram

variable {α : Type}

/-- The program after a history: follow the events, each of the kind the program expects. -/
def after : VerifierProgram α → List Ev → Option (VerifierProgram α)
  | p, [] => some p
  | read k, Ev.read x :: es => (k x).after es
  | sample k, Ev.sample c :: es => (k c).after es
  | grind b k, Ev.grind b' :: es => if b = b' then k.after es else none
  | commit h w k, Ev.commit h' w' _ :: es => if h = h' ∧ w = w' then k.after es else none
  | query _ _ k, Ev.query rows :: es => (k rows).after es
  | _, _ :: _ => none

/-- The interactive runs of a program: every prover move the program expects, every challenge,
every well-shaped commitment, and every opening answered from the words committed so far. -/
inductive Reachable (P : VerifierProgram α) : List Ev → Prop where
  | nil : Reachable P []
  | read {h k} (x : E) : Reachable P h → P.after h = some (read k) →
      Reachable P (h ++ [Ev.read x])
  | sample {h k} (c : E) : Reachable P h → P.after h = some (sample k) →
      Reachable P (h ++ [Ev.sample c])
  | grind {h b k} : Reachable P h → P.after h = some (grind b k) →
      Reachable P (h ++ [Ev.grind b])
  | commit {h ht w k} (word : Word) : Reachable P h → P.after h = some (commit ht w k) →
      WellShaped w word → Reachable P (h ++ [Ev.commit ht w word])
  | query {h i ps k rows} : Reachable P h → P.after h = some (query i ps k) →
      answer h i ps = some rows → Reachable P (h ++ [Ev.query rows])

end VerifierProgram

/-- A history ends with a prover move (or is empty): the points at which a group of challenges
can start. -/
def Boundary : List Ev → Prop
  | [] => True
  | h => match h.getLast? with
    | some (Ev.read _) => True
    | some (Ev.grind _) => True
    | some (Ev.commit _ _ _) => True
    | _ => False

/-- The proof-of-work bits of the move that ends a history, `0` if it ends otherwise. -/
def grindBits (h : List Ev) : ℕ :=
  match h.getLast? with
  | some (Ev.grind b) => b
  | _ => 0

/-- The escape probability of a group: from history `h` at program `p`, the probability over
the group's uniform challenges that the run reaches the next prover move, or the verdict,
outside the doom predicate `D`. Openings answer from the words of `h`; an opening of a missing
commitment, and a rejection, escape nothing. -/
noncomputable def esc (D : List Ev → Prop) : List Ev → VerifierProgram Bool → ENNReal
  | h, VerifierProgram.sample k
      => (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc D (h ++ [Ev.sample c]) (k c)
  | h, VerifierProgram.query i ps k => match answer h i ps with
    | some rows => esc D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, VerifierProgram.fail => 0
  | _, VerifierProgram.ret false => 0
  | h, _ => by classical exact if D h then 0 else 1

end
end LeanVM.Protocol.Compile

end ScopeLvmDslProg

section ScopeLvmCompile
-- WP-5 (FS). New for lvm (BLUEPRINT §2.2, §7.3): the Fiat–Shamir compilation of a verifier
-- program onto the contract's oracle, the first-preimage reading of committed words, and the
-- specification extractor.

-- ===== merged from `LvmProg` (GOLF module merge: `LvmProg.lean` is now a stub importing `LvmCompile`) =====
section
-- WP-5 (FS), reconciled at the PB merge (INT-1, BLUEPRINT §11 A15). This module only re-exports
-- WP-2's canonical definitions: `LeanVM.Parameters.K`/`E` (`LvmFields`), `instFintypeK`
-- (`LvmFieldFacts`), `VerifierProgram`, `bind` (`LvmDsl`) and `Word`, `WellShaped`, `Ev`, `commits`,
-- `answer`, `after`, `Reachable`, `Boundary`, `grindBits`, `esc`, `Cert` (`LvmDslProg`). The FS
-- compiler's modules import this one; nothing is declared here.

end
-- ===== end of `LvmProg` =====

/-!
# The compiled verifier (`compile P` of BLUEPRINT §7.3)

A **scheme** (`Scheme`) fixes the statement type, the interactive program `P x` of each statement,
the statement's bytes in the seed, the proof's header parser, the executable statement check, the cap
level of each commitment shape, the constant first query `q₀`, and the byte decoders of `E`
scalars, `K` words and challenges (with the uniformity of the challenge map, `chal_sum`).

**The compiled verifier** `S.V c π` (BLUEPRINT §2.2, generic in the program):

* parse the header `x` of `π` (`hdr`), check `ok c x` natively; ask `q₀` (answer `a₀`), then the
  seed `a₀ ‖ enc x` (answer: the state `st₀`);
* run `P x` on the body with a state `st` and a buffer `buf` of absorbed-but-unsqueezed bytes:
  a `read` takes `rw n` bytes of the body into `buf` (the `n`-th read of the run; 24 by default; lvm2 E2F:
  `runW` carries `n`, `trun` reads it off the history, `nReads`); a `commit` takes the cap (`2^c` digests,
  `c = capOf height width`) into `buf` and records it; a `sample` asks `st ‖ buf` (one query per
  challenge: the answer is the new state, its first 24 bytes the challenge, `chal`) and empties
  `buf`; a `query` opens each position from the body: the leaf's bytes (the row's last `occ`
  words, `Scheme.occ`; the words before them read as zero) are a leaf query, each
  sibling a node query `left ‖ right` (the position's bit at the level choosing the side), and the
  last answer must be the cap node above the position; `ret b` accepts iff `b` and the body is used
  up exactly; `fail` and `grind` (no proofs of work) reject;
* every Fiat–Shamir query is checked against `queryCap` before it is asked.

**The first-preimage reading** (`wordOf L ci`): the row at a position is read from the log by
walking down from the cap node over the *first* entry whose answer is the node (`findA`), taking
the half of a 64-byte query the position's bit names, then the first entry whose answer is the
leaf digest: its query's bytes are the leaf, read as the row by `padRow`; a missing entry reads as the empty byte
string (an erasure). Under no bad event (`LvmLog`) the reading of a cap absorbed into a query of
the log never changes when the log grows (`LvmForest`), and agrees with every Merkle opening the
verifier accepts.

**`trun`** runs the same program on a log and returns the interactive history it follows, words
read by `wordOf`; **`Ex ext`**, the specification extractor, runs it on the final log and applies
the certificate's extraction map (`KCert.ext`). It rebuilds each Fiat–Shamir query exactly
(state ‖ message from `π`) and looks the whole query up (BLUEPRINT A4).

`LengthRule` (BLUEPRINT §2.2, A8/R0) is recorded for the extractor program; the compiler theorem
does not need it: a log entry is classified by the program, never by its length.
-/

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof  -- INT-1: WP-2's DSL also has a `Proof`; here it is `RecursionFast.Proof`
open scoped NNReal
open Multiproof.TruncatedMerkle

/-- Byte strings. -/
abbrev Bytes : Type := List UInt8

/-- The bytes of a query. -/
def qb (q : ByteArray) : Bytes := q.data.toList

/-- The query of a byte string. -/
def toQ (b : Bytes) : ByteArray := ⟨b.toArray⟩

@[simp] theorem qb_toQ (b : Bytes) : qb (toQ b) = b := by simp [qb, toQ]

@[simp] theorem size_toQ (b : Bytes) : (toQ b).size = b.length := by
  simp [toQ, ByteArray.size]

/-- The digest of the first 32 bytes of a byte string (zero-padded). -/
def dg (b : Bytes) : Digest := Vector.ofFn fun i => b.getD i 0

/-- The 32-byte window of a query at offset `k`. -/
def win (q : ByteArray) (k : ℕ) : Digest := dg ((qb q).drop k)

/-- A row of `w` words from consecutive 8-byte blocks. -/
def rowOf (dec : Bytes → K) (w : ℕ) (b : Bytes) : List K :=
  (List.range w).map fun i => dec ((b.drop (8 * i)).take 8)

/-- A row of `wd` words from a leaf that carries only the row's last `min oc wd` words (consecutive
8-byte blocks of `b`): the words before them read as zero. -/
def padRowOf (dec : Bytes → K) (wd oc : ℕ) (b : Bytes) : List K :=
  List.replicate (wd - min oc wd) 0 ++ rowOf dec (min oc wd) b

/-- A leaf that carries the whole row is the row. -/
theorem padRowOf_full (dec : Bytes → K) {wd oc : ℕ} (h : wd ≤ oc) (b : Bytes) :
    padRowOf dec wd oc b = rowOf dec wd b := by
  rw [padRowOf, Nat.min_eq_right h, Nat.sub_self, List.replicate_zero, List.nil_append]

/-- A commitment as the compiled verifier holds it: height, width, cap level, cap nodes. -/
structure CapI where
  /-- `2^ht` rows. -/
  ht : ℕ
  /-- `wd` words per row. -/
  wd : ℕ
  /-- The cap is level `lv`: `2^lv` nodes. -/
  lv : ℕ
  /-- The cap nodes. -/
  cap : List Digest

/-- **A scheme**: the data the compiler needs besides the program. -/
structure Scheme where
  /-- The statements of the interactive proof. -/
  Stmt : Type
  /-- The interactive program of each statement. -/
  P : Stmt → VerifierProgram Bool
  /-- The statement's bytes in the seed query. -/
  enc : Stmt → Bytes
  enc_inj : Function.Injective enc
  /-- The proof's header and body. -/
  hdr : Proof → Option (Stmt × Bytes)
  /-- The executable check of the contract statement against the header. -/
  ok : Digest → Stmt → Bool
  /-- The cap level of a commitment of `2^height` rows of `width` words. -/
  capOf : ℕ → ℕ → ℕ
  /-- The first query. -/
  q0 : Bytes
  q0_short : q0.length < 32
  /-- 24 bytes as a scalar. -/
  decE : Bytes → E
  /-- 8 bytes as a word. -/
  decK : Bytes → K
  /-- The challenge of an answer. -/
  chal : Digest → E
  /-- Uniform answers give uniform challenges: every challenge has `2^64` answers. -/
  chal_sum : ∀ f : E → ℝ≥0, ∑ a : Digest, f (chal a) = 2 ^ 64 * ∑ c : E, f c
  /-- The occupied words of a commitment of `2^height` rows of `width` words: a leaf carries only
  the row's last `min (occ height width) width` words, and the verifier reads the others as zero
  (the prover leaves them empty). By default every leaf carries its whole row. -/
  occ : ℕ → ℕ → ℕ := fun _ w => w
  /-- **The width of the `n`-th read** of a run (lvm2 E2F: S2GF reads 24-B `E` scalars, 16-B `E2` scalars and
  8-B nonces): a static function of the read's index, which the history determines (`nReads`). The read
  takes `rw n` bytes of the body and decodes them with `decE` (`eOfBytes` zero-pads: 8 B is a `K` word in lane
  0, 16 B two words in lanes 0–1). By default every read takes 24 bytes. -/
  rw : ℕ → ℕ := fun _ => 24
  /-- Every read takes at least one byte (an empty message reads openings only). -/
  rw_pos : ∀ n, 0 < rw n := by intro _; decide
  /-- H3: **the read widths of a statement's run** (`rw` at every statement by default). The compiled verifier, the
  replay and the extractor run the program of the statement `x` at `S.atS x`, the scheme whose widths are `rwX x`'s
  (`rw` when `none`, the default); a scheme that keeps the default runs every statement at `rw` (`atS_eq`). -/
  rwX : Stmt → Option (ℕ → ℕ) := fun _ => none

namespace Scheme

variable (S : Scheme)

/-- H3: the widths of the statement `x`'s run: `rwX x`'s (at least one byte), or `rw`. -/
def rwAt (x : S.Stmt) : ℕ → ℕ :=
  match S.rwX x with
  | none => S.rw
  | some r => fun n => max 1 (r n)

theorem rwAt_pos (x : S.Stmt) (n : ℕ) : 0 < S.rwAt x n := by
  unfold rwAt
  cases S.rwX x with
  | none => exact S.rw_pos n
  | some r => exact Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- H3: **the scheme a statement's run uses**: `S` with the statement's read widths. -/
def atS (x : S.Stmt) : Scheme := { S with rw := S.rwAt x, rw_pos := S.rwAt_pos x }

/-- A scheme whose statements keep the default widths runs every statement at itself (definitionally). -/
theorem atS_eq (h : S.rwX = fun _ => none) (x : S.Stmt) : S.atS x = S := by
  cases S with
  | mk Stmt P enc enc_inj hdr ok capOf q0 q0_short decE decK chal chal_sum occ rw rw_pos rwX =>
    simp only at h; subst h; rfl

section AtS
variable (x : S.Stmt)
end AtS

end Scheme

namespace OProgFacts

variable {α β : Type}

end OProgFacts

namespace Scheme

variable (S : Scheme)

end Scheme

end Lvm.FS

end ScopeLvmCompile
