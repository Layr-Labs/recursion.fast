import LvmKeccakSpec
import CompPoly.Fields.Binary.BF64.Basic
import CompPoly.Fields.Binary.BF64.Reduce
import CompPoly.Fields.Binary.BF64.Impl
import CompPoly.Fields.Binary.BF64.Ext3
import CompPoly.Fields.Extension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

section BroadPackedBundle0039
section ScopeLvmFields
-- Ported from leanVM `formal/Statement/Field.lean` (formal rev 40f877dc) as `LvmFields` for lvm (WP-2).








-- (GOLF2: 15 declarations that `certified` does not use moved verbatim to `LvmM3MidOff`, outside its import closure.)

/-!
# The fields

`K = GF(2^64)`, `E = GF(2^192)` and the generator `g` of leanVM (specification §2,
`doc/leanvm/body/02-vm-specification.tex:6-12`), on CompPoly's computable carriers:

```text
K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)      CompPoly's BF64
E = K[y]/(y^3 + y + 1)                       CompPoly's BF64.Ext3
g = x                                        a generator of K^× (order 2^64 - 1)
```

`K` wraps a `BitVec 64` whose bit `i` is the coefficient of `x^i`; `E` is a `Vector K 3` whose
limb `i` is the coefficient of `y^i`. Natural-number casts follow characteristic two
(`2 : K = 0`); wire words go through `K.ofBits`. Then the field encodings of Keccak
(`crates/verifier/src/field.rs` and `hash.rs`, read at `../leanvm-rev`): a lane as a `K` word, a
`K` word as bytes, and a digest as two `E` elements.
-/

section

namespace LeanVM.Parameters

open CompPoly.Extension

/-- `K = GF(2^64)`, CompPoly's `BF64`. -/
abbrev K : Type := BF64

/-- Decode a polynomial-basis word, reducing its integer representation modulo `2^64`.
This is a wire encoding, distinct from the characteristic-two natural-number cast. -/
def K.ofBits (n : ℕ) : K := BF64.ofBitVec (BitVec.ofNat 64 n)

/-- Decide equality through bit coordinates, keeping kernel comparisons of computed words
free of the dependent transport introduced by the upstream derived instance. -/
instance instDecidableEqK : DecidableEq K := fun a b ↦
  decidable_of_iff (a.toBitVec = b.toBitVec) BF64.toBitVec_injective.eq_iff

/-- `E = K[y]/(y^3 + y + 1)`, CompPoly's `BF64.Ext3`. -/
abbrev E : Type := BF64.Ext3

/-- The embedding `K ↪ E` as the `y^0` limb; it is `algebraMap K E` by `rfl`. -/
abbrev ofK (a : K) : E := Ext.ofBase a

/-- Limb `i` of a word: the coefficient of `y^i`. -/
abbrev E.limb (x : E) (i : Fin 3) : K := Ext.coeff x i

/-- The word `c0 + c1·y + c2·y²`. -/
def E.ofLimbs (c0 c1 c2 : K) : E := Ext.ofVector #v[c0, c1, c2]

/-- A word lies in `K`: its `y` and `y²` limbs are zero. -/
def IsInK (x : E) : Prop := x.limb 1 = 0 ∧ x.limb 2 = 0

/-- A canonical 128-bit word: its `y²` limb is zero. -/
def IsCanonical128 (x : E) : Prop := x.limb 2 = 0

instance : DecidablePred IsInK :=
  fun x ↦ inferInstanceAs (Decidable (x.limb 1 = 0 ∧ x.limb 2 = 0))

instance : DecidablePred IsCanonical128 :=
  fun x ↦ inferInstanceAs (Decidable (x.limb 2 = 0))

/-- `g = x`, the word `0x2` (`crates/primitives/src/field/gf2_64.rs:26`, `F64::G = F64(2)`;
`crates/verifier/src/field.rs:114`, `GEN = E::new(2, 0, 0)`). Its order `2^64 - 1` is proved
(`orderOf_g`), not assumed. -/
def g : K := K.ofBits 0x2

/-- Exponent addressing: index `i` is the address `g ^ i`. -/
abbrev addressOfIndex (i : ℕ) : K := g ^ i

/-- A `K` word from a 64-bit lane: bit `i` of the lane is the coefficient of `x^i`. -/
def K.ofLane (w : UInt64) : K := BF64.ofBitVec w.toBitVec

/-- The 64-bit lane of a `K` word (`K`'s word, `field.rs:56`). -/
def K.lane (a : K) : UInt64 := ⟨a.toBitVec⟩

end LeanVM.Parameters

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics

end LeanVM.Protocol.KeccakHash

/-! ### The duplex sponge

The Fiat-Shamir sponge of the leanVM verifier and of LeanDA's membership challenges, the Rust's
(`crates/verifier/src/transcript.rs:17-75`, `Sponge`; the prover's `crates/fiat_shamir/src/lib.rs`):
a duplex over a permutation `π` of the Keccak state (deployed: Keccak-f[1600]) in overwrite mode,
the rate lanes `0..16`, the capacity lanes `16..25`, and up to four absorbed scalars waiting, each
with a tag, `1` for a scalar the prover sent (`DS_OBSERVE`) and `4` for a proof-of-work nonce
(`DS_POW_NONCE`). A permutation writes waiting scalar `i` over lanes `4i..4i+4` (its three limbs,
then its tag), zeroes the rest of the rate, keeps the capacity, and empties the queue; absorbing a
fifth scalar permutes the four waiting first. The sponge starts at `π` of the IV's and the public
input's words, the other lanes zero (`Sponge::new`, `transcript.rs:34-46`). -/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics

section Duplex

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

end Duplex

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

/-- `E::new(n, 0, 0)`: the 64-bit word `n` in limb `0` (`field.rs:117-119`). -/
def eOfNat (n : ℕ) : E := ofK (K.ofBits n)

/-- `GEN = E::new(2, 0, 0)`, the generator `x` whose powers index the bytecode and the memory
(`field.rs:114`): `g` in limb `0`. -/
def gen : E := eOfNat 2

end LeanVM.Protocol.Verifier

end

end ScopeLvmFields

section ScopeLvmDsl
-- Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (formal rev 40f877dc), Part 2 without
-- the compiled reading (lines 164-295; `VerifierProgramState`, `climb`, `openOne`, `openAll`,
-- `openPhase`, `run`, `runProof` cut: they are the duplex/Merkle reading, which lvm replaces by a
-- hash chain over the contract oracle), and `formal/Statement/Prover/Script.lean` (the prover's
-- language), as `LvmDsl` for lvm (WP-2).



section

/-! # Part 2: the transcript

The verifier touches the proof through five operations of its `Transcript`
(`crates/verifier/src/transcript.rs:77-217`): `next_scalar`, `sample`, `grind_check`, a root read
as two scalars, and `merkle`. It computes everything else from their results; `VerifierProgram α`
is the free monad over them, run (`run`, `runProof`) as the deployed non-interactive verifier: the
challenges squeezed out of a duplex sponge and the rows authenticated by Merkle paths.

The sponge is the duplex of `Field.lean` (`Sponge`, `absorb`, `squeeze`, `seedInput`), over
Keccak-f[1600] in the deployed verifier. Merkle openings come from a separate channel that the
sponge does not absorb: each query's opening is its position, the leaf's words, hashed as bytes,
then one sibling per level, the position's bit at the level choosing the side.

The proof is the Rust verifier's `Proof` (`transcript.rs:9-15`): the scalar stream, and the Merkle
openings grouped in phases, one phase per opened commitment, each query's opening (`MerklePath`,
`crates/verifier/src/merkle.rs:17-25`: position, leaf, siblings) in the order the verifier samples
the queries; the proof's wire encoding (`wire.rs`, a compression layer formalized in `lean_vm`)
needs the phases. A phase is checked as `Transcript::merkle` checks it (`transcript.rs:153-186`):
its shape, then its positions, then its roots.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- The verifier language: a program returns a value of type `α` after reading scalars,
sampling challenges, checking proofs of work, reading commitments and opening rows, or fails. -/
inductive VerifierProgram (α : Type) : Type where
  /-- Return `a`. -/
  | ret (a : α)
  /-- Reject. -/
  | fail
  /-- Read the next prover scalar, absorbed into the sponge (`next_scalar`). -/
  | read (k : E → VerifierProgram α)
  /-- Sample a challenge, squeezed from the sponge (`sample`). -/
  | sample (k : E → VerifierProgram α)
  /-- Check a proof of work of `bits` bits, the nonce read and absorbed (`grind_check`). -/
  | grind (bits : ℕ) (k : VerifierProgram α)
  /-- Read a Merkle root as two scalars (`Digest::from_halves` of `next_scalars(2)`), the committed
  matrix being `2^height` rows of `width` words. -/
  | commit (height width : ℕ) (k : VerifierProgram α)
  /-- Open rows of the `i`-th commitment at `positions`, each with its authentication path
  (`merkle`); continue with the rows. -/
  | query (i : ℕ) (positions : List ℕ) (k : List (List K) → VerifierProgram α)

namespace VerifierProgram

variable {α β γ : Type}

/-- Sequencing. -/
def bind : VerifierProgram α → (α → VerifierProgram β) → VerifierProgram β
  | ret a, f => f a
  | fail, _ => fail
  | read k, f => read fun x ↦ (k x).bind f
  | sample k, f => sample fun x ↦ (k x).bind f
  | grind b k, f => grind b (k.bind f)
  | commit h w k, f => commit h w (k.bind f)
  | query i ps k, f => query i ps fun r ↦ (k r).bind f

instance : Monad VerifierProgram where
  pure := ret
  bind := bind

/-- Read one prover scalar. -/
def readScalar : VerifierProgram E := read ret

/-- Read `n` prover scalars, in order. -/
def readScalars : ℕ → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← readScalar
    let xs ← readScalars n
    return x :: xs

/-- Sample one challenge. -/
def sampleChallenge : VerifierProgram E := sample ret

/-- Sample `n` challenges, in order. -/
def sampleChallenges : ℕ → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleChallenge
    let xs ← sampleChallenges n
    return x :: xs

/-- Check a proof of work of `bits` bits. -/
def grindProofOfWork (bits : ℕ) : VerifierProgram Unit := grind bits (ret ())

/-- Read a commitment to a matrix of `2^height` rows of `width` words. -/
def readCommitment (height width : ℕ) : VerifierProgram Unit := commit height width (ret ())

/-- Open rows of the `i`-th commitment. -/
def queryOpenings (i : ℕ) (positions : List ℕ) : VerifierProgram (List (List K)) := query i
    positions ret

/-- Reject unless `c` holds (`require`, `lib.rs:115-117`). -/
def require (c : Prop) [Decidable c] : VerifierProgram Unit := if c then ret () else fail

end VerifierProgram

/-- Byte strings, the hash's inputs. -/
abbrev Bytes : Type := List UInt8

/-! ## Proofs and the run -/

/-- The proof-of-work predicate on the challenge sampled after the nonce: at `bits = 0` the nonce
is `0`; otherwise the low `bits` bits of the challenge's first limb are zero
(`Transcript::grind_check`, `transcript.rs:135-151`). -/
def powOk (bits : ℕ) (nonce challenge : E) : Bool :=
  if bits = 0 then decide (nonce.limb 0 = 0 ∧ nonce.limb 1 = 0 ∧ nonce.limb 2 = 0)
  else decide ((challenge.limb 0).lane.toNat % 2 ^ bits = 0)

/-- One Merkle opening (`MerklePath`, `crates/verifier/src/merkle.rs:17-25`): the position it
opens, the leaf's words and the siblings from the leaf up. -/
structure Opening where
  /-- The position of the leaf (`leaf_index`). -/
  leafIndex : ℕ
  /-- The leaf's words. -/
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest

/-- A proof (`Proof`, `crates/verifier/src/transcript.rs:9-15`): the scalar stream, and the Merkle
openings, one phase per commitment opened, each query's opening in the order the verifier samples
the queries. -/
structure Proof where
  /-- The scalars the prover sends, in order. -/
  stream : List E
  /-- The Merkle openings, one list per phase, in order. -/
  openings : List (List Opening)

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

/-- A committed matrix: the row at each position; one of `2^height` rows is read at its first
`2^height` positions (`Transcript::merkle`, `crates/verifier/src/transcript.rs:157-186`). -/
abbrev Word : Type := ℕ → List K

end LeanVM.Protocol.Compile

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- An honest prover as a program of its own moves. -/
inductive Script (α : Type) : Type where
  /-- Stop with a value. -/
  | ret (a : α)
  /-- Send the scalar `x`. -/
  | send (x : E) (k : Script α)
  /-- Receive a challenge. -/
  | sample (k : E → Script α)
  /-- Pass a proof of work. -/
  | grind (k : Script α)
  /-- Commit a matrix. -/
  | commit (word : Word) (k : Script α)
  /-- Receive the opened rows. -/
  | query (k : List (List K) → Script α)

namespace Script

variable {α β : Type}

/-- Sequencing. -/
def bind : Script α → (α → Script β) → Script β
  | ret a, f => f a
  | send x k, f => send x (k.bind f)
  | sample k, f => sample fun c ↦ (k c).bind f
  | grind k, f => grind (k.bind f)
  | commit w k, f => commit w (k.bind f)
  | query k, f => query fun r ↦ (k r).bind f

instance : Monad Script where
  pure := ret
  bind := bind

/-- Send one scalar. -/
def sendE (x : E) : Script Unit := send x (ret ())

/-- Send a list of scalars, in order. -/
def sendList : List E → Script Unit
  | [] => ret ()
  | x :: xs => send x (sendList xs)

/-- Receive one challenge. -/
def sampleE : Script E := sample ret

/-- Receive `n` challenges, in order. -/
def sampleN : ℕ → Script (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleE
    let xs ← sampleN n
    return x :: xs

/-- Pass a proof of work. -/
def grindS : Script Unit := grind (ret ())

/-- Commit a matrix. -/
def commitS (word : Word) : Script Unit := commit word (ret ())

/-- Receive opened rows. -/
def queryS : Script (List (List K)) := query ret

/-- **The script `S` beside the verifier's program `P`**: `S`'s moves, ending in `P`'s result,
which `P` computes from them; `default` where they are not `P`'s, which an honest script never
meets. A phase's prover hands the next phase the verifier's own values (claims, points). -/
def alongside {α : Type} [Inhabited α] : VerifierProgram α → Script β → Script α
  | .ret a, _ => ret a
  | .read k, send x S => send x (alongside (k x) S)
  | .sample k, sample S => sample fun c ↦ alongside (k c) (S c)
  | .grind _ k, grind S => grind (alongside k S)
  | .commit _ _ k, commit w S => commit w (alongside k S)
  | .query _ _ k, query S => query fun rows ↦ alongside (k rows) (S rows)
  | _, _ => ret default

end Script

/-! ## A sumcheck prover -/

/-- The coefficients the wire carries, as the verifier's `sumcheckRoundPoly` rebuilds them: all but
the linear one in plain mode (`none`), all but the constant one in equality mode (`some r`). -/
def wire : Option E → List E → List E
  | none, c => c.headD 0 :: c.drop 2
  | some _, c => c.drop 1

/-- **A stateful sumcheck prover**: per round the coefficients `round st` (constant first) on the
wire in the round's mode, then the challenge `c`, the state becoming `fold st c`; the challenges
in order, and the last state. -/
def sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    List (Option E) → σ → Script (List E × σ)
  | [], st => .ret ([], st)
  | mode :: modes, st =>
    (Script.sendList (wire mode (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
      (sumcheckBy round fold modes (fold st c)).bind fun r ↦ .ret (c :: r.1, r.2)

end LeanVM.Prover

end

end ScopeLvmDsl

section ScopeLvmFieldFacts
-- Ported from leanVM `formal/lean_vm/LeanVM/Parameters/Field.lean` (formal rev 40f877dc) as `LvmFieldFacts` for lvm (WP-2).
/-
  LeanVM.Parameters.Field

  Lemmas about the fields `K = GF(2^64)` and `E = GF(2^192)` of `Statement.Field`: the limb
  view of `E` and its arithmetic.
-/





-- (GOLF2: 7 declarations that `certified` does not use moved verbatim to `LvmM3MidOff`, outside its import closure.)

/-!
# The fields `K` and `E`

The moduli and the
limb order are transcribed from specification §2, `doc/leanvm/body/02-vm-specification.tex:6-8`
at leanVM pin `127510d14c98ade4e8a97646c44fa7f1ff5e752d`, and are exactly CompPoly's `BF64` and
`BF64.Ext3` at pin `572f997390aa4fc131ef30b1186fa1dcf292ca10`:

```text
K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)      BF64.basePoly_eq, BF64.basePoly_irreducible
E = K[y]/(y^3 + y + 1),  |E| = 2^192         BF64.ext3Params_poly, BF64.ext3Poly_irreducible
```

`K` wraps a `BitVec 64` whose bit `i` is the coefficient of `x^i`
(`crates/primitives/src/field/gf2_64.rs:16-19`, `F64`); `E` is a `Vector K 3` whose limb `i` is
the coefficient of `y^i`. The definitions are in `Statement.Field`, abbreviations or one-line
definitions over those CompPoly declarations; this module proves lemmas about them. The limb
arithmetic under "Load-bearing lemmas" (`add_limbs`,
`mul_limbs`, the `K`-word lemmas) is what the opcode tables read their result
coordinates with: a sum is bitwise `XOR` limb by limb, a product is the twelve limb products
folded by `y^3 = y + 1`.

## Wrong readings excluded

* `CompPoly.Fields.Binary.Tower` presents `GF(2^64)` with a different bit encoding; it is never
  used.
* Natural-number casts follow characteristic two: `2 : K = 0`. Wire words use
  `K.ofBits`; `K.ofBits 2` is `x` (bit 1).
* `ofK a` occupies the `y^0` limb only. "`x ∈ K`" is the predicate `IsInK`; a canonical 128-bit
  word, the cell shape `KECCAK` reads and writes, is `IsCanonical128`.

## Computability and the module system

The section is ``d so that definitions unfold downstream. From a `module` file, the
kernel reduces `K` arithmetic, `E.ofLimbs`, `E.limb`, and the two predicates on literal words
(`decide +kernel`), which is why `E.ofLimbs` is a literal vector. It does not reduce CompPoly's
`Ext.ofFn`, hence not `ofK`, `y`, `+`, `*`, or `DecidableEq E`: core's `Array.ofFn` is not
``d, and a `module` importer sees only exposed bodies. Executable checks of those go
through compiled evaluation (`guard` under `meta import`), and any later-layer plan to decide an
execution by `decide` depends on CompPoly or core lifting this.

## Clean's field interface

Clean's `FiniteField K` is `instFiniteFieldK` in `LeanVM.Parameters.CleanField`.
Clean now uses Lean's module system. The Clean bridge is a separate module, keeping the field carrier independent of that
interface for the Semantics layer.
-/

namespace LeanVM.Parameters

section

open CompPoly.Extension

/-! ## The fields -/

/-- A proof-only enumeration of `K`; executable code uses its explicit bit coordinates. -/
noncomputable instance instFintypeK : Fintype K := Fintype.ofFinite K

/-- The adjoined root `y` of `y^3 + y + 1`. -/
def y : E := BF64.ext3Gen

/-- The defining relation of `E`: `y^3 = y + 1`. -/
theorem y_pow_three : y ^ 3 = y + 1 := BF64.ext3Gen_pow_three

/-- Hexadecimal rendering `E(0x<c2><c1><c0>)`. -/
instance : ToString E :=
  ⟨fun x ↦
    let hi := (x.limb 2).toBitVec.toHex
    let mid := (x.limb 1).toBitVec.toHex
    let lo := (x.limb 0).toBitVec.toHex
    s!"E(0x{hi}{mid}{lo})"⟩

/-! ## Load-bearing lemmas -/

/-- Words with the same limbs are equal. -/
theorem E.ext {x z : E} (h : ∀ i, x.limb i = z.limb i) : x = z := Ext.ext h

/-- The limbs of `E.ofLimbs c0 c1 c2` are `c0, c1, c2`. -/
@[simp] theorem limb_ofLimbs (c0 c1 c2 : K) (i : Fin 3) :
    (E.ofLimbs c0 c1 c2).limb i = ![c0, c1, c2] i := by
  fin_cases i <;> rfl

/-- `ofK a` has `a` in limb `0` and zero elsewhere. -/
@[simp] theorem limb_ofK (a : K) (i : Fin 3) :
    (ofK a).limb i = if (i : ℕ) = 0 then a else 0 :=
  Ext.coeff_ofBase (P := BF64.ext3Params) a i

/-- `ofK` is injective. -/
theorem ofK_injective : Function.Injective ofK := by
  intro a b h
  simpa using congrArg (fun z : E ↦ z.limb 0) h

/-- Every word is its limbs in the basis `1, y, y²`. -/
theorem E.eq_sum_limbs (x : E) :
    x = ofK (x.limb 0) + ofK (x.limb 1) * y + ofK (x.limb 2) * y ^ 2 := by
  apply Ext.toQuot_injective
  have hx : Ext.toQuot x = ∑ i : Fin 3,
      algebraMap K (AdjoinRoot BF64.ext3Params.poly) (x.limb i) *
        Ext.rt BF64.ext3Params ^ (i : ℕ) := rfl
  rw [hx, Fin.sum_univ_three]
  simp [y]

/-- `E.ofLimbs c0 c1 c2 = c0 + c1·y + c2·y²`. -/
theorem ofLimbs_eq (c0 c1 c2 : K) :
    E.ofLimbs c0 c1 c2 = ofK c0 + ofK c1 * y + ofK c2 * y ^ 2 := by
  conv_lhs => rw [E.eq_sum_limbs (E.ofLimbs c0 c1 c2)]
  simp

/-- Rebuilding a word from its limbs is the identity. -/
theorem ofLimbs_limb (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) (x.limb 2) = x :=
  E.ext fun i ↦ by fin_cases i <;> simp

/-- `IsInK` is exactly the image of `ofK`. -/
theorem isInK_iff (x : E) : IsInK x ↔ ∃ a, x = ofK a := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨x.limb 0, E.ext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨by simp, by simp⟩

/-- Limb `i` of a sum is the sum of the limbs (CompPoly's `Ext.coeff_add`). -/
theorem limb_add (x z : E) (i : Fin 3) : (x + z).limb i = x.limb i + z.limb i :=
  Ext.coeff_add x z i

/-- Limb `i` of the zero word is zero. -/
theorem limb_zero (i : Fin 3) : (0 : E).limb i = 0 :=
  Ext.coeff_zero (P := BF64.ext3Params) i

/-- `ofK` preserves sums: it is `algebraMap K E`. -/
theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add (algebraMap K E) a b

/-- `ofK` preserves products: it is `algebraMap K E`. -/
theorem ofK_mul (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul (algebraMap K E) a b

end
end LeanVM.Parameters

end ScopeLvmFieldFacts
end BroadPackedBundle0039

section BroadLvmVCore
-- Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (formal rev 40f877dc), the generic part
-- of Part 3 (the verifier), as `LvmVCore` for lvm (WP-2). Kept: verifier arithmetic, constants,
-- placements, forms, flushes (lines 402-708), the table and bus-layout structures (919-940,
-- 972-1056), and the generic phases: sumcheck rounds, the grand-product GKR and bus balance, the
-- table sumcheck, the WHIR opening, Keccak by GKR, ring switching (1126-1902). Cut (leanISA): the
-- instruction tables (710-918), `tables` and what reads it (942-970, 1057-1125), and the leanVM
-- verifier proper with its seed (1903-2089). See docs/lvm/stages/WP-2.md.



-- ===== merged from `LvmVParams` (GOLF module merge: `LvmVParams.lean` is now a stub importing `LvmVCore`) =====
section
-- Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (formal rev 40f877dc), Part 1 (lines 27-162), as `LvmVParams` for lvm (WP-2).

/-!
# The WHIR parameters of leanVM's verifier (Part 1 of `Statement/LeanVmVerifier.lean`)

Split out of the verifier transcription: the level ladder and the query table of the deployed
(Johnson-regime) WHIR. lvm's unique-decoding parameters replace `queryTable` (WP-7); `Level` and
`ladder` are what the WHIR soundness modules read.
-/

section

/-! # Part 1: the constants

### The WHIR parameters

The constants are transcribed from `crates/pcs/src/whir_config.rs:38-86`, the ladder geometry from
its `derive_ladder` and `derive_ladder_shape` (`:252-301`), the stacking window from
`crates/leanvm_core/src/pcs.rs:49-51`, and the query counts from the Rust verifier's
`WHIR_QUERIES` and `derive_config` (`crates/verifier/src/whir.rs:10-63`), which carry them
verbatim. The specification describes the protocol these
parameters instantiate (Annex B, Protocol B.1, `doc/leanvm/body/b-polynomial-commitment-scheme.tex`)
and gives no numbers.

An opening of a stack of `2^μ` elements of `K` at rate `2^-R` runs a *ladder* of levels. Level 0
folds `initialFold = 6` variables; every later level folds `subsequentFold = 4`, or what remains,
until at most `residualMaxLog = 5` variables remain, which are sent in the clear. The rate
exponent of a level is the previous one plus the previous fold minus a domain reduction,
`initialReduction = 3` after level 0 and `subsequentReduction = 1` after every later level. Each
level opens `queries` positions after `queryGrindingBits = 17` bits of grinding; from level 1 on,
one out-of-domain sample binds the level's commitment (`whir_config.rs:106-114`;
`whir.rs:177-185`).

The query counts are the Rust's *output*, not its derivation: `optimize_johnson_level`
(`whir_config.rs:602-670`) minimises the queries of each level subject to the 128-bit
round-by-round targets of Annex B's Theorem B.2 under a floating-point MCA formula
(`paper_thm_ca_johnson_log_a`, `whir_config.rs:429-442`), and this module does not restate that
search. The table is the Rust verifier's `WHIR_QUERIES` (`whir.rs:17-23`), indexed by rate
exponent `1..4` and stack size `15..28`; outside that window `ladder` is `none`, as the verifier
rejects (`whir_queries`, `whir.rs:31-38`; the prover's `validate_log_inv_rate`,
`whir_config.rs:48-55`). `ladder` takes the stack size `μ`, as the verifier's `derive_config`
does (the PCS crate's API takes `m = μ + LOG_PACKING`, `crates/pcs/src/pack.rs:5`), and the rate
exponent is announced with the sizes.
-/

namespace LeanVM.Parameters.Whir

/-- Variables folded at level 0: the lane fold (`INITIAL_FOLDING_FACTOR`, `whir_config.rs:67`). -/
def initialFold : ℕ := 6

/-- Variables folded at every later level (`SUBSEQUENT_FOLDING_FACTOR`, `whir_config.rs:68`). -/
def subsequentFold : ℕ := 4

/-- Bits the Reed-Solomon domain shrinks by after level 0, so that the rate exponent rises by
`initialFold - initialReduction` (`RS_DOMAIN_INITIAL_REDUCTION_FACTOR`, `whir_config.rs:73`). -/
def initialReduction : ℕ := 3

/-- Bits the domain shrinks by after every later level (`RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR`,
`whir_config.rs:78`). -/
def subsequentReduction : ℕ := 1

/-- Folding stops once at most this many variables remain; the residual multilinear is sent in
the clear (`RESIDUAL_MAX_LOG`, `whir_config.rs:86`). -/
def residualMaxLog : ℕ := 5

/-- Grinding bits before each level's query positions are sampled (`QUERY_GRINDING_BITS`,
`whir_config.rs:60`). -/
def queryGrindingBits : ℕ := 17

/-- The smallest stack the PCS commits, a smaller witness padded up to it: `MIN_MU`
(`pcs.rs:49`; `MIN_STACKED_LOG`, `crates/verifier/src/layout.rs:87`). -/
def minLogStack : ℕ := 15

/-- The largest stack the PCS commits: `MAX_MU` (`pcs.rs:51`; `MAX_STACKED_LOG`,
`layout.rs:88`). -/
def maxLogStack : ℕ := 28

/-- One level of an opening: the number of sumcheck rounds it folds (`ℓ_i`), the rate exponent
of the code its commitment is in (`R_i`), and the number of positions queried (`t_i`), in the
notation of Annex B. -/
structure Level where
  /-- `ℓ_i`: the sumcheck rounds it folds. -/
  fold : ℕ
  /-- `R_i`: the rate exponent of its commitment's code. -/
  logInvRate : ℕ
  /-- `t_i`: the positions queried. -/
  queries : ℕ
  deriving DecidableEq

/-- The levels after the first, as pairs (fold, rate exponent): while more than `residualMaxLog`
variables remain, fold `subsequentFold` of them (or all that remain) at the rate exponent the
previous level's fold and the pending domain reduction give (`derive_ladder`,
`whir_config.rs:252-286`, with `derive_ladder_shape`'s rate rule, `:292-301`). `fuel` bounds the
recursion; every level folds at least one variable, so `remaining` fuel is enough. -/
def levelsFrom : (fuel remaining prevFold prevRate reduction : ℕ) → List (ℕ × ℕ)
  | 0, _, _, _, _ => []
  | fuel + 1, remaining, prevFold, prevRate, reduction =>
    if remaining ≤ residualMaxLog then []
    else
      let rate := prevRate + prevFold - reduction
      let fold := min subsequentFold remaining
      (fold, rate) :: levelsFrom fuel (remaining - fold) fold rate subsequentReduction

/-- The ladder geometry of a `μ`-variable stack at rate exponent `logInvRate`: level 0 folds
`initialFold` at that rate, then `levelsFrom` (`derive_config`, `whir.rs:43-56`). -/
def ladderShape (μ logInvRate : ℕ) : List (ℕ × ℕ) :=
  (initialFold, logInvRate) ::
    levelsFrom μ (μ - initialFold) initialFold logInvRate initialReduction

/-- The query counts `WHIR_QUERIES` of `whir.rs:17-23`, verbatim: row `R - 1` for the rate
exponent `R`, entry `μ - 15` for the stack size `μ`, one count per level. -/
def queryTable : List (List (List ℕ)) := [
  [[222, 55], [223, 56, 30], [223, 56, 31], [223, 56, 32], [223, 56, 32], [223, 56, 32, 22],
   [223, 56, 32, 22], [224, 56, 32, 23], [224, 56, 32, 23], [224, 56, 32, 23, 17],
   [224, 56, 32, 23, 17], [224, 56, 32, 23, 18], [225, 56, 32, 23, 18], [225, 56, 32, 23, 18, 14]],
  [[111, 45], [112, 45, 27], [112, 45, 28], [112, 45, 28], [112, 45, 28], [112, 45, 28, 20],
   [112, 45, 28, 20], [112, 45, 28, 21], [112, 45, 28, 21], [112, 45, 28, 21, 16],
   [112, 45, 28, 21, 16], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16, 13]],
  [[75, 37], [75, 37, 24], [75, 37, 25], [75, 38, 25], [75, 38, 25], [75, 38, 25, 18],
   [75, 38, 25, 19], [75, 38, 25, 19], [75, 38, 25, 19], [75, 38, 25, 19, 15],
   [75, 38, 25, 19, 15], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15, 13]],
  [[56, 32], [56, 32, 22], [56, 32, 22], [56, 32, 23], [56, 32, 23], [56, 32, 23, 17],
   [56, 32, 23, 17], [56, 32, 23, 18], [56, 32, 23, 18], [56, 32, 23, 18, 14],
   [56, 32, 23, 18, 14], [56, 32, 23, 18, 14], [56, 32, 23, 18, 15], [56, 32, 23, 18, 15, 12]]]

/-- The window the parameters are defined on: the stacking window and the rate range `1..4`
(`whir_queries`, `whir.rs:31-38`; the rate also `crates/verifier/src/lib.rs:228` and
`whir_config.rs:44-55`). -/
def Admissible (μ logInvRate : ℕ) : Prop :=
  minLogStack ≤ μ ∧ μ ≤ maxLogStack ∧ 1 ≤ logInvRate ∧ logInvRate ≤ 4

instance {μ logInvRate : ℕ} : Decidable (Admissible μ logInvRate) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The ladder of an admissible stack size and rate (`derive_config(log_n, log_inv_rate)`,
`whir.rs:40-63`): the geometry of `ladderShape` paired with the
tabulated query counts, level by level. `none` outside the window, and `none` if the table did
not have one count per level (`whir.rs:57`), so that no level is silently dropped. -/
def ladder (μ logInvRate : ℕ) : Option (List Level) :=
  if Admissible μ logInvRate then
    let geometry := ladderShape μ logInvRate
    let queries := (queryTable.getD (logInvRate - 1) []).getD (μ - minLogStack) []
    if geometry.length = queries.length then
      some (List.zipWith (fun (g : ℕ × ℕ) q ↦ ⟨g.1, g.2, q⟩) geometry queries)
    else none
  else none

end LeanVM.Parameters.Whir

end
end
-- ===== end of `LvmVParams` =====

section

/-! # Part 3: the verifier -/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics

/-!
## Verifier arithmetic (`crates/verifier/src/field.rs`, `crates/verifier/src/multilinear.rs`)

A function that transcribes a Rust function has its name in `lowerCamelCase` and computes the same
value on the inputs the verifier gives it; the products and sums are taken in the Rust's order
where it is visible (`foldl` from `1` or `0`), although `E` is a field and neither the order nor
the grouping changes a value. The Rust's `E::new(n, 0, 0)` for an integer `n < 2^64` is
`eOfNat n`: the natural-number cast of `E` is the characteristic-two one (`(2 : E) = 0`) and is
never used for a wire integer. A `K` value that the Rust lifts into `E` (`E::from`,
`field.rs:161-165`) is `ofK`.

**Preconditions the Rust checks and the verifier always meets.** `multilinear_eval` rejects a
table not of `2^|point|` entries, and `eq_eval` and `dot` assert equal lengths. At every call site
of the verifier the lengths agree by construction (the table sizes are `2^k` for the `k`
coordinates the caller passes), so these functions are total here: an excess entry is ignored, as
`zip` ignores it.
-/

/-- The integer value of a `K` word (the Rust's `K.0`). -/
def kToNat (a : K) : ℕ := a.toBitVec.toNat

/-- The three limbs of `e` as one 192-bit integer, limb `0` lowest: the bits `sample_queries`
reads (`whir.rs:81`). -/
def eToNat (e : E) : ℕ :=
  kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1) + 2 ^ 128 * kToNat (e.limb 2)

/-- `gpow(index) = GEN.pow(index)` (`layout.rs:114-116`): `Parameters.addressOfIndex index`, the
same power in `K`, in limb `0`. -/
def gpow (index : ℕ) : E := gen ^ index

/-- `E::sum(values)`: the sum from `ZERO`, left to right (`field.rs:121-123`). -/
def sumE (values : List E) : E := values.foldl (· + ·) 0

/-- The product from `ONE`, left to right, as the GKR step takes a child's
(`crates/verifier/src/bus.rs:35-37`). -/
def prodE (values : List E) : E := values.foldl (· * ·) 1

/-- `acc, acc·base, acc·base², …`, `count` terms. -/
def powersFrom (acc base : E) : ℕ → List E
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count

/-- `powers(base, count)`: `1, base, base², …`, `count` terms (`field.rs:258-267`). -/
def powers (base : E) (count : ℕ) : List E := powersFrom 1 base count

/-- `eq_kernel(point)`: the `2^|point|` equality weights, the first coordinate the lowest bit
(`multilinear.rs:6-19`). -/
def eqKernel (point : List E) : List E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]

/-- One fold of `multilinear_eval`: adjacent pairs `(a, b)` become `a·(1 + r) + b·r`. -/
def foldPairs (r : E) : List E → List E
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []

/-- `multilinear_eval(mle, point)`: the multilinear extension of the table at the point, the
first coordinate folding adjacent entries (`multilinear.rs:45-59`). A table of the wrong size,
which the Rust rejects, never reaches it (see the section note); `0` for an empty result. -/
def multilinearEval (mle point : List E) : E :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).headD 0

/-- The bit length of a natural number, `0` at `0`. -/
def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

/-- `log2_ceil(value)`: the bit length of `value - 1`, saturating (`multilinear.rs:61-63`); `0`
at `value = 0`, the height of a table with no row. -/
def log2Ceil (value : ℕ) : ℕ := bitLength (value - 1)

/-- `log2_strict(value)`: the exponent of a power of two, `none` otherwise
(`multilinear.rs:65-68`). -/
def log2Strict (value : ℕ) : Option ℕ :=
  if 0 < value ∧ value &&& (value - 1) = 0 then some (bitLength value - 1) else none

/-- `eq_eval(left, right) = Π (1 + x + y)` (`multilinear.rs:70-77`). -/
def eqEval (left right : List E) : E :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1

/-- `dot(left, right) = Σ x·y` (`multilinear.rs:79-86`). -/
def dot (left right : List E) : E :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0

/-- `padding_weight(point, n)`: `pad_n(point)`, the multilinear extension of `[z ≥ n]` for
`n ≤ 2^|point|`, unrolled from the low bit (`multilinear.rs:88-96`; `doc/leanvm`, Lemma
`lem:suffix`). -/
def paddingWeight (point : List E) (n : ℕ) : E :=
  (1 + eOfNat ((n >>> point.length) % 2)) *
    point.zipIdx.foldl (fun pad (r, k) ↦
      let b := eOfNat ((n >>> k) % 2)
      (1 + b) * r + (1 + b + r) * pad) 1

/-- `index_mle(point)`: the multilinear extension of `[1, g, g², …]` at an LSB-first point,
`Π (1 + r_i·(1 + g^(2^i)))` (`multilinear.rs:98-107`). -/
def indexMleFrom (generatorPower : E) : List E → E → E
  | [], acc => acc
  | r :: rs, acc => indexMleFrom (generatorPower ^ 2) rs (acc * (1 + r * (1 + generatorPower)))

/-- `index_mle(point)` (`multilinear.rs:98-107`). -/
def indexMle (point : List E) : E := indexMleFrom gen point 1

/-- `poly_eval(coefficients, point)`: Horner's rule over the coefficients, constant first
(`multilinear.rs:109-112`). -/
def polyEval (coefficients : List E) (point : E) : E :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

/-- `selector_point(selector, length)`: the low `length` bits of `selector` as `0/1` elements,
lowest first (`multilinear.rs:146-148`). -/
def selectorPoint (selector length : ℕ) : List E :=
  (List.range length).map fun bit ↦ eOfNat ((selector >>> bit) % 2)

/-! ## The verifier's layout

lvm (WP-2): the leanISA instruction tables (`tables`, `layout.rs:186-490`) and `build_layout` are not
ported; the bus balance and the table sumcheck take the table list as their first argument
(`accumulateSide`, `verifyBusBalance`, `tableSumcheck`), so that an instance other than leanISA's
supplies its own. -/

/-! ## The verifier's layout (leanVM's heading) (`multilinear.rs:114-148`, `layout.rs`, `bus.rs:53-93`) -/

/-! ### Constants (`layout.rs:12, 70-88, 130-132, 373-379`;
`crates/verifier/src/keccak.rs:18-20, 55-67`) -/

/-- `BUS_BITS`: the bus communicates tuples of `2^BUS_BITS` field elements (`layout.rs:12`). -/
def busBits : ℕ := 4

/-- `NUM_GLOBAL_COLUMNS`: the columns no instruction table owns, first in the global numbering
(`layout.rs:70-71`). -/
def globalColumnCount : ℕ := 6

/-- Global column `MEMORY_0` (`layout.rs:72`); then `MEMORY_1`, `MEMORY_2`,
`MEMORY_FINAL_COUNTERS`, `BYTECODE_FINAL_COUNTERS`. -/
def memory0 : ℕ := 0
def memory1 : ℕ := 1
def memory2 : ℕ := 2
def memoryFinalCounters : ℕ := 3
def bytecodeFinalCounters : ℕ := 4
/-- Global column `QKECCAK`, the Keccak reduction's committed column: per step, its input state's
lanes and the state after every `KECCAK_DEPTH` rounds but the last, a lane per slot, and in the
slots left over the `KECCAK` table's own first committed columns (`keccakSlot`; `layout.rs:77`). -/
def qkeccak : ℕ := 5

/-- `K_BITS`: a `K` word's bits (`layout.rs:79`). -/
def kBits : ℕ := 64

/-- `KECCAK_DEPTH`: the reduction commits a step's state every `12` rounds (`layout.rs:83`). -/
def keccakDepth : ℕ := 12

/-- `KeccakShape::segments`, `ROUNDS / depth` at `depth = KECCAK_DEPTH`, `ROUNDS = 24`
(`keccak.rs:56-58`). -/
def keccakSegments : ℕ := 24 / keccakDepth

/-- The bits of a segment index, `log2_ceil(shape.segments())` (`keccak.rs:247`). -/
def keccakSegmentBits : ℕ := log2Ceil keccakSegments

/-- `KeccakShape::slot_bits`, `log2_ceil(STATE_LANES * segments)`, `STATE_LANES = 25`
(`keccak.rs:64-67`): lane `l` of the state after `KECCAK_DEPTH · m` rounds is slot `25m + l`; the
`2^6 - 50` slots above the states carry `KECCAK` columns (`keccakSlot`). -/
def qkeccakSlotBits : ℕ := log2Ceil (25 * keccakSegments)

/-- `KECCAK_MIN_STEPS_LOG`: the reduction is sized for at least one block of `512` steps
(`layout.rs:84`). -/
def keccakMinStepsLog : ℕ := 9

/-- `BITS = 64 * STATE_LANES`: a state's bits (`keccak.rs:18`). -/
def keccakBits : ℕ := 1600

/-- `LOCAL_BITS`: a bit position is `z + 64 · lane`, in a cube of `2^11` (`keccak.rs:19`). -/
def keccakLocalBits : ℕ := 11

/-- `LANE_BITS`: the bits of a lane's index, `25 ≤ 2^5` (`keccak.rs:20`). -/
def keccakLaneBits : ℕ := 5

/-- The bus separators `SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE` (`layout.rs:130-132`). -/
def sepState : E := 1
def sepMem : E := gen
def sepBytecode : E := gen ^ 2

/-- The opcodes' numbers `OP_XOR`, `OP_MUL`, `OP_SET`, `OP_DEREF`, `OP_JUMP`, `OP_KECCAK`
(`layout.rs:373-378`). -/
def opXor : ℕ := 0
def opMul : ℕ := 1
def opSet : ℕ := 2
def opDeref : ℕ := 3
def opJump : ℕ := 4
def opKeccak : ℕ := 5

/-! ### Placements (`Placement`, `multilinear.rs:114-148`) -/

/-- Where something sits in the stacked cube: a claim's point fills the low `variableCount`
coordinates, the bits of the selector `index` fixing the rest. -/
structure Placement where
  /-- The coordinates the claim's point fills. -/
  variableCount : ℕ
  /-- The selector whose bits fix the other coordinates. -/
  index : ℕ
  deriving Inhabited, DecidableEq

/-- `Placement::stack_point`: the point on the stacked cube (`multilinear.rs:122-125`). -/
def Placement.stackPoint (p : Placement) (point : List E) (stackLog : ℕ) : List E :=
  point ++ selectorPoint (p.index >>> p.variableCount) (stackLog - p.variableCount)

/-- `Placement::eq_above`: the equality weight of the coordinates above the window
(`multilinear.rs:127-131`). -/
def Placement.eqAbove (p : Placement) (point : List E) : E :=
  eqEval (selectorPoint (p.index >>> p.variableCount) (point.length - p.variableCount))
    (point.drop p.variableCount)

/-- `stack_offsets(sizes)`: blocks of `2^size` laid end to end, largest first, ties by index;
their offsets, and the log-size of the total (`multilinear.rs:134-144`). -/
def stackOffsets (sizes : List ℕ) : List ℕ × ℕ :=
  let size := fun i ↦ sizes.getD i 0
  let order := (List.range sizes.length).mergeSort fun i j ↦
    decide (size j < size i) || (decide (size i = size j) && decide (i ≤ j))
  let placed := order.foldl (fun (acc : List ℕ × ℕ) i ↦
    (acc.1.set i acc.2, acc.2 + 2 ^ size i)) (List.replicate sizes.length 0, 0)
  (placed.1, log2Ceil placed.2)

/-! ### Forms (`Form`, `layout.rs:14-53, 118-128`) -/

/-- A polynomial of degree at most two in a table's columns: monomial (sorted column indices) to
coefficient, in insertion order (the Rust's `BTreeMap` orders them by monomial; a form's value does
not depend on the order). -/
structure Form where
  /-- The monomials, each with its coefficient. -/
  terms : List (List ℕ × E) := []
  deriving Inhabited

/-- Add `c` into the coefficient of `m`, appending the monomial if it is new (the
`entry(monomial).or_default() +=` of `Form::add_scaled`). -/
def addTerm : List (List ℕ × E) → List ℕ → E → List (List ℕ × E)
  | [], m, c => [(m, 0 + c)]
  | (m', c') :: rest, m, c =>
    if m' = m then (m', c' + c) :: rest else (m', c') :: addTerm rest m c

/-- `Form::add_scaled`: add `weight · other`. -/
def Form.addScaled (f other : Form) (weight : E) : Form :=
  ⟨other.terms.foldl (fun acc t ↦ addTerm acc t.1 (weight * t.2)) f.terms⟩

/-- `Form + Form`. -/
def Form.add (f g : Form) : Form := f.addScaled g 1

/-- `Form::sum`: the empty sum is the zero polynomial. -/
def Form.sum (forms : List Form) : Form := forms.foldl Form.add {}

/-- `Form::evaluate`: `Σ c · Π column(i)` over the terms. -/
def Form.evaluate (f : Form) (column : ℕ → E) : E :=
  sumE (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)

/-- `constant(value)`. -/
def Form.const (value : E) : Form := ⟨[([], value)]⟩

/-- `col(index, exponent)`: `g^exponent · x_index`. -/
def Form.col (index : ℕ) (exponent : ℕ := 0) : Form := ⟨[([index], gpow exponent)]⟩

/-- `prod(a, b, exponent)`: `g^exponent · x_a · x_b`. -/
def Form.prod (a b : ℕ) (exponent : ℕ := 0) : Form := ⟨[([min a b, max a b], gpow exponent)]⟩

/-! ### Flushes (`Flushes`, `layout.rs:134-184`) -/

/-- A table's bus flushes: the tuples it pushes and pulls, in pairs. -/
structure Flushes where
  /-- The tuples pushed. -/
  push : List (List Form) := []
  /-- The tuples pulled, each paired with the push at its position. -/
  pull : List (List Form) := []
  deriving Inhabited

namespace Flushes

/-- `Flushes::pair`. -/
def pair (f : Flushes) (push pull : List Form) : Flushes := ⟨f.push ++ [push], f.pull ++ [pull]⟩

/-- `Flushes::state_derived`. -/
def stateDerived (f : Flushes) (pc fp : ℕ) (npc nfp : Form) : Flushes :=
  f.pair [Form.const sepState, npc, nfp] [Form.const sepState, Form.col pc, Form.col fp]

/-- `Flushes::state_step`. -/
def stateStep (f : Flushes) (pc fp : ℕ) : Flushes :=
  f.stateDerived pc fp (Form.col pc 1) (Form.col fp)

/-- `Flushes::counted`: a pull at `count` and a push at `counter`, the same otherwise. -/
def counted (f : Flushes) (pre : List Form) (counter : Form) (count : ℕ) (suffix : List Form) :
    Flushes :=
  f.pair (pre ++ [counter] ++ suffix) (pre ++ [Form.col count] ++ suffix)

/-- `Flushes::bytecode`. -/
def bytecode (f : Flushes) (pc count opcode : ℕ) (operands : List Form) : Flushes :=
  f.counted [Form.const sepBytecode, Form.col pc] (Form.col count 1) count
    (Form.const (gpow opcode) :: operands)

/-- `Flushes::memory`. -/
def memory (f : Flushes) (address : Form) (count : ℕ) (values : List Form) : Flushes :=
  f.counted [Form.const sepMem, address] (Form.col count 1) count values

/-- `Flushes::memory_if`: `memory` when the column `flag` is `1`. The push's counter is
`count·(1 + flag·(g + 1))`: `g·count` at `1`, and the pull's `count` at `0`, so the pair cancels
and touches no cell. -/
def memoryIf (f : Flushes) (flag : ℕ) (address : Form) (count : ℕ) (values : List Form) :
    Flushes :=
  f.counted [Form.const sepMem, address]
    (Form.sum [Form.col count, Form.prod flag count 1, Form.prod flag count]) count values

/-- `Flushes::memory_cols`: the columns, padded with zeros to three limbs. -/
def memoryCols (f : Flushes) (address : Form) (count : ℕ) (columns : List ℕ) : Flushes :=
  f.memory address count
    (columns.map (Form.col ·) ++ List.replicate (3 - columns.length) (Form.const 0))

end Flushes

/-- One instruction's table: its columns, its bus flushes, its constraints
(`layout.rs:186-207`). -/
structure Table where
  /-- Its opcode, also its index in `tables()`. -/
  opcode : ℕ
  /-- Its columns' names, in order. -/
  columns : List String
  /-- Its bus flushes. -/
  flushes : Flushes
  /-- Its constraints, as a function of a row's evaluations. -/
  constraints : List E → List E := fun _ ↦ []
  /-- The row a padding row holds (lvm: a field; leanVM's `Table::padding`, `layout.rs:448,
  455-460`, is a function of the leanISA tables, zero but for `KECCAK`'s output lanes). -/
  padding : List E := List.replicate columns.length 0
  deriving Inhabited

/-- `Table::width`. -/
def Table.width (t : Table) : ℕ := t.columns.length

/-- `Table::n_constraints`: the number of constraints, read off the zero row. -/
def Table.nConstraints (t : Table) : ℕ := (t.constraints (List.replicate t.width 0)).length

/-- `Table::count_columns`: the columns whose name starts with `cnt`. -/
def Table.countColumns (t : Table) : List ℕ :=
  (t.columns.zipIdx.filter fun (name, _) ↦ name.startsWith "cnt").map (·.2)

/-! ### The bus layout (`layout.rs:55-62`, `bus.rs:53-93`, `lib.rs:119-120`) -/

/-- One block of a bus side, owned by a table (`BusBlock`, `layout.rs:55-62`). -/
structure BusBlock where
  /-- The owner's log-height: the block spans `2 ^ logRows` rows. -/
  logRows : ℕ
  /-- The owner's row count: the first `rows` rows flush, the others are padding rows, whose
  leaves are `1`. -/
  rows : ℕ
  /-- The tuple flushed, over the owner's local columns. -/
  coordinates : List Form
  /-- The owner's opcode. -/
  owner : ℕ
  deriving Inhabited

/-- Where a side's blocks sit in the stacked leaf cube: its log-size, the framework blocks'
placements, and the table blocks', in the side's block order (`BusLayout`, `bus.rs:53-59`). -/
structure BusLayout where
  /-- The log-size of the stacked leaf cube. -/
  depth : ℕ
  /-- The framework blocks' placements. -/
  framework : List Placement
  /-- The table blocks' placements, in the side's block order. -/
  tables : List Placement

/-- `bus_layout(framework_log_rows, blocks)` (`bus.rs:61-79`). -/
def busLayout (frameworkLogRows : List ℕ) (blocks : List BusBlock) : BusLayout :=
  let sizes := frameworkLogRows ++ blocks.map (·.logRows)
  let (offsets, depth) := stackOffsets sizes
  let placements := List.zipWith (fun size offset ↦ ({ variableCount := size, index := offset } :
    Placement)) sizes offsets
  ⟨depth, placements.take frameworkLogRows.length, placements.drop frameworkLogRows.length⟩

/-- A column claim: the global column's multilinear extension at `point` (over the column's own
variables) is `value` (`ColumnClaim`, `bus.rs:81-85`). -/
structure ColumnClaim where
  /-- The global column. -/
  column : ℕ
  /-- The point, over the column's own variables. -/
  point : List E
  /-- The claimed value. -/
  value : E
  deriving Inhabited

/-- A claim on the stack: the weight it puts on the stack, and the value it claims for it
(`StackClaim`, `lib.rs:119-120`). -/
abbrev StackClaim : Type := (List E → E) × E

/-! ### `build_layout` (`layout.rs:90-103, 492-583`) -/

/-- The layout the verifier derives from the bytecode and the announced sizes. -/
structure Layout where
  /-- The memory's log-size, `κ`. -/
  logMemory : ℕ
  /-- The bytecode's log-size, in tuples of `2^BUS_BITS` words. -/
  logBytecode : ℕ
  /-- The bytecode's words. -/
  bytecode : List K
  /-- The push side's blocks. -/
  push : List BusBlock
  /-- The pull side's blocks. -/
  pull : List BusBlock
  /-- The count side's blocks. -/
  count : List BusBlock
  /-- Every global column's placement; `none` for a `KECCAK` output lane. -/
  placements : List (Option Placement)
  /-- The stack's log-size: the committed columns stacked in one cube. -/
  stackLog : ℕ
  /-- The tables' log-heights, each the least `h` with `rows ≤ 2 ^ h`, at least its floor. -/
  tableLogHeights : List ℕ

/-- The placement of a committed column (`layout.placements[column]`), which the verifier reads
of `MEMORY_0` and `QKECCAK`. -/
def Layout.placement (layout : Layout) (column : ℕ) : Placement :=
  (layout.placements.getD column none).getD default

/-- `ColumnClaim::on_stack` (`bus.rs:87-93`): the claim as an equality weight on the
stack; `none` for a column nothing commits (a `KECCAK` output lane), whose claim never reaches
the stack. -/
def ColumnClaim.onStack (c : ColumnClaim) (layout : Layout) : Option StackClaim :=
  (layout.placements.getD c.column none).map fun placement ↦
    (fun x ↦ eqEval (placement.stackPoint c.point layout.stackLog) x, c.value)


open LeanVM.Protocol.Compile

/-!
## Sumcheck rounds (`transcript.rs:188-233`)

A round polynomial of `count` coefficients is sent with one coefficient left out, which the
verifier derives from the running claim: in plain mode (`eq_factor = None`) `q(0) + q(1) = claim`
fixes `c1`; in equality mode (`eq_factor = r`) `(1 + r)·q(0) + r·q(1) = claim` fixes `c0`
(characteristic two).
-/

/-- Fail on `none`: a pure step that returns a `Result` in the Rust. -/
def liftOption {α : Type} : Option α → VerifierProgram α
  | none => VerifierProgram.fail
  | some a => VerifierProgram.ret a

/-- `Transcript::sumcheck_round_poly(count, claim, eq_factor)`: read a round polynomial of `count`
coefficients, deriving the one the claim fixes; its coefficients, constant first
(`transcript.rs:188-204`). -/
def sumcheckRoundPoly (count : ℕ) (claim : E) : Option E → VerifierProgram (List E)
  | none => do
    let constant ← VerifierProgram.readScalar
    let tail ← VerifierProgram.readScalars (count - 2)
    return constant :: (claim + sumE tail) :: tail
  | some eqFactor => do
    let tail ← VerifierProgram.readScalars (count - 1)
    return (claim + eqFactor * sumE tail) :: tail

/-- `sumcheck(transcript, claim, count, equalities)`: one round per entry of `equalities`, each
reading its polynomial and sampling its challenge; the challenges in order, and the final claim
(`transcript.rs:219-233`). -/
def sumcheck (claim : E) (count : ℕ) : List (Option E) → VerifierProgram (List E × E)
  | [] => return ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← VerifierProgram.sampleChallenge
    let (point, final) ← sumcheck (polyEval message challenge) count equalities
    return (challenge :: point, final)

/-!
## The bus phase (`bus.rs:14-213`)

The three GKR trees (push, pull, count) are batched, their roots read as `shared, count` (push and
pull share their root, which is the balance), the layers walked two at a time, one first when the
depth is odd. The leaf decomposition is pure (`accumulateSide`): every side's framework blocks are
evaluated outright, its table blocks accumulate into the owner's form for that side, and the
side's total is the GKR value less the framework and the padding.
-/

/-- The state of the GKR walk: the push, pull and count trees' values at `point`. -/
structure GkrState where
  /-- The push, pull and count trees' values. -/
  values : List E
  /-- The point they are at. -/
  point : List E

/-- One step of `step` levels of the GKR walk (`bus.rs:21-47`). -/
def gkrStep (step : ℕ) (state : GkrState) : VerifierProgram GkrState := do
  let combiner ← VerifierProgram.sampleChallenge
  let claim := polyEval state.values combiner
  let (x, claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let child0 ← VerifierProgram.readScalars (2 ^ step)
  let child1 ← VerifierProgram.readScalars (2 ^ step)
  let child2 ← VerifierProgram.readScalars (2 ^ step)
  let children := [child0, child1, child2]
  let products := children.map prodE
  VerifierProgram.require (claim = polyEval products combiner)
  let y ← VerifierProgram.sampleChallenges step
  let values := children.map (multilinearEval · y)
  return ⟨values, y ++ x⟩

/-- The `while layer > 0` loop: one level when the remaining depth is odd, two otherwise. -/
def gkrLayers : ℕ → GkrState → VerifierProgram GkrState
  | 0, s => return s
  | 1, s => do
    let s ← gkrStep 1 s
    gkrLayers 0 s
  | n + 2, s =>
    if n % 2 = 1 then do
      let s ← gkrStep 1 s
      gkrLayers (n + 1) s
    else do
      let s ← gkrStep 2 s
      gkrLayers n s

/-- `verify_gkr_grand_products(depth)`: the count root, the GKR point, and the three trees'
values there (`bus.rs:14-51`). -/
def verifyGkrGrandProducts (depth : ℕ) : VerifierProgram (E × List E × List E) := do
  let shared ← VerifierProgram.readScalar
  let count ← VerifierProgram.readScalar
  let s ← gkrLayers depth ⟨[shared, shared, count], []⟩
  return (count, s.point, s.values)

/-- `BusResult` (`bus.rs:98-104`): the framework columns' claims, the GKR point (which the table
sumcheck reuses), each table's form per side (`forms[table][side]`), and the three sides' totals.
The Rust's `bytecode_point`, which only the summary of a walk reads, is left out. -/
structure BusResult where
  /-- The framework columns' claims. -/
  claims : List ColumnClaim
  /-- The GKR point. -/
  point : List E
  /-- Each table's form per side. -/
  forms : List (List Form)
  /-- The three sides' totals. -/
  totals : List E
  deriving Inhabited

/-- The three framework fingerprints of a side (`fingerprints`, `bus.rs:147-159`; the Rust
hoists `memory_index` and `bytecode_index`, `bus.rs:137-138`, pure values inlined here;
`bytecode_value` is the bytecode's value, from `bytecodeValue`). -/
def fingerprints (weights memory memoryLow bytecodeLow : List E) (bytecodeValue : E)
    (pc memoryCount bytecodeCount : E) : List E :=
  [dot (weights.take 3) [sepState, pc, gpow 0],
    dot (weights.take 6) ([sepMem, indexMle memoryLow, memoryCount] ++ memory),
    dot (weights.take 3) [sepBytecode, indexMle bytecodeLow, bytecodeCount] + bytecodeValue]

/-- One table block's form on a side: `side_beta` plus the block's fingerprint, one tuple slot at
a time (`bus.rs:192-195`). -/
def blockForm (block : BusBlock) (sideWeights : List E) (sideBeta : E) : Form :=
  block.coordinates.zipIdx.foldl
    (fun form (coordinate, slot) ↦ form.addScaled coordinate (sideWeights.getD slot 0))
    (Form.const sideBeta)

/-- One side of the leaf decomposition (`bus.rs:183-203`): the forms with the side's table
blocks added, and the side's total. A table's form is summed over its padding rows too, whose
leaves hold `1` instead: the difference, `padding_rows`, is public. -/
def accumulateSide (tables : List Table) (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (frameworkFingerprints sideWeights : List E) (sideBeta : E)
    (point : List E) (treeValue : E) : List (List Form) × E :=
  let frameworkSelectors := sideLayout.framework.map (·.eqAbove point)
  let tableSelectors := sideLayout.tables.map (·.eqAbove point)
  let known := dot frameworkSelectors (frameworkFingerprints.map (sideBeta + ·))
  let (forms, paddingRows) := (List.zip tableSelectors blocks).foldl
    (fun (forms, paddingRows) (selector, block) ↦
      let form := blockForm block sideWeights sideBeta
      let padding := (tables.getD block.owner default).padding
      (forms.modify block.owner fun row ↦ row.modify side fun f ↦ f.addScaled form selector,
        paddingRows + selector * paddingWeight (point.take block.logRows) block.rows *
          (form.evaluate (padding.getD · 0) + 1))) (forms, 0)
  let onesPadding := sumE (frameworkSelectors ++ tableSelectors) + 1
  (forms, treeValue + known + onesPadding + paddingRows)

/-- `verify_bus_balance(layout, transcript)` (`bus.rs:106-213`). **Where the verifier gets the
value of the fixed polynomial**, the stacked bytecode's multilinear extension at the bus point
(`bus.rs:139-145`), which the statement fixes and the proof does not: from `bytecodeValue`, which
the deployed verifier computes (`computedBytecodeValue`) and the verifier inside an aggregate takes
from a claim it hands on (`claimedBytecodeValue`). -/
def verifyBusBalance (tables : List Table) (bytecodeValue : List K → List E → VerifierProgram E) (layout : Layout) :
    VerifierProgram BusResult := do
  let frameworkLogRows := [0, layout.logMemory, layout.logBytecode]
  let pushLayout := busLayout frameworkLogRows layout.push
  let pullLayout := busLayout frameworkLogRows layout.pull
  let countLayout := busLayout [] layout.count
  let alphas ← VerifierProgram.sampleChallenges busBits
  let weights := eqKernel alphas
  let beta ← VerifierProgram.sampleChallenge
  let (countRoot, point, treeValues) ← verifyGkrGrandProducts pushLayout.depth
  VerifierProgram.require (countRoot ≠ 0)
  let memoryLow := point.take layout.logMemory
  let bytecodeLow := point.take layout.logBytecode
  let memory ← VerifierProgram.readScalars 3
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let claims : List ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [memory0, memory1, memory2]
      memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩, ⟨bytecodeFinalCounters, bytecodeLow,
      bytecodeFinal⟩]
  let bytecodeValue ← bytecodeValue layout.bytecode (bytecodeLow ++ alphas)
  let fp := fingerprints weights memory memoryLow bytecodeLow bytecodeValue
  let pcFinal := gpow (2 ^ layout.logBytecode - 1)
  let forms0 : List (List Form) := tables.map fun _ ↦ [{}, {}, {}]
  let (forms1, total0) := accumulateSide tables forms0 0 layout.push pushLayout (fp (gpow 0) 1 1)
    weights beta point (treeValues.getD 0 0)
  let (forms2, total1) := accumulateSide tables forms1 1 layout.pull pullLayout
    (fp pcFinal memoryFinal bytecodeFinal) weights beta point (treeValues.getD 1 0)
  let (forms3, total2) := accumulateSide tables forms2 2 layout.count countLayout [] [1] 0 point
    (treeValues.getD 2 0)
  return ⟨claims, point, forms3, [total0, total1, total2]⟩

/-!
## The table sumcheck (`bus.rs:215-259`)

One plain-mode sumcheck over `max` of the tables' log-heights, its challenges reversed the point;
the terminal claim is `Σ weight · (constraints + forms)`, and a table of log-height `h` has its
evaluations at the point's first `h` coordinates.
-/

/-- The tables' weights at the point (`bus.rs:231-237`): coordinate `v` contributes
`1 + equality_point[v] + r_v` to a table taller than `v`, and `r_v` to the others. -/
def tableWeights (heights : List ℕ) (equalityPoint point : List E) : List E :=
  point.zipIdx.foldl (fun weights (challenge, coord) ↦
    let equality := 1 + equalityPoint.getD coord 0 + challenge
    List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ ↦ 1)

/-- The per-table loops of `table_sumcheck` (`bus.rs:239-257`): read each table's row
evaluations, add its weighted terms to `final`, and collect its point and evaluations. The Rust
reads every table's evaluations before it sums the terms: the same reads, in the same order. -/
def tableTerms (constraintPowers formPowers point : List E) :
    List (Table × ℕ × List Form × E) → ℕ → E → VerifierProgram (E × List (List E × List E))
  | [], _, final => return (final, [])
  | (table, height, forms, weight) :: rest, cursor, final => do
    let evaluations ← VerifierProgram.readScalars table.width
    let summand := dot ((constraintPowers.drop cursor).take table.nConstraints)
      (table.constraints evaluations)
    let final := final +
      weight * (summand + dot formPowers (forms.map (·.evaluate (evaluations.getD · 0))))
    let (final, rows) ← tableTerms constraintPowers formPowers point rest
      (cursor + table.nConstraints) final
    return (final, (point.take height, evaluations) :: rows)

/-- `table_sumcheck(tables, table_log_heights, bus_forms, constraint_powers, form_powers,
equality_point, target, transcript)` (`bus.rs:218-259`): each table's point and its columns'
evaluations there. -/
def tableSumcheck (tables : List Table) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) : VerifierProgram
    (List (List E × List E)) := do
  let nRounds := heights.foldl max 0
  let (challenges, claim) ← sumcheck target 4 (List.replicate nRounds none)
  let point := challenges.reverse
  let weights := tableWeights heights equalityPoint point
  let rows := List.zip tables (List.zip heights (List.zip busForms weights))
  let (final, evaluations) ← tableTerms constraintPowers formPowers point rows 0 0
  VerifierProgram.require (final = claim)
  return evaluations

/-!
## The WHIR opening (`whir.rs`, `lib.rs:122-139`)

**Commitments.** The Rust reads a Merkle root as two scalars (`Digest::from_halves` of
`next_scalars(2)`, `whir.rs:177-178`) and opens it a level later with
`transcript.merkle(current_root, block_length, &queries, leaf_words)` (`whir.rs:196`). The
language's `commit height width` fixes the matrix shape when the root is read, so the shape is
computed from the ladder there:

* the stack's root (commitment `0`, read by `verify_execution` before the bus phase, `commitStack`)
  is opened at level `0`: `2^(log_n − folds[0] + rate_0)` leaves of `2^folds[0]` words;
* the root read at level `ℓ` (commitment `ℓ + 1`) is opened at level `ℓ + 1`:
  `2^(message_log_ℓ − folds[ℓ+1] + rate_{ℓ+1})` leaves of `3 · 2^folds[ℓ+1]` words.

Level `ℓ` therefore opens commitment `ℓ` (`VerifierProgram.queryOpenings ℓ`). The rows come back as
raw words; the level-0 reversal and the regrouping of deeper rows into `E` (`ext_row`) are the
program's.

`derive_config` is `LeanVM.Parameters.Whir.ladder`. `induced_weight` requires
`point.len() == message_log` (`whir.rs:112`); every glued claim is evaluated at
`point[fold_start..]`, the fold challenges from `fold_start` on and then the tail's, of length
`log_n − fold_start = message_log`, so the check always holds and is not repeated. The error after
the level loop (`WhirNoTerminalLevel`, `whir.rs:264`) is `VerifierProgram.fail` on an empty ladder,
which `derive_config` never returns.
-/

/-- The loop of `sample_queries`: each sample yields up to `192 / depth` positions of `depth`
bits, low bits first (`whir.rs:79-88`). -/
def sampleQueriesAux (depth : ℕ) : ℕ → ℕ → VerifierProgram (List ℕ)
  | 0, _ => return []
  | fuel + 1, remaining =>
    if remaining = 0 then return []
    else do
      let bits := eToNat (← VerifierProgram.sampleChallenge)
      let n := min (192 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let rest ← sampleQueriesAux depth fuel (remaining - n)
      return chunk ++ rest

/-- `sample_queries(transcript, 2^depth, count)` (`whir.rs:75-90`), from the block's log-length
`depth` (the Rust recovers it from the length by `log2_strict`, which cannot fail).
`count` rounds of fuel suffice: each yields `min(192 / depth, remaining) ≥ 1` positions, as
`depth ≤ 64`. -/
def sampleQueries (depth count : ℕ) : VerifierProgram (List ℕ) := sampleQueriesAux depth count count

/-- `ext_row(words)`: a deeper level's leaf words regrouped into the `E` values they encode,
three per lane (`whir.rs:65-73`). A trailing incomplete lane, which the leaf width rules out, is
padded with zeros here and dropped by the Rust. -/
def extRow : List K → List E
  | c0 :: c1 :: c2 :: rest => E.ofLimbs c0 c1 c2 :: extRow rest
  | [c0, c1] => [E.ofLimbs c0 c1 0]
  | [c0] => [E.ofLimbs c0 0 0]
  | [] => []

/-- The level's enforced sum, `Σ_q w_q · ⟨row_q, eq(folds, ·)⟩` (`row_values` and `enforced`,
`whir.rs:197-211`). -/
def enforcedSum (rows : List (List E)) (folds queryWeights : List E) : E :=
  let laneWeights := eqKernel folds
  (List.zip queryWeights rows).foldl (fun total (w, row) ↦ total + w * dot row laneWeights) 0

/-- The layers of `subspace_roots`: square-and-shift the layer by the last root, pop the next
root (`whir.rs:96-102`). -/
def subspaceRootsAux : ℕ → E → List E → List E
  | 0, _, _ => []
  | n + 1, last, layer =>
    match layer.map fun value ↦ value ^ 2 + last * value with
    | [] => []
    | root :: rest => root :: subspaceRootsAux n root rest

/-- `subspace_roots(log_n)`: `1`, then the `log_n` subspace polynomial values (`whir.rs:92-104`;
in `K` there, embedded in `E` here). -/
def subspaceRoots (logN : ℕ) : List E :=
  1 :: subspaceRootsAux logN 1 ((List.range logN).map fun i ↦ eOfNat (2 ^ (i + 1)))

/-- `induced_weight(message_log, queries, query_weights, point)`: the level's batched query
claims as one weight at `point`, `Σ_q w_q Π_k (1 + p_k (1 + Ŵ_k(x_q)))` (`whir.rs:106-126`;
`K::inv` maps zero to zero). -/
def inducedWeight (messageLog : ℕ) (queries : List ℕ) (queryWeights point : List E) : E :=
  let roots := subspaceRoots messageLog
  let inverses := roots.map fun value ↦ if value = 0 then 0 else value⁻¹
  (List.zip queryWeights queries).foldl (fun total (weight, query) ↦
    let product := point.zipIdx.foldl (fun (acc : E × E) (challenge, coordinate) ↦
      (acc.1 * (1 + challenge * (1 + acc.2 * inverses.getD coordinate 0)),
        acc.2 ^ 2 + roots.getD coordinate 0 * acc.2)) (weight, eOfNat query)
    total + product.1) 0

/-- `GluedClaim`: a claim folded into the running sumcheck, and the weight it owes back
(`whir.rs:130-139`). -/
structure GluedClaim where
  /-- The power of the level's `λ` it was glued with. -/
  scalar : E
  /-- How many fold challenges preceded the level. -/
  foldStart : ℕ
  /-- Its weight at the terminal point, restricted to the level's message coordinates. -/
  weightAt : List E → E

/-! ### The level loop (`whir.rs:158-264`) -/

/-- The running state of `verify_whir`: `running_quad`, every fold challenge so far, and the glued
claims so far (`running_target` is the final level's tail rounds', `tailRounds`). -/
structure WhirState where
  /-- `running_quad`: the running sumcheck's quadratic. -/
  runningQuad : List E
  /-- Every fold challenge so far. -/
  folds : List E
  /-- The glued claims so far. -/
  glued : List GluedClaim

/-- A level's fold rounds: sample, fold the running claim, read the next quadratic
(`whir.rs:159-165`). Returns the state and the level's own challenges. -/
def foldRounds : ℕ → WhirState → List E → VerifierProgram (WhirState × List E)
  | 0, s, levelFolds => return (s, levelFolds)
  | n + 1, s, levelFolds => do
    let challenge ← VerifierProgram.sampleChallenge
    let quad ← sumcheckRoundPoly 3 (polyEval s.runningQuad challenge) none
    foldRounds n { s with runningQuad := quad, folds := s.folds ++ [challenge] } (levelFolds ++
        [challenge])

/-- The final level's tail rounds: sample, fold, and read the next quadratic unless it is the
last round (`whir.rs:237-246`). The tail challenges and the final running claim. With no round
the Rust compares against `ZERO` and this fails; the ladder never leaves the final level fewer than
two variables. -/
def tailRounds : ℕ → List E → VerifierProgram (List E × E)
  | 0, _ => VerifierProgram.fail
  | n + 1, quad => do
    let challenge ← VerifierProgram.sampleChallenge
    let target := polyEval quad challenge
    if n = 0 then return ([challenge], target)
    else do
      let quad ← sumcheckRoundPoly 3 target none
      let (rest, target) ← tailRounds n quad
      return (challenge :: rest, target)

/-- Glue a level's pending claims, each an intro message and a weight, into the running sumcheck
with powers of `λ`, the running claim keeping `λ⁰` (`whir.rs:221-232`). -/
def glue (lam : E) (state : WhirState) (pending : List (List E × (List E → E))) : WhirState :=
  (pending.foldl (fun (acc : WhirState × E) (intro, weightAt) ↦
    let scalar := acc.2 * lam
    let state := acc.1
    ({ state with
        runningQuad := List.zipWith (fun q i ↦ q + scalar * i) state.runningQuad intro,
        glued := state.glued ++ [⟨scalar, state.folds.length, weightAt⟩] }, scalar)) (state, 1)).1

/-- The shape of the commitment a level opens: `2^(message_log + rate)` leaves of `width`
words, the message log being the one after the level's folds. -/
def levelShape (messageLogBefore : ℕ) (level : Whir.Level) (width : ℕ) : ℕ × ℕ :=
  (messageLogBefore - level.fold + level.logInvRate, width)

/-- One level of `verify_whir` and every level after it (`whir.rs:158-262`). `index` is
the level's index, which is also the index of the commitment it opens; `laneFolds` is
`config.folds[0]`. -/
def whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ℕ → List Whir.Level → WhirState → VerifierProgram Unit
  | _, [], _ => VerifierProgram.fail
  | index, level :: rest, s => do
    let (s, levelFolds) ← foldRounds level.fold s []
    let messageLog := logN - s.folds.length
    -- The level's claims: the residual on the final level; otherwise the next commitment and
    -- its out-of-domain claim.
    let (residual, pending) ← match rest with
      | [] => do
        let residual ← VerifierProgram.readScalars (2 ^ messageLog)
        pure (residual, ([] : List (List E × (List E → E))))
      | next :: _ => do
        let (height, width) := levelShape messageLog next (3 * 2 ^ next.fold)
        VerifierProgram.readCommitment height width
        let oodPoint ← VerifierProgram.sampleChallenges messageLog
        let oodValue ← VerifierProgram.readScalar
        let intro ← sumcheckRoundPoly 3 oodValue none
        pure ([], [(intro, fun x ↦ eqEval oodPoint x)])
    VerifierProgram.grindProofOfWork Whir.queryGrindingBits
    let queries ← sampleQueries (messageLog + level.logInvRate) level.queries
    let lam ← VerifierProgram.sampleChallenge
    let queryWeights := powers lam queries.length
    let words ← VerifierProgram.queryOpenings index queries
    let rows : List (List E) :=
      if index = 0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow
    let enforced := enforcedSum rows levelFolds queryWeights
    let intro ← sumcheckRoundPoly 3 enforced none
    let pending := pending ++ [(intro, fun x ↦ inducedWeight messageLog queries queryWeights x)]
    let s := glue lam s pending
    match rest with
    | [] => do
      let (tailFolds, target) ← tailRounds messageLog s.runningQuad
      let point := s.folds ++ tailFolds
      let weight := s.glued.foldl
        (fun weight claim ↦
          weight + claim.scalar * claim.weightAt (s.folds.drop claim.foldStart ++ tailFolds))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      let terminal := weight * multilinearEval residual tailFolds
      VerifierProgram.require (terminal = target)
    | _ :: _ => whirLevels logN laneFolds evaluateBasis (index + 1) rest s

/-- `verify_whir(transcript, log_n, log_inv_rate, target, root, evaluate_basis)`, the root being
commitment `0` (`whir.rs:141-265`). -/
def verifyWhir (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) : VerifierProgram
    Unit := do
  let config ← liftOption (Whir.ladder logN logInvRate)
  let quad ← sumcheckRoundPoly 3 target none
  whirLevels logN ((config.head?.map (·.fold)).getD 0) evaluateBasis 0 config ⟨quad, [], []⟩

/-- Read the stack's root (`verify_execution`, step 2, `lib.rs:235-237`): commitment `0`, the
shape level `0` opens it at. -/
def commitStack (logN logInvRate : ℕ) : VerifierProgram Unit := do
  let config ← liftOption (Whir.ladder logN logInvRate)
  match config with
  | [] => VerifierProgram.fail
  | level :: _ =>
    let (height, width) := levelShape logN level (2 ^ level.fold)
    VerifierProgram.readCommitment height width

/-- `verify_stacked_opening(transcript, root, stack_log, log_inv_rate, claims)`: batch the claims
with powers of one challenge into one WHIR opening (`lib.rs:122-139`). -/
def verifyStackedOpening (stackLog logInvRate : ℕ) (claims : List StackClaim) : VerifierProgram
    Unit := do
  let scales := powers (← VerifierProgram.sampleChallenge) claims.length
  verifyWhir stackLog logInvRate (dot scales (claims.map (·.2)))
    fun point ↦ dot scales (claims.map fun c ↦ c.1 point)

/-!
## Keccak, by GKR over its rounds (`keccak.rs`)

The protocol is `doc/leanvm/body/c-keccak-gkr.tex`; `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI`
(`crates/verifier/src/hash.rs:11-49`) are `keccakRC`, `keccakRho`, `keccakPi` of `Keccak.lean`.
A claim is a weighted sum of the bits of one state per segment, the weight of bit `j` of instance
`i` of pack `y` (sixteen consecutive steps) in segment `m` being
`eq(point, (y, m)) · weights[j] · mu[i]`; each layer turns a claim on the states after a round into
one on the states before it.

**Representation.**

* The Rust tabulates the embedding, `RMFE_EMBED` and `RMFE_PROJECT` (`keccak.rs:22-46`); it is
  derived here (`rmfe`), from integer polynomials over `GF(2)` as natural numbers, bit `i` the
  coefficient of `x^i`. Their loops are bounded by fuel: `carryless a b` by `b` (each step halves
  `b`), `carrylessDivmod a f` by the bit length of `a` plus one (each step lowers the bit length of
  the remainder when `f ≠ 0`; `f = 0` is never passed).
* A factor's inverse is the first `g` in `1 .. 2^degree - 1` that inverts the cofactor modulo the
  factor, by `List.find?`, `0` if none (every factor of `rmfeFactors` is irreducible, so one is
  found).
* The weight array `g` of `linear_transpose` is an array here, set where the Rust sets it.
-/

/-! ### Constants (`keccak.rs:14-17`) -/

/-- `EMBED_BITS`: a pack's bits embed in a polynomial of `24` coefficients (`keccak.rs:16`). -/
def embedBits : ℕ := 24

/-- `PRODUCT_BITS = 2 · EMBED_BITS − 1`: the product of two embeddings has `47` coefficients
(`keccak.rs:17`). -/
def productBits : ℕ := 2 * embedBits - 1

/-- The moduli the embedding is glued from, with the bits each holds. -/
def rmfeFactors : List (ℕ × ℕ) :=
  [(0b10, 1), (0b11, 1), (0b1011, 2), (0b1101, 2), (0b100101, 3), (0b101001, 3), (0b101111, 3)]

/-! ### The embedding (`RMFE_EMBED`, `RMFE_PROJECT`, `keccak.rs:22-46`) -/

/-- The loop of `carryless`: while `b ≠ 0`, add `a` if `b`'s low bit is set, then shift. -/
def carrylessAux : (fuel a b out : ℕ) → ℕ
  | 0, _, _, out => out
  | fuel + 1, a, b, out =>
    if b = 0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2 = 1 then out ^^^ a else out)

/-- `carryless a b`: the product of two binary polynomials. -/
def carryless (a b : ℕ) : ℕ := carrylessAux b a b 0

/-- The loop of `carrylessDivmod`: while the remainder is nonzero and no shorter than `f`,
subtract `f` shifted under its leading bit. -/
def carrylessDivmodAux : (fuel f quotient a : ℕ) → ℕ × ℕ
  | 0, _, quotient, a => (quotient, a)
  | fuel + 1, f, quotient, a =>
    if a ≠ 0 ∧ bitLength f ≤ bitLength a then
      let shift := bitLength a - bitLength f
      carrylessDivmodAux fuel f (quotient ||| (1 <<< shift)) (a ^^^ (f <<< shift))
    else (quotient, a)

/-- `carrylessDivmod a f`: the quotient and remainder of binary polynomials. -/
def carrylessDivmod (a f : ℕ) : ℕ × ℕ := carrylessDivmodAux (bitLength a + 1) f 0 a

/-- The parity of the set bits. -/
def bitParity (n : ℕ) : ℕ := ((List.range (bitLength n)).countP fun i ↦ n.testBit i) % 2

/-- The product of the moduli, by `carryless`. -/
def rmfeModulus : ℕ :=
  match rmfeFactors.map Prod.fst with
  | [] => 0
  | f :: fs => fs.foldl carryless f

/-- One factor's share of `rmfe`: its bits' embeddings (the residues,
lifted through the Chinese remainder theorem), and per bit the projection's mask, the product
coefficients whose parity is the bit. -/
def rmfeFactor (modulus f bits : ℕ) : List ℕ × List ℕ :=
  let cofactor := (carrylessDivmod modulus f).1
  let degree := bitLength f - 1
  let inverse := (((List.range (2 ^ degree)).drop 1).find? fun g ↦
    (carrylessDivmod (carryless (carrylessDivmod cofactor f).2 g) f).2 = 1).getD 0
  let lift := (carrylessDivmod (carryless cofactor inverse) modulus).2
  -- A residue is the polynomial taking the bits as its values at 0, 1 and infinity.
  let residues : List ℕ := if bits = 1 then [1] else if bits = 2 then [0b11, 0b10]
    else [0b011, 0b010, 0b110]
  let embed := residues.map fun r ↦ (carrylessDivmod (carryless lift r) modulus).2
  let masks := (List.range productBits).foldl (fun masks c ↦
    let g := (carrylessDivmod (1 <<< c) f).2
    let atZero := g % 2
    let atOne := bitParity g
    let values : List ℕ := if bits = 1 then [if f = 0b10 then atZero else atOne]
      else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
    List.zipWith (fun mask value ↦ mask ||| (value <<< c)) masks values)
    (List.replicate bits 0)
  (embed, masks)

/-- The embedding (`keccak.rs:22-24`): sixteen bits embed in a binary polynomial of degree at
most `23`, and a product of two embeddings projects to the AND of what they embed. Each unit
vector's embedding, and per bit of the projection the product coefficients it is the parity of;
the last bit rides the leading coefficient, which the residues do not see. -/
def rmfe : List ℕ × List ℕ :=
  let (embed, project) := rmfeFactors.foldl (fun (acc : List ℕ × List ℕ) (f, bits) ↦
    let (e, p) := rmfeFactor rmfeModulus f bits
    (acc.1 ++ e, acc.2 ++ p)) ([], [])
  (embed ++ [rmfeModulus], project ++ [1 <<< (productBits - 1)])

/-- `RMFE_EMBED` (`keccak.rs:25-28`). -/
def rmfeEmbed : List ℕ := rmfe.1

/-- `RMFE_PROJECT` (`keccak.rs:29-46`). -/
def rmfeProject : List ℕ := rmfe.2

/-! ### Claims and the round's linear map (`keccak.rs:70-113`) -/

/-- `Claim` (`keccak.rs:70-75`): a claim's value, the weight of each instance of a pack, its point
(a pack index, then a segment index), and the weight of each bit position. -/
structure KeccakClaim where
  /-- The claimed value. -/
  value : E
  /-- The weight of each instance of a pack. -/
  mu : List E
  /-- Its point: a pack index, then a segment index. -/
  point : List E
  /-- The weight of each bit position. -/
  weights : List E
  deriving Inhabited

/-- `along(j, k)`: the position `k` columns along from `j`, in the same row and slice
(`keccak.rs:77-81`). -/
def keccakAlong (j k : ℕ) : ℕ :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

/-- `linear_transpose(w)` (`keccak.rs:83-101`): the transpose of θ, ρ, π on weight
vectors, `⟨w, L(a)⟩ = ⟨Lᵀ(w), a⟩`. `g` is the weight each position of θ's output carries. -/
def keccakLinearTranspose (w : List E) : List E :=
  let w := w.toArray
  let g : Array E := (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns : Array E := ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

/-- `instance_weights(s)` (`keccak.rs:103-113`): the instance weights of a claim made
at the polynomial point `s`, each unit vector's embedding at `s`. -/
def keccakInstanceWeights (s : E) : List E :=
  let sPowers := powers s embedBits
  rmfeEmbed.map fun e ↦
    sumE ((List.range embedBits).filterMap fun b ↦
      if e.testBit b then some (sPowers.getD b 0) else none)

/-! ### A layer (`keccak.rs:115-196`) -/

/-- Step 3 of a layer, the pack and the segment (`keccak.rs:152-161`): an equality-mode round
per coordinate of the claim's point, the value scaled by `1 + r + challenge`. The new value, the
product of the scales, and the challenges. -/
def keccakPackRounds : List E → E → E → VerifierProgram (E × E × List E)
  | [], value, scale => return (value, scale, [])
  | r :: rs, value, scale => do
    let message ← sumcheckRoundPoly 3 value (some r)
    let challenge ← VerifierProgram.sampleChallenge
    let (value, scale, point) ← keccakPackRounds rs
      ((1 + r + challenge) * polyEval message challenge) (scale * (1 + r + challenge))
    return (value, scale, challenge :: point)

/-- `verify_layer(transcript, shape, step, claim)` (`keccak.rs:115-196`): a claim on the states
`step` layers below the committed outputs becomes one on the states a layer further down. The Rust
splits `eq(local, j)`, `j = 64 · lane + z`, into `eq_z[z] · eq_lane[lane]` (`keccak.rs:166-189`);
here it is the one kernel `eqKernel localPoint`, the same values. -/
def verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) : VerifierProgram KeccakClaim := do
  let packBits := logSteps - 4
  -- 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
  let product ← VerifierProgram.readScalars productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  -- iota flips known positions of lane 0 in every instance.
  let segments := eqKernel (claim.point.drop packBits)
  let iota := sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  VerifierProgram.require (projected + iota * sumE claim.mu = claim.value)
  -- 2] At a random point a pack is one field element, and the polynomial's value a sumcheck
  -- claim.
  let s ← VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  -- 3] The pack and the segment.
  let (value, scale, point) ← keccakPackRounds claim.point (polyEval product s) 1
  -- 4] The bit position: `Σ_j w[j] (κ T[j] + (κ + T[j + 1]) T[j + 2])`.
  let (localPoint, value) ← sumcheck value 4 (List.replicate keccakLocalBits none)
  let t ← VerifierProgram.readScalars 3
  let eq := eqKernel localPoint
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  VerifierProgram.require
    (scale * dot (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2) = value)
  -- 5] `t[k] = Σ_j eq[j] T[j + k]`: one claim on the state before chi, then on the round's
  -- input through the linear map.
  let beta ← VerifierProgram.sampleChallenge
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

/-- The layers, `step` from `0` to `KECCAK_DEPTH - 1` (`keccak.rs:264-267`). -/
def keccakLayers (logSteps : ℕ) : List ℕ → KeccakClaim → VerifierProgram KeccakClaim
  | [], claim => return claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayer logSteps step claim
    keccakLayers logSteps steps claim

/-! ### Opening `q_keccak` (`keccak.rs:198-294`) -/

/-- The weights of `open` (`keccak.rs:208-221`): the weight a claim puts on each
`(slot, z)`, its position weights on the slots of the states it speaks of, scaled by the segment;
`first` is the state segment `0` claims, and only the first `count` segments' states are committed.
The slots above the states (`qkeccakSlots …`), which carry `KECCAK` columns, weigh nothing. -/
def keccakSlotWeights (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) : List (List E) :=
  let segments := eqKernel (claim.point.drop (logSteps - 4))
  let weights := claim.weights.toArray
  let rows : Array (Array E) := (List.range count).foldl (fun rows segment ↦
    (List.range keccakBits).foldl (fun rows j ↦
      rows.modify (25 * (first + segment) + j / 64) fun row ↦
        row.setIfInBounds (j % 64) (segments.getD segment 0 * weights.getD j 0)) rows)
    (Array.replicate (2 ^ qkeccakSlotBits) (Array.replicate 64 0))
  rows.toList.map Array.toList

/-- `open(transcript, shape, claim, first, count, value)` (`keccak.rs:198-223`): a sumcheck over
the slot; the point it ends on, the weight the claim puts on each slice there, and what is left to
match. The sumcheck draws nothing from the weights, so computing them after it, as the pin does,
or before is the same. The Rust sums each slot's row scaled by `eq(slot, ·)` (`eq_kernel(&slot)`);
here the table of rows is folded by the slot's challenges, the same values. -/
def keccakOpen (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    VerifierProgram (List E × List E × E) := do
  let (slot, value) ← sumcheck value 3 (List.replicate qkeccakSlotBits none)
  let rows := slot.foldl (fun rows challenge ↦
    (List.range (rows.length / 2)).map fun i ↦
      List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) (keccakSlotWeights logSteps claim first count)
  return (slot, rows.headD [], value)

/-- The first claim of `verify_keccak` (`keccak.rs:247-263`), on every segment's output at
`instance` and the segment `segment`: the last segment's output is the permutation's, claimed by
the table's lanes `output`, the others' `committed`; the lanes are combined as words at
`lanePoint`, bit `z` of a word weighing `x^z`. -/
def keccakFirstClaim (inst segment lanePoint output : List E) (committed : E) : KeccakClaim :=
  let lanes := eqKernel lanePoint
  let weights := (List.range keccakBits).map fun j ↦ lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))
  let last := (eqKernel segment).getD (keccakSegments - 1) 0 * dot (lanes.take 25) output
  ⟨committed + last, eqKernel (inst.take 4), inst.drop 4 ++ segment, weights⟩

/-- `verify_keccak(transcript, shape, instance, output)` (`keccak.rs:225-294`): the reduction, a
random claim on every segment's output at `instance`, `KECCAK_DEPTH` layers down to the committed
inputs. The last segment's output is the permutation's, claimed by the table's lanes `output` at
`instance`; the others are committed. It leaves openings of `q_keccak`: the committed outputs as
words at one point (column claims), and the column's 64 slices at another (the point and the
slices, for ring switching). The Rust first checks the shape (`keccak.rs:243-246`), which the
`KECCAK` table's point and lanes always meet, its log-height at least `keccakMinStepsLog`. -/
def verifyKeccak (logSteps : ℕ) (inst output : List E) : VerifierProgram
    (List ColumnClaim × List E × List E) := do
  let packBits := logSteps - 4
  let rLow := inst.take 4
  let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
  let lanePoint ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← if 1 < keccakSegments then VerifierProgram.readScalar else pure 0
  let first := keccakFirstClaim inst segment lanePoint output committed
  let claim ← keccakLayers logSteps (List.range keccakDepth) first
  -- The committed outputs, whose instance weights are an eq already: slice 0 holds the slot's
  -- weight, the others `x^z` times it.
  let outputs ← if 1 < keccakSegments then do
      let (slot, weights, value) ← keccakOpen logSteps first 1 (keccakSegments - 1) committed
      let word ← VerifierProgram.readScalar
      VerifierProgram.require (weights.headD 0 * word = value)
      pure [(⟨qkeccak, rLow ++ inst.drop 4 ++ slot, word⟩ : ColumnClaim)]
    else pure []
  -- The inputs: the instances of a pack first, then the slot.
  let (low, value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot, weights, value) ← keccakOpen logSteps claim 0 keccakSegments value
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require (multilinearEval claim.mu low * dot weights slices = value)
  return (outputs, low ++ claim.point.take packBits ++ slot, slices)

/-!
## Ring switching (`crates/verifier/src/ring_switch.rs`)

The 64 claims `s[i] = z(i, point)` on `q_keccak`'s bit slices become one dense claim
`Σ_u W(u) q_keccak(u) = target` on the committed column.
-/

/-- `RING_MAP_SHIFTS` (`ring_switch.rs:9`; `COMPOSITION_SHIFTS`,
`crates/pcs/src/ring_switch.rs:82`): the Frobenius shifts of the six stages composing `Φ`, one
challenge each. -/
def ringMapShifts : List ℕ := [32, 16, 8, 4, 2, 1]

/-- `ring_map(value, challenges)`: `a ↦ a + f_p · a^(2^shift)`, stage by stage
(`ring_switch.rs:11-17`). -/
def phiMap (value : E) (challenges : List E) : E :=
  (List.zip challenges ringMapShifts).foldl
    (fun value (challenge, shift) ↦ value + challenge * value ^ (2 ^ shift)) value

/-- `ring_weight(r, r_prime, coefficients)`: `Σ_k c_k Π_n (1 + r_n^(2^k) + r'_n)`
(`ring_switch.rs:19-34`). -/
def ringWeight (r rPrime coefficients : List E) : E :=
  (coefficients.foldl (fun (acc : E × List E) c ↦
    let product := (List.zip acc.2 rPrime).foldl
      (fun product (value, challenge) ↦ product * (1 + value + challenge)) c
    (acc.1 + product, acc.2.map (· ^ 2))) (0, r)).1

/-- The Frobenius coefficients of the drawn map, `Φ(a) = Σ_{k < 64} c_k a^(2^k)`
(`ring_switch.rs:42-50`). -/
def ringCoefficients (challenges : List E) : List E :=
  (List.range kBits).map fun k ↦
    ((List.zip challenges ringMapShifts).filter fun (_, s) ↦ k &&& s ≠ 0).foldl
      (fun acc (f, s) ↦ acc * f ^ (2 ^ (k % s))) 1

/-- `ring_switch(point, s, transcript)` (`ring_switch.rs:36-54`): draw the map, and return the
target `Σ_i g^i Φ(s_i)` and the weight `W(u) = Φ(eq(point, u))` as a function of the opening
point. -/
def ringSwitch (point s : List E) : VerifierProgram (E × (List E → E)) := do
  let challenges ← VerifierProgram.sampleChallenges ringMapShifts.length
  let coefficients := ringCoefficients challenges
  let target := polyEval (s.map (phiMap · challenges)) gen
  return (target, fun rPrime ↦ ringWeight point rPrime coefficients)

open LeanVM.Semantics LeanVM.Protocol.KeccakHash



/-! ## From `LeanVM.Facts.Verifier`

Ported from leanVM `formal/lean_vm/LeanVM/Facts/Verifier.lean` (lines 36-63): the selector-point
facts, `yE`, `packBits`, `pack`. Its `KECCAK` slot facts (leanISA layout), `seed` and `verify` (the
deployed duplex verifier) are not ported. -/


/-- Dropping the low `v` coordinates of a selector point leaves the selector point of the
selector shifted by `v`. -/
theorem selectorPoint_drop (selector length v : ℕ) :
    (selectorPoint selector length).drop v = selectorPoint (selector >>> v) (length - v) := by
  apply List.ext_getElem (by simp [selectorPoint])
  intro i _ _
  simp [selectorPoint, Nat.shiftRight_add]

/-- `stack_point` as the point, then the selector point's coordinates above the window. -/
theorem Placement.stackPoint_eq_drop (p : Placement) (point : List E) (stackLog : ℕ) :
    p.stackPoint point stackLog =
      point ++ (selectorPoint p.index stackLog).drop p.variableCount := by
  rw [selectorPoint_drop, Placement.stackPoint]


/-- `E(0, 1)`, the tower generator `y` with `y^3 = y + 1`. -/
def yE : E := E.ofLimbs 0 1 0

/-- `PACK_BITS` (`crates/verifier/src/keccak.rs:14`): a pack is `2 ^ PACK_BITS` consecutive
steps. -/
def packBits : ℕ := 4

/-- The steps of a pack, `2 ^ PACK_BITS = 16`. -/
def pack : ℕ := 16

theorem pack_eq : pack = 2 ^ packBits := rfl

end LeanVM.Protocol.Verifier

end
end BroadLvmVCore

section BroadLvmKeccakRmfeLit
-- Split out of `LvmKeccakRmfe` (BS-1): the literals of the embedding and the kernel check of the
-- embedding lemma, which need only `LvmVCore`, so they build beside the Keccak bit/linear chain.
-- The check `rmfeOk_lit` (statement unchanged) is now proved by two small kernel checks on
-- natural numbers (`rowsOk_lit`, `colsOk_lit`) and a bridge, instead of one `decide +kernel` on
-- bit lists (61 s, 8.5 GB → about 5 s).


/-!
# The RMFE literals and the kernel check of the embedding lemma

See `LvmKeccakRmfe` for the lemma over `E`. Here: `RMFE_EMBED`, `RMFE_PROJECT` as literals
(`rmfeEmbed_eq`, `rmfeProject_eq`), and `rmfeOk_lit`, the embedding lemma on unit vectors as a
boolean: for `a, b, i < 16`, the parity of the coefficients of `emb_a · emb_b` selected by
`mask_i` is `[i = a = b]`.

The kernel does not check `rmfeOk` directly. Per pair `(a, b)` it computes the carry-less product
`P = emb_a · emb_b` as a number (`clmulN`) and the 16 parities at once, as the XOR of the columns
`col_c` (bit `i` of `col_c` is bit `c` of `mask_i`) over the set bits `c` of `P` (`rowOf`);
`rowsOk_lit` checks that this is `2^a` if `a = b` and `0` otherwise (the kernel runs `rowsOkH`,
one pass over the columns), `colsOk_lit` checks the columns against `RMFE_PROJECT`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier

section

/-! ## The literals -/

/-- `RMFE_EMBED` (`keccak.rs:25-28`), in decimal. -/
def embedLit : List ℕ := [4244747, 8354290, 4935178, 7500812, 5461978, 1907870, 310894, 7885382,
  621788, 1089150, 2036820, 2178300, 5045448, 7821168, 1602438, 8489494]

/-- `RMFE_PROJECT` (`keccak.rs:29-46`), in decimal. -/
def projectLit : List ℕ := [1, 140737488355327, 43218598786281, 32136906789799, 111925089164473,
  101951566367639, 112771593653537, 102871349771039, 126754541004432, 60819261648545,
  20682647020959, 30409630824272, 11891857888673, 6939470531743, 76314673122000, 70368744177664]

set_option maxRecDepth 100000 in
theorem rmfeEmbed_eq : rmfeEmbed = embedLit := by decide +kernel

/-! ## `RMFE_PROJECT` with the powers of `x` carried along (GOLF3)

`rmfeFactor`'s masks reduce `x^c` modulo the factor by a long division per `c < 47`; the kernel check runs them
by a fold that carries `x^c mod f` instead (`masksS`, one shift and at most one `xor` per step): `carrylessDivmod`
of `x^(c+1)` is one `stepR` of that of `x^c` (`cdm_pow_succ`). -/

private theorem bl_le_iff (n k : ℕ) : bitLength n ≤ k ↔ n < 2 ^ k := by
  unfold bitLength
  split_ifs with h
  · subst h; simp
  · rw [Nat.add_one_le_iff]; exact Nat.log2_lt h

private theorem lt_bl_iff (n k : ℕ) : k < bitLength n ↔ 2 ^ k ≤ n := by
  rw [← Nat.not_le, bl_le_iff, Nat.not_lt]

private theorem bl_pos {n : ℕ} (h : n ≠ 0) : 0 < bitLength n := by
  rw [lt_bl_iff, pow_zero]; exact Nat.one_le_iff_ne_zero.2 h

private theorem bl_shl1 {a : ℕ} (h : a ≠ 0) : bitLength (a <<< 1) = bitLength a + 1 := by
  have hp := bl_pos h
  apply Nat.le_antisymm
  · rw [bl_le_iff, Nat.shiftLeft_eq, pow_one, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right ((bl_le_iff a _).1 le_rfl) (by norm_num)
  · rw [Nat.add_one_le_iff, lt_bl_iff, Nat.shiftLeft_eq, pow_one]
    have h1 := (lt_bl_iff a (bitLength a - 1)).1 (by omega)
    calc 2 ^ bitLength a = 2 ^ (bitLength a - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      _ ≤ a * 2 := Nat.mul_le_mul_right 2 h1

private theorem bl_shl {a : ℕ} (h : a ≠ 0) : ∀ s, bitLength (a <<< s) = bitLength a + s
  | 0 => by simp
  | s + 1 => by
    have h' : a <<< s ≠ 0 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_ne_zero h (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos s))
    rw [Nat.shiftLeft_add, bl_shl1 h', bl_shl h s]; omega

/-- Two numbers of the same bit length `m + 1` differ below bit `m`. -/
private theorem xor_lt_of_top {a b m : ℕ} (ha1 : 2 ^ m ≤ a) (ha2 : a < 2 ^ (m + 1)) (hb1 : 2 ^ m ≤ b)
    (hb2 : b < 2 ^ (m + 1)) : a ^^^ b < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · have t : ∀ x, 2 ^ m ≤ x → x < 2 ^ (m + 1) → x.testBit m = true := fun x h1 h2 => by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.div_eq_of_lt_le (k := 1) (by rw [one_mul]; exact h1) (by rw [pow_succ] at h2; omega)]
    rw [t a ha1 ha2, t b hb1 hb2]; rfl
  · have hp : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]; rfl

private theorem bl_xor_lt {f a : ℕ} (hf : f ≠ 0) (ha : a ≠ 0) (h : bitLength f ≤ bitLength a) :
    bitLength (a ^^^ (f <<< (bitLength a - bitLength f))) < bitLength a := by
  have hb := bl_shl hf (bitLength a - bitLength f)
  rw [show bitLength f + (bitLength a - bitLength f) = bitLength a by omega] at hb
  have hpa := bl_pos ha
  obtain ⟨m, hm⟩ : ∃ m, bitLength a = m + 1 := ⟨bitLength a - 1, by omega⟩
  rw [hm] at hb ⊢
  rw [Nat.lt_add_one_iff, bl_le_iff]
  refine xor_lt_of_top ((lt_bl_iff _ _).1 (by omega)) ((bl_le_iff _ _).1 hm.le) ((lt_bl_iff _ _).1 (by omega))
    ((bl_le_iff _ _).1 hb.le)

private theorem shl_xor_shl (a f s : ℕ) : (a <<< 1) ^^^ (f <<< (s + 1)) = (a ^^^ (f <<< s)) <<< 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  rcases i with _ | i
  · simp
  · simp only [ge_iff_le, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel,
      Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-- One step of `x^c mod f` to `x^(c+1) mod f`. -/
private def stepR (f r : ℕ) : ℕ := bif Nat.ble (bitLength f) (bitLength (r <<< 1)) then (r <<< 1) ^^^ f else r <<< 1

private theorem cdm_red {f a : ℕ} (h : bitLength a < bitLength f) :
    ∀ (n q : ℕ), (carrylessDivmodAux n f q a).2 = a
  | 0, _ => rfl
  | n + 1, q => by
    rw [carrylessDivmodAux, if_neg (fun h' => absurd h'.2 (by omega))]

private theorem cdm_shl_red {f a : ℕ} (hf : f ≠ 0) (hr : bitLength a < bitLength f) (fuel q q' : ℕ) :
    (carrylessDivmodAux (fuel + 1) f q' (a <<< 1)).2 = stepR f (carrylessDivmodAux fuel f q a).2 := by
  rw [cdm_red hr fuel q, stepR]
  by_cases hc : bitLength f ≤ bitLength (a <<< 1)
  · have hfp := bl_pos hf
    have ha1 : a <<< 1 ≠ 0 := fun h0 => by rw [h0] at hc; simp [bitLength] at hc; omega
    have ha : a ≠ 0 := fun h0 => by rw [h0] at ha1; exact ha1 rfl
    have hl1 := bl_shl1 ha
    have hsh : bitLength (a <<< 1) - bitLength f = 0 := by omega
    have hx := bl_xor_lt hf ha1 hc
    rw [hsh, Nat.shiftLeft_zero] at hx
    rw [carrylessDivmodAux, if_pos ⟨ha1, hc⟩]
    simp only [hsh, Nat.shiftLeft_zero]
    rw [cdm_red (by omega), Nat.ble_eq_true_of_le hc]
    rfl
  · rw [carrylessDivmodAux, if_neg (fun h => hc h.2)]
    rw [show Nat.ble (bitLength f) (bitLength (a <<< 1)) = false from
      Bool.eq_false_iff.2 fun h => hc (Nat.le_of_ble_eq_true h)]
    rfl

private theorem cdm_shl {f : ℕ} (hf : f ≠ 0) : ∀ (fuel a q q' : ℕ), bitLength a < fuel + bitLength f →
    (carrylessDivmodAux (fuel + 1) f q' (a <<< 1)).2 = stepR f (carrylessDivmodAux fuel f q a).2 := by
  intro fuel
  induction fuel with
  | zero => intro a q q' h; exact cdm_shl_red hf (by omega) 0 q q'
  | succ k ih =>
    intro a q q' h
    by_cases hr : bitLength a < bitLength f
    · exact cdm_shl_red hf hr _ q q'
    · have hle : bitLength f ≤ bitLength a := by omega
      have hfp := bl_pos hf
      have ha : a ≠ 0 := fun h0 => by rw [h0] at hle; simp [bitLength] at hle; omega
      have hl1 := bl_shl1 ha
      have ha1 : a <<< 1 ≠ 0 := fun h0 => by rw [h0] at hl1; simp [bitLength] at hl1
      have e1 : carrylessDivmodAux (k + 1) f q a = carrylessDivmodAux k f (q ||| (1 <<< (bitLength a - bitLength f)))
          (a ^^^ (f <<< (bitLength a - bitLength f))) := by
        rw [carrylessDivmodAux, if_pos ⟨ha, hle⟩]
      have e2 : carrylessDivmodAux (k + 1 + 1) f q' (a <<< 1) = carrylessDivmodAux (k + 1) f
          (q' ||| (1 <<< (bitLength (a <<< 1) - bitLength f)))
          ((a <<< 1) ^^^ (f <<< (bitLength (a <<< 1) - bitLength f))) := by
        rw [carrylessDivmodAux, if_pos ⟨ha1, by omega⟩]
      rw [e1, e2, hl1, show bitLength a + 1 - bitLength f = bitLength a - bitLength f + 1 by omega,
        shl_xor_shl]
      exact ih _ _ _ (by have := bl_xor_lt hf ha hle; omega)

private theorem bl_one_shl (c : ℕ) : bitLength (1 <<< c) = c + 1 := by
  rw [bl_shl one_ne_zero, show bitLength 1 = 1 from rfl, Nat.add_comm]

/-- `x^(c+1) mod f` is one `stepR` of `x^c mod f`. -/
private theorem cdm_pow_succ {f : ℕ} (hf : f ≠ 0) (c : ℕ) :
    (carrylessDivmod (1 <<< (c + 1)) f).2 = stepR f (carrylessDivmod (1 <<< c) f).2 := by
  rw [carrylessDivmod, carrylessDivmod, bl_one_shl, bl_one_shl, Nat.shiftLeft_add]
  exact cdm_shl hf _ _ _ _ (by rw [bl_one_shl]; omega)

private theorem cdm_pow_zero {f : ℕ} (hf : 2 ≤ bitLength f) : (carrylessDivmod (1 <<< 0) f).2 = 1 :=
  cdm_red (by rw [bl_one_shl]; omega) _ _

/-- One step of `rmfeFactor`'s masks, at the residue `g = x^c mod f`. -/
private def mstep (f bits : ℕ) (masks : List ℕ) (c g : ℕ) : List ℕ :=
  let atZero := g % 2
  let atOne := bitParity g
  let values : List ℕ := if bits = 1 then [if f = 0b10 then atZero else atOne]
    else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
  List.zipWith (fun mask value ↦ mask ||| (value <<< c)) masks values

/-- `rmfeFactor`'s masks with `x^c mod f` carried along (`rmfeFactor_snd`). -/
private def masksS (f bits : ℕ) : List ℕ :=
  ((List.range productBits).foldl (fun (st : List ℕ × ℕ) c ↦ (mstep f bits st.1 c st.2, stepR f st.2))
    (List.replicate bits 0, 1)).1

private theorem foldl_carry {β : Type} (F : β → ℕ → ℕ → β) (G : ℕ → ℕ) (step : ℕ → ℕ)
    (hG : ∀ c, G (c + 1) = step (G c)) : ∀ (n k : ℕ) (m : β),
    ((List.range' k n).foldl (fun (st : β × ℕ) c ↦ (F st.1 c st.2, step st.2)) (m, G k)).1 =
      (List.range' k n).foldl (fun m c ↦ F m c (G c)) m
  | 0, _, _ => rfl
  | n + 1, k, m => by
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, ← hG]
    exact foldl_carry F G step hG n (k + 1) _

private theorem foldl_carry' {β : Type} (F : β → ℕ → ℕ → β) (G : ℕ → ℕ) (step : ℕ → ℕ)
    (hG : ∀ c, G (c + 1) = step (G c)) (n k : ℕ) (m : β) (g0 : ℕ) (h0 : g0 = G k) :
    ((List.range' k n).foldl (fun (st : β × ℕ) c ↦ (F st.1 c st.2, step st.2)) (m, g0)).1 =
      (List.range' k n).foldl (fun m c ↦ F m c (G c)) m := by
  subst h0; exact foldl_carry F G step hG n k m

private theorem rmfeFactor_snd (modulus : ℕ) {f : ℕ} (hf : 2 ≤ bitLength f) (bits : ℕ) :
    (rmfeFactor modulus f bits).2 = masksS f bits := by
  have hf0 : f ≠ 0 := fun h => by rw [h] at hf; simp [bitLength] at hf
  have h := foldl_carry' (mstep f bits) (fun c ↦ (carrylessDivmod (1 <<< c) f).2) (stepR f)
    (cdm_pow_succ hf0) productBits 0 (List.replicate bits 0) 1 (cdm_pow_zero hf).symm
  rw [← List.range_eq_range'] at h
  rw [masksS, h]
  dsimp only [rmfeFactor, mstep]

/-- `rmfeFactor`'s embedding half. -/
private def rmfeEmbOf (modulus f bits : ℕ) : List ℕ := (rmfeFactor modulus f bits).1

/-- `rmfeFactor`'s masks, by `masksS` when `f` has degree at least `1`. -/
private def masksS' (modulus f bits : ℕ) : List ℕ :=
  if 2 ≤ bitLength f then masksS f bits else (rmfeFactor modulus f bits).2

private theorem rmfeFactor_eq (modulus f bits : ℕ) :
    rmfeFactor modulus f bits = (rmfeEmbOf modulus f bits, masksS' modulus f bits) := by
  unfold rmfeEmbOf masksS'
  split_ifs with h
  · exact Prod.mk.eta.symm.trans (congrArg (Prod.mk _) (rmfeFactor_snd modulus h bits))
  · exact Prod.mk.eta.symm

set_option maxRecDepth 100000 in
theorem rmfeProject_eq : rmfeProject = projectLit := by
  unfold rmfeProject rmfe
  simp only [rmfeFactor_eq]
  decide +kernel

theorem rmfeEmbed_length : rmfeEmbed.length = 16 := by rw [rmfeEmbed_eq]; rfl

theorem rmfeProject_length : rmfeProject.length = 16 := by rw [rmfeProject_eq]; rfl

/-! ## The kernel check -/

/-- The low `k` bits of `n`, as a list. -/
def bitsFrom : ℕ → ℕ → List Bool
  | _, 0 => []
  | n, k + 1 => decide (n % 2 = 1) :: bitsFrom (n / 2) k

/-- The sum of two binary polynomials. -/
def xorL : List Bool → List Bool → List Bool
  | [], l => l
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ^^ y) :: xorL xs ys

/-- The product of two binary polynomials. -/
def mulGF2 : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: A, B => xorL (if a then B else []) (false :: mulGF2 A B)

/-- The parity of the coefficients of `M` that `mask` selects, among the first `47`. -/
def parityL (mask : ℕ) (M : List Bool) : Bool :=
  (List.range 47).foldl (fun acc c ↦ acc ^^ (mask.testBit c && M.getD c false)) false

/-- The embedding lemma on unit vectors, as a boolean. -/
def rmfeOk (emb proj : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦ (List.range 16).all fun i ↦
    parityL (proj.getD i 0) (mulGF2 (bitsFrom (emb.getD a 0) 24) (bitsFrom (emb.getD b 0) 24)) ==
      (i == a && a == b)

theorem bitsFrom_getD : ∀ (n k c : ℕ), (bitsFrom n k).getD c false = (decide (c < k) && n.testBit c)
  | n, 0, c => by simp [bitsFrom]
  | n, k + 1, 0 => by simp [bitsFrom, Nat.testBit_zero]
  | n, k + 1, c + 1 => by
    rw [bitsFrom, List.getD_cons_succ, bitsFrom_getD (n / 2) k c, Nat.testBit_div_two]
    simp

/-! ## The check on numbers -/

/-- The carry-less product of the binary polynomial `A` (a bit list, lowest first) and `y`. -/
def clmulN : List Bool → ℕ → ℕ
  | [], _ => 0
  | a :: A, y => cond a y 0 ^^^ (clmulN A y <<< 1)

/-- The columns of `RMFE_PROJECT`: bit `i` of `colLit[c]` is bit `c` of `RMFE_PROJECT[i]`. -/
def colLit : List ℕ := [14079, 9386, 9386, 9366, 28082, 4702, 18438, 30526, 7402, 19370, 16214,
  25330, 6302, 3974, 894, 16874, 29034, 22998, 15986, 27166, 24070, 31550, 22506, 29802, 7446,
  3058, 18270, 15558, 9150, 24682, 22826, 14038, 9394, 9374, 9350, 28094, 4714, 18474, 30486,
  7410, 19358, 16198, 25342, 6314, 4010, 854, 49650]

/-- The sixteen parities of `P` at once: the XOR of the columns `cols[c]` over the set bits `c`
of `P`, `c < 47`. -/
def rowOf (P : ℕ) (cols : List ℕ) : ℕ :=
  (List.range 47).foldl (fun acc c ↦ bif P.testBit c then acc ^^^ cols.getD c 0 else acc) 0

/-- Per pair `(a, b)`, the parities of `emb_a · emb_b` are `2^a` if `a = b`, `0` otherwise. -/
def rowsOk (emb cols : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦
    rowOf (clmulN (bitsFrom (emb.getD a 0) 24) (emb.getD b 0 % 2 ^ 24)) cols ==
      bif a == b then 1 <<< a else 0

/-- `cols` are the columns of `proj`. -/
def colsOk (proj cols : List ℕ) : Bool :=
  (List.range 16).all fun i ↦ (List.range 47).all fun c ↦
    (cols.getD c 0).testBit i == (proj.getD i 0).testBit c

/-- `rowOf` in one pass over the columns, halving `P` (`rowOf_eq_H`): no `getD`, no `testBit`. -/
def rowOfH : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | P, col :: cs, acc => rowOfH (P / 2) cs (cond (Nat.beq (P % 2) 1) (acc ^^^ col) acc)

/-- `rowsOk` through `rowOfH` (`rowsOk_eq_H`), the form the kernel decides. -/
def rowsOkH (emb cols : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦
    rowOfH (clmulN (bitsFrom (emb.getD a 0) 24) (emb.getD b 0 % 2 ^ 24)) cols 0 ==
      bif a == b then 1 <<< a else 0

private theorem foldl_rowOf (P : ℕ) (cols : List ℕ) : ∀ (n k acc : ℕ), k + n ≤ cols.length →
    (List.range' k n).foldl (fun acc c ↦ bif P.testBit c then acc ^^^ cols.getD c 0 else acc) acc =
      rowOfH (P / 2 ^ k) ((cols.drop k).take n) acc
  | 0, k, acc, _ => by simp [rowOfH]
  | n + 1, k, acc, h => by
    have hk : k < cols.length := by omega
    rw [List.range'_succ, List.foldl_cons, foldl_rowOf P cols n (k + 1) _ (by omega),
      List.drop_eq_getElem_cons hk, List.take_succ_cons, rowOfH, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
      List.getD_eq_getElem _ _ hk, Nat.testBit_eq_decide_div_mod_eq]
    congr 1

theorem rowOf_eq_H (P : ℕ) {cols : List ℕ} (h : cols.length = 47) : rowOf P cols = rowOfH P cols 0 := by
  rw [rowOf, List.range_eq_range', foldl_rowOf P cols 47 0 0 (by omega)]
  simp [← h]

theorem rowsOk_eq_H {emb cols : List ℕ} (h : cols.length = 47) : rowsOk emb cols = rowsOkH emb cols := by
  simp only [rowsOk, rowsOkH, rowOf_eq_H _ h]

section SymPn
open Polynomial

/-! ## `clmulN` is symmetric (GOLF3: `rowsOk_lit` checks the pairs `a ≤ b` only) -/

/-- A natural number's bits as a polynomial over `ZMod 2` (proof help). -/
private noncomputable def pn (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if n.testBit i then X ^ i else 0

private theorem coeff_pn (n i : ℕ) : (pn n).coeff i = if n.testBit i then 1 else 0 := by
  unfold pn
  rw [finsetSum_coeff]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff i), coeff_X_pow, coeff_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hi
    rw [Finset.mem_range, Nat.not_lt] at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hi))]
    simp

private theorem pn_inj {a b : ℕ} (h : pn a = pn b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_pn] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private theorem pn_xor (a b : ℕ) : pn (a ^^^ b) = pn a + pn b := by
  ext i
  rw [coeff_add, coeff_pn, coeff_pn, coeff_pn, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private theorem pn_shl1 (a : ℕ) : pn (a <<< 1) = X * pn a := by
  ext i
  rcases i with _ | i
  · rw [coeff_X_mul_zero, coeff_pn, Nat.testBit_shiftLeft]; simp
  · rw [coeff_X_mul, coeff_pn, coeff_pn, Nat.testBit_shiftLeft]; simp

private theorem pn_zero : pn 0 = 0 := by simp [pn]

private theorem pn_mod_succ (x k : ℕ) :
    pn (x % 2 ^ (k + 1)) = (if x % 2 = 1 then 1 else 0) + X * pn (x / 2 % 2 ^ k) := by
  ext i
  rcases i with _ | i
  · rw [coeff_add, coeff_X_mul_zero, add_zero, coeff_pn]
    by_cases h : x % 2 = 1 <;> simp [h, Nat.testBit_zero]
  · rw [coeff_add, coeff_X_mul, coeff_pn, coeff_pn]
    by_cases h : x % 2 = 1 <;> simp [h, Nat.testBit_mod_two_pow, Nat.testBit_div_two, coeff_one]

private theorem pn_clmulN (y : ℕ) : ∀ (k x : ℕ), pn (clmulN (bitsFrom x k) y) = pn (x % 2 ^ k) * pn y
  | 0, x => by simp [bitsFrom, clmulN, pn_zero, Nat.mod_one]
  | k + 1, x => by
    rw [bitsFrom, clmulN, pn_xor, pn_shl1, pn_clmulN y k (x / 2), pn_mod_succ]
    by_cases h : x % 2 = 1 <;> simp [h, pn_zero] <;> ring

private theorem clmulN_comm (x y : ℕ) :
    clmulN (bitsFrom x 24) (y % 2 ^ 24) = clmulN (bitsFrom y 24) (x % 2 ^ 24) := by
  apply pn_inj
  rw [pn_clmulN, pn_clmulN, mul_comm]

/-- `rowOfH` by `List.rec` (the kernel runs it a quarter faster than the structural recursion). -/
private noncomputable def rowOfR (P : ℕ) (cols : List ℕ) (acc : ℕ) : ℕ :=
  (List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun col _ ih P acc => ih (P / 2) (cond (Nat.beq (P % 2) 1) (acc ^^^ col) acc)) cols) P acc

private theorem rowOfR_eq : ∀ (cols : List ℕ) (P acc : ℕ), rowOfR P cols acc = rowOfH P cols acc
  | [], _, _ => rfl
  | col :: cs, P, acc => by rw [rowOfH, ← rowOfR_eq cs]; rfl

/-- `clmulN` by `List.rec`. -/
private noncomputable def clmulR (A : List Bool) (y : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => cond a y 0 ^^^ (ih <<< 1)) A

private theorem clmulR_eq (y : ℕ) : ∀ A, clmulR A y = clmulN A y
  | [] => rfl
  | a :: A => by rw [clmulN, ← clmulR_eq y A]; rfl

/-- `rowsOkH` on the pairs `a ≤ b` (the others by `clmulN_comm`). -/
private noncomputable def rowsOkHalf (emb cols : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦ Nat.blt b a ||
    rowOfR (clmulR (bitsFrom (emb.getD a 0) 24) (emb.getD b 0 % 2 ^ 24)) cols 0 ==
      bif a == b then 1 <<< a else 0

private theorem rowsOkH_of_half {emb cols : List ℕ} (h : rowsOkHalf emb cols = true) :
    rowsOkH emb cols = true := by
  simp only [rowsOkHalf, rowsOkH, List.all_eq_true, List.mem_range, Bool.or_eq_true, rowOfR_eq,
    clmulR_eq] at h ⊢
  intro a ha b hb
  rcases Nat.lt_or_ge b a with hab | hab
  · have h' := (h b hb a ha).resolve_left (by simp only [Nat.blt_eq]; omega)
    rw [clmulN_comm, show (a == b) = (b == a) from by
      rw [beq_false_of_ne (by omega : a ≠ b), beq_false_of_ne (by omega : b ≠ a)]]
    simpa only [show (b == a) = false from beq_false_of_ne (by omega), Bool.cond_false] using h'
  · exact (h a ha b hb).resolve_left (by simp only [Nat.blt_eq]; omega)

end SymPn

set_option maxRecDepth 100000 in
theorem rowsOk_lit : rowsOk embedLit colLit = true := by
  rw [rowsOk_eq_H rfl]; exact rowsOkH_of_half (by decide +kernel)

/-- `List.all` by `List.rec` (the kernel runs it faster than the structural recursion; proof help). -/
private noncomputable def allR {α : Type} (l : List α) (f : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => f a && ih) l

private theorem allR_eq {α : Type} (f : α → Bool) : ∀ l : List α, allR l f = l.all f
  | [] => rfl
  | a :: l => by rw [List.all_cons, ← allR_eq f l]; rfl

set_option maxRecDepth 100000 in
theorem colsOk_lit : colsOk projectLit colLit = true := by
  simp only [colsOk, ← allR_eq]
  decide +kernel

/-! ## The bridge to `rmfeOk` -/

private theorem getD_xorL : ∀ (A B : List Bool) (c : ℕ),
    (xorL A B).getD c false = (A.getD c false ^^ B.getD c false)
  | [], l, c => by simp [xorL]
  | x :: xs, [], c => by simp [xorL]
  | x :: xs, y :: ys, 0 => by simp [xorL]
  | x :: xs, y :: ys, c + 1 => by
    rw [xorL, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_xorL xs ys c]

private theorem getD_mulGF2 {B : List Bool} {y : ℕ} (hB : ∀ c, B.getD c false = y.testBit c) :
    ∀ (A : List Bool) (c : ℕ), (mulGF2 A B).getD c false = (clmulN A y).testBit c
  | [], c => by simp [mulGF2, clmulN]
  | a :: A, c => by
    rw [mulGF2, clmulN, getD_xorL, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have h1 : (if a then B else []).getD c false = (cond a y 0).testBit c := by
      cases a
      · simp
      · exact hB c
    have h2 : (false :: mulGF2 A B).getD c false =
        (decide (c ≥ 1) && (clmulN A y).testBit (c - 1)) := by
      rcases c with _ | c
      · simp
      · rw [List.getD_cons_succ, getD_mulGF2 hB A c]; simp
    rw [h1, h2]

private theorem getD_bitsFrom_mod (y k c : ℕ) :
    (bitsFrom y k).getD c false = (y % 2 ^ k).testBit c := by
  rw [bitsFrom_getD, Nat.testBit_mod_two_pow]

private theorem testBit_foldl_row (P : ℕ) (cols : List ℕ) (mask i : ℕ) : ∀ (l : List ℕ),
    (∀ c ∈ l, (cols.getD c 0).testBit i = mask.testBit c) → ∀ (acc : ℕ) (b : Bool),
    acc.testBit i = b →
    (l.foldl (fun acc c ↦ bif P.testBit c then acc ^^^ cols.getD c 0 else acc) acc).testBit i =
      l.foldl (fun b c ↦ b ^^ (mask.testBit c && P.testBit c)) b
  | [], _, acc, b, h => h
  | c :: l, hl, acc, b, h => by
    rw [List.foldl_cons, List.foldl_cons]
    apply testBit_foldl_row P cols mask i l (fun c' hc' ↦ hl c' (List.mem_cons_of_mem _ hc'))
    rw [← hl c (by simp), ← h]
    cases P.testBit c <;> simp [Nat.testBit_xor]

theorem rmfeOk_lit_at {a b i : ℕ} (ha : a < 16) (hb : b < 16) (hi : i < 16) :
    parityL (projectLit.getD i 0)
      (mulGF2 (bitsFrom (embedLit.getD a 0) 24) (bitsFrom (embedLit.getD b 0) 24)) =
        (i == a && a == b) := by
  have hr : rowOf (clmulN (bitsFrom (embedLit.getD a 0) 24) (embedLit.getD b 0 % 2 ^ 24)) colLit =
      bif a == b then 1 <<< a else 0 := by
    have h := rowsOk_lit
    simp only [rowsOk, List.all_eq_true, List.mem_range] at h
    exact eq_of_beq (h a ha b hb)
  have hc : ∀ c ∈ List.range 47, (colLit.getD c 0).testBit i = (projectLit.getD i 0).testBit c := by
    have h := colsOk_lit
    simp only [colsOk, List.all_eq_true, List.mem_range] at h
    exact fun c hc ↦ eq_of_beq (h i hi c (List.mem_range.1 hc))
  unfold parityL
  simp_rw [getD_mulGF2 (getD_bitsFrom_mod _ 24)]
  rw [← testBit_foldl_row _ colLit _ i _ hc 0 false (Nat.zero_testBit i)]
  change (rowOf _ colLit).testBit i = _
  rw [hr]
  by_cases hab : a = b
  · subst hab
    by_cases hia : i = a
    · subst hia; simp [Nat.one_shiftLeft]
    · simp [Nat.one_shiftLeft, hia, Ne.symm hia]
  · simp [hab]

/-- **The embedding lemma**, checked by the kernel on the literals (by `rowsOk_lit`,
`colsOk_lit`). -/
theorem rmfeOk_lit : rmfeOk embedLit projectLit = true := by
  simp only [rmfeOk, List.all_eq_true, List.mem_range]
  intro a ha b hb i hi
  rw [rmfeOk_lit_at ha hb hi, beq_self_eq_true]

end
end LeanVM.Protocol.KeccakGkr
end BroadLvmKeccakRmfeLit
