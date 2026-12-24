import LvmKeccakSpec
import CompPoly.Fields.Binary.BF64.Basic
import CompPoly.Fields.Binary.BF64.Reduce
import CompPoly.Fields.Binary.BF64.Impl
import CompPoly.Fields.Binary.BF64.Ext3
import CompPoly.Fields.Extension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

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
