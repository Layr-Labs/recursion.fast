import PackedBundle0037
import LvmSchedule

/-!
# The decision `F`: verifier arithmetic and the stream reader

Two parts.

**Verifier arithmetic** (ported from leanVM `formal/Statement/LeanVmVerifier.lean`, Part 3,
"Verifier arithmetic", `:427-516`, itself a transcription of `crates/verifier/src/field.rs` and
`multilinear.rs`): the same functions with the same names, over `Lvm.FE` (= `E`, WP-1) instead of
leanVM's `E`. leanVM's `ofK` is `FE.ofK`, its `eOfNat n` (the Rust's `E::new(n, 0, 0)`, `n < 2^64`)
is `eOfNat`, its generator `gen = x` is `gen`. leanVM's helper tests
(`lean_vm/tests/LeanVMTests/Protocol/Verifier/Helpers.lean`, values of the Rust verifier at its
pin) are replayed on this port by the compiled test in `logs/` (WP-11a report).

**The stream reader** (`DM`). `F` reads the stream `Σ = tagTrace ‖ traceBytes tr` (LvmDriver) in
schedule order through a cursor: `ent` is the byte offset of the next trace entry, `msg` the
message bytes of that entry (an FS query) read so far. An FS entry is
`enc64 |q| (8) ‖ st (32) ‖ msg ‖ answer (32)`, a leaf entry `enc64 |q| ‖ row ‖ answer`, a node
entry 104 B. `readE` takes the next 24 message bytes; `sampleE` takes the answer that follows
the message (lanes 0–2 as an `E` element) and moves to the next entry; `positionsR` takes `⌈t/8⌉`
answers' bit fields (after `grindPreR`, `powCheckR`: a level's proof of
work, PI-GRIND); `openingR` returns the rows' offsets and skips the paths. The cursor never
reads a length lane: every offset is fixed by `F`'s own sequence of reads, which is the
schedule's (`LvmSchedule`). Checks do not stop the reading: `require` clears a flag, so `F`'s
reading is the same on every stream (a static shape, as the circuit's).
-/

set_option autoImplicit false

namespace Lvm

/-! ## Verifier arithmetic (`LeanVmVerifier.lean:427-516`) -/

/-- The generator `x` of `K^×` in `E` (leanVM `gen`, `layout.rs:114`). -/
def gen : FE := FE.ofK FK.x

/-- The integer value of a `K` word (`K.0`). -/
def kToNat (a : FK) : Nat := a.val.toNat

/-- The three limbs of `e` as one 192-bit integer, limb `0` lowest (`whir.rs:81`). -/
def eToNat (e : FE) : Nat := kToNat e.c₀ + 2 ^ 64 * kToNat e.c₁ + 2 ^ 128 * kToNat e.c₂

/-- `gpow(index) = GEN.pow(index)` (`layout.rs:114-116`). -/
def gpow (index : Nat) : FE := gen ^ index

/-- The bit length of a natural number, `0` at `0`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `dot(left, right) = Σ x·y` (`multilinear.rs:79-86`). -/
def dot (left right : List FE) : FE :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0

/-! ## The stream reader -/

/-- The little-endian lane at byte `o` (`get!`: 0 beyond the end; `Σ`'s length is fixed). -/
def laneAt (b : ByteArray) (o : Nat) : UInt64 :=
  let g (i : Nat) : UInt64 := (b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64
  g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7

/-- The `K` word at byte `o`. -/
@[inline] def kAt (b : ByteArray) (o : Nat) : FK := ⟨laneAt b o⟩

/-- The `E` scalar at byte `o`: three lanes `c₀ ‖ c₁ ‖ c₂` (BLUEPRINT §2.1). -/
@[inline] def feAt (b : ByteArray) (o : Nat) : FE := ⟨kAt b o, kAt b (o + 8), kAt b (o + 16)⟩

namespace DM

end DM

end Lvm
