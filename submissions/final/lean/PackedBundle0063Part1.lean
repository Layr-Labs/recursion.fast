import LvmDecideBase

section ScopeLvmDecideKeccak

/-!
# The decision `F`: Keccak by GKR over its rounds, and ring switching

Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (`:1596-1899`; `crates/verifier/src/
keccak.rs`, `ring_switch.rs`, protocol `doc/leanvm/body/c-keccak-gkr.tex`) on the reader `DM`:
the RMFE embedding (`carryless`, `carrylessDivmod`, `rmfeFactor`, `rmfe`), the claims and the
round's linear map (`keccakAlong`, `keccakLinearTranspose`, `keccakInstanceWeights`), a layer
(`keccakPackRounds`, `verifyKeccakLayer`), the openings (`keccakSlotWeights`, `keccakOpen`),
`keccakFirstClaim`, `verifyKeccak`, and ring switching (`phiMap`, `ringWeight`,
`ringCoefficients`, `ringSwitch`). `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI` are leanVM
`Statement/Keccak.lean:27-41`.

Adaptations (BLUEPRINT §4.1–4.2, §11 A6). A layer's bit-position kernel is split as the Rust
splits it, `eq(local, j) = eq_z[z] · eq_lane[lane]` (`keccak.rs:166-189`; leanVM's Lean uses the
one kernel `eqKernel localPoint`, the same values), and the weight of `j` after `β` is `eq_z[z]`
times a factor of the lane (`along` keeps `z`): about 2,000 fewer `E` products per layer.
Powers `a^(2^k)` are `FE.frob k a` (`k` squarings). the GKR runs on a table of `2^logSteps` instances, a
parameter (`CH`: `logN`, `KS`: `ksLog`); the caller's instance point and its 25 output lanes are
read before it (prover-sent scalars, bound before any lane challenge). `verifyKeccak` returns the
committed-output word claim, the slice point and the 64 slices; the caller turns them into
claims on its table's 64-slot block (`LvmDecide`). Checks record and continue (`require`).
-/

set_option autoImplicit false

namespace Lvm

open DM

/-! ## Constants (`Statement/Keccak.lean:27-41`; `keccak.rs:14-17`) -/

/-- `KECCAK_RC` (`hash.rs:11-36`). -/
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `KECCAK_RHO` (`hash.rs:37-39`): the rotation of lane `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- `KECCAK_PI` (`hash.rs:40-49`): where lane `i = x + 5y` lands. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- The bits of a Keccak state. -/
def keccakBits : Nat := 1600

/-- `EMBED_BITS` (`keccak.rs:16`). -/
def embedBits : Nat := 24

/-- The RMFE moduli and the bits each holds. -/
def rmfeFactors : List (Nat × Nat) :=
  [(0b10, 1), (0b11, 1), (0b1011, 2), (0b1101, 2), (0b100101, 3), (0b101001, 3), (0b101111, 3)]

/-! ## The embedding (`keccak.rs:22-46`; `LeanVmVerifier.lean:1611-1680`) -/

/-- The loop of `carryless`. -/
def carrylessAux : (fuel a b out : Nat) → Nat
  | 0, _, _, out => out
  | fuel + 1, a, b, out =>
    if b = 0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2 = 1 then out ^^^ a else out)

/-- The product of two binary polynomials. -/
def carryless (a b : Nat) : Nat := carrylessAux b a b 0

/-- The loop of `carrylessDivmod`. -/
def carrylessDivmodAux : (fuel f quotient a : Nat) → Nat × Nat
  | 0, _, quotient, a => (quotient, a)
  | fuel + 1, f, quotient, a =>
    if a ≠ 0 ∧ bitLength f ≤ bitLength a then
      let shift := bitLength a - bitLength f
      carrylessDivmodAux fuel f (quotient ||| (1 <<< shift)) (a ^^^ (f <<< shift))
    else (quotient, a)

/-- Quotient and remainder of binary polynomials. -/
def carrylessDivmod (a f : Nat) : Nat × Nat := carrylessDivmodAux (bitLength a + 1) f 0 a

/-- The parity of the set bits. -/
def bitParity (n : Nat) : Nat := ((List.range (bitLength n)).countP fun i => n.testBit i) % 2

/-- The product of the moduli. -/
def rmfeModulus : Nat :=
  match rmfeFactors.map Prod.fst with
  | [] => 0
  | f :: fs => fs.foldl carryless f

/-- One factor's share of `rmfe`: its bits' embeddings and per bit the projection mask. -/
def rmfeFactor (modulus f bits : Nat) : List Nat × List Nat :=
  let cofactor := (carrylessDivmod modulus f).1
  let degree := bitLength f - 1
  let inverse := (((List.range (2 ^ degree)).drop 1).find? fun g =>
    (carrylessDivmod (carryless (carrylessDivmod cofactor f).2 g) f).2 = 1).getD 0
  let lift := (carrylessDivmod (carryless cofactor inverse) modulus).2
  let residues : List Nat := if bits = 1 then [1] else if bits = 2 then [0b11, 0b10]
    else [0b011, 0b010, 0b110]
  let embed := residues.map fun r => (carrylessDivmod (carryless lift r) modulus).2
  let masks := (List.range productBits).foldl (fun masks c =>
    let g := (carrylessDivmod (1 <<< c) f).2
    let atZero := g % 2
    let atOne := bitParity g
    let values : List Nat := if bits = 1 then [if f = 0b10 then atZero else atOne]
      else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
    List.zipWith (fun mask value => mask ||| (value <<< c)) masks values)
    (List.replicate bits 0)
  (embed, masks)

/-- The embedding: sixteen bits in a binary polynomial of degree at most 23, a product of two
embeddings projecting to the AND (`keccak.rs:22-24`). -/
def rmfe : List Nat × List Nat :=
  let (embed, project) := rmfeFactors.foldl (fun (acc : List Nat × List Nat) (f, bits) =>
    let (e, p) := rmfeFactor rmfeModulus f bits
    (acc.1 ++ e, acc.2 ++ p)) ([], [])
  (embed ++ [rmfeModulus], project ++ [1 <<< (productBits - 1)])

/-- `RMFE_EMBED` (`keccak.rs:25-28`). -/
def rmfeEmbed : List Nat := rmfe.1

/-- `RMFE_PROJECT` (`keccak.rs:29-46`). -/
def rmfeProject : List Nat := rmfe.2

/-! ## Claims and the linear map (`keccak.rs:70-113`) -/

/-- `along(j, k)` (`keccak.rs:77-81`). -/
def keccakAlong (j k : Nat) : Nat :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

end Lvm

end ScopeLvmDecideKeccak

section ScopeLvmQKeccakSpec

/-!
# QA1: the structured forms the circuit computes for the Keccak GKR verifier

`F` (`LvmDecideKeccak`, leanVM's verifier) materialises a claim's `1600` position weights: after a
layer they are `Lᵀ(w)` (`keccakLinearTranspose`) of the product weights
`w(64ℓ + z) = eq(a, z)·B(ℓ)` (`a` the layer's six slice challenges, `B` its 25 batched lane weights),
and the next layer reads them in three places: the iota term (lane `0`), the final check
(`Σ_ℓ eq_L(ℓ) Σ_z eq_Z(z) W(64ℓ + z)`) and, after the last layer, the input opening
(`Σ_z W(64ℓ + z)·slice_z`). The circuit never writes the `1600` weights (WP-0: that would cost
≈ 9 k rows per layer); it keeps `(a, B)` and evaluates these through the guest's structured forms
(leanVM `crates/rec_aggregation/guests/lean_ethereum.py:2570-2700`, `keccak_shifts_eq`,
`keccak_form`), defined here:

* `rotSum u A s = Σ_{z<64} u(z)·A((z + s) mod 64)`: a slice vector against `A` rotated by `s`;
* `laneForm B R ℓ`: `Σ_z u(z)·Lᵀ(w)(64ℓ + z)` in terms of `R = rotSum u A` (θ's transpose is the
  lane plus two column sums, `ρπ` moves lanes and rotates slices): three groups of `B·R`;
* `lowTab`, `highTab`, `shiftLH`: `rotSum (eq b) (eq a) r` through the split `r = r_l + 8 r_h`
  (the guest's `keccak_shifts_eq`): two 8-entry tables for the low three bits by carry, one
  8-entry table for the high three, `shift(r) = L₀(r_l)·H(r_h) + L₁(r_l)·H(r_h + 1)`.

The equalities with `F`'s materialised forms are in `LvmQEqKeccakAlg`.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm

/-- The rotation of lane `ℓ` (`keccakRho`). -/
def rho (l : Nat) : Nat := keccakRho.getD l 0

/-! ## The iota term -/

/-- The bit positions a round constant can use: `2^i − 1`, `i < 7`. -/
def iotaPos (i : Nat) : Nat := 2 ^ i - 1

end Lvm.Q1

end ScopeLvmQKeccakSpec
