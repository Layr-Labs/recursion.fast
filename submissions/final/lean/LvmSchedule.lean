section BroadPackedBundle0006
section ScopeLvmParams
/-!
# The lvm parameter record (`P20`, `P8`)

The one parameter record every part of the entry reads: the verifier `V_S`, its schedule
(`LvmSchedule`), the circuit, the extractor and the prover. It is the Lean transcription of
`docs/lvm/ref/params.py` (WP-0, `make`, `P20`, `P8`; BLUEPRINT rev 1.1 §3.1 and §11), field for
field:

* `CH`, the chain table, has `2^logN` rows; Keccak GKR of depth `12` in two segments; 64 slots per
  row (`slotLog = 6`).
* `KS`, the small Keccak table, has `2^ksLog` rows; `BITS` has `2^bitsLog` rows.
* `C_main` has `2^nuMain` words; `C_rec` has `2^nuRec` words, `nuRec = recRowsLog + 5` (32 columns
  of `2^recRowsLog` words, 17 of them the stream).
* WHIR, unique-decoding regime: per queried oracle (`Level`) the fold `ℓ`, the message log `κ`
  after the fold, the rate exponent `R`, the tree height `κ + R`, the cap exponent `c`, the path
  length `height − c`, the query count `t` (`udQueries`) and the leaf row's bytes (level 0: `2^ℓ`
  `K` words of 8 B; later levels `2^ℓ` `E` scalars of 24 B).
* The M3 feedback values `busDepth`, `leafdecReads`, `tableRounds`, `tableEvals` are frozen by
  INT-2 from WP-9's size model of the real M3 instance (`ref/loopir.py` `m3_*`, `params.py`
  `FROZEN`): they shape the bus GKR, the bus phase's one trailing scalar and the table sumcheck.
  The final tables must meet them (`M3.fitsR`, `LvmDecideM3Real`).

Query counts. `t = ⌈sec / −log₂((1 + 2^-R)/2)⌉` in `params.py`, which asserts with exact fractions
that it is the least `t ≥ 1` with `((2^R + 1) / 2^(R+1))^t ≤ 2^-sec`. Here `t` is that least `t`,
found by search on the cleared inequality `(2^R + 1)^t · 2^sec ≤ 2^((R+1) t)` (`udOk`), so no
floating point is involved; `t_P20` below checks the values.
-/

set_option autoImplicit false

namespace Lvm

/-- One queried WHIR oracle (`params.py`, `whir_levels`). -/
structure Level where
  /-- The level's index (0 for the committed word). -/
  level : Nat
  /-- The variables folded at this level, `ℓ`. -/
  fold : Nat
  /-- The message log after the fold, `κ = ν − Σ_{j ≤ i} ℓ_j`. -/
  kappa : Nat
  /-- The rate exponent `R` of the code this level opens (rate `2^-R`). -/
  rate : Nat
  /-- The Merkle tree's height: `κ + R` (the opened code has `2^(κ+R)` positions). -/
  height : Nat
  /-- The cap exponent: the commitment is the `2^cap` nodes of level `cap` of the tree. -/
  cap : Nat
  /-- The siblings on a path from a leaf to the cap: `height − cap`. -/
  path : Nat
  /-- The positions queried (`udQueries`). -/
  t : Nat
  /-- The bytes of one leaf row: `8 · 2^ℓ` at level 0, `24 · 2^ℓ` later. -/
  row : Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## Constants of the protocol (`params.py`, `make`; leanVM) -/

/-- Keccak GKR depth: rounds per segment (leanVM `KECCAK_DEPTH`). -/
def gkrDepth : Nat := 12
/-- `⌈log₂ gkrSegments⌉` (leanVM `KECCAK_SEGMENT_BITS`). -/
def segmentBits : Nat := 1
/-- The tape's Keccak GKR depth (lvm2 BLUEPRINT2 §1.2 T2, S2: `Shape { logN, 24 }`, one segment, no
segment bits). -/
def tapeDepth : Nat := 24
/-- Slots per `CH` row, as a log: 64 (leanVM `q_keccak` slot bits). -/
def slotLog : Nat := 6
/-- The bus's tuple width as a log (leanVM `BUS_BITS`). -/
def busBits : Nat := 4
/-- Ring-switching stages (leanVM `RING_MAP_SHIFTS`, six challenges). -/
def ringStages : Nat := 6
/-- Bits of a `K` word. -/
def kBits : Nat := 64
/-- Lanes of a Keccak state. -/
def lanes : Nat := 25
/-- `⌈log₂ 25⌉`: the lane point's length. -/
def laneBits : Nat := 5
/-- Instances per GKR pack, as a log (sixteen). -/
def packBits : Nat := 4
/-- Coefficients of the RMFE product polynomial (leanVM `PRODUCT_BITS = 47`). -/
def productBits : Nat := 47
/-- Bit-position variables of a Keccak layer's local sumcheck (`1600 ≤ 2^11`). -/
def localBits : Nat := 11
/-- **The accumulator's variables `D`** (BLUEPRINT §12.2, A23): `Φ` is a multilinear in `D`
variables, the table point's `tableRounds` then the column index's `accLog`
(`Params.accLog = accVars − tableRounds`: 11 at `P20`, 12 at `P8`). The header carries
`acc_in = (pt ∈ E^D, y)`. Re-frozen with the final program (`fitsR` checks `nFix ≤ 2^accLog`). lvm2 roll 8 (B1,
the typed backend): `D = 43`, `Φ_Q`'s variables `2 + 20 + 21` (`LvmTypedVInst.phiVarsN_eq`); the header's `acc_in`
carries 43 coordinates (B1-V's `dAccT` reads them as `acc_in.pt`). -/
def accVars : Nat := 43

/-! ## The record -/

/-- **The parameter record** (`params.py`, `Params`). -/
structure Params where
  /-- The set's name. -/
  name : String
  /-- `CH` has `2^logN` rows. -/
  logN : Nat
  /-- `KS` has `2^ksLog` rows. -/
  ksLog : Nat
  /-- `BITS` has `2^bitsLog` rows. -/
  bitsLog : Nat
  /-- `C_main` has `2^nuMain` words. -/
  nuMain : Nat
  /-- `C_rec` has 32 columns of `2^recRowsLog` words. -/
  recRowsLog : Nat
  /-- Per-group position escape `2^-secBits`. -/
  secBits : Nat
  /-- `C_main`'s WHIR levels. -/
  mainLevels : List Level
  /-- `C_rec`'s WHIR levels (one). -/
  recLevels : List Level
  /-- The bus grand-product GKR depth (`⌈log₂⌉` of the push leaves; INT-2 freeze). -/
  busDepth : Nat
  /-- Scalars after the bus GKR (WP-9: one, which must be zero). -/
  leafdecReads : Nat
  /-- Rounds of the table sumcheck (the tallest sumcheck table's log-height). -/
  tableRounds : Nat
  /-- Column evaluations sent after the table sumcheck (every column, fixed ones too). -/
  tableEvals : Nat
  /-- The index of the header array `PUB` among the sumcheck tables (A23: its value column is the
  one fixed column outside `Φ`; `pubCheck` evaluates it from the header lanes). -/
  pubTab : Nat
  /-- The proof-of-work bits on every WHIR level's query group (PI-GRIND; `UdConfig.grind`): `0`
  is no grinding (v1's levels and reading); with `g > 0` each level's `t` is `udQueries (sec − g) R`
  and the level reads a separating challenge, a nonce and a PoW challenge before its positions. -/
  grind : Nat
  /-- `C_main`'s WHIR levels take an out-of-domain sample on every level with a next commitment
  (lvm2 JB-VQP, J1: `C_main` at the Johnson radius, `whirLevelsJ`); `C_rec` stays in unique
  decoding. -/
  mainOod : Bool := false
  /-- `C_rec`'s WHIR levels take an out-of-domain sample on every level with a next commitment (lvm2
  J2P-VQP, J2′: `C_rec` at the Johnson radius, `cfgRec20Jp`; JB-L §3's transcript). -/
  recOod : Bool := false
  /-- The transcript stage (lvm2 E2-FT, E2F-QH3, route A): `0` = `S2GM` (roll 11; every `E` scalar 24 B), `1` =
  `S2GF` (the `E2` front with ground challenges, the root OOD pin, the coordinate-split typed phase:
  `LvmSchedule.phasesS2GF`), `2` = `S2GT` (the typed phases at `E2`), `3` = `S2GU` (lvm2 U-TAPE: `KS` merged into
  the tape, `LvmSchedule.phasesS2GU`). `P20`/`P8` are stage `0`. -/
  stage : Nat := 0
  /-- A23's variables `D` in the header's `acc_in` (`accV + 1` `E` scalars): `accVars = 43` at stage `0`, `44` at
  `S2GF` (amendment 1: three selector bits). -/
  accV : Nat := accVars
  /-- lvm2 MB-LIN (stage `S2GL`, Lean stage `3` with `mbLin`): the mini-bus has no table phase; its three final GKR
  claims become three `K`-linear claims on `C_main` (`LvmSchedule.phasesS2GL`). `false` everywhere else. -/
  mbLin : Bool := false
  /-- lvm2 σ_LEAF (stage `S2GS`, Lean stage `3` with `mbLin` and `leafOut`): the `S` header carries no `σ_leaf` (its
  597 words sit in the node's decoded window; the node circuit checks them). `false` everywhere else. -/
  leafOut : Bool := false
  deriving Repr, Inhabited

namespace Params

/-- `C_main`'s final message log: the last level's `κ`. -/
def mainFinalLog (p : Params) : Nat := (p.mainLevels.getLastD default).kappa

end Params

/-! ## Test sets with grinding (PI-GRIND; not frozen)

`P20`'s and `P8`'s free choices with `g` PoW bits per WHIR query group (`grind`): the query counts
drop to `udQueries (sec − g) R`, each level reads one more scalar (the nonce) and draws two more
challenges (the separator, the PoW challenge). Not a frozen record: FRZ-1 re-freezes `P20` with
`g = 14` (and the stream, layout and LoopIR feedback values with it). -/

end Lvm

end ScopeLvmParams

section ScopeLvmFieldK
-- Ported from `rf-k` `submissions/flock-recursive/lean/FRFieldBase.lean` (branch kk/base at 8bff272b),
-- renamed `FR.B64` → `Lvm.FK`; `beta`, `mulBeta` (FR's GF(2^128) constant) dropped. FR's file is a copy of
-- spartan-srom's `SpartanSromFieldBase.lean` with the 64 × 64 product factored out as `clmul64`.

/-!
# `GF(2^64)` on machine words

`FK` is `GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` stored in one `UInt64`, bit `i` the coefficient of
`x^i`: the polynomial basis and bit order of CompPoly's `BF64` (`CompPoly.Fields.Binary.BF64`,
CompPoly `572f997`). `BF64` stores a `BitVec 64`, whose compiled code is `Nat` arithmetic; `FK`
stores the same bits in a `UInt64`, so its compiled code is word arithmetic.

* Addition is `xor`.
* Multiplication is a carry-less product giving 128 bits in two words, followed by a fold of the
  high word by `x^64 = x^4 + x^3 + x + 1` (`reduce`). The product is Karatsuba over the 32-bit
  halves: three products of words below `2^32` (`clmul32`), each sixteen integer products of the
  operands split into the four classes of bit positions modulo 4, whose column sums (at most 8)
  never carry into the next position of the same class. v3's 64-step shift-and-add loop
  (`mulLoop`) is kept as the reference; the product is equal to it (`mul_eq_mulLoop`).
* Squaring spreads the bits of the input (bit `i` to bit `2 i`, by five mask-and-shift steps) and
  reduces.
* Inversion is CompPoly's Itoh-Tsujii addition chain, with `0⁻¹ = 0`.
* Bytes are the eight little-endian bytes of the word, CompPoly's `ByteCodec BF64`.

The agreement with `BF64` is in `LvmFieldKCorrect`.
-/

namespace Lvm

/-- An element of `GF(2^64)`: bit `i` of `val` is the coefficient of `x^i`. -/
structure FK where
  /-- The polynomial-basis word. -/
  val : UInt64
  deriving DecidableEq, Inhabited, Hashable

namespace FK

instance : BEq FK := ⟨fun a b => a.val == b.val⟩

/-- `==` is equality (review S-A-m1). -/
instance : LawfulBEq FK where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg FK.mk (eq_of_beq (α := UInt64) h)
  rfl {a} := beq_self_eq_true (α := UInt64) a.val

instance : Repr FK := ⟨fun a _ => repr a.val⟩

/-- Zero. -/
instance : Zero FK := ⟨⟨0⟩⟩
/-- One: the constant polynomial. -/
instance : One FK := ⟨⟨1⟩⟩

/-- Addition, subtraction and negation are coefficientwise `xor` in characteristic two. -/
@[inline] def add (a b : FK) : FK := ⟨a.val ^^^ b.val⟩

instance : Add FK := ⟨add⟩
instance : Sub FK := ⟨add⟩
instance : Neg FK := ⟨fun a => a⟩

/-! ## Multiplication -/

/-- Reduce the 128-bit value `hi * x^64 + lo` modulo `x^64 + x^4 + x^3 + x + 1`.

`hi * x^64 = hi * (x^4 + x^3 + x + 1)`, whose bits above 63 are the word
`c = (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)`, below `2^4`; folding `c` once more stays below
`2^8`. Both folds are one multiplication of `d = hi ^^^ c` by `x^4 + x^3 + x + 1`, truncated. -/
@[inline] def reduce (lo hi : UInt64) : UInt64 :=
  let d := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ d ^^^ (d <<< 1) ^^^ (d <<< 3) ^^^ (d <<< 4)

/-- The carry-less product of two words below `2^32` (a word below `2^63`): the operands split
into the bits at positions `≡ r (mod 4)`, `r < 4`; the integer product of the class-`r` part of
`x` and the class-`s` part of `y` has, at the positions of class `r + s`, the carry-less product's
bits (each column adds at most eight bits, so its sum fits in the four positions up to the next
one of its class). -/
@[inline] def clmul32 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x11111111
  let x1 := x &&& 0x22222222
  let x2 := x &&& 0x44444444
  let x3 := x &&& 0x88888888
  let y0 := y &&& 0x11111111
  let y1 := y &&& 0x22222222
  let y2 := y &&& 0x44444444
  let y3 := y &&& 0x88888888
  (((x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)) &&& 0x1111111111111111) |||
    (((x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)) &&& 0x2222222222222222) |||
    (((x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)) &&& 0x4444444444444444) |||
    (((x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)) &&& 0x8888888888888888)

/-- A 128-bit value as two words, `lo + x^64 hi`. -/
structure U128 where
  /-- The low word. -/
  lo : UInt64
  /-- The high word. -/
  hi : UInt64

/-- The carry-less product of two words, `lo + x^64 hi`: Karatsuba over their 32-bit halves
(three `clmul32`), unreduced. -/
@[inline] def clmul64 (a b : UInt64) : U128 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p0 := clmul32 a0 b0
  let p2 := clmul32 a1 b1
  let pm := clmul32 (a0 ^^^ a1) (b0 ^^^ b1) ^^^ p0 ^^^ p2
  ⟨p0 ^^^ (pm <<< 32), p2 ^^^ (pm >>> 32)⟩

/-- Multiplication: the carry-less product of the words (`clmul64`), reduced. -/
def mul (a b : FK) : FK :=
  let p := clmul64 a.val b.val
  ⟨reduce p.lo p.hi⟩

instance : Mul FK := ⟨mul⟩

/-- Spread the low 32 bits of `x`: bit `i` goes to bit `2 i`, the other bits are `0`. -/
@[inline] def spread (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| (x <<< 16)) &&& 0x0000FFFF0000FFFF
  let x := (x ||| (x <<< 8)) &&& 0x00FF00FF00FF00FF
  let x := (x ||| (x <<< 4)) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| (x <<< 2)) &&& 0x3333333333333333
  (x ||| (x <<< 1)) &&& 0x5555555555555555

/-- Squaring: in characteristic two the carry-less square spreads the bits, so the low word
spreads the low half of `a` and the high word the high half. -/
@[inline] def sq (a : FK) : FK := ⟨reduce (spread a.val) (spread (a.val >>> 32))⟩

/-- The Frobenius power `a ^ (2 ^ k)`, by `k` squarings. -/
def frob : Nat → FK → FK
  | 0, a => a
  | k + 1, a => frob k (sq a)

/-- The multiplicative inverse by CompPoly's Itoh-Tsujii chain (`BF64.invItohTsujii`):
`a⁻¹ = (a ^ (2 ^ 63 - 1)) ^ 2`, with `a ^ (2 ^ k - 1)` along `1, 2, 3, 6, 7, 14, 15, 30, 31, 62,
63`, and `0⁻¹ = 0`. -/
def inv (a : FK) : FK :=
  if a.val = 0 then 0 else
    let u1 := a
    let u2 := frob 1 u1 * u1
    let u3 := frob 1 u2 * u1
    let u6 := frob 3 u3 * u3
    let u7 := frob 1 u6 * u1
    let u14 := frob 7 u7 * u7
    let u15 := frob 1 u14 * u1
    let u30 := frob 15 u15 * u15
    let u31 := frob 1 u30 * u1
    let u62 := frob 31 u31 * u31
    let u63 := frob 1 u62 * u1
    sq u63

instance : Inv FK := ⟨inv⟩

/-- Square-and-multiply: `powGo k b e acc = acc * b ^ e` whenever `e ≤ k`. The fuel `k` makes the
recursion structural on a natural number, so the kernel evaluates powers by peeling literals
(Mathlib's `npowBinRec` recurses through `Nat.binaryRec`, which the kernel unfolds slowly). -/
def powGo : Nat → FK → Nat → FK → FK
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- Powers by repeated squaring. -/
instance : Pow FK Nat := ⟨fun a n => powGo n a n 1⟩

/-- The generator `x` of `FK` over `GF(2)`, the class of `x` modulo the modulus. -/
def x : FK := ⟨2⟩

/-! ## Bytes -/

/-- The eight little-endian bytes of the word, CompPoly's `ByteCodec BF64` encoding. -/
def toBytes (a : FK) : Vector UInt8 8 :=
  #v[a.val.toUInt8, (a.val >>> 8).toUInt8, (a.val >>> 16).toUInt8, (a.val >>> 24).toUInt8,
    (a.val >>> 32).toUInt8, (a.val >>> 40).toUInt8, (a.val >>> 48).toUInt8,
    (a.val >>> 56).toUInt8]

/-- The element with the given eight little-endian bytes; every byte string decodes. The shifted
bytes do not overlap, so `+` is `|||` here. -/
def ofBytes (v : Vector UInt8 8) : FK :=
  ⟨v[0].toUInt64 + (v[1].toUInt64 <<< 8) + (v[2].toUInt64 <<< 16) + (v[3].toUInt64 <<< 24) +
    (v[4].toUInt64 <<< 32) + (v[5].toUInt64 <<< 40) + (v[6].toUInt64 <<< 48) +
    (v[7].toUInt64 <<< 56)⟩

end FK

end Lvm

end ScopeLvmFieldK
end BroadPackedBundle0006

section BroadLvmSchedule
-- (DIET: `checks_G` and `caps_KS13_P20`, used nowhere, moved verbatim to `lean-s1-parked/LvmScheduleOff.lean`.)

/-!
# The `S`-proof schedule (BLUEPRINT §2.3; `ref/params.py`, `schedule`, `queries`)

The schedule is the static list of the verifier's items, a function of the parameter record:

* `read m`: the prover sends `m` `E` scalars (24 B each) in the body of π;
* `cap c r`: the prover sends the cap of commitment `r`, its `2^c` nodes of 32 B;
* `sample`: one Fiat–Shamir query `st ‖ pending`, its answer the new state, its lanes 0–2 the
  challenge (an `E` element);
* `positions r`: `⌈t/8⌉` Fiat–Shamir queries (the first absorbs what is pending: the cap or the
  final without grinding, nothing with it), each answer giving 8 positions of `height` bits, low
  first;
* `opening r`: per position a leaf query (the row) and `path` node queries (`left ‖ right`), the
  siblings read from π bottom-up.

It is the single source for `V_S`'s driver (`LvmDriver`), the decision `F` (`LvmDecide`), the
circuit, the extractor and the prover. Every count and size below is computed from it
(`Tally`), and the `decide +kernel` checks at the end are WP-0's frozen numbers (`ref/sizes.md`,
BLUEPRINT §11 A11). The order of the phases and their items is `params.py`'s `schedule`
transcribed item for item (its protocol helpers `sumcheck`, `keccak`, `ring_switch`, `gp_gkr`,
`whir` are `sumcheckI`, `keccakI`, `smp ringStages`, `gpI`, `whirI`); the CH and KS link phases
are WP-0's [model] that WP-8 may change.

**Query classes and lengths** (BLUEPRINT §2.2). `q₀` is 7 bytes, the seed `32 + headerBytes − 8`,
an FS query `32 + pending`, a leaf query the row's occupied words (`Level.row`: 464 B for
`C_main`'s root at `P20`, 280 B for `C_rec`'s, 384 B for the later levels), a node query 64 B. The **length
rule** (`lengthRule`) says that an entry is classified by its length alone.

**Grinding** (PI-GRIND, `Params.grind = g > 0`): each WHIR level has `sample, read 1, sample`
between its cap (or final) and its positions (`grindI`). The first sample (the separator) absorbs
the cap or the final, so an FS query of `32 + 32·2^c` or `32 + 24·2^κ` B; the `read 1` is the
nonce, absorbed by the second sample (the PoW challenge, a 56 B FS query, whose top `g` bits must
be zero); the positions' first query then has nothing pending (32 B). With `g = 0` the schedule is
v1's, item for item.
-/

set_option autoImplicit false

namespace Lvm

/-- The two commitments. -/
inductive Com where
  /-- `C_main`: the chain table and every other table but the stream. -/
  | main
  /-- `C_rec`: the stream columns and `σ'`. -/
  | crec
  deriving DecidableEq, Repr, Inhabited

/-- A queried oracle: a commitment and a WHIR level. -/
structure Ref where
  /-- The commitment. -/
  com : Com
  /-- The level. -/
  lv : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An item of the schedule. -/
inductive Item where
  /-- The prover sends `m` `E` scalars. -/
  | read (m : Nat)
  /-- The prover sends the `2^c` cap nodes of the oracle `r`. -/
  | cap (c : Nat) (r : Ref)
  /-- One Fiat–Shamir challenge. -/
  | sample
  /-- The positions of the oracle `r`. -/
  | positions (r : Ref)
  /-- The openings of the oracle `r` at its positions. -/
  | opening (r : Ref)
  /-- The prover sends `m` scalars of `w` bytes each (lvm2 S2GF: `w = 16` an `E2` scalar, re then im; `w = 8` a
  nonce, one `K` word). -/
  | readW (m w : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The phases of the schedule, in order (`params.py`, `s.at`). -/
inductive Phase where
  | commit | bus | tables | tape | wire | ks | ksLink | openRec | openMain
  deriving DecidableEq, Repr, Inhabited

/-- The levels of a commitment. -/
def Params.levels (p : Params) : Com → List Level
  | .main => p.mainLevels
  | .crec => p.recLevels

/-- The level an oracle reference names. -/
def Params.level (p : Params) (r : Ref) : Level := (p.levels r.com).getD r.lv default

/-! ## Builders (the protocol helpers of `params.py`'s `Sched`) -/

/-- `read m`, nothing when `m = 0` (`Sched.read`). -/
def rd (m : Nat) : List Item := if m = 0 then [] else [.read m]

/-- `n` samples. -/
def smp (n : Nat) : List Item := List.replicate n .sample

/-- A sumcheck of `rounds` rounds with `d` scalars per round (`Sched.sumcheck`). -/
def sumcheckI (rounds d : Nat) : List Item := (List.replicate rounds (rd d ++ [.sample])).flatten

/-- One layer of the Keccak GKR (`Sched.keccak`, the loop body): the product polynomial, its
point, the pack rounds (equality mode, 2 scalars), the local rounds (3 scalars), `t`, `β`. -/
def keccakLayerI (point : Nat) : List Item :=
  List.flatten [rd productBits, smp 1, sumcheckI point 2, sumcheckI localBits 3, rd 3, smp 1]

/-- `verify_keccak` after the caller's 25 lanes (`Sched.keccak`; leanVM `keccak.rs`). -/
def keccakI (logSteps : Nat) : List Item :=
  List.flatten [smp (segmentBits + laneBits), rd 1,
    (List.replicate gkrDepth (keccakLayerI (logSteps - packBits + segmentBits))).flatten,
    sumcheckI slotLog 2, rd 1, sumcheckI packBits 2, sumcheckI slotLog 2, rd kBits]

/-- **The tape's GKR** (lvm2 BLUEPRINT2 §1.2 T2, §2.2; FRZ-0): leanVM's `verify_keccak` with
`Shape { logSteps, 24 }`, one segment: the five lane samples (no segment sample, no committed-output
read), then 24 layers of `logSteps − 4` pack rounds, and no openings. -/
def tapeLayersI (logSteps : Nat) : List Item :=
  smp laneBits ++ (List.replicate tapeDepth (keccakLayerI (logSteps - packBits))).flatten

/-- The layers of the grand-product GKR (`Sched.gp_gkr`; leanVM `gkrLayers`): one level when the
remaining depth is odd, two otherwise; per step a combiner, `point` equality-mode rounds of
`2^step` scalars, the three children's `3 · 2^step` scalars and `step` challenges. -/
def gpLayersI : (fuel layer point : Nat) → List Item
  | 0, _, _ => []
  | fuel + 1, layer, point =>
    if layer = 0 then [] else
      let step := if layer % 2 = 1 then 1 else 2
      List.flatten [smp 1, (List.replicate point (rd (2 ^ step) ++ smp 1)).flatten,
        rd (3 * 2 ^ step), smp step] ++ gpLayersI fuel (layer - step) (point + step)

/-- `verify_gkr_grand_products(depth)`: the two roots, then the layers. -/
def gpI (depth : Nat) : List Item := rd 2 ++ gpLayersI depth depth 0

/-- The tail rounds of the final WHIR level: `n` samples with a round polynomial (2 scalars)
between consecutive ones. -/
def tailI : Nat → List Item
  | 0 => []
  | 1 => [.sample]
  | n + 2 => .sample :: .read 2 :: tailI (n + 1)

/-- A level's proof of work of `g` bits (PI-GRIND; LvmWhirProg `grindPre`, `powCheck`): the
separating challenge, the nonce, the PoW challenge; nothing at `g = 0`. -/
def grindI (g : Nat) : List Item := if g = 0 then [] else [.sample, .read 1, .sample]

/-- One WHIR level (`Sched.whir`, the loop body; leanVM `whirLevels` without OOD; the proof of work
as `grindI g`): fold rounds, the next cap or the final polynomial, the proof of work, positions,
`λ`, openings, the intro round, and on the final level the tail. -/
def levelI (com : Com) (finalLog g : Nat) (L : Level) (next : Option Level) : List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com, L.level + 1⟩]),
    grindI g,
    [.positions ⟨com, L.level⟩], smp 1, [.opening ⟨com, L.level⟩], rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]

/-- The levels of a WHIR opening. -/
def whirLevelsI (com : Com) (finalLog g : Nat) : List Level → List Item
  | [] => []
  | [L] => levelI com finalLog g L none
  | L :: N :: rest => levelI com finalLog g L (some N) ++ whirLevelsI com finalLog g (N :: rest)

/-- **One WHIR level with an out-of-domain sample** (lvm2 JB-VQP; `LvmWhirProgJ.whirLevelsJ`, JB-L
§3): as `levelI`, and on a level with a next commitment, right after the next cap, the OOD point
(`κ` samples, `κ` the folded message's variables), its answer (`rd 1`) and its intro polynomial
(`rd 2`), before the proof of work. -/
def levelIJ (com : Com) (finalLog g : Nat) (L : Level) (next : Option Level) : List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com, L.level + 1⟩] ++ smp L.kappa ++ rd 1 ++ rd 2),
    grindI g,
    [.positions ⟨com, L.level⟩], smp 1, [.opening ⟨com, L.level⟩], rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]

/-- The levels of a WHIR opening with OOD samples. -/
def whirLevelsIJ (com : Com) (finalLog g : Nat) : List Level → List Item
  | [] => []
  | [L] => levelIJ com finalLog g L none
  | L :: N :: rest => levelIJ com finalLog g L (some N) ++ whirLevelsIJ com finalLog g (N :: rest)

/-- `verify_whir` with OOD samples (`verifyWhirJ`, `ood = true`). -/
def whirIJ (com : Com) (levels : List Level) (finalLog g : Nat) : List Item :=
  rd 2 ++ whirLevelsIJ com finalLog g levels

/-- `verify_whir`: the initial round (2 scalars), then the levels (`g` PoW bits each). -/
def whirI (com : Com) (levels : List Level) (finalLog g : Nat) : List Item :=
  rd 2 ++ whirLevelsI com finalLog g levels

/-! ## The `E2` front's builders (stage `S2GF`; E2F-V's, folded from `LvmScheduleF`) -/

/-- Bytes of an `E2` scalar. -/
def e2Bytes : Nat := 16

/-- Bytes of a nonce. -/
def nonceBytes : Nat := 8

/-- `m` `E2` scalars, nothing when `m = 0`. -/
def rdE2 (m : Nat) : List Item := if m = 0 then [] else [.readW m e2Bytes]

/-- **A ground `E2` challenge**: its nonce, then the sample. -/
def gsmp : List Item := [.readW 1 nonceBytes, .sample]

/-- `n` ground challenges. -/
def gsmpN (n : Nat) : List Item := (List.replicate n gsmp).flatten

/-- The separator (one `E` sample, its value unused). -/
def sepI : List Item := [.sample]

/-- A sumcheck at `E2`: per round `d` scalars, then a ground challenge. -/
def sumcheckE2I (rounds d : Nat) : List Item := (List.replicate rounds (rdE2 d ++ gsmp)).flatten

/-- One layer of the Keccak GKR at `E2`. -/
def keccakLayerE2I (point : Nat) : List Item :=
  List.flatten [rdE2 productBits, sepI, gsmp, sumcheckE2I point 2, sumcheckE2I localBits 3, rdE2 3, gsmp]

/-- The tape's GKR at `E2` (`24 × 1`): five lane coordinates, 24 layers. -/
def tapeLayersE2I (logSteps : Nat) : List Item :=
  gsmpN laneBits ++ (List.replicate tapeDepth (keccakLayerE2I (logSteps - packBits))).flatten

/-- `verify_keccak` (`12 × 2`) at `E2` after the caller's 25 scalars. -/
def keccakE2I (logSteps : Nat) : List Item :=
  List.flatten [gsmpN (segmentBits + laneBits), rdE2 1,
    (List.replicate gkrDepth (keccakLayerE2I (logSteps - packBits + segmentBits))).flatten,
    sumcheckE2I slotLog 2, rdE2 1, sumcheckE2I packBits 2, sumcheckE2I slotLog 2, rdE2 kBits]

/-- The row switch's `E3` samples (`2^7` rows). -/
def rowSwitchStages : Nat := 7

/-- **The phases of `S2GF`** (E2F-V's `phasesF`; `p.accV`: A23's variables, 44 at `S2GF`): the root OOD pin after
`C_main`'s cap (`ν` `E3` samples, one `E3` read); the typed phase of amendment 1 (`τ` 20, `ω`, the zerocheck, 6
values, `γ`, the wiring, 8 matrix and 4 region values, the relayout, `v_R`, `κ` (3), `h` (`accV + 1`), `t`, the
zero scalar, the mini-bus); the tape, wire, `KS` and `KS` link at `E2` with ground challenges and the two row
switches (7 `E3` samples each). -/
def phasesS2GF (p : Params) : List (Phase × List Item) :=
  [(.commit, [.cap (p.level ⟨.main, 0⟩).cap ⟨.main, 0⟩] ++ smp p.nuMain ++ rd 1),
   (.bus, List.flatten [smp 20, smp 1, sumcheckI 20 2, rd 6, smp 1, sumcheckI 21 2, rd 8, rd 4,
     sumcheckI 19 2, rd 1, smp 3, rd (p.accV + 1), smp 1, rd 1, smp (busBits + 1), gpI p.busDepth,
     rd p.leafdecReads]),
   (.tables, List.flatten [smp 1, sumcheckI p.tableRounds 3, rd p.tableEvals]),
   (.tape, List.flatten [sepI, gsmpN p.logN, rdE2 lanes, tapeLayersE2I p.logN]),
   (.wire, List.flatten [sumcheckE2I p.logN 2, rdE2 1, sumcheckE2I 2 2, rdE2 kBits, smp rowSwitchStages]),
   (.ks, List.flatten [gsmpN p.ksLog, rdE2 lanes, keccakE2I p.ksLog, smp rowSwitchStages]),
   (.ksLink, List.flatten [gsmpN (p.ksLog + laneBits), sumcheckE2I p.ksLog 2, rdE2 4]),
   (.openMain, smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]

/-- **The phase `bus` at `S2GT`** (lvm2 S2GT, GT-L; `s2gt.py`'s `typed_items`, S2GT amendments 1–2): the zerocheck,
wiring, relayout and A23 at `E2` (16-B scalars, one 8-B nonce per `E2` challenge, the separator first: `τ` 20, `ω`,
20 rounds of 2, the 9 values, `γ`, 21 rounds of 2, 12 matrix and 4 region values, 19 rounds of 2, `v_R`, `κ` 4,
`h` (`accV + 1`), `t`, the zero scalar), then the mini-bus at `E3` as `S2GF`. -/
def busT (p : Params) : List Item :=
  List.flatten [sepI, gsmpN 20, gsmp, sumcheckE2I 20 2, rdE2 9, gsmp, sumcheckE2I 21 2, rdE2 12, rdE2 4,
    sumcheckE2I 19 2, rdE2 1, gsmpN 4, rdE2 (p.accV + 1), gsmp, rdE2 1,
    smp (busBits + 1), gpI p.busDepth, rd p.leafdecReads]

/-- **The phases of `S2GT`**: `S2GF`'s with the phase `bus` (index 1) replaced by `busT p`; the commit with the pin,
the tables, the `E2` front and the opening are `S2GF`'s item for item. -/
def phasesS2GT (p : Params) : List (Phase × List Item) := (phasesS2GF p).set 1 (.bus, busT p)

/-- **The tape at `S2GU`** (lvm2 U-TAPE, `ref/utape.py`'s `CHtape`; BLUEPRINT2 §1.2 at `E2`, R-BP2's B1 order): the
separator, `r_0 … r_{logN−1}` (ground challenges), the `2·25` scalars `a_0 … a_24` (`a_l`, `l < 4`: `D`'s word claims)
then `b_0 … b_24` (the `Y` block's word claims), `r_logN` (one more ground challenge), then the depth-24 GKR of
`Shape {logN + 1, 24}` (the tape's chain half and sponge half: `2^(logN+1)` rows). -/
def tapeU (p : Params) : List Item :=
  List.flatten [sepI, gsmpN p.logN, rdE2 (2 * lanes), gsmp, tapeLayersE2I (p.logN + 1)]

/-- **One slot reduction at `E2`** (U-TAPE's `T4`): `rounds` slot rounds of degree 2, the 64 slices, the row switch
(`rowSwitchStages` `E3` samples, no nonce). -/
def slotRedI (rounds : Nat) : List Item := List.flatten [sumcheckE2I rounds 2, rdE2 kBits, smp rowSwitchStages]

/-- **The wire at `S2GU`** (`ref/utape.py`'s `CHwire`): the wire sumcheck over the `logN` row variables (degree 2), the
three values `g_D, g_Y, g_M`, then the three slot reductions: `D` (2 lane bits), `Y` (`laneBits`: the `Y` block's 32
slots) and `M` (`laneBits`: the stream block's 32 columns). -/
def wireU (p : Params) : List Item :=
  List.flatten [sumcheckE2I p.logN 2, rdE2 3, slotRedI 2, slotRedI laneBits, slotRedI laneBits]

/-- **The phases of `S2GU`** (lvm2 U-TAPE, Lean stage `3`): `S2GT`'s commit (with the pin), `bus` and `tables`, then
the merged tape `tapeU p` and the wire `wireU p`, then `C_main`'s opening; the phases `KS` and `KS` link are gone. -/
def phasesS2GU (p : Params) : List (Phase × List Item) :=
  (phasesS2GT p).take 3 ++ [(.tape, tapeU p), (.wire, wireU p)] ++ (phasesS2GT p).drop 7

/-- **The phases of `S2GL`** (lvm2 MB-LIN, Lean stage `3` with `p.mbLin`): `S2GU`'s without the phase `tables` (the
mini-bus's `ξ`, table rounds and column evaluations are gone; its three final GKR claims join `C_main`'s opening as
`K`-linear claims): the commit (with the pin), `bus`, the merged tape, the wire, `C_main`'s opening. -/
def phasesS2GL (p : Params) : List (Phase × List Item) :=
  (phasesS2GT p).take 2 ++ [(.tape, tapeU p), (.wire, wireU p)] ++ (phasesS2GT p).drop 7

/-! ## The schedule -/

/-- **The phases with their items** (`params.py`, `schedule`). The table phase ends with A23's
accumulator fold (BLUEPRINT §12.3, "phase 3b"): `κ` (`accLog` samples), the line polynomial's
`accVars + 1` coefficients, `t`, one zero scalar. lvm2 stage S2 (BLUEPRINT2 §2.2, FRZ-0): v1's `CH`
and `CH` link phases are replaced by the **tape** (T1: the instance point `r`, the 25 output
scalars; T2: the depth-24 GKR) and the **wire** (T3: the wiring sumcheck over the `logN` row
variables and `g_D`; T4: `D`'s slot reduction over the two lane bits, the 64 slices, the ring
switch); T5 sends nothing.

lvm2 roll 8 (B1, the typed bus-free backend; B-DES §1.2, `LvmTypedVSched.phasesT`, `scheduleT_eq`): the phase
`bus` carries the typed phases — the zerocheck (`τ`, 20 equality-mode rounds of 2 scalars, `a*, b*, c*`), the
wiring (`γ`, 21 rounds of 2, the 4 matrix and 4 region values), the `S_flat` relayout (19 rounds of 2, `v_R`), A23
at `Φ_Q` (`κ` (2), `h` (`accVars + 1 = 44`), `t`, the zero scalar) — and the mini-bus's grand product (`α`, `β`, depth
`busDepth`, `leafdecReads`); the phase `tables` is the mini-bus's table sumcheck (`ξ`, `tableRounds` rounds of 3,
`tableEvals`).

lvm2 roll 11 (M′, R11-E `S2GM`): **one commitment**. `C_rec` is merged into `C_main` (its content is `C_main`'s
stream block `S`, `LvmDecideV0.layout0`): the commit phase sends `C_main`'s cap alone and there is no `openRec`
phase (the constructor stays, the list has no such phase); every claim is opened by `openMain`. -/
def phases (p : Params) : List (Phase × List Item) :=
  if p.stage = 1 then phasesS2GF p else if p.stage = 2 then phasesS2GT p else
  if p.stage = 3 then (if p.mbLin then phasesS2GL p else phasesS2GU p) else
  [(.commit, [.cap (p.level ⟨.main, 0⟩).cap ⟨.main, 0⟩]),
   (.bus, List.flatten [smp 20, sumcheckI 20 2, rd 3, smp 1, sumcheckI 21 2, rd 4, rd 4, sumcheckI 19 2, rd 1,
     smp 2, rd (accVars + 1), smp 1, rd 1, smp (busBits + 1), gpI p.busDepth, rd p.leafdecReads]),
   (.tables, List.flatten [smp 1, sumcheckI p.tableRounds 3, rd p.tableEvals]),
   (.tape, List.flatten [smp p.logN, rd lanes, tapeLayersI p.logN]),
   (.wire, List.flatten [sumcheckI p.logN 2, rd 1, sumcheckI 2 2, rd kBits, smp ringStages]),
   (.ks, List.flatten [smp p.ksLog, rd lanes, keccakI p.ksLog, smp ringStages]),
   (.ksLink, List.flatten [smp (p.ksLog + laneBits), sumcheckI p.ksLog 2, rd 4]),
   (.openMain, smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]

/-- **The schedule**: the items of every phase, in order. -/
def schedule (p : Params) : List Item := (phases p).flatMap (·.2)

/-! Proof help (GOLF-DEC3): the kernel reduces `max acc len` on the tally's running maximum to the unevaluated
`acc` term and re-reduces the whole chain at the next step (quadratic: 22 of the 30 M heartbeats of `checks_P20`).
`a + (b - a)` is `max a b` and reduces to a literal (`Nat.add`, `Nat.sub`), so `maxQF` walks the items once. -/

end Lvm
end BroadLvmSchedule
