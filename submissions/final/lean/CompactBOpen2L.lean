-- Pure 2-level compact WHIR opening driver (`CompactBOpen2L`), split out of `CompactBVerify`
-- under PT-28 Scalpel #1 so 2L modules (`Lvm6Params2L`, `Lvm6Inner4*`) pull ZERO legacy 3-level
-- `ShortFrontBDef` / `Lvm6UnionB*` / `Lvm6VTwBFast` / `Pair*` imports.
import Subfield32Domain
import CompactBCodec

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm6 Lvm6.V

/-! ## L2 additive last-lane recovery (`240 B -> 256 B`, fold = 4, `finalLen = 260`) -/

namespace L2Recover

@[inline] def le64At (b : ByteArray) (o : Nat) : UInt64 :=
  (b.get! o).toUInt64 ||| ((b.get! (o + 1)).toUInt64 <<< 8) |||
  ((b.get! (o + 2)).toUInt64 <<< 16) ||| ((b.get! (o + 3)).toUInt64 <<< 24) |||
  ((b.get! (o + 4)).toUInt64 <<< 32) ||| ((b.get! (o + 5)).toUInt64 <<< 40) |||
  ((b.get! (o + 6)).toUInt64 <<< 48) ||| ((b.get! (o + 7)).toUInt64 <<< 56)

@[inline] def fkReduce (lo hi : UInt64) : UInt64 :=
  let d := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ d ^^^ (d <<< 1) ^^^ (d <<< 3) ^^^ (d <<< 4)

@[inline] def bmul64 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x1111111111111111
  let x1 := x &&& 0x2222222222222222
  let x2 := x &&& 0x4444444444444444
  let x3 := x &&& 0x8888888888888888
  let y0 := y &&& 0x1111111111111111
  let y1 := y &&& 0x2222222222222222
  let y2 := y &&& 0x4444444444444444
  let y3 := y &&& 0x8888888888888888
  (((x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)) &&& 0x1111111111111111) |||
    (((x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)) &&& 0x2222222222222222) |||
    (((x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)) &&& 0x4444444444444444) |||
    (((x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)) &&& 0x8888888888888888)

@[inline] def rev64 (x : UInt64) : UInt64 :=
  let x := ((x &&& 0x5555555555555555) <<< 1) ||| ((x >>> 1) &&& 0x5555555555555555)
  let x := ((x &&& 0x3333333333333333) <<< 2) ||| ((x >>> 2) &&& 0x3333333333333333)
  let x := ((x &&& 0x0F0F0F0F0F0F0F0F) <<< 4) ||| ((x >>> 4) &&& 0x0F0F0F0F0F0F0F0F)
  let x := ((x &&& 0x00FF00FF00FF00FF) <<< 8) ||| ((x >>> 8) &&& 0x00FF00FF00FF00FF)
  let x := ((x &&& 0x0000FFFF0000FFFF) <<< 16) ||| ((x >>> 16) &&& 0x0000FFFF0000FFFF)
  (x <<< 32) ||| (x >>> 32)

@[inline] def spread64 (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| (x <<< 16)) &&& 0x0000FFFF0000FFFF
  let x := (x ||| (x <<< 8)) &&& 0x00FF00FF00FF00FF
  let x := (x ||| (x <<< 4)) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| (x <<< 2)) &&& 0x3333333333333333
  (x ||| (x <<< 1)) &&& 0x5555555555555555

@[inline] def fkSq (a : UInt64) : UInt64 :=
  fkReduce (spread64 a) (spread64 (a >>> 32))

@[inline] def fkMulK (a b rb : UInt64) : UInt64 :=
  fkReduce (bmul64 a b) (rev64 (bmul64 (rev64 a) rb) >>> 1)

@[inline] def fkMul (a b : UInt64) : UInt64 :=
  fkMulK a b (rev64 b)

@[inline] def e2Mul (ar ai br bi : UInt64) : UInt64 × UInt64 :=
  let l0 := bmul64 ar br
  let l1 := bmul64 ai bi
  let lm := bmul64 (ar ^^^ ai) (br ^^^ bi)
  let rar := rev64 ar; let rai := rev64 ai; let rbr := rev64 br; let rbi := rev64 bi
  let h0 := bmul64 rar rbr
  let h1 := bmul64 rai rbi
  let hm := bmul64 (rar ^^^ rai) (rbr ^^^ rbi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  (fkReduce rl rh, fkReduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63))))

structure Rnd2 where
  ar : UInt64
  ai : UInt64
  br : UInt64
  bi : UInt64

structure Ctx where
  coeffsRe : Array UInt64
  coeffsIm : Array UInt64
  r0 : Rnd2
  r1 : Rnd2
  r2 : Rnd2
  r3 : Rnd2

def takeRound (xs : List NV) : Option (Rnd2 × List NV) :=
  match xs with
  | .draw dBeta :: .draw dAlpha :: rest =>
    let ab := Lvm.digestBytes dAlpha
    let bb := Lvm.digestBytes dBeta
    some (⟨le64At ab 0, le64At ab 8, le64At bb 0, le64At bb 8⟩, rest.drop 5)
  | _ => none

/-- Raw proof offset of the final level's first coefficient (`rd 58736 16` in `acc`). -/
def coeffRawOff : Nat := 58736

/-- Front offset of the final level's first coefficient: raw `58,736` lies in region 2 (`54,600 → 15,432`), so
it is front `15,432 + 4,136 = 19,568`. -/
def coeffFrontOff : Nat := 19568

/-- Entries of `acc` (newest first) ahead of the final level's 4 fold rounds: the query group's 4 entries (3 draws
and the nonce read), the bind draw (`.B`), and the 260 coefficient reads. -/
def roundsSkip : Nat := 5 + 260

/-- The final level's recovery context: its 260 coefficients from `front` (from `coeffFrontOff`; imaginary halves at
`+8`) and its 4 fold rounds from `acc` (behind `roundsSkip` entries). -/
def buildCtx (front : ByteArray) (acc : List NV) : Ctx :=
  let cre := Array.ofFn fun j : Fin 260 => le64At front (coeffFrontOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 260 => le64At front (coeffFrontOff + 8 + 16 * j.val)
  let z : Rnd2 := ⟨0, 0, 0, 0⟩
  match takeRound (acc.drop roundsSkip) with
  | none => ⟨cre, cim, z, z, z, z⟩
  | some (r3, rest3) =>
    match takeRound rest3 with
    | none => ⟨cre, cim, z, z, z, z⟩
    | some (r2, rest2) =>
      match takeRound rest2 with
      | none => ⟨cre, cim, z, z, z, z⟩
      | some (r1, rest1) =>
        match takeRound rest1 with
        | none => ⟨cre, cim, z, z, z, z⟩
        | some (r0, _) => ⟨cre, cim, r0, r1, r2, r3⟩

def nw9 (a : UInt64) : Array UInt64 × Array UInt64 :=
  let v0 := a
  let v1 := fkSq v0 ^^^ fkMul 0x0000000000000001 v0
  let v2 := fkSq v1 ^^^ fkMul 0x5d57376e5f9a7d08 v1
  let v3 := fkSq v2 ^^^ fkMul 0x5de204c693f45760 v2
  let v4 := fkSq v3 ^^^ fkMul 0xee05d455856c58a6 v3
  let v5 := fkSq v4 ^^^ fkMul 0x42ce19e1636efc4a v4
  let v6 := fkSq v5 ^^^ fkMul 0x11b3831d0c9aed88 v5
  let v7 := fkSq v6 ^^^ fkMul 0xaf271db45482960b v6
  let v8 := fkSq v7 ^^^ fkMul 0x55fcb900a94fe5a9 v7
  let w0 := v0
  let w1 := fkMul v1 0x07580a2c50a25052
  let w2 := fkMul v2 0x5eac2bf32a6ea8e0
  let w3 := fkMul v3 0xa9d44ed1d10b7866
  let w4 := fkMul v4 0xf7aefc57c539606c
  let w5 := fkMul v5 0xad765a18545d7390
  let w6 := fkMul v6 0xf437d2cbb76142e1
  let w7 := fkMul v7 0xaf48f66b9bfcc71a
  let w8 := fkMul v8 0xb3180035ec2fd383
  (#[w0, w1, w2, w3, w4, w5, w6, w7, w8],
   #[rev64 w0, rev64 w1, rev64 w2, rev64 w3, rev64 w4, rev64 w5, rev64 w6, rev64 w7, rev64 w8])

def novelFoldK (w rw cs : Array UInt64) : Nat → Nat → Nat → UInt64
  | 0, _, base => cs.getD base 0
  | bits + 1, half, base =>
    let lo := novelFoldK w rw cs bits (half >>> 1) base
    let hi := novelFoldK w rw cs bits (half >>> 1) (base + half)
    lo ^^^ fkMulK hi (w.getD bits 0) (rw.getD bits 0)

@[inline] def evalPFinalCoord8 (w rw cs : Array UInt64) : UInt64 :=
  let lo := novelFoldK w rw cs 8 128 0
  let w0 := w.getD 0 0; let rw0 := rw.getD 0 0
  let w1 := w.getD 1 0; let rw1 := rw.getD 1 0
  let w01 := fkMulK w0 w1 rw1
  let h0 := cs.getD 256 0
  let h1 := fkMulK (cs.getD 257 0) w0 rw0
  let h2 := fkMulK (cs.getD 258 0) w1 rw1
  let h3 := fkMulK (cs.getD 259 0) w01 (rev64 w01)
  let hi := h0 ^^^ h1 ^^^ h2 ^^^ h3
  lo ^^^ fkMulK hi (w.getD 8 0) (rw.getD 8 0)

@[inline] def u128Bytes (re im : UInt64) : ByteArray :=
  ⟨#[re.toUInt8, (re >>> 8).toUInt8, (re >>> 16).toUInt8, (re >>> 24).toUInt8,
     (re >>> 32).toUInt8, (re >>> 40).toUInt8, (re >>> 48).toUInt8, (re >>> 56).toUInt8,
     im.toUInt8, (im >>> 8).toUInt8, (im >>> 16).toUInt8, (im >>> 24).toUInt8,
     (im >>> 32).toUInt8, (im >>> 40).toUInt8, (im >>> 48).toUInt8, (im >>> 56).toUInt8]⟩

/-- Recover the omitted 16-byte lane 15 of an L2 row (`fold = 4`, 240 wire bytes -> 256 bytes). -/
def recoverTail (ctx : Ctx) (p : Nat) (raw : ByteArray) : ByteArray :=
  let x := (Lvm6.Subfield32.encode p).toUInt64
  let rx := rev64 x
  let (w, rw) := nw9 x
  let evalRe := evalPFinalCoord8 w rw ctx.coeffsRe
  let evalIm := evalPFinalCoord8 w rw ctx.coeffsIm
  let c0r := ctx.r0.ar ^^^ fkMulK ctx.r0.br x rx; let c0i := ctx.r0.ai ^^^ fkMulK ctx.r0.bi x rx
  let c1r := ctx.r1.ar ^^^ fkMulK ctx.r1.br x rx; let c1i := ctx.r1.ai ^^^ fkMulK ctx.r1.bi x rx
  let c2r := ctx.r2.ar ^^^ fkMulK ctx.r2.br x rx; let c2i := ctx.r2.ai ^^^ fkMulK ctx.r2.bi x rx
  let c3r := ctx.r3.ar ^^^ fkMulK ctx.r3.br x rx; let c3i := ctx.r3.ai ^^^ fkMulK ctx.r3.bi x rx
  let pair (u : Nat) : UInt64 × UInt64 :=
    let off := 32 * u
    let (pr, pi) := e2Mul c0r c0i (le64At raw off) (le64At raw (off + 8))
    if u == 7 then (pr, pi)
    else (le64At raw (off + 16) ^^^ pr, le64At raw (off + 24) ^^^ pi)
  let q (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := pair (2 * u)
    let (hr, hi) := pair (2 * u + 1)
    let (pr, pi) := e2Mul c1r c1i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let o (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := q (2 * u)
    let (hr, hi) := q (2 * u + 1)
    let (pr, pi) := e2Mul c2r c2i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let (lr, li) := o 0
  let (hr, hi) := o 1
  let (pr, pi) := e2Mul c3r c3i lr li
  u128Bytes (evalRe ^^^ hr ^^^ pr) (evalIm ^^^ hi ^^^ pi)

end L2Recover

/-- Per-level omitted byte count and recovery closure, constructed once per opening batch. -/
structure RowRecovery where
  bytes : Nat
  fill : Nat → Nat → ByteArray → ByteArray

/-! ## Compact schedule query cost -/

def qItemC (levs : List Lev) : Item → Nat
  | .E _ | .K _ | .cap _ => 0
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1 + (levs.getD i default).cnts.tail.length
  | .«open» _ => 1600

def qSchedC (levs : List Lev) (s : List Item) : Nat :=
  (s.map (qItemC levs)).sum

/-! ## Generalized 2-level `L1Recover` (`fold = 4` `240 -> 256 B` & `fold = 5` `496 -> 512 B`) -/

namespace L1Recover

open L2Recover

/-- Evaluate degree-260 final polynomial (`residualLog = 8`, `fold = 5`, `261` coefficients) at novel basis `w`. -/
@[inline] def evalPFinalCoord8_5 (w rw cs : Array UInt64) : UInt64 :=
  let lo := novelFoldK w rw cs 8 128 0
  let w0 := w.getD 0 0; let rw0 := rw.getD 0 0
  let w1 := w.getD 1 0; let rw1 := rw.getD 1 0
  let w2 := w.getD 2 0; let rw2 := rw.getD 2 0
  let w01 := fkMulK w0 w1 rw1
  let h0 := cs.getD 256 0
  let h1 := fkMulK (cs.getD 257 0) w0 rw0
  let h2 := fkMulK (cs.getD 258 0) w1 rw1
  let h3 := fkMulK (cs.getD 259 0) w01 (rev64 w01)
  let h4 := fkMulK (cs.getD 260 0) w2 rw2
  let hi := h0 ^^^ h1 ^^^ h2 ^^^ h3 ^^^ h4
  lo ^^^ fkMulK hi (w.getD 8 0) (rw.getD 8 0)

/-- 5-round L1 recovery context (`fold = 5`, `31 E2 = 496 B` wire -> `32 E2 = 512 B`, `4` Keccak perms under `32 B` salt). -/
structure Ctx5 where
  coeffsRe : Array UInt64
  coeffsIm : Array UInt64
  r0 : Rnd2
  r1 : Rnd2
  r2 : Rnd2
  r3 : Rnd2
  r4 : Rnd2

/-- Build a 4-round L1 recovery context from any `front` offset and `roundsSkip` (reuses `L2Recover.Ctx`). -/
def buildCtx4 (coeffOff roundsSkip : Nat) (front : ByteArray) (acc : List NV) : L2Recover.Ctx :=
  let cre := Array.ofFn fun j : Fin 260 => le64At front (coeffOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 260 => le64At front (coeffOff + 8 + 16 * j.val)
  let z : Rnd2 := ⟨0, 0, 0, 0⟩
  match takeRound (acc.drop roundsSkip) with
  | none => ⟨cre, cim, z, z, z, z⟩
  | some (r3, rest3) =>
    match takeRound rest3 with
    | none => ⟨cre, cim, z, z, z, z⟩
    | some (r2, rest2) =>
      match takeRound rest2 with
      | none => ⟨cre, cim, z, z, z, z⟩
      | some (r1, rest1) =>
        match takeRound rest1 with
        | none => ⟨cre, cim, z, z, z, z⟩
        | some (r0, _) => ⟨cre, cim, r0, r1, r2, r3⟩

/-- Build a 5-round L1 recovery context from any `front` offset and `roundsSkip` (`261` coefficients). -/
def buildCtx5 (coeffOff roundsSkip : Nat) (front : ByteArray) (acc : List NV) : Ctx5 :=
  let cre := Array.ofFn fun j : Fin 261 => le64At front (coeffOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 261 => le64At front (coeffOff + 8 + 16 * j.val)
  let z : Rnd2 := ⟨0, 0, 0, 0⟩
  match takeRound (acc.drop roundsSkip) with
  | none => ⟨cre, cim, z, z, z, z, z⟩
  | some (r4, rest4) =>
    match takeRound rest4 with
    | none => ⟨cre, cim, z, z, z, z, z⟩
    | some (r3, rest3) =>
      match takeRound rest3 with
      | none => ⟨cre, cim, z, z, z, z, z⟩
      | some (r2, rest2) =>
        match takeRound rest2 with
        | none => ⟨cre, cim, z, z, z, z, z⟩
        | some (r1, rest1) =>
          match takeRound rest1 with
          | none => ⟨cre, cim, z, z, z, z, z⟩
          | some (r0, _) => ⟨cre, cim, r0, r1, r2, r3, r4⟩

/-- Single butterfly fold step on `E2` lanes. -/
def bStep (c : UInt64 × UInt64) (f : Nat → UInt64 × UInt64) (u : Nat) : UInt64 × UInt64 :=
  let (lr, li) := f (2 * u)
  let (hr, hi) := f (2 * u + 1)
  let (pr, pi) := e2Mul c.1 c.2 lr li
  (hr ^^^ pr, hi ^^^ pi)

/-- Full 4-round butterfly fold of 16 `E2` lanes given `(c0..c3)` and lane accessor `lane`. -/
def fold4 (c0 c1 c2 c3 : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64) : UInt64 × UInt64 :=
  bStep c3 (bStep c2 (bStep c1 (bStep c0 lane))) 0

/-- Full 5-round butterfly fold of 32 `E2` lanes given `(c0..c4)` and lane accessor `lane`. -/
def fold5 (c0 c1 c2 c3 c4 : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64) : UInt64 × UInt64 :=
  bStep c4 (bStep c3 (bStep c2 (bStep c1 (bStep c0 lane)))) 0

/-- Recover lane 15 of a 4-round L1 row (`240 B -> +16 B = 256 B`, `1SP-M19-[7,4]`). -/
def recoverTail4 (ctx : L2Recover.Ctx) (p : Nat) (raw : ByteArray) : ByteArray :=
  L2Recover.recoverTail ctx p raw

/-- Recover lane 31 of a 5-round L1 row (`496 B -> +16 B = 512 B`, `1SP-M21-[8,5]`, `4` perms under `32 B` salt). -/
def recoverTail5 (ctx : Ctx5) (p : Nat) (raw : ByteArray) : ByteArray :=
  let x := (Lvm6.Subfield32.encode p).toUInt64
  let rx := rev64 x
  let (w, rw) := nw9 x
  let evalRe := evalPFinalCoord8_5 w rw ctx.coeffsRe
  let evalIm := evalPFinalCoord8_5 w rw ctx.coeffsIm
  let c0 := (ctx.r0.ar ^^^ fkMulK ctx.r0.br x rx, ctx.r0.ai ^^^ fkMulK ctx.r0.bi x rx)
  let c1 := (ctx.r1.ar ^^^ fkMulK ctx.r1.br x rx, ctx.r1.ai ^^^ fkMulK ctx.r1.bi x rx)
  let c2 := (ctx.r2.ar ^^^ fkMulK ctx.r2.br x rx, ctx.r2.ai ^^^ fkMulK ctx.r2.bi x rx)
  let c3 := (ctx.r3.ar ^^^ fkMulK ctx.r3.br x rx, ctx.r3.ai ^^^ fkMulK ctx.r3.bi x rx)
  let c4 := (ctx.r4.ar ^^^ fkMulK ctx.r4.br x rx, ctx.r4.ai ^^^ fkMulK ctx.r4.bi x rx)
  let lane0 (idx : Nat) : UInt64 × UInt64 :=
    if idx < 31 then (le64At raw (16 * idx), le64At raw (16 * idx + 8)) else (0, 0)
  let (fr, fi) := fold5 c0 c1 c2 c3 c4 lane0
  u128Bytes (evalRe ^^^ fr) (evalIm ^^^ fi)

private theorem u64_xor_cancel (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  apply UInt64.eq_of_toBitVec_eq
  change (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec = a.toBitVec
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u64_xor_zero_right (a : UInt64) : a ^^^ (0 : UInt64) = a := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec ^^^ (0 : BitVec 64) = a.toBitVec
  exact BitVec.xor_zero

private theorem u64_xor_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply UInt64.eq_of_toBitVec_eq
  change (a.toBitVec ^^^ b.toBitVec) ^^^ c.toBitVec = a.toBitVec ^^^ (b.toBitVec ^^^ c.toBitVec)
  exact BitVec.xor_assoc _ _ _

private def xorAt (n : Nat) (d : UInt64 × UInt64) (f : Nat → UInt64 × UInt64) (i : Nat) : UInt64 × UInt64 :=
  if i = n then (d.1 ^^^ (f i).1, d.2 ^^^ (f i).2) else f i

private theorem bStep_xorAt_odd (c d : UInt64 × UInt64) (f : Nat → UInt64 × UInt64) (k : Nat) :
    bStep c (xorAt (2 * k + 1) d f) = xorAt k d (bStep c f) := by
  funext u
  unfold bStep xorAt
  have hev : 2 * u ≠ 2 * k + 1 := by omega
  rw [if_neg hev]
  by_cases hu : u = k
  · subst hu
    simp only [↓reduceIte, u64_xor_assoc]
  · have hne : 2 * u + 1 ≠ 2 * k + 1 := by omega
    rw [if_neg hne, if_neg hu]

private theorem setAt_eq_xorAt_zero (n : Nat) (d : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64) :
    (fun i => if i = n then d else lane i) = xorAt n d (fun i => if i = n then (0, 0) else lane i) := by
  funext i
  unfold xorAt
  by_cases hi : i = n
  · subst hi; simp only [↓reduceIte, u64_xor_zero_right]
  · simp only [hi, ↓reduceIte]

/-- Algebraic linearity of `fold4` in lane 15: setting lane 15 to `target ^^^ fold4(0 at 15)` folds to `target`. -/
theorem fold4_recover_last (c0 c1 c2 c3 target : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64) :
    let base := fold4 c0 c1 c2 c3 (fun i => if i = 15 then (0, 0) else lane i)
    fold4 c0 c1 c2 c3 (fun i => if i = 15 then (target.1 ^^^ base.1, target.2 ^^^ base.2) else lane i) = target := by
  dsimp only [fold4]
  set f0 : Nat → UInt64 × UInt64 := fun i => if i = 15 then (0, 0) else lane i
  set base := bStep c3 (bStep c2 (bStep c1 (bStep c0 f0))) 0
  set d : UInt64 × UInt64 := (target.1 ^^^ base.1, target.2 ^^^ base.2)
  rw [setAt_eq_xorAt_zero 15 d lane]
  change bStep c3 (bStep c2 (bStep c1 (bStep c0 (xorAt (2 * 7 + 1) d f0)))) 0 = target
  rw [bStep_xorAt_odd c0 d f0 7]
  change bStep c3 (bStep c2 (bStep c1 (xorAt (2 * 3 + 1) d (bStep c0 f0)))) 0 = target
  rw [bStep_xorAt_odd c1 d _ 3]
  change bStep c3 (bStep c2 (xorAt (2 * 1 + 1) d (bStep c1 (bStep c0 f0)))) 0 = target
  rw [bStep_xorAt_odd c2 d _ 1]
  change bStep c3 (xorAt (2 * 0 + 1) d (bStep c2 (bStep c1 (bStep c0 f0)))) 0 = target
  rw [bStep_xorAt_odd c3 d _ 0]
  simp only [xorAt, ↓reduceIte, d, base, u64_xor_cancel]

/-- Algebraic linearity of `fold5` in lane 31: setting lane 31 to `target ^^^ fold5(0 at 31)` folds to `target`. -/
theorem fold5_recover_last (c0 c1 c2 c3 c4 target : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64) :
    let base := fold5 c0 c1 c2 c3 c4 (fun i => if i = 31 then (0, 0) else lane i)
    fold5 c0 c1 c2 c3 c4 (fun i => if i = 31 then (target.1 ^^^ base.1, target.2 ^^^ base.2) else lane i) = target := by
  dsimp only [fold5]
  set f0 : Nat → UInt64 × UInt64 := fun i => if i = 31 then (0, 0) else lane i
  set base := bStep c4 (bStep c3 (bStep c2 (bStep c1 (bStep c0 f0)))) 0
  set d : UInt64 × UInt64 := (target.1 ^^^ base.1, target.2 ^^^ base.2)
  rw [setAt_eq_xorAt_zero 31 d lane]
  change bStep c4 (bStep c3 (bStep c2 (bStep c1 (bStep c0 (xorAt (2 * 15 + 1) d f0))))) 0 = target
  rw [bStep_xorAt_odd c0 d f0 15]
  change bStep c4 (bStep c3 (bStep c2 (bStep c1 (xorAt (2 * 7 + 1) d (bStep c0 f0))))) 0 = target
  rw [bStep_xorAt_odd c1 d _ 7]
  change bStep c4 (bStep c3 (bStep c2 (xorAt (2 * 3 + 1) d (bStep c1 (bStep c0 f0))))) 0 = target
  rw [bStep_xorAt_odd c2 d _ 3]
  change bStep c4 (bStep c3 (xorAt (2 * 1 + 1) d (bStep c2 (bStep c1 (bStep c0 f0))))) 0 = target
  rw [bStep_xorAt_odd c3 d _ 1]
  change bStep c4 (xorAt (2 * 0 + 1) d (bStep c3 (bStep c2 (bStep c1 (bStep c0 f0))))) 0 = target
  rw [bStep_xorAt_odd c4 d _ 0]
  simp only [xorAt, ↓reduceIte, d, base, u64_xor_cancel]

end L1Recover

/-! ## Weave-free 2-level compact verifier driver (`Driver2LFast`, D141 Fix V3) -/

/-- Parameterized 2-level compact wire layout (`tree < 2`, `ht ≤ 26`, odd leaf tags in `{245, 261, 373, 501, 509, 645}`,
with schedule-specific MCHG byte-width table `bwOf := sched.mchgBytes`). -/
structure Compact2LLayout where
  frontBytes      : Nat
  maxPayloadBytes : Nat
  regions         : List (Nat × Nat × Nat)
  frames          : Array (Nat × Nat)
  rowRecovery     : ByteArray → ByteArray → List NV → Nat → RowRecovery
  bwOf            : Nat → Nat → Nat := Lvm6.Params17BS.mchgBytes

/-- Read `[off, off + size)` of virtual raw proof from `front` for a `Compact2LLayout`. -/
def readField2L (lay : Compact2LLayout) (front : ByteArray) (off size : Nat) : Option ByteArray :=
  match lay.regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop) with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + (off - start)
    if pos + size ≤ front.size then some (front.extract pos (pos + size)) else none

/-- Check that `top` matches the cap entry in `front` for a `Compact2LLayout`. -/
def capHitFront2L (lay : Compact2LLayout) (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  if idx < 2 ^ lv then
    match readField2L lay front (co + 32 * idx) 32 with
    | none => false
    | some bytes => decide (bytes = Lvm.digestBytes top)
  else false

/-- Byte-tight payload check for a `Compact2LLayout`. -/
def tightExact2L (lay : Compact2LLayout) (r : Reader) : Bool :=
  decide (r.input.size = (r.next + 7) / 8) && decide (r.input.size ≤ lay.maxPayloadBytes)

/-- Weave-free 2-level driver state: stores opened leaf rows directly (`rows : Array (Array ByteArray)`),
eliminating both `encodeOpeningsFast` (`32 * path` sibling copies) and `weaveFast` (`raw` allocation). -/
structure Driver2LFast where
  cursor : NS
  read   : Reader
  rows   : Array (Array ByteArray)

abbrev Decoded2LFast := Array (Array ByteArray) × List NV
abbrev Step2LFast := Driver2LFast → (Driver2LFast → OProg (Option Decoded2LFast)) → OProg (Option Decoded2LFast)

/-- Weave-free 2-level `Prims` driver (`tree < 2`, `path ≤ 26`). -/
def prims2LFast (lay : Compact2LLayout) (front : ByteArray) (levs : List Lev) : Prims Step2LFast where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun w s k =>
    let old := s.cursor
    match readField2L lay front old.off w with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + w
        nr := old.nr + 1
        buf := old.buf ++ bytes
        acc := .rd old.off w :: old.acc }
      k { s with cursor := cursor }
  draw := fun chk upd s k =>
    let old := s.cursor
    if 32 + old.buf.size ≤ queryCap then
      .query (Lvm.digestBytes old.st ++ old.buf) fun a =>
        let N := Lvm.answerBits a
        if chk N then
          let cursor := { old with
            st := a
            buf := ByteArray.empty
            ps := upd old.ps N
            acc := .draw a :: old.acc }
          k { s with cursor := cursor }
        else .ret none
    else .ret none
  cap := fun ht w s k =>
    let old := s.cursor
    let size := 32 * 2 ^ capOfL levs ht w
    match readField2L lay front old.off size with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + size
        buf := old.buf ++ bytes
        caps := old.caps ++ [(old.off, ht, w)]
        acc := .cap ht w :: old.acc }
      k { s with cursor := cursor }
  reset := fun s k => k { s with cursor := { s.cursor with ps := [] } }
  opn := fun i s k =>
    let old := s.cursor
    match old.caps[i]?, lay.frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      if i ≥ 2 ∨ s.rows.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 32 ∨ path > 26 then .ret none
      else
        let tail := lay.rowRecovery front s.read.input old.acc i
        (openCompressedWith lay.bwOf i ht path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFront2L lay front co ht lv o.position o.current) &&
                decide (opened.length = old.ps.length ∧ old.ps.length * record = f.2) then
              let rowArr : Array ByteArray := (opened.map (·.row)).toArray
              let os := (List.range old.ps.length).map fun idx => old.off + idx * record
              let updated := { old with
                off := old.off + f.2
                acc := .rows i old.ps wd oc lb os :: old.acc }
              k { cursor := updated, read := next, rows := s.rows.push rowArr }
            else .ret none
    | _, _ => .ret none

/-- Weave-free finish: validates `rows.size = 2`, payload tightness, and invokes `F` directly on `(front, rows, acc)`. -/
def finish2LFast (lay : Compact2LLayout) (rawSize : Nat) (front : ByteArray)
    (F : ByteArray → Array (Array ByteArray) → List NV → Bool) (s : Driver2LFast) : OProg (Option Decoded2LFast) :=
  if s.rows.size ≠ 2 ∨ s.cursor.off ≠ rawSize ∨
      s.read.restZero = false ∨ tightExact2L lay s.read = false then .ret none
  else
    .ret (if F front s.rows s.cursor.acc then some (s.rows, s.cursor.acc) else none)

private theorem queries_rep_2LFast_le (H : ByteArray → Digest) (P : Prims Step2LFast)
    (hseq : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskip : P.skip = fun s k => k s)
    (f : Step2LFast) (q : Nat)
    (hf : ∀ s k B, (∀ s', ((k s').queries H).length ≤ B) → ((f s k).queries H).length ≤ q + B) :
    ∀ n s k B, (∀ s', ((k s').queries H).length ≤ B) → ((P.rep f n s k).queries H).length ≤ n * q + B
  | 0, s, k, B, hk => by simp only [Prims.rep, hskip, Nat.zero_mul, Nat.zero_add]; exact hk s
  | n + 1, s, k, B, hk => by
    simp only [Prims.rep, hseq, Nat.succ_mul]
    have h1 := hf s (fun s' => P.rep f n s' k) (n * q + B)
      (fun s' => queries_rep_2LFast_le H P hseq hskip f q hf n s' k B hk)
    exact h1.trans (by omega)

private theorem queries_draw_2LFast_le (H : ByteArray → Digest) (lay : Compact2LLayout) (front : ByteArray)
    (levs : List Lev) (chk : Nat → Bool) (upd : List Nat → Nat → List Nat)
    (s : Driver2LFast) (k : Driver2LFast → OProg (Option Decoded2LFast)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((prims2LFast lay front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [prims2LFast]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [if_pos hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [if_neg hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_2LFast_le (H : ByteArray → Digest) (lay : Compact2LLayout) (front : ByteArray)
    (levs : List Lev) (w : Nat) (s : Driver2LFast) (k : Driver2LFast → OProg (Option Decoded2LFast)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((prims2LFast lay front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [prims2LFast, Nat.zero_add]
  cases readField2L lay front s.cursor.off w with
  | none => simp [OProg.queries]
  | some _ => exact hk _

private theorem queries_posRest_2LFast_le (H : ByteArray → Digest) (lay : Compact2LLayout) (front : ByteArray)
    (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver2LFast) (k : Driver2LFast → OProg (Option Decoded2LFast)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((prims2LFast lay front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, prims2LFast, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_2LFast_le H lay front levs tt (addPs ht c) s
      (fun s' => (prims2LFast lay front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_2LFast_le H lay front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_item_2LFast_le (H : ByteArray → Digest) (lay : Compact2LLayout) (front : ByteArray)
    (levs : List Lev) (item : Item) (s : Driver2LFast) (k : Driver2LFast → OProg (Option Decoded2LFast)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((prims2LFast lay front levs).item levs item s k).queries H).length ≤ qItemC levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemC] using
      queries_rep_2LFast_le H (prims2LFast lay front levs) rfl rfl ((prims2LFast lay front levs).rd 16) 0
        (queries_rd_2LFast_le H lay front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemC] using
      queries_rep_2LFast_le H (prims2LFast lay front levs) rfl rfl ((prims2LFast lay front levs).rd 8) 0
        (queries_rd_2LFast_le H lay front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, prims2LFast, qItemC, Nat.zero_add]
    cases readField2L lay front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some _ => exact hk _
  | B =>
    simpa [Prims.item, qItemC] using queries_draw_2LFast_le H lay front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, prims2LFast, qItemC] using
      queries_rd_2LFast_le H lay front levs 8 s (fun s' => (prims2LFast lay front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_2LFast_le H lay front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemC] using
      queries_rep_2LFast_le H (prims2LFast lay front levs) rfl rfl ((prims2LFast lay front levs).draw tt keepPs) 1
        (queries_draw_2LFast_le H lay front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemC]
    have h1 := queries_rd_2LFast_le H lay front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (prims2LFast lay front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (prims2LFast lay front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_2LFast_le H lay front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_2LFast_le H lay front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, prims2LFast, qItemC]
    cases hc : s.cursor.caps[i]? with
    | none => simp [OProg.queries]
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : lay.frames[i]? with
      | none => simp [OProg.queries]
      | some f =>
        dsimp only
        split
        · simp [OProg.queries]
        · rename_i hok
          have hps : s.cursor.ps.length ≤ 32 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 26 := by omega
          rw [OProg.queries_bind]
          let tail := lay.rowRecovery front s.read.input s.cursor.acc i
          have hq := openCompressedWith_queries_le lay.bwOf H i ht (ht - capOfL levs ht wd)
            (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1600 := by nlinarith
          have hq1600 : (OProg.queries H (openCompressedWith lay.bwOf i ht (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1600 := hq.trans hmul
          apply Nat.add_le_add hq1600
          cases evalOracle H (openCompressedWith lay.bwOf i ht (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
              0 tail.bytes tail.fill s.cursor.ps s.read) with
          | none => simp [OProg.queries]
          | some pair =>
            dsimp only
            split
            · exact hk _
            · simp [OProg.queries]

/-- Query-count bound for `prims2LFast`: mirrors `queries_walkC_le` (`≤ 1600` per opening, zero weave/encode overhead). -/
theorem walk_queries_2LFast_le (lay : Compact2LLayout) (front : ByteArray) (levs : List Lev)
    (sched : List Item) (H : ByteArray → Digest) :
    ∀ s k B, (∀ s', ((k s').queries H).length ≤ B) →
      (((prims2LFast lay front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B := by
  induction sched with
  | nil =>
    intro s k B hk
    simp only [Prims.walk, prims2LFast, qSchedC, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | cons it rest ih =>
    intro s k B hk
    simp only [Prims.walk, qSchedC, List.map_cons, List.sum_cons]
    have h1 := queries_item_2LFast_le H lay front levs it s
      (fun s' => (prims2LFast lay front levs).walk levs rest s' k) (qSchedC levs rest + B)
      (fun s' => ih s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedC, Nat.add_assoc])

end Lvm6.CompactB
