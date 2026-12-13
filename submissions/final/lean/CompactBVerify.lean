import Subfield32Domain
-- Compact Shape-B verifier (`VSBcompact`) over ShortFront and pruned 228-bit truncated Merkle multiproofs.
-- Expands the ShortFront prefix into `front` (the 4 non-opening segments of 3-level B1 `P17B`),
-- decodes and verifies the 3 WHIR opening batches via `openCompressed` (228-bit siblings + zero-prefixed L0 rows
-- + L2 16-byte additive last-lane recovery), weaves back the canonical unpacked `raw` proof of size `pzB`,
-- and runs `FBcB`. Proves: `VSBcompact_off`, `queries_VSBcompact`, and `VSBcompact_replaysT`.
import CompactBCodec
import ShortFrontBDef
import Lvm6VTwBDep
import Lvm6VBFin

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

/-! ## Compact layout constants for `P17B` (3-level B1: `D = 3, S = 8`, `lanes = 46`, `ks = [6,4,5]`, `lv = [0, 0, 0]`) -/

/-- Exact concatenated byte length of the 4 non-opening segments of `P17B`. -/
def frontBytes : Nat := logicalFrontB

/-- Largest compact payload for the 3 pruned 228-bit WHIR opening batches. -/
def payloadBytes : Nat := 58577

/-- Largest compact proof size `shortFrontBytes + payloadBytes` (`73,344 B`). -/
def pzBC : Nat := shortFrontBytes + payloadBytes

/-- G2 (236-B rows on l48, every length <= 73,361): the numbers of trailing zero padding bytes a proof may leave off. -/
def cutsBC : List Nat := [0, 29, 58, 86, 143, 200, 257, 314, 400, 542]

/-- the admissible proof sizes, `pzBC` minus a cut (`73,344 … 72,802 B`). -/
def sizesBC : List Nat := cutsBC.map fun d => pzBC - d

/-- l50: the payload holds the bytes read (`used`, up to the cursor), and no admissible payload size
below this one holds them: the proof has the least admissible size for its content. -/
def tightBC (r : Reader) : Bool :=
  decide ((r.next + 7) / 8 ≤ r.input.size) &&
    cutsBC.all fun d => decide (r.input.size ≤ payloadBytes - d ∨ payloadBytes - d < (r.next + 7) / 8)

/-- l50: the size is determined by the content. Two payloads of admissible sizes that are both tight
for the same cursor have the same size. -/
theorem tightBC_unique {r₁ r₂ : Reader} (hn : r₁.next = r₂.next)
    (h₁ : r₁.input.size ∈ cutsBC.map fun d => payloadBytes - d)
    (h₂ : r₂.input.size ∈ cutsBC.map fun d => payloadBytes - d)
    (t₁ : tightBC r₁ = true) (t₂ : tightBC r₂ = true) : r₁.input.size = r₂.input.size := by
  unfold tightBC at t₁ t₂
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at t₁ t₂
  obtain ⟨d₁, m₁, e₁⟩ := List.mem_map.mp h₁
  obtain ⟨d₂, m₂, e₂⟩ := List.mem_map.mp h₂
  have a := t₁.2 d₂ m₂
  have b := t₂.2 d₁ m₁
  have u₁ := t₁.1
  have u₂ := t₂.1
  rw [hn] at a u₁
  omega

/-- The 4 non-opening segments `(rawStart, rawStop, frontDest)` of `P17B`. -/
def regions : List (Nat × Nat × Nat) :=
  [(0, 11224, 0),
   (49864, 50296, 11224),
   (73336, 77880, 11656),
   (98008, 98328, 16200)]

/-- The 3 opening frames `(rawStart, rawBytes)` of `P17B`. -/
def frames : Array (Nat × Nat) :=
  #[(11224, 38640), (50296, 23040), (77880, 20128)]

def frameSizes : List Nat := [38640, 23040, 20128]

/-- Read `[off, off + size)` of the virtual raw proof from `front`. -/
def readField (front : ByteArray) (off size : Nat) : Option ByteArray :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop) with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + (off - start)
    if pos + size ≤ front.size then some (front.extract pos (pos + size)) else none

/-- Check that `top` matches the cap entry in `front` at `(co, ht, lv, p)`. -/
def capHitFront (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  if idx < 2 ^ lv then
    match readField front (co + 32 * idx) 32 with
    | none => false
    | some bytes => decide (bytes = Lvm.digestBytes top)
  else false

/-- Re-encode one opening (`row ++ siblings` in leaf-to-cap order). -/
def encodeOpening (p : Prefix) : ByteArray :=
  p.siblingsRev.reverse.foldl (fun acc d => acc ++ Lvm.digestBytes d) p.row

/-- Re-encode a batch of openings back-to-back. -/
def encodeOpenings (ps : List Prefix) : ByteArray :=
  ps.foldl (fun acc p => acc ++ encodeOpening p) ByteArray.empty

/-- Append a 32-byte digest into `buf` without allocating an intermediate `ByteArray`. -/
@[inline] def pushDigest (buf : ByteArray) (d : Digest) : ByteArray :=
  d.toArray.foldl ByteArray.push buf

private theorem foldl_push_list (l : List UInt8) (buf : ByteArray) :
    l.foldl ByteArray.push buf = buf ++ ⟨⟨l⟩⟩ := by
  induction l generalizing buf with
  | nil =>
    change buf = buf ++ ByteArray.empty
    rw [ByteArray.append_empty]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    apply ByteArray.ext
    rw [← Array.toList_inj]
    simp [ByteArray.data_append, ByteArray.data_push]

theorem pushDigest_eq (buf : ByteArray) (d : Digest) :
    pushDigest buf d = buf ++ Lvm.digestBytes d := by
  unfold pushDigest Lvm.digestBytes
  rw [← Array.foldl_toList]
  exact foldl_push_list d.toArray.toList buf

/-- Single-buffer encoding of one opening into `buf`. -/
def encodeOpeningInto (buf : ByteArray) (p : Prefix) : ByteArray :=
  let buf := p.row.copySlice 0 buf buf.size p.row.size false
  p.siblingsRev.reverse.foldl pushDigest buf

/-- Pre-allocated single-buffer encoding of a batch of openings. -/
def encodeOpeningsFast (cap : Nat) (ps : List Prefix) : ByteArray :=
  ps.foldl encodeOpeningInto (ByteArray.emptyWithCapacity cap)

private theorem foldl_append_shift {α : Type} (f : α → ByteArray) (xs : List α) (a b : ByteArray) :
    xs.foldl (fun acc x => acc ++ f x) (a ++ b) = a ++ xs.foldl (fun acc x => acc ++ f x) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ByteArray.append_assoc]
    exact ih (b ++ f x)

theorem encodeOpeningInto_eq (buf : ByteArray) (p : Prefix) :
    encodeOpeningInto buf p = buf ++ encodeOpening p := by
  unfold encodeOpeningInto encodeOpening
  rw [copySlice_append_end, Nat.zero_add, ByteArray.extract_zero_size]
  have hfn : pushDigest = fun acc d => acc ++ Lvm.digestBytes d :=
    funext fun a => funext fun d => pushDigest_eq a d
  rw [hfn]
  exact foldl_append_shift Lvm.digestBytes p.siblingsRev.reverse buf p.row

theorem encodeOpeningsFast_eq (cap : Nat) (ps : List Prefix) :
    encodeOpeningsFast cap ps = encodeOpenings ps := by
  unfold encodeOpeningsFast encodeOpenings
  have hfn : encodeOpeningInto = fun acc p => acc ++ encodeOpening p :=
    funext fun a => funext fun p => encodeOpeningInto_eq a p
  rw [hfn]
  rfl

/-- Weave `front` and the 3 reconstructed opening blobs into the canonical `pzB`-byte `raw` proof. -/
def weave (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  front.extract 0 11224 ++ op.getD 0 ByteArray.empty ++
  front.extract 11224 11656 ++ op.getD 1 ByteArray.empty ++
  front.extract 11656 16200 ++ op.getD 2 ByteArray.empty ++
  front.extract 16200 16520

/-- Single-buffer pre-allocated `weave` via `copySlice`. -/
def weaveFast (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  let b0 := op.getD 0 ByteArray.empty
  let b1 := op.getD 1 ByteArray.empty
  let b2 := op.getD 2 ByteArray.empty
  let out := ByteArray.emptyWithCapacity (front.size + b0.size + b1.size + b2.size)
  let out := front.copySlice 0 out out.size 11224 false
  let out := b0.copySlice 0 out out.size b0.size false
  let out := front.copySlice 11224 out out.size 432 false
  let out := b1.copySlice 0 out out.size b1.size false
  let out := front.copySlice 11656 out out.size 4544 false
  let out := b2.copySlice 0 out out.size b2.size false
  front.copySlice 16200 out out.size 320 false

theorem weaveFast_eq (front : ByteArray) (op : Array ByteArray) :
    weaveFast front op = weave front op := by
  unfold weaveFast weave
  dsimp only
  have hemp : ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty := fun _ => rfl
  simp only [copySlice_append_end, Nat.zero_add, ByteArray.extract_zero_size, hemp, ByteArray.empty_append]

/-! ## L2 additive last-lane recovery (`496 B -> 512 B`, fold = 5, `finalLen = 261`) -/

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
  r4 : Rnd2

def takeRound (xs : List NV) : Option (Rnd2 × List NV) :=
  match xs with
  | .draw dBeta :: .draw dAlpha :: rest =>
    let ab := Lvm.digestBytes dAlpha
    let bb := Lvm.digestBytes dBeta
    some (⟨le64At ab 0, le64At ab 8, le64At bb 0, le64At bb 8⟩, rest.drop 5)
  | _ => none

/-- Raw proof offset of the final level's first coefficient (the read `rd 73696 16` in `acc`). -/
def coeffRawOff : Nat := 73696

/-- Front offset of the final level's first coefficient: raw `coeffRawOff` lies in region 2 (`74,440 → 11,656`), so
it is front `11,656 + 360 = 12,016` (`l2RecoverOff_ctl` checks it against `readField`). -/
def coeffFrontOff : Nat := 12016

/-- Entries of `acc` (newest first) ahead of the final level's 5 fold rounds: the query group's 5 entries (3 draws,
the nonce read, a draw) and the 261 coefficient reads. -/
def roundsSkip : Nat := 5 + 261

/-- The final level's recovery context: its 261 coefficients from `front` (from `coeffFrontOff`; imaginary halves at
`+8`) and its 5 fold rounds from `acc` (behind `roundsSkip` entries). -/
def buildCtx (front : ByteArray) (acc : List NV) : Ctx :=
  let cre := Array.ofFn fun j : Fin 261 => le64At front (coeffFrontOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 261 => le64At front (coeffFrontOff + 8 + 16 * j.val)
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
    -- The two bottom levels always fold four consecutive coefficients.
    if bits == 1 && half == 2 then
      let w0 := w.getD 0 0
      let r0 := rw.getD 0 0
      let a := cs.getD base 0 ^^^ fkMulK (cs.getD (base + 1) 0) w0 r0
      let b := cs.getD (base + 2) 0 ^^^ fkMulK (cs.getD (base + 3) 0) w0 r0
      a ^^^ fkMulK b (w.getD 1 0) (rw.getD 1 0)
    else
    let lo := novelFoldK w rw cs bits (half >>> 1) base
    let hi := novelFoldK w rw cs bits (half >>> 1) (base + half)
    lo ^^^ fkMulK hi (w.getD bits 0) (rw.getD bits 0)

@[inline] def evalPFinalCoord8 (w rw cs : Array UInt64) : UInt64 :=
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

@[inline] def u128Bytes (re im : UInt64) : ByteArray :=
  ⟨#[re.toUInt8, (re >>> 8).toUInt8, (re >>> 16).toUInt8, (re >>> 24).toUInt8,
     (re >>> 32).toUInt8, (re >>> 40).toUInt8, (re >>> 48).toUInt8, (re >>> 56).toUInt8,
     im.toUInt8, (im >>> 8).toUInt8, (im >>> 16).toUInt8, (im >>> 24).toUInt8,
     (im >>> 32).toUInt8, (im >>> 40).toUInt8, (im >>> 48).toUInt8, (im >>> 56).toUInt8]⟩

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
  let c4r := ctx.r4.ar ^^^ fkMulK ctx.r4.br x rx; let c4i := ctx.r4.ai ^^^ fkMulK ctx.r4.bi x rx
  let pair (u : Nat) : UInt64 × UInt64 :=
    let off := 32 * u
    let (pr, pi) := e2Mul c0r c0i (le64At raw off) (le64At raw (off + 8))
    if u == 15 then (pr, pi)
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
  let s (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := o (2 * u)
    let (hr, hi) := o (2 * u + 1)
    let (pr, pi) := e2Mul c3r c3i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let (lr, li) := s 0
  let (hr, hi) := s 1
  let (pr, pi) := e2Mul c4r c4i lr li
  u128Bytes (evalRe ^^^ hr ^^^ pr) (evalIm ^^^ hi ^^^ pi)

def spongeStates : Array UInt64 := #[
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x8030500001e0840c, 0x38ca983082300106, 0x08b0340041c14101,
    0x2002783081a00483, 0x10488c0040d14100, 0x00049840d3042220, 0x11932210b0700202,
    0x40038e20070020f0, 0x31953040d0600010, 0x60030c30241400c2, 0x0000a50434031950,
    0x003e0038090a8080, 0xc400828e0c100043, 0x0022263021081812, 0xc41c018a18108081,
    0x01840c580e382590, 0x3e08505001060000, 0x040c0061063a6584, 0x39801c4809030010,
    0x0a08402100074184, 0x80859c8008192199, 0xc700080080e020e2, 0x008584804017321c,
    0x4100180008e801a1, 0x06000c00c0063266, 0x43e30b96ff110a58, 0xd642c7df22b4173c,
    0xbfd660dfe2e0051d, 0xa303b734f55677e6, 0x37c05e405b01af0c, 0x0b5033314f45c5cb,
    0x44f0fbf5606f647a, 0x34fe5a6214181ed1, 0xb42abc5de738ddd5, 0x7a8e099fe258e5d8,
    0x2d6cbeb27c4bc219, 0xa58159b967a3ad93, 0xa4036d7eaf457157, 0x5f252e8e367f3dc8,
    0x5e8f6ad5d330526e, 0x4fcb128386812f6e, 0x02c154103bd90dd0, 0x375463e874af271c,
    0x1cee752edb4b48f6, 0x36e67b423707dcb0, 0xf36ba8b04378f57a, 0xcfcd9cecd3ade3d5,
    0x7fc73c7b61494b4c, 0xb913d9d348a8e89a, 0x1edca3008e4023a2, 0x309632a97ced9ce8,
    0x96cce37672278288, 0xb8b4102d555463a0, 0x781cb76c1b390af6, 0x5efe9079fbd06374,
    0x8c004295c6f66cea, 0x7063b2fd56e7e2e5, 0x5c202896127a3201, 0xde117f77f405d44b,
    0x93350e8d9591bc9e, 0x4735c6634ea08aa2, 0x479dabb00fd1751d, 0xd06cfd3ab48c6998,
    0xe4c33c7972e95e5c, 0x525049f077812bc0, 0x31a6e97ccae2238d, 0x43976056b7e1952d,
    0x4a71a7f66478dd99, 0x2adef1f0f476bc2f, 0xe9231008af083f0c, 0xf19d1873be49dca9,
    0xf7cc92e1c5618e18, 0x3aba6fb87aad63aa, 0x73f3b6a47154402f, 0x4577f0cb2ccb722a,
    0x4089b1d2ef5d3a26, 0x8409f6c9be239ecb, 0x12657d5a4568ead5, 0x4d9f3e32387e66d3,
    0x3be7f6680bb1c847, 0x61ed7fb0ce6ca6af, 0x3671348a3fbd6487, 0x81e9f633f01dcf03,
    0xab5eefa38e5546d9, 0x8298d4e430062494, 0x3229e84a8e1704c2, 0x56f221867a1b3140,
    0xdb7043cf08757bb2, 0x52de6de69935b888, 0x98a1c2d38194eda1, 0x9af85d4549fb53c7,
    0x667e09de6b59e740, 0xc08877b3d1a7a9f3, 0x5da108d19209739f, 0xe0e096ffe4ff71ea,
    0x77badafbfd43d602, 0x50a13329b93c785f, 0xf8ae145adffbe076, 0x366d5164bb8f0bb5,
    0x438298aa08f16a54, 0x06ee364e771b6bcf, 0xe658feaa402f4bd5, 0xd9c51e50969aab69,
    0x9473996fe1bb4ceb, 0xf51cb0626da6f085, 0xd2ea3cac414eb63b, 0xf55fd4ddbf081e7d,
    0xf666c3286f380b1d, 0xc9e47ebe6f50efb2, 0xd19df82730ea16b5, 0x03fb7294d1438d9b,
    0x40b5bb60943d81fe, 0x65dee655c35a4195, 0x53e3c5f2892e6bdb, 0x908c33b016575e0b,
    0xf135e2a8960f74e2, 0x4c225dea370a687d, 0x46230e694915f13e, 0x11c0069f4d346280,
    0x50b4ad11e821c365, 0xa027d4e0e1cd84da, 0x29ff28d8da171496, 0xe5800698cb3ae5b5,
    0x637658693c47003f, 0x8cbcfd35e82d3301, 0xfbdf32a8511a215a, 0x077cc8c29c4070d1,
    0xa1d7456dd43b2098, 0x628b689b07200e95, 0x67a8fa7ccafb6fcc, 0x4bc8b925db11fc4e,
    0x795330566efd965c, 0x12e5367ba3ec4777, 0x6256066085a1c509, 0x9a956cbbb31fa973,
    0x91282d2c07d3c3ea, 0x55c1963ad365f063, 0x471ab241a976b335, 0x8099b9e1f6f6e869,
    0x321a2cfbb72874a4, 0xf35acbbfb66c85ca, 0x56b6b30b89e00255, 0x84b0356a433bf9a8,
    0x853d1f0e8d821215, 0x508c1b026dafdc95, 0x7345ae61eb7c80a2, 0x87ccc9784dd9d4bf,
    0x3a624359f6a8b2b5, 0x6da5463417ce143f, 0xc801eff982630994, 0xcb967722d7e71945,
    0x8e72c3b2db12a66f, 0xeff0aac9862e6863, 0xcbcfe6fa8917f50f, 0xf0388aed43035577,
    0x76c4ebd02adac11a, 0x88f1abd844d153fd, 0x093ca1652def39a7, 0xafbd5eafaa200412,
    0x3cb75a7d2f1410e1, 0x5bbcb96cfede2e86, 0xedb9f9068bf73fef, 0xf29ee305774f5d41,
    0xdf8594cb00c06448, 0xb22a75014d2fbb08, 0x96cf2f872c22d061, 0x50bcac8b9823c48c,
    0xced2c9104a8bc9a6, 0x1064930f71891b9d, 0x6a81ca651589b15e, 0xa256c27254a4eaa6,
    0xf79babacba12d714, 0xa980d201aecc693b, 0xcb631a23adca9452, 0xdbdb6ee4e7362dc1,
    0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee, 0xbd1547306f80494d,
    0x8b284e056253d057, 0xff97a42d7f8e6fd4, 0x90fee5a0a44647c4, 0x8c5bda0cd6192e76,
    0xad30a6f71b19059c, 0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
    0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f, 0x05e5635a21d9ae61,
    0x64befef28cc970f2, 0x613670957bc46611, 0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8,
    0x940c7922ae3a2614, 0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b]

def basisScales : Array UInt64 := #[
    0x0000000000000001, 0x5d57376e5f9a7d08, 0x5de204c693f45760, 0xee05d455856c58a6,
    0x42ce19e1636efc4a, 0x11b3831d0c9aed88, 0xaf271db45482960b, 0x55fcb900a94fe5a9,
    0xae0c95525252101b, 0x1a3bda5f75a4ee57, 0xb5c026ccd0422d15, 0xab6632fbb7446fb7,
    0xa5a36b0182356246, 0x4413a99cc68e2acc, 0xbb2a1a4d98c872d1, 0xa4bb84c71450f159,
    0xa334a26eaf7ac449]

def basisInverses : Array UInt64 := #[
    0x0000000000000001, 0x07580a2c50a25052, 0x5eac2bf32a6ea8e0, 0xa9d44ed1d10b7866,
    0xf7aefc57c539606c, 0xad765a18545d7390, 0xf437d2cbb76142e1, 0xaf48f66b9bfcc71a,
    0xb3180035ec2fd383, 0x1d05bb136560e9ec, 0x5019f423c99cc54d, 0x1795356c6a60f06d,
    0xe682b3658967e9a6, 0xbc786ed5ab1de09b, 0x5ef7fc2259193da5, 0x06db7582569c9f9d,
    0xef60539bf483b2d3]

def spongeFirst : Array UInt64 := Array.ofFn fun idx : Fin 128 =>
  spongeStates.getD (8 * (idx.val % 16) + idx.val / 16) 0

def spongeMiddle : Array UInt64 := Array.ofFn fun idx : Fin 64 =>
  spongeStates.getD (128 + 8 * (idx.val % 8) + idx.val / 8) 0

def spongeLast : Array UInt64 := Array.ofFn fun idx : Fin 32 =>
  spongeStates.getD (192 + 8 * (idx.val % 4) + idx.val / 4) 0

/-- Restore the binary lanes 33, 31 and 29 before splicing in the ten fixed sponge lanes. -/
def expandRows (raw : ByteArray) : ByteArray :=
  let word (j : Nat) := (List.range 4).foldl (fun v i => v + (raw.get! (j+i)).toNat * 256^i) 0
  let full (j : Nat) := (u128Bytes (Lvm6.Subfield32.encode (word j)).toUInt64 0).extract 0 8
  raw.extract 0 56 ++ full 56 ++ raw.extract 60 68 ++ full 68 ++
    raw.extract 72 80 ++ full 80 ++ raw.extract 84 raw.size

def recoverSponge (pos : Nat) (raw : ByteArray) : ByteArray :=
  let raw := expandRows raw
  let (_, weights) := (List.range 17).foldl (fun (value, weights) bit =>
    (fkMul value (value ^^^ basisScales.getD bit 0), weights.push (fkMul value (basisInverses.getD bit 0))))
    ((Lvm6.Subfield32.encode pos).toUInt64, #[])
  let scale := (List.range 10).foldl (fun product bit => fkMul product (1 ^^^ weights.getD bit 0)) 1
  let high := weights.extract 10 17
  let rev := high.map rev64
  let first := fkMul scale (novelFoldK high rev spongeFirst 7 64 0)
  -- Both remaining coefficient tables repeat across high bit 3.
  -- In the novel basis each repeated pair contributes (1 + w₃) times one copy.
  let shared := fkMul scale (1 ^^^ high.getD 3 0)
  let mid := high.extract 0 3 ++ high.extract 4 7
  let rmid := rev.extract 0 3 ++ rev.extract 4 7
  let middle := fkMul shared (novelFoldK mid rmid spongeMiddle 6 32 0)
  let last := fkMul (fkMul shared (1 ^^^ high.getD 0 0))
    (novelFoldK (mid.extract 1 6) (rmid.extract 1 6) spongeLast 5 16 0)
  let copies := fun word => u128Bytes word word ++ (u128Bytes word 0).extract 0 8
  let triple := copies first
  ByteArray.mk (Array.replicate 40 0) ++ raw.extract 0 112 ++ (u128Bytes last 0).extract 0 8 ++
    raw.extract 112 136 ++ copies middle ++ raw.extract 136 176 ++ triple ++
    raw.extract 176 216 ++ triple ++ raw.extract 216 248

end L2Recover

/-- Per-level omitted byte count and recovery closure, constructed once per opening batch. -/
structure RowRecovery where
  bytes : Nat
  fill : Nat → ByteArray → ByteArray

/-- Recover L0 lanes 41–45 as zeros (C41) and ten fixed sponge lanes from the position, and the final tail at L2. -/
def rowRecoveryOf (front _payload : ByteArray) (acc : List NV) (i : Nat) : RowRecovery :=
  if i = 0 then
    ⟨132, L2Recover.recoverSponge⟩
  else if i = 2 then
    let ctx := L2Recover.buildCtx front acc
    ⟨16, fun p raw => raw ++ L2Recover.recoverTail ctx p raw⟩
  else
    ⟨0, fun _ raw => raw⟩

/-! ## Compact driver -/

structure Driver where
  cursor : NS
  read : Reader
  openings : Array ByteArray

abbrev Decoded := Proof × Array ByteArray × List NV
abbrev StepC := Driver → (Driver → OProg (Option Decoded)) → OProg (Option Decoded)

def primsC (front : ByteArray) (levs : List Lev) : Prims StepC where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun w s k =>
    let old := s.cursor
    match readField front old.off w with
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
    match readField front old.off size with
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
    match old.caps[i]?, frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 64 ∨ path > 24 then .ret none
      else
        let tail := rowRecoveryOf front s.read.input old.acc i
        (openCompressed path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFront front co ht lv o.position o.current) then
              let output := encodeOpeningsFast f.2 opened
              if output.size ≠ f.2 ∨ output.size ≠ old.ps.length * record then .ret none
              else
                let os := (List.range old.ps.length).map fun idx => old.off + idx * record
                let updated := { old with
                  off := old.off + output.size
                  acc := .rows i old.ps wd oc lb os :: old.acc }
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

def finishC (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ frameSizes ∨ s.cursor.off ≠ XB.pzB ∨
      s.read.restZero = false ∨ tightBC s.read = false then .ret none
  else
    let raw := weaveFast front s.openings
    .ret (if F raw s.cursor.acc then some (raw, s.openings, s.cursor.acc) else none)

def verifyCompactWith (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes ∧ V.hdrLen sh ≤ frontBytes then
    let header := front.extract 0 (V.hdrLen sh)
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF sh.nStar vk c header &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0⟩, #[]⟩
          (primsC front sh.levs).walk sh.levs sh.sched initial (finishC front F)
    else .ret none
  else .ret none

/-- PHIV10: the gather plan of the deployed table, a closed term (built and checked once, at load). -/
def plan10 : GP := base6.P.prepare10

/-- PHIV11: the class-bucket plan of the deployed table, a closed term (built and checked once, at load). -/
def plan11 : BP := base6.P.prepare11

/-- The deployed Φ_Q evaluator on the plans is PHIV8's (`PT.eval11_wf`). -/
theorem eval11_plans : base6.P.eval11 plan10 plan11 = base6.P.eval8 :=
  funext fun pt => PT.eval11_wf _ _ _ (PT.prepare10_wf _) (PT.prepare11_wf _) pt

/-- Compact Shape-B runner (before `b = 1` wrapper). -/
def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if flagB = true then
    if π.size ∈ sizesBC then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) (FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Shape-B verifier** (`expandFront` fixes header word `b = 1` unconditionally). -/
def VSBcompact : Lvm.T.SProg := VSBcompactRaw

/-! ## 1. Guard-off rejection -/

theorem VSBcompact_off (h : ¬ V.guard6 = true) : VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : flagB = false := by
    unfold flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold VSBcompact VSBcompactRaw W.VSoff
  simp [hfl]

/-! ## 2. Query count bound (`≤ qVlvm`) -/

def qItemC (levs : List Lev) : Item → Nat
  | .E _ | .K _ | .cap _ => 0
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1 + (levs.getD i default).cnts.tail.length
  | .«open» _ => 1600

def qSchedC (levs : List Lev) (s : List Item) : Nat :=
  (s.map (qItemC levs)).sum

theorem qSchedC_P17B : 2 + qSchedC (levsB P17B) (sched6B P17B) ≤ qVlvm := by
  decide +kernel

private theorem queries_rep_le (H : ByteArray → Digest) (P : Prims StepC)
    (hseq : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskip : P.skip = fun s k => k s)
    (f : StepC) (c : Nat) (hf : ∀ s k B, (∀ s', ((k s').queries H).length ≤ B) → ((f s k).queries H).length ≤ c + B) :
    ∀ m s k B, (∀ s', ((k s').queries H).length ≤ B) → ((P.rep f m s k).queries H).length ≤ m * c + B
  | 0, s, k, B, hk => by
    simp only [Prims.rep, hskip, Nat.zero_mul, Nat.zero_add]; exact hk s
  | m + 1, s, k, B, hk => by
    simp only [Prims.rep, hseq]
    have h1 := hf s (fun s' => P.rep f m s' k) (m * c + B) (fun s' => queries_rep_le H P hseq hskip f c hf m s' k B hk)
    have h2 : c + (m * c + B) = (m + 1) * c + B := by ring
    omega

private theorem queries_draw_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [primsC]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [if_pos hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [if_neg hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (w : Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [primsC, Nat.zero_add]
  cases readField front s.cursor.off w with
  | none => simp [OProg.queries]
  | some bs => exact hk _

private theorem queries_posRest_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsC front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, primsC, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_le H front levs tt (addPs ht c) s
      (fun s' => (primsC front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_le H front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_itemC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (item : Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).item levs item s k).queries H).length ≤ qItemC levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, primsC, qItemC, Nat.zero_add]
    cases readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemC] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, primsC, qItemC] using
      queries_rd_le H front levs 8 s (fun s' => (primsC front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemC]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (primsC front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (primsC front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, primsC, qItemC]
    cases hc : s.cursor.caps[i]? with
    | none => simp [OProg.queries]
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => simp [OProg.queries]
      | some f =>
        dsimp only
        split
        · simp [OProg.queries]
        · rename_i hok
          have hps : s.cursor.ps.length ≤ 64 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 24 := by omega
          rw [OProg.queries_bind]
          let tail := rowRecoveryOf front s.read.input s.cursor.acc i
          have hq := openCompressed_queries_le H (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
            0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1600 := by nlinarith
          have hq1600 : (OProg.queries H (openCompressed (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1600 := hq.trans hmul
          apply Nat.add_le_add hq1600
          cases evalOracle H (openCompressed (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
              0 tail.bytes tail.fill s.cursor.ps s.read) with
          | none => simp [OProg.queries]
          | some pair =>
            dsimp only
            split
            · split
              · simp [OProg.queries]
              · exact hk _
            · simp [OProg.queries]

theorem queries_walkC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) :
    ∀ (sched : List Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsC front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, primsC, qSchedC, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedC, List.map_cons, List.sum_cons]
    have h1 := queries_itemC_le H front levs it s
      (fun s' => (primsC front levs).walk levs rest s' k) (qSchedC levs rest + B)
      (fun s' => queries_walkC_le H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedC, Nat.add_assoc])

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold VSBcompact VSBcompactRaw
  generalize (FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## 3. Replay theorem (`VSBcompact_replays`) -/

/-- `raw` agrees with `front` on all 4 non-opening segments. -/
def FrontMatches (front raw : ByteArray) : Prop :=
  front.size = frontBytes ∧ raw.size = XB.pzB ∧
    ∀ r ∈ regions, raw.extract r.1 r.2.1 = front.extract r.2.2 (r.2.2 + (r.2.1 - r.1))

/-- `raw` agrees with `ops` on all 3 opening frames. -/
def FramesMatch (ops : Array ByteArray) (raw : ByteArray) : Prop :=
  ops.toList.map ByteArray.size = frameSizes ∧
    ∀ i < 3, ∀ f, frames[i]? = some f → raw.extract f.1 (f.1 + f.2) = ops[i]!

/-! ### ByteArray `extract` helpers -/

theorem digestBytes_size' (d : Digest) : (Lvm.digestBytes d).size = 32 := d.size_toArray

theorem ByteArray.extract_extract (b : ByteArray) (a c d e : Nat) (h : c + e ≤ d - a) (h2 : d ≤ b.size) :
    (b.extract a d).extract c (c + e) = b.extract (a + c) (a + c + e) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hm : min (c + e - c) (d - a - c) = e := by omega
  rw [hm, List.drop_drop]
  have ha : a + c + e - (a + c) = e := by omega
  rw [ha]

theorem ByteArray.extract_append_left_exact (a b : ByteArray) (s e : Nat) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.toList_extract, Array.toList_append,
    List.extract_eq_take_drop]
  have hal : a.data.toList.length = a.size := Array.length_toList
  rcases le_or_gt s a.data.toList.length with hle | hgt
  · rw [List.drop_append_of_le_length hle, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have hze : e - s = 0 := by omega
    rw [hze, List.take_zero, List.take_zero]

theorem ByteArray.extract_append_right_exact (a b : ByteArray) (s e : Nat) (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.toList_extract, Array.toList_append,
    List.extract_eq_take_drop]
  have hal : a.data.toList.length = a.size := Array.length_toList
  rw [List.drop_append]
  have hnil : a.data.toList.drop s = [] := List.drop_eq_nil_of_le (by omega)
  rw [hnil, List.nil_append, hal]
  have hd : e - s = (e - a.size) - (s - a.size) := by omega
  rw [hd]

theorem ByteArray.extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext'
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem ByteArray.append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'
  simp [ByteArray.data_append, Array.toList_append, List.append_assoc]

theorem ByteArray.extract_mid (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  rw [ByteArray.extract_append_left_exact (pre ++ mid) suf _ _ (by simp [ByteArray.size_append])]
  rw [ByteArray.extract_append_right_exact pre mid _ _ (le_refl _)]
  simp [ByteArray.extract_self]

theorem ByteArray.extract_prefix (pre suf : ByteArray) :
    (pre ++ suf).extract 0 pre.size = pre := by
  rw [ByteArray.extract_append_left_exact pre suf 0 pre.size (le_refl _), ByteArray.extract_self]

theorem ByteArray.extract_suffix (pre suf : ByteArray) :
    (pre ++ suf).extract pre.size (pre.size + suf.size) = suf := by
  rw [ByteArray.extract_append_right_exact pre suf _ _ (le_refl _)]
  simp [ByteArray.extract_self]

theorem weave_matches (front : ByteArray) (ops : Array ByteArray)
    (hf : front.size = frontBytes) (ho : ops.toList.map ByteArray.size = frameSizes) :
    FrontMatches front (weave front ops) ∧ FramesMatch ops (weave front ops) := by
  have hlen : ops.size = 3 := by
    have := congrArg List.length ho
    simpa [frameSizes] using this
  have hsz : ∀ i (hi : i < 3), (ops.getD i ByteArray.empty).size = frameSizes.getD i 0 := fun i hi => by
    have hi' := congrArg (fun l => l[i]?) ho
    have he : ops[i]? = some (ops.getD i ByteArray.empty) := by
      simp [Array.getD, hi, hlen]
    rw [List.getElem?_map, Array.getElem?_toList, he] at hi'
    have hf' : frameSizes[i]? = some (frameSizes.getD i 0) := by
      interval_cases i <;> rfl
    rw [hf'] at hi'
    simpa using hi'
  set f0 := front.extract 0 11224
  set f1 := front.extract 11224 11656
  set f2 := front.extract 11656 16200
  set f3 := front.extract 16200 16520
  set o0 := ops.getD 0 ByteArray.empty
  set o1 := ops.getD 1 ByteArray.empty
  set o2 := ops.getD 2 ByteArray.empty
  have sf0 : f0.size = 11224 := by simp [f0, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf1 : f1.size = 432 := by simp [f1, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf2 : f2.size = 4544 := by simp [f2, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf3 : f3.size = 320 := by simp [f3, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have so0 : o0.size = 38640 := hsz 0 (by decide)
  have so1 : o1.size = 23040 := hsz 1 (by decide)
  have so2 : o2.size = 20128 := hsz 2 (by decide)
  have hw : weave front ops = f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 := rfl
  have hwsz : (weave front ops).size = XB.pzB := by
    rw [hw]
    simp only [ByteArray.size_append, sf0, sf1, sf2, sf3, so0, so1, so2]
    rfl
  have hget : ∀ i < 3, ops[i]! = ops.getD i ByteArray.empty := fun i hi => by
    have hi' : i < ops.size := by omega
    simp [getElem!_pos ops i hi', Array.getD, hi']
  refine ⟨⟨hf, hwsz, fun r hr => ?_⟩, ⟨ho, fun i hi f hf' => ?_⟩⟩
  · simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have ha : weave front ops = f0 ++ (o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      conv_lhs => rw [ha, show (11224 : Nat) = f0.size from sf0.symm, ByteArray.extract_prefix]
      rfl
    · have ha : weave front ops = (f0 ++ o0) ++ f1 ++ (o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0).size = 49864 := by simp only [ByteArray.size_append, sf0, so0]
      have hm : (f0 ++ o0).size + f1.size = 50296 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1) ++ f2 ++ (o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1 ++ o1).size = 73336 := by simp only [ByteArray.size_append, sf0, so0, sf1, so1]
      have hm : (f0 ++ o0 ++ f1 ++ o1).size + f2.size = 77880 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size = 98008 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2, so2]
      have hm : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size + f3.size = 98328 := by omega
      conv_lhs => rw [hw, ← hp, ← hm, ByteArray.extract_suffix]
      rfl
  · rw [hget i hi]
    interval_cases i
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = f0 ++ o0 ++ (f1 ++ o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      rw [ha, show (11224 : Nat) = f0.size from sf0.symm, show (38640 : Nat) = o0.size from so0.symm,
          ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1) ++ o1 ++ (f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1).size = 50296 := by simp only [ByteArray.size_append, sf0, so0, sf1]
      rw [ha, ← hp, show (23040 : Nat) = o1.size from so1.symm, ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1 ++ f2) ++ o2 ++ f3 := hw
      have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2).size = 77880 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2]
      rw [ha, ← hp, show (20128 : Nat) = o2.size from so2.symm, ByteArray.extract_mid]

theorem readField_eq_raw {front raw : ByteArray} (hM : FrontMatches front raw) {off size : Nat} {bs : ByteArray}
    (hr : readField front off size = some bs) :
    off + size ≤ raw.size ∧ raw.extract off (off + size) = bs := by
  unfold readField at hr
  cases hfind : regions.find? (fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop)) with
  | none => rw [hfind] at hr; cases hr
  | some reg =>
    obtain ⟨start, stop, dest⟩ := reg
    rw [hfind] at hr
    dsimp only at hr
    split at hr
    · rename_i hpos
      cases hr
      have hmem : (start, stop, dest) ∈ regions := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have hstop : stop ≤ XB.pzB := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;> cases h <;> decide
      have heq := hM.2.2 (start, stop, dest) hmem
      have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
        have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
        simpa [Nat.add_sub_of_le hpred.1] using this
      have hdest : dest + (stop - start) ≤ frontBytes := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;> cases h <;> decide
      have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
          front.extract (dest + (off - start)) (dest + (off - start) + size) := by
        have := ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
          (by omega) (by rw [hM.1]; exact hdest)
        simpa [Nat.add_assoc] using this
      exact ⟨by rw [hM.2.1]; omega, by rw [← hex1, heq, hex2]⟩
    · cases hr

theorem digestAt_eq_of_extract {b : ByteArray} {off : Nat} {d : Digest}
    (hsz : off + 32 ≤ b.size) (heq : b.extract off (off + 32) = Lvm.digestBytes d) :
    Lvm.digestAt b off = d := by
  apply Vector.ext
  intro i hi
  have h1 : (b.extract off (off + 32)).data.toList[i]! = (Lvm.digestBytes d).data.toList[i]! := by
    rw [heq]
  have h2 : (b.extract off (off + 32)).data.toList[i]! = b.get! (off + i) := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!]
    rw [getElem!_pos _ i (by simp; omega), List.getElem_take, List.getElem_drop,
        getElem!_pos b.data (off + i) (by rw [ByteArray.size] at hsz; omega)]
    rfl
  have h3 : (Lvm.digestBytes d).data.toList[i]! = d[i] := by
    show d.toArray.toList[i]! = d[i]
    rw [getElem!_pos d.toArray.toList i (by simp [d.size_toArray]; omega)]
    rfl
  rw [Lvm.digestAt, Vector.getElem_ofFn, ← h2, h1, h3]

theorem capHit_of_capHitFront {front raw : ByteArray} (hM : FrontMatches front raw)
    {co ht lv p : Nat} {top : Digest} (hc : capHitFront front co ht lv p top = true) :
    Lvm6.V.capHit raw co ht lv p top = true := by
  unfold capHitFront at hc
  dsimp only at hc
  split at hc
  · rename_i hlt
    cases hr : readField front (co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))) 32 with
    | none => simp [hr] at hc
    | some bs =>
      rw [hr] at hc
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hsz, hex⟩ := readField_eq_raw hM hr
      rw [hc] at hex
      have hd := digestAt_eq_of_extract hsz hex
      unfold Lvm6.V.capHit
      simp [hlt, hd]
  · cases hc

/-! ### `encodeOpening` / `encodeOpenings` extraction helpers -/

theorem foldl_append_size (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).size = acc.size + 32 * ds.length := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, digestBytes_size', List.length_cons]
    omega

theorem foldl_append_prefix (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract 0 acc.size = acc := by
  induction ds generalizing acc with
  | nil => exact ByteArray.extract_self acc
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have h1 := ih (acc ++ Lvm.digestBytes d)
    have hsz : acc.size ≤ (acc ++ Lvm.digestBytes d).size := by simp [ByteArray.size_append]
    have h2 : ((ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract 0 acc.size =
        (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 acc.size := by
      have := ByteArray.extract_extract (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d))
        0 0 (acc ++ Lvm.digestBytes d).size acc.size (by omega)
        (by rw [foldl_append_size]; omega)
      simpa using this
    rw [← h2, h1, ByteArray.extract_append_left_exact _ _ _ _ (le_refl _), ByteArray.extract_self]

theorem foldl_append_at (acc : ByteArray) (ds : List Digest) :
    ∀ j < ds.length,
      (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract (acc.size + 32 * j) (acc.size + 32 * j + 32) =
        Lvm.digestBytes (ds.getD j Lvm.zeroDigest) := by
  induction ds generalizing acc with
  | nil => intro j hj; cases hj
  | cons d ds ih =>
    intro j hj
    simp only [List.foldl_cons]
    cases j with
    | zero =>
      have h1 := foldl_append_prefix (acc ++ Lvm.digestBytes d) ds
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      have h2 : ((ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract acc.size (acc.size + 32) =
          (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract acc.size (acc.size + 32) := by
        have := ByteArray.extract_extract (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d))
          0 acc.size (acc ++ Lvm.digestBytes d).size 32 (by omega) (by rw [foldl_append_size]; omega)
        simpa using this
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [← h2, h1, ByteArray.extract_append_right_exact _ _ _ _ (le_refl _),
          Nat.sub_self, Nat.add_sub_cancel_left, ← digestBytes_size' d, ByteArray.extract_self]
      rfl
    | succ j =>
      have h1 := ih (acc ++ Lvm.digestBytes d) j (Nat.lt_of_succ_lt_succ hj)
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      rw [hsz] at h1
      have ha : acc.size + 32 + 32 * j = acc.size + 32 * (j + 1) := by omega
      rw [ha] at h1
      simpa using h1

theorem encodeOpening_size (p : Prefix) :
    (encodeOpening p).size = p.row.size + 32 * p.siblingsRev.length := by
  unfold encodeOpening
  rw [foldl_append_size, List.length_reverse]

theorem ByteArray.append_empty_left (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem ByteArray.append_empty_right (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem foldl_openings_append (acc : ByteArray) (ps : List Prefix) :
    ps.foldl (fun a q => a ++ encodeOpening q) acc =
      acc ++ encodeOpenings ps := by
  unfold encodeOpenings
  induction ps generalizing acc with
  | nil => exact (ByteArray.append_empty_right acc).symm
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ encodeOpening p), ih (ByteArray.empty ++ encodeOpening p),
        ByteArray.append_empty_left, ByteArray.append_assoc']

theorem openNT_of_prefixes (L : Log) (front raw : ByteArray) (hM : FrontMatches front raw)
    (co ht lv lb : Nat) :
    ∀ (ps : List Prefix) (off : Nat) (k : Nat → List Nat → OProg Bool),
      (∀ o ∈ ps, PrefixOk L lb (ht - lv) o ∧ o.position < 2 ^ ht ∧ capHitFront front co ht lv o.position o.current = true) →
      off + (encodeOpenings ps).size ≤ raw.size →
      raw.extract off (off + (encodeOpenings ps).size) = encodeOpenings ps →
      (openNT raw co ht lv lb (ps.map Prefix.position) off k).runLog L =
        (k (off + ps.length * (lb + 32 * (ht - lv)))
          ((List.range ps.length).map fun idx => off + idx * (lb + 32 * (ht - lv)))).runLog L
  | [], off, k, _, _, _ => by
    simp [openNT]
  | o :: os, off, k, hall, hsz, hex => by
    have ho := hall o (by simp)
    obtain ⟨⟨hrsz, hslen, e₀, he₀, hcl⟩, hlt, hcap⟩ := ho
    have hrec : (encodeOpening o).size = lb + 32 * (ht - lv) := by
      rw [encodeOpening_size, hrsz, hslen]
    have hcons : encodeOpenings (o :: os) = encodeOpening o ++ encodeOpenings os := by
      unfold encodeOpenings
      simp only [List.foldl_cons]
      rw [ByteArray.append_empty_left, foldl_openings_append]
      rfl
    rw [hcons, ByteArray.size_append, hrec] at hsz hex
    have hexO : raw.extract off (off + (lb + 32 * (ht - lv))) = encodeOpening o := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size))
        (lb + 32 * (ht - lv)) (by omega) hsz
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hex, ByteArray.extract_append_left_exact _ _ _ _ (by omega), ← hrec, ByteArray.extract_self]
    have hexRest : raw.extract (off + (lb + 32 * (ht - lv)))
        (off + (lb + 32 * (ht - lv)) + (encodeOpenings os).size) = encodeOpenings os := by
      have h1 := ByteArray.extract_extract raw off (lb + 32 * (ht - lv))
        (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size)) (encodeOpenings os).size (by omega) hsz
      rw [← h1, hex, ByteArray.extract_append_right_exact _ _ _ _ (by omega)]
      have h2 : lb + 32 * (ht - lv) + (encodeOpenings os).size - (encodeOpening o).size = (encodeOpenings os).size := by omega
      have h3 : lb + 32 * (ht - lv) - (encodeOpening o).size = 0 := by omega
      rw [h2, h3, ByteArray.extract_self]
    have hexRow : raw.extract off (off + lb) = o.row := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv))) lb (by omega) (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hexO, encodeOpening, ← hrsz, foldl_append_prefix]
    have hexSib : ∀ j < ht - lv,
        raw.extract (off + lb + 32 * j) (off + lb + 32 * j + 32) =
          Lvm.digestBytes (o.siblingsRev.reverse.getD j Lvm.zeroDigest) := by
      intro j hj
      have h1 := ByteArray.extract_extract raw off (lb + 32 * j) (off + (lb + 32 * (ht - lv))) 32
        (by omega) (by omega)
      have ha : off + (lb + 32 * j) = off + lb + 32 * j := by omega
      rw [ha] at h1
      rw [← h1, hexO, encodeOpening]
      have h2 := foldl_append_at o.row o.siblingsRev.reverse j (by rw [List.length_reverse]; omega)
      simpa [hrsz, Nat.add_assoc] using h2
    simp only [List.map_cons, openNT]
    rw [if_neg (by omega), hexRow]
    simp only [OProg.runLog, he₀, Option.bind_some]
    have hmod : o.position % 2 ^ ht = o.position := Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hclRun := climbNT_of_ClimbLog L raw (ht - lv) 0 o.position e₀.2 o.current o.siblingsRev.reverse (off + lb)
      (fun top off' => if Lvm6.V.capHit raw co ht lv o.position top then
        openNT raw co ht lv lb (os.map Prefix.position) off' fun off'' oss => k off'' (off :: oss)
        else .ret false)
      hcl (by omega) hexSib
    simp only [Nat.pow_zero, Nat.div_one] at hclRun
    rw [hclRun, if_pos (capHit_of_capHitFront hM hcap)]
    have hoff : off + lb + 32 * (ht - lv) = off + (lb + 32 * (ht - lv)) := by omega
    rw [hoff]
    have ih := openNT_of_prefixes L front raw hM co ht lv lb os (off + (lb + 32 * (ht - lv)))
      (fun off'' oss => k off'' (off :: oss)) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (by omega) hexRest
    rw [ih]
    have hlen : off + (lb + 32 * (ht - lv)) + os.length * (lb + 32 * (ht - lv)) =
        off + (os.length + 1) * (lb + 32 * (ht - lv)) := by ring
    have hrange : off :: ((List.range os.length).map fun idx => off + (lb + 32 * (ht - lv)) + idx * (lb + 32 * (ht - lv))) =
        (List.range (os.length + 1)).map fun idx => off + idx * (lb + 32 * (ht - lv)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    rw [hlen, hrange]; rfl

/-! ### Step-by-step walk replay from `primsC` to `PN` -/

/-- `ops` is a prefix of `opsAll`. -/
def IsPrefixArr (ops opsAll : Array ByteArray) : Prop :=
  ops.size ≤ opsAll.size ∧ ∀ i < ops.size, ops[i]! = opsAll[i]!

theorem IsPrefixArr.push_eq {ops opsAll : Array ByteArray} {x : ByteArray}
    (hp : IsPrefixArr (ops.push x) opsAll) :
    IsPrefixArr ops opsAll ∧ ops.size < opsAll.size ∧ opsAll[ops.size]! = x := by
  have hlt : ops.size < opsAll.size := by
    have := hp.1; simp [Array.size_push] at this; omega
  have heq : opsAll[ops.size]! = x := by
    have h1 := hp.2 ops.size (by simp [Array.size_push])
    have h2 : (ops.push x)[ops.size]! = x := by
      rw [getElem!_pos (ops.push x) ops.size (by simp [Array.size_push]), Array.getElem_push_eq]
    rw [h2] at h1; exact h1.symm
  refine ⟨⟨by omega, fun i hi => ?_⟩, hlt, heq⟩
  have h1 := hp.2 i (by simp [Array.size_push]; omega)
  have h2 : (ops.push x)[i]! = ops[i]! := by
    rw [getElem!_pos (ops.push x) i (by simp [Array.size_push]; omega),
        getElem!_pos ops i hi, Array.getElem_push_lt hi]
  rw [← h2]; exact h1

/-- Continuation invariant: whenever the compact continuation accepts some `(raw, opsAll, acc)`,
it satisfies `FrontMatches`, `FramesMatch`, `IsPrefixArr`, and the unpacked continuation accepts on `raw`. -/
def ContSim (L : Log) (front : ByteArray) (kc : Driver → OProg (Option Decoded))
    (kn : ByteArray → NS → OProg Bool) : Prop :=
  ∀ s raw opsAll acc,
    (kc s).runLog L = some (some (raw, opsAll, acc)) →
    FrontMatches front raw ∧ FramesMatch opsAll raw ∧ IsPrefixArr s.openings opsAll ∧
      (kn raw s.cursor).runLog L = some true

private theorem sim_rep (L : Log) (front : ByteArray) (P : Prims StepC) (Q : ByteArray → Prims NStep)
    (hseqP : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskipP : P.skip = fun s k => k s)
    (hseqQ : ∀ raw, (Q raw).seq = fun a b ns k => a ns fun ns' => b ns' k)
    (hskipQ : ∀ raw, (Q raw).skip = fun ns k => k ns)
    (fc : StepC) (fn : ByteArray → NStep)
    (hstep : ∀ kc kn, ContSim L front kc kn → ContSim L front (fun s => fc s kc) (fun raw ns => fn raw ns (kn raw))) :
    ∀ m kc kn, ContSim L front kc kn →
      ContSim L front (fun s => P.rep fc m s kc) (fun raw ns => (Q raw).rep (fn raw) m ns (kn raw))
  | 0, kc, kn, h => by simpa [Prims.rep, hskipP, hskipQ] using h
  | m + 1, kc, kn, h => by
    simp only [Prims.rep, hseqP, hseqQ]
    exact hstep _ _ (sim_rep L front P Q hseqP hskipP hseqQ hskipQ fc fn hstep m kc kn h)

private theorem sim_rd (L : Log) (front : ByteArray) (levs : List Lev) (w : Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).rd w s kc)
      (fun raw ns => (PNT raw levs).rd w ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsC] at hrun
  cases hr : readField front s.cursor.off w with
  | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
  | some bs =>
    rw [hr] at hrun
    obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
    obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
    refine ⟨hFM, hFr, hPref, ?_⟩
    simp only [PNT, PN]
    rw [if_neg (by omega), hex]
    exact hkn

private theorem sim_draw (L : Log) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).draw chk upd s kc)
      (fun raw ns => (PNT raw levs).draw chk upd ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsC] at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog, Option.bind_eq_some_iff] at hrun
    obtain ⟨e, he, hrest⟩ := hrun
    split at hrest
    · rename_i hchk
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrest
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [PNT, PN, if_pos hcap, OProg.runLog, he, Option.bind_some]
      rw [if_pos hchk]
      exact hkn
    · simp [OProg.runLog] at hrest
  · simp [OProg.runLog] at hrun

private theorem sim_posRest (L : Log) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ cs kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsC front levs).posRest ht cs s kc)
        (fun raw ns => (PNT raw levs).posRest ht cs ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.posRest, primsC, PNT, PN] using h
  | c :: cs, kc, kn, h => by
    simp only [Prims.posRest, primsC, PNT, PN]
    exact sim_draw L front levs tt (addPs ht c) _ _ (sim_posRest L front levs ht cs kc kn h)

private theorem sim_item (L : Log) (front : ByteArray) (levs : List Lev) (it : Item)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).item levs it s kc)
      (fun raw ns => (PNT raw levs).item levs it ns (kn raw)) := by
  cases it with
  | E n =>
    exact sim_rep L front (primsC front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).rd 16) (fun raw => (PNT raw levs).rd 16)
      (sim_rd L front levs 16) n kc kn hk
  | K n =>
    exact sim_rep L front (primsC front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).rd 8) (fun raw => (PNT raw levs).rd 8)
      (sim_rd L front levs 8) n kc kn hk
  | cap i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsC] at hrun
    cases hr : readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
    | some bs =>
      rw [hr] at hrun
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
      obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [Prims.item, PNT, PN]
      rw [if_neg (by omega), hex]
      exact hkn
  | B => exact sim_draw L front levs tt keepPs kc kn hk
  | G g => exact sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) keepPs kc kn hk)
  | D n =>
    exact sim_rep L front (primsC front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).draw tt keepPs) (fun raw => (PNT raw levs).draw tt keepPs)
      (sim_draw L front levs tt keepPs) n kc kn hk
  | pos i g =>
    simp only [Prims.item, primsC, PNT, PN]
    intro s raw opsAll acc hrun
    exact (sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) _ _ _ (sim_posRest L front levs _ _ kc kn hk)))
      { s with cursor := { s.cursor with ps := [] } } raw opsAll acc hrun
  | «open» i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsC] at hrun
    cases hc : s.cursor.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => rw [hc, hf] at hrun; simp [OProg.runLog] at hrun
      | some f =>
        rw [hc, hf] at hrun
        dsimp only at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hcond
          have hiEq : s.openings.size = i := by omega
          have hoffEq : s.cursor.off = f.1 := by omega
          rw [OProg.runLog_bind] at hrun
          obtain ⟨res, hopen, hcont⟩ := Option.bind_eq_some_iff.mp hrun
          cases res with
          | none => simp [OProg.runLog] at hcont
          | some pair =>
            obtain ⟨opened, next⟩ := pair
            dsimp only at hcont
            split at hcont
            · rename_i hallB
              rw [encodeOpeningsFast_eq] at hcont
              split at hcont
              · simp [OProg.runLog] at hcont
              · rename_i hszCond
                have hOutF : (encodeOpenings opened).size = f.2 := by omega
                have hOutRec : (encodeOpenings opened).size =
                    s.cursor.ps.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)) := by omega
                obtain ⟨hFM, hFr, hPrefPush, hkn⟩ := hk _ raw opsAll acc hcont
                obtain ⟨hPref, hltAll, hOpsEq⟩ := IsPrefixArr.push_eq hPrefPush
                obtain ⟨hposEq, hOk⟩ := openCompressed_runLog_ok L (ht - capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) 0
                  (rowRecoveryOf front s.read.input s.cursor.acc i).bytes (rowRecoveryOf front s.read.input s.cursor.acc i).fill
                  s.cursor.ps s.read opened next hopen
                have hlt3 : i < 3 := by
                  have : opsAll.size = 3 := by
                    have := congrArg List.length hFr.1
                    simpa [frameSizes] using this
                  omega
                have hFrameRaw : raw.extract f.1 (f.1 + f.2) = encodeOpenings opened := by
                  rw [hFr.2 i hlt3 f hf, ← hiEq, hOpsEq]
                have hfBound : f.1 + f.2 ≤ raw.size := by
                  rw [hFM.2.1]
                  have : i < 3 := hlt3
                  interval_cases i <;> simp [frames] at hf <;> subst hf <;> decide
                have hall : ∀ o ∈ opened,
                    PrefixOk L (8 * min (occL levs ht wd) wd) (ht - capOfL levs ht wd) o ∧
                    o.position < 2 ^ ht ∧
                    capHitFront front co ht (capOfL levs ht wd) o.position o.current = true := by
                  intro o ho
                  have h1 := List.all_eq_true.mp hallB o ho
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  exact ⟨hOk o ho, h1.1.2, h1.2⟩
                refine ⟨hFM, hFr, hPref, ?_⟩
                simp only [Prims.item, PNT, hc]
                have hopenRun := openNT_of_prefixes L front raw hFM co ht (capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) opened f.1
                  (fun off' os => kn raw { s.cursor with
                    off := off'
                    acc := .rows i s.cursor.ps wd (occL levs ht wd) (8 * min (occL levs ht wd) wd) os :: s.cursor.acc })
                  hall (by rw [hOutF]; exact hfBound) (by rw [hOutF]; exact hFrameRaw)
                rw [hposEq, ← hoffEq] at hopenRun
                rw [hopenRun]
                have hlenEq : opened.length = s.cursor.ps.length := by
                  have := congrArg List.length hposEq; simpa using this
                rw [hlenEq, ← hOutRec]
                exact hkn
            · simp [OProg.runLog] at hcont

theorem sim_walk (L : Log) (front : ByteArray) (levs : List Lev) :
    ∀ sched kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsC front levs).walk levs sched s kc)
        (fun raw ns => (PNT raw levs).walk levs sched ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.walk, primsC, PNT, PN] using h
  | it :: rest, kc, kn, h => by
    simp only [Prims.walk, primsC, PNT, PN]
    exact sim_item L front levs it _ _ (sim_walk L front levs rest kc kn h)

/-- Helper: replay `verifyCompactWith` for an abstract decision function `F` (avoids unfolding `FBcB`). -/
theorem verifyCompactWith_replays (L : Log) (F : ByteArray → List NV → Bool) (vk c : Digest) (front payload : Proof)
    (dec : Decoded)
    (hfrontB1 : front.extract 8 16 = putLE64 1)
    (hver : (verifyCompactWith (toVB P17B) F vk c front payload).runLog L =
      some (some dec)) :
    let raw := dec.1
    isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
      FrontMatches front raw ∧
      (Lvm.u64At raw 8 == 1) = true ∧
      (VS6MT Cert.magicB (toVB P17B) F vk c raw).runLog L = some true := by
  obtain ⟨raw, opsAll, acc⟩ := dec
  unfold verifyCompactWith at hver
  split at hver
  · rename_i hfront
    dsimp only at hver
    split at hver
    · rename_i hhdr
      simp only [OProg.runLog, Option.bind_eq_some_iff] at hver
      obtain ⟨e₀, he₀, e₁, he₁, hwalk⟩ := hver
      have hfin : ContSim L front (finishC front F)
          (fun raw' ns => .ret (F raw' ns.acc && decide (raw'.size ≤ ns.off))) := by
        intro s raw' ops' acc' hrun
        unfold finishC at hrun
        rw [weaveFast_eq] at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hokF
          dsimp only at hrun
          simp only [OProg.runLog, Option.some.injEq] at hrun
          split at hrun
          · rename_i hFB
            have hEq : (weave front s.openings, s.openings, s.cursor.acc) = (raw', ops', acc') :=
              Option.some.inj hrun
            have hrw : raw' = weave front s.openings := (congrArg Prod.fst hEq).symm
            have hops : ops' = s.openings := (congrArg (fun x => x.2.1) hEq).symm
            have haccEq : acc' = s.cursor.acc := (congrArg (fun x => x.2.2) hEq).symm
            subst hops
            have hsizes : s.openings.toList.map ByteArray.size = frameSizes := by
              by_contra hne; exact hokF (Or.inl hne)
            have hoff : s.cursor.off = XB.pzB := by
              by_contra hne; exact hokF (Or.inr (Or.inl hne))
            obtain ⟨hFM, hFr⟩ := weave_matches front s.openings hfront.1 hsizes
            rw [hrw]
            refine ⟨hFM, hFr, ⟨le_refl _, fun _ _ => rfl⟩, ?_⟩
            simp [OProg.runLog, hFB, hFM.2.1, hoff]
          · cases hrun
      obtain ⟨hFM, -, -, hdrive⟩ := sim_walk L front (toVB P17B).levs (toVB P17B).sched _ _ hfin
        _ raw opsAll acc hwalk
      have hreg0 : raw.extract 0 11224 = front.extract 0 11224 :=
        hFM.2.2 (0, 11224, 0) (by simp [regions])
      have hhl : V.hdrLen (toVB P17B) = 824 := rfl
      have hhdrRaw : raw.extract 0 (V.hdrLen (toVB P17B)) = front.extract 0 (V.hdrLen (toVB P17B)) := by
        have h1 := ByteArray.extract_extract raw 0 0 11224 824 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 0 11224 824 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.add_zero, Nat.zero_add] at h1 h2
        rw [hhl, ← h1, hreg0, h2]
      have hrawB1 : raw.extract 8 16 = putLE64 1 := by
        have h1 := ByteArray.extract_extract raw 0 8 11224 8 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 8 11224 8 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.zero_add] at h1 h2
        rw [← h1, hreg0, h2, hfrontB1]
      have hbyteB1 : ∀ k < 8, raw.get! (8 + k) = (putLE64 1).get! k := fun k hk => by
        have h1 : (raw.extract 8 16).data.toList[k]! = (putLE64 1).data.toList[k]! := by rw [hrawB1]
        simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!] at h1 ⊢
        have hrSz : raw.data.size = 98328 := hFM.2.1
        rw [getElem!_pos _ k (by simp [hrSz]; omega), List.getElem_take, List.getElem_drop,
            getElem!_pos (putLE64 1).data.toList k (by simp [putLE64]; omega)] at h1
        rw [getElem!_pos raw.data (8 + k) (by omega), getElem!_pos (putLE64 1).data k (by simp [putLE64]; omega)]
        simpa using h1
      have hb1Raw : (Lvm.u64At raw 8 == 1) = true := by
        unfold Lvm.u64At
        dsimp only
        rw [hbyteB1 0 (by decide), hbyteB1 1 (by decide), hbyteB1 2 (by decide), hbyteB1 3 (by decide),
            hbyteB1 4 (by decide), hbyteB1 5 (by decide), hbyteB1 6 (by decide), hbyteB1 7 (by decide)]
        decide
      have h7raw : raw.data.getD 7 0 = 0x03 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h7 := List.all_eq_true.mp hokRaw.1.1.1.1.1 7 (by decide)
        simp only [beq_iff_eq] at h7
        have hg := V.get7_extract raw 824 (by decide) (by rw [hFM.2.1]; decide)
        rw [hg] at h7
        simpa [Cert.magicB] using h7
      have h0raw : raw.data.getD 0 0 = 0x53 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h0 := List.all_eq_true.mp hokRaw.1.1.1.1.1 0 (by decide)
        simp only [beq_iff_eq] at h0
        have hg0 : (raw.extract 0 824).get! 0 = raw.data.getD 0 0 := by
          have hszR : raw.data.size = 98328 := hFM.2.1
          show (raw.extract 0 824).data[0]! = raw.data.getD 0 0
          rw [ByteArray.data_extract, getElem!_pos _ 0 (by simp [hszR]), Array.getElem_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
          rfl
        rw [hg0] at h0
        simpa [Cert.magicB] using h0
      have hSraw : isS raw = true := by unfold isS; rw [h0raw]; decide
      have hBraw : Cert.isB raw = true := by unfold Cert.isB; rw [h7raw]; decide
      refine ⟨hSraw, hBraw, hFM.2.1, hFM, hb1Raw, ?_⟩
      unfold VS6MT
      rw [if_pos (by rw [hFM.2.1, hhl]; decide), hhdrRaw, if_pos hhdr]
      simp only [OProg.runLog, he₀, Option.bind_some, he₁]
      exact hdrive
    · simp [OProg.runLog] at hver
  · simp [OProg.runLog] at hver

/-- **Main truncated replay theorem for `VSBcompact`**: every proof accepted by `VSBcompact` on log `L`
has one of the sizes `sizesBC` and yields a canonical expanded `front` and unpacked `raw` proof of size
`pzB` sharing the exact same 4 front segments and accepted by `Lvm.FST.VT (schemeBU ...)` on `L`. -/
theorem VSBcompact_replaysT (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSBcompact vk c π).runLog L = some true) :
    π.size ∈ sizesBC ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.FST.VT (Cert.schemeBU Φ vk Lvm6.VB.P₂ (Lvm6.VB.ok₂ vk)) (fun _ => true) c raw).runLog L = some true := by
  unfold VSBcompact VSBcompactRaw at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L (FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && PhBTab.capInB && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq : FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep = ProgB.FBspec iBdep tyCdep := by
            rw [eval11_plans]
            have e1 : FBcB iBfast base6.P.eval8 tyFfastB pwSdep = FBc iBdep base6.P.eval8 tyFfast := by
              rw [FBcB_eq iBfast base6.P.eval8 tyFfastB pwSdep (by rw [iBfast_eq]; exact pwSdep_f),
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact FBc_eq iBdep tyCdep (maokB iBdep) base6.P.eval8 (instOkB_dep hf'.1.1) tyFfast
              (fun x o => by rw [tyFfast, claimsBFF_eq base6.Ti (instOkB_dep hf'.1.1 x).str hf'.2]; exact tyFdep_dec x o) π' acc
          have hspec : (VS6MT Cert.magicB (toVB P17B) (ProgB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [VS6MT_eq Cert.magicB (toVB P17B) vk (fun x acc => V.replay (Lvm6.VB.P₂ x) acc.reverse)
            (ProgB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [V_schemeBU_T_eq Φ vk hf'.1.2 c dec.1 h.2.2.2.2.1]
          exact replay_refinesMT Cert.magicB (toVB P17B) vk Lvm6.VB.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CompactB
