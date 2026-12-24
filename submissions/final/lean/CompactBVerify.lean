-- Compact verifier, query bounds and byte-array lemmas.
import PackedBundle0078
import CompactBCodec
import ShortFrontBDef
import PackedBundle0183Part1
import Lvm6VTwBFast

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

/-! ## Compact layout constants for `P17B` (Wave 5 `A3b`: `M_32 = 22`, `32` `u64` words = `256 B` L0, `fold = [6, 4, 4]`) -/

/-- Exact concatenated byte length of the non-opening segments of `P17B` (`22,832 B`). -/
def frontBytes : Nat := logicalFrontB

/-- Largest compact payload for the 3 pruned MCHG WHIR opening batches (`37,000 B` covers worst-case `~36,100 B`;
L0 & L1 leaves sit in `shortFront`, payload carries L2 `240 B` leaves + pruned Merkle paths). -/
def payloadBytes : Nat := 37000

/-- Largest compact proof size `shortFrontBytes + payloadBytes` (`58,460 B`). -/
def pzBC : Nat := shortFrontBytes + payloadBytes

/-- Admissible compact Shape-B proof sizes (`logicalFrontB ≤ n ≤ pzBC`, exact byte-granular `Dynamic-pL`). -/
def SizeBC (n : Nat) : Prop := logicalFrontB ≤ n ∧ n ≤ pzBC

/-- Decidable check for `SizeBC`. -/
def isSizeBC (n : Nat) : Bool := decide (logicalFrontB ≤ n ∧ n ≤ pzBC)

/-- Every legal final wire length is at most 64.8 KiB (`59,008 B < 66,355.2 B`), compared without rounding. -/
theorem hardCap648 : ∀ size, isSizeBC size = true → size * 10 ≤ 648 * 1024 := by
  intro size hs
  unfold isSizeBC at hs
  have h := of_decide_eq_true hs
  have hpz : pzBC = 56622 := by decide
  omega

/-- Exact byte-tightness (`tightExact`): the payload holds the exact byte count read (`(r.next + 7) / 8`),
with zero bucket quantization waste and bounded by `payloadBytes`. -/
def tightExact (r : Reader) : Bool :=
  decide (r.input.size = (r.next + 7) / 8) && decide (r.input.size ≤ payloadBytes)

/-- Two payloads both `tightExact` for the same cursor have equal size. -/
theorem tightExact_unique {r₁ r₂ : Reader} (hn : r₁.next = r₂.next)
    (t₁ : tightExact r₁ = true) (t₂ : tightExact r₂ = true) : r₁.input.size = r₂.input.size := by
  unfold tightExact at t₁ t₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t₁ t₂
  rw [t₁.1, t₂.1, hn]

/-- The 4 non-opening segments `(rawStart, rawStop, frontDest)` of `P17B` (empty 4th segment at `tail = 0`). -/
def regions : List (Nat × Nat × Nat) :=
  [(0, 7936, 0),
   (31168, 37240, 7936),
   (54648, 61416, 14008),
   (74728, 74728, 20776)]

/-- The 3 opening frames `(rawStart, rawBytes)` of `P17B`. -/
def frames : Array (Nat × Nat) :=
  #[(7936, 23232), (37240, 17408), (61416, 13312)]

def frameSizes : List Nat := [23232, 17408, 13312]

/-- Start-up flag for the deployed Shape-B verifier (`guard6`, `guardLeaf`, and two-circuit `regChkB`). -/
def flagB : Bool := V.flagB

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
  front.extract 0 7936 ++ op.getD 0 ByteArray.empty ++
  front.extract 7936 14008 ++ op.getD 1 ByteArray.empty ++
  front.extract 14008 20776 ++ op.getD 2 ByteArray.empty ++
  front.extract 20776 20776

/-- Single-buffer pre-allocated `weave` via `copySlice`. -/
def weaveFast (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  let b0 := op.getD 0 ByteArray.empty
  let b1 := op.getD 1 ByteArray.empty
  let b2 := op.getD 2 ByteArray.empty
  let out := ByteArray.emptyWithCapacity (front.size + b0.size + b1.size + b2.size)
  let out := front.copySlice 0 out out.size 7936 false
  let out := b0.copySlice 0 out out.size b0.size false
  let out := front.copySlice 7936 out out.size 6072 false
  let out := b1.copySlice 0 out out.size b1.size false
  let out := front.copySlice 14008 out out.size 6768 false
  let out := b2.copySlice 0 out out.size b2.size false
  front.copySlice 20776 out out.size 0 false

theorem weaveFast_eq (front : ByteArray) (op : Array ByteArray) :
    weaveFast front op = weave front op := by
  unfold weaveFast weave
  dsimp only
  have hemp : ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty := fun _ => rfl
  simp only [copySlice_append_end, Nat.zero_add, ByteArray.extract_zero_size, hemp, ByteArray.empty_append]

/-! ## L2 additive last-lane recovery (`240 B -> 256 B`, fold = 4, `finalLen = 260`) -/

namespace L2RecB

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

/-- Raw proof offset of the final level's first coefficient (`rd 59296 16` in `acc`). -/
def coeffRawOff : Nat := 59296

/-- Front offset of the final level's first coefficient: raw `59,464` lies in region 2 (`54,816 → 14,016`), so
it is front `14,016 + 4,648 = 18,664`. -/
def coeffFrontOff : Nat := 18656

/-- Entries of `acc` (newest first) ahead of the final level's 4 fold rounds: the query group's 4 entries (3 draws
and the nonce read), the bind draw (`.B`), and the 260 coefficient reads. -/
def roundsSkip : Nat := 5 + 132

/-- The final level's recovery context: its 260 coefficients from `front` (from `coeffFrontOff`; imaginary halves at
`+8`) and its 4 fold rounds from `acc` (behind `roundsSkip` entries). -/
def buildCtx (front : ByteArray) (acc : List NV) : Ctx :=
  let cre := Array.ofFn fun j : Fin 132 => le64At front (coeffFrontOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 132 => le64At front (coeffFrontOff + 8 + 16 * j.val)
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

@[inline] def evalPFinalCoord7 (w rw cs : Array UInt64) : UInt64 :=
  let lo := novelFoldK w rw cs 7 64 0
  let w0 := w.getD 0 0; let rw0 := rw.getD 0 0
  let w1 := w.getD 1 0; let rw1 := rw.getD 1 0
  let w01 := fkMulK w0 w1 rw1
  let h0 := cs.getD 128 0
  let h1 := fkMulK (cs.getD 129 0) w0 rw0
  let h2 := fkMulK (cs.getD 130 0) w1 rw1
  let h3 := fkMulK (cs.getD 131 0) w01 (rev64 w01)
  let hi := h0 ^^^ h1 ^^^ h2 ^^^ h3
  lo ^^^ fkMulK hi (w.getD 7 0) (rw.getD 7 0)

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
  let evalRe := evalPFinalCoord7 w rw ctx.coeffsRe
  let evalIm := evalPFinalCoord7 w rw ctx.coeffsIm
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

end L2RecB

/-- Per-level omitted byte count and recovery closure, constructed once per opening batch. -/
structure RowRecoveryB where
  bytes : Nat
  fill : Nat → Nat → ByteArray → ByteArray

/-- Front byte offset of L0's `21` bound raw leaves (`21 × 256 = 5,376 B`). -/
def leaves0FrontOff : Nat := 7936

/-- Front byte offset of L1's `17` bound raw leaves (`17 × 256 = 4,352 B`). -/
def leaves1FrontOff : Nat := 14008

/-- Recover opened rows: L0 (`256 B`) & L1 (`256 B`) are read straight from `front` (`open-before-lam` bound leaves,
zero payload bytes!); L2 omits its 16-byte final lane (`240 B -> 256 B`) recovered by `L2RecB`. -/
def rowRecoveryOf (front _payload : ByteArray) (acc : List NV) (i : Nat) : RowRecoveryB :=
  if i = 0 then
    ⟨256, fun idx _ _ => front.extract (leaves0FrontOff + 256 * idx) (leaves0FrontOff + 256 * (idx + 1))⟩
  else if i = 1 then
    ⟨256, fun idx _ _ => front.extract (leaves1FrontOff + 256 * idx) (leaves1FrontOff + 256 * (idx + 1))⟩
  else if i = 2 then
    let ctx := L2RecB.buildCtx front acc
    ⟨16, fun _ p raw => raw ++ L2RecB.recoverTail ctx p raw⟩
  else
    ⟨0, fun _ _ raw => raw⟩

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
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 32 ∨ path > 26 then .ret none
      else
        let tail := rowRecoveryOf front s.read.input old.acc i
        (openCompressed i ht path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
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
      s.read.restZero = false ∨ tightExact s.read = false then .ret none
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

/-! ## Query count bound (`≤ qVlvm`) -/

def qItemCB (levs : List Lev) : Item → Nat
  | .E _ | .K _ | .cap _ => 0
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1 + (levs.getD i default).cnts.tail.length
  | .«open» _ => 1600

def qSchedCB (levs : List Lev) (s : List Item) : Nat :=
  (s.map (qItemCB levs)).sum

theorem qSchedCB_P17B : 2 + qSchedCB (levsB P17B) (sched6B P17B) ≤ qVlvm := by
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
    (((primsC front levs).item levs item s k).queries H).length ≤ qItemCB levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemCB] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemCB] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, primsC, qItemCB, Nat.zero_add]
    cases readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemCB] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, primsC, qItemCB] using
      queries_rd_le H front levs 8 s (fun s' => (primsC front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemCB] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemCB]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (primsC front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (primsC front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, primsC, qItemCB]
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
          have hps : s.cursor.ps.length ≤ 32 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 26 := by omega
          rw [OProg.queries_bind]
          let tail := rowRecoveryOf front s.read.input s.cursor.acc i
          have hq := openCompressed_queries_le H i ht (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
            0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1600 := by nlinarith
          have hq1600 : (OProg.queries H (openCompressed i ht (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1600 := hq.trans hmul
          apply Nat.add_le_add hq1600
          cases evalOracle H (openCompressed i ht (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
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
      (((primsC front levs).walk levs sched s k).queries H).length ≤ qSchedCB levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, primsC, qSchedCB, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedCB, List.map_cons, List.sum_cons]
    have h1 := queries_itemC_le H front levs it s
      (fun s' => (primsC front levs).walk levs rest s' k) (qSchedCB levs rest + B)
      (fun s' => queries_walkC_le H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedCB, Nat.add_assoc])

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

end Lvm6.CompactB
