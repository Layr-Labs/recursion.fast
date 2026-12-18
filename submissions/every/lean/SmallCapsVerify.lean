import Lvm6VDrive
import MultiproofCodec
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.V
open RecursionFast.Multiproof (Opening Cursor Prefix openCompressed levelMajor)

structure Frame where
  before : Nat
  start : Nat
  bytes : Nat
  front : Nat
  deriving DecidableEq, Repr, Inhabited

def frames : Array Frame :=
  #[⟨60664,60664,48384,0⟩, ⟨512,109560,30400,60664⟩, ⟨4544,144504,25792,61176⟩]

def frontBytes : Nat := 66040

def rawBytes : Nat := 170616

def wordDigest (b : ByteArray) : Digest := Vector.ofFn fun i : Fin 32 => b.get! i

def readField (front : ByteArray) (off size : Nat) : Option ByteArray := do
  let regions := [(0, 60664, 0), (109048, 109560, 60664), (139960, 144504, 61176), (170296, rawBytes, 65720)]
  let (start, _, dest) ← regions.find? fun (start, stop, _) => start ≤ off && off+size ≤ stop
  let pos := dest + off - start
  if pos + size ≤ front.size then some (front.extract pos (pos+size)) else none

def readFieldPos (frontSize off size : Nat) : Option Nat :=
  let regions := [(0, 60664, 0), (109048, 109560, 60664), (139960, 144504, 61176), (170296, rawBytes, 65720)]
  match regions.find? fun (start, stop, _) => start ≤ off && off+size ≤ stop with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + off - start
    if pos + size ≤ frontSize then some pos else none

theorem readField_eq_pos (front : ByteArray) (off size : Nat) :
    readField front off size = (readFieldPos front.size off size).map fun pos => front.extract pos (pos+size) := by
  unfold readField readFieldPos
  dsimp only
  generalize List.find? (fun (start, stop, _) => start ≤ off && off+size ≤ stop)
      [(0, 60664, 0), (109048, 109560, 60664), (139960, 144504, 61176), (170296, rawBytes, 65720)] = res
  cases res with
  | none => rfl
  | some r =>
    split <;> simp [*]

/-- Append `n` zero bytes in-place to `out`. -/
def pushZeros : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => pushZeros n (out.push 0)

theorem pushZeros_eq : ∀ n (out : ByteArray), pushZeros n out = out ++ ⟨Array.replicate n 0⟩
  | 0, out => by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [pushZeros]
  | n + 1, out => by
    rw [pushZeros, pushZeros_eq n (out.push 0)]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [ByteArray.data_append, Array.toList_append, ByteArray.data_push, Array.toList_push,
      Array.toList_replicate, List.append_assoc]
    rfl

/-- Append `src[off .. off + n)` in-place to `out`. -/
def pushSlice (src : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | _, 0, out => out
  | off, n + 1, out =>
    if h : off < src.size then pushSlice src (off + 1) n (out.push src[off])
    else out

theorem pushSlice_eq (src : ByteArray) : ∀ n off (out : ByteArray),
    pushSlice src off n out = out ++ src.extract off (off + n)
  | 0, off, out => by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [pushSlice]
  | n + 1, off, out => by
    unfold pushSlice
    split
    · rename_i h
      rw [pushSlice_eq src n (off + 1) (out.push src[off])]
      apply ByteArray.ext
      apply Array.toList_inj.mp
      simp only [ByteArray.data_append, Array.toList_append, ByteArray.data_push, Array.toList_push,
        ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        Nat.add_sub_cancel_left, List.append_assoc]
      have hlen : off < src.data.toList.length := by simpa using h
      rw [List.drop_eq_getElem_cons hlen, List.take_succ_cons]
      simp [Array.getElem_toList]
      rfl
    · rename_i h
      apply ByteArray.ext
      apply Array.toList_inj.mp
      have hge : src.data.toList.length ≤ off := by
        simp only [Array.length_toList]
        exact Nat.le_of_not_lt h
      simp [ByteArray.data_append, Array.toList_append, ByteArray.data_extract,
        Array.toList_extract, List.extract_eq_take_drop, List.drop_eq_nil_of_le hge]

def concatRows : List Prefix → ByteArray
  | [] => ByteArray.empty
  | p :: ps => p.row ++ concatRows ps

def pushRows (view : ByteArray) : List Prefix → ByteArray
  | [] => view
  | p :: ps => pushRows (pushSlice p.row 0 p.row.size view) ps

theorem pushRows_eq (view : ByteArray) : ∀ ps : List Prefix,
    pushRows view ps = view ++ concatRows ps
  | [] => by simp [pushRows, concatRows]
  | p :: ps => by
    rw [pushRows, pushRows_eq, pushSlice_eq, Nat.zero_add, ByteArray.extract_zero_size, concatRows,
      ByteArray.append_assoc]

def capHit (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let loc := p % 2 ^ ht / 2 ^ (ht - lv)
  if loc < 2 ^ lv then
    match readField front (co + 32 * loc) 32 with
    | none => false
    | some bytes => decide (bytes = digestBytes top)
  else false

structure Driver where
  cursor : NS
  read : RecursionFast.Multiproof.Reader
  openings : Array ByteArray

abbrev Decoded := Proof × List ByteArray
abbrev Step := Driver → (Driver → OProg (Option Decoded)) → OProg (Option Decoded)

def encodeOpenings (ps : List Prefix) : ByteArray :=
  ps.foldl (fun acc p =>
    let raw := p.toOpening
    raw.siblings.foldl (fun bytes d => bytes ++ digestBytes d) (acc ++ raw.row))
    ByteArray.empty

/-! ## L2 additive last-lane recovery (`496 B -> 512 B`) -/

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
    let ab := digestBytes dAlpha
    let bb := digestBytes dBeta
    some (⟨le64At ab 0, le64At ab 8, le64At bb 0, le64At bb 8⟩, rest.drop 5)
  | _ => none

def buildCtx (front : ByteArray) (acc : List NV) : Ctx :=
  let cre := Array.ofFn fun j : Fin 261 => le64At front (61536 + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 261 => le64At front (61544 + 16 * j.val)
  let z : Rnd2 := ⟨0, 0, 0, 0⟩
  match takeRound (acc.drop 267) with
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

def nw10 (a : UInt64) : Array UInt64 × Array UInt64 :=
  let v0 := a
  let v1 := fkSq v0 ^^^ v0
  let v2 := fkSq v1 ^^^ fkMul 0x0000000000000006 v1
  let v3 := fkSq v2 ^^^ fkMul 0x0000000000000168 v2
  let v4 := fkSq v3 ^^^ fkMul 0x0000000001166880 v3
  let v5 := fkSq v4 ^^^ fkMul 0x011616686880801b v4
  let v6 := fkSq v5 ^^^ fkMul 0x726b6e3c6e39234e v5
  let v7 := fkSq v6 ^^^ fkMul 0x796adf34d64462c2 v6
  let v8 := fkSq v7 ^^^ fkMul 0x0f1060866be6fa9c v7
  let v9 := fkSq v8 ^^^ fkMul 0x6a06f1b0a76acb05 v8
  let w0 := v0
  let w1 := fkMul v1 0x7ffffffffffffffb
  let w2 := fkMul v2 0xe5e85e85e85e85e0
  let w3 := fkMul v3 0xb32fb36d4f72ee46
  let w4 := fkMul v4 0x1d7d9dd945b7684d
  let w5 := fkMul v5 0x3a59a1c278c8c6fe
  let w6 := fkMul v6 0x5d150a5737232061
  let w7 := fkMul v7 0x14f9e9fc49987a4a
  let w8 := fkMul v8 0x788229ce420a4df9
  let w9 := fkMul v9 0x01ac2893ecf2d8a8
  (#[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9],
   #[rev64 w0, rev64 w1, rev64 w2, rev64 w3, rev64 w4,
     rev64 w5, rev64 w6, rev64 w7, rev64 w8, rev64 w9])

def novelFoldK (w rw cs : Array UInt64) : Nat → Nat → Nat → UInt64
  | 0, _, base => cs.getD base 0
  | bits + 1, half, base =>
    let lo := novelFoldK w rw cs bits (half >>> 1) base
    let hi := novelFoldK w rw cs bits (half >>> 1) (base + half)
    lo ^^^ fkMulK hi (w.getD bits 0) (rw.getD bits 0)

@[inline] def evalPFinalCoord (w rw cs : Array UInt64) : UInt64 :=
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
  let x := p.toUInt64
  let rx := rev64 x
  let (w, rw) := nw10 x
  let evalRe := evalPFinalCoord w rw ctx.coeffsRe
  let evalIm := evalPFinalCoord w rw ctx.coeffsIm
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
  let h (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := o (2 * u)
    let (hr, hi) := o (2 * u + 1)
    let (pr, pi) := e2Mul c3r c3i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let (lr, li) := h 0
  let (hr, hi) := h 1
  let (pr, pi) := e2Mul c4r c4i lr li
  u128Bytes (evalRe ^^^ hr ^^^ pr) (evalIm ^^^ hi ^^^ pi)

end L2Recover

/-- Per-level omitted tail-byte count and recovery closure, constructed once per opening batch. -/
structure RowTail where
  bytes : Nat
  fill : Nat → ByteArray → ByteArray

def rowTailOf (front : ByteArray) (acc : List NV) (i : Nat) : RowTail :=
  if i = 2 then
    let ctx := L2Recover.buildCtx front acc
    ⟨16, fun p raw => L2Recover.recoverTail ctx p raw⟩
  else
    ⟨0, fun _ _ => ByteArray.empty⟩

def primitives (front : ByteArray) (levs : List Lev) : Prims Step where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun width s k =>
    let old := s.cursor
    match readField front old.off width with
    | none => .ret none
    | some bytes =>
      let cursor := {old with
        off := old.off + width
        nr := old.nr + 1
        buf := old.buf ++ bytes
        acc := .rd old.off width :: old.acc}
      k {s with cursor := cursor}
  draw := fun chk upd s k =>
    let old := s.cursor
    if 32 + old.buf.size ≤ queryCap then
      .query (digestBytes old.st ++ old.buf) fun a =>
        let value := answerBits a
        if chk value then
          let cursor := {old with
            st := a
            buf := ByteArray.empty
            ps := upd old.ps value
            acc := .draw a :: old.acc}
          k {s with cursor := cursor}
        else .ret none
    else .ret none
  cap := fun ht w s k =>
    let old := s.cursor
    let size := 32 * 2 ^ capOfL levs ht w
    match readField front old.off size with
    | none => .ret none
    | some bytes =>
      let cursor := {old with
        off := old.off + size
        buf := old.buf ++ bytes
        caps := old.caps ++ [(old.off, ht, w)]
        acc := .cap ht w :: old.acc}
      k {s with cursor := cursor}
  reset := fun s k => k {s with cursor := {s.cursor with ps := []}}
  opn := fun i s k =>
    let old := s.cursor
    match old.caps[i]?, frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      let zeros := if i = 0 then 40 else 0
      if s.openings.size ≠ i ∨ old.off ≠ f.start ∨ old.ps.length > 128 ∨ path > 21 then .ret none
      else
        let tail := rowTailOf front old.acc i
        let p := openCompressed path zeros tail.bytes lb tail.fill old.ps s.read
        p.bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHit front co ht lv o.position o.current) then
              let output := encodeOpenings opened
              if output.size ≠ f.bytes ∨ output.size ≠ old.ps.length * record then .ret none else
                let os := (List.range old.ps.length).map fun row => old.off + row * record
                let updated := {old with off := old.off + output.size, acc := .rows i old.ps wd oc lb os :: old.acc}
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

def weave (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  front.extract 0 60664 ++ op.getD 0 ByteArray.empty ++ front.extract 60664 61176 ++
    op.getD 1 ByteArray.empty ++ front.extract 61176 65720 ++ op.getD 2 ByteArray.empty ++
    front.extract 65720 frontBytes

def finish (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ [48384, 30400, 25792] ∨ s.cursor.off ≠ rawBytes then .ret none else
    let full := weave front s.openings
    .ret (if F full s.cursor.acc then some (full, s.openings.toList) else none)

def verifyWith (shape : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes then
    let header := front.extract 0 (hdrLen shape)
    if hdrOkWith leafStmtF nodeStmtF shape.nStar vk c header && decide (32 + hdrLen shape ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨hdrLen shape, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0, none⟩, #[]⟩
          (primitives front shape.levs).walk shape.levs shape.sched initial (finish front F)
    else .ret none
  else .ret none

/-! ## Weave-free fast driver (skips sibling re-serialization and monolithic `weave`) -/

structure DriverFast where
  off : Nat
  buf : ByteArray
  st : Digest
  caps : List (Nat × Nat × Nat)
  ps : List Nat
  nr : Nat
  read : RecursionFast.Multiproof.Reader
  openSizes : Array Nat
  view : ByteArray
  fastAcc : List NV

abbrev StepFast := DriverFast → (DriverFast → OProg Bool) → OProg Bool

def primitivesFast (front : ByteArray) (levs : List Lev) : Prims StepFast where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun width s k =>
    match readFieldPos front.size s.off width with
    | none => .ret false
    | some pos =>
      k { s with
        off := s.off + width
        nr := s.nr + 1
        buf := pushSlice front pos width s.buf
        fastAcc := .rd pos width :: s.fastAcc }
  draw := fun chk upd s k =>
    if 32 + s.buf.size ≤ queryCap then
      .query (digestBytes s.st ++ s.buf) fun a =>
        let value := answerBits a
        if chk value then
          k { s with
            st := a
            buf := ByteArray.empty
            ps := upd s.ps value
            fastAcc := .draw a :: s.fastAcc }
        else .ret false
    else .ret false
  cap := fun ht w s k =>
    let size := 32 * 2 ^ capOfL levs ht w
    match readFieldPos front.size s.off size with
    | none => .ret false
    | some pos =>
      k { s with
        off := s.off + size
        buf := pushSlice front pos size s.buf
        caps := s.caps ++ [(s.off, ht, w)]
        fastAcc := .cap ht w :: s.fastAcc }
  reset := fun s k => k { s with ps := [] }
  opn := fun i s k =>
    match s.caps[i]?, frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      let zeros := if i = 0 then 40 else 0
      if s.openSizes.size ≠ i ∨ s.off ≠ f.start ∨ s.ps.length > 128 ∨ path > 21 then .ret false
      else
        let tail := rowTailOf front s.fastAcc i
        let p := openCompressed path zeros tail.bytes lb tail.fill s.ps s.read
        p.bind fun result =>
          match result with
          | none => .ret false
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHit front co ht lv o.position o.current) then
              let outSize := opened.length * record
              if outSize ≠ f.bytes ∨ outSize ≠ s.ps.length * record then .ret false else
                let base := s.view.size
                let view' := pushRows s.view opened
                let os := (List.range s.ps.length).map fun row => base + row * lb
                k { s with
                  off := s.off + outSize
                  fastAcc := .rows i s.ps wd oc lb os :: s.fastAcc
                  read := next
                  openSizes := s.openSizes.push outSize
                  view := view' }
            else .ret false
    | _, _ => .ret false

def finishFast (F : ByteArray → List NV → Bool) (s : DriverFast) : OProg Bool :=
  if s.openSizes.toList ≠ [48384, 30400, 25792] ∨ s.off ≠ rawBytes then .ret false else
    .ret (F s.view s.fastAcc)

def verifyWithFast (shape : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg Bool :=
  if front.size = frontBytes then
    let header := front.extract 0 (hdrLen shape)
    if hdrOkWith leafStmtF nodeStmtF shape.nStar vk c header && decide (32 + hdrLen shape ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          let initial : DriverFast := ⟨hdrLen shape, ByteArray.empty, st, [], [], 0, ⟨payload, 0, none⟩, #[], front, []⟩
          (primitivesFast front shape.levs).walk shape.levs shape.sched initial (finishFast F)
    else .ret false
  else .ret false

end Multiproof.SmallCaps
