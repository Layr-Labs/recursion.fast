import Lvm6VDrive
import MultiproofCodec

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
  #[⟨60064,60064,73200,0⟩, ⟨512,133776,37440,60064⟩, ⟨8640,179856,28768,60576⟩]

def frontBytes : Nat := 69576

def rawBytes : Nat := 208984

def wordDigest (b : ByteArray) : Digest := Vector.ofFn fun i : Fin 32 => b.get! i

def readField (front : ByteArray) (off size : Nat) : Option ByteArray := do
  let regions := [(0, 60064, 0), (133264, 133776, 60064), (171216, 179856, 60576), (208624, rawBytes, 69216)]
  let (start, _, dest) ← regions.find? fun (start, stop, _) => start ≤ off && off+size ≤ stop
  let pos := dest + off - start
  if pos + size ≤ front.size then some (front.extract pos (pos+size)) else none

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
      let zeros := if i = 0 then 24 else 0
      if s.openings.size ≠ i ∨ old.off ≠ f.start ∨ old.ps.length > 128 ∨ path > 21 then .ret none
      else
        let p := openCompressed path zeros lb old.ps s.read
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
  front.extract 0 60064 ++ op.getD 0 ByteArray.empty ++ front.extract 60064 60576 ++
    op.getD 1 ByteArray.empty ++ front.extract 60576 69216 ++ op.getD 2 ByteArray.empty ++
    front.extract 69216 frontBytes

def finish (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ [73200, 37440, 28768] ∨ s.cursor.off ≠ rawBytes then .ret none else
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
          let initial : Driver := ⟨cursor, ⟨payload, 0⟩, #[]⟩
          (primitives front shape.levs).walk shape.levs shape.sched initial (finish front F)
    else .ret none
  else .ret none

end Multiproof.SmallCaps
