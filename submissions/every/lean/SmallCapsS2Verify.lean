import Lvm6VDrive
import MultiproofCodec
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false

namespace Multiproof.SmallCapsS2


open RecursionFast Lvm Lvm6 Lvm6.V
open RecursionFast.Multiproof (Opening Cursor Prefix openCompressed levelMajor)

structure Frame where
  before : Nat
  start : Nat
  bytes : Nat
  front : Nat
  deriving DecidableEq, Repr, Inhabited

def frames : Array Frame :=
  #[⟨49752,49752,55200,0⟩, ⟨1712,106664,33856,49752⟩, ⟨3344,143864,13056,51464⟩]

def frontBytes : Nat := 54808

def rawBytes : Nat := 156920

def wordDigest (b : ByteArray) : Digest := Vector.ofFn fun i : Fin 32 => b.get! i

def readField (front : ByteArray) (off size : Nat) : Option ByteArray := do
  let regions := [(0, 49752, 0), (104952, 106664, 49752), (140520, 143864, 51464), (156920, rawBytes, 54808)]
  let (start, _, dest) ← regions.find? fun (start, stop, _) => start ≤ off && off+size ≤ stop
  let pos := dest + off - start
  if pos + size ≤ front.size then some (front.extract pos (pos+size)) else none

def readFieldPos (frontSize off size : Nat) : Option Nat :=
  let regions := [(0, 49752, 0), (104952, 106664, 49752), (140520, 143864, 51464), (156920, rawBytes, 54808)]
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
      [(0, 49752, 0), (104952, 106664, 49752), (140520, 143864, 51464), (156920, rawBytes, 54808)] = res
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



/-- Per-level omitted tail-byte count and recovery closure, constructed once per opening batch. -/
structure RowTail where
  bytes : Nat
  fill : Nat → ByteArray → ByteArray

def rowTailOf (_front : ByteArray) (_acc : List NV) (_i : Nat) : RowTail :=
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
      let zeros := 0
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
  front.extract 0 49752 ++ op.getD 0 ByteArray.empty ++ front.extract 49752 51464 ++
    op.getD 1 ByteArray.empty ++ front.extract 51464 54808 ++ op.getD 2 ByteArray.empty ++
    front.extract 54808 frontBytes

def finish (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ [55200, 33856, 13056] ∨ s.cursor.off ≠ rawBytes ∨
      s.read.next ≠ s.read.input.size ∨ s.read.nib.isSome then .ret none else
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
      let zeros := 0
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
  if s.openSizes.toList ≠ [55200, 33856, 13056] ∨ s.off ≠ rawBytes ∨
      s.read.next ≠ s.read.input.size ∨ s.read.nib.isSome then .ret false else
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

end Multiproof.SmallCapsS2
