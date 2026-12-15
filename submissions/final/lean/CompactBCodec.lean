-- Pruned 228-bit truncated Merkle multiproof codec for Shape B (`CompactB`).
-- Decodes deduplicated leaf rows (with L0 zero-lane strip; each batch's rows start on a byte) and
-- pruned 228-bit truncated Merkle sibling labels from a bit stream using flat per-level association
-- lists and direct 32-byte digest construction, replays all leaf and internal node oracle queries
-- in exact level-major order using `Lvm.FST.pathQuery`, and proves both a query-count bound and
-- opening-by-opening `OProg.runLog` replay equivalence with `climbNT`.
import TruncatedReplayB

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.FST Lvm6.V
open Multiproof.TruncatedMerkle (trimDigest)

/-- Bit stream reader over the compact multiproof payload. -/
structure Reader where
  input : ByteArray
  next : Nat  -- Absolute bit offset in the opening payload.

/-- The bits of the cursor's byte from the cursor on are zero (trivially true at a byte
boundary): the unused high bits that the prover's `pack228` leaves zero after a batch's last
label. -/
def Reader.slackZero (r : Reader) : Bool :=
  r.next % 8 == 0 || r.input.get! (r.next / 8) >>> UInt8.ofNat (r.next % 8) == 0

/-- `k` bytes of `a` from index `i` on are zero (bytes past the end read as zero). -/
def zeroFrom (a : ByteArray) : Nat → Nat → Bool
  | _, 0 => true
  | i, k + 1 => if a.get! i = 0 then zeroFrom a (i + 1) k else false

/-- The rest of the payload from the cursor on is zero: the cursor byte's unused high bits and
every byte after it (the prover's zero padding after the last batch). -/
def Reader.restZero (r : Reader) : Bool :=
  r.slackZero && zeroFrom r.input ((r.next + 7) / 8) (r.input.size - (r.next + 7) / 8)

/-- Take `n` whole bytes, starting at the first byte boundary at or after the cursor; the bits
skipped to reach it must be zero (`slackZero`). -/
def Reader.take (r : Reader) (n : Nat) : Option (ByteArray × Reader) :=
  let start := (r.next + 7) / 8
  if start + n ≤ r.input.size ∧ r.slackZero then
    some (r.input.extract start (start + n), { r with next := 8 * (start + n) })
  else none

/-- The eight bits of `input` from bit offset `bit` on (bit `k` of a byte is its `2^k` bit);
bits past the end of `input` read as zero. -/
private def readAt (input : ByteArray) (bit : Nat) : UInt8 :=
  let index := bit / 8
  let shift := UInt8.ofNat (bit % 8)
  let low := input.get! index
  if shift = 0 then low else
    let high := if index + 1 < input.size then input.get! (index + 1) else 0
    (low >>> shift) ||| (high <<< (8 - shift))

/-- Read a 228-bit truncated label at the bit cursor: bytes 0..23, then the high four bits of
byte 27, then bytes 28..31 (bytes 24..26 and the low four bits of byte 27 restored as 0). -/
def Reader.digest (r : Reader) : Option (Digest × Reader) :=
  if r.next + 228 ≤ 8 * r.input.size then
    let o := r.next
    let a := r.input
    let arr : Array UInt8 := #[
      readAt a o, readAt a (o + 8), readAt a (o + 16), readAt a (o + 24),
      readAt a (o + 32), readAt a (o + 40), readAt a (o + 48), readAt a (o + 56),
      readAt a (o + 64), readAt a (o + 72), readAt a (o + 80), readAt a (o + 88),
      readAt a (o + 96), readAt a (o + 104), readAt a (o + 112), readAt a (o + 120),
      readAt a (o + 128), readAt a (o + 136), readAt a (o + 144), readAt a (o + 152),
      readAt a (o + 160), readAt a (o + 168), readAt a (o + 176), readAt a (o + 184),
      0, 0, 0,
      readAt a (o + 192) <<< 4,
      readAt a (o + 196), readAt a (o + 204), readAt a (o + 212), readAt a (o + 220)
    ]
    some (⟨arr, by simp [arr]⟩, { r with next := o + 228 })
  else none

/-! ## Controls: the reader inverts the prover's 228-bit packing -/

/-- Two labels packed back to back by the prover's `pack228` (fs6 `merkle.rs`; the second starts at
bit 228), then the next batch's first row byte (`0xA5`) after the byte boundary. -/
private def ctlPayload : ByteArray := ⟨#[
  11, 48, 85, 122, 159, 196, 233, 14, 51, 88, 125, 162, 199, 236, 17, 54, 91, 128, 165, 202, 239,
  20, 57, 94, 127, 193, 19, 102, 136, 60, 226, 151, 77, 243, 168, 94, 4, 186, 111, 21, 203, 112,
  38, 220, 129, 55, 237, 146, 72, 254, 163, 89, 111, 188, 23, 114, 205, 165]⟩

/-- The first label (at bit 0) is the trimmed first digest. -/
theorem digest_ctl_first : (Reader.digest ⟨ctlPayload, 0⟩).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      11, 48, 85, 122, 159, 196, 233, 14, 51, 88, 125, 162, 199, 236, 17, 54, 91, 128, 165, 202,
      239, 20, 57, 94, 0, 0, 0, 240, 23, 60, 97, 134], 228) := by
  decide +kernel

/-- The second label starts mid-byte (bit 228) and is the trimmed second digest. -/
theorem digest_ctl_second :
    (Reader.digest ⟨ctlPayload, 228⟩).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      200, 35, 126, 217, 52, 143, 234, 69, 160, 251, 86, 177, 12, 103, 194, 29, 120, 211, 46, 137,
      228, 63, 154, 245, 0, 0, 0, 96, 188, 23, 114, 205], 456) := by
  decide +kernel

/-- After two labels the cursor (bit 456 = byte 57) is already on a byte boundary: a row read there
starts at byte 57 and returns its first byte. -/
theorem take_ctl_aligned :
    (Reader.take ⟨ctlPayload, 456⟩ 1).map (fun p => (p.1.data.toList, p.2.next)) =
      some ([165], 464) := by
  decide +kernel

/-- One label packed by `pack228` (it ends at bit 228, in the low four bits of byte 28; the high
four bits of byte 28 are the prover's zero padding), then the next batch's first row byte
(`0xA5`). -/
private def ctlOne : ByteArray := ⟨#[
  11, 48, 85, 122, 159, 196, 233, 14, 51, 88, 125, 162, 199, 236, 17, 54, 91, 128, 165, 202, 239,
  20, 57, 94, 127, 193, 19, 102, 8, 165]⟩

/-- The single label decodes to the trimmed first digest and leaves the cursor mid-byte (bit 228). -/
theorem digest_ctl_one :
    (Reader.digest ⟨ctlOne, 0⟩).map (fun p => (p.1.toList, p.2.next)) = some ([
      11, 48, 85, 122, 159, 196, 233, 14, 51, 88, 125, 162, 199, 236, 17, 54, 91, 128, 165, 202,
      239, 20, 57, 94, 0, 0, 0, 240, 23, 60, 97, 134], 228) := by
  decide +kernel

/-- After an odd number of labels the cursor is mid-byte: a row read from bit 228 rounds up to
byte 29 and returns `0xA5`, leaving the cursor at bit 240. -/
theorem take_ctl_round :
    (Reader.take ⟨ctlOne, 228⟩ 1).map (fun p => (p.1.data.toList, p.2.next)) = some ([165], 240) := by
  decide +kernel

/-- Negative: the row read from bit 228 does not start at byte 28 (`228 / 8`, rounding down), which
holds the label's last four bits. -/
theorem take_ctl_not_floor :
    (Reader.take ⟨ctlOne, 228⟩ 1).map (fun p => p.1.data.toList) ≠ some [8] := by
  decide +kernel

/-- Negative: a row read after a label whose byte has nonzero unused high bits (here the second
label's first four bits) is rejected. -/
theorem take_ctl_slack : (Reader.take ⟨ctlPayload, 228⟩ 1).isNone = true := by decide +kernel

/-- One label, its byte's zero high bits, then two zero padding bytes. -/
private def ctlEnd : ByteArray := ⟨#[
  11, 48, 85, 122, 159, 196, 233, 14, 51, 88, 125, 162, 199, 236, 17, 54, 91, 128, 165, 202, 239,
  20, 57, 94, 127, 193, 19, 102, 8, 0, 0]⟩

/-- After the last label, zero slack bits and zero padding are accepted. -/
theorem restZero_ctl_pad : Reader.restZero ⟨ctlEnd, 228⟩ = true := by decide +kernel

/-- Negative: a nonzero byte after the last label (`0xA5` in `ctlOne`) is rejected. -/
theorem restZero_ctl_byte : Reader.restZero ⟨ctlOne, 228⟩ = false := by decide +kernel

/-- One label whose byte carries nonzero unused high bits (`0x88`: the label's last four bits are
`8`, the slack `8`), and nothing after it. -/
private def ctlSlackEnd : ByteArray := ⟨#[
  11, 48, 85, 122, 159, 196, 233, 14, 51, 88, 125, 162, 199, 236, 17, 54, 91, 128, 165, 202, 239,
  20, 57, 94, 127, 193, 19, 102, 136]⟩

/-- Negative: nonzero unused high bits after the last label are rejected, with no byte after them,
so only the slack check can reject it. -/
theorem restZero_ctl_slack : Reader.restZero ⟨ctlSlackEnd, 228⟩ = false := by decide +kernel

/-- Negative: read at the byte-rounded offset 232, the second label is not recovered. -/
theorem digest_ctl_misaligned :
    (Reader.digest ⟨ctlPayload, 232⟩).map (fun p => p.1.toList) ≠ some [
      200, 35, 126, 217, 52, 143, 234, 69, 160, 251, 86, 177, 12, 103, 194, 29, 120, 211, 46, 137,
      228, 63, 154, 245, 0, 0, 0, 96, 188, 23, 114, 205] := by
  decide +kernel

/-- Negative: a label does not fit in the 8 bits left after the row byte. -/
theorem digest_ctl_short : (Reader.digest ⟨ctlPayload, 456⟩).isNone = true := by decide +kernel

/-- Control: the projection forgets exactly the low four bits of byte 27 (and bytes 24..26). -/
theorem trimDigest_ctl_low :
    trimDigest ((Vector.replicate 32 (0 : UInt8)).set 27 0x0F) =
      trimDigest (Vector.replicate 32 0) := by
  decide +kernel

/-- Negative control: the high four bits of byte 27 stay in the label. -/
theorem trimDigest_ctl_high :
    trimDigest ((Vector.replicate 32 (0 : UInt8)).set 27 0x10) ≠
      trimDigest (Vector.replicate 32 0) := by
  decide +kernel

/-- One opening being reconstructed bottom-up. -/
structure Prefix where
  position : Nat
  row : ByteArray
  current : Digest
  siblingsRev : List Digest

def Prefix.key (level : Nat) (p : Prefix) : Nat :=
  p.position >>> level

/-- Push a digest's bytes onto `buf`. -/
@[inline] def pushDig (buf : ByteArray) (d : Digest) : ByteArray := d.toArray.foldl ByteArray.push buf

theorem foldl_push_data (l : List UInt8) (buf : ByteArray) :
    (l.foldl ByteArray.push buf).data = buf.data ++ l.toArray := by
  induction l generalizing buf with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    apply Array.ext'
    simp [ByteArray.data_push]

theorem pushDig_data (buf : ByteArray) (d : Digest) : (pushDig buf d).data = buf.data ++ d.toArray := by
  unfold pushDig
  rw [← Array.foldl_toList, foldl_push_data, Array.toArray_toList]

/-- Parent hash input matching `climbNT` (`bit = false` -> `trim cur || sib`, `bit = true` -> `sib || trim cur`). -/
def branchInput (bit : Bool) (cur sib : Digest) : ByteArray :=
  let t := trimDigest cur
  if bit then pushDig (pushDig (ByteArray.emptyWithCapacity 64) sib) t
  else pushDig (pushDig (ByteArray.emptyWithCapacity 64) t) sib

/-- `branchInput` is `pathQuery` (built in one byte buffer instead of lists). -/
theorem branchInput_eq (bit : Bool) (cur sib : Digest) :
    branchInput bit cur sib = pathQuery cur sib (if bit then 1 else 0) := by
  apply ByteArray.ext
  cases bit <;>
  · simp only [branchInput, pushDig_data, pathQuery, FS.toQ, Bool.false_eq_true, if_false, if_true,
      one_ne_zero]
    apply Array.ext'
    simp [ByteArray.emptyWithCapacity, Vector.toList]
    rfl

/-- Sequential map over `OProg`. -/
def mapO {α β : Type} (f : α → OProg β) : List α → OProg (List β)
  | [] => .ret []
  | x :: xs => (f x).bind fun y => (mapO f xs).bind fun ys => .ret (y :: ys)

/-- `OProg.bind` is associative. -/
theorem OProg.bind_assoc' {α β γ : Type} (p : OProg α) (f : α → OProg β) (g : β → OProg γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | query q k ih => exact congrArg (OProg.query q) (funext ih)

/-- `mapO` with an accumulator: each query sits under one open `bind`, not one per element before it. -/
def mapOAcc {α β : Type} (f : α → OProg β) : List β → List α → OProg (List β)
  | acc, [] => .ret acc.reverse
  | acc, x :: xs => (f x).bind fun y => mapOAcc f (y :: acc) xs

theorem mapOAcc_eq {α β : Type} (f : α → OProg β) : ∀ (acc : List β) (xs : List α),
    mapOAcc f acc xs = (mapO f xs).bind fun ys => .ret (acc.reverse ++ ys)
  | acc, [] => by simp [mapOAcc, mapO, OProg.bind]
  | acc, x :: xs => by
    simp only [mapOAcc, mapO, OProg.bind_assoc', OProg.bind]
    congr 1
    funext y
    rw [mapOAcc_eq f (y :: acc) xs, List.reverse_cons]
    simp only [List.append_assoc, List.singleton_append]

theorem OProg.bind_ret' {α : Type} (p : OProg α) : p.bind OProg.ret = p := by
  induction p with
  | ret a => rfl
  | query q k ih => exact congrArg (OProg.query q) (funext ih)

/-- The fast `mapO`. -/
def mapOF {α β : Type} (f : α → OProg β) (xs : List α) : OProg (List β) := mapOAcc f [] xs

theorem mapOF_eq {α β : Type} : @mapOF α β = @mapO α β := by
  funext f xs
  rw [mapOF, mapOAcc_eq]
  exact OProg.bind_ret' _

/-- Flat association-list lookup for small per-level tables (`≤ 64` entries). -/
@[inline] def assocGet? {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k', v) :: rest => if k' == k then some v else assocGet? k rest

private def rowData (rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray)
    (p : Nat) (table : List (Nat × ByteArray)) (r : Reader) :
    Option (ByteArray × List (Nat × ByteArray) × Reader) :=
  match assocGet? p table with
  | some row => if row.size = rowBytes then some (row, table, r) else none
  | none =>
    if zeros + omitted ≤ rowBytes then do
      let (raw, next) ← r.take (rowBytes - zeros - omitted)
      let body := if zeros = 0 then raw else ByteArray.mk (Array.replicate zeros 0) ++ raw
      let row := if omitted = 0 then body else restoreRow p body
      if row.size = rowBytes then some (row, (p, row) :: table, next) else none
    else none

def readRowsAux (rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray) :
    List Nat → List (Nat × ByteArray) → Reader → Option (List (Nat × ByteArray) × Reader)
  | [], _, r => some ([], r)
  | p :: ps, table, r => do
    let (row, known, next) ← rowData rowBytes zeros omitted restoreRow p table r
    let (out, reader) ← readRowsAux rowBytes zeros omitted restoreRow ps known next
    pure ((p, row) :: out, reader)

/-- Read one row at the first occurrence of its position and reuse it on repeats. -/
def readRows (rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) : Option (List (Nat × ByteArray) × Reader) :=
  readRowsAux rowBytes zeros omitted restoreRow ps [] r

def rememberCurrentAux (level : Nat) :
    List Prefix → List (Nat × Digest) → Option (List (Nat × Digest))
  | [], known => some known
  | p :: ps, known =>
    let key := p.key level
    let digest := trimDigest p.current
    match assocGet? key known with
    | some old => if old != digest then none else rememberCurrentAux level ps known
    | none => rememberCurrentAux level ps ((key, digest) :: known)

/-- Collect all current-level trimmed digests keyed by `position >>> level`, verifying consistency on repeats. -/
def rememberCurrent (level : Nat) (ps : List Prefix) : Option (List (Nat × Digest)) :=
  rememberCurrentAux level ps []

private def siblingData (level : Nat) (p : Prefix) (known : List (Nat × Digest))
    (r : Reader) : Option (Digest × List (Nat × Digest) × Reader) :=
  let key := p.key level ^^^ 1
  match assocGet? key known with
  | some d => some (d, known, r)
  | none => do
    let (d, next) ← r.digest
    pure (d, (key, d) :: known, next)

def assignSiblings (level : Nat) :
    List Prefix → List (Nat × Digest) → Reader → Option (List (Prefix × Digest) × Reader)
  | [], _, r => some ([], r)
  | p :: ps, table, r => do
    let (sibling, known, next) ← siblingData level p table r
    let (out, reader) ← assignSiblings level ps known next
    pure ((p, sibling) :: out, reader)

def readSiblings (level : Nat) (ps : List Prefix) (r : Reader) :
    Option (List (Prefix × Digest) × Reader) := do
  let known ← rememberCurrent level ps
  assignSiblings level ps known r

def hashLeaf (p : Nat × ByteArray) : OProg Prefix :=
  .query (Leaf.project p.2) fun digest => .ret ⟨p.1, p.2, digest, []⟩

def hashParent (level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInput (p.1.position.testBit level) p.1.current p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

def climb : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, r))
  | left + 1, level, ps, r =>
    match readSiblings level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapOF (hashParent level) next).bind fun hashed => climb left (level + 1) hashed reader

/-- Decode and authenticate a batch of `ps` openings of depth `depth`, leaf size `rowBytes`,
`zeros` omitted leading zero bytes, and `omitted` recovered bytes per unique leaf row. -/
def openCompressed (depth rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) : OProg (Option (List Prefix × Reader)) :=
  match readRows rowBytes zeros omitted restoreRow ps r with
  | none => .ret none
  | some (rows, next) => (mapOF hashLeaf rows).bind fun heads => climb depth 0 heads next

/-! ## Basic structural lemmas -/

theorem OProg.runLog_bind {α β : Type} (L : Log) (p : OProg α) (f : α → OProg β) :
    (p.bind f).runLog L = (p.runLog L).bind fun a => (f a).runLog L := by
  induction p with
  | ret a => rfl
  | query q k ih =>
    simp only [OProg.bind, OProg.runLog]
    cases L.find? fun e => e.1 = q with
    | none => rfl
    | some e => exact ih e.2

/-- Pure evaluation of an `OProg` under an oracle `H`. -/
def evalOracle {γ : Type} (H : ByteArray → Digest) : OProg γ → γ
  | .ret a => a
  | .query q k => evalOracle H (k (H q))

theorem evalOracle_bind {α β : Type} (H : ByteArray → Digest) (p : OProg α) (f : α → OProg β) :
    evalOracle H (p.bind f) = evalOracle H (f (evalOracle H p)) := by
  induction p with
  | ret a => rfl
  | query q k ih => exact ih (H q)

theorem OProg.queries_bind {α β : Type} (H : ByteArray → Digest) (p : OProg α) (f : α → OProg β) :
    ((p.bind f).queries H).length = (p.queries H).length + ((f (evalOracle H p)).queries H).length := by
  induction p with
  | ret a => simp [OProg.bind, OProg.queries, evalOracle]
  | query q k ih => simp [OProg.bind, OProg.queries, evalOracle, ih]; omega

theorem evalOracle_mapO {α β : Type} (H : ByteArray → Digest) (f : α → OProg β) (xs : List α)
    (hf : ∀ x, ((f x).queries H).length = 1) :
    ((mapO f xs).queries H).length = xs.length ∧
      (evalOracle H (mapO f xs)).length = xs.length := by
  induction xs with
  | nil => simp [mapO, OProg.queries, evalOracle]
  | cons x xs ih =>
    have hq : ((mapO f (x :: xs)).queries H).length =
        ((f x).queries H).length + ((mapO f xs).queries H).length := by
      change (((f x).bind fun y => (mapO f xs).bind fun ys => .ret (y :: ys)).queries H).length = _
      rw [OProg.queries_bind, OProg.queries_bind]
      simp [OProg.queries]
    have he : evalOracle H (mapO f (x :: xs)) =
        evalOracle H (f x) :: evalOracle H (mapO f xs) := by
      simp only [mapO, evalOracle_bind, evalOracle]
    rw [hq, hf x, ih.1, he, List.length_cons, List.length_cons, ih.2]
    exact ⟨by omega, rfl⟩

theorem readRowsAux_props (rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray)
    (ps : List Nat) (tbl : List (Nat × ByteArray))
    (r : Reader) (out : List (Nat × ByteArray)) (next : Reader)
    (ok : readRowsAux rowBytes zeros omitted restoreRow ps tbl r = some (out, next)) :
    out.map Prod.fst = ps ∧ ∀ x ∈ out, x.2.size = rowBytes := by
  induction ps generalizing tbl r out next with
  | nil => cases ok; exact ⟨rfl, by simp⟩
  | cons p ps ih =>
    cases hrow : rowData rowBytes zeros omitted restoreRow p tbl r with
    | none => simp [readRowsAux, hrow] at ok
    | some entry =>
      obtain ⟨row, known, reader⟩ := entry
      cases htail : readRowsAux rowBytes zeros omitted restoreRow ps known reader with
      | none => simp [readRowsAux, hrow, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [readRowsAux, hrow, htail] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨hp, hsz⟩ := ih known reader os r' htail
        have hrowSz : row.size = rowBytes := by
          unfold rowData at hrow
          cases ht : assocGet? p tbl with
          | some prev =>
            simp only [ht] at hrow
            split at hrow
            · cases hrow; assumption
            · cases hrow
          | none =>
            simp only [ht] at hrow
            split at hrow
            · simp only [bind, Option.bind] at hrow
              cases htk : r.take (rowBytes - zeros - omitted) with
              | none => simp [htk] at hrow
              | some pair =>
                simp only [htk] at hrow
                split_ifs at hrow <;> (cases hrow; assumption)
            · cases hrow
        refine ⟨by simp [hp], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrowSz
        · exact hsz x hx'

theorem assignSiblings_firsts (level : Nat) (ps : List Prefix) (tbl : List (Nat × Digest))
    (r : Reader) (out : List (Prefix × Digest)) (next : Reader)
    (ok : assignSiblings level ps tbl r = some (out, next)) :
    out.map Prod.fst = ps := by
  induction ps generalizing tbl r out next with
  | nil => cases ok; rfl
  | cons p ps ih =>
    cases hsib : siblingData level p tbl r with
    | none => simp [assignSiblings, hsib] at ok
    | some entry =>
      obtain ⟨sibling, known, reader⟩ := entry
      cases htail : assignSiblings level ps known reader with
      | none => simp [assignSiblings, hsib, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [assignSiblings, hsib, htail] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [ih known reader os r' htail]

theorem readSiblings_firsts (level : Nat) (ps : List Prefix) (r : Reader)
    (out : List (Prefix × Digest)) (next : Reader)
    (ok : readSiblings level ps r = some (out, next)) :
    out.map Prod.fst = ps := by
  obtain ⟨known, _, h⟩ := Option.bind_eq_some_iff.mp ok
  exact assignSiblings_firsts level ps known r out next h

/-! ## Query count bound -/

theorem climb_queries_le (H : ByteArray → Digest) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader),
      ((climb left level ps r).queries H).length ≤ ps.length * left
  | 0, _, _, _ => by simp [climb, OProg.queries]
  | left + 1, level, ps, r => by
    unfold climb
    rw [mapOF_eq]
    cases hs : readSiblings level ps r with
    | none => simp [OProg.queries]
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      have hlen : next.length = ps.length := by
        have := congrArg List.length (readSiblings_firsts level ps r next reader hs)
        simpa using this
      rw [OProg.queries_bind]
      have hm := evalOracle_mapO H (hashParent level) next (fun _ => by simp [hashParent, OProg.queries])
      have ih := climb_queries_le H left (level + 1)
        (evalOracle H (mapO (hashParent level) next)) reader
      rw [hm.2, hlen] at ih
      rw [hm.1, hlen]
      have : ps.length + ps.length * left = ps.length * (left + 1) := by ring
      omega

theorem openCompressed_queries_le (H : ByteArray → Digest) (depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressed depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤ ps.length * (1 + depth) := by
  unfold openCompressed
  rw [mapOF_eq]
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [OProg.queries]
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    have hlen : rows.length = ps.length := by
      have := congrArg List.length (readRowsAux_props rowBytes zeros omitted restoreRow ps [] r rows next hr).1
      simpa using this
    rw [OProg.queries_bind]
    have hm := evalOracle_mapO H hashLeaf rows (fun _ => by simp [hashLeaf, OProg.queries])
    have hc := climb_queries_le H depth 0 (evalOracle H (mapO hashLeaf rows)) next
    rw [hm.2, hlen] at hc
    rw [hm.1, hlen]
    have : ps.length + ps.length * depth = ps.length * (1 + depth) := by ring
    omega

/-! ## `runLog` replay correspondence with `Lvm6.V.climbN` / `openN` -/

/-- A climb of `n` steps starting at `level`, position `pos`, digest `cur`, along `sibs`, reaching `top`,
replays against `L` (every parent query is answered by `L`). -/
def ClimbLog (L : Log) : Nat → Nat → Nat → Digest → List Digest → Digest → Prop
  | 0, _, _, cur, [], top => cur = top
  | n + 1, level, pos, cur, s :: ss, top =>
    ∃ e, (L.find? fun x => x.1 = branchInput (pos.testBit level) cur s) = some e ∧
      ClimbLog L n (level + 1) pos e.2 ss top
  | _, _, _, _, _, _ => False

theorem ClimbLog.snoc {L : Log} :
    ∀ {n level pos cur ss mid s e},
      ClimbLog L n level pos cur ss mid →
      (L.find? fun x => x.1 = branchInput (pos.testBit (level + n)) mid s) = some e →
      ClimbLog L (n + 1) level pos cur (ss ++ [s]) e.2
  | 0, level, pos, cur, [], mid, s, e, h, he => by
    subst h
    exact ⟨e, by simpa using he, rfl⟩
  | n + 1, level, pos, cur, s₀ :: ss, mid, s, e, ⟨e₀, h0, hrest⟩, he => by
    refine ⟨e₀, h0, ClimbLog.snoc hrest ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- A reconstructed `Prefix` at depth `level` replays cleanly in `L`. -/
def PrefixOk (L : Log) (rowBytes level : Nat) (p : Prefix) : Prop :=
  p.row.size = rowBytes ∧ p.siblingsRev.length = level ∧
    ∃ e₀, (L.find? fun x => x.1 = Leaf.project p.row) = some e₀ ∧
      ClimbLog L level 0 p.position e₀.2 p.siblingsRev.reverse p.current

theorem mapO_runLog {α β : Type} (L : Log) (f : α → OProg β) :
    ∀ (xs : List α) (ys : List β),
      (mapO f xs).runLog L = some ys →
      List.Forall₂ (fun x y => (f x).runLog L = some y) xs ys
  | [], ys, h => by
    simp [mapO, OProg.runLog] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [mapO, OProg.runLog_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys', hys, hret⟩ := h
    simp [OProg.runLog] at hret
    subst hret
    exact .cons hy (mapO_runLog L f xs ys' hys)

theorem climb_runLog_ok (L : Log) (rowBytes : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader) (out : List Prefix) (r' : Reader),
      (∀ p ∈ ps, PrefixOk L rowBytes level p) →
      (climb left level ps r).runLog L = some (some (out, r')) →
      out.map Prefix.position = ps.map Prefix.position ∧
        ∀ p ∈ out, PrefixOk L rowBytes (level + left) p
  | 0, level, ps, r, out, r', hok, hrun => by
    simp [climb, OProg.runLog] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨rfl, hok⟩
  | left + 1, level, ps, r, out, r', hok, hrun => by
    unfold climb at hrun
    rw [mapOF_eq] at hrun
    cases hs : readSiblings level ps r with
    | none => simp [hs, OProg.runLog] at hrun
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      rw [hs, OProg.runLog_bind] at hrun
      obtain ⟨hashed, hmap, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      have hf := mapO_runLog L (hashParent level) next hashed hmap
      have hfirsts := readSiblings_firsts level ps r next reader hs
      have hpos : hashed.map Prefix.position = ps.map Prefix.position := by
        rw [← hfirsts, List.map_map]
        clear hrest hs hfirsts hok hmap hrun
        induction hf with
        | nil => rfl
        | cons hp _ ih =>
          simp only [hashParent, OProg.runLog, Option.bind_eq_some_iff] at hp
          obtain ⟨e, _, he⟩ := hp
          cases he
          simp [ih]
      have hnextOk : ∀ p ∈ hashed, PrefixOk L rowBytes (level + 1) p := by
        intro p hp
        have hmem : ∀ {xs : List (Prefix × Digest)} {ys : List Prefix},
            List.Forall₂ (fun x y => (hashParent level x).runLog L = some y) xs ys →
            (∀ x ∈ xs, PrefixOk L rowBytes level x.1) →
            ∀ y ∈ ys, PrefixOk L rowBytes (level + 1) y := by
          intro xs ys hfa hall y hy
          induction hfa with
          | nil => cases hy
          | cons hx hfa' ih' =>
            rename_i x₀ y₀ xs' ys'
            rcases List.mem_cons.mp hy with rfl | hy'
            · obtain ⟨hrsz, hlen, e₀, he₀, hcl⟩ := hall x₀ (by simp)
              simp only [hashParent, OProg.runLog, Option.bind_eq_some_iff] at hx
              obtain ⟨e, he, hret⟩ := hx
              cases hret
              refine ⟨hrsz, by simp [hlen], e₀, he₀, ?_⟩
              simp only [List.reverse_cons]
              exact ClimbLog.snoc hcl (by simpa using he)
            · exact ih' (fun x hx' => hall x (List.mem_cons_of_mem _ hx')) hy'
        refine hmem hf (fun x hx => hok x.1 ?_) p hp
        rw [← hfirsts]
        exact List.mem_map_of_mem hx
      obtain ⟨hpos', hok'⟩ := climb_runLog_ok L rowBytes left (level + 1) hashed reader out r' hnextOk hrest
      refine ⟨hpos'.trans hpos, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hok'

/-- **Main replay theorem for `openCompressed`**: every accepted compact batch yields
prefixes in exact query order whose leaves and Merkle paths replay in `L`. -/
theorem openCompressed_runLog_ok (L : Log) (depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader)
    (out : List Prefix) (r' : Reader)
    (hrun : (openCompressed depth rowBytes zeros omitted restoreRow ps r).runLog L = some (some (out, r'))) :
    out.map Prefix.position = ps ∧ ∀ p ∈ out, PrefixOk L rowBytes depth p := by
  unfold openCompressed at hrun
  rw [mapOF_eq] at hrun
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [hr, OProg.runLog] at hrun
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    rw [hr, OProg.runLog_bind] at hrun
    obtain ⟨heads, hmap, hclimb⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨hpos0, hsz0⟩ := readRowsAux_props rowBytes zeros omitted restoreRow ps [] r rows next hr
    have hf := mapO_runLog L hashLeaf rows heads hmap
    have hpos1 : heads.map Prefix.position = rows.map Prod.fst := by
      clear hclimb hr hpos0 hsz0 hmap hrun
      induction hf with
      | nil => rfl
      | cons hx _ ih =>
        simp only [hashLeaf, OProg.runLog, Option.bind_eq_some_iff] at hx
        obtain ⟨e, _, he⟩ := hx
        cases he
        simp [ih]
    have hok0 : ∀ p ∈ heads, PrefixOk L rowBytes 0 p := by
      have hmem : ∀ {xs : List (Nat × ByteArray)} {ys : List Prefix},
          List.Forall₂ (fun x y => (hashLeaf x).runLog L = some y) xs ys →
          (∀ x ∈ xs, x.2.size = rowBytes) →
          ∀ y ∈ ys, PrefixOk L rowBytes 0 y := by
        intro xs ys hfa hall y hy
        induction hfa with
        | nil => cases hy
        | cons hx _ ih' =>
          rcases List.mem_cons.mp hy with rfl | hy'
          · simp only [hashLeaf, OProg.runLog, Option.bind_eq_some_iff] at hx
            obtain ⟨e, he, hret⟩ := hx
            cases hret
            exact ⟨hall _ (by simp), rfl, e, he, rfl⟩
          · exact ih' (fun x hx' => hall x (List.mem_cons_of_mem _ hx')) hy'
      exact hmem hf hsz0
    obtain ⟨hpos2, hok2⟩ := climb_runLog_ok L rowBytes depth 0 heads next out r' hok0 hclimb
    exact ⟨by rw [hpos2, hpos1, hpos0], by simpa using hok2⟩

/-! ## Bridging `ClimbLog` to `climbNT` -/

theorem testBit_eq_div_mod (pos level : Nat) :
    (pos.testBit level = false ↔ (pos / 2 ^ level) % 2 = 0) := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

theorem digestAt_eq_of_extract' {b : ByteArray} {off : Nat} {d : Digest}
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

theorem climbNT_of_ClimbLog (L : Log) (raw : ByteArray) :
    ∀ (n level pos : Nat) (cur top : Digest) (sibs : List Digest) (off : Nat)
      (k : Digest → Nat → OProg Bool),
      ClimbLog L n level pos cur sibs top →
      off + 32 * n ≤ raw.size →
      (∀ j < n, raw.extract (off + 32 * j) (off + 32 * j + 32) = Lvm.digestBytes (sibs.getD j Lvm.zeroDigest)) →
      (climbNT raw n cur (pos / 2 ^ level) off k).runLog L = (k top (off + 32 * n)).runLog L
  | 0, level, pos, cur, top, sibs, off, k, hcl, _, _ => by
    cases sibs with
    | nil =>
      cases hcl
      simp [climbNT]
    | cons _ _ => exact False.elim hcl
  | n + 1, level, pos, cur, top, sibs, off, k, hcl, hsz, hex => by
    cases sibs with
    | nil => exact False.elim hcl
    | cons s ss =>
      obtain ⟨e, he, hrest⟩ := hcl
      unfold climbNT
      rw [if_neg (by omega)]
      have hex0 : raw.extract off (off + 32) = Lvm.digestBytes s := by
        simpa using hex 0 (Nat.zero_lt_succ n)
      have hd0 : Lvm.digestAt raw off = s := digestAt_eq_of_extract' (by omega) hex0
      have hq : pathQuery cur (Lvm.digestAt raw off) ((pos / 2 ^ level) % 2) =
          branchInput (pos.testBit level) cur s := by
        rw [hd0, branchInput_eq]
        cases hb : pos.testBit level
        · have h0 := (testBit_eq_div_mod pos level).mp hb
          simp [pathQuery, h0]
        · have hne : (pos / 2 ^ level) % 2 ≠ 0 := by
            intro h0
            have := (testBit_eq_div_mod pos level).mpr h0
            rw [hb] at this; cases this
          simp [pathQuery, hne]
      simp only [OProg.runLog, hq, he, Option.bind_some]
      have hdiv : (pos / 2 ^ level) / 2 = pos / 2 ^ (level + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hdiv]
      have ih := climbNT_of_ClimbLog L raw n (level + 1) pos e.2 top ss (off + 32) k hrest (by omega) (fun j hj => by
        have h1 := hex (j + 1) (Nat.succ_lt_succ hj)
        have ha : off + 32 + 32 * j = off + 32 * (j + 1) := by omega
        rw [ha]
        simpa using h1)
      have hend : off + 32 + 32 * n = off + 32 * (n + 1) := by omega
      rwa [hend] at ih

end Lvm6.CompactB
