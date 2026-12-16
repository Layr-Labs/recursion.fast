-- Pruned 224-bit bipartite truncated Merkle multiproof codec for Shape B (`CompactB`).
-- Decodes deduplicated leaf rows (with L0 zero-lane strip; each batch's rows start on a byte) and
-- pruned 224-bit (28-byte aligned) truncated Merkle sibling labels from a byte-aligned stream using
-- flat per-level association lists, replays all tagged leaf (`Lvm.Bip.leafQ`: the 237-byte L0 projection,
-- `row ++ [0x00]` otherwise) and bipartite internal node (`pair ++ [0x01]` even / `pair ++ [0x02, 0x02]` odd)
-- oracle queries in exact level-major order using `Lvm.Bip.pathQueryBip`, and proves both a query-count
-- bound and opening-by-opening `OProg.runLog` replay equivalence with `Lvm.Bip.climbNBip`.
-- 224-bit label format after ArthurOstapenko's PR 370 (a50a449b), on our #229/H19 codec.
import TruncatedReplayB

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.FS Lvm6.V
open Lvm.Bip (trimDigest224 pathQueryBip climbNBip)

/-- Bit stream reader over the compact multiproof payload. -/
structure Reader where
  input : ByteArray
  next : Nat  -- Absolute bit offset in the opening payload.

/-- The bits of the cursor's byte from the cursor on are zero (trivially true at a byte
boundary): the unused high bits that the prover's aligned 28-byte packer leaves zero after a batch's last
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

/-- Read a 224-bit (28-byte aligned) truncated label at the cursor: bytes 0..23, then four zero
bytes (indices 24..27), then bytes 28..31 (stored contiguously as 28 bytes on the wire). -/
def Reader.digest (r : Reader) : Option (Digest × Reader) :=
  let start := r.next / 8
  if r.next % 8 = 0 ∧ start + 28 ≤ r.input.size then
    let a := r.input
    let arr : Array UInt8 := #[
      a.get! start, a.get! (start + 1), a.get! (start + 2), a.get! (start + 3),
      a.get! (start + 4), a.get! (start + 5), a.get! (start + 6), a.get! (start + 7),
      a.get! (start + 8), a.get! (start + 9), a.get! (start + 10), a.get! (start + 11),
      a.get! (start + 12), a.get! (start + 13), a.get! (start + 14), a.get! (start + 15),
      a.get! (start + 16), a.get! (start + 17), a.get! (start + 18), a.get! (start + 19),
      a.get! (start + 20), a.get! (start + 21), a.get! (start + 22), a.get! (start + 23),
      0, 0, 0, 0,
      a.get! (start + 24), a.get! (start + 25), a.get! (start + 26), a.get! (start + 27)
    ]
    some (⟨arr, by simp [arr]⟩, { r with next := r.next + 224 })
  else none

/-! ## Controls: the reader inverts the prover's aligned 224-bit (28-byte) packing -/

/-- Two 28-byte labels packed back to back, followed by the next batch's first row byte (`0xA5`). -/
private def ctlPayload : ByteArray := ⟨#[
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28,
  101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126, 127, 128,
  165]⟩

/-- The first 28-byte label (at bit 0) decodes with zero bytes at indices 24..27. -/
theorem digest_ctl_first : (Reader.digest ⟨ctlPayload, 0⟩).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
      0, 0, 0, 0, 25, 26, 27, 28], 224) := by
  decide +kernel

/-- The second 28-byte label starts aligned at bit 224 (byte 28). -/
theorem digest_ctl_second :
    (Reader.digest ⟨ctlPayload, 224⟩).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 0, 0, 125, 126, 127, 128], 448) := by
  decide +kernel

/-- After two 28-byte labels the cursor (bit 448 = byte 56) is byte-aligned and reads `0xA5`. -/
theorem take_ctl_aligned :
    (Reader.take ⟨ctlPayload, 448⟩ 1).map (fun p => (p.1.data.toList, p.2.next)) =
      some ([165], 456) := by
  decide +kernel

/-- One 28-byte label followed by two zero padding bytes. -/
private def ctlEnd : ByteArray := ⟨#[
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 0, 0]⟩

/-- After the last label, trailing zero padding bytes are accepted. -/
theorem restZero_ctl_pad : Reader.restZero ⟨ctlEnd, 224⟩ = true := by decide +kernel

/-- Negative: a nonzero byte after the last label is rejected. -/
theorem restZero_ctl_byte : Reader.restZero ⟨ctlPayload, 224⟩ = false := by decide +kernel

/-- Negative: a 28-byte label does not fit in the 1 byte remaining at bit 448. -/
theorem digest_ctl_short : (Reader.digest ⟨ctlPayload, 448⟩).isNone = true := by decide +kernel

/-- Control: `trimDigest224` forgets exactly bytes 24..27. -/
theorem trimDigest224_ctl_zero :
    trimDigest224 (((((Vector.replicate 32 (0 : UInt8)).set 24 0xFF).set 25 0xFF).set 26 0xFF).set 27 0xFF) =
      trimDigest224 (Vector.replicate 32 0) := by
  decide +kernel

/-- Negative control: byte 28 stays in the 224-bit label. -/
theorem trimDigest224_ctl_high :
    trimDigest224 ((Vector.replicate 32 (0 : UInt8)).set 28 0x01) ≠
      trimDigest224 (Vector.replicate 32 0) := by
  decide +kernel

/-- Negative control: byte 23 stays in the 224-bit label. -/
theorem trimDigest224_ctl_low :
    trimDigest224 ((Vector.replicate 32 (0 : UInt8)).set 23 0x80) ≠
      trimDigest224 (Vector.replicate 32 0) := by
  decide +kernel

/-- One opening being reconstructed bottom-up. -/
structure Prefix where
  position : Nat
  row : ByteArray
  current : Digest
  siblingsRev : List Digest

def Prefix.key (level : Nat) (p : Prefix) : Nat :=
  p.position >>> level

/-- Direct 65/66-byte bipartite parent hash input (`trimDigest224 cur || sib` or `sib || trimDigest224 cur`,
appending `[0x01]` on even `level` and `[0x02, 0x02]` on odd `level`). -/
def branchInputBip (level : Nat) (bit : Bool) (cur sib : Digest) : ByteArray :=
  if level % 2 = 0 then
    if bit then
      ⟨#[sib[0], sib[1], sib[2], sib[3], sib[4], sib[5], sib[6], sib[7],
         sib[8], sib[9], sib[10], sib[11], sib[12], sib[13], sib[14], sib[15],
         sib[16], sib[17], sib[18], sib[19], sib[20], sib[21], sib[22], sib[23],
         sib[24], sib[25], sib[26], sib[27], sib[28], sib[29], sib[30], sib[31],
         cur[0], cur[1], cur[2], cur[3], cur[4], cur[5], cur[6], cur[7],
         cur[8], cur[9], cur[10], cur[11], cur[12], cur[13], cur[14], cur[15],
         cur[16], cur[17], cur[18], cur[19], cur[20], cur[21], cur[22], cur[23],
         (0 : UInt8), (0 : UInt8), (0 : UInt8), (0 : UInt8), cur[28], cur[29], cur[30], cur[31],
         (1 : UInt8)]⟩
    else
      ⟨#[cur[0], cur[1], cur[2], cur[3], cur[4], cur[5], cur[6], cur[7],
         cur[8], cur[9], cur[10], cur[11], cur[12], cur[13], cur[14], cur[15],
         cur[16], cur[17], cur[18], cur[19], cur[20], cur[21], cur[22], cur[23],
         (0 : UInt8), (0 : UInt8), (0 : UInt8), (0 : UInt8), cur[28], cur[29], cur[30], cur[31],
         sib[0], sib[1], sib[2], sib[3], sib[4], sib[5], sib[6], sib[7],
         sib[8], sib[9], sib[10], sib[11], sib[12], sib[13], sib[14], sib[15],
         sib[16], sib[17], sib[18], sib[19], sib[20], sib[21], sib[22], sib[23],
         sib[24], sib[25], sib[26], sib[27], sib[28], sib[29], sib[30], sib[31],
         (1 : UInt8)]⟩
  else
    if bit then
      ⟨#[sib[0], sib[1], sib[2], sib[3], sib[4], sib[5], sib[6], sib[7],
         sib[8], sib[9], sib[10], sib[11], sib[12], sib[13], sib[14], sib[15],
         sib[16], sib[17], sib[18], sib[19], sib[20], sib[21], sib[22], sib[23],
         sib[24], sib[25], sib[26], sib[27], sib[28], sib[29], sib[30], sib[31],
         cur[0], cur[1], cur[2], cur[3], cur[4], cur[5], cur[6], cur[7],
         cur[8], cur[9], cur[10], cur[11], cur[12], cur[13], cur[14], cur[15],
         cur[16], cur[17], cur[18], cur[19], cur[20], cur[21], cur[22], cur[23],
         (0 : UInt8), (0 : UInt8), (0 : UInt8), (0 : UInt8), cur[28], cur[29], cur[30], cur[31],
         (2 : UInt8), (2 : UInt8)]⟩
    else
      ⟨#[cur[0], cur[1], cur[2], cur[3], cur[4], cur[5], cur[6], cur[7],
         cur[8], cur[9], cur[10], cur[11], cur[12], cur[13], cur[14], cur[15],
         cur[16], cur[17], cur[18], cur[19], cur[20], cur[21], cur[22], cur[23],
         (0 : UInt8), (0 : UInt8), (0 : UInt8), (0 : UInt8), cur[28], cur[29], cur[30], cur[31],
         sib[0], sib[1], sib[2], sib[3], sib[4], sib[5], sib[6], sib[7],
         sib[8], sib[9], sib[10], sib[11], sib[12], sib[13], sib[14], sib[15],
         sib[16], sib[17], sib[18], sib[19], sib[20], sib[21], sib[22], sib[23],
         sib[24], sib[25], sib[26], sib[27], sib[28], sib[29], sib[30], sib[31],
         (2 : UInt8), (2 : UInt8)]⟩

private theorem digest_toList_eq' (v : Digest) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
                v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
                v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
                v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31]] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi32 : i < 32 := by simpa using hi
    simp only [Vector.getElem_toList]
    interval_cases i <;> rfl

private theorem trimDigest224_toList_eq (v : Digest) :
    (trimDigest224 v).toList =
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
       v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
       v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
       0, 0, 0, 0, v[28], v[29], v[30], v[31]] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi32 : i < 32 := by simpa using hi
    simp only [Vector.getElem_toList, trimDigest224]
    interval_cases i <;> simp

/-- `branchInputBip` is `Lvm.Bip.pathQueryBip`. -/
theorem branchInputBip_eq (level : Nat) (bit : Bool) (cur sib : Digest) :
    branchInputBip level bit cur sib = pathQueryBip level cur sib (if bit then 1 else 0) := by
  by_cases hl : level % 2 = 0 <;> cases bit <;>
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [branchInputBip, pathQueryBip, hl, ite_true, ite_false, show (1 : Nat) ≠ 0 by decide,
      Lvm.FS.toQ, List.toList_toArray]
    rw [trimDigest224_toList_eq, digest_toList_eq']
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
    let digest := trimDigest224 p.current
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
  .query (Lvm.Bip.leafQ p.2.size p.2) fun digest => .ret ⟨p.1, p.2, digest, []⟩

def hashParent (level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInputBip level (p.1.position.testBit level) p.1.current p.2) fun digest =>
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

/-! ## `runLog` replay correspondence with `Lvm.Bip.climbNBip` / `openNBip` -/

/-- A bipartite climb of `n` steps starting at `level`, position `pos`, digest `cur`, along `sibs`,
reaching `top`, replays against `L` (every parent query is answered by `L`). -/
def ClimbLog (L : Log) : Nat → Nat → Nat → Digest → List Digest → Digest → Prop
  | 0, _, _, cur, [], top => cur = top
  | n + 1, level, pos, cur, s :: ss, top =>
    ∃ e, (L.find? fun x => x.1 = branchInputBip level (pos.testBit level) cur s) = some e ∧
      ClimbLog L n (level + 1) pos e.2 ss top
  | _, _, _, _, _, _ => False

theorem ClimbLog.snoc {L : Log} :
    ∀ {n level pos cur ss mid s e},
      ClimbLog L n level pos cur ss mid →
      (L.find? fun x => x.1 = branchInputBip (level + n) (pos.testBit (level + n)) mid s) = some e →
      ClimbLog L (n + 1) level pos cur (ss ++ [s]) e.2
  | 0, level, pos, cur, [], mid, s, e, h, he => by
    subst h
    exact ⟨e, by simpa using he, rfl⟩
  | n + 1, level, pos, cur, s₀ :: ss, mid, s, e, ⟨e₀, h0, hrest⟩, he => by
    refine ⟨e₀, h0, ClimbLog.snoc hrest ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- A reconstructed `Prefix` at depth `level` replays cleanly in `L` under bipartite tagged queries. -/
def PrefixOk (L : Log) (rowBytes level : Nat) (p : Prefix) : Prop :=
  p.row.size = rowBytes ∧ p.siblingsRev.length = level ∧
    ∃ e₀, (L.find? fun x => x.1 = Lvm.Bip.leafQ p.row.size p.row) = some e₀ ∧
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

/-! ## Bridging `ClimbLog` to `Lvm.Bip.climbNBip` -/

theorem testBit_eq_div_mod (pos level : Nat) :
    (pos.testBit level = false ↔ (pos / 2 ^ level) % 2 = 0) := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private theorem append_digestBytes_push1_eq_toQ (a b : Digest) :
    (Lvm.digestBytes a ++ Lvm.digestBytes b).push 1 = FS.toQ ((a.toList ++ b.toList) ++ [1]) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [Lvm.digestBytes, FS.toQ, Vector.toList, ByteArray.data_push]

private theorem append_digestBytes_push22_eq_toQ (a b : Digest) :
    ((Lvm.digestBytes a ++ Lvm.digestBytes b).push 2).push 2 =
      FS.toQ ((a.toList ++ b.toList) ++ [2, 2]) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [Lvm.digestBytes, FS.toQ, Vector.toList, ByteArray.data_push, List.append_assoc]

theorem climbNBip_of_ClimbLog (L : Log) (raw : ByteArray) :
    ∀ (n level pos : Nat) (cur top : Digest) (sibs : List Digest) (off : Nat)
      (k : Digest → Nat → OProg Bool),
      ClimbLog L n level pos cur sibs top →
      off + 32 * n ≤ raw.size →
      (∀ j < n, raw.extract (off + 32 * j) (off + 32 * j + 32) = Lvm.digestBytes (sibs.getD j Lvm.zeroDigest)) →
      (climbNBip raw level n cur (pos / 2 ^ level) off k).runLog L = (k top (off + 32 * n)).runLog L
  | 0, level, pos, cur, top, sibs, off, k, hcl, _, _ => by
    cases sibs with
    | nil =>
      cases hcl
      simp [climbNBip]
    | cons _ _ => exact False.elim hcl
  | n + 1, level, pos, cur, top, sibs, off, k, hcl, hsz, hex => by
    cases sibs with
    | nil => exact False.elim hcl
    | cons s ss =>
      obtain ⟨e, he, hrest⟩ := hcl
      unfold climbNBip
      rw [if_neg (by omega)]
      dsimp only
      have hex0 : raw.extract off (off + 32) = Lvm.digestBytes s := by
        simpa using hex 0 (Nat.zero_lt_succ n)
      have hq : (if level % 2 = 0 then
            (if (pos / 2 ^ level) % 2 = 0 then
              Lvm.digestBytes (trimDigest224 cur) ++ raw.extract off (off + 32)
            else raw.extract off (off + 32) ++ Lvm.digestBytes (trimDigest224 cur)).push 1
          else
            ((if (pos / 2 ^ level) % 2 = 0 then
              Lvm.digestBytes (trimDigest224 cur) ++ raw.extract off (off + 32)
            else raw.extract off (off + 32) ++ Lvm.digestBytes (trimDigest224 cur)).push 2).push 2) =
          branchInputBip level (pos.testBit level) cur s := by
        rw [hex0, branchInputBip_eq]
        cases hb : pos.testBit level
        · have h0 := (testBit_eq_div_mod pos level).mp hb
          by_cases hl : level % 2 = 0
          · simp only [h0, hl, ↓reduceIte, pathQueryBip, Bool.false_eq_true]
            exact append_digestBytes_push1_eq_toQ (trimDigest224 cur) s
          · simp only [h0, hl, ↓reduceIte, pathQueryBip, Bool.false_eq_true]
            exact append_digestBytes_push22_eq_toQ (trimDigest224 cur) s
        · have hne : (pos / 2 ^ level) % 2 ≠ 0 := by
            intro h0
            have := (testBit_eq_div_mod pos level).mpr h0
            rw [hb] at this; cases this
          by_cases hl : level % 2 = 0
          · simp only [hne, hl, ↓reduceIte, pathQueryBip, one_ne_zero]
            exact append_digestBytes_push1_eq_toQ s (trimDigest224 cur)
          · simp only [hne, hl, ↓reduceIte, pathQueryBip, one_ne_zero]
            exact append_digestBytes_push22_eq_toQ s (trimDigest224 cur)
      simp only [OProg.runLog, hq, he, Option.bind_some]
      have hdiv : (pos / 2 ^ level) / 2 = pos / 2 ^ (level + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hdiv]
      have ih := climbNBip_of_ClimbLog L raw n (level + 1) pos e.2 top ss (off + 32) k hrest (by omega) (fun j hj => by
        have h1 := hex (j + 1) (Nat.succ_lt_succ hj)
        have ha : off + 32 + 32 * j = off + 32 * (j + 1) := by omega
        rw [ha]
        simpa using h1)
      have hend : off + 32 + 32 * n = off + 32 * (n + 1) := by omega
      rwa [hend] at ih

end Lvm6.CompactB
