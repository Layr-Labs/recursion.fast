-- Modified by the submitting authors to update the compact encoding for two trees.
-- Pruned height-graded MCHG-Merkle multiproof codec for Shape B (`CompactB`).
-- Decodes deduplicated leaf rows (with L0 Subfield32 188->344 B and full 512 B L1; each batch's rows
-- start on a byte) and pruned bit-granular MCHG sibling labels (`mchgBits tree d` bits per depth, `248 … 224`)
-- using flat per-level association lists and direct 69-byte internal / 373-or-621-byte leaf query construction
-- with 5-byte odd-length domain headers `hdr5`, replays all oracle queries in exact level-major order using
-- `Lvm.Bip.pathQueryMchg` / `leafQueryMchg`, and proves both a query-count bound and opening-by-opening
-- `OProg.runLog` replay equivalence with `Lvm.Bip.climbNBip`.
import Lvm6VDrive
import MultiproofCodec
import BipartiteVReplay

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.FS Lvm6.V Lvm6.Params17BS
open Lvm.Bip (trimMchg clearedMchg trimMchg_getElem trimMchg_getElem_kept mchgTreeHt mchgNodeId hdr5InternalTag hdr5LeafTag
  hdr5Internal hdr5Leaf hdr5Bytes u32LE pathQueryMchg leafQueryMchg climbNBip)

/-- Bit stream reader over the compact multiproof payload. -/
structure Reader where
  input : ByteArray
  next : Nat  -- Absolute bit offset in the opening payload.

/-- The bits of the cursor's byte from the cursor on are zero (trivially true at a byte boundary). -/
def Reader.slackZero (r : Reader) : Bool :=
  r.next % 8 == 0 || r.input.get! (r.next / 8) >>> UInt8.ofNat (r.next % 8) == 0

/-- `k` bytes of `a` from index `i` on are zero (bytes past the end read as zero). -/
def zeroFrom (a : ByteArray) : Nat → Nat → Bool
  | _, 0 => true
  | i, k + 1 => if a.get! i = 0 then zeroFrom a (i + 1) k else false

/-- The rest of the payload from the cursor on is zero. -/
def Reader.restZero (r : Reader) : Bool :=
  r.slackZero && zeroFrom r.input ((r.next + 7) / 8) (r.input.size - (r.next + 7) / 8)

/-- Take `n` whole bytes, starting at the first byte boundary at or after the cursor; the bits
skipped to reach it must be zero (`slackZero`). -/
def Reader.take (r : Reader) (n : Nat) : Option (ByteArray × Reader) :=
  let start := (r.next + 7) / 8
  if start + n ≤ r.input.size ∧ r.slackZero then
    some (r.input.extract start (start + n), { r with next := 8 * (start + n) })
  else none

/-- The byte at index `i` of `a` (`0` past the end). -/
@[inline] def byteAt (a : ByteArray) (i : Nat) : UInt8 := if h : i < a.size then a[i] else 0

/-- The 8 bits of the LSB-first bit stream `a` from bit `pos` on (stream bit `k` is bit `k % 8` of byte `k / 8`). -/
@[inline] def bitByte (a : ByteArray) (pos : Nat) : UInt8 :=
  let i := pos / 8
  let o := (pos % 8).toUInt8
  if o = 0 then byteAt a i else (byteAt a i >>> o) ||| (byteAt a (i + 1) <<< (8 - o))

/-- Read a `t`-bit (`192 < t ≤ 256`) MCHG truncated label at the bit cursor: digest bytes `0..23` are the next `192`
stream bits; then bits `256 − t … 63` of the fourth (little-endian) word follow, its low `256 − t` bits being zero. Byte
`24 + k` keeps its top `8 − c` bits, `c = min 8 (256 − t − 8k)`. -/
@[inline] def Reader.digestBits (r : Reader) (t : Nat) : Option (Digest × Reader) :=
  if 192 < t ∧ t ≤ 256 ∧ r.next + t ≤ 8 * r.input.size then
    let a := r.input
    let base := r.next
    let s := 256 - t
    some (Vector.ofFn fun i : Fin 32 =>
        if i.val < 24 then bitByte a (base + 8 * i.val)
        else
          let k := i.val - 24
          let c := min 8 (s - 8 * k)
          if c = 8 then 0 else bitByte a (base + 192 + (8 * k + c - s)) <<< c.toUInt8,
      { r with next := r.next + t })
  else none

/-! ## Controls: the reader inverts the bit-granular MCHG packing (byte-aligned widths keep the byte layout) -/

private def ctlPayload : ByteArray := ⟨#[
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 30, 31,
  101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
  165]⟩

theorem digest_ctl_248 : (Reader.digestBits ⟨ctlPayload, 0⟩ 248).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
      0, 25, 26, 27, 28, 29, 30, 31], 248) := by
  decide +kernel

theorem digest_ctl_240 : (Reader.digestBits ⟨ctlPayload, 248⟩ 240).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 125, 126, 127, 128, 129, 130], 488) := by
  decide +kernel

theorem digest_ctl_232 : (Reader.digestBits ⟨ctlPayload, 248⟩ 232).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 0, 125, 126, 127, 128, 129], 480) := by
  decide +kernel

theorem digest_ctl_224 : (Reader.digestBits ⟨ctlPayload, 248⟩ 224).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 0, 0, 125, 126, 127, 128], 472) := by
  decide +kernel

/-- A nibble width: byte `25` keeps its high nibble (the low nibble of stream byte `24`), the rest is shifted by four. -/
theorem digest_ctl_244 : (Reader.digestBits ⟨ctlPayload, 0⟩ 244).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
      0, 144, 161, 177, 193, 209, 225, 241], 244) := by
  decide +kernel

/-- A label starting at a nibble offset. -/
theorem digest_ctl_off4 : (Reader.digestBits ⟨ctlPayload, 4⟩ 236).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 0, 17, 33, 49, 65, 81, 97, 113, 129, 145,
      0, 0, 16, 26, 27, 28, 29, 30], 240) := by
  decide +kernel

theorem take_ctl_aligned :
    (Reader.take ⟨ctlPayload, 488⟩ 1).map (fun p => (p.1.data.toList, p.2.next)) =
      some ([165], 496) := by
  decide +kernel

theorem digest_ctl_short : (Reader.digestBits ⟨ctlPayload, 488⟩ 232).isNone = true := by decide +kernel

/-- One opening being reconstructed bottom-up. -/
structure Prefix where
  position : Nat
  row : ByteArray
  current : Digest
  siblingsRev : List Digest

def Prefix.key (level : Nat) (p : Prefix) : Nat :=
  p.position >>> level

/-- `mchgNodeId` without `Nat.pow`: `2 ^ 29` as a literal and `2 ^ d` as a shift (`mchgNodeIdF_eq`). -/
@[inline] def mchgNodeIdF (tree d j : Nat) : Nat := tree * 536870912 + ((1 <<< d) + j)

theorem mchgNodeIdF_eq (tree d j : Nat) : mchgNodeIdF tree d j = mchgNodeId tree d j := by
  simp only [mchgNodeIdF, mchgNodeId, Nat.shiftLeft_eq, Nat.one_mul]
  norm_num

/-- Fast 5-byte `hdr5` leaf query (`0^(mchgLeafPad tree) || row || [hdr5LeafTag tree, u32LE(nodeId)]`). -/
@[inline] def leafInputMchg (tree p : Nat) (row : ByteArray) : ByteArray :=
  let tag := hdr5LeafTag tree
  let nid := mchgNodeIdF tree (mchgTreeHt tree) p
  (((((ByteArray.mk (Array.replicate (Lvm.Bip.mchgLeafPad tree) 0) ++ row).push tag).push (nid % 256).toUInt8).push ((nid / 256) % 256).toUInt8).push
    ((nid / 65536) % 256).toUInt8).push ((nid / 16777216) % 256).toUInt8

theorem leafInputMchg_eq (tree p : Nat) (row : ByteArray) :
    leafInputMchg tree p row = leafQueryMchg tree p row.data.toList := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [leafInputMchg, mchgNodeIdF_eq, leafQueryMchg, hdr5Leaf, hdr5Bytes, u32LE, Lvm.FS.toQ,
    ByteArray.data_push, Array.toList_push, List.toList_toArray, List.append_assoc,
    List.cons_append, List.nil_append, ByteArray.data_append, Array.toList_append,
    Array.toList_replicate]

/-- P1a leaf tags and frame widths. A legacy 365-byte query is outside the new Merkle bucket. -/
theorem stepHLeafFrame :
    Lvm.Bip.mchgLeafPad 0 + Lvm.Bip.mchgLeafBytes 0 + 5 = 373 ∧
    Lvm.Bip.mchgLeafPad 1 + Lvm.Bip.mchgLeafBytes 1 + 5 = 621 ∧
    Lvm.Bip.qTagLen 373 = 1 ∧ Lvm.Bip.qTagLen 621 = 1 ∧ Lvm.Bip.qTagLen 365 = 3 ∧
    (List.range 2).map (fun t =>
      whirW t * (Lvm.Bip.mchgLeafBytes t + 32 * mchgTreeHt t)) = [33480, 10944] := by decide +kernel

/-- The physical L1 row is exactly 64 words, without omitted tail bytes. -/
theorem stepHLeaf1_size (p : Nat) (row : ByteArray) (h : row.size = 512) :
    (leafInputMchg 1 p row).size = 621 := by
  rw [leafInputMchg_eq, Lvm.Bip.leafQueryMchg_size, Array.length_toList]
  change 104 + row.size + 5 = 621
  rw [h]

/-- Mask of byte `24 + k` of a `t`-bit label: its low `min 8 (256 − t − 8k)` bits cleared. -/
@[inline] def maskByte (t k : Nat) : UInt8 := (256 - 2 ^ min 8 (256 - t - 8 * k)).toUInt8

/-- `maskByte` without `Nat.pow`: for `c = min 8 (256 − t − 8k) ≤ 8`, `256 − 2^c` is `255 <<< c` below `8`
and `0` at `8` (`maskByteF_eq`). -/
@[inline] def maskByteF (t k : Nat) : UInt8 :=
  let c := min 8 (256 - t - 8 * k)
  if c < 8 then (255 : UInt8) <<< c.toUInt8 else 0

private theorem maskPow_fin : ∀ c : Fin 9,
    (256 - 2 ^ c.val : Nat).toUInt8 = if c.val < 8 then (255 : UInt8) <<< c.val.toUInt8 else 0 := by
  decide

theorem maskByteF_eq (t k : Nat) : maskByteF t k = maskByte t k := by
  have h : min 8 (256 - t - 8 * k) < 9 := by omega
  exact (maskPow_fin ⟨_, h⟩).symm

/-- `trimMchg` on `maskByteF`: bytes `0 … 23` pass through, byte `24 + k` is masked by `maskByteF t k`
(`trimMchgF_eq`). -/
def trimMchgF (t : Nat) (d : Digest) : Digest :=
  Vector.ofFn fun i : Fin 32 => if i.val < 24 then d[i] else d[i] &&& maskByteF t (i.val - 24)

theorem trimMchgF_eq (t : Nat) (d : Digest) : trimMchgF t d = trimMchg t d := by
  ext i hi
  rw [trimMchgF, Vector.getElem_ofFn]
  by_cases h : i < 24
  · rw [if_pos h, trimMchg_getElem_kept t d i hi (by simp [clearedMchg, h])]
    rfl
  · rw [if_neg h, trimMchg_getElem, maskByteF_eq]
    simp only [maskByte, clearedMchg, h, if_false]
    rfl

@[inline] def mkNode69 (L R : Digest) (t : Nat) (tag b0 b1 b2 b3 : UInt8) : ByteArray :=
  let m0 := maskByteF t 0
  let m1 := maskByteF t 1
  let m2 := maskByteF t 2
  let m3 := maskByteF t 3
  let m4 := maskByteF t 4
  let m5 := maskByteF t 5
  let m6 := maskByteF t 6
  let m7 := maskByteF t 7
  ⟨#[L[0], L[1], L[2], L[3], L[4], L[5], L[6], L[7],
     L[8], L[9], L[10], L[11], L[12], L[13], L[14], L[15],
     L[16], L[17], L[18], L[19], L[20], L[21], L[22], L[23],
     L[24] &&& m0, L[25] &&& m1, L[26] &&& m2, L[27] &&& m3,
     L[28] &&& m4, L[29] &&& m5, L[30] &&& m6, L[31] &&& m7,
     R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7],
     R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15],
     R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23],
     R[24] &&& m0, R[25] &&& m1, R[26] &&& m2, R[27] &&& m3,
     R[28] &&& m4, R[29] &&& m5, R[30] &&& m6, R[31] &&& m7,
     tag, b0, b1, b2, b3]⟩

/-- Direct 69-byte MCHG internal-node query (`left_trimmed(32 B) || right_trimmed(32 B) || hdr5Internal`). -/
@[inline] def branchInputMchg (tree dParent j : Nat) (bit : Bool) (cur sib : Digest) : ByteArray :=
  let t := mchgBits tree (dParent + 1)
  let tag := hdr5InternalTag tree dParent
  let nid := mchgNodeIdF tree dParent j
  let b0 := (nid % 256).toUInt8
  let b1 := ((nid / 256) % 256).toUInt8
  let b2 := ((nid / 65536) % 256).toUInt8
  let b3 := ((nid / 16777216) % 256).toUInt8
  if bit then mkNode69 sib cur t tag b0 b1 b2 b3
  else mkNode69 cur sib t tag b0 b1 b2 b3

private theorem trimMchg_toList_eq (t : Nat) (v : Digest) :
    (trimMchg t v).toList =
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
       v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
       v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
       v[24] &&& maskByte t 0, v[25] &&& maskByte t 1, v[26] &&& maskByte t 2, v[27] &&& maskByte t 3,
       v[28] &&& maskByte t 4, v[29] &&& maskByte t 5, v[30] &&& maskByte t 6, v[31] &&& maskByte t 7] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi32 : i < 32 := by simpa using hi
    rw [Vector.getElem_toList]
    by_cases h24 : i < 24
    · rw [trimMchg_getElem_kept t v i hi32 (by simp [clearedMchg, h24])]
      interval_cases i <;> rfl
    · rw [trimMchg_getElem]
      interval_cases i <;> simp [maskByte, clearedMchg]

/-- `branchInputMchg` is `Lvm.Bip.pathQueryMchg`. -/
theorem branchInputMchg_eq (tree dParent j : Nat) (bit : Bool) (cur sib : Digest) :
    branchInputMchg tree dParent j bit cur sib =
      pathQueryMchg tree dParent j cur sib (if bit then 1 else 0) := by
  cases bit <;>
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [branchInputMchg, mchgNodeIdF_eq, mkNode69, maskByteF_eq, pathQueryMchg, hdr5Internal, hdr5Bytes, u32LE,
      ite_true, ite_false, show (1 : Nat) ≠ 0 by decide, Lvm.FS.toQ, List.toList_toArray]
    rw [trimMchg_toList_eq, trimMchg_toList_eq]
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

def rememberCurrentAux (bw level : Nat) :
    List Prefix → List (Nat × Digest) → Option (List (Nat × Digest))
  | [], known => some known
  | p :: ps, known =>
    let key := p.key level
    let digest := trimMchgF bw p.current
    match assocGet? key known with
    | some old => if old != digest then none else rememberCurrentAux bw level ps known
    | none => rememberCurrentAux bw level ps ((key, digest) :: known)

/-- Collect all current-level `bw`-byte trimmed digests keyed by `position >>> level`, verifying consistency. -/
def rememberCurrent (bw level : Nat) (ps : List Prefix) : Option (List (Nat × Digest)) :=
  rememberCurrentAux bw level ps []

private def siblingData (bw level : Nat) (p : Prefix) (known : List (Nat × Digest))
    (r : Reader) : Option (Digest × List (Nat × Digest) × Reader) :=
  let key := p.key level ^^^ 1
  match assocGet? key known with
  | some d => some (d, known, r)
  | none => do
    let (d, next) ← r.digestBits bw
    pure (d, (key, d) :: known, next)

def assignSiblings (bw level : Nat) :
    List Prefix → List (Nat × Digest) → Reader → Option (List (Prefix × Digest) × Reader)
  | [], _, r => some ([], r)
  | p :: ps, table, r => do
    let (sibling, known, next) ← siblingData bw level p table r
    let (out, reader) ← assignSiblings bw level ps known next
    pure ((p, sibling) :: out, reader)

def readSiblings (bw level : Nat) (ps : List Prefix) (r : Reader) :
    Option (List (Prefix × Digest) × Reader) := do
  let known ← rememberCurrent bw level ps
  assignSiblings bw level ps known r

def hashLeaf (tree : Nat) (p : Nat × ByteArray) : OProg Prefix :=
  .query (leafInputMchg tree p.1 p.2) fun digest => .ret ⟨p.1, p.2, digest, []⟩

def hashParent (tree ht level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInputMchg tree (ht - 1 - level) (p.1.position >>> (level + 1)) (p.1.position.testBit level)
    p.1.current p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

def climb (tree ht : Nat) : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, r))
  | left + 1, level, ps, r =>
    let bw := mchgBits tree (ht - 1 - level + 1)
    match readSiblings bw level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapOF (hashParent tree ht level) next).bind fun hashed => climb tree ht left (level + 1) hashed reader

/-- Decode and authenticate a batch of `ps` openings for tree `tree` of height `ht`, climb depth `depth`,
leaf size `rowBytes`, `zeros` omitted leading zero bytes, and `omitted` recovered bytes per unique leaf row. -/
def openCompressed (tree ht depth rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) : OProg (Option (List Prefix × Reader)) :=
  match readRows rowBytes zeros omitted restoreRow ps r with
  | none => .ret none
  | some (rows, next) => (mapOF (hashLeaf tree) rows).bind fun heads => climb tree ht depth 0 heads next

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

theorem assignSiblings_firsts (bw level : Nat) (ps : List Prefix) (tbl : List (Nat × Digest))
    (r : Reader) (out : List (Prefix × Digest)) (next : Reader)
    (ok : assignSiblings bw level ps tbl r = some (out, next)) :
    out.map Prod.fst = ps := by
  induction ps generalizing tbl r out next with
  | nil => cases ok; rfl
  | cons p ps ih =>
    cases hsib : siblingData bw level p tbl r with
    | none => simp [assignSiblings, hsib] at ok
    | some entry =>
      obtain ⟨sibling, known, reader⟩ := entry
      cases htail : assignSiblings bw level ps known reader with
      | none => simp [assignSiblings, hsib, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [assignSiblings, hsib, htail] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [ih known reader os r' htail]

theorem readSiblings_firsts (bw level : Nat) (ps : List Prefix) (r : Reader)
    (out : List (Prefix × Digest)) (next : Reader)
    (ok : readSiblings bw level ps r = some (out, next)) :
    out.map Prod.fst = ps := by
  obtain ⟨known, _, h⟩ := Option.bind_eq_some_iff.mp ok
  exact assignSiblings_firsts bw level ps known r out next h

/-! ## Query count bound -/

theorem climb_queries_le (H : ByteArray → Digest) (tree ht : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader),
      ((climb tree ht left level ps r).queries H).length ≤ ps.length * left
  | 0, _, _, _ => by simp [climb, OProg.queries]
  | left + 1, level, ps, r => by
    unfold climb
    rw [mapOF_eq]
    dsimp only
    cases hs : readSiblings (mchgBits tree (ht - 1 - level + 1)) level ps r with
    | none => simp [OProg.queries]
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      have hlen : next.length = ps.length := by
        have := congrArg List.length (readSiblings_firsts _ level ps r next reader hs)
        simpa using this
      rw [OProg.queries_bind]
      have hm := evalOracle_mapO H (hashParent tree ht level) next (fun _ => by simp [hashParent, OProg.queries])
      have ih := climb_queries_le H tree ht left (level + 1)
        (evalOracle H (mapO (hashParent tree ht level) next)) reader
      rw [hm.2, hlen] at ih
      rw [hm.1, hlen]
      have : ps.length + ps.length * left = ps.length * (left + 1) := by ring
      omega

theorem openCompressed_queries_le (H : ByteArray → Digest) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤ ps.length * (1 + depth) := by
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
    have hm := evalOracle_mapO H (hashLeaf tree) rows (fun _ => by simp [hashLeaf, OProg.queries])
    have hc := climb_queries_le H tree ht depth 0 (evalOracle H (mapO (hashLeaf tree) rows)) next
    rw [hm.2, hlen] at hc
    rw [hm.1, hlen]
    have : ps.length + ps.length * depth = ps.length * (1 + depth) := by ring
    omega

/-! ## `runLog` replay correspondence with `Lvm.Bip.climbNBip` / `openNBip` -/

/-- An MCHG climb of `n` steps for `(tree, ht)` starting at `level`, position `pos`, digest `cur`, along `sibs`,
reaching `top`, replays against `L` (every parent query is answered by `L`). -/
def ClimbLog (L : Log) (tree ht : Nat) : Nat → Nat → Nat → Digest → List Digest → Digest → Prop
  | 0, _, _, cur, [], top => cur = top
  | n + 1, level, pos, cur, s :: ss, top =>
    ∃ e, (L.find? fun x => x.1 = branchInputMchg tree (ht - 1 - level) (pos >>> (level + 1)) (pos.testBit level) cur s) = some e ∧
      ClimbLog L tree ht n (level + 1) pos e.2 ss top
  | _, _, _, _, _, _ => False

theorem ClimbLog.snoc {L : Log} {tree ht : Nat} :
    ∀ {n level pos cur ss mid s e},
      ClimbLog L tree ht n level pos cur ss mid →
      (L.find? fun x => x.1 = branchInputMchg tree (ht - 1 - (level + n)) (pos >>> (level + n + 1)) (pos.testBit (level + n)) mid s) = some e →
      ClimbLog L tree ht (n + 1) level pos cur (ss ++ [s]) e.2
  | 0, level, pos, cur, [], mid, s, e, h, he => by
    subst h
    exact ⟨e, by simpa using he, rfl⟩
  | n + 1, level, pos, cur, s₀ :: ss, mid, s, e, ⟨e₀, h0, hrest⟩, he => by
    refine ⟨e₀, h0, ClimbLog.snoc hrest ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- A reconstructed `Prefix` at depth `level` replays cleanly in `L` under MCHG `hdr5` queries. -/
def PrefixOk (L : Log) (tree ht rowBytes level : Nat) (p : Prefix) : Prop :=
  p.row.size = rowBytes ∧ p.siblingsRev.length = level ∧
    ∃ e₀, (L.find? fun x => x.1 = leafInputMchg tree p.position p.row) = some e₀ ∧
      ClimbLog L tree ht level 0 p.position e₀.2 p.siblingsRev.reverse p.current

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

theorem climb_runLog_ok (L : Log) (tree ht rowBytes : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader) (out : List Prefix) (r' : Reader),
      (∀ p ∈ ps, PrefixOk L tree ht rowBytes level p) →
      (climb tree ht left level ps r).runLog L = some (some (out, r')) →
      out.map Prefix.position = ps.map Prefix.position ∧
        ∀ p ∈ out, PrefixOk L tree ht rowBytes (level + left) p
  | 0, level, ps, r, out, r', hok, hrun => by
    simp [climb, OProg.runLog] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨rfl, hok⟩
  | left + 1, level, ps, r, out, r', hok, hrun => by
    unfold climb at hrun
    rw [mapOF_eq] at hrun
    dsimp only at hrun
    cases hs : readSiblings (mchgBits tree (ht - 1 - level + 1)) level ps r with
    | none => simp [hs, OProg.runLog] at hrun
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      rw [hs, OProg.runLog_bind] at hrun
      obtain ⟨hashed, hmap, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      have hf := mapO_runLog L (hashParent tree ht level) next hashed hmap
      have hfirsts := readSiblings_firsts _ level ps r next reader hs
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
      have hnextOk : ∀ p ∈ hashed, PrefixOk L tree ht rowBytes (level + 1) p := by
        intro p hp
        have hmem : ∀ {xs : List (Prefix × Digest)} {ys : List Prefix},
            List.Forall₂ (fun x y => (hashParent tree ht level x).runLog L = some y) xs ys →
            (∀ x ∈ xs, PrefixOk L tree ht rowBytes level x.1) →
            ∀ y ∈ ys, PrefixOk L tree ht rowBytes (level + 1) y := by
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
      obtain ⟨hpos', hok'⟩ := climb_runLog_ok L tree ht rowBytes left (level + 1) hashed reader out r' hnextOk hrest
      refine ⟨hpos'.trans hpos, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hok'

/-- **Main replay theorem for `openCompressed`**: every accepted compact batch yields
prefixes in exact query order whose leaves and MCHG Merkle paths replay in `L`. -/
theorem openCompressed_runLog_ok (L : Log) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader)
    (out : List Prefix) (r' : Reader)
    (hrun : (openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).runLog L = some (some (out, r'))) :
    out.map Prefix.position = ps ∧ ∀ p ∈ out, PrefixOk L tree ht rowBytes depth p := by
  unfold openCompressed at hrun
  rw [mapOF_eq] at hrun
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [hr, OProg.runLog] at hrun
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    rw [hr, OProg.runLog_bind] at hrun
    obtain ⟨heads, hmap, hclimb⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨hpos0, hsz0⟩ := readRowsAux_props rowBytes zeros omitted restoreRow ps [] r rows next hr
    have hf := mapO_runLog L (hashLeaf tree) rows heads hmap
    have hpos1 : heads.map Prefix.position = rows.map Prod.fst := by
      clear hclimb hr hpos0 hsz0 hmap hrun
      induction hf with
      | nil => rfl
      | cons hx _ ih =>
        simp only [hashLeaf, OProg.runLog, Option.bind_eq_some_iff] at hx
        obtain ⟨e, _, he⟩ := hx
        cases he
        simp [ih]
    have hok0 : ∀ p ∈ heads, PrefixOk L tree ht rowBytes 0 p := by
      have hmem : ∀ {xs : List (Nat × ByteArray)} {ys : List Prefix},
          List.Forall₂ (fun x y => (hashLeaf tree x).runLog L = some y) xs ys →
          (∀ x ∈ xs, x.2.size = rowBytes) →
          ∀ y ∈ ys, PrefixOk L tree ht rowBytes 0 y := by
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
    obtain ⟨hpos2, hok2⟩ := climb_runLog_ok L tree ht rowBytes depth 0 heads next out r' hok0 hclimb
    exact ⟨by rw [hpos2, hpos1, hpos0], by simpa using hok2⟩

/-! ## Bridging `ClimbLog` to `Lvm.Bip.climbNBip` -/

theorem testBit_eq_div_mod (pos level : Nat) :
    (pos.testBit level = false ↔ (pos / 2 ^ level) % 2 = 0) := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private theorem dg_digestBytes_eq (s : Digest) : Lvm.FS.dg (Lvm.digestBytes s).data.toList = s := by
  unfold Lvm.FS.dg Lvm.digestBytes
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  have hlt : i < s.toList.length := by simpa using hi
  rw [show s.toArray.toList = s.toList from rfl, List.getElem?_eq_getElem hlt, Option.getD_some,
    Vector.getElem_toList]

theorem climbNBip_of_ClimbLog (L : Log) (raw : ByteArray) (tree ht : Nat) :
    ∀ (n level pos : Nat) (cur top : Digest) (sibs : List Digest) (off : Nat)
      (k : Digest → Nat → OProg Bool),
      ClimbLog L tree ht n level pos cur sibs top →
      off + 32 * n ≤ raw.size →
      (∀ j < n, raw.extract (off + 32 * j) (off + 32 * j + 32) = Lvm.digestBytes (sibs.getD j Lvm.zeroDigest)) →
      (climbNBip raw tree ht level n cur (pos / 2 ^ level) off k).runLog L = (k top (off + 32 * n)).runLog L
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
      rw [ite_eq_right (by omega)]
      dsimp only
      have hex0 : raw.extract off (off + 32) = Lvm.digestBytes s := by
        simpa using hex 0 (Nat.zero_lt_succ n)
      have hdiv : (pos / 2 ^ level) / 2 = pos / 2 ^ (level + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hshr : pos >>> (level + 1) = (pos / 2 ^ level) / 2 := by
        rw [Nat.shiftRight_eq_div_pow, hdiv]
      have hbit : (if pos.testBit level then 1 else 0) = (pos / 2 ^ level) % 2 := by
        cases hb : pos.testBit level
        · exact ((testBit_eq_div_mod pos level).mp hb).symm
        · have hne : (pos / 2 ^ level) % 2 ≠ 0 := fun h0 => by
            have := (testBit_eq_div_mod pos level).mpr h0; rw [hb] at this; cases this
          have hlt2 : (pos / 2 ^ level) % 2 < 2 := Nat.mod_lt _ (by decide)
          simp only [↓reduceIte]
          omega
      have hq : pathQueryMchg tree (ht - 1 - level) ((pos / 2 ^ level) / 2) cur
            (Lvm.FS.dg (raw.extract off (off + 32)).data.toList) ((pos / 2 ^ level) % 2) =
          branchInputMchg tree (ht - 1 - level) (pos >>> (level + 1)) (pos.testBit level) cur s := by
        rw [hex0, dg_digestBytes_eq, branchInputMchg_eq, hshr, hbit]
      simp only [OProg.runLog, hq, he, Option.bind_some]
      rw [hdiv]
      have ih := climbNBip_of_ClimbLog L raw tree ht n (level + 1) pos e.2 top ss (off + 32) k hrest (by omega)
        (fun j hj => by
          have h1 := hex (j + 1) (Nat.succ_lt_succ hj)
          have ha : off + 32 + 32 * j = off + 32 * (j + 1) := by omega
          rw [ha]
          simpa using h1)
      have hend : off + 32 + 32 * n = off + 32 * (n + 1) := by omega
      rwa [hend] at ih

end Lvm6.CompactB
