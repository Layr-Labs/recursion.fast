import LvmWhirWeights
import MultiproofCodec
import BipartiteVReplay
import LvmLog

section BroadCompactBCodec
-- Pruned height-graded MCHG-Merkle multiproof codec for Shape B (`CompactB`).
-- Decodes deduplicated leaf rows (with L0 Subfield32 340->344 B & L2 240->256 B recovery; each batch's rows
-- start on a byte) and pruned byte-aligned MCHG sibling labels (`28/26/25/24 B` per depth `mchgBytes tree d`)
-- using flat per-level association lists and direct 69-byte internal / 349-or-261-byte leaf query construction
-- with 5-byte odd-length domain headers `hdr5`, replays all oracle queries in exact level-major order using
-- `Lvm.Bip.pathQueryMchg` / `leafQueryMchg`, and proves both a query-count bound and opening-by-opening
-- `OProg.runLog` replay equivalence with `Lvm.Bip.climbNBip`.




set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.FS Lvm6.V Lvm6.Params17BS
open Lvm.Bip (trimMchg trimDigest224 keptMchg mchgTreeHt mchgNodeId hdr5InternalTag hdr5LeafTag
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

/-- Read a `bw`-byte (`23 ≤ bw ≤ 32`) aligned MCHG truncated label at the cursor:
for `bw = 23`, bytes `0..22` followed by `9` zero bytes at indices `23..31`;
for `24 ≤ bw ≤ 32`, bytes `0..23`, then `32 - bw` zero bytes at indices `24..24+(32-bw)-1`, then the high `bw - 24` bytes
(stored contiguously as `bw` bytes on the wire). -/
@[inline] def Reader.digestBytes (r : Reader) (bw : Nat) : Option (Digest × Reader) :=
  let start := r.next / 8
  if r.next % 8 = 0 ∧ 23 ≤ bw ∧ bw ≤ 32 ∧ start + bw ≤ r.input.size then
    let a := r.input
    let arr : Array UInt8 :=
      if bw = 28 then
        #[a.get! start, a.get! (start + 1), a.get! (start + 2), a.get! (start + 3),
          a.get! (start + 4), a.get! (start + 5), a.get! (start + 6), a.get! (start + 7),
          a.get! (start + 8), a.get! (start + 9), a.get! (start + 10), a.get! (start + 11),
          a.get! (start + 12), a.get! (start + 13), a.get! (start + 14), a.get! (start + 15),
          a.get! (start + 16), a.get! (start + 17), a.get! (start + 18), a.get! (start + 19),
          a.get! (start + 20), a.get! (start + 21), a.get! (start + 22), a.get! (start + 23),
          0, 0, 0, 0,
          a.get! (start + 24), a.get! (start + 25), a.get! (start + 26), a.get! (start + 27)]
      else if bw = 26 then
        #[a.get! start, a.get! (start + 1), a.get! (start + 2), a.get! (start + 3),
          a.get! (start + 4), a.get! (start + 5), a.get! (start + 6), a.get! (start + 7),
          a.get! (start + 8), a.get! (start + 9), a.get! (start + 10), a.get! (start + 11),
          a.get! (start + 12), a.get! (start + 13), a.get! (start + 14), a.get! (start + 15),
          a.get! (start + 16), a.get! (start + 17), a.get! (start + 18), a.get! (start + 19),
          a.get! (start + 20), a.get! (start + 21), a.get! (start + 22), a.get! (start + 23),
          0, 0, 0, 0, 0, 0,
          a.get! (start + 24), a.get! (start + 25)]
      else if bw = 25 then
        #[a.get! start, a.get! (start + 1), a.get! (start + 2), a.get! (start + 3),
          a.get! (start + 4), a.get! (start + 5), a.get! (start + 6), a.get! (start + 7),
          a.get! (start + 8), a.get! (start + 9), a.get! (start + 10), a.get! (start + 11),
          a.get! (start + 12), a.get! (start + 13), a.get! (start + 14), a.get! (start + 15),
          a.get! (start + 16), a.get! (start + 17), a.get! (start + 18), a.get! (start + 19),
          a.get! (start + 20), a.get! (start + 21), a.get! (start + 22), a.get! (start + 23),
          0, 0, 0, 0, 0, 0, 0,
          a.get! (start + 24)]
      else if bw = 24 then
        #[a.get! start, a.get! (start + 1), a.get! (start + 2), a.get! (start + 3),
          a.get! (start + 4), a.get! (start + 5), a.get! (start + 6), a.get! (start + 7),
          a.get! (start + 8), a.get! (start + 9), a.get! (start + 10), a.get! (start + 11),
          a.get! (start + 12), a.get! (start + 13), a.get! (start + 14), a.get! (start + 15),
          a.get! (start + 16), a.get! (start + 17), a.get! (start + 18), a.get! (start + 19),
          a.get! (start + 20), a.get! (start + 21), a.get! (start + 22), a.get! (start + 23),
          0, 0, 0, 0, 0, 0, 0, 0]
      else if bw = 23 then
        #[a.get! start, a.get! (start + 1), a.get! (start + 2), a.get! (start + 3),
          a.get! (start + 4), a.get! (start + 5), a.get! (start + 6), a.get! (start + 7),
          a.get! (start + 8), a.get! (start + 9), a.get! (start + 10), a.get! (start + 11),
          a.get! (start + 12), a.get! (start + 13), a.get! (start + 14), a.get! (start + 15),
          a.get! (start + 16), a.get! (start + 17), a.get! (start + 18), a.get! (start + 19),
          a.get! (start + 20), a.get! (start + 21), a.get! (start + 22), 0,
          0, 0, 0, 0, 0, 0, 0, 0]
      else
        Array.ofFn fun i : Fin 32 =>
          if i.val < 24 then a.get! (start + i.val)
          else if i.val < 24 + (32 - bw) then 0
          else a.get! (start + i.val - (32 - bw))
    some (⟨arr, by unfold arr; split_ifs <;> simp⟩, { r with next := r.next + 8 * bw })
  else none

/-! ## Controls: the reader inverts byte-aligned `28/26/25/24 B` MCHG packing -/

private def ctlPayload : ByteArray := ⟨#[
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28,
  101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126,
  165]⟩

theorem digest_ctl_28 : (Reader.digestBytes ⟨ctlPayload, 0⟩ 28).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
      0, 0, 0, 0, 25, 26, 27, 28], 224) := by
  decide +kernel

theorem digest_ctl_26 : (Reader.digestBytes ⟨ctlPayload, 224⟩ 26).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 0, 0, 0, 0, 125, 126], 432) := by
  decide +kernel

theorem digest_ctl_25 : (Reader.digestBytes ⟨ctlPayload, 224⟩ 25).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 0, 0, 0, 0, 0, 125], 424) := by
  decide +kernel

theorem digest_ctl_24 : (Reader.digestBytes ⟨ctlPayload, 224⟩ 24).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 124, 0, 0, 0, 0, 0, 0, 0, 0], 416) := by
  decide +kernel

theorem digest_ctl_23 : (Reader.digestBytes ⟨ctlPayload, 224⟩ 23).map (fun p => (p.1.toList, p.2.next)) =
    some ([
      101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
      119, 120, 121, 122, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0], 408) := by
  decide +kernel

theorem take_ctl_aligned :
    (Reader.take ⟨ctlPayload, 432⟩ 1).map (fun p => (p.1.data.toList, p.2.next)) =
      some ([165], 440) := by
  decide +kernel

theorem digest_ctl_short : (Reader.digestBytes ⟨ctlPayload, 432⟩ 24).isNone = true := by decide +kernel

/-- One opening being reconstructed bottom-up. -/
structure Prefix where
  position : Nat
  row : ByteArray
  current : Digest
  siblingsRev : List Digest

def Prefix.key (level : Nat) (p : Prefix) : Nat :=
  p.position >>> level

/-- Fast 5-byte `hdr5` leaf query (`row || [hdr5LeafTag tree, u32LE(nodeId)]`). -/
@[inline] def leafInputMchg (tree p : Nat) (row : ByteArray) : ByteArray :=
  let tag := hdr5LeafTag tree
  let nid := mchgNodeId tree (mchgTreeHt tree) p
  ((((row.push tag).push (nid % 256).toUInt8).push ((nid / 256) % 256).toUInt8).push
    ((nid / 65536) % 256).toUInt8).push ((nid / 16777216) % 256).toUInt8

theorem leafInputMchg_eq (tree p : Nat) (row : ByteArray) :
    leafInputMchg tree p row = leafQueryMchg tree p row.data.toList := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [leafInputMchg, leafQueryMchg, hdr5Leaf, hdr5Bytes, u32LE, Lvm.FS.toQ,
    ByteArray.data_push, Array.toList_push, List.toList_toArray, List.append_assoc,
    List.cons_append, List.nil_append]

@[inline] def mkNode69 (L R : Digest) (z : Nat) (tag b0 b1 b2 b3 : UInt8) : ByteArray :=
  ⟨#[L[0], L[1], L[2], L[3], L[4], L[5], L[6], L[7],
     L[8], L[9], L[10], L[11], L[12], L[13], L[14], L[15],
     L[16], L[17], L[18], L[19], L[20], L[21], L[22], if z ≤ 8 then L[23] else 0,
     if z ≤ 0 then L[24] else 0, if z ≤ 1 then L[25] else 0,
     if z ≤ 2 then L[26] else 0, if z ≤ 3 then L[27] else 0,
     if z ≤ 4 then L[28] else 0, if z ≤ 5 then L[29] else 0,
     if z ≤ 6 then L[30] else 0, if z ≤ 7 then L[31] else 0,
     R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7],
     R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15],
     R[16], R[17], R[18], R[19], R[20], R[21], R[22], if z ≤ 8 then R[23] else 0,
     if z ≤ 0 then R[24] else 0, if z ≤ 1 then R[25] else 0,
     if z ≤ 2 then R[26] else 0, if z ≤ 3 then R[27] else 0,
     if z ≤ 4 then R[28] else 0, if z ≤ 5 then R[29] else 0,
     if z ≤ 6 then R[30] else 0, if z ≤ 7 then R[31] else 0,
     tag, b0, b1, b2, b3]⟩

/-- Parameterized 69-byte MCHG internal-node query (`left_trimmed(32 B) || right_trimmed(32 B) || hdr5Internal`)
using depth-width lookup `bwOf tree depth`. -/
@[inline] def branchInputMchgWith (bwOf : Nat → Nat → Nat) (tree dParent j : Nat) (bit : Bool) (cur sib : Digest) : ByteArray :=
  let z := 32 - bwOf tree (dParent + 1)
  let tag := hdr5InternalTag tree dParent
  let nid := mchgNodeId tree dParent j
  let b0 := (nid % 256).toUInt8
  let b1 := ((nid / 256) % 256).toUInt8
  let b2 := ((nid / 65536) % 256).toUInt8
  let b3 := ((nid / 16777216) % 256).toUInt8
  if bit then mkNode69 sib cur z tag b0 b1 b2 b3
  else mkNode69 cur sib z tag b0 b1 b2 b3

/-- Direct 69-byte MCHG internal-node query (3L deployed `mchgBytes`, definitionally equal to `branchInputMchgWith mchgBytes`). -/
abbrev branchInputMchg := branchInputMchgWith mchgBytes

private theorem mchgBytes_ge23 (tree d : Nat) : 23 ≤ mchgBytes tree d := by
  unfold mchgBytes
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp only [hd0, ↓reduceIte]
    by_cases ht : tree < 3
    · have hlt : (mchgBytesList.getD tree []).all (fun b => decide (23 ≤ b)) = true := by
        rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
      set row := mchgBytesList.getD tree []
      by_cases hi : d - 1 < row.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact of_decide_eq_true (List.all_eq_true.mp hlt _ (List.getElem_mem hi))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; decide
    · have hnil : mchgBytesList.getD tree [] = [] := List.getD_eq_default _ _ (by show 3 ≤ tree; omega)
      rw [hnil, List.getD_nil]; decide

private theorem trimMchg_toList_eq {bw : Nat} (hbw : 23 ≤ bw) (v : Digest) :
    (trimMchg bw v).toList =
      let z := 32 - bw
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
       v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
       v[16], v[17], v[18], v[19], v[20], v[21], v[22], if z ≤ 8 then v[23] else 0,
       if z ≤ 0 then v[24] else 0, if z ≤ 1 then v[25] else 0,
       if z ≤ 2 then v[26] else 0, if z ≤ 3 then v[27] else 0,
       if z ≤ 4 then v[28] else 0, if z ≤ 5 then v[29] else 0,
       if z ≤ 6 then v[30] else 0, if z ≤ 7 then v[31] else 0] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi32 : i < 32 := by simpa using hi
    have hnot : ¬ bw < 23 := by omega
    simp only [Vector.getElem_toList, trimMchg, Vector.getElem_ofFn, Lvm.Bip.trimMchgByte, hnot, ↓reduceIte, keptMchg]
    by_cases h23 : bw = 23
    · subst h23
      interval_cases i <;> simp
    · have h24 : 24 ≤ bw := by omega
      interval_cases i <;> simp [h23] <;> try exact if_congr (by omega) rfl rfl
      intro; omega

/-- `branchInputMchg` is `Lvm.Bip.pathQueryMchg`. -/
theorem branchInputMchg_eq (tree dParent j : Nat) (bit : Bool) (cur sib : Digest) :
    branchInputMchg tree dParent j bit cur sib =
      pathQueryMchg tree dParent j cur sib (if bit then 1 else 0) := by
  have hge := mchgBytes_ge23 tree (dParent + 1)
  cases bit <;>
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [branchInputMchg, branchInputMchgWith, mkNode69, pathQueryMchg, hdr5Internal, hdr5Bytes, u32LE,
      ite_true, ite_false, show (1 : Nat) ≠ 0 by decide, Lvm.FS.toQ, List.toList_toArray]
    rw [trimMchg_toList_eq hge, trimMchg_toList_eq hge]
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

private def rowData (rowBytes zeros omitted : Nat) (restoreRow : Nat → Nat → ByteArray → ByteArray)
    (idx p : Nat) (table : List (Nat × ByteArray)) (r : Reader) :
    Option (ByteArray × List (Nat × ByteArray) × Reader) :=
  match assocGet? p table with
  | some row => if row.size = rowBytes then some (row, table, r) else none
  | none =>
    if zeros + omitted ≤ rowBytes then do
      let (raw, next) ← r.take (rowBytes - zeros - omitted)
      let body := if zeros = 0 then raw else ByteArray.mk (Array.replicate zeros 0) ++ raw
      let row := if omitted = 0 then body else restoreRow idx p body
      if row.size = rowBytes then some (row, (p, row) :: table, next) else none
    else none

def readRowsAux (rowBytes zeros omitted : Nat) (restoreRow : Nat → Nat → ByteArray → ByteArray) :
    Nat → List Nat → List (Nat × ByteArray) → Reader → Option (List (Nat × ByteArray) × Reader)
  | _, [], _, r => some ([], r)
  | idx, p :: ps, table, r => do
    let (row, known, next) ← rowData rowBytes zeros omitted restoreRow idx p table r
    let (out, reader) ← readRowsAux rowBytes zeros omitted restoreRow (idx + 1) ps known next
    pure ((p, row) :: out, reader)

/-- Read one row at the first occurrence of its position and reuse it on repeats. -/
def readRows (rowBytes zeros omitted : Nat) (restoreRow : Nat → Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) : Option (List (Nat × ByteArray) × Reader) :=
  readRowsAux rowBytes zeros omitted restoreRow 0 ps [] r

def rememberCurrentAux (bw level : Nat) :
    List Prefix → List (Nat × Digest) → Option (List (Nat × Digest))
  | [], known => some known
  | p :: ps, known =>
    let key := p.key level
    let digest := trimMchg bw p.current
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
    let (d, next) ← r.digestBytes bw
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

def hashParentWith (bwOf : Nat → Nat → Nat) (tree ht level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInputMchgWith bwOf tree (ht - 1 - level) (p.1.position >>> (level + 1)) (p.1.position.testBit level)
    p.1.current p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

abbrev hashParent := hashParentWith mchgBytes

def climbWith (bwOf : Nat → Nat → Nat) (tree ht : Nat) : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, r))
  | left + 1, level, ps, r =>
    let bw := bwOf tree (ht - 1 - level + 1)
    match readSiblings bw level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapOF (hashParentWith bwOf tree ht level) next).bind fun hashed =>
        climbWith bwOf tree ht left (level + 1) hashed reader

abbrev climb := climbWith mchgBytes

/-- Parameterized batch opening decoder & authenticator for any MCHG byte-width table `bwOf`
(supports both 3L deployed `mchgBytes` and 2L `Schedule2L.mchgBytes` at `2^96` & `2^120`). -/
def openCompressedWith (bwOf : Nat → Nat → Nat) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) : OProg (Option (List Prefix × Reader)) :=
  match readRows rowBytes zeros omitted restoreRow ps r with
  | none => .ret none
  | some (rows, next) => (mapOF (hashLeaf tree) rows).bind fun heads => climbWith bwOf tree ht depth 0 heads next

/-- Decode and authenticate a batch of `ps` openings for tree `tree` (3L `mchgBytes`, definitionally equal to
`openCompressedWith mchgBytes`). -/
abbrev openCompressed := openCompressedWith mchgBytes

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

theorem readRowsAux_props (rowBytes zeros omitted : Nat) (restoreRow : Nat → Nat → ByteArray → ByteArray)
    (idx : Nat) (ps : List Nat) (tbl : List (Nat × ByteArray))
    (r : Reader) (out : List (Nat × ByteArray)) (next : Reader)
    (ok : readRowsAux rowBytes zeros omitted restoreRow idx ps tbl r = some (out, next)) :
    out.map Prod.fst = ps ∧ ∀ x ∈ out, x.2.size = rowBytes := by
  induction ps generalizing idx tbl r out next with
  | nil => cases ok; exact ⟨rfl, by simp⟩
  | cons p ps ih =>
    cases hrow : rowData rowBytes zeros omitted restoreRow idx p tbl r with
    | none => simp [readRowsAux, hrow] at ok
    | some entry =>
      obtain ⟨row, known, reader⟩ := entry
      cases htail : readRowsAux rowBytes zeros omitted restoreRow (idx + 1) ps known reader with
      | none => simp [readRowsAux, hrow, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [readRowsAux, hrow, htail] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨hp, hsz⟩ := ih (idx + 1) known reader os r' htail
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

theorem climbWith_queries_le (bwOf : Nat → Nat → Nat) (H : ByteArray → Digest) (tree ht : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader),
      ((climbWith bwOf tree ht left level ps r).queries H).length ≤ ps.length * left
  | 0, _, _, _ => by simp [climbWith, OProg.queries]
  | left + 1, level, ps, r => by
    unfold climbWith
    rw [mapOF_eq]
    dsimp only
    cases hs : readSiblings (bwOf tree (ht - 1 - level + 1)) level ps r with
    | none => simp [OProg.queries]
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      have hlen : next.length = ps.length := by
        have := congrArg List.length (readSiblings_firsts _ level ps r next reader hs)
        simpa using this
      rw [OProg.queries_bind]
      have hm := evalOracle_mapO H (hashParentWith bwOf tree ht level) next
        (fun _ => by simp [hashParentWith, OProg.queries])
      have ih := climbWith_queries_le bwOf H tree ht left (level + 1)
        (evalOracle H (mapO (hashParentWith bwOf tree ht level) next)) reader
      rw [hm.2, hlen] at ih
      rw [hm.1, hlen]
      have : ps.length + ps.length * left = ps.length * (left + 1) := by ring
      omega

theorem openCompressedWith_queries_le (bwOf : Nat → Nat → Nat) (H : ByteArray → Digest)
    (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressedWith bwOf tree ht depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤
      ps.length * (1 + depth) := by
  unfold openCompressedWith
  rw [mapOF_eq]
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [OProg.queries]
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    have hlen : rows.length = ps.length := by
      have := congrArg List.length (readRowsAux_props rowBytes zeros omitted restoreRow 0 ps [] r rows next hr).1
      simpa using this
    rw [OProg.queries_bind]
    have hm := evalOracle_mapO H (hashLeaf tree) rows (fun _ => by simp [hashLeaf, OProg.queries])
    have hc := climbWith_queries_le bwOf H tree ht depth 0 (evalOracle H (mapO (hashLeaf tree) rows)) next
    rw [hm.2, hlen] at hc
    rw [hm.1, hlen]
    have : ps.length + ps.length * depth = ps.length * (1 + depth) := by ring
    omega

theorem climb_queries_le (H : ByteArray → Digest) (tree ht : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader),
      ((climb tree ht left level ps r).queries H).length ≤ ps.length * left :=
  climbWith_queries_le mchgBytes H tree ht

theorem openCompressed_queries_le (H : ByteArray → Digest) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤ ps.length * (1 + depth) :=
  openCompressedWith_queries_le mchgBytes H tree ht depth rowBytes zeros omitted restoreRow ps r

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
    simp [climb, climbWith, OProg.runLog] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨rfl, hok⟩
  | left + 1, level, ps, r, out, r', hok, hrun => by
    unfold climb climbWith at hrun
    rw [mapOF_eq] at hrun
    dsimp only at hrun
    cases hs : readSiblings (mchgBytes tree (ht - 1 - level + 1)) level ps r with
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
          simp only [hashParent, hashParentWith, OProg.runLog, Option.bind_eq_some_iff] at hp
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
              simp only [hashParent, hashParentWith, OProg.runLog, Option.bind_eq_some_iff] at hx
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
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader)
    (out : List Prefix) (r' : Reader)
    (hrun : (openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).runLog L = some (some (out, r'))) :
    out.map Prefix.position = ps ∧ ∀ p ∈ out, PrefixOk L tree ht rowBytes depth p := by
  unfold openCompressed openCompressedWith at hrun
  rw [mapOF_eq] at hrun
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [hr, OProg.runLog] at hrun
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    rw [hr, OProg.runLog_bind] at hrun
    obtain ⟨heads, hmap, hclimb⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨hpos0, hsz0⟩ := readRowsAux_props rowBytes zeros omitted restoreRow 0 ps [] r rows next hr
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
end BroadCompactBCodec

section BroadCompactBOpen2L
-- Pure 2-level compact WHIR opening driver (`CompactBOpen2L`), split out of `CompactBVerify`
-- under PT-28 Scalpel #1 so 2L modules (`Lvm6Params2L`, `Lvm6Inner4*`) pull ZERO legacy 3-level
-- `ShortFrontBDef` / `Lvm6UnionB*` / `Lvm6VTwBFast` / `Pair*` imports.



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
end BroadCompactBOpen2L
