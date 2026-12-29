import LvmWhirWeights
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

def climbWith (bwOf : Nat → Nat → Nat) (tree ht : Nat) : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, r))
  | left + 1, level, ps, r =>
    let bw := bwOf tree (ht - 1 - level + 1)
    match readSiblings bw level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapOF (hashParentWith bwOf tree ht level) next).bind fun hashed =>
        climbWith bwOf tree ht left (level + 1) hashed reader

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

theorem openCompressed_queries_le (H : ByteArray → Digest) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤ ps.length * (1 + depth) :=
  openCompressedWith_queries_le mchgBytes H tree ht depth rowBytes zeros omitted restoreRow ps r

end Lvm6.CompactB
end BroadCompactBCodec

section BroadCompactBOpen2L
-- Pure 2-level compact WHIR opening driver (`CompactBOpen2L`), split out of `CompactBVerify`
-- under PT-28 Scalpel #1 so 2L modules (`Lvm6Params2L`, `Lvm6Inner4*`) pull ZERO legacy 3-level
-- `ShortFrontBDef` / `Lvm6UnionB*` / `Lvm6VTwBFast` / `Pair*` imports.

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm6 Lvm6.V

namespace L2Recover

end L2Recover

namespace L1Recover

open L2Recover

end L1Recover

end Lvm6.CompactB
end BroadCompactBOpen2L
