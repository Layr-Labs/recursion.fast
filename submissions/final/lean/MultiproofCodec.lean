import MultiproofRaw

set_option autoImplicit false

namespace RecursionFast.Multiproof

structure Reader where
  input : ByteArray
  next : Nat
  nib : Option UInt8 := none

def Reader.take (r : Reader) (n : Nat) : Option (ByteArray × Reader) :=
  if r.next + n ≤ r.input.size then
    some (r.input.extract r.next (r.next+n), { r with next := r.next+n })
  else none

/-- Guard: `Reader.digest`'s nibble pairing is written for `trimBits = 4`; this fails at any other width. -/
theorem reader_digest_width : Multiproof.TruncatedMerkle.trimBits = 4 := rfl

/-- Read one tag-0 label (252 bits, `trimBits = 4`): bytes 0–23 and 25–31 whole, the high nibble of byte 24.
Labels come in pairs of 63 bytes. The first takes 32 bytes, its byte 24 holding its own high nibble above the
second label's; the second takes 31 bytes (its bytes 0–23, then 25–31), with byte 24 the carried nibble. Byte 24's
low nibble is zero in both (`trimDigest`). The nibble pairing is specific to the width 4:
`reader_digest_width` stops the build at any other `trimBits`. Off the deployed path (steps 1-15 proofs are
fixed-length and carry no short labels); the prover's matching writer is `fs6::merkle::pack228_every`. -/
def Reader.digest (r : Reader) : Option (Digest × Reader) :=
  match r.nib with
  | none =>
    if h : r.next + 32 ≤ r.input.size then
      let b := r.input
      let o := r.next
      have : o + 32 ≤ b.size := h
      let shared := b[o + 24]
      let b24 := shared &&& 0xF0
      let rem := (shared &&& 0x0F) <<< 4
      let arr : Array UInt8 := #[
        b[o], b[o + 1], b[o + 2], b[o + 3], b[o + 4], b[o + 5], b[o + 6], b[o + 7],
        b[o + 8], b[o + 9], b[o + 10], b[o + 11], b[o + 12], b[o + 13], b[o + 14], b[o + 15],
        b[o + 16], b[o + 17], b[o + 18], b[o + 19], b[o + 20], b[o + 21], b[o + 22], b[o + 23],
        b24, b[o + 25], b[o + 26], b[o + 27], b[o + 28], b[o + 29], b[o + 30], b[o + 31]
      ]
      some (⟨arr, rfl⟩, { r with next := o + 32, nib := some rem })
    else none
  | some b24 =>
    if h : r.next + 31 ≤ r.input.size then
      let b := r.input
      let o := r.next
      have : o + 31 ≤ b.size := h
      let arr : Array UInt8 := #[
        b[o], b[o + 1], b[o + 2], b[o + 3], b[o + 4], b[o + 5], b[o + 6], b[o + 7],
        b[o + 8], b[o + 9], b[o + 10], b[o + 11], b[o + 12], b[o + 13], b[o + 14], b[o + 15],
        b[o + 16], b[o + 17], b[o + 18], b[o + 19], b[o + 20], b[o + 21], b[o + 22], b[o + 23],
        b24, b[o + 24], b[o + 25], b[o + 26], b[o + 27], b[o + 28], b[o + 29], b[o + 30]
      ]
      some (⟨arr, rfl⟩, { r with next := o + 31, nib := none })
    else none

private def findKeyGo {α : Type} (tbl : Array (Nat × α)) (key : Nat) :
    (i : Nat) → i ≤ tbl.size → Option α
  | 0, _ => none
  | i + 1, hi =>
    let e := tbl[i]'(by omega)
    if e.1 == key then some e.2 else findKeyGo tbl key i (by omega)

@[inline] private def findKey? {α : Type} (tbl : Array (Nat × α)) (key : Nat) : Option α :=
  findKeyGo tbl key tbl.size (Nat.le_refl _)

structure Prefix where
  position : Nat
  row : ByteArray
  current : Digest
  siblingsRev : List Digest

def Prefix.toOpening (p : Prefix) : Opening :=
  ⟨p.position, p.row, p.siblingsRev.reverse⟩

def Prefix.key (level : Nat) (p : Prefix) : Nat :=
  p.position >>> level

def bindSome {α β : Type} (p : OProg (Option α)) (f : α → OProg (Option β)) : OProg (Option β) :=
  p.bind fun outcome =>
    match outcome with
    | some v => f v
    | none => .ret none

private def rowData (zeros tailBytes rowBytes : Nat) (fillTail : Nat → ByteArray → ByteArray)
    (p : Nat) (table : Array (Nat × ByteArray))
    (r : Reader) : Option (ByteArray × Array (Nat × ByteArray) × Reader) :=
  match findKey? table p with
  | some row => some (row, table, r)
  | none => do
    let (raw, next) ← r.take (rowBytes - zeros - tailBytes)
    let body := if zeros = 0 then raw else ByteArray.mk (Array.replicate zeros 0) ++ raw
    let row := if tailBytes = 0 then body else body ++ fillTail p body
    if row.size = rowBytes then some (row, table.push (p, row), next) else none

def readRowsAux (zeros tailBytes rowBytes : Nat) (fillTail : Nat → ByteArray → ByteArray) :
    List Nat → Array (Nat × ByteArray) → Reader → Option (List Opening × Reader)
  | [], _, r => some ([],r)
  | p::ps, table,r => do
    let (row, known, next) ← rowData zeros tailBytes rowBytes fillTail p table r
    let (out, reader) ← readRowsAux zeros tailBytes rowBytes fillTail ps known next
    pure (⟨p,row,[]⟩ :: out, reader)

/-- Read one row at the first occurrence of its position and reuse it on repeats. -/
def readRows (zeros tailBytes rowBytes : Nat) (fillTail : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) :
    Option (List Opening × Reader) :=
  readRowsAux zeros tailBytes rowBytes fillTail ps (Array.mkEmpty ps.length) r

theorem readRowsAux_positions (zeros tailBytes rowBytes : Nat)
    (fillTail : Nat → ByteArray → ByteArray)
    (ps : List Nat) (tbl : Array (Nat × ByteArray))
    (r : Reader) (out : List Opening) (next : Reader)
    (ok : readRowsAux zeros tailBytes rowBytes fillTail ps tbl r = some (out,next)) :
    out.map Opening.position = ps := by
  induction ps generalizing tbl r out next with
  | nil => cases ok; rfl
  | cons p ps ih =>
    cases hrow : rowData zeros tailBytes rowBytes fillTail p tbl r with
    | none => simp [readRowsAux, hrow] at ok
    | some entry =>
      obtain ⟨row, known, reader⟩ := entry
      cases htail : readRowsAux zeros tailBytes rowBytes fillTail ps known reader with
      | none => simp [readRowsAux, hrow, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [readRowsAux, hrow, htail] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp only [List.map_cons, ih _ _ _ _ htail]

/-- When a position has been queried more than once, its current digests must agree. -/
def rememberCurrent (level : Nat) (ps : List Prefix) : Option (Array (Nat × Digest)) := do
  let mut known : Array (Nat × Digest) := Array.mkEmpty (ps.length * 2)
  for p in ps do
    let key := p.key level
    let digest := Multiproof.TruncatedMerkle.trimDigest p.current
    if let some old := findKey? known key then
      if old != digest then
        return ← none
    else
      known := known.push (key, digest)
  pure known

private def siblingData (level : Nat) (p : Prefix) (known : Array (Nat × Digest))
    (r : Reader) : Option (Digest × Array (Nat × Digest) × Reader) :=
  let key := p.key level ^^^ 1
  match findKey? known key with
  | some d => some (d, known, r)
  | none => do
    let (d, next) ← r.digest
    pure (d, known.push (key, d), next)

def assignSiblings (level : Nat) :
    List Prefix → Array (Nat × Digest) → Reader → Option (List (Prefix × Digest) × Reader)
  | [], _, r => some ([],r)
  | p::ps, table,r => do
    let (sibling,known,next) ← siblingData level p table r
    let (out, reader) ← assignSiblings level ps known next
    pure ((p,sibling) :: out, reader)

theorem assignSiblings_firsts (level : Nat) (ps : List Prefix) (tbl : Array (Nat × Digest))
    (r : Reader) (out : List (Prefix × Digest)) (next : Reader)
    (ok : assignSiblings level ps tbl r = some (out,next)) :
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
        obtain ⟨rfl,rfl⟩ := ok
        simp only [List.map_cons, ih _ _ _ _ htail]

/-- Gather siblings for a layer in opening order. A sibling already computed
in this layer or read from the arena is reused. -/
def readSiblings (level : Nat) (ps : List Prefix) (r : Reader) :
    Option (List (Prefix × Digest) × Reader) := do
  let known ← rememberCurrent level ps
  assignSiblings level ps known r

theorem readSiblings_firsts (level : Nat) (ps : List Prefix) (r : Reader)
    (out : List (Prefix × Digest)) (next : Reader)
    (ok : readSiblings level ps r = some (out,next)) :
    out.map Prod.fst = ps := by
  obtain ⟨known, _, success⟩ := Option.bind_eq_some_iff.mp ok
  exact assignSiblings_firsts level ps known r out next success

/-- Direct 64-byte Merkle node input without intermediate list allocations. -/
def branchInputFast (odd : Bool) (current sibling : Digest) : ByteArray :=
  if odd then
    ⟨#[sibling[0], sibling[1], sibling[2], sibling[3], sibling[4], sibling[5], sibling[6], sibling[7],
       sibling[8], sibling[9], sibling[10], sibling[11], sibling[12], sibling[13], sibling[14], sibling[15],
       sibling[16], sibling[17], sibling[18], sibling[19], sibling[20], sibling[21], sibling[22], sibling[23],
       sibling[24], sibling[25], sibling[26], sibling[27], sibling[28], sibling[29], sibling[30], sibling[31],
       current[0], current[1], current[2], current[3], current[4], current[5], current[6], current[7],
       current[8], current[9], current[10], current[11], current[12], current[13], current[14], current[15],
       current[16], current[17], current[18], current[19], current[20], current[21], current[22], current[23],
       Multiproof.TruncatedMerkle.trimByte current[24], current[25], current[26], current[27], current[28], current[29], current[30], current[31]]⟩
  else
    ⟨#[current[0], current[1], current[2], current[3], current[4], current[5], current[6], current[7],
       current[8], current[9], current[10], current[11], current[12], current[13], current[14], current[15],
       current[16], current[17], current[18], current[19], current[20], current[21], current[22], current[23],
       Multiproof.TruncatedMerkle.trimByte current[24], current[25], current[26], current[27], current[28], current[29], current[30], current[31],
       sibling[0], sibling[1], sibling[2], sibling[3], sibling[4], sibling[5], sibling[6], sibling[7],
       sibling[8], sibling[9], sibling[10], sibling[11], sibling[12], sibling[13], sibling[14], sibling[15],
       sibling[16], sibling[17], sibling[18], sibling[19], sibling[20], sibling[21], sibling[22], sibling[23],
       sibling[24], sibling[25], sibling[26], sibling[27], sibling[28], sibling[29], sibling[30], sibling[31]]⟩

private theorem digest_toList_eq (v : Digest) :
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

private theorem trimDigest_toList_eq (v : Digest) :
    (Multiproof.TruncatedMerkle.trimDigest v).toList =
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
       v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
       v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
       Multiproof.TruncatedMerkle.trimByte v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31]] := by
  rw [digest_toList_eq]
  simp [Multiproof.TruncatedMerkle.trimDigest, Vector.getElem_set]

theorem branchInputFast_eq (odd : Bool) (current sibling : Digest) :
    branchInputFast odd current sibling = branchInput odd current sibling := by
  cases odd
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [branchInputFast, branchInput, Lvm.FS.pathQuery, Bool.toNat_false, ite_true, Lvm.FS.toQ,
      List.toList_toArray]
    rw [trimDigest_toList_eq, digest_toList_eq]
    rfl
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [branchInputFast, branchInput, Lvm.FS.pathQuery, Bool.toNat_true, show (1 : Nat) ≠ 0 by decide,
      ite_false, Lvm.FS.toQ, List.toList_toArray]
    rw [trimDigest_toList_eq, digest_toList_eq]
    rfl

def hashLeaf (p : Opening) : OProg Prefix :=
  .query p.row fun digest => .ret ⟨p.position, p.row, digest, []⟩

def hashParent (level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInputFast (p.1.position.testBit level) p.1.current p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

def climb : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, { r with nib := none }))
  | left+1, level, ps, r =>
    match readSiblings level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapO (hashParent level) next).bind fun hashed => climb left (level+1) hashed reader

/-- Follow a compressed opening batch to its cap. The result includes the
original row and path bytes, for the decision procedure inside the verifier. -/
def openCompressed (depth zeros tailBytes rowBytes : Nat) (fillTail : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) :
    OProg (Option (List Prefix × Reader)) :=
  match readRows zeros tailBytes rowBytes fillTail ps r with
  | none => .ret none
  | some (rows, next) => (mapO hashLeaf rows).bind fun heads => climb depth 0 heads next

/-! ### Controls for `Reader.digest` -/

private def ctlInput : ByteArray := ⟨(Array.range 63).map fun i => i.toUInt8⟩

/-- Positive: a 63-byte pair reads as two labels, the shared byte `24` split into the two high nibbles. -/
theorem ctl_reader_pair :
    ((ctlInput.size, (Reader.digest ⟨ctlInput, 0, none⟩).map fun p => (p.1.toList, p.2.next)) =
      (63, some ((List.range 24).map Nat.toUInt8 ++ [0x10] ++ (List.range' 25 7).map Nat.toUInt8, 32))) ∧
    ((Reader.digest ⟨ctlInput, 0, none⟩).bind fun p => (Reader.digest p.2).map fun q => (q.1.toList, q.2.next)) =
      some ((List.range' 32 24).map Nat.toUInt8 ++ [0x80] ++ (List.range' 56 7).map Nat.toUInt8, 63) := by
  decide +kernel

/-- Negative: 62 bytes do not hold a pair. -/
theorem ctl_reader_short :
    ((Reader.digest ⟨ctlInput.extract 0 62, 0, none⟩).bind fun p => Reader.digest p.2).isNone = true := by
  decide +kernel

end RecursionFast.Multiproof
