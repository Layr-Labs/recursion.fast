import MultiproofRaw
import Std.Data.HashMap

set_option autoImplicit false

namespace RecursionFast.Multiproof

structure Reader where
  input : ByteArray
  next : Nat

def Reader.take (r : Reader) (n : Nat) : Option (ByteArray × Reader) :=
  if r.next + n ≤ r.input.size then
    some (r.input.extract r.next (r.next+n), { r with next := r.next+n })
  else none

def Reader.digest (r : Reader) : Option (Digest × Reader) :=
  if r.next + 29 ≤ r.input.size then
    let digest := Vector.ofFn fun i : Fin 32 =>
      if i.val < 24 then r.input.get! (r.next + i.val)
      else if i.val < 27 then 0 else r.input.get! (r.next + (i.val - 3))
    some (digest, { r with next := r.next + 29 })
  else none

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
    (p : Nat) (table : Std.HashMap Nat ByteArray)
    (r : Reader) : Option (ByteArray × Std.HashMap Nat ByteArray × Reader) :=
  match table.get? p with
  | some row => some (row, table, r)
  | none => do
    let (raw, next) ← r.take (rowBytes - zeros - tailBytes)
    let body := if zeros = 0 then raw else ByteArray.mk (Array.replicate zeros 0) ++ raw
    let row := if tailBytes = 0 then body else body ++ fillTail p body
    if row.size = rowBytes then some (row, table.insert p row, next) else none

def readRowsAux (zeros tailBytes rowBytes : Nat) (fillTail : Nat → ByteArray → ByteArray) :
    List Nat → Std.HashMap Nat ByteArray → Reader → Option (List Opening × Reader)
  | [], _, r => some ([],r)
  | p::ps, table,r => do
    let (row, known, next) ← rowData zeros tailBytes rowBytes fillTail p table r
    let (out, reader) ← readRowsAux zeros tailBytes rowBytes fillTail ps known next
    pure (⟨p,row,[]⟩ :: out, reader)

/-- Read one row at the first occurrence of its position and reuse it on repeats. -/
def readRows (zeros tailBytes rowBytes : Nat) (fillTail : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) :
    Option (List Opening × Reader) :=
  readRowsAux zeros tailBytes rowBytes fillTail ps {} r

theorem readRowsAux_positions (zeros tailBytes rowBytes : Nat)
    (fillTail : Nat → ByteArray → ByteArray)
    (ps : List Nat) (tbl : Std.HashMap Nat ByteArray)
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
def rememberCurrent (level : Nat) (ps : List Prefix) : Option (Std.HashMap Nat Digest) := do
  let mut known : Std.HashMap Nat Digest := {}
  for p in ps do
    let key := p.key level
    let digest := Multiproof.TruncatedMerkle.trimDigest p.current
    if let some old := known.get? key then
      if old != digest then
        return ← none
    else
      known := known.insert key digest
  pure known

private def siblingData (level : Nat) (p : Prefix) (known : Std.HashMap Nat Digest)
    (r : Reader) : Option (Digest × Std.HashMap Nat Digest × Reader) :=
  let key := p.key level ^^^ 1
  match known.get? key with
  | some d => some (d, known, r)
  | none => do
    let (d, next) ← r.digest
    pure (d,known.insert key d,next)

def assignSiblings (level : Nat) :
    List Prefix → Std.HashMap Nat Digest → Reader → Option (List (Prefix × Digest) × Reader)
  | [], _, r => some ([],r)
  | p::ps, table,r => do
    let (sibling,known,next) ← siblingData level p table r
    let (out, reader) ← assignSiblings level ps known next
    pure ((p,sibling) :: out, reader)

theorem assignSiblings_firsts (level : Nat) (ps : List Prefix) (tbl : Std.HashMap Nat Digest)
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

def hashLeaf (p : Opening) : OProg Prefix :=
  .query p.row fun digest => .ret ⟨p.position, p.row, digest, []⟩

def hashParent (level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInput (p.1.position.testBit level) p.1.current p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

def climb : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, r))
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

end RecursionFast.Multiproof
