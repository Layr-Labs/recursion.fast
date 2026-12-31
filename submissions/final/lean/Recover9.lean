import ColumnInputs
import ColumnChain

/- Adapted from the PolyPack solver in Layr-Labs/recursion.fast a43c1c28.
   All 101 coefficients lie below index 128. The remaining basis slots
   and all four overflow slots in the existing evaluator are zero. -/
namespace Packed674.Columns14.Recover9
open RecursionFast Lvm Lvm6
set_option autoImplicit false
set_option maxRecDepth 8192

def basis9 (fs : Array FE2) : Array FE2 := Id.run do
  let mut a := #[fs[6]!]
  for j in [:3] do
    for k in [:a.size] do
      a := a.push (a[k]! * fs[j]!)
  return a.push (fs[6]! * fs[3]!)

def matrix9 (ss : Array Sample) (poly : Array FE2) : Array (Array FE2) := Id.run do
  let padded := terminalPad poly 101
  let mut rows := #[]
  for s in ss do
    let fs := factors s.z
    let rhs := s.target + evaluate7 fs 0 padded
    rows := rows.push ((basis9 fs).push rhs)
  return rows

def eliminate (rows : Array (Array FE2)) : Option (Array FE2) := do
  guard (rows.size = 9)
  let mut a := rows
  for i in [:9] do
    let mut row := a[i]!
    guard (row[i]! ≠ 0)
    let inv := row[i]!⁻¹
    for j in [i+1:10] do
      row := row.set! j (row[j]! * inv)
    a := a.set! i row
    for k in [i+1:9] do
      let mut other := a[k]!
      let x := other[i]!
      for j in [i+1:10] do
        other := other.set! j (other[j]! + x * row[j]!)
      a := a.set! k other
  let mut x : Array FE2 := Array.replicate 9 0
  for u in [:9] do
    let i := 8-u
    let mut y := (a[i]!)[9]!
    for j in [i+1:9] do
      y := y + (a[i]!)[j]! * x[j]!
    x := x.set! i y
  return x

def fill9 (ss : Array Sample) (poly : Array FE2) : Option (Array FE2) := do
  guard (poly.size = 101)
  let empty := (List.range 9).foldl (fun a i => a.set! (64+i) 0) poly
  let v ← eliminate (matrix9 ss empty)
  return (List.range 9).foldl (fun a i => a.set! (64+i) v[i]!) empty

def valAt (v : Array Digest) (j : Nat) : FE2 :=
  readE (digestBytes v[j]!) 0

def samplesAt (h : Nat) (π : Proof) (v : Array Digest) : Array Sample := Id.run do
  let mut ss : Array Sample := #[]
  for j in [:6] do
    let idx := 273+5*j
    let ws := (List.range 4).map fun i => valAt v (idx+1+i)
    ss := ss.push ⟨valAt v idx,ws,readE π (h+104+16*j)⟩
  let mut atByte := Input.highOffset 2 - 816
  let mut idx := 308
  for j in [:4] do
    let a := valAt v idx
    let b := valAt v (idx+1)
    ss := ss.mapIdx fun i s => s.step a b (readE π (atByte+64+16*i))
    atByte := atByte + (10+j)*16+8
    if j < 3 then
      let ws := (List.range (3-j)).map fun i => valAt v (idx+3+i)
      ss := ss.push ⟨valAt v (idx+2),ws,readE π atByte⟩
      atByte := atByte+16
    idx := idx+6-j
  return ss


/-- These offsets refer to the 325-query chain before any Merkle openings.
The four final rounds consume 6, 5, 4 and 2 answers. -/
theorem offsets : Transcript.schedule.length = 273 + 35 + (6+5+4+2) :=
  Transcript.lengths

def checked (ss : Array Sample) (p : Array FE2) : Option (Array FE2) := do
  let r ← fill9 ss p
  if r.size = 101 ∧ ss.size = 9 ∧
      ss.all (fun s => terminalCheck s (terminalPad r 101)) = true then
    some r
  else none

/-- Acceptance never relies on nonsingularity or uniqueness. -/
theorem checked_sound {ss : Array Sample} {p r : Array FE2}
    (h : checked ss p = some r) :
    r.size = 101 ∧ ss.size = 9 ∧ ∀ s ∈ ss, terminalCheck s (terminalPad r 101) = true := by
  simp only [checked, bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, _, ha⟩ := h
  split at ha
  · rename_i ok
    cases Option.some.inj ha
    refine ⟨ok.1, ok.2.1, ?_⟩
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hs
    exact Array.all_eq_true.mp ok.2.2 i hi
  · contradiction

/-- The selected answer covers the chain digest and all 101 coefficients. -/
def locate (tag : Digest) : Log → Option ByteArray
  | [] => none
  | (q,d)::xs => if d = tag ∧ q.size = 1648 then some q else locate tag xs

theorem locate_eq {tag : Digest} {q : ByteArray} {L : Log}
    (mem : (q,tag) ∈ L) (size : q.size = 32 + 101*16)
    (unique : ∀ a, (a,tag) ∈ L → a = q) : locate tag L = some q := by
  induction L with
  | nil => simp at mem
  | cons hd tl ih =>
    obtain ⟨a,d⟩ := hd
    rw [locate]
    split
    · rename_i h
      have hd := h.1
      subst d
      rw [unique a (by simp)]
    · rename_i h
      apply ih _ (fun b hb => unique b (List.mem_cons_of_mem _ hb))
      rcases List.mem_cons.mp mem with e|e
      · cases e
        exact False.elim (h ⟨rfl,size⟩)
      · exact e

def omitted := Input.highOffset 2 + 64*16

def splice (pi bytes : ByteArray) (n : Nat) :=
  pi.extract 0 omitted ++ bytes ++ pi.extract (omitted+n) pi.size

def unpackWith (decode : Proof → Option Proof) (h₁ : Nat) (pi : Proof) (v : Array Digest) : Option (Proof × ByteArray) := do
  guard (v.size = 325 ∧ omitted+32 ≤ pi.size)
  let expanded := splice pi (ByteArray.mk (Array.replicate 144 0)) 32
  let some logical := decode expanded | none
  let h := Input.highOffset 2
  let p := Array.ofFn fun i : Fin 101 => readE logical (h+16*i.val)
  let r ← checked (samplesAt h₁ logical v) p
  let block := (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty
  let original := splice pi block 32
  return (original,digestBytes v[324]! ++ original.extract h (h+1616))

def unpack := unpackWith Input.restore (Input.highOffset 1)

def fromLog (pi : Proof) (tag : Digest) (L : Log) : Option Proof := do
  let q ← locate tag L
  return splice pi (q.extract (32+64*16) (32+73*16)) 32

theorem savings : 101*16 - ((101-9)*16+32) = (112 : Nat) := by decide
end Packed674.Columns14.Recover9
