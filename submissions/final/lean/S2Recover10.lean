import PackedBundle0301
import LvmLog

/-! ## S2Recover10: 10-coefficient recovery on the 213-coeff terminal polynomial (`D1 = 213 < 256`).
Omitted indices are `64..73` (saving `10*16 - 32 = 128 B` via a 32-byte commitment tag). -/
namespace Packed674.S2.Recover10
open RecursionFast Lvm Lvm6 Packed674
set_option autoImplicit false
set_option maxRecDepth 8192

def terminalSize : Nat := 354
def omittedOffset : Nat := 64
def omittedCount : Nat := 10
def tagQuerySize : Nat := 32 + terminalSize * 16

def terminalPad512 (poly : Array FE2) : Array FE2 :=
  poly ++ Array.replicate (512 - poly.size) 0

def evaluate9 (fs : Array FE2) (skip : Nat) (poly : Array FE2) : FE2 :=
  evalTree fs skip (terminalPad512 poly) 9 0 512

def terminalCheck354 (s : Sample) (poly : Array FE2) : Bool :=
  let fs := factors s.z
  s.weights.isEmpty && s.target == evaluate9 fs 0 poly

/-- Novel-basis evaluations at indices `64..73` (`64 + j` for `j ∈ 0..9`). -/
def basis10 (fs : Array FE2) : Array FE2 := Id.run do
  let mut a := #[fs[6]!]
  for j in [:3] do
    for k in [:a.size] do
      a := a.push (a[k]! * fs[j]!)
  let t8 := fs[6]! * fs[3]!
  return (a.push t8).push (t8 * fs[0]!)

def matrix10 (ss : Array Sample) (poly : Array FE2) : Array (Array FE2) := Id.run do
  let padded := terminalPad512 poly
  let mut rows := #[]
  for s in ss do
    let fs := factors s.z
    let rhs := s.target + evalTree fs 0 padded 9 0 512
    rows := rows.push ((basis10 fs).push rhs)
  return rows

/-- Gauss-Jordan / Gaussian elimination with row pivoting on a 10x11 augmented matrix over `FE2`. -/
def eliminate10 (rows : Array (Array FE2)) : Option (Array FE2) := do
  guard (rows.size = 10)
  let mut a := rows
  for i in [:10] do
    let mut piv := i
    while piv < 10 && (a[piv]!)[i]! == 0 do
      piv := piv + 1
    guard (piv < 10)
    if piv ≠ i then
      let tmp := a[i]!
      a := a.set! i a[piv]!
      a := a.set! piv tmp
    let mut row := a[i]!
    guard (row[i]! ≠ 0)
    let inv := row[i]!⁻¹
    for j in [i+1:11] do
      row := row.set! j (row[j]! * inv)
    a := a.set! i row
    for k in [i+1:10] do
      let mut other := a[k]!
      let x := other[i]!
      if x ≠ 0 then
        for j in [i+1:11] do
          other := other.set! j (other[j]! + x * row[j]!)
        a := a.set! k other
  let mut x : Array FE2 := Array.replicate 10 0
  for u in [:10] do
    let i := 9 - u
    let mut y := (a[i]!)[10]!
    for j in [i+1:10] do
      y := y + (a[i]!)[j]! * x[j]!
    x := x.set! i y
  return x

def fill10 (ss : Array Sample) (poly : Array FE2) : Option (Array FE2) := do
  guard (poly.size = terminalSize)
  let empty := (List.range omittedCount).foldl (fun a i => a.set! (omittedOffset + i) 0) poly
  let v ← eliminate10 (matrix10 ss empty)
  return (List.range omittedCount).foldl (fun a i => a.set! (omittedOffset + i) v[i]!) empty

def checked (ss : Array Sample) (p : Array FE2) : Option (Array FE2) := do
  let r ← fill10 ss p
  if r.size = terminalSize ∧ ss.size = omittedCount ∧
      ss.all (fun s => terminalCheck354 s r) = true then
    some r
  else none

/-- Acceptance never relies on nonsingularity or uniqueness of elimination. -/
theorem checked_sound {ss : Array Sample} {p r : Array FE2}
    (h : checked ss p = some r) :
    r.size = terminalSize ∧ ss.size = omittedCount ∧
      ∀ s ∈ ss, terminalCheck354 s r = true := by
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

/-- The selected commitment query covers the chain digest (32 B) and all 213 coefficients (3,408 B). -/
def locate (tag : Digest) : Log → Option ByteArray
  | [] => none
  | (q, d) :: xs => if d = tag ∧ q.size = tagQuerySize then some q else locate tag xs

theorem locate_eq {tag : Digest} {q : ByteArray} {L : Log}
    (mem : (q, tag) ∈ L) (size : q.size = tagQuerySize)
    (unique : ∀ a, (a, tag) ∈ L → a = q) : locate tag L = some q := by
  induction L with
  | nil => simp at mem
  | cons hd tl ih =>
    obtain ⟨a, d⟩ := hd
    rw [locate]
    split
    · rename_i h
      have hd := h.1
      subst d
      rw [unique a (by simp)]
    · rename_i h
      apply ih _ (fun b hb => unique b (List.mem_cons_of_mem _ hb))
      rcases List.mem_cons.mp mem with e | e
      · cases e
        exact False.elim (h ⟨rfl, size⟩)
      · exact e

/-- Exact tagged commitment query: `q` is `32 + 213 * 16 = 3,440 B` and must answer `tag`. -/
def taggedQuery354 (q tag : ByteArray) : OProg (Option Digest) :=
  .query q fun d => .ret (if q.size = tagQuerySize ∧ digestBytes d = tag then some d else none)

theorem taggedQuery354_log {q tag : ByteArray} {L : Log} {d : Digest}
    (h : (taggedQuery354 q tag).runLog L = some (some d)) :
    (q, d) ∈ L ∧ q.size = tagQuerySize ∧ digestBytes d = tag := by
  unfold taggedQuery354 at h
  simp only [OProg.runLog] at h
  cases hf : List.find? (fun e => decide (e.1 = q)) L with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.bind_some, Option.some.injEq] at h
    split at h
    · rename_i ok
      cases h
      have hmem := List.mem_of_find?_eq_some hf
      have heq : e.1 = q := of_decide_eq_true (List.find?_some (p := fun (x : ByteArray × Digest) => decide (x.1 = q)) hf)
      have hp : (q, e.2) = e := by cases e; simp_all
      exact ⟨hp ▸ hmem, ok.1, ok.2⟩
    · cases h

theorem savings : terminalSize * 16 - ((terminalSize - omittedCount) * 16 + 32) = (128 : Nat) := by
  decide

end Packed674.S2.Recover10
