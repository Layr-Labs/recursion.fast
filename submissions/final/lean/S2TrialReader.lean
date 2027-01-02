import S2BitGrade
import S2Layer
import S2Recover10
import S2TrialDraw
import PackedBundle0339

/-! ## S2TrialReader: Executable 2-layer S2 PCS Verifier (`H0=24, C0=31, q0=12, f=32`; `H1=21, D1=213, q1=10, f=32`).
Honest wire-only design (`C2-WIRE-0620-CODEX.md`):
  - L0 transmits all `31` E2 columns (`496 B`), zero-padded to `32` lanes (`512 B`) for 5-round folding.
  - L1 reconstructs `P_fin` (`213` coeffs) via `S2Recover10` (`10` samples -> `-128 B` + `taggedQuery213`) BEFORE
    reading L1 leaves, then transmits `31` E2 columns (`496 B`) and reconstructs lane 31 strictly wire-only via
    zero-division XOR (`restore32`: `missing = evaluate8(x, P_fin) + foldRow(x, cs, row31 ++ [0])`). -/
namespace Packed674.S2.TrialReader2L
open RecursionFast Lvm Lvm.Bip Lvm6.CompactB Packed674 Packed674.Wire
open Packed674.S2 Packed674.S2.BitGrade2L Packed674.S2.Recover10 Packed674.S2.TrialDraw2L
set_option autoImplicit false
set_option maxRecDepth 8192

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def wordAt (buf : ByteArray) (k : Nat) : UInt64 :=
  extractBitsU64 buf k 32 + (extractBitsU64 buf (k + 32) 32 <<< 32)

def sibling (w j : Nat) (xs : Packed674.Layer.Live) (buf : ByteArray) (k : Nat) :
    Option (Digest × Packed674.Layer.Live × Nat) := do
  if let (u, h) :: rest := xs then
    if u = j then return (h, rest, k)
  guard (229 ≤ w ∧ w ≤ 248 ∧ k + w ≤ buf.size * 8)
  let a := pushU64LE ByteArray.empty (wordAt buf k)
  let b := pushU64LE a (wordAt buf (k + 64))
  let c := pushU64LE b (wordAt buf (k + 128))
  let high := extractBitsU64 buf (k + 192) (w - 192) <<< UInt64.ofNat (256 - w)
  return (Lvm.digestAt (pushU64LE c high) 0, xs, k + w)

def finish (buf : ByteArray) (k : Nat) : Option Nat := do
  let endByte := (k + 7) / 8
  guard (endByte ≤ buf.size && extractBitsU64 buf k (8 * endByte - k) == 0)
  return endByte

theorem finish_iff (buf : ByteArray) (k stop : Nat) :
    finish buf k = some stop ↔
      stop = (k + 7) / 8 ∧ stop ≤ buf.size ∧ extractBitsNat buf k (8 * stop - k) = 0 := by
  have hw : 8 * ((k + 7) / 8) - k < 64 := by omega
  have eq : extractBitsU64 buf k (8 * ((k + 7) / 8) - k) = 0 ↔
      extractBitsNat buf k (8 * ((k + 7) / 8) - k) = 0 := by
    rw [← UInt64.toNat_inj, extractBitsU64_toNat _ _ _ hw]
    rfl
  by_cases h : stop = (k + 7) / 8
  · subst stop
    simp [finish, guard, eq]; split <;> simp_all
  · simp [finish, guard, h]; split <;> simp [Ne.symm h]

/-- Canonical BitLabels Merkle multiproof verifier for `Layer2L` (`H0 = 24`, `H1 = 21`). -/
def ascend (l : Layer2L) (root : Digest) (buf : ByteArray) :
    Nat → Packed674.Layer.Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n + 1, (i, d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then finish buf k else none)
    else
      let even := i % 2 == 0
      match sibling (mchgBitWidth (l.width i)) (if even then i + 1 else i - 1) xs buf k with
      | none => .ret none
      | some (s, rest, k') =>
        .query (if even then l.pair (i / 2) d s else l.pair (i / 2) s d) fun h =>
          match Packed674.Layer.insert (i / 2) h rest with
          | none => .ret none
          | some ys => ascend l root buf n ys k'

/-- Exact base-field evaluation of the 213-coeff terminal polynomial at `x ∈ FK` (`eval213` in novel basis). -/
def roots9AndInv : Array (FK × FK) :=
  (roots16.extract 0 9).map fun r => (r, r⁻¹)

def eval354 (x : FK) (poly : Array FE2) : FE2 := Id.run do
  let mut basis : Array FK := #[1]
  let mut w := x
  for (r, ir) in roots9AndInv do
    let f := w * ir
    for j in [:min basis.size (354 - basis.size)] do
      basis := basis.push (basis[j]! * f)
    w := w * w + r * w
  let mut y : FE2 := 0
  for a in poly, v in basis do
    y := y + a.mulK v
  return y

/-- Wire-only 1-element recovery for L1 (`f = 32` lanes): reconstructs lane 31 purely from `poly` (`P_fin`),
    `cs` (5 fold pairs), `x` (`DomainLog`), and the 31 explicit wire elements (`496 B`). Zero division! -/
def restore32 (x : FK) (cs : Array (FE2 × FE2)) (poly : Array FE2) (wire : ByteArray) : Option ByteArray := do
  guard (wire.size = 496 ∧ cs.size = 5 ∧ poly.size = terminalSize)
  let row := (Array.ofFn fun i : Fin 31 => readE wire (16 * i.val)).push 0
  let missing := eval354 x poly + foldRow x cs row
  return wire ++ bytesE missing

theorem restore32_size {x : FK} {cs : Array (FE2 × FE2)} {poly : Array FE2} {wire out : ByteArray}
    (h : restore32 x cs poly wire = some out) : out.size = 512 := by
  unfold restore32 at h
  simp only [guard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, hcond, rfl⟩ := h
  split at hcond
  · rename_i ok
    simp only [ByteArray.size_append, ok.1]
    unfold bytesE
    simp [FK.toBytes]; rfl
  · cases hcond

/-- Read an honest L0 row (all `C0 = 31` elements = `496 B` on wire, zero-padded to `512 B` = 32 lanes). -/
def readRowL0 (c : Cursor) : Option (ByteArray × Cursor) := do
  guard (c.k + 496 ≤ c.pi.size)
  let wire := c.pi.extract c.k (c.k + 496)
  let full := Layer2L.first.expandPayload wire
  return (full, { c with k := c.k + 496, pending := c.pending ++ wire })

/-- Read a wire-only L1 row (`31` explicit elements = `496 B` on wire -> `restore32` reconstructs lane 31 -> `512 B`). -/
def readRowL1 (cs : Array (FE2 × FE2)) (poly : Array FE2) (x : FK) (c : Cursor) : Option (ByteArray × Cursor) := do
  guard (c.k + 496 ≤ c.pi.size)
  let wire := c.pi.extract c.k (c.k + 496)
  let full ← restore32 x cs poly wire
  return (full, { c with k := c.k + 496, pending := c.pending ++ wire })

/-- Query `DomainLog` for the 64-bit random evaluation point at `(l, p)` (`BEEPv1D<l> || (p/4)`). -/
def domainPoint (l : Layer2L) (p : Nat) : OProg FK :=
  .query (Lvm6.Balanced.DomainLog.request l.idx (p / 4)) fun d =>
    .ret ⟨(Packed674.Layer.little ⟨d.toArray⟩ (8 * (p % 4)) 8).toUInt64⟩

/-- Fold an opened 32-lane row at `x` with 5 challenges `cs` into a point-evaluation sample `(x, y)`. -/
def collectRow (cs : Array (FE2 × FE2)) (x : FK) (row : ByteArray) (rows : Array Sample) : Array Sample :=
  let vs := Array.ofFn fun i : Fin 32 => readE row (16 * i.val)
  rows.push ⟨⟨x, 0⟩, [], foldRow x cs vs⟩

/-- Open `ps` leaves of `l`, verify BitLabels `ascend` against `root`, and collect folded `(x, y)` samples. -/
def trialOpenRows (l : Layer2L) (root : Digest) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (start : Nat) : List Nat → Packed674.Layer.Live → Array Sample → Cursor →
      OProg (Option (Nat × Array Sample) × Cursor)
  | [], live, rows, c =>
    (ascend l root c.pi (l.draws * l.depth + 1) live (8 * c.path)).bind fun result =>
      match result with
      | none => .ret (none, c)
      | some stop => .ret (some (c.k - start, rows), { c with path := stop })
  | p :: ps, live, rows, c =>
    if p < l.sites then
      (domainPoint l p).bind fun x =>
        match (match l with | .first => readRowL0 c | .last => readRowL1 cs poly x c) with
        | none => .ret (none, c)
        | some (row, c') =>
          .query (l.leafQuery p row) fun d =>
            match Packed674.Layer.insert (l.leaf p) d live with
            | none => .ret (none, c')
            | some xs => trialOpenRows l root cs poly start ps xs (collectRow cs x row rows) c'
    else .ret (none, c)

/-- 5-fold (`f = 32`) seed reader: 32-byte Merkle root + 6 initial OOD samples (each with 5 fold weights). -/
def trialSeed2L (l : Layer2L) : Read (Digest × Array Sample) := do
  let cap ← takeBytes 32
  let z ← group l.seedPrice
  let mut ss := #[← sample z 5]
  for _ in [:5] do
    let d ← advance
    ss := ss.push (← sample (readE ⟨d.toArray⟩ 0) 5)
  for j in [:6] do
    let y ← field
    ss := ss.modify j fun s => { s with target := y }
  return (Vector.ofFn fun i => cap[i.val]!, ss)

/-- 5-round BEEP folding (`j = 0..4`, `f = 32`), accumulating `6 + 4 = 10` stepped samples for `Recover10`! -/
def trialFolds2L (l : Layer2L) (samples : Array Sample) (target : FE2) :
    Read (Array (FE2 × FE2) × Array Sample × FE2) := do
  let mut cs := #[]
  let mut ss := samples
  let mut t := target
  for price in l.trialPrices, j in [:5] do
    let v ← takeBytes ((10 + j) * 16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a, b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16 * i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64 + 16 * i))
    if j < 4 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (4 - j)
      let y ← field
      ss := ss.push { s with target := y }
  return (cs, ss, t)

/-- Execute PoW ticket check + `l.draws` leaf openings + BitLabels `ascend`. -/
def trialRows2L (l : Layer2L) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Read (Nat × Array Sample) := do
  let nonce ← takeBytes 8 false
  let some (ps, h) ← oracle (trialDraw l (← get).st nonce) | failure
  guard (ps.length = l.draws)
  modify fun c => { c with st := h }
  let start := (← get).k
  (show Read (Nat × Array Sample) from trialOpenRows l root cs poly start ps [] #[])

/-- Query budget for one `ascend` call is strictly bounded by `n` (at most `l.draws * l.depth + 1`). -/
theorem ascend_queries_le (l : Layer2L) (root : Digest) (buf : ByteArray)
    (n : Nat) (live : Packed674.Layer.Live) (k : Nat) (H : ByteArray → Digest) :
    ((ascend l root buf n live k).queries H).length ≤ n := by
  induction n generalizing live k with
  | zero => cases live <;> simp [ascend, OProg.queries]
  | succ n ih =>
    cases live with
    | nil => simp [ascend, OProg.queries]
    | cons hd tl =>
      obtain ⟨i, d⟩ := hd
      unfold ascend
      split
      · simp [OProg.queries]
      · dsimp only
        split
        · simp [OProg.queries]
        · rename_i s rest k' _
          simp only [OProg.queries, List.length_cons]
          split
          · simp [OProg.queries]
          · rename_i ys _
            exact Nat.succ_le_succ (ih ys k')

/-- Worst-case Merkle + DomainLog + leaf queries per layer (`L0`: `<= 313`, `L1`: `<= 231`, total `<= 544 << 16384`). -/
theorem max_layer_queries_lt_cap :
    (Layer2L.first.draws * (Layer2L.first.depth + 2) + 1) +
    (Layer2L.last.draws * (Layer2L.last.depth + 2) + 1) < 16384 := by
  decide

end Packed674.S2.TrialReader2L
