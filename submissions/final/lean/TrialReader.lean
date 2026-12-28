import BitGrade
import ColumnSubmission
import Recover9

/- Executable differential reader for the shortened 15/12/9 trial. The
scored entry keeps its original domain parameters. The reader reconstructs the
terminal polynomial from its own samples before asking the commitment query. -/
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.Bip Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxRecDepth 8192

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def sites : Layer → Nat | .first => 15204352 | .middle => 3801088 | .last => 2752512
def depth : Layer → Nat | .first => 24 | _ => 22
def queries : Layer → Nat | .first => 15 | .middle => 12 | .last => 9
def ticket : Layer → Nat | .first => 4902385640642 | .middle => 5553547296460 | .last => 4780808441939

def deep (l : Layer) := 2 * (sites l) - 2 ^ (depth l)
def leaf (l : Layer) (p : Nat) :=
  if p < (deep l) then 2 ^ (depth l) + p else (sites l) + p - (deep l)

def width (l : Layer) (id : Nat) : Nat :=
  let d := id.log2
  let r := (depth l) - d
  if d = 0 then 32 else BitGrade.grade l.idx r

theorem width_ok (l : Layer) (i : Nat) :
    (4 ≤ width l i ∧ width l i < 23) ∨ width l i = 31 ∨ width l i = 32 := by
  unfold width
  dsimp only
  split
  · exact .inr (.inr rfl)
  · exact (BitGrade.range _ _).imp_right Or.inl

def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ (sites l) then 160 else 128
  ⟨(hdr5Bytes (tag + mchgDropBits (width l id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

def pair (l : Layer) (id : Nat) (a b : Digest) : ByteArray :=
  let w := width l (2 * id)
  ByteArray.mk (trimMchg w a).toArray ++ ByteArray.mk (trimMchg w b).toArray ++ header l id

open Layer (Live little)
open Lvm6.CompactB
def wordAt (buf : ByteArray) (k : Nat) :=
  extractBitsU64 buf k 32 + (extractBitsU64 buf (k+32) 32 <<< 32)

def sibling (w j : Nat) (xs : Layer.Live) (buf : ByteArray) (k : Nat) :
    Option (Digest × Layer.Live × Nat) := do
  if let (u,h) :: rest := xs then
    if u = j then return (h,rest,k)
  guard (229 ≤ w ∧ w ≤ 248 ∧ k+w ≤ buf.size*8)
  let a := pushU64LE ByteArray.empty (wordAt buf k)
  let b := pushU64LE a (wordAt buf (k+64))
  let c := pushU64LE b (wordAt buf (k+128))
  let high := extractBitsU64 buf (k+192) (w-192) <<< UInt64.ofNat (256-w)
  return (Lvm.digestAt (pushU64LE c high) 0,xs,k+w)

def finish (buf : ByteArray) (k : Nat) : Option Nat := do
  let endByte := (k+7)/8
  guard (endByte ≤ buf.size && extractBitsU64 buf k (8*endByte-k) == 0)
  return endByte

/-- The layer ends at the next byte boundary and all unused bits must be zero. -/
theorem finish_iff (buf : ByteArray) (k stop : Nat) :
    finish buf k = some stop ↔
      stop = (k+7)/8 ∧ stop ≤ buf.size ∧ extractBitsNat buf k (8*stop-k) = 0 := by
  have hw : 8*((k+7)/8)-k < 64 := by omega
  have eq : extractBitsU64 buf k (8*((k+7)/8)-k) = 0 ↔
      extractBitsNat buf k (8*((k+7)/8)-k) = 0 := by
    rw [← UInt64.toNat_inj, extractBitsU64_toNat _ _ _ hw]
    rfl
  by_cases h : stop = (k+7)/8
  · subst stop
    simp [finish, guard, eq]; split <;> simp_all
  · simp [finish, guard, h]; split <;> simp [Ne.symm h]

def ascend (l : Layer) (root : Digest) (buf : ByteArray) :
    Nat → Layer.Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n+1, (i,d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then finish buf k else none)
    else
      let even := i % 2 == 0
      match sibling (mchgBitWidth (width l i)) (if even then i+1 else i-1) xs buf k with
      | none => .ret none
      | some (s,rest,k') =>
        .query (if even then pair l (i/2) d s else pair l (i/2) s d) fun h =>
          match Layer.insert (i/2) h rest with
          | none => .ret none
          | some ys => ascend l root buf n ys k'

def positions (l : Layer) (a : ByteArray) (n : Nat) : List Nat :=
  (List.range n).map fun j => (little a (5*j) 5 % 2^40) * (sites l) / 2^40

def morePositions (l : Layer) : Nat → Digest → List Nat → OProg (List Nat × Digest)
  | 0, d, ps => .ret (ps.take (queries l),d)
  | n+1, d, ps => .query ⟨d.toArray⟩ fun h =>
    morePositions l n h (ps ++ positions l ⟨h.toArray⟩ 6)

def trialDraw (l : Layer) (st : Digest) (nonce : ByteArray) : OProg (Option (List Nat × Digest)) :=
  if nonce.size = 8 then
    .query (ByteArray.mk st.toArray ++ nonce) fun d =>
      let a := ByteArray.mk d.toArray
      if little a 16 8 < (ticket l) then
        let first := a.extract 0 16 ++ a.extract 24 32
        (morePositions l (if l == .last then 1 else 2) d (positions l first 4)).bind fun r => .ret (some r)
      else .ret none
  else .ret none

def seedPrice : Layer → Nat | .first => 47485 | .middle => 1144 | .last => 20

def trialSeed (l : Layer) : Read (Digest × Array Sample) := do
  let cap ← takeBytes 32
  let z ← group (seedPrice l)
  let mut ss := #[← sample z 4]
  for _ in [:5] do
    let d ← advance
    ss := ss.push (← sample (readE ⟨d.toArray⟩ 0) 4)
  for j in [:6] do
    let y ← field
    ss := ss.modify j fun s => {s with target := y}
  return (Vector.ofFn fun i => cap[i.val]!, ss)

def trialPrices : Layer → Array Nat
  | .first => #[125248,113614,103720,47820]
  | .middle => #[2334,2428,2530,1495]
  | .last => #[33,39,48,40]

def trialFolds (l : Layer) (samples : Array Sample) (target : FE2) :
    Read (Array (FE2 × FE2) × Array Sample × FE2) := do
  let mut cs := #[]
  let mut ss := samples
  let mut t := target
  for price in trialPrices l, j in [:4] do
    let v ← takeBytes ((10+j)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if j < 3 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
  return (cs,ss,t)

def trialOpenRows (l : Layer) (root : Digest) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (start : Nat) : List Nat → Layer.Live → Array Sample → Cursor →
      OProg (Option (Nat × Array Sample) × Cursor)
  | [], live, rows, c =>
    (ascend l root c.pi ((queries l)*(depth l)+1) live (8*c.path)).bind fun result =>
      match result with
      | none => .ret (none,c)
      | some stop => .ret (some (c.k-start,rows),{ c with path := stop })
  | p::ps, live, rows, c =>
    if p < (sites l) then
      (l.point p).bind fun x =>
        match (if l == .first then row14 c else readRow l cs poly x c) with
        | none => .ret (none,c)
        | some (row,c') =>
          .query (row.extract 0 (if l == .first then 224 else 256) ++ header l (leaf l p)) fun d =>
            match Layer.insert (leaf l p) d live with
            | none => .ret (none,c')
            | some xs => trialOpenRows l root cs poly start ps xs (collect l cs x row rows) c'
    else .ret (none,c)

def trialRows (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Read (Nat × Array Sample) := do
  let nonce ← takeBytes 8 false
  let some (ps,h) ← oracle (trialDraw l (← get).st nonce) | failure
  guard (ps.length = (queries l))
  modify fun c => { c with st := h }
  let start := (← get).k
  (show Read (Nat × Array Sample) from trialOpenRows l root cs poly start ps [] #[])

def trialEarly (l : Layer) (s : PartialOpening) : Read PartialOpening := do
  let (cs,ss,y) ← trialFolds l s.next.2 s.target
  let high ← takeBytes 64
  guard (highBlock high 0)
  let next ← trialSeed (if l == .first then .middle else .last)
  let _ ← advance
  let (_,rows) ← trialRows l s.next.1 cs #[]
  let r ← group (9+queries l)
  return advanceClaim l s cs ss y high next rows r

/-- The commitment is the existing full polynomial query. The wire tag
must equal its answer and never replaces an oracle call. -/
def taggedQuery (q tag : ByteArray) : OProg (Option Digest) :=
  .query q fun d => .ret (if q.size = 1648 ∧ digestBytes d = tag then some d else none)

theorem taggedQuery_log {q tag : ByteArray} {L : Log} {d : Digest}
    (h : (taggedQuery q tag).runLog L = some (some d)) :
    (q,d) ∈ L ∧ q.size = 1648 ∧ digestBytes d = tag := by
  rw [taggedQuery,OProg.runLog,Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,b⟩,hf,ha⟩ := h
  have eq : a = q := by simpa using List.find?_some hf
  subst a
  rw [OProg.runLog,Option.some.injEq] at ha
  split at ha
  · rename_i ok
    cases Option.some.inj ha
    exact ⟨List.mem_of_find?_eq_some hf,ok⟩
  · contradiction

/-- Under answer uniqueness the extractor restores exactly the bytes from
the accepted query, independently of the solver and its pivot choices. -/
theorem taggedQuery_restore {q tag : ByteArray} {L : Log} {d : Digest} (π : Proof)
    (h : (taggedQuery q tag).runLog L = some (some d))
    (unique : ∀ a, (a,d) ∈ L → a = q) :
    Recover9.fromLog π d L = some (Recover9.splice π (q.extract 1056 1200) 32) := by
  obtain ⟨mem,len,_⟩ := taggedQuery_log h
  unfold Recover9.fromLog
  rw [Recover9.locate_eq mem len unique]
  rfl

def trialLast (token : ByteArray) (base : Nat) (lambda : FE2) (s : PartialOpening) : Read Equation := do
  let (cs,ss,y) ← trialFolds .last s.next.2 s.target
  let c ← get
  guard (c.k = Recover9.omitted - 1024 ∧ c.pending.isEmpty ∧ ss.size = 9)
  let raw ← takeBytes 1616 false
  let p := Array.ofFn fun i : Fin 101 => readE raw (16*i.val)
  let some r := Recover9.fill9 ss p | failure
  guard (r.size = 101)
  let block := (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty
  let high := raw.extract 0 1024 ++ block ++ raw.extract 1168 1616
  guard (highBlock high 1552)
  let poly := tailPoly high
  guard (ss.all (fun sample => terminalCheck sample poly))
  -- Bind the answer to the same physical bytes the extractor scans.
  let some tag ← oracle (taggedQuery (digestBytes c.st ++ high) token)
    | failure
  modify fun state => { state with st := tag, pending := .empty }
  let _ ← trialRows .last s.next.1 cs poly
  let c ← get
  guard (c.k = base+13768 ∧ c.path = c.pi.size)
  return equation s lambda cs y poly

def trialOpening14 (token : ByteArray) (base : Nat) (target : FE2) (initial : Digest × Array Sample) :
    Read Equation := do
  let answers ← takeBytes 48
  let lambda ← group 4
  let a ← trialEarly .first (start initial target answers lambda)
  let b ← trialEarly .middle a
  trialLast token base lambda b

open Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
def trialAfterSeedWith (token : ByteArray) (live : Bool) (capture : Hdr → VF Compact.Result) (front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  let ns : NS := ⟨840,c.pending,c.st,[],[],[],0⟩
  driveN front [] Front.schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    match (VF.guard live (capture x)) front last.acc.reverse with
    | some (r,[]) =>
      let target := (r.outputs x).1
      let cursor := { c with st := last.st, pending := last.buf }
      ((trialOpening14 token Front.packedSize target initial).run.run cursor).bind fun result =>
        match result.1 with
        | some eq => .ret (check x r eq)
        | none => .ret false
    | _ => .ret false

def trialAfterSeed14 (token : ByteArray) := trialAfterSeedWith token Unified.Terminal.liveOk (Compact.capture Compact.eval)

def trialVerifyWith (token : ByteArray) (vk stmt : Digest) (pi : ByteArray) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  if pi.size < shortFrontBytes + 16 then .ret false else
  match Front.expand pi with
  | some front =>
    let hdr := front.extract 0 840
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk stmt hdr then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := pi, st, k := Front.packedSize, path := Front.packedSize+13768 }
      ((trialSeed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => trialAfterSeed14 token front r.2 initial check
        | none => .ret false
    else .ret false
  | _ => .ret false

def slots : List (Nat × Nat × Nat) :=
  [(32, 0, 22),
   (184, 22, 9),
   (352, 31, 24),
   (552, 55, 24),
   (768, 268, 24),
   (1000, 107, 22),
   (1104, 129, 17),
   (1208, 146, 28),
   (5056, 174, 11),
   (5224, 185, 18),
   (5424, 203, 18),
   (5640, 221, 18),
   (5872, 239, 17),
   (5976, 256, 12),
   (6080, 79, 28),
   (9160, 292, 12),
   (9328, 304, 12),
   (9528, 316, 13),
   (9744, 329, 13),
   (9976, 342, 13),
   (11600, 355, 29)]

theorem slots_fit : slots.all Columns14.Wire.fits14 = true := by decide +kernel

def decode (base : Nat) (π : Proof) : Option Proof := do
  guard (base + 13768 ≤ π.size)
  let mut out := π
  let mut spill := ByteArray.emptyWithCapacity 600
  for (p,b,n) in slots do
    let atByte := base+p
    spill := spill ++ π.extract atByte (atByte+8)
    let w := putLE64 (Columns14.Wire.readNonce π (base+1440) b n)
    out := w.copySlice 0 out atByte 8
  let zeros := ByteArray.mk (Array.replicate 32 0)
  for j in [:15] do
    let pos := base+1440+256*j
    let used := min 32 (48-32*j)
    spill := spill ++ π.extract (pos+used) (pos+32)
    out := zeros.copySlice 0 out pos 32
  return out ++ spill

/-- Preserve the tag in the first two omitted slots. fill9 clears all nine
slots before solving. The original signed trace is consumed in order. -/
def verify (vk stmt : Digest) (packed : Proof) : OProg Bool :=
  if packed.size < Recover9.omitted + 32 then .ret false else
  let tag := packed.extract Recover9.omitted (Recover9.omitted+32)
  let placeholder := tag ++ ByteArray.mk (Array.replicate 112 0)
  match decode Front.packedSize (Recover9.splice packed placeholder 32) with
  | none => .ret false
  | some logical => limit qVlvm (trialVerifyWith tag vk stmt logical fastCheck)

end Packed674.Columns14.Trial
