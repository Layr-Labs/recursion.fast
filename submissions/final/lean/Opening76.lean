import Transcript76
namespace Trial.Entry.Opening
open RecursionFast Lvm Lvm.Bip Packed674 Packed674.Wire Packed674.Columns14.Reader
open Packed674.Columns14.Trial (sibling finish taggedQuery)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
def sites (l : Layer) := Recovered.domains[l.idx]!
def depth : Layer → Nat | .first => 25 | .middle => 24 | .last => 22
def queries : Layer → Nat | .first => 14 | .middle => 11 | .last => 9
def ticket : Layer → Nat | .first => 1394684029809 | .middle => 26588181893486 | .last => 13915192232371
def deep (l : Layer) := 2 * (sites l) - 2 ^ (depth l)
def leaf (l : Layer) (p : Nat) :=
  if p < (deep l) then 2 ^ (depth l) + p else (sites l) + p - (deep l)
def width (l : Layer) (id : Nat) : Nat :=
  if id.log2 = 0 then 32 else
  let bits := ((Recovered.grades true)[l.idx]!)[depth l - id.log2]!
  if bits = 248 then 31 else bits - 225
theorem widths_ok : [Layer.first,.middle,.last].all (fun l =>
    let gs := (Recovered.grades true)[l.idx]!
    gs.length == depth l && gs.all fun bits =>
      mchgBitWidth (if bits = 248 then 31 else bits-225) == bits) = true := by decide +kernel
def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ (sites l) then 160 else 128
  ⟨(hdr5Bytes (tag + mchgDropBits (width l id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩
def pair (l : Layer) (id : Nat) (a b : Digest) : ByteArray :=
  let w := width l (2 * id)
  ByteArray.mk (trimMchg w a).toArray ++ ByteArray.mk (trimMchg w b).toArray ++ header l id
open Layer (Live little)
open Lvm6.CompactB
def ascend (l : Layer) (root : Digest) (buf : ByteArray) :
    Nat → Layer.Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n+1, (i,d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then Packed674.Columns14.Trial.finish buf k else none)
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
def seedPrice : Layer → Nat | .first => 57318 | .middle => 1149 | .last => 20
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
  | .first => #[57321,57321,57321,171979]
  | .middle => #[2339,2431,2531,1488]
  | .last => #[35,41,49,42]
def roundTickets (l : Layer) :=
  (trialPrices l).toList.map fee
theorem schedule_prices :
    [fee (seedPrice .first),fee 4] ++ roundTickets .first ++
      [fee (seedPrice .middle),ticket .first,fee (9+queries .first)] ++
      roundTickets .middle ++ [fee (seedPrice .last),ticket .middle,fee (9+queries .middle)] ++
      roundTickets .last ++ [ticket .last] = Recovered.nonces true ∧
    [Layer.first,.middle,.last].map (fun l => (depth l,queries l,ticket l)) =
      (Recovered.layersFor true).map (fun r => (r.height,r.draws,r.ticket)) := by
  decide +kernel
def trialFolds (l : Layer) (samples : Array Sample) (target : FE2) :
    Read (Array (FE2 × FE2) × Array Sample × FE2) := do
  let mut cs := #[]
  let mut ss := samples
  let mut t := target
  for price in trialPrices l, j in [:4] do
    guard (ss.size = (if l == .first then min (7+j) 9 else 6+j))
    let v ← takeBytes ((4+ss.size)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if ss.size < 9 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
  return (cs,ss,t)
def row12 (c : Cursor) : Option (ByteArray × Cursor) := do
  let (row,next) ← row14 c
  guard (row.extract 192 224 == Transport.zeros 32)
  return (row,next)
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
        match (if l == .first then row12 c else readRow l cs poly x c) with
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
structure Pending where
  root : Digest
  cs : Array (FE2 × FE2)
  samples : Array Sample
  high : ByteArray
  eq : Equation
def trialLast (lambda : FE2) (s : PartialOpening) : Read Pending := do
  let (cs,ss,y) ← trialFolds .last s.next.2 s.target
  let c ← get
  guard (c.k = Transport.tagAt - 1024 ∧ c.pending.isEmpty ∧ ss.size = 9)
  let raw ← takeBytes 1616 false
  let p := Array.ofFn fun i : Fin 101 => readE raw (16*i.val)
  let some r := Packed674.Columns14.Recover9.fill9 ss p | failure
  guard (r.size = 101)
  let block := (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty
  let high := raw.extract 0 1024 ++ block ++ raw.extract 1168 1616
  return ⟨s.next.1,cs,ss,high,equation s lambda cs y (tailPoly high)⟩
def prepare (target : FE2) (initial : Digest × Array Sample) : Read Pending := do
  let answers ← takeBytes 48
  let lambda ← group 4
  let a ← trialEarly .first (start initial target answers lambda)
  let b ← trialEarly .middle a
  trialLast lambda b
def valid (v : Pending) : Bool :=
  let poly := tailPoly v.high
  v.high.size == 1616 && v.samples.size == 9 && highBlock v.high 1552 &&
    v.samples.all (fun sample => terminalCheck sample poly)
def rows (v : Pending) (c : Cursor) (d : Digest) (check : Equation → Bool) : OProg Bool :=
  ((trialRows .last v.root v.cs (tailPoly v.high)).run.run
    {c with st := d, pending := .empty}).bind fun result =>
    match result.1 with
    | none => .ret false
    | some _ =>
      .ret (result.2.k == Transport.paths && result.2.path == result.2.pi.size && check v.eq)
def commit (tag : ByteArray) (v : Pending) (c : Cursor) (check : Equation → Bool) : OProg Bool :=
  if valid v then
    (taggedQuery (digestBytes c.st ++ v.high) tag).bind fun result =>
      match result with
      | none => .ret false
      | some d => rows v c d check
  else .ret false
def initialCursor (o : Transport.Opening) (st : Digest) : Cursor :=
  ⟨o.data,3864+152,st,.empty,Transport.paths⟩
def run (o : Transport.Opening) (s : Initial.Data) (st : Digest) (target : FE2)
    (check : Equation → Bool) : OProg Bool :=
  ((prepare target (s.cap,s.samples)).run.run (initialCursor o st)).bind fun result =>
    match result.1 with
    | none => .ret false
    | some v => commit o.tag v result.2 check
abbrev Capture := Digest → Digest → Array Nat → Array Nat → ByteArray → Lvm6.V.NS →
  Option (FE2 × (Equation → Bool))
def after (capture : Capture) (o : Transport.Opening) : Transcript.Tail :=
  fun vk stmt _ a b s f t =>
    match capture vk stmt a b f t with
    | none => .ret false
    | some (target,check) => run o s t.st target check
def reader (capture : Capture) := Transport.reader (after capture)
end Trial.Entry.Opening
