import CheckedMatrix
import SharedReader

/- Development verifier for a final proof carrying no accumulator. All
   extra linear functionals reduce to the existing terminal opening. -/
namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters Lvm.E2V Lvm6.Tower32
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def slots : List (Nat × Nat) :=
  [(0,11)] ++ List.replicate 7 (0,6) ++
  List.replicate 15 (3,7) ++ List.replicate 5 (4,8) ++ [(3,0)] ++
  List.replicate 3 (4,8) ++ [(1,0),(4,8),(9,8),(0,7),(0,6),(0,6)] ++
  List.replicate 15 (2,7) ++ List.replicate 6 (3,7) ++ [(8,0)] ++
  List.replicate 3 (3,7) ++ [(4,8)] ++
  List.replicate 15 (2,7) ++ List.replicate 9 (3,7) ++
  [(4,8),(1,9),(0,7)] ++ List.replicate 5 (1,7) ++ [(0,20)]

/-- Preserve the split field and all data offsets. The 85 ordinary fields
between it and the final 20-bit field use two fewer bits when they fit. -/
def compactWidths : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (n,w)::xs, i =>
    (n, if 8 ≤ i ∧ i < 93 then w-2 else w) ::
    compactWidths xs (if w = 0 then i else i+1)

def compactSlots := compactWidths slots 0

theorem compact_widths :
    (compactSlots.map Prod.snd).sum = 510 ∧
    compactSlots.map Prod.fst = slots.map Prod.fst ∧
    compactSlots.map (fun s => s.2 == 0) = slots.map (fun s => s.2 == 0) := by
  decide +kernel

/-- The same 85 ordinary slots can use three fewer bits when all fit. -/
def tripleWidths : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (n,w)::xs, i =>
    (n, if 8 ≤ i ∧ i < 93 then w-3 else w) ::
    tripleWidths xs (if w = 0 then i else i+1)

def tripleSlots := tripleWidths slots 0

theorem triple_widths :
    (tripleSlots.map Prod.snd).sum = 425 ∧
    tripleSlots.map Prod.fst = slots.map Prod.fst ∧
    tripleSlots.map (fun s => s.2 == 0) = slots.map (fun s => s.2 == 0) := by
  decide +kernel

def schedule : List Lvm6.V.Item :=
  [.G 6, .D 26] ++ V.rep 7 [.G 1] ++
  V.rep 15 (rnd 3 2) ++ V.rep 5 (rnd 4 3) ++ [.E 3] ++
  V.rep 3 (rnd 4 3) ++ [.E 1] ++ rnd 4 3 ++ [.E 9,.G 3,.G 2,.G 1,.G 1] ++
  V.rep 15 (rnd 2 2) ++ V.rep 6 (rnd 3 2) ++ [.E 1,.E 1,.E 6] ++
  V.rep 3 (rnd 3 2) ++ [.E 4,.G 3] ++
  V.rep 15 (rnd 2 2) ++ V.rep 9 (rnd 3 2) ++
  [.E 4,.G 3,.E 1,.G 4,.G 2] ++ V.rep 5 (rnd 1 1) ++ [.G 0]

def dataEnd := 3784
def packedSize := 3864
def logicalSize := 4552

theorem sizes : (slots.map Prod.snd).sum = 680 ∧
    104 + 16 * (slots.map Prod.fst).sum = dataEnd ∧
    dataEnd + 80 = packedSize ∧
    120 + 16 * (slots.map Prod.fst).sum + 8 * (slots.filter (·.2 != 0)).length = logicalSize :=
  by decide +kernel

open Lvm6.KBB Lvm6.Subfield32.Fast
structure Link where
  point : List FE2
  weights : List FE2
  last : FE2
  groups : List FE2

structure Extra where
  target : FE2
  terms : Array (Nat × FE2)
  raw : Array (Nat × FE2)

def cell (lane row : Nat) := (125+lane)*2560+row

-- The two child outputs occupy bits 8..519 of the parent input.
-- Fold their bit coefficients into the same tower linear forms.
def parentTerms (r : Packed674.Compact.Result) : Array (Nat × FE2) := Id.run do
  let c := r.sp.1
  let powers := Packed674.Unified.Terminal.Grid.powerRows (c.weights.extract 8 520)
  let mut w := Array.replicate 16 (0:FE2)
  for k in [:32] do
    let a := r.state.weights ⟨k%32,by omega⟩ * invFrobFE2 k (eqAtFB c.point 2501)
    for i in [:8] do
      for b in [:2] do
        let mut v : FE2 := 0
        for j in [:64] do
          let x := (powers.getD k #[]).getD (64*i+j) 0
          v := v + FE2.mulK x (sigma32FK b j)
        w := w.set! (2*i+b) (w[2*i+b]! + a*v)
  return Array.ofFn fun i : Fin 16 =>
    (2*cell (i.val/2%4) (2499+i.val/8)+i.val%2,w[i.val]!)

def parentPadding (c : KClaimF) : FE2 :=
  eqAtFB c.point 2501 * ([1,2,3,6,520,1087].foldl (fun v j => v + c.weights.getD j 0) 0)

def reduce (r : Packed674.Compact.Result) (stmt : Digest) (l : Link) (ρ : FE2) : Extra := Id.run do
  let q := TwinRuns.paired l.point.tail
  let phi := q.1 + l.point.headD 0 * (q.1 + q.2)
  let mut target := ρ * (l.last + l.groups.foldl (· * ·) phi)
  let mut scale := ρ
  let mut terms := #[]
  let mut blockIdx := 0
  let mut delta : FE2 := 1
  for b in blocks do
    scale := scale*ρ
    let mut coeff : Array FE2 := #[1]
    for j in [b.offset:b.offset+b.width] do
      let u := l.point.getD j 0
      let w := if j < 15 then some (l.weights.getD j 0)
               else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
      let c := (1+u)*w.getD 1
      let d := match w with | some t => t+u | none => (1:FE2)
      delta := delta*c
      coeff := coeff.map (· * c) ++ coeff.map (· * d)
    target := target + scale * (l.groups.getD blockIdx 0 + coeff[0]!)
    blockIdx := blockIdx+1
    for m in [1:b.addr.size] do
      terms := terms.push (b.addr[m]!,scale*coeff[m]!)
  let mut raw := parentTerms r
  for i in [:4] do
    scale := scale*ρ
    let addr := 2*cell i 2501
    raw := (raw.push (addr,scale)).push (addr+1,scale*FE2.ofK FK.x)
    target := target + scale*FE2.ofK (Lvm6.Inner4Ary.Ty2.digWordK stmt i)
  return ⟨target,terms.push (accStart+88,ρ*delta),raw⟩

def project (extra : Extra) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  BEEP.sumFour (fun k => Id.run do
    let lo := (lowPoint ws).map (twist k)
    let pages := routedPages ws eq.poly k
    let limb := fun i => eqAtFB lo i * pages.getD (i/256) 0
    let word := fun a =>
      let i := 2*(393216+a)
      limb i + FE2.ofK FK.x * limb (i+1)
    let mut v : FE2 := 0
    for (a,c) in extra.terms do
      v := v + c*(word a + yUnit*word (a+1))
    for (i,c) in extra.raw do
      v := v + c*limb i
    return twist ((4-k)%4) v) eq.lambda dualCoordinates.2.2

-- Shared Keccak rounds adapted from SharedCompact.lean and #1183 (Apache-2.0).
open Lvm.FS Lvm.Replay Lvm6.VBMulti
open LeanVM.Protocol.Compile hiding Proof Bytes Word
abbrev BlockOut := FE2 × List FE2 × List FE2 × FE2

def fastBlock (r : List FE2) (d g e m : ℕ) (u v z : FE2) : VF (FE2 × BlockOut) :=
  VF.bind (fE2Sample 1) fun b =>
  VF.bind (fE2Sample 1) fun θ =>
  VF.bind (fSumcheckB 2 (u+b*v+θ*z) (d+1) (r.map some)) fun x =>
  VF.bind (fSumcheckB g x.2 (e+1) (List.replicate m none)) fun t =>
  VF.pure (θ,b,x.1,t.1,t.2)

structure Top where
  layer : LClaim
  endpoint : KClaimF
  rx : List FE2
  abc : List FE2
  partialValue : FE2
  firstPoint : List FE2
  firstWeights : List FE2

def top (r tau : List FE2) : VF Top :=
  let rxm := r.take 15
  let rzy := (r.drop 15).take 9
  let rc := r.drop 24
  let eqZ := eqKernelAFB (z6 rzy)
  let eqY := eqKernelAFB (rzy.drop 6)
  let w : WRep := .tro (z6 rzy) eqZ (laneWMitmB eqY (eqKernelAFB rc))
    (z6_length _) (eqKernelAFB_eq _)
  let init := iotaGB 12 1 rxm w.rc
  VF.bind (fastBlock rxm 3 3 4 5 init 0 0) fun mix =>
  let b := mix.2
  VF.guard (decide (rxm.all (fun a => a != 0 && a != 1) = true)) <|
  let α := b.1
  let u := b.2.2
  VF.guard (decide (α ≠ 0)) <|
  VF.bind (fE2Reads 3) fun abc =>
  let gate := abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0
  let rem := u.2 + α * eqPtPolyB tau u.1 * gate
  VF.bind (fSumcheckB gC4B rem 5 (List.replicate 3 none)) fun h =>
  VF.bind fReadF fun first =>
  VF.bind (fSumcheckB gC4B (h.2 + mix.1*first) 5 [none]) fun last =>
  let v := (h.1 ++ last.1,last.2)
  let zy := u.1 ++ v.1
  let eqZ' := eqKernelAFB (z6 zy)
  let eqY' := eqKernelAFB (zy.drop 6)
  let wf : Array FE2 := (Array.range 5).map fun x => w.dotB (z6 zy) eqZ' (eqLx9 eqY' x)
  let eqRzy := eqPtPolyB rzy zy
  VF.bind (fMitmTailBB 12 (fun x => wf.getD x 0) (fun x => eqRzy * eqAtFB rc x)
    b.2.1 (zy,v.2)) fun p =>
  VF.pure ⟨p.1,p.2,b.2.1 ++ u.1,abc,first,b.2.1 ++ u.1 ++ h.1,rxm⟩

def scale (a : List FE2) := a.foldl (fun c x => c * x * (1+x)) 1

/-- Only the public matrix uses the changed coordinates. -/
def shift : List FE2 → List FE2 → FE2 × List FE2
  | [], ys => (1,ys)
  | a::as, y::ys =>
    let d := a+y
    let p := shift as ys
    (d*p.1,(y*(1+a)*d⁻¹)::p.2)
  | _::_, [] => (0,[])

abbrev MatrixEval := FE2 → List FE2 → FE2

structure Mid where
  layer : LClaim
  ry : List FE2
  full : FE2
  link : Link

def middle (matrix : MatrixEval) (t : Top) (γ : FE2) : VF Mid :=
  let c := t.layer
  let s := scale c.point
  let init := c.value + iotaGB 12 2 c.point c.W.rc
  VF.bind (fastBlock c.point 2 2 3 6 init (s*wBatchF γ t.abc) (s*t.partialValue)) fun mix =>
  let b := mix.2
  let η := b.1
  let u := b.2.2
  VF.guard (decide (s ≠ 0 ∧ η ≠ 0)) <|
  VF.bind fReadF fun full =>
  VF.bind fReadF fun finalValue =>
  VF.bind (fE2Reads 6) fun groups =>
  let ry := b.2.1 ++ u.1
  let p := shift c.point ry
  VF.guard (decide (p.1 ≠ 0)) <|
  let rem := u.2 + mix.1*finalValue + η*p.1*matrix γ (t.rx ++ p.2)*full
  VF.bind (fSumcheckB gC3 rem 4 (List.replicate 3 none)) fun v =>
  let zy := u.1 ++ v.1
  let eqZ := eqKernelAFB (z6 zy)
  let eqY := eqKernelAFB (zy.drop 6)
  let W : Array FE2 := (Array.range 5).map fun x => c.W.dotB (z6 zy) eqZ (eqLx9 eqY x)
  VF.bind (fLayerTailMultiWB (fun x => W.getD x 0) b.2.1 (zy,v.2)) fun p =>
  VF.pure ⟨p,ry,full,⟨t.firstPoint ++ ry,t.firstWeights ++ c.point,finalValue,groups⟩⟩

structure Output where
  sp : KClaimF × KClaimF
  ry : List FE2
  wEval : FE2
  full : FE2
  link : Link

def rounds (matrix : MatrixEval) : VF Output :=
  VF.bind (fGPoint gMitmStartB 26) fun r =>
  VF.bind (fE2Samples 1 5) fun tau =>
  VF.bind (top r tau) fun t =>
  VF.bind (fE2Sample 2) fun γ =>
  VF.bind (middle matrix t γ) fun m =>
  VF.bind (fLayerMultiB 12 3 m.layer) fun bot =>
  VF.bind fReadF fun wEval =>
  VF.pure ⟨(toKFB bot,t.endpoint),m.ry,wEval,m.full,m.link⟩


open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid

def capture (stmt : Digest) : VF (Packed674.Compact.Result × Extra) :=
  VF.bind (rounds checkedMatrix) fun r =>
  let o : Unified.Terminal.Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fE2Sample 4) fun ρ =>
  VF.bind (fE2Sample 2) fun μ =>
  let c := adjustedOpt false r.sp.1 + parentPadding r.sp.1 + μ * adjustedOpt true r.sp.2 + (μ*μ)*o.wEval
  VF.bind (Packed674.Compact.Batch.verify c) fun a =>
  let result : Packed674.Compact.Result := ⟨r.sp,o,μ,a⟩
  VF.pure (result,reduce result stmt r.link ρ)

def slotsFor (pi : ByteArray) :=
  if pi[packedSize-1]! == 0x40 then tripleSlots
  else if pi[packedSize-1]! == 0x80 then compactSlots else slots

def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  let narrow := pi[packedSize-1]! == 0x80
  let triple := pi[packedSize-1]! == 0x40
  guard (pi[0]! == 0x53 && pi[7]! == 3)
  let stream := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  guard ((if triple then extractBitsU64 stream 425 7
          else if narrow then extractBitsU64 stream 510 2 else extractBitsU64 stream 680 8) == 0)
  let mut out := ByteArray.mk Cert.magicB.toArray
  out := pushU64LE (pushU64LE out 1) 131072
  out := out ++ pi.extract 8 104
  let mut off := 104
  let mut bit := 0
  for (n,w) in slotsFor pi do
    if n != 0 then
      out := out ++ pi.extract off (off+16*n)
      off := off+16*n
    if w != 0 then
      out := pushU64LE out (extractBitsU64 stream bit w)
      bit := bit+w
  guard (off = dataEnd ∧ bit = (if triple then 425 else if narrow then 510 else 680) ∧
    out.size = logicalSize)
  return out

end Packed674.Columns14.Internal

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.Bip Packed674.Wire Columns14.Reader Trial
set_option autoImplicit false
set_option maxRecDepth 8192

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def omitted := Recover9.omitted - (Front.packedSize - packedSize) - 512

/-- Keep the two outer format markers. In compact mode, the final path
byte straddles the field stream and the marker. The preceding 21 or 31
bytes sit between them. In triple mode, five reserved bits must be zero. -/
def restorePathTail (wire : ByteArray) : ByteArray :=
  if h : packedSize - 1 < wire.size then
    let marker := wire[packedSize-1]
    let triple := (marker &&& 0xc0) == 0x40
    if marker == 0 then wire
    else if triple || (marker &&& 0xc0) == 0x80 then
      let len := if triple then 31 else 21
      let pos := packedSize - (len + 2)
      let boundary := wire[pos]!
      if triple && (boundary &&& 0x3e) != 0 then ByteArray.empty else
      let last := (boundary &&& 0xc0) ||| (marker &&& 0x3f)
      let suffix := (wire.extract (pos+1) (packedSize-1)).push last
      let clean := ((wire.extract 0 pos).push (boundary &&& 0x3f) ++
        ByteArray.mk (Array.replicate len 0)).push (marker &&& 0xc0)
      clean ++ wire.extract packedSize wire.size ++ suffix
    else ByteArray.empty
  else ByteArray.empty

/-- The outer 96-byte header has already been reinserted. Both 11 and
01 displace 16 bytes into the first high block. Convert 11 to 10 and
keep 01 intact so the next stage uses the correct path displacement. -/
def restoreLiteral (pi : ByteArray) : ByteArray :=
  if h : packedSize - 1 < pi.size then
    let marker := pi[packedSize-1]
    let triple := (marker &&& 0xc0) == 0x40
    if triple || (marker &&& 0xc0) == 0xc0 then
      if pi.size < 19638 + 96 || (if triple then 1048528 else 1048538) + 96 < pi.size ||
          pi[0]! != 0x53 || pi[7]! != 3 then ByteArray.empty else
      let suffix := pi.extract 4920 4936
      let tagged := if triple then pi else pi.set! (packedSize-1) (marker &&& 0xbf)
      let zeros := ByteArray.mk (Array.replicate 16 0)
      zeros.copySlice 0 tagged 4920 16 ++ suffix
    else pi
  else pi

def spliceShared (pi bytes : ByteArray) (n : Nat) :=
  let pi := restoreLiteral pi
  restorePathTail (pi.extract 0 omitted ++ bytes ++ pi.extract (omitted+n) pi.size)

def trialLast (token : ByteArray) (base : Nat) (lambda : FE2) (s : PartialOpening) : Read Equation := do
  let (cs,ss,y) ← trialFolds .last s.next.2 s.target
  let c ← get
  guard (c.k = omitted - 1024 ∧ c.pending.isEmpty ∧ ss.size = 9)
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
  guard (c.k = base+13256 ∧ c.path = c.pi.size)
  return equation s lambda cs y poly

def trialOpening14 (token : ByteArray) (base : Nat) (target : FE2) (initial : Digest × Array Sample) :
    Read Equation := do
  let answers ← takeBytes 48
  let lambda ← group 4
  let a ← trialEarly .first (start initial target answers lambda)
  let b ← trialEarly .middle a
  trialLast token base lambda b

open Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Lvm6.V
def headerView (front : Proof) :=
  hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB (front.extract 0 120 ++ ByteArray.mk (Array.replicate 720 0)))

def afterWith (active : Bool) (cap : VF (Packed674.Compact.Result × Extra))
    (targetOf : Packed674.Compact.Result → Extra → FE2)
    (check : Packed674.Compact.Result → Extra → Equation → Bool)
    (token front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  let ns : NS := ⟨120,c.pending,c.st,[],[],[],0⟩
  driveN front [] schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    match (VF.guard active cap) front last.acc.reverse with
    | some ((r,ext),[]) =>
      let target := targetOf r ext
      let cursor := { c with st := last.st, pending := last.buf }
      ((trialOpening14 token packedSize target initial).run.run cursor).bind fun result =>
        match result.1 with
        | some eq => .ret (check r ext eq)
        | none => .ret false
    | _ => .ret false

def afterSeed (stmt : Digest) (token front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  afterWith (Unified.Terminal.liveOk && checkedData.1 && V.flagB) (capture stmt)
    (fun r e => (r.outputs (headerView front)).1 + e.target)
    (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
       eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
       cachedProject r eq + project e eq == eq.required)
    token front c initial

def trialVerifyWith (token : ByteArray) (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  if pi.size < 17296 then .ret false else
  match expand pi with
  | some front =>
    let hdr := front.extract 0 120
    if Lvm.digestAt hdr 24 == stmt && Lvm.digestAt hdr 56 == Lvm.zeroDigest &&
        Lvm.digestAt hdr 88 == vk then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr.extract 0 56) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := pi, st, k := packedSize, path := packedSize+13256 }
      ((trialSeed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => afterSeed stmt token front r.2 initial
        | none => .ret false
    else .ret false
  | _ => .ret false

def unpackHeader (vk stmt : Digest) (pi : Proof) :=
  pi.extract 0 8 ++ digestBytes stmt ++ digestBytes Lvm.zeroDigest ++ digestBytes vk ++ pi.extract 8 pi.size

def verify (vk stmt : Digest) (pi : Proof) : OProg Bool :=
  let packed := unpackHeader vk stmt pi
  if packed.size < omitted + 32 then .ret false else
  let tag := packed.extract omitted (omitted+32)
  let placeholder := tag ++ ByteArray.mk (Array.replicate 112 0)
  match Trial.decode packedSize (spliceShared packed placeholder 32) with
  | none => .ret false
  | some logical => limit qVlvm (trialVerifyWith tag vk stmt logical)


end Packed674.Columns14.Internal

namespace Packed674.Columns14.Internal
open RecursionFast Lvm.T

theorem verify_queries (vk stmt : Digest) (pi : Proof) (H : ByteArray → Digest) :
    ((verify vk stmt pi).queries H).length ≤ qVlvm := by
  simp only [verify]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact limit_queries _ _ _

end Packed674.Columns14.Internal
