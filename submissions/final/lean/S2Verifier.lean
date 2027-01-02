import PrivateFront
import S2ExtraPages
import S2TrialReader
import S2Replay

/-! ## S2Verifier: Clean, byte-aligned Stage-1 2-layer `S2-ZeroJ-H25/23-C31` verifier (`verify2L`).
Uses `3ee65a79`'s 100% unchanged `normal` `J`-front (`PrivateFront.expand`, `packedSize = 3864`,
`3,768 B` physical) followed by byte-aligned 2-layer `S2` PCS (`H0=25, C0=31, d0=11182, q0=12`,
`H1=23, f1=32, d1=354, q1=9`, wire-only `S2Recover10` + `restore32` + BitLabels sub-byte paths).
Zero 3-layer PCS imports, `verify2L_queries <= qVlvm = 16384`. -/
namespace Packed674.S2.Verifier2L
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Packed674 Packed674.Wire Packed674.Columns14.Internal
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.Recover10 Packed674.S2.TrialReader2L
open Packed674.S2.Projection2L
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

/-! ### Exact 8-byte-aligned wire offsets in `packed = unpackHeader vk stmt pi` -/
def frontPackedSize : Nat := packedSize             -- 3864  (3768 physical)
def root0Offset : Nat := frontPackedSize            -- 3864  (3768 physical, word 471)
def high0Offset : Nat := 5120                       -- 5120  (5024 physical, word 628, 80 B = 5 FE2)
def root1Offset : Nat := 5200                       -- 5200  (5104 physical, word 638)
def tagOffset : Nat := 12368                        -- 12368 (12272 physical, word 1534, 32 B)
def pathStart2L : Nat := 22376                      -- 22376 (22280 physical, word 2785)
def minPhysicalSize : Nat := pathStart2L - 96       -- 22280

/-! ### 5-coefficient L0 overflow (`349 * 32 = 11168 = 2^13+2^11+2^9+2^8+2^7+2^5`) -/
def overflow5 (fs : Array FE2) (v : Array FE2) : FE2 :=
  v[0]! + fs[0]! * v[1]! + fs[1]! * (v[2]! + fs[0]! * v[3]!) + fs[2]! * v[4]!

def overflow349 (fs : Array FE2) (tail : Array FE2) : FE2 :=
  fs[5]! * fs[7]! * fs[8]! * fs[9]! * fs[11]! * fs[13]! * overflow5 fs tail

def highBlock5 (pi : ByteArray) (off : Nat) : Bool :=
  (List.range 5).any fun j => decide (readE pi (off + 16 * j) ≠ 0)

/-! ### 2-layer `S2` batching (`shift = 5`, `10` total folding challenges, `d1 = 354`, `numBands = 349`) -/
structure PartialOpening2L where
  next : Digest × Array Sample
  target : FE2
  alphas : Array FE2
  terms : Array Term

def initialTarget2L (target : FE2) (answers : Array FE2) (lambda : FE2) : FE2 :=
  Packed674.initialTarget target answers lambda

def start2L (initial : Digest × Array Sample) (target : FE2) (answers : ByteArray)
    (lambda : FE2) : PartialOpening2L :=
  ⟨initial, initialTarget2L target (Array.ofFn fun i : Fin 3 => readE answers (16 * i.val)) lambda, #[], #[]⟩

def mixStep2L (r : FE2) (tail : Array FE2) (st : FE2 × Array Term × FE2) (s : Sample) :
    FE2 × Array Term × FE2 :=
  let v := s.target + overflow349 (factors s.z) tail
  (st.1 + st.2.2 * v, st.2.1.push ⟨s.z, st.2.2, 5⟩, st.2.2 * r)

def mix2L (r : FE2) (tail : Array FE2) (target : FE2) (terms : Array Term)
    (ss : List Sample) : FE2 × Array Term × FE2 :=
  ss.foldl (mixStep2L r tail) (target, terms, r)

def advanceClaim2L (s : PartialOpening2L) (cs : Array (FE2 × FE2))
    (ss : Array Sample) (y : FE2) (high : ByteArray)
    (next : Digest × Array Sample) (rows : Array Sample) (r : FE2) : PartialOpening2L :=
  let tail := Array.ofFn fun i : Fin 5 => readE high (16 * i.val)
  let out := mix2L r tail y s.terms (ss ++ rows).toList
  ⟨next, out.1, s.alphas ++ cs.map Prod.fst, out.2.1⟩

def scaleTerms2L (fs alphas : Array FE2) (skip : Nat) : Nat → FE2 → FE2
  | 0, s => s
  | k + 1, s =>
    let a := alphas[10 - skip + k]!
    scaleTerms2L fs alphas skip k s * (1 + a + a * fs[k]!)

def termFinal2L (t : Term) (alphas poly : Array FE2) : FE2 :=
  let fs := factors t.z
  scaleTerms2L fs alphas t.skip t.skip t.scale * evaluate9 fs t.skip poly

def equation2L (s : PartialOpening2L) (lambda : FE2) (cs : Array (FE2 × FE2))
    (y : FE2) (poly : Array FE2) : Equation :=
  let alphas := s.alphas ++ cs.map Prod.fst
  let low := poly.extract 0 numBands
  let required := s.terms.foldl (fun t term => t + termFinal2L term alphas low) y
  ⟨lambda, alphas, low, required⟩

/-! ### 2-layer executable PCS reader (`trialEarly2L`, `trialLast2L`, `trialOpening2L`) -/
def trialEarly2L (s : PartialOpening2L) : Read PartialOpening2L := do
  let (cs, ss, y) ← trialFolds2L .first s.next.2 s.target
  let high ← takeBytes 80
  guard (highBlock5 high 0)
  let next ← trialSeed2L .last
  let _ ← advance
  let (_, rows) ← trialRows2L .first s.next.1 cs #[]
  let r ← group (10 + Layer2L.first.draws)
  return advanceClaim2L s cs ss y high next rows r

def trialLast2L (lambda : FE2) (s : PartialOpening2L) : Read Equation := do
  let (cs, ss, y) ← trialFolds2L .last s.next.2 s.target
  let c ← get
  guard (c.k = tagOffset ∧ c.pending.isEmpty ∧ ss.size = omittedCount)
  let tag ← takeBytes 32 false
  let raw0 ← takeBytes 1024 false
  let raw1 ← takeBytes 4480 false
  let p := Array.ofFn fun i : Fin terminalSize =>
    if i.val < omittedOffset then readE raw0 (16 * i.val)
    else if i.val < omittedOffset + omittedCount then 0
    else readE raw1 (16 * (i.val - omittedOffset - omittedCount))
  let some rPoly := Recover10.checked ss p | failure
  let block := (List.range omittedCount).foldl
    (fun b i => b ++ bytesE rPoly[omittedOffset + i]!) ByteArray.empty
  let high := raw0 ++ block ++ raw1
  guard (highBlock5 high (numBands * 16))
  let some dTag ← oracle (Recover10.taggedQuery354 (digestBytes c.st ++ high) tag) | failure
  modify fun state => { state with st := dTag, pending := .empty }
  let _ ← trialRows2L .last s.next.1 cs rPoly
  let c ← get
  guard (c.k = pathStart2L ∧ c.path = c.pi.size)
  return equation2L s lambda cs y rPoly

def trialOpening2L (target : FE2) (initial : Digest × Array Sample) : Read Equation := do
  let answers ← takeBytes 48
  let lambda ← group 4
  let a ← trialEarly2L (start2L initial target answers lambda)
  trialLast2L lambda a

/-! ### Full `J`-front + 2-layer `S2` verifier (`afterWith2L`, `afterSeed2L`, `trialVerify2L`, `verify2L`) -/
def afterWith2L (active : Bool) (cap : VF (Packed674.Compact.Result × Extra))
    (targetOf : Packed674.Compact.Result → Extra → FE2)
    (check : Packed674.Compact.Result → Extra → Equation → Bool)
    (front : ByteArray) (c : Cursor) (initial : Digest × Array Sample) : OProg Bool :=
  let ns : NS := ⟨120, c.pending, c.st, [], [], [], 0⟩
  driveN front [] schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    match (VF.guard active cap) front last.acc.reverse with
    | some ((r, ext), []) =>
      let target := targetOf r ext
      let cursor := { c with st := last.st, pending := last.buf }
      ((trialOpening2L target initial).run.run cursor).bind fun result =>
        match result.1 with
        | some eq => .ret (check r ext eq)
        | none => .ret false
    | _ => .ret false

def afterSeed2L (stmt : Digest) (front : ByteArray) (c : Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  afterWith2L (Unified.Terminal.liveOk && checkedData.1 && V.flagB) (capture stmt)
    (fun r e => (r.outputs (headerView front)).1 + e.target)
    (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 10 && decide (numBands ≤ eq.poly.size) &&
      fastProject2L r eq + extraProject2L e eq == eq.required)
    front c initial

def trialVerify2L (vk stmt : Digest) (packed : ByteArray) : OProg Bool :=
  if packed.size < pathStart2L then .ret false else
  if packed[packedSize - 1]! != 0 then .ret false else
  match expand packed with
  | some front =>
    let hdr := front.extract 0 120
    if Lvm.digestAt hdr 24 == stmt && Lvm.digestAt hdr 56 == Lvm.zeroDigest &&
        Lvm.digestAt hdr 88 == vk then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr.extract 0 56) fun st =>
      let cursor : Cursor :=
        { pi := packed, st := st, k := frontPackedSize, path := pathStart2L }
      ((trialSeed2L .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => afterSeed2L stmt front r.2 initial
        | none => .ret false
    else .ret false
  | none => .ret false

def verify2L (vk stmt : Digest) (pi : Proof) : OProg Bool :=
  let packed := unpackHeader vk stmt pi
  if packed.size < pathStart2L then .ret false
  else limit qVlvm (trialVerify2L vk stmt packed)

theorem verify2L_queries (vk stmt : Digest) (pi : Proof) (H : ByteArray → Digest) :
    ((verify2L vk stmt pi).queries H).length ≤ qVlvm := by
  simp only [verify2L]
  split
  · exact Nat.zero_le _
  · exact limit_queries _ _ _

end Packed674.S2.Verifier2L
