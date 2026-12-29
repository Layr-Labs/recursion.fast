import SharedGridTwin
import TrialReader

-- Differential trial. The terminal checks the complete trace against
-- the shared front and existing graded 15/12/9 opening, without dispatch.
namespace Packed674.Columns14.SharedReader
open RecursionFast Lvm Lvm.Bip Packed674.Wire Columns14.Reader Trial
set_option autoImplicit false
set_option maxRecDepth 8192

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def omitted := Recover9.omitted - (Front.packedSize - SharedLayout.packedSize)

def spliceShared (pi bytes : ByteArray) (n : Nat) :=
  pi.extract 0 omitted ++ bytes ++ pi.extract (omitted+n) pi.size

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
  driveN front [] SharedLayout.schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    match (VF.guard live (capture x)) front last.acc.reverse with
    | some (r,[]) =>
      let target := (r.outputs x).1
      let cursor := { c with st := last.st, pending := last.buf }
      ((trialOpening14 token SharedLayout.packedSize target initial).run.run cursor).bind fun result =>
        match result.1 with
        | some eq => .ret (check x r eq)
        | none => .ret false
    | _ => .ret false

def trialAfterSeed14 (token : ByteArray) := trialAfterSeedWith token Unified.Terminal.liveOk SharedLayout.capture

def trialVerifyWith (token : ByteArray) (vk stmt : Digest) (pi : ByteArray) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  if pi.size < 17888 then .ret false else
  match SharedLayout.expand pi with
  | some front =>
    let hdr := front.extract 0 840
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk stmt hdr then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := pi, st, k := SharedLayout.packedSize, path := SharedLayout.packedSize+13768 }
      ((trialSeed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => trialAfterSeed14 token front r.2 initial check
        | none => .ret false
    else .ret false
  | _ => .ret false

def verify (vk stmt : Digest) (packed : Proof) : OProg Bool :=
  if packed.size < omitted + 32 then .ret false else
  let tag := packed.extract omitted (omitted+32)
  let placeholder := tag ++ ByteArray.mk (Array.replicate 112 0)
  match Trial.decode SharedLayout.packedSize (spliceShared packed placeholder 32) with
  | none => .ret false
  | some logical => limit qVlvm (trialVerifyWith tag vk stmt logical fastCheck)


end Packed674.Columns14.SharedReader
