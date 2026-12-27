import PackedBundle0308
import SharedTwin

open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Shared

-- Public matrix of the full-size test circuit in src/tests.rs.
def fixtureMatrix (g : FE2) (p : List FE2) : FE2 :=
  let x := p.take 20
  let y := p.drop 20
  let e := VBMulti.eqPtPolyB x.tail (y.tail.take 19)
  let allRows := e * (1+x.getD 0 0+y.getD 0 0)
  let odd := e * x.getD 0 0 * y.getD 0 0
  let s := y.getD 20 0
  (1+s)*(allRows + g*g*odd) + g*s*allRows

def checkRounds (matrix : VBMulti.Shared.MatrixEval) (pending raw body expected : ByteArray) : OProg Bool :=
  match Packed674.Front.expand raw with
  | none => .ret false
  | some front =>
    if front.extract 840 logicalSize != body then .ret false else
    driveN front [] schedule ⟨840,pending,default,[],[],[],0⟩ fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    match VBMulti.Shared.verify matrix front last.acc.reverse with
    | none => .ret false
    | some (r,rest) =>
      let vals := [r.sp.1.value,r.sp.2.value,r.full,r.wEval] ++ r.ry ++
        r.sp.1.point ++ r.sp.2.point ++ r.sp.1.weights.toList ++ r.sp.2.weights.toList
      let actual := ByteArray.mk (vals.flatMap FE2.toBytes).toArray
      let tail : VF Bool :=
        VF.bind (fE2Sample 2) fun mu =>
        VF.bind (fE2Reads 31) fun ts =>
        VF.bind fSample fun _ => VF.bind fRead fun _ =>
        VF.bind (fSamples 13) fun ds =>
        VF.pure (powHeadT Params17BS.batchT ds && ts.length == 31 && mu != 0)
      .ret (actual == expected && match tail front rest with
        | some (true,[]) => true
        | _ => false)

-- Check every oracle query against unkeyed Keccak for this local fixture.
def replay (answers : ByteArray) (i : Nat) : OProg Bool → IO Unit
  | .ret ok => do
    if !ok || i != 125 then throw (IO.userError s!"rejected after {i} answers")
    IO.println s!"Lean replay passed {i} oracle queries and all 3255 output field elements"
  | .query q k => do
    let a := ByteArray.mk (keccak256 q.data.toList).toArray
    if a != answers.extract (i*32) (i*32+32) then
      throw (IO.userError s!"oracle mismatch at {i}")
    replay answers (i+1) (k (Lvm.digestAt a 0))

def runFixture : OProg Bool → Bool
  | .ret ok => ok
  | .query q k =>
    let a := ByteArray.mk (keccak256 q.data.toList).toArray
    runFixture (k (Lvm.digestAt a 0))

def runTest (name : String) (matrix : VBMulti.Shared.MatrixEval) (pending : ByteArray) : IO Unit := do
  let load := fun (f : String) => IO.FS.readBinFile (".lake/fusion/" ++ name ++ f ++ ".bin")
  let raw ← load "front"
  let body ← load "body"
  let expected ← load "expected"
  let answers ← load "answers"
  IO.println (if name.isEmpty then "Dense circuit" else "Yukon matrix")
  replay answers 0 (checkRounds matrix pending raw body expected)
  -- Recompute all queries from the changed encoding in each case.
  -- Allow expansion of the changed body so the comparison checks the new result.
  for i in [1,824,824+16*65,824+16*141,824+16*216,4792,4863] do
    let bad := raw.set! i (raw[i]! ^^^ 1)
    let some front := Packed674.Front.expand bad | throw (IO.userError "unexpected decoding error")
    let changed := front.extract 840 logicalSize
    if runFixture (checkRounds matrix pending bad changed expected) then
      throw (IO.userError s!"unchanged result after mutation at {i}")
  IO.println "All seven mutations changed the result or caused rejection"

open Packed674.Unified.Terminal.Grid
def main (args : List String) : IO Unit := do
  runTest "" fixtureMatrix ByteArray.empty
  if args.contains "live" then
    runTest "live-" (localCache.direct productBank)
      (ByteArray.mk (Array.replicate 96 42))
