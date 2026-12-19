/-
  Export raw (index, coefficient) pairs from the deployed Lean program.
  This is a development utility, outside the certified submission.
-/
import Lvm6NodeTiQ
import Lvm6VPhiChkG
open Lvm6.V Lvm6.Node.Ti Lvm6.Node.LayQ
def add64 (b : ByteArray) (w : UInt64) : ByteArray := Id.run do
  let mut a := b
  for i in [:8] do
    a := a.push (w >>> (8 * i).toUInt64).toUInt8
  return a

def main (argv : List String) : IO Unit := do
  let start ← IO.monoMsNow
  let a := rowsKG progQ6_6 layQ6
  IO.println s!"raw pairs {a.size} computed in {(← IO.monoMsNow) - start} ms"
  let h ← IO.FS.Handle.mk (argv.headD "q.rows") .write
  let mut b := ByteArray.emptyWithCapacity (24 * 8192)
  for (v, ix) in a do
    if ix ≥ 2^64 then throw (IO.userError "index overflow")
    b := add64 (add64 (add64 b ix.toUInt64) v.re.val) v.im.val
    if b.size ≥ 24 * 8192 then
      h.write b
      b := ByteArray.emptyWithCapacity (24 * 8192)
  h.write b
  IO.println s!"exported {(← IO.monoMsNow) - start} ms"
