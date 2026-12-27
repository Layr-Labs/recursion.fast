import PackedBundle0335
import PackedExtChainSlots

open Packed674.Machine.Chain

-- A sparse row occupies 256 bytes. Its last eight words are implicit.
-- Check all sixteen rows, including the row whose word index is 1016.
example : (sparseDisk.drop 14).take 32 =
    (List.range 16).flatMap (fun i => [(760+32*i,64,24), (0,65,8)]) := by decide +kernel

example : (sparseDisk[38]?) = some (1144,64,24) := by decide +kernel
example : (sparseDisk[30]?) = some (1016,64,24) := by decide +kernel

def main : IO Unit := IO.FS.writeFile ".lake/fusion/spans.txt" (toString (schedule.tail.map Prod.snd))
