import Terminal180
open RecursionFast
open Lvm6.Terminal180

def getD (a : ByteArray) (off : Nat) : Digest := Vector.ofFn fun i => a.get! (off + i.val)
def getN (a : ByteArray) (off : Nat) : Nat := Lvm.u64At a off

def replay (input : ByteArray) : IO Unit := do
  let vk := getD input 0
  let c := getD input 32
  let n := getN input 64
  let pi := input.extract 72 (72+n)
  let count := getN input (72+n)
  let mut off := 80+n
  let mut program := terminal vk c pi
  for i in [:count] do
    let m := getN input off
    off := off+8
    let q := input.extract off (off+m)
    let ans := getD input (off+m)
    off := off+m+32
    match program with
    | .ret b =>
      IO.println s!"early stop {b} at {i} of {count}"
      return
    | .query expected f =>
      if q != expected then
        IO.println s!"query mismatch {i} of {count} expected {expected.size} observed {q.size}"
        IO.println s!"prefix {expected.data.toList.take 10} vs {q.data.toList.take 10}"
        return
      program := f ans
  match program with
  | .ret b => IO.println s!"wire {n} trace {count} decision {b}"
  | .query _ _ => IO.println s!"trace exhausted at {count}"

def main (args : List String) : IO Unit := do
  for f in args do
    IO.println f
    replay (← IO.FS.readBinFile f)
