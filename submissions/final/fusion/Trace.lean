import Solution
open RecursionFast

private def word (p : ByteArray) (i : Nat) :=
  (List.range 8).foldl (fun x j => x + (p[i+j]!.toNat <<< (8*j))) 0

def check (p : ByteArray) (offset i n : Nat) : OProg Bool → IO Unit
  | .ret ok => do
    IO.println s!"Verifier returned {ok} after {i}/{n} queries"
    unless ok && i == n && offset+8+4768 == p.size do throw (IO.userError "replay failure")
  | .query q k => do
    if i ≥ n || offset+8 > p.size then throw (IO.userError s!"unexpected query {i}")
    let m := word p offset
    let a := offset+8
    if a+m+32 > p.size then throw (IO.userError "bad query length")
    let actual := p.extract a (a+m)
    if q != actual then
      let first := (List.range (min q.size m)).find? (fun j => q[j]! != actual[j]!)
      throw (IO.userError s!"query {i} length {q.size} vs {m}, first difference {first}")
    if i%100 == 0 then IO.println s!"Matched {i}/{n}"
    check p (a+m+32) (i+1) n (k (Lvm.digestAt p (a+m)))

/-- Replay the actual signed file's query list. The harness checks its signature separately. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a fixture directory")
  let p ← IO.FS.readBinFile (dir ++ "/step16.bin")
  let vk ← IO.FS.readBinFile (dir ++ "/vk")
  let c ← IO.FS.readBinFile (dir ++ "/stmt")
  let len := word p 0
  let n := word p (8+len)
  unless len ≤ 1048576 && vk.size == 32 && c.size == 32 && n ≤ 16384 do
    throw (IO.userError "invalid trace")
  let raw := p.extract 8 (8+len)
  IO.println s!"Final proof has {len} bytes and {n} queries"
  check p (16+len) 0 n (RecursionFast.Challenge.submission.V (Lvm.digestAt vk 0) (Lvm.digestAt c 0) raw)

