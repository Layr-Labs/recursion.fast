import SharedTerminal

open Lvm Lvm6 Lvm6.V Packed674.Unified.Terminal

private def pushWord (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 8).foldl (fun acc i => acc.push ((n >>> (8*i)).toUInt8)) b

def main : IO Unit := do
  let entries := rowsKG program liveLay
  IO.println s!"Actual terminal wiring has {entries.size} entries"
  let mut out := ByteArray.emptyWithCapacity (entries.size*24)
  for (c,i) in entries do
    out := pushWord out i
    out := pushWord out c.re.val.toNat
    out := pushWord out c.im.val.toNat
  IO.FS.writeBinFile ".lake/fusion/matrix.bin" out
