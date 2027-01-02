import DynamicMatrix76Compact
import Rate3PhiCorrection
namespace Trial.Entry.DynamicMatrix.Compact
set_option autoImplicit false
private def unpackDigit (c : UInt8) : Nat :=
  let v := c.toNat
  if 97 ≤ v then v - 71 else if v = 95 then 63 else if 65 ≤ v then v - 65
  else if 48 ≤ v then v + 4 else if v = 45 then 62 else 63
def unpackData (str : String) (size : Nat) : Option String := do
  let src := str.toUTF8
  let mut packed := ByteArray.emptyWithCapacity (src.size * 3 / 4)
  let mut pending := 0
  let mut bits := 0
  for i in [:src.size] do
    pending := pending * 64 + unpackDigit (src.get! i)
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      packed := packed.push (pending >>> bits).toUInt8
      pending := pending % (2 ^ bits)
  guard (pending = 0)
  String.fromUTF8? (← Lvm6.V.expandRate3Block packed size)
end Trial.Entry.DynamicMatrix.Compact
