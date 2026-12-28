import PackedBundle0237Part1

set_option autoImplicit false

namespace Lvm6.V

/-- Extend a saturated length nibble with the block's continuation bytes. -/
private def readLzLength (input : ByteArray) (position length : Nat) : Option (Nat × Nat) := Id.run do
  if length < 15 then return some (position, length)
  let mut next := position
  let mut total := length
  while next < input.size do
    let byte := (input.get! next).toNat
    next := next + 1
    total := total + byte
    if byte < 255 then return some (next, total)
  return none

/-- Decode the generated LZ4 block, capped at its declared uncompressed size. -/
def expandRate3Block (input : ByteArray) (size : Nat) : Option ByteArray := Id.run do
  let mut output := ByteArray.emptyWithCapacity size
  let mut cursor := 0
  while cursor < input.size do
    let token := (input.get! cursor).toNat
    let some (first, literals) := readLzLength input (cursor + 1) (token / 16)
      | return none
    cursor := first + literals
    if cursor > input.size || output.size + literals > size then return none
    for j in [first:cursor] do
      output := output.push (input.get! j)
    if cursor == input.size then break
    if cursor + 2 > input.size then return none
    let gap := (input.get! cursor).toNat + 256 * (input.get! (cursor + 1)).toNat
    if gap == 0 || gap > output.size then return none
    let some (next, count) := readLzLength input (cursor + 2) (token % 16)
      | return none
    if output.size + count + 4 > size then return none
    for _ in [:count + 4] do
      output := output.push (output.get! (output.size - gap))
    cursor := next
  if output.size == size then return some output
  return none

end Lvm6.V
