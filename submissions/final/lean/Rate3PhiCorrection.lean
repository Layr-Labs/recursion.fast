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

/-- Read the coefficient corrections grouped by constraint slot and matrix. -/
def readRate3Correction (data : ByteArray) : RK := Id.run do
  let (count, start) := rdVar data 0
  let mut cursor := start
  let mut coefficients := #[]
  for _ in [:min count ((data.size - start) / 16)] do
    coefficients := coefficients.push ((⟨⟨(rdW64 data cursor).toUInt64⟩,
      ⟨(rdW64 data (cursor + 8)).toUInt64⟩⟩ : Lvm.FE2))
    cursor := cursor + 16
  let (number, start) := rdVar data cursor
  cursor := start
  let mut x := 0
  let mut runs := Array.mkEmpty number
  for _ in [:min number ((data.size - start) / 2)] do
    let (tag, next) := rdVar data cursor
    let (width, first) := rdVar data next
    x := x + tag / 4
    cursor := first
    let mut y := 0
    let mut lines := Array.mkEmpty width
    for _ in [:min width ((data.size - first) / 2)] do
      let (dy, next) := rdVar data cursor
      let (coef, after) := rdVar data next
      y := y + dy
      lines := lines.push (⟨coefficients.getD coef 0, y, false⟩ : RL)
      cursor := after
    runs := runs.push (x, tag % 4, lines)
  return ⟨runs⟩

end Lvm6.V
