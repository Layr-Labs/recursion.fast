import PackedBundle0301
import PackedBundle0204

namespace Packed674
open RecursionFast Lvm Lvm6.V

-- A tensor of two length-two dual vectors contracts the two low address
-- bits. Normalize each vector to sum to one, so one multilinear evaluation
-- suffices per twist, even for an arbitrary #674 stack claim.
def dualCoordinates : FE2 × FE2 × FE2 := Id.run do
  let z := FE2.ofK FK.x
  let y : FE2 := ⟨0,1⟩
  let sz := twist32 z
  let sy := twist32 (twist32 y)
  let a := (sz + 1)⁻¹
  let b := (sy + 1)⁻¹
  let scale := (sz + 1) * (sy + 1) * (z + sz)⁻¹ * (y + sy)⁻¹
  return (a,b,scale)

def twist (n : Nat) (x : FE2) := Nat.repeat twist32 n x

-- Fold high address bits 15..20, then 2..7, leaving 8..14 for dot7.
abbrev Dot7 := List FE2 → List FE2 → List FE2 → Array FE2 → FE2

def projectWith (dot : Dot7) (eq : Equation) : FE2 := Id.run do
  let (a,b,scale) := dualCoordinates
  let mut total : FE2 := 0
  let mut power : FE2 := 1
  for k in [:4] do
    let lo := (a :: b :: eq.alphas.toList.drop 6).map (twist k)
    let hi := (eq.alphas.toList.take 6).map (twist k)
    let vals := eq.poly.map (twist k)
    let acc := dot lo hi vals.toList vals
    total := total + power * twist ((4-k)%4) acc
    power := power * eq.lambda
  return total * scale

-- Called after the recursive front has fixed its batched claim.
end Packed674
