import PackedBundle0037

namespace Packed674.Columns14.Internal
open Lvm
set_option autoImplicit false

def accStart := 245799
def widths : List Nat := [8,8,7,7,7,7]
def yUnit : FE2 := ⟨0,1⟩

-- Address table for the six multilinear product expansions.
structure Block where
  offset : Nat
  width : Nat
  addr : Array Nat

def blocks : Array Block := Id.run do
  let mut out := #[]
  let mut off := 0
  let mut next := accStart+90
  for width in widths do
    let mut addr := #[0]
    for mask in [1:2^width] do
      let bit := (mask &&& (mask ^^^ (mask-1))).log2
      if mask == 2^bit then
        addr := addr.push (accStart+2*(off+bit))
      else
        addr := addr.push next
        next := next+2
    out := out.push ⟨off,width,addr⟩
    off := off+width
  return out

end Packed674.Columns14.Internal
