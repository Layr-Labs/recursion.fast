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

-- Each earlier power of two occupies an input slot, not a product slot.
-- The other nonzero masks are numbered consecutively across the blocks.
def maskBlock (off width first : Nat) : Block :=
  let addr := (List.range (2^width)).map fun m =>
    if m == 0 then 0
    else if (m &&& (m-1)) == 0 then accStart + 2 * (off + m.log2)
    else accStart + 90 + 2 * (first + m - 2 - m.log2)
  ⟨off,width,⟨addr⟩⟩

def blocks : Array Block :=
  ⟨[maskBlock 0 8 0, maskBlock 8 8 247, maskBlock 16 7 494, maskBlock 23 7 614,
    maskBlock 30 7 734, maskBlock 37 7 854]⟩

end Packed674.Columns14.Internal
