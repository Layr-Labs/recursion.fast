import PrivateLayout
import MaskProduct

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def allocated (b : Block) : List Nat :=
  ((List.range b.addr.size).filter (fun m => Algebra.rest m != 0)).map (b.addr.getD · 0)

def correct (b : Block) : Bool :=
  b.addr.size == 2^b.width && b.addr.getD 0 1 == 0 &&
  (List.range b.width).all (fun i => b.addr.getD (2^i) 0 == accStart+2*(b.offset+i))

-- Traverse the addresses in order. Indexing the same linked list once
-- per mask makes the kernel spend quadratic time checking the layout.
def sequential (b : Block) : List Nat :=
  (b.addr.toList.zipIdx.filter (fun x => Algebra.rest x.2 != 0)).map Prod.fst

theorem sequential_eq (b : Block) : sequential b = allocated b := by
  have eq : b.addr.toList.zipIdx =
      (List.range b.addr.size).map (fun i => (b.addr.getD i 0,i)) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      have hi : i < b.addr.size := by simpa using h
      simp [Array.getD_eq_getD_getElem?,hi]
  rw [sequential,eq,List.filter_map,List.map_map]
  rfl

def layout : Bool :=
  blocks.toList.map Block.width == widths &&
  blocks.toList.map Block.offset == [0,8,16,23,30,37] &&
  blocks.toList.all correct &&
  blocks.toList.flatMap sequential == (List.range 974).map (fun i => accStart+90+2*i)

theorem layout_checked : layout = true := by decide +kernel

end Packed674.Columns14.Internal
