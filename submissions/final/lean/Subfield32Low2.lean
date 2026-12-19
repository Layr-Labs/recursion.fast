import Subfield32Low1
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
theorem point_pow_mem {i : Nat} (h : i < 32) : point (2^i) ∈ low := by
  have e := coordinates_exact ⟨i, by omega⟩
  change Lvm.FK.toBF64 ⟨(encode (2^i)).toUInt64⟩ ∈ low
  rw [e]
  exact coord_low i h


end Lvm6.Subfield32
