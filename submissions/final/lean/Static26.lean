import Full26
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 800000
namespace Wide.Front
open RecursionFast Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Subfield32.Static Wide.Priced
theorem static_checks :
    wellFormed descent = true ∧ fixed descent = true ∧
    Lvm6.FD.hasOutF descent = false ∧ cost descent 0 ≤ 199000000000000 ∧
    sizeIR dec ≤ 761000 := by decide +kernel

theorem cache_layout (i : ℕ) (hi : i < 3) :
    4096 + Lvm6.XB.dB i + 3 ≤ extra ∧
    extra + (ht i + 1) * 1536 ≤ 4096 + 2 ^ ht i ∧
    cols i + 92 * 2 ^ ht i ≤ 2 ^ 35 := by
  interval_cases i <;> decide +kernel
end Wide.Front
