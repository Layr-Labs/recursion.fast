import PackedBundle0103
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
private theorem point_mem_of_basis (S : Subfield K) (hb : ∀ c, c < 32 → Whir.basisVec c ∈ S)
    {x : Nat} (h : x < 2^32) : point x ∈ S := by
  rw [Whir.ofBits_eq_sum h]
  apply S.sum_mem
  intro j hj
  by_cases t : x.testBit j
  · rw [if_pos t]
    exact hb j (Finset.mem_range.mp hj)
  · rw [if_neg t]
    exact S.zero_mem

theorem point_mem {x : Nat} (h : x < 2^32) : point x ∈ low :=
  point_mem_of_basis low (fun _ hj => point_pow_mem hj) h

theorem vanishingAt_mem {i : Nat} (hi : i ≤ 32) {x : K} (hx : x ∈ low) :
    Whir.vanishingAt i x ∈ low := by
  unfold Whir.vanishingAt
  exact low.prod_mem fun v hv => low.add_mem hx (point_mem
    (lt_of_lt_of_le (Finset.mem_range.mp hv) (Nat.pow_le_pow_right (by decide) hi)))

theorem normVanishingAt_mem {i : Nat} (hi : i < 32) {x : K} (hx : x ∈ low) :
    Whir.normVanishingAt i x ∈ low := by
  unfold Whir.normVanishingAt
  exact low.mul_mem (vanishingAt_mem (by omega) hx)
    (low.inv_mem (vanishingAt_mem (by omega) (point_pow_mem hi)))

end Lvm6.Subfield32
