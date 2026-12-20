import MultiproofLoops

namespace Multiproof.Plan

open Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q

theorem openingLaterFacts {plan : List PE6} {lay : Layout6} {gate bits : Nat} {o : Open6Q}
    {cx : Ctx} {M : Mem} {p : Ptr}
    (h : SegsHold cx M p (openingLoops plan lay gate bits o p).2)
    (hA : SegsAssert M p (openingLoops plan lay gate bits o p).2)
    (hheight : o.path < o.h)
    (hk : ∀ c ∈ pchunks o.t, c.2 ≤ lay.K)
    (hg : ∀ i < 2 ^ lay.K, M.k (gate + i) = 1)
    (hb : ∀ j < o.t, ∀ z < o.h,
      M.k (bits + o.h * j + z) = 0 ∨ M.k (bits + o.h * j + z) = 1)
    {j layer : Nat} (hj : j < o.t) (hlayer : layer + 1 < o.path) :
    let base := lay.sb + eLane6 plan o.i0
    let curr := entryStart base o j (layer + 1 + 1)
    let previous := entryAnswer base o j (layer + 1)
    M.k curr = kOf 64 ∧
      ∀ l < 4, M.k (pathParentLane plan lay o j (layer + 1) l) =
        if M.k (bits + o.h * j + (layer + 1)) = 1
        then M.k (curr + 5 + l) else M.k (curr + 1 + l) := by
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := pchunks_cover hj
  obtain ⟨d, hd, hd1, hd2⟩ := chunks_cover (n := o.path - 1) (k := layer) (by omega)
  simp only [openingLoops] at h hA
  rw [hold_bind] at h
  rw [assert_bind] at hA
  obtain ⟨q, hq, hqA⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hc)
  rw [hold_bind] at hq
  rw [assert_bind] at hqA
  have hq2 := hq.2
  have hq2A := hqA.2
  rw [hold_bind] at hq2
  rw [assert_bind] at hq2A
  have hq3 := hq2.2
  have hq3A := hq2A.2
  rw [hold_bind] at hq3
  rw [assert_bind] at hq3A
  obtain ⟨r, hr, hrA⟩ := seqAll_both _ _ hq3.1 hq3A.1 _ (List.mem_map_of_mem hd)
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (hk c hc)
  have dlt : layer - d.1 < 2 ^ d.2 := by omega
  have jf : layer - d.1 + 2 ^ d.2 * (j - c.1) < 2 ^ [d.2, c.2].sum := by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add]
    have e := Nat.mul_le_mul_left (2 ^ d.2) (show j - c.1 + 1 ≤ 2 ^ c.2 by omega)
    rw [Nat.mul_add, Nat.mul_one] at e
    omega
  have flatten := unflat_two' (dc := d.2) (dx := c.2) (c := layer - d.1) (y := j - c.1) dlt hc3
  have hGate : M.k (gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) = 1 := by
    have hsize := realCount_le o.t c.1 c.2
    rw [show gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1) =
      gate + (2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) by omega]
    exact hg _ (by omega)
  have rows (stride : Nat) : stride * c.1 + stride * (j - c.1) = stride * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hc1]
  have layers (stride : Nat) : stride * d.1 + stride * (layer - d.1) = stride * layer := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hd1]
  have bitAddr : bits + o.h * c.1 + d.1 + 1 + (layer - d.1 + o.h * (j - c.1)) =
    bits + o.h * j + (layer + 1) := by have := rows o.h; omega
  have hNode := nodeLoop_specStrided hr hrA jf
    (by simpa [flatten, Lvm.Loop.dot] using hGate)
    (by
      rw [flatten]
      simp only [Lvm.Loop.dot, Nat.add_zero, Nat.one_mul]
      rw [bitAddr]
      exact hb j hj (layer + 1) (by omega))
  simp only [flatten, Lvm.Loop.dot, Nat.add_zero] at hNode
  dsimp only
  have rowAddresses := rows 13
  have levelAddresses := layers (o.t * 13)
  simp only [entryStart, Geometry.layerWord_node, prevAnswer_later]
  refine ⟨?_, ?_⟩
  · convert hNode.1 using 2 <;> nlinarith only [rowAddresses, levelAddresses]
  · intro l hl
    have result := hNode.2 l hl
    simp only [Nat.one_mul] at result
    rw [bitAddr] at result
    have swap (n : Nat) :
        lay.sb + eLane6 plan o.i0 + o.t * (5 + o.row / 8) + 13 * c.1 + d.1 * (o.t * 13) + o.t * 13 + n + l +
          (o.t * 13 * (layer - d.1) + 13 * (j - c.1)) =
        lay.sb + eLane6 plan o.i0 + (o.t * (5 + o.row / 8) + (layer + 1) * o.t * 13 + j * 13) + n + l := by
      nlinarith only [rowAddresses, levelAddresses]
    rw [swap 5, swap 1] at result
    by_cases projected : l = 3
    · simp only [priorBase, priorStride, pathParentLane, projected, ite_true, projectionCell,
        Nat.one_mul, Lvm.Loop.dot, Nat.add_zero] at result ⊢
      have offsets := layers o.t
      convert result using 2 <;> nlinarith only [rowAddresses, levelAddresses, offsets]
    · simp only [priorBase, priorStride, pathParentLane, projected, ite_false, prevAnswer_later,
        Lvm.Loop.dot, Nat.add_zero] at result ⊢
      convert result using 2 <;> nlinarith only [rowAddresses, levelAddresses]

end Multiproof.Plan
