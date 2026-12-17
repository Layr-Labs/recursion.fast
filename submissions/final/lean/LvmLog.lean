import TruncatedMerkleBad

namespace Lvm.FS

open RecursionFast

abbrev Bad := Multiproof.TruncatedMerkle.Bad

def badCount : Nat := fullBadCount + 3 * logCap * Multiproof.TruncatedMerkle.trimFiberCap

theorem not_bad_nil : ¬ Bad [] := Multiproof.TruncatedMerkle.not_bad_nil

theorem not_bad_of_append {L L₂ : Log} (h : ¬ Bad (L ++ L₂)) : ¬ Bad L :=
  Multiproof.TruncatedMerkle.not_bad_of_append h

open Classical in
theorem bad_step_frac {L : Log} {q : ByteArray}
    (h : ¬ Bad L) (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)])).card ≤ badCount :=
  Multiproof.TruncatedMerkle.card_declared_bad h fresh hlen

open scoped NNReal in
theorem badCount_div_le : (badCount : ℝ≥0) / 2 ^ 256 ≤ 7 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  have hlog : logCap ≤ 2 ^ Lvm6.Params17BS.logCapBits := by
    unfold logCap Lvm6.Params17BS.logCapBits; norm_num
  have hbound : badCount ≤
      19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * Multiproof.TruncatedMerkle.trimFiberCap := by
    unfold badCount fullBadCount
    exact Nat.add_le_add (Nat.mul_le_mul_left 19 hlog) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlog))
  rw [div_le_iff₀ (by positivity)]
  calc (badCount : ℝ≥0)
      ≤ ((19 * 2 ^ Lvm6.Params17BS.logCapBits + 3 * 2 ^ Lvm6.Params17BS.logCapBits * Multiproof.TruncatedMerkle.trimFiberCap : Nat) : ℝ≥0) :=
        Nat.cast_le.mpr hbound
    _ ≤ 7 * (2 : ℝ≥0)⁻¹ ^ 133 * 2 ^ 256 := by
        unfold Multiproof.TruncatedMerkle.trimFiberCap Lvm6.Params17BS.logCapBits
        norm_num

end Lvm.FS
