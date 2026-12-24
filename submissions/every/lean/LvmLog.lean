import TruncatedMerkleBad

namespace Lvm.FS

open RecursionFast

abbrev Bad := Multiproof.TruncatedMerkle.Bad

def badCount : Nat := fullBadCount + 3 * 2 ^ 124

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
  unfold badCount fullBadCount
  rw [div_le_iff₀ (by positivity)]
  norm_num

end Lvm.FS
