import PackedTower
import PackedBundle0171Part1
import PackedBundle0301
import PackedBatch

section ScopePackedTensor


namespace Packed674
open LeanVM.Parameters Lvm6.Ring
noncomputable section

def coord {F : Type} [Field F] (s : F ≃+* F) (z : F) := (s z + 1)⁻¹
def factor {F : Type} [Field F] (s : F ≃+* F) (z : F) := (s z + 1) * (z + s z)⁻¹

theorem normalized {F : Type} [Field F] [CharP F 2] (s : F ≃+* F) (z : F) (h : z ≠ s z) :
    low s z = factor s z * (1 + coord s z) ∧ high s z = factor s z * coord s z := by
  have hn : s z + 1 ≠ 0 := by
    intro he
    have he' : s z = 1 := by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left he
    exact h ((s.injective (he'.trans (map_one s).symm)).trans he'.symm)
  have hc : (s z + 1) * (s z + 1)⁻¹ = 1 := mul_inv_cancel₀ hn
  simp only [low, high, factor, coord, div_eq_mul_inv, sub_eq_add_neg, CharTwo.neg_eq]
  constructor
  · rw [mul_add, mul_one, mul_right_comm (s z + 1), hc, one_mul, ← add_one_mul,
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [mul_right_comm (s z + 1), hc]

theorem tensor {F : Type} [Field F] [CharP F 2] (s t : F ≃+* F)
    (z y : F) (nz : z ≠ s z) (ny : y ≠ t y) (i : Fin 4) :
    let a := coord s z
    let b := coord t y
    ![low s z * low t y, high s z * low t y, low s z * high t y, high s z * high t y] i =
      (factor s z * factor t y) * ![(1+a)*(1+b), a*(1+b), (1+a)*b, a*b] i := by
  have hz := normalized s z nz
  have hy := normalized t y ny
  simp only [hz.1,hz.2,hy.1,hy.2]
  fin_cases i <;> exact mul_mul_mul_comm _ _ _ _

end
end Packed674

end ScopePackedTensor

section ScopePackedDecode




namespace Packed674
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
noncomputable section

def limbs (x : E2) : Fin 4 → K :=
  ![lo32K x.re, hi32K x.re, lo32K x.im, hi32K x.im]

theorem limbs_low (x : E2) (i : Fin 4) : limbs x i ∈ Lvm6.Subfield32.low := by
  fin_cases i
  · exact lo32K_mem_low _
  · exact hi32K_mem_low _
  · exact lo32K_mem_low _
  · exact hi32K_mem_low _

def decode (z : Idx → E2) (i : Addr) : K :=
  let p := address.symm i
  limbs (z p.1) p.2

theorem decode_low (z : Idx → E2) (i : Addr) : decode z i ∈ Lvm6.Subfield32.low :=
  limbs_low _ _

theorem pack_decode (z : Idx → E2) : pack (decode z) = z := by
  funext j
  simp only [pack, decode, Equiv.symm_apply_apply]
  have h (x : K) : ofK2 (lo32K x) + ofK2 g * ofK2 (hi32K x) = ofK2 x := by
    rw [← map_mul, ← map_add, ← eq_lo32K_add_hi32K]
  have hy : Y = omegaE2 := by
    change (⟨FK.toBF64 0, FK.toBF64 1⟩ : E2) = ⟨0,1⟩
    rw [FK.toBF64_zero, FK.toBF64_one]
  change ofK2 (lo32K (z j).re) + ofK2 g * ofK2 (hi32K (z j).re) +
    Y * (ofK2 (lo32K (z j).im) + ofK2 g * ofK2 (hi32K (z j).im)) = z j
  rw [h, h, hy, mul_comm]
  exact (eq_re_add_im _).symm

theorem decode_pack (q : Addr → K) (hq : ∀ i, q i ∈ Lvm6.Subfield32.low) :
    decode (pack q) = q := by
  funext i
  obtain ⟨⟨j,k⟩, rfl⟩ := address.surjective i
  apply (algebraMap K E2).injective
  rw [← show ofK2 = algebraMap K E2 from rfl, unpack _ (decode_low _) j k,
    pack_decode, ← unpack _ hq j k]

theorem decoded_batch_bound (z : Idx → E2) (w : Addr → E2) (t a b c : E2)
    (h : t ≠ ∑ i, w i * ofK2 (decode z i)) :
    (univ.filter fun r : E2 =>
      (∑ k, inferred sigma t a b c k * r ^ k.val) =
      ∑ j, (∑ k : Fin 4, r ^ k.val * column w j k) * z j).card ≤ 3 := by
  simpa only [pack_decode] using packed_batch_bound (decode z) (decode_low z) w t a b c h

-- Count accepted ground draws including the independent 64-bit fee lane.
-- Fix the extracted candidate and all three answers before this draw.
theorem paid_batch_bound (z : Idx → E2) (w : Addr → E2) (t a b c : E2)
    (h : t ≠ ∑ i, w i * ofK2 (decode z i)) :
    2^139 * (univ.filter fun d : E =>
      Lvm6.powOKT (Wire.fee 4) d ∧
      (∑ k, inferred sigma t a b c k * (e2OfE d) ^ k.val) =
      ∑ j, (∑ k : Fin 4, (e2OfE d) ^ k.val * column w j k) * z j).card ≤
    1895 * 2^192 := by
  let bad := fun r : E2 => (∑ k, inferred sigma t a b c k * r ^ k.val) =
      ∑ j, (∑ k : Fin 4, r ^ k.val * column w j k) * z j
  rw [Lvm6.card_powOKT_prod (T := Wire.fee 4) (by decide) bad]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (decoded_batch_bound z w t a b c h)))
    (by decide)

end
end Packed674

end ScopePackedDecode
