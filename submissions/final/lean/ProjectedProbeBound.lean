import ProjectedScalar
namespace Lvm6.ProjectedScheduleProof
open Finset ProjectedScalar ProjectedLedger
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

theorem projection_price {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty γ] [DecidableEq β]
    (f:α→β) (g:α→γ) (h:Function.Injective (fun x => (f x,g x)))
    (hc:Fintype.card α=Fintype.card β * Fintype.card γ) (B:Finset β) :
    fraction (univ.filter fun x => f x ∈ B) ≤ fraction B:=by
  have hcard:(univ.filter fun x => f x ∈ B).card≤(B ×ˢ (univ:Finset γ)).card:=
    card_le_card_of_injOn _ (fun _ hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩) h.injOn
  rw [card_product,card_univ] at hcard
  unfold fraction
  refine (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hcard) (by positivity)).trans_eq ?_
  rw [hc,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity)]

theorem union_price {α:Type} [Fintype α] [DecidableEq α]
    (A B:Finset α) : fraction (A∪B)≤fraction A + fraction B:=by
  unfold fraction
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) (by positivity)

theorem many_price {α F:Type} [Fintype α] [Fintype F] [DecidableEq α]
    (B:F → Finset α) (p:ℚ) (hp:∀ z,fraction (B z)≤p) :
    fraction (univ.biUnion B) ≤ Fintype.card F * p:=by
  have hs:=sum_le_sum (s:=(univ:Finset F)) (fun z _ => hp z)
  simp only [sum_const,card_univ,nsmul_eq_mul,fraction,← sum_div] at hs
  refine le_trans ?_ hs
  rw [← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)

theorem folded_fraction {α:Type} [Fintype α] [Nonempty α]
    (A:Finset α) (h l d b:ℕ)
    (hh:0 < h.choose 2)
    (ha:A.card * h.choose 2 * q^b ≤ q.choose 3 * (l^3 * (d^b * Fintype.card α))) :
    fraction A ≤ (((q+1)*bin l 2:ℕ) + ((bin q 3*l^3:ℕ):ℚ)/bin h 2)*((d:ℚ)/q)^b:=by
  have hq:0 < q:=by decide
  rw [bin_eq h,bin_eq q]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [fraction,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast:(A.card:ℚ) * h.choose 2 * q^b ≤
      (q.choose 3:ℚ) * (l^3 * (d^b * (Fintype.card α:ℚ))):=by exact_mod_cast ha
  push_cast
  exact le_trans (le_of_eq (by rw [← mul_assoc])) (hcast.trans_eq (by ring))

end
end Lvm6.ProjectedScheduleProof
