import PackedBundle0312

namespace Lvm6.Balanced
open scoped Classical
open Finset

/-- Only the set of repeated positions is needed. Fix its enumeration from
the set itself so the decoder need not store the order of the witnesses. -/
theorem subset_repeat_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r ≤
      n.choose r * n ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Repeats r w}
  let T := (univ : Finset (Fin n)).powersetCard r
  have hw (w : Bad) : ∃ t : ↥T, ∀ i ∈ t.val, ∃ j, j < i ∧ w.val i = w.val j := by
    obtain ⟨a,b,inj,h⟩ := w.property
    refine ⟨⟨univ.image a,mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩,?_⟩
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    · intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact ⟨b k,h k⟩
  choose t ht using hw
  let enum (u : ↥T) := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥u.val = r by rw [Fintype.card_coe]; exact (mem_powersetCard.mp u.property).2)).symm
  let a (u : ↥T) (i : Fin r) := (enum u i).val
  have hi (u : ↥T) : Function.Injective (a u) :=
    fun _ _ e => (enum u).injective (Subtype.ext e)
  have ex (w : Bad) (i : Fin r) : ∃ j, j < a (t w) i ∧ w.val (a (t w) i) = w.val j :=
    ht w _ (enum (t w) i).property
  choose b he using ex
  let enc : Bad × (Fin r → S) → (↥T × (Fin r → Fin n)) × (Fin n → S) :=
    fun p ↦ ((t p.1,b p.1), overwrite (a (t p.1)) p.1.val p.2)
  have hinj : Function.Injective enc := by
    rintro ⟨w,v⟩ ⟨w',v'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨⟨ha,hb⟩,eq⟩ := h
    have h' := he w'
    rw [← ha, ← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁,e₂⟩ := recover (hi _) (he w) h' eq
    exact Prod.ext (Subtype.ext e₁) e₂
  simpa only [Bad,T,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,card_powersetCard,card_univ] using Fintype.card_le_of_injective enc hinj
end Lvm6.Balanced
