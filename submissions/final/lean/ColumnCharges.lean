import RS130Dual

namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 2048

/-- Keep the actual band count, so that different regimes can share a budget. -/
theorem band_union_exact {Ω T : Type*} [Fintype Ω] (bad : Finset Ω)
    (bands : Finset T) (event : T → Finset Ω)
    (cover : ∀ o ∈ bad, ∃ t ∈ bands, o ∈ event t)
    (bound : ∀ t ∈ bands, (event t).Nonempty →
      Real.log ((2 : ℝ)^264) ≤ Real.log ((Fintype.card Ω : ℝ) / (event t).card)) :
    bad.card * 2^264 ≤ bands.card * Fintype.card Ω := by
  have count (t) (ht : t ∈ bands) : (event t).card * 2^264 ≤ Fintype.card Ω := by
    rcases (event t).eq_empty_or_nonempty with h|h
    · simp [h]
    have hb : (0 : ℝ) < (event t).card := by exact_mod_cast card_pos.mpr h
    have hn := hb.trans_le (Nat.cast_le.mpr (card_le_univ (event t)))
    have p := (Real.log_le_log_iff (by positivity) (div_pos hn hb)).mp (bound t ht h)
    rw [le_div_iff₀ hb,mul_comm] at p
    exact_mod_cast p
  have incl : bad ⊆ bands.biUnion event := fun o ho => mem_biUnion.mpr (cover o ho)
  have size := (card_le_card incl).trans card_biUnion_le
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [sum_mul]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum count

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N W : Nat} {ε : ℝ}

theorem count_witnesses_exact [instJ : DecidableEq J] (v : I ↪ F)
    (C : Cover (Fintype.card J) (Fintype.card I) d m N W ε)
    (bad : Finset (J → I))
    (wit : ∀ x ∈ bad, ∃ P p, P.card ≤ W ∧ Witness v x P p d m N ε) :
    bad.card * 2^264 ≤ C.count * Fintype.card (J → I) := by
  have he : instJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst instJ
  choose! P p data using wit
  have good := fun x hx => (data x hx).2
  let event := fun i => bad.filter fun x => ∀ j,
    (j ∈ P x → (C.mix i).lo ≤ p x j) ∧ (j ∉ P x → p x j ≤ (C.mix i).hi)
  suffices h : bad.card * 2^264 ≤ (univ : Finset (Fin C.count)).card * Fintype.card (J → I) by
    simpa only [card_univ,Fintype.card_fin] using h
  refine band_union_exact bad univ event ?_ ?_
  · intro x hx
    obtain ⟨y,lo,hi,split⟩ := cutoff (P x) (p x) (good x hx).2.2.2.2.1 (good x hx).2.2.2.2.2
    obtain ⟨i,left,right⟩ := C.covers y lo hi
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨hx,fun j => ?_⟩⟩
    exact ⟨fun h => left.trans ((split j).1 h),fun h => ((split j).2 h).trans right⟩
  · intro i _ ne
    exact mixture_bound v _ ne P p (fun x hx => (data x (mem_filter.mp hx).1).1) (fun x hx => good x (mem_filter.mp hx).1)
      (C.mix i) (C.valid i) (fun _ hx => (mem_filter.mp hx).2)

/-- Union bound for two predicates, with no disjointness requirement. -/
theorem join_charges {Ω : Type} [Fintype Ω] (s : Finset Ω) {a b : ℕ}
    {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]
    (hp : (s.filter p).card * 2^264 ≤ a * Fintype.card Ω)
    (hq : (s.filter q).card * 2^264 ≤ b * Fintype.card Ω) :
    (s.filter fun x => p x ∨ q x).card * 2^264 ≤ (a+b) * Fintype.card Ω := by
  rw [filter_or,add_mul]
  exact (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
    (by rw [add_mul]; exact Nat.add_le_add hp hq)

end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess
