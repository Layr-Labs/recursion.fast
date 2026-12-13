import DPackBAdjoint
import DPackBShort

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner VerifierProgram Polynomial Finset
open scoped ENNReal

abbrev A : ℕ := 1056873-5
abbrev d : ℕ := 2^17-1+6
noncomputable abbrev cand (cs : List (ℕ × ℕ × Word)) := tupleList dom (packed cs) (A-1) d

def Good (cs : List (ℕ × ℕ × Word)) (Φ : List E2 → E2) (c t ρ : E2) : Prop :=
  ∀ P ∈ cand cs, Lvm6.Subfield32.Deployed.denE 17 (packedWeight Φ ρ) P = c-conjE t+ρ*t →
    Lvm6.Subfield32.Deployed.denE 17 Φ (unpack P) = c

open Classical in
theorem bad_card (cs : List (ℕ × ℕ × Word)) (Φ : List E2 → E2) (c t : E2) :
    (univ.filter fun ρ : E2 ↦ ¬ Good cs Φ c t ρ).card ≤ 445 := by
  let bad (P : Tup E2 5) := univ.filter fun ρ : E2 ↦
    Lvm6.Subfield32.Deployed.denE 17 (packedWeight Φ ρ) P = c-conjE t+ρ*t ∧ Lvm6.Subfield32.Deployed.denE 17 Φ (unpack P) ≠ c
  have hcov : (univ.filter fun ρ : E2 ↦ ¬ Good cs Φ c t ρ) ⊆ (cand cs).biUnion bad := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and, Good, not_forall, exists_prop] at hρ
    obtain ⟨P,hP,hT,hF⟩ := hρ
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨mem_univ _,hT,hF⟩⟩
  refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
  have hone : ∀ P, (bad P).card ≤ 1 := by
    intro P
    apply card_le_one.mpr
    intro r hr s hs
    by_contra hne
    have h₁ := (mem_filter.mp hr).2
    have h₂ := (mem_filter.mp hs).2
    exact h₁.2 (rejected_except_one (κ:=17) (by decide) P Φ c t r s hne h₁.1 h₂.1)
  calc
    _ ≤ ∑ _P ∈ (cand cs), 1 := Finset.sum_le_sum fun P _ ↦ hone P
    _ = (cand cs).card := by simp
    _ ≤ jl (2^23) (A-1) d := card_tupleList_le_jl _ _ _ _ (by decide)
    _ ≤ 445 := by decide +kernel

open Classical in
theorem card_head (S : Finset E2) :
    (univ.filter fun u : Fin 2 → E2 ↦ u 0 ∈ S).card = S.card * Fintype.card E2 := by
  calc
    _ = (S ×ˢ (univ : Finset (Fin 1 → E2))).card := by
      apply Finset.card_equiv (Fin.consEquiv fun _ : Fin 2 ↦ E2).symm
      intro u
      simp
    _ = _ := by simp

open Classical in
theorem mass (J : List (ℕ × ℕ × Word) → Prop) (cs : List (ℕ × ℕ × Word)) (hJ : J cs)
    (Φ : List E2 → E2) (c t : E2) :
    grpE E2 11 1 (fun u ↦ ¬ (J cs ∧ Good cs Φ c t (u 0))) ≤ Lvm6.Subfield32.Deployed.εW := by
  let S := univ.filter fun ρ : E2 ↦ ¬ Good cs Φ c t ρ
  have heq : (univ.filter fun u : Fin 2 → E2 ↦ ¬ (J cs ∧ Good cs Φ c t (u 0))) =
      univ.filter fun u : Fin 2 → E2 ↦ u 0 ∈ S := by ext u; simp [S,hJ]
  have hc : S.card ≤ 445 := bad_card cs Φ c t
  unfold grpE
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹^11 * ((445 * Fintype.card E2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)^(1+1) := by
      gcongr
      refine (Finset.card_le_card (t := univ.filter fun u : Fin 2 → E2 ↦ u 0 ∈ S) ?_).trans ?_
      · intro u hu
        simp only [mem_filter,mem_univ,true_and] at hu ⊢
        exact mem_filter.mpr ⟨mem_univ _,fun hh ↦ hu ⟨hJ,hh⟩⟩
      · rw [card_head]
        exact Nat.mul_le_mul_right _ hc
    _ ≤ Lvm6.Subfield32.Deployed.εW := by
      rw [card_E2]
      apply (ENNReal.toReal_le_toReal (by finiteness) (by unfold Lvm6.Subfield32.Deployed.εW; finiteness)).mp
      norm_num [Lvm6.Subfield32.Deployed.εW, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_mul]

/-- The deployed two-draw/11-bit Fiat--Shamir group. The last three read
  scalar slots are structural zeros in the compact codec. The second draw is a wire-compatible pad. -/
noncomputable def roundSpec (J : List (ℕ × ℕ × Word) → Prop) (Φ : List E2 → E2) (c : E2) :
    Spec (roundP chalE2Q 11) (fun h ↦ J (commits h))
      (fun r h ↦ J (commits h) ∧ Good (commits h) Φ c r.u₀ r.α) Lvm6.Subfield32.Deployed.εW 0 0 := by
  unfold roundP
  have h0 : 0 ≤ Lvm6.Subfield32.Deployed.εW := bot_le
  refine (readFSpec chalE2Q (Inv:=J) h0).bind' fun t ↦ ?_
  refine (readFSpec chalE2Q (Inv:=J) h0).bind' fun w ↦ ?_
  refine (readFSpec chalE2Q (Inv:=J) h0).bind' fun c₀ ↦ ?_
  refine (readFSpec chalE2Q (Inv:=J) h0).bind' fun c₁ ↦ ?_
  refine (chalE2Q.grpSpec 11 1 (by decide) J
    (fun u cs ↦ J cs ∧ Good cs Φ c t (u 0)) Lvm6.Subfield32.Deployed.εW Lvm6.Subfield32.Deployed.εW_lt_one
    (fun cs hJ ↦ mass J cs hJ Φ c t)).bind' fun v ↦ ?_
  exact Spec.ret (Post := fun (r : Rnd E2) h ↦ J (commits h) ∧ Good (commits h) Φ c r.u₀ r.α)
    ⟨t,w,c₀,c₁,v.getD 0 0,v.getD 1 0⟩

end Lvm6.Subfield32.Deployed.PackB
