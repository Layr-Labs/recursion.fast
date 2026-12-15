import Address180

/- This file examines the geometric consequence of an address-count bound.
   It makes no assumption about which heights are likely to be damaged. -/
namespace Wire180
open RecursionFast Risk180
noncomputable section
set_option autoImplicit false

/-- Leaves at or below a tree node, enumerated by the natural binary index. -/
def span (height index : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ height)).image (fun i => index * 2 ^ height + i)

lemma sizeSpan (height index : ℕ) : (span height index).card = 2 ^ height := by
  unfold span
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),Finset.card_range]

/-- Erasing every conflicting subtree of height at most h. -/
def lost (tree : Fin 256) (h : ℕ) (S : Finset Address) : Finset ℕ :=
  S.biUnion fun a => match a with
    | none => ∅
    | some (t,y,i) => if t = tree ∧ y.val ≤ h then span y.val i.val else ∅

lemma lost_le (tree : Fin 256) (h : ℕ) (S : Finset Address) :
    (lost tree h S).card ≤ S.card * 2 ^ h := by
  apply Finset.card_biUnion_le_card_mul
  intro a _
  rcases a with _ | ⟨t,y,i⟩
  · simp
  · simp only
    split
    · rename_i hv
      rw [sizeSpan]
      exact Nat.pow_le_pow_right (by decide) hv.2
    · simp

/-- One simultaneous event for every height and tree, charged per query. -/
theorem allHeights {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => ∃ t k, 239 * 2^k < (lost t k (damaged wire l)).card)
      p [] : ℝ) ≤ (n:ℝ)/2^135 := by
  apply le_trans _ (wireBound p n h hn)
  apply NNReal.coe_le_coe.mpr
  apply prob_mono
  rintro _ l ⟨t,k,hl⟩
  by_contra! few
  have c : (damaged wire l).card ≤ 239 := by omega
  exact (not_lt.mpr ((lost_le t k _).trans (Nat.mul_le_mul_right _ c))) hl

/-- The cardinality condition alone allows one child immediately below each root.
    Its span exceeds the agreement end at all three levels. This says nothing
    about the probability that a particular log gives rise to this pattern. -/
theorem topObstacle :
    2111260 < (span 25 0).card ∧ 376496 < (span 24 0).card ∧
    69492 < (span 23 0).card := by
  simp only [sizeSpan]
  decide

/-- The bottom levels fit within a 1/16 relative allowance at these cutoffs. -/
theorem smallLoss :
    16 * (239 * 2^9) < (2111260:ℕ) ∧ 16 * (239 * 2^6) < (376496:ℕ) ∧
    16 * (239 * 2^4) < (69492:ℕ) := by decide

#print axioms Wire180.allHeights
#print axioms Wire180.topObstacle
end
end Wire180
