import PackedBundle0323

namespace Packed674.Wire
open RecursionFast Lvm Lvm6.Balanced LeanVM.Parameters Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

-- The first challenge is ticketed. The immediately following advance
-- supplies the second field element with all 128 remaining bits free.
def pairCharge (price : Nat) (bad : Finset (E2 × E2)) :=
  univ.filter fun p : Digest × Digest =>
    ticket p.1 < fee price ∧ (fieldOf p.1,fieldOf p.2) ∈ bad

theorem pair_aux (price : Nat) (bad : Finset (E2 × E2)) (S : Finset (Digest × Digest))
    (ok : ∀ v ∈ S, ticket v.1 < fee price ∧ (fieldOf v.1,fieldOf v.2) ∈ bad) :
    S.card ≤ bad.card * fee price * (2^64 * (2^64 * 2^64)) := by
  have prop (p : ↥S) := ok p.val p.property
  let enc : ↥S →
      (↥bad × Fin (fee price)) × LatePoint.Coordinate × LatePoint.Coordinate × LatePoint.Coordinate :=
    fun p => ((⟨(fieldOf p.val.1,fieldOf p.val.2),(prop p).2⟩,⟨ticket p.val.1,(prop p).1⟩),
      LatePoint.lanes p.val.1 3,LatePoint.lanes p.val.2 2,LatePoint.lanes p.val.2 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · exact fields_inj (congrArg (fun p => p.1.1.val.1) h)
        (congrArg (fun p => p.1.2.val) h) (congrArg (fun p => p.2.1) h)
    · apply LatePoint.lanes_injective
      have low := FE2.toE2_injective (show fieldOf a.val.2 = fieldOf b.val.2 from
        congrArg (fun p => p.1.1.val.2) h)
      funext i
      fin_cases i
      · rw [packed_word,packed_word]
        exact congrArg (fun w : FE2 => w.re.val.toBitVec.toFin) low
      · rw [packed_word,packed_word]
        exact congrArg (fun w : FE2 => w.im.val.toBitVec.toFin) low
      · exact congrArg (fun p => p.2.2.1) h
      · exact congrArg (fun p => p.2.2.2) h
  simpa only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin] using
    Fintype.card_le_of_injective enc he

private theorem satisfies {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] : ∀ v ∈ s.filter p, p v := fun _ h => (mem_filter.mp h).2

set_option linter.constructorNameAsVariable false in
theorem pair_card (price : Nat) (bad : Finset (E2 × E2)) :
    (pairCharge price bad).card ≤ bad.card * fee price * (2^64 * (2^64 * 2^64)) := by
  exact pair_aux price bad _ (satisfies univ (fun v : Digest × Digest =>
    ticket v.1 < fee price ∧ (fieldOf v.1,fieldOf v.2) ∈ bad))

theorem pair_budget (price : Nat) (bad : Finset (E2 × E2)) (h : bad.card ≤ price * 2^128) :
    (pairCharge price bad).card * 2^139 ≤ 1895 * 2^512 := by
  have hf : price * fee price ≤ 1895 * 2^53 := Nat.mul_div_le _ _
  have small : bad.card * fee price ≤ 1895 * 2^53 * 2^128 :=
    (Nat.mul_le_mul_right _ h).trans (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hf)
  exact (Nat.mul_le_mul_right _ ((pair_card price bad).trans
    (Nat.mul_le_mul_right _ small))).trans (by decide)

end
end Packed674.Wire
