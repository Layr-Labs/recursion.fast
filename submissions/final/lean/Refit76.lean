import SinglePrice
import OpeningTrace76Risk
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Finset
open Trial.Entry.Opening.Trace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
set_option exponentiation.threshold 2048
def large (l : Fin 3) (d m b : Nat) :=
  univ.filter fun z => Domain.Marked (iid l z) d m b
theorem large_charge [Fintype Word] (l : Fin 3) (d m b w : Nat)
    (bound : (SinglePrice.bad (domainSize l) d m b).card * 2^264 ≤
      w * Fintype.card (Position l → Word)) :
    (large l d m b).card * 2^264 ≤ w * Fintype.card (Block l []) := by
  let e := Equiv.subtypeEquiv (iid l)
    (p := fun z => Domain.Marked (iid l z) d m b)
    (q := fun x => Domain.Marked x d m b) (fun _ => Iff.rfl)
  rw [large,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l)]
  rw [SinglePrice.bad,← Fintype.card_subtype] at bound
  exact bound
attribute [local irreducible] iid Domain.Marked large three
set_option linter.constructorNameAsVariable false
theorem refitted : ListPrice := by
  let e : Word ≃ Fin (2^64) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv _ e.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  let a := large 0 24837 119000 80
  let b := large 1 1555 9700 77
  let c := large 2 100 1022 76
  have sub : marked ⊆ three [] a b c := by
    intro t h
    simp only [marked,three,a,b,c,large,mem_union,mem_product,mem_univ,mem_filter,true_and,and_true,or_assoc] at h ⊢
    exact h
  unfold ListPrice
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card sub)) ?_
  have h := three_scale [] a b c (large_charge 0 24837 119000 80 41 (SinglePrice.layer0 hw))
    (large_charge 1 1555 9700 77 34 (SinglePrice.layer1 hw))
    (large_charge 2 100 1022 76 41 (SinglePrice.layer2 hw))
  rw [show (41:Nat)+34+41 = 116 by decide] at h
  exact h
theorem single_initial : risk14 [] ≤ (124 : NNReal) / 2^264 := initial refitted
end
end Packed674.Opening76Domain
#print axioms Packed674.Opening76Domain.single_initial
#print axioms Packed674.Opening76Domain.mask_initial
