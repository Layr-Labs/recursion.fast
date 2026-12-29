import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
attribute [local instance high] Module.Flat.self
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section KFix5
open Polynomial
theorem kfix_normal_of_finite (K L:Type*) [Field K] [Field L] [Finite L] [Algebra K L] :
    Normal K L:=by
  have:Fintype L:=Fintype.ofFinite L
  have hq:1 < Fintype.card L:=Fintype.one_lt_card
  have hroot : ∀ x:L,aeval x (X ^ Fintype.card L - X:K[X])=0:=fun x => by
    simp [FiniteField.pow_card]
  have hmon:(X ^ Fintype.card L - X:K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hint : ∀ x:L,IsIntegral K x:=fun x => ⟨_,hmon,by rw [← aeval_def]; exact hroot x⟩
  have:Algebra.IsAlgebraic K L:=⟨fun x => (hint x).isAlgebraic⟩
  exact ⟨fun x => (FiniteField.isSplittingField_sub L K).splits'.of_dvd
    (Polynomial.map_ne_zero (X_pow_sub_X_ne_zero hq))
    (Polynomial.map_dvd _ (minpoly.dvd K x (hroot x)))⟩
end KFix5
attribute [local instance high] kfix_normal_of_finite
open Finset in
theorem HPQ2Amgm.amgmExp {ι:Type} [Fintype ι] (z:ι→ℝ) (hz : ∀ i,0≤z i) :
    ∏ i,z i≤((∑ i,z i) / Fintype.card ι) ^ Fintype.card ι:=by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have:IsEmpty ι:=Fintype.card_eq_zero_iff.mp h0
    simp
  have hn:(0:ℝ) < Fintype.card ι:=by exact_mod_cast hpos
  have hS:0 ≤ ∑ i,z i:=sum_nonneg fun i _ => hz i
  rcases (div_nonneg hS hn.le).lt_or_eq with hapos | hazero
  · set a:=(∑ i,z i) / Fintype.card ι with ha
    have ha0:a≠0:=hapos.ne'
    have hS0:(∑ i,z i)≠0:=by
      intro h; apply ha0; rw [ha,h,zero_div]
    have key : ∀ i∈(univ:Finset ι),z i≤a * Real.exp (z i / a - 1):=by
      intro i _
      have h1:=Real.add_one_le_exp (z i / a - 1)
      have h2:z i / a≤Real.exp (z i / a - 1):=by linarith
      calc z i=a * (z i / a):=by field_simp
        _≤a * Real.exp (z i / a - 1):=mul_le_mul_of_nonneg_left h2 hapos.le
    calc ∏ i,z i ≤ ∏ i,a * Real.exp (z i / a - 1) :=
          Finset.prod_le_prod₀ (fun i _ => hz i) key
      _=a ^ Fintype.card ι * Real.exp (∑ i,(z i / a - 1)):=by
          rw [prod_mul_distrib,prod_const,card_univ,Real.exp_sum]
      _=a ^ Fintype.card ι:=by
          have : ∑ i,(z i / a - 1)=0:=by
            simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,sum_const,card_univ,nsmul_eq_mul,mul_one]
            rw [ha,div_eq_mul_inv,mul_inv,inv_inv]
            field_simp
            ring
          rw [this,Real.exp_zero,mul_one]
  · have hsum : ∑ i,z i=0:=by
      rcases div_eq_zero_iff.mp hazero.symm with h | h
      · exact h
      · exact absurd h hn.ne'
    have hz0 : ∀ i,z i=0:=fun i =>
      (sum_eq_zero_iff_of_nonneg fun j _ => hz j).mp hsum i (mem_univ i)
    obtain ⟨i0⟩:Nonempty ι:=Fintype.card_pos_iff.mp hpos
    rw [prod_eq_zero (mem_univ i0) (hz0 i0),hsum,zero_div,zero_pow hpos.ne']
