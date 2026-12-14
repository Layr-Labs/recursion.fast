import Subfield32Wire
import Lvm6FSGroup
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace PackedColumns
open LeanVM.Parameters Lvm6.Subfield32

theorem generator_outside : point (2^32) ∉ low := by
  intro h
  obtain ⟨i, hi⟩ := index_of_low h
  have eq : i.val = 2^32 := point_injOn_N (by decide : 33 ≤ 64)
    (lt_of_lt_of_le i.isLt (by decide : 2^32 ≤ 2^33)) (by decide) hi
  exact (Nat.ne_of_lt i.isLt) eq

/-- Evaluation commutes with putting two coefficient columns into the two tower coordinates. -/
theorem pack_evaluation {F ι : Type} [CommSemiring F] (s : Finset ι) (w a b : ι → F) (u : F) :
    ∑ i ∈ s, w i * (a i + u * b i) =
    (∑ i ∈ s, w i * a i) + u * ∑ i ∈ s, w i * b i := by
  calc
    _ = ∑ i ∈ s, (w i * a i + u * (w i * b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_add, mul_left_comm (w i) u]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The packed evaluation uniquely determines both narrow evaluations. -/
theorem unique_coordinates {a b c d : K} (ha : a ∈ low) (hb : b ∈ low)
    (hc : c ∈ low) (hd : d ∈ low)
    (h : a + point (2^32) * b = c + point (2^32) * d) : a = c ∧ b = d := by
  by_cases same : b = d
  · subst d
    exact ⟨add_right_cancel h, rfl⟩
  · have gen : point (2^32) = (c-a)/(b-d) := by
      apply (eq_div_iff (sub_ne_zero.mpr same)).2
      linear_combination h
    exact (generator_outside (gen ▸ low.div_mem (low.sub_mem hc ha) (low.sub_mem hb hd))).elim

/-- All elements of the extension admit the two-coordinate representation. -/
theorem split_word (z : K) : ∃ a b : low, z = a.val + point (2^32) * b.val := by
  let pair : Fin (2^32) × Fin (2^32) → K :=
    fun ij => point ij.1 + point (2^32) * point ij.2
  have inj : Function.Injective pair := by
    intro i j h
    obtain ⟨h₁, h₂⟩ := unique_coordinates (point_mem i.1.isLt) (point_mem i.2.isLt)
      (point_mem j.1.isLt) (point_mem j.2.isLt) h
    exact Prod.ext (Fin.ext (point_injOn_N (by decide : 32 ≤ 64) i.1.isLt j.1.isLt h₁))
      (Fin.ext (point_injOn_N (by decide : 32 ≤ 64) i.2.isLt j.2.isLt h₂))
  have card : Fintype.card (Fin (2^32) × Fin (2^32)) = Fintype.card K := by
    simp only [Fintype.card_prod, Fintype.card_fin, Lvm6.card_K6]
    norm_num
  obtain ⟨⟨i,j⟩,h⟩ := ((Fintype.bijective_iff_injective_and_card pair).2 ⟨inj,card⟩).2 z
  exact ⟨⟨_, point_mem i.isLt⟩, ⟨_, point_mem j.isLt⟩, h.symm⟩

/-- A vector of d+1 monomial coefficients represents a polynomial of degree at most d. -/
def evalCoeffs {d : Nat} (p : Fin (d+1) → K) (x : K) : K := ∑ i, x^i.val * p i

/-- For arbitrary subfield-valued received words and every degree-bounded extension-field
candidate, the agreement set is exactly the simultaneous agreement set of two candidates
with the same degree bound. This uses the restriction on both the alphabet and the domain. -/
theorem exact_agreement {d : Nat} (p : Fin (d+1) → K) (f g : low → low) :
    ∃ a b : Fin (d+1) → low, ∀ x : low,
      (evalCoeffs p x.val = (f x).val + point (2^32) * (g x).val ↔
       evalCoeffs (fun i => (a i).val) x.val = (f x).val ∧
       evalCoeffs (fun i => (b i).val) x.val = (g x).val) := by
  classical
  choose a b h using fun i => split_word (p i)
  refine ⟨a,b,fun x => ?_⟩
  have expand : evalCoeffs p x.val = evalCoeffs (fun i => (a i).val) x.val +
      point (2^32) * evalCoeffs (fun i => (b i).val) x.val := by
    unfold evalCoeffs
    simp_rw [h]
    exact pack_evaluation Finset.univ (fun i : Fin (d+1) => x.val^i.val)
      (fun i => (a i).val) (fun i => (b i).val) _
  have mem (c : Fin (d+1) → low) : evalCoeffs (fun i => (c i).val) x.val ∈ low :=
    low.sum_mem fun i _ => low.mul_mem (low.pow_mem x.property _) (c i).property
  rw [expand]
  exact ⟨unique_coordinates (mem a) (mem b) (f x).property (g x).property,
    fun ⟨ha,hb⟩ => by rw [ha,hb]⟩

def vanish {F : Type} [CommRing F] (scale : Nat → F) (x : F) : Nat → F
  | 0 => x
  | n+1 => vanish scale x n * (vanish scale x n + scale n)

theorem product_vanish {F : Type} [CommRing F] (scale : Nat → F) (x : F) (n : Nat) :
    x * (∏ i ∈ Finset.range n, (vanish scale x i + scale i)) = vanish scale x n := by
  induction n with
  | zero => simp [vanish]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    rfl

/-- The product of the ten low-bit factors times x has a common numerator on a coset. -/
theorem denominator_product {F : Type} [Field F] (scale : Nat → F) (hs : ∀ i, scale i ≠ 0)
    (x : F) (n : Nat) :
    x * (∏ i ∈ Finset.range n, scale i) * (∏ i ∈ Finset.range n, (1 + vanish scale x i / scale i))
      = vanish scale x n := by
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← product_vanish scale x n]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  field_simp [hs i]
  ring

#print axioms unique_coordinates
#print axioms pack_evaluation
#print axioms exact_agreement
#print axioms denominator_product
end PackedColumns
