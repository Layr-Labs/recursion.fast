import TerminalClaimCombiner
import Lvm6AffFold
import LvmFieldE2Correct

/-! A quadratic claim combiner on two independent 64-bit field samples. -/

namespace QuadraticClaim
open Finset Polynomial
open LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner (card_quad_roots_le)

section Counting
variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

private theorem quadratic_fiber (a b : k) : #{x : k | x^2 = a + b*x} ≤ 2 := by
  refine (card_le_card fun x hx ↦ ?_).trans (card_quad_roots_le (-a) (-b) (1 : k) (by simp))
  have h := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, by linear_combination h⟩

/-- Two monic quadrics with independent square terms have at most four common solutions. -/
theorem common_quadratic (a b c d e f : k) :
    #{z : k × k | z.1^2 = a + b*z.1 + c*z.2 ∧ z.2^2 = d + e*z.1 + f*z.2} ≤ 4 := by
  classical
  by_cases hc : c = 0
  · subst c
    let S := univ.filter fun x : k ↦ x^2 = a + b*x
    let T := fun x ↦ univ.filter fun y : k ↦ y^2 = d + e*x + f*y
    have hsub : (univ.filter fun z : k × k ↦ z.1^2 = a + b*z.1 + 0*z.2 ∧ z.2^2 = d + e*z.1 + f*z.2)
        ⊆ S.biUnion (fun x ↦ (T x).image (Prod.mk x)) := by
      rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy⟩ := (mem_filter.mp hz).2
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩,
        mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩⟩
    calc _ ≤ _ := card_le_card hsub
         _ ≤ ∑ x ∈ S, ((T x).image (Prod.mk x)).card := card_biUnion_le
         _ ≤ ∑ _x ∈ S, 2 := sum_le_sum fun x _ ↦ card_image_le.trans (quadratic_fiber (d+e*x) f)
         _ = S.card * 2 := by simp
         _ ≤ 4 := Nat.mul_le_mul_right 2 (quadratic_fiber a b)
  · let R : k[X] := X^2 - C b*X - C a
    let P : k[X] := R^2 - C (f*c)*R - C (e*c^2)*X - C (d*c^2)
    have hdeg : P.natDegree = 4 := by dsimp [P,R]; compute_degree!
    have hp : P ≠ 0 := by intro h; simp [h] at hdeg
    calc _ ≤ P.roots.toFinset.card := by
           refine card_le_card_of_injOn Prod.fst (fun z hz ↦ ?_) (fun z hz w hw heq ↦ ?_)
           · obtain ⟨hx,hy⟩ := (mem_filter.mp hz).2
             change z.1 ∈ P.roots.toFinset
             rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
             have hr : z.1^2 - b*z.1 - a = c*z.2 := by linear_combination hx
             simp only [P,R,eval_sub,eval_pow,eval_mul,eval_C,eval_X,hr]
             linear_combination c^2 * hy
           · obtain ⟨hx,_⟩ := (mem_filter.mp hz).2
             obtain ⟨hy,_⟩ := (mem_filter.mp hw).2
             refine Prod.ext heq (mul_left_cancel₀ hc ?_)
             rw [heq] at hx
             linear_combination hy - hx
         _ ≤ P.roots.card := Multiset.toFinset_card_le _
         _ ≤ P.natDegree := card_roots' _
         _ = 4 := hdeg
end Counting

/-- Coefficients of the quadratic term are squared in the base field. -/
def coordSquare (z : E2) : E2 := ⟨z.re^2, z.im^2⟩

def combine (a b c z : E2) : E2 := a + b*z + c*coordSquare z

/-- Any false triple has at most four accepting challenges among all 2^128 seeds. -/
theorem four_bad (a b c : E2) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    #{z : E2 | combine a b c z = 0} ≤ 4 := by
  classical
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      simp [combine, h.resolve_right (by simp)]
    · have hsub : (univ.filter fun z : E2 ↦ combine a b 0 z = 0) ⊆ {-a / b} := by
        intro z hz
        have he := (mem_filter.mp hz).2
        simp only [combine, zero_mul, add_zero] at he
        rw [mem_singleton, eq_div_iff hb]
        linear_combination he
      exact (card_le_card hsub).trans (by simp)
  · let A := -a / c
    let B := -b / c
    refine (card_le_card_of_injOn (fun z : E2 ↦ (z.re,z.im)) (fun z hz ↦ ?_)
      (fun z _ w _ e ↦ QuadraticAlgebra.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)).trans
      (common_quadratic A.re B.re B.im A.im B.im (B.re + g*B.im))
    have he := (mem_filter.mp hz).2
    unfold combine at he
    have hR : coordSquare z = A + B*z := by
      dsimp [A,B]
      field_simp
      linear_combination he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    obtain ⟨u,v⟩ := z
    constructor
    · have h0 := congrArg QuadraticAlgebra.re hR
      change u^2 = A.re + (B.re*u + _*B.im*v) at h0
      simp at h0
      simpa [add_assoc] using h0
    · have h1 := congrArg QuadraticAlgebra.im hR
      change v^2 = A.im + (B.re*v + B.im*u + _*B.im*v) at h1
      change v^2 = _
      linear_combination h1

open Lvm6 Lvm6.Ring Lvm.E2V Lvm
open TerminalClaimCombiner.Deployed

/-- Bundle the three successive ordinary claims using the same coefficients for their
    weights and targets. This preserves the multilinear verifier interface. -/
def triple (u v w : StackClaim6) (z : E2) : StackClaim6 :=
  u + z • v + coordSquare z • w

def atTriple (st : List StackClaim6) (n : ℕ) (z : E2) : StackClaim6 :=
  triple (st.getD n 0) (st.getD (n+1) 0) (st.getD (n+2) 0) z

/-- The OOD opening and every claim after the first two triples pass through verbatim.
    In the deployed nine-claim list, there are exactly two ordinary triples. -/
def pack (st : List StackClaim6) (z : E2) : List StackClaim6 :=
  st.headD 0 :: atTriple st 1 z :: atTriple st 4 z :: st.drop 7

def coordSquareF (z : FE2) : FE2 := ⟨FK.sq z.re, FK.sq z.im⟩

@[simp] theorem toE2_coordSquare (z : FE2) : (coordSquareF z).toE2 = coordSquare z.toE2 := by
  apply QuadraticAlgebra.ext <;> simp [coordSquareF, coordSquare, FE2.toE2, pow_two]

theorem triple_defect (M : ℕ) (u v w : StackClaim6) (z : E2) (q : Stack) :
    sdef M (triple u v w z) q = combine (sdef M u q) (sdef M v q) (sdef M w q) z := by
  simp only [triple,sdef,combine,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem triple_mle (M : ℕ) (u v w : StackClaim6) (z : E2)
    (hu : Claim.Mle M u) (hv : Claim.Mle M v) (hw : Claim.Mle M w) : Claim.Mle M (triple u v w z) := by
  intro x
  simp only [triple,Prod.fst_add,Pi.add_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,add_mul,
    mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← hu x, ← hv x, ← hw x]

theorem pack_mle (M : ℕ) (st : List StackClaim6) (z : E2) (h : ∀ c ∈ st, Claim.Mle M c) :
    ∀ c ∈ pack st z, Claim.Mle M c := by
  have hz : Claim.Mle M (0 : StackClaim6) := fun x ↦ by simp
  have hg (n : ℕ) : Claim.Mle M (st.getD n 0) := by
    by_cases hh : n < st.length
    · rw [List.getD_eq_getElem _ _ hh]; exact h _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact hz
  intro c hc
  simp only [pack,List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | hc
  · cases st with
    | nil => exact hz
    | cons a l => exact h a List.mem_cons_self
  · exact triple_mle _ _ _ _ _ (hg _) (hg _) (hg _)
  · exact triple_mle _ _ _ _ _ (hg _) (hg _) (hg _)
  · exact h c (List.mem_of_mem_drop hc)

/-- A fixed false ordinary triple survives compression for at most four seeds. -/
theorem atTriple_bad (M : ℕ) (st : List StackClaim6) (n : ℕ) (q : Stack)
    (h : ¬ ((st.getD n 0).Holds M q ∧ (st.getD (n+1) 0).Holds M q ∧ (st.getD (n+2) 0).Holds M q)) :
    #{z : E2 | (atTriple st n z).Holds M q} ≤ 4 := by
  classical
  simp only [atTriple, holds_iff_sdef, triple_defect]
  apply four_bad
  simpa only [holds_iff_sdef, not_and_or] using h

end QuadraticClaim
