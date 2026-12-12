import QuarticOrbit
import TerminalClaimCombiner
import Lvm6AffFold
import LvmFieldE2Correct

/-! Two sub-batches using the order-four subfield Frobenius. -/

namespace QuadraticClaim
open Finset Polynomial
open LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner (card_quad_roots_le)

/-- The order-four Frobenius plus the ordinary square. -/
def orbitWeight (z : E2) : E2 := QuarticOrbit.twist z
def combine (a b c z : E2) : E2 := a + b*z + c*orbitWeight z

open Lvm6 Lvm6.Ring Lvm.E2V Lvm
open TerminalClaimCombiner.Deployed

/-- Bundle the three successive ordinary claims using the same coefficients for their
    weights and targets. This preserves the multilinear verifier interface. -/
def triple (u v w : StackClaim6) (z : E2) : StackClaim6 :=
  u + z • v + orbitWeight z • w

def atTriple (st : List StackClaim6) (n : ℕ) (z : E2) : StackClaim6 :=
  triple (st.getD n 0) (st.getD (n+1) 0) (st.getD (n+2) 0) z

/-- The OOD opening and every claim after the first two triples pass through verbatim.
    In the deployed nine-claim list, there are exactly two ordinary triples. -/
def pack (st : List StackClaim6) (z : E2) : List StackClaim6 :=
  st.headD 0 :: atTriple st 1 z :: atTriple st 4 z :: st.drop 7

def orbitWeightF (z : FE2) : FE2 := z ^ (2 ^ 32 : ℕ) + FE2.sq z

@[simp] theorem toE2_orbitWeight (z : FE2) : (orbitWeightF z).toE2 = orbitWeight z.toE2 := by
  simp only [orbitWeightF, orbitWeight, QuarticOrbit.twist, QuarticOrbit.sigma, FE2.toE2_add,
    FE2.toE2_npow, FE2.toE2_sq, iterateFrobenius_def, pow_two]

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

/-- A fixed false ordinary triple survives compression for at most sixteen seeds. -/
theorem atTriple_bad (M : ℕ) (st : List StackClaim6) (n : ℕ) (q : Stack)
    (h : ¬ ((st.getD n 0).Holds M q ∧ (st.getD (n+1) 0).Holds M q ∧ (st.getD (n+2) 0).Holds M q)) :
    #{z : E2 | (atTriple st n z).Holds M q} ≤ 16 := by
  classical
  simp only [atTriple, holds_iff_sdef, triple_defect]
  apply QuarticOrbit.sixteen_bad
  simpa only [holds_iff_sdef, not_and_or] using h

end QuadraticClaim
