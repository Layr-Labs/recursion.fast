-- Logical to physical stack claims for R14, in the competition field.
import R15Tree
import DenseRestriction
import Lvm6KBridge
import Lvm6TyStmt
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1000

namespace Lvm6.H19
open LeanVM.Parameters Lvm.E2V R13 R13.Packing R13.Selector

noncomputable def fieldOps : Ops E2 :=
  ⟨0, (· + ·), (· * ·), zero_add, add_zero, add_add_add_comm, mul_zero, zero_mul,
    mul_add, add_mul, mul_assoc⟩

noncomputable def binary : Binary fieldOps :=
  ⟨1, one_mul, mul_one, mul_comm, CharTwo.add_self_eq_zero⟩

theorem total_fin (n : ℕ) (f : ℕ → E2) :
    total fieldOps (List.range n) f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [total, fieldOps]
  | succ n ih =>
    rw [List.range_succ, snoc, ih, Finset.sum_range_succ]
    rfl

theorem dot_fin (n : ℕ) (f g : ℕ → E2) :
    dot fieldOps (List.range n) f g = ∑ i : Fin n, f i * g i :=
  total_fin n (fun i ↦ f i * g i)

theorem sumEq (n : ℕ) (f g : Fin n → E2) (h : ∀ i, f i = g i) :
    ∑ i, f i = ∑ i, g i := congrArg (fun w : Fin n → E2 ↦ ∑ i, w i) (funext h)

theorem transpose (w : ℕ → E2) (p : Stack) :
    (∑ x : Fin (2^24), project 0 backward w x * algebraMap K E2 (p x)) =
    ∑ x : Fin (2^24), w x * algebraMap K E2 (logical p x) := by
  have h := actual fieldOps (2^24) (by decide) w (fun _ ↦ 0) (fun i ↦ algebraMap K E2 (p i))
  rw [dot_fin, dot_fin, dot_fin] at h
  have he : ∀ i, algebraMap K E2 (logical p i) =
      project 0 forward (fun j ↦ algebraMap K E2 (p j)) i := by
    intro i
    rw [logical, map_project (algebraMap K E2), map_zero]
    rfl
  simp only [fieldOps, zero_add, zero_mul, Finset.sum_const_zero] at h
  simp only [he]
  exact h

variable {μ : ℕ}

theorem delta (x y : Fin (2^μ)) :
    eqPt (boolPt μ x) (boolPt μ y) = if x = y then 1 else 0 := by
  have h := Lvm6.K.eqPt_boolPt (boolPt μ x) y
  rw [show (boolPt μ x).length = μ by simp [boolPt], Ty.boolPt_eq_bitsF] at h
  rw [Ty.boolPt_eq_bitsF, h, eqAtF_bitsF_lt x.isLt y.isLt]
  simp only [Fin.val_inj, eq_comm]

noncomputable def physical (μ : ℕ) (c : StackClaim6) : StackClaim6 :=
  (fun point ↦ ∑ i : Fin (2^μ),
      project 0 backward (fun j ↦ c.1 (boolPt μ j)) i * eqPt (boolPt μ i) point,
   c.2)

theorem physical_bool (c : StackClaim6) (x : Fin (2^μ)) :
    (physical μ c).1 (boolPt μ x) =
      project 0 backward (fun j ↦ c.1 (boolPt μ j)) x := by
  simp only [physical, delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem physical_ma (μ : ℕ) (c : StackClaim6) : (physical μ c).Multiaffine μ := by
  intro pt _
  simp only [physical_bool]
  rfl

theorem holds_aux (μ : ℕ) (c : StackClaim6) (p : Stack) :
    (physical μ c).Holds μ p ↔
    (∑ i : Fin (2^μ), project 0 backward (fun j ↦ c.1 (boolPt μ j)) i * algebraMap K E2 (p i)) = c.2 := by
  unfold StackClaim6.Holds
  simp only [physical_bool]
  rfl

theorem holds (c : StackClaim6) (p : Stack) :
    (physical 24 c).Holds 24 p ↔ c.Holds 24 (logical p) :=
  (holds_aux 24 c p).trans (iff_of_eq (congrArg (· = c.2) (transpose (fun j ↦ c.1 (boolPt 24 j)) p)))

theorem chi_eq (s : List E2) (i : ℕ) :
    chi fieldOps binary (fun d ↦ s.getD d 0) s.length 0 i = eqAtF s i := by
  suffices aux : ∀ (t : List E2) (d j : ℕ) (z : ℕ → E2),
      (∀ k, z (d+k) = t.getD k 0) →
      chi fieldOps binary z t.length d j = eqAtF t j from
    aux s 0 i _ (by simp)
  intro t
  induction t with
  | nil => intros; rfl
  | cons x xs ih =>
    intro d j z hz
    have e : z d = x := by simpa using hz 0
    have h' : ∀ k, z (d+1+k) = xs.getD k 0 := by
      intro k
      rw [show d+1+k = d+(k+1) by omega, hz]
      rfl
    rw [List.length_cons, chi, e, ih _ _ _ h', eqAtF]
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h <;> simp only [h] <;> rfl

theorem eqPt_comm (x y : List E2) : eqPt x y = eqPt y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons r rs ih =>
    cases y with
    | nil => rfl
    | cons t ts =>
      rw [eqPt, eqPt, List.zipWith_cons_cons, List.zipWith_cons_cons, List.prod_cons,
        List.prod_cons, ← eqPt, ← eqPt, ih, mul_comm r t, mul_comm (1+r) (1+t)]

theorem physical_dense (μ : ℕ) (hm : 22 ≤ μ) (c : StackClaim6) (s : List E2) (hs : s.length = μ) :
    (physical μ c).1 s = total fieldOps tiles
      (restriction fieldOps binary (fun j ↦ c.1 (boolPt μ j)) (fun k ↦ s.getD k 0) μ) := by
  let w : ℕ → E2 := fun j ↦ c.1 (boolPt μ j)
  let z : ℕ → E2 := fun k ↦ s.getD k 0
  have h := (dot_fin (2^μ) (project 0 backward w) (chi fieldOps binary z μ 0)).symm
  refine Eq.trans ?_ (h.trans (dense_mle fieldOps binary w z μ hm))
  refine sumEq _ (fun i : Fin (2^μ) ↦ project 0 backward w i * eqPt (boolPt μ i) s)
    (fun i ↦ project 0 backward w i * chi fieldOps binary z μ 0 i) ?_
  intro i
  have he := chi_eq s i
  rw [hs] at he
  have hx := Lvm6.K.eqPt_boolPt s i
  rw [hs] at hx
  exact congrArg (project 0 backward w i * ·) ((eqPt_comm _ _).trans (hx.trans he.symm))

#print axioms transpose
#print axioms physical_ma
#print axioms holds
#print axioms physical_dense
end Lvm6.H19
