import Lvm6RingMap
import PackedBundle0149
set_option autoImplicit false
namespace Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open scoped ENNReal
abbrev Claim : Type := (List E2 → E2) × E2
def Claim.Holds (M : ℕ) (c : Claim) (q : (Fin M → Bool) → K) : Prop :=
  ∑ u : Fin M → Bool, c.1 (List.ofFn (bitV u)) * ofK2 (q u) = c.2
def batch (lam : E2) (cs : List Claim) : Claim :=
  (fun x ↦ dotF (powersF lam cs.length) (cs.map fun c ↦ c.1 x),
    dotF (powersF lam cs.length) (cs.map (·.2)))
def ringClaim (μ : ℕ) (r sv off f g : List E2) : Claim :=
  (fun x ↦ eqEvalF off (x.drop μ) * ringWeight r (x.take μ) (ringCoefficients f g),
    ringTarget genE2 sv f g)
private theorem foldl_dot_powers (lam : E2) : ∀ (l : List E2) (acc s : E2),
    (List.zipWith (· * ·) (powersFromF acc lam l.length) l).foldl (· + ·) s =
      s + acc * polyEvalF l lam
  | [], acc, s => by simp [powersFromF, polyEvalF]
  | c :: l, acc, s => by
    rw [List.length_cons, powersFromF, List.zipWith_cons_cons, List.foldl_cons,
      foldl_dot_powers lam l, polyEvalF_cons]
    ring
theorem dotF_powersF (lam : E2) (l : List E2) : dotF (powersF lam l.length) l = polyEvalF l lam := by
  rw [dotF, powersF, foldl_dot_powers, zero_add, one_mul]
theorem batch_fst (lam : E2) (cs : List Claim) (x : List E2) :
    (batch lam cs).1 x = polyEvalF (cs.map fun c ↦ c.1 x) lam := by
  rw [batch, ← dotF_powersF, List.length_map]
theorem batch_snd (lam : E2) (cs : List Claim) :
    (batch lam cs).2 = polyEvalF (cs.map (·.2)) lam := by
  rw [batch, ← dotF_powersF, List.length_map]
theorem card_polyEvalF_zero_le (l : List E2) (h : ∃ x ∈ l, x ≠ 0) :
    (univ.filter fun lam : E2 ↦ polyEvalF l lam = 0).card ≤ l.length - 1 := by
  classical
  obtain ⟨x, hx, hx0⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hP : listPolyF l ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : Polynomial E2 ↦ P.coeff j) h0
    simp only [listPolyF, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j (fun b _ hb ↦ if_neg (Ne.symm hb))
      (fun hj' ↦ absurd (Finset.mem_range.mpr hj) hj'), if_pos rfl,
      List.getD_eq_getElem _ _ hj] at hc
    exact hx0 hc
  have hsub : (univ.filter fun lam : E2 ↦ polyEvalF l lam = 0) ⊆ (listPolyF l).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (by
      rw [Polynomial.IsRoot.def, eval_listPolyF]; exact hy))
  exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((Polynomial.card_roots' _).trans (natDegree_listPolyF l))
section Split
variable {μ a : ℕ}
theorem eqP_bitV {n : ℕ} (u w : Fin n → Bool) :
    eqP (bitV u : Fin n → E2) (bitV w) = if u = w then 1 else 0 := by
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [bitV]
    split_ifs
    · linear_combination h2
    · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [bitV]
    cases hu : u i <;> cases hw : w i <;> simp_all <;> linear_combination h2
end Split
def Claim.Mle (M : ℕ) (c : Claim) : Prop :=
  ∀ x : Fin M → E2, c.1 (List.ofFn x) = ∑ u : Fin M → Bool, c.1 (List.ofFn (bitV u)) * eqP (bitV u) x
theorem mle_batch (M : ℕ) (lam : E2) : ∀ cs : List Claim, (∀ c ∈ cs, c.Mle M) →
    (batch lam cs).Mle M
  | [], _ => fun x ↦ by simp [batch_fst, polyEvalF]
  | c :: cs, h => fun x ↦ by
    have ih := mle_batch M lam cs (fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')) x
    have hc := h c List.mem_cons_self x
    simp only [batch_fst] at ih ⊢
    simp only [List.map_cons, polyEvalF_cons]
    rw [ih, hc, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [add_mul, mul_right_comm]
section Dsl
variable {β : Type}
end Dsl
end Lvm6.Ring
