import QuadraticClaim

/-! Cost of the two quadratic sub-batches in the deployed two-ring protocol. -/

namespace QuadraticClaim
open Finset LeanVM.Parameters Lvm6 Lvm6.Ring Lvm.E2V Lvm
open TerminalClaimCombiner TerminalClaimCombiner.Deployed

private theorem fiber_bad (M : ℕ) (s p : SliceClaim) (st : List StackClaim6) (hsize : st.length ≤ 17)
    (hs : s.pt.length = M) (hp : p.pt.length = M) (q : Stack) (z : E2)
    (hbad : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    #{x : X6 | (rawClaim s p st (outL (x,z))).Holds M q} ≤
      (2^128)^31 + if (st.headD 0).Holds M q then (2^128)^31 else 0 := by
  classical
  let ordinary (i : Fin 16) := st.getD (i.val + 1) (0 : StackClaim6)
  let P (fg : V E2 × V E2) := (terminalClaim p s (st.headD 0) ordinary fg.1 fg.2).Holds M q
  have hfalse : ¬ ((st.headD 0).Holds M q ∧ (∀ j, (ordinary j).Holds M q) ∧
      p.Holds M q ∧ s.Holds M q) := by
    intro ⟨hc, ho, hp, hs⟩
    apply hbad
    refine ⟨⟨hs, hp⟩, fun c hm ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    cases i with
    | zero =>
      cases st with
      | nil => simp at hi
      | cons _ _ => exact hc
    | succ i =>
      have h := ho ⟨i, by omega⟩
      simpa only [ordinary, List.getD_eq_getElem _ _ hi] using h
  refine (Finset.card_le_card_of_injOn packedFG (fun x hx ↦ ?_) packedFG_injective.injOn).trans
    (terminalClaim_bad M p s hp hs _ ordinary q hfalse)
  simpa only [mem_coe,mem_filter,mem_univ,true_and,rawClaim_out] using hx

private abbrev groupHolds (M : ℕ) (st : List StackClaim6) (q : Stack) (n : ℕ) :=
  (st.getD n 0).Holds M q ∧ (st.getD (n+1) 0).Holds M q ∧ (st.getD (n+2) 0).Holds M q

private theorem recover (M : ℕ) (st : List StackClaim6) (q : Stack) (z : E2)
    (hg : ∀ c ∈ pack st z, c.Holds M q) (h1 : groupHolds M st q 1) (h4 : groupHolds M st q 4) :
    ∀ c ∈ st, c.Holds M q := by
  intro c hm
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  have hz := hg (st.headD 0) (by simp [pack])
  by_cases low : i < 7
  · have hh : (st.getD i 0).Holds M q := by
      interval_cases i
      · cases st <;> exact hz
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2
      · exact h4.1
      · exact h4.2.1
      · exact h4.2.2
    simpa only [List.getD_eq_getElem _ _ hi] using hh
  · have hj : i - 7 < (st.drop 7).length := by simp; omega
    have hm := List.getElem_mem (l := st.drop 7) hj
    have hh := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    simpa only [List.getElem_drop, show 7 + (i - 7) = i by omega] using hh

open Classical in
/-- A false input can become a true compressed input only for the sixteen seeds of a
    single fixed false ordinary triple. The same seed serves both groups. -/
theorem collapse_bad (M : ℕ) (s p : SliceClaim) (st : List StackClaim6) (q : Stack)
    (hbad : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    #{z : E2 | (s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ pack st z, c.Holds M q} ≤
      if (st.headD 0).Holds M q then 16 else 0 := by
  classical
  by_cases hh : (st.headD 0).Holds M q
  · rw [if_pos hh]
    by_cases h1 : groupHolds M st q 1
    · by_cases h4 : groupHolds M st q 4
      · have hn (z : E2) : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ pack st z, c.Holds M q) :=
          fun h ↦ hbad ⟨h.1, recover M st q z h.2 h1 h4⟩
        exact (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z _ ↦ hn z)).le.trans (by decide)
      · refine (card_le_card fun z hz ↦ ?_).trans (atTriple_bad M st 4 q h4)
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2 _ (by simp [pack])⟩
    · refine (card_le_card fun z hz ↦ ?_).trans (atTriple_bad M st 1 q h1)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2 _ (by simp [pack])⟩
  · have hn (z : E2) : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ pack st z, c.Holds M q) :=
      fun h ↦ hh (h.2 _ (by simp [pack]))
    rw [if_neg hh]
    exact (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z _ ↦ hn z)).le

open Classical in
/-- At a nonpinned stack the OOD constant costs one fiber. At the single pinned
    stack the two ring maps cost two fibers and the quadratic sub-batches add sixteen. -/
theorem stack_bad (M : ℕ) (s p : SliceClaim) (st : List StackClaim6) (hsize : st.length ≤ 17)
    (hs : s.pt.length = M) (hp : p.pt.length = M) (q : Stack)
    (hbad : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    #{y : X6 × E2 | (rawClaim s p (pack st y.2) (outL y)).Holds M q} ≤
      (2^128)^32 + if (st.headD 0).Holds M q then 17*(2^128)^32 else 0 := by
  classical
  let good (z : E2) := (s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ pack st z, c.Holds M q
  let base := (2^128)^31 + if (st.headD 0).Holds M q then (2^128)^31 else 0
  have bound (z : E2) : #{x : X6 | (rawClaim s p (pack st z) (outL (x,z))).Holds M q} ≤
      base + if good z then (2^128)^32 else 0 := by
    by_cases hh : good z
    · rw [if_pos hh]
      apply (card_le_univ _).trans
      simp [X6, card_E2]
    · rw [if_neg hh, add_zero]
      apply fiber_bad M s p (pack st z) _ hs hp q z hh
      simp [pack]; omega
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hb := sum_le_sum (fun z (_ : z ∈ (univ : Finset E2)) ↦ bound z)
  simp only [card_filter] at hb
  refine hb.trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, card_E2, ← sum_filter,
    sum_const, smul_eq_mul]
  have hc := collapse_bad M s p st q hbad
  change (2^128)*base + (univ.filter good).card * (2^128)^32 ≤ _
  let Q : ℕ := 2^128
  change Q * (Q^31 + if (st.headD 0).Holds M q then Q^31 else 0) +
    (univ.filter good).card * Q^32 ≤ Q^32 + if (st.headD 0).Holds M q then 17*Q^32 else 0
  change (univ.filter good).card ≤ _ at hc
  by_cases hh : (st.headD 0).Holds M q
  · simp only [hh,↓reduceIte] at hc ⊢
    rw [mul_add,←pow_succ']
    change Q^32 + Q^32 + _ ≤ _
    have hx := Nat.mul_le_mul_right (Q^32) hc
    omega
  · simp only [hh,↓reduceIte,add_zero] at hc ⊢
    rw [Nat.eq_zero_of_le_zero hc, zero_mul, add_zero, ←pow_succ']
end QuadraticClaim
