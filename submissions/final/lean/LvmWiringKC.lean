import LvmWiringK
import Std.Data.HashMap

/-! Lexicographic key ordering, array sorting and product lemmas. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm.Typed.K

open Lvm.Loop

variable {𝔽 : Type} [CommRing 𝔽] [CharP 𝔽 2] [Nontrivial 𝔽] [KRing 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

namespace CS

end CS

/-! ## Sorting and the result -/

/-- Lexicographic order on keys. -/
def keysLt (a b : Array (ℕ × ℕ)) : Bool := Id.run do
  for i in [0:min a.size b.size] do
    let x := a.getD i (0, 0)
    let y := b.getD i (0, 0)
    if x.1 < y.1 then return true
    if x.1 > y.1 then return false
    if x.2 < y.2 then return true
    if x.2 > y.2 then return false
  return a.size < b.size

open private Array.qpartition.loop from Init.Data.Array.QSort.Basic

open private Array.qsort.sort from Init.Data.Array.QSort.Basic

/-! ## `Array.qsort`: permutation, size and sortedness -/

/-- `w` is `v` with the positions in `[lo, hi]` permuted among themselves. -/
def qs_R {α : Type} {n : ℕ} (lo hi : ℕ) (v w : Vector α n) : Prop :=
  w.toList.Perm v.toList ∧ (∀ j (hj : j < n), (j < lo ∨ hi < j) → w[j] = v[j]) ∧
    (∀ j (hj : j < n), lo ≤ j → j ≤ hi → ∃ j', ∃ hj' : j' < n, lo ≤ j' ∧ j' ≤ hi ∧ w[j] = v[j'])

theorem qs_R_refl {α : Type} {n : ℕ} (lo hi : ℕ) (v : Vector α n) : qs_R lo hi v v :=
  ⟨List.Perm.refl _, fun _ _ _ ↦ rfl, fun j hj h1 h2 ↦ ⟨j, hj, h1, h2, rfl⟩⟩

theorem qs_R_trans {α : Type} {n : ℕ} {lo hi : ℕ} {u v w : Vector α n} (h₁ : qs_R lo hi u v)
    (h₂ : qs_R lo hi v w) : qs_R lo hi u w := by
  obtain ⟨p1, f1, m1⟩ := h₁
  obtain ⟨p2, f2, m2⟩ := h₂
  refine ⟨p2.trans p1, fun j hj h ↦ (f2 j hj h).trans (f1 j hj h), fun j hj h1 h2 ↦ ?_⟩
  obtain ⟨j', hj', a1, a2, e⟩ := m2 j hj h1 h2
  obtain ⟨j'', hj'', b1, b2, e'⟩ := m1 j' hj' a1 a2
  exact ⟨j'', hj'', b1, b2, e.trans e'⟩

theorem qs_R_mono {α : Type} {n : ℕ} {lo hi lo' hi' : ℕ} {v w : Vector α n} (h : qs_R lo' hi' v w)
    (hl : lo ≤ lo') (hh : hi' ≤ hi) : qs_R lo hi v w := by
  obtain ⟨p, f, m⟩ := h
  refine ⟨p, fun j hj h ↦ f j hj (by (exact h.elim (fun hA => Or.inl (Nat.lt_of_lt_of_le hA hl)) (fun hB => Or.inr (Nat.lt_of_le_of_lt hh hB)))), fun j hj h1 h2 ↦ ?_⟩
  by_cases hin : lo' ≤ j ∧ j ≤ hi'
  · obtain ⟨j', hj', a1, a2, e⟩ := m j hj hin.1 hin.2
    exact ⟨j', hj', by (exact (Nat.le_trans hl a1)), by (exact (Nat.le_trans a2 hh)), e⟩
  · exact ⟨j, hj, h1, h2, f j hj (by (exact (Nat.lt_or_ge j lo').imp_right (fun h => Nat.lt_of_not_le fun h' => hin ⟨h, h'⟩)))⟩

theorem qs_R_swap {α : Type} {n : ℕ} {lo hi : ℕ} (v : Vector α n) (i k : ℕ) (hi' : i < n) (hk : k < n)
    (h1 : lo ≤ i) (h2 : i ≤ hi) (h3 : lo ≤ k) (h4 : k ≤ hi) : qs_R lo hi v (v.swap i k hi' hk) := by
  refine ⟨(Vector.swap_perm hi' hk).toList, fun j hj h ↦ ?_, fun j hj a1 a2 ↦ ?_⟩
  · rw [Vector.getElem_swap]
    split_ifs <;> first | rfl | omega
  · rw [Vector.getElem_swap]
    split_ifs
    · exact ⟨k, hk, h3, h4, rfl⟩
    · exact ⟨i, hi', h1, h2, rfl⟩
    · exact ⟨j, hj, a1, a2, rfl⟩

/-- The postcondition of a partition of `[lo, hi]` of `as`. -/
def qs_part {α : Type} {n : ℕ} (lt : α → α → Bool) (lo hi : ℕ) (hhi : hi < n) (as : Vector α n)
    (r : {m // lo ≤ m ∧ m ≤ hi} × Vector α n) : Prop :=
  qs_R lo hi as r.2 ∧
    (∀ j (hj : j < n), lo ≤ j → j < r.1.1 →
      lt r.2[j] (r.2[r.1.1]'(Nat.lt_of_le_of_lt r.1.2.2 hhi)) = true) ∧
    (∀ j (hj : j < n), r.1.1 < j → j ≤ hi →
      lt r.2[j] (r.2[r.1.1]'(Nat.lt_of_le_of_lt r.1.2.2 hhi)) = false)

theorem qs_part_of_R {α : Type} {n : ℕ} {lt : α → α → Bool} {lo hi : ℕ} {hhi : hi < n}
    {u v : Vector α n} {r : {m // lo ≤ m ∧ m ≤ hi} × Vector α n} (h : qs_R lo hi u v)
    (hp : qs_part lt lo hi hhi v r) : qs_part lt lo hi hhi u r :=
  ⟨qs_R_trans h hp.1, hp.2⟩

theorem qs_loop_part {α : Type} {n : ℕ} (lt : α → α → Bool) (lo hi : ℕ) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : ℕ) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) (hpiv : as[hi] = pivot)
    (h1 : ∀ j (hj : j < n), lo ≤ j → j < i → lt as[j] pivot = true)
    (h2 : ∀ j (hj : j < n), i ≤ j → j < k → lt as[j] pivot = false) :
    qs_part lt lo hi hhi as (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w) := by
  rw [Array.qpartition.loop.eq_def]
  by_cases h : k < hi
  · rw [dite_eq_left h]
    by_cases hl : lt as[k] pivot = true
    · rw [ite_eq_left hl]
      refine qs_part_of_R (qs_R_swap as i k (by (exact (Nat.lt_trans (Nat.lt_of_le_of_lt ik h) hhi))) (by (exact (Nat.lt_trans h hhi))) ilo (by (exact (Nat.le_of_lt (Nat.lt_of_le_of_lt ik h)))) (by (exact (Nat.le_trans ilo ik))) (by (exact w)))
        (qs_loop_part lt lo hi hhi pivot _ (i + 1) (k + 1) _ _ _ ?_ ?_ ?_)
      · rw [Vector.getElem_swap]; split_ifs <;> omega
      · intro j hj a1 a2
        rw [Vector.getElem_swap]
        split_ifs with e1 e2
        · exact hl
        · (exact (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans ik (Nat.le_of_eq e2.symm)) (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a2) e1))).elim)
        · exact h1 j hj a1 (by (exact (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a2) e1)))
      · intro j hj a1 a2
        rw [Vector.getElem_swap]
        split_ifs with e1 e2
        · (exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le a1) (Nat.le_of_eq e1))).elim)
        · exact h2 i (by (exact (Nat.lt_trans (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le a1) (Nat.le_of_eq e2)) h) hhi))) le_rfl (by (exact (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le a1) (Nat.le_of_eq e2))))
        · exact h2 j hj (by (exact (Nat.le_of_lt (Nat.lt_of_succ_le a1)))) (by (exact (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a2) e2)))
    · rw [ite_eq_right hl]
      refine qs_loop_part lt lo hi hhi pivot as i (k + 1) _ _ _ hpiv h1 ?_
      intro j hj a1 a2
      by_cases e : j = k
      · subst e; simpa only [Bool.not_eq_true] using hl
      · exact h2 j hj a1 (by (exact (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a2) e)))
  · rw [dite_eq_right h]
    have hk : k = hi := by (exact (Nat.le_antisymm w (Nat.not_lt.mp h)))
    refine ⟨qs_R_swap as i hi (by (exact (Nat.lt_of_le_of_lt (Nat.le_trans ik w) hhi))) hhi ilo (by (exact (Nat.le_trans ik w))) (by (exact (Nat.le_trans (Nat.le_trans ilo ik) w))) le_rfl, ?_, ?_⟩
    · intro j hj a1 a2
      dsimp only at a2
      simp only [Vector.getElem_swap, ite_true]
      rw [ite_eq_right (by (exact (Nat.ne_of_lt a2))), ite_eq_right (by (exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a2 ik) w)))), hpiv]
      exact h1 j hj a1 a2
    · intro j hj a1 a2
      dsimp only at a1
      simp only [Vector.getElem_swap, ite_true]
      rw [ite_eq_right (by (exact (Nat.ne_of_gt a1))), hpiv]
      split_ifs with e
      · exact h2 i (by (exact (Nat.lt_trans a1 hj))) le_rfl (by (exact (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a1 (Nat.le_of_eq e)) (Nat.not_lt.mp h))))
      · exact h2 j hj (by (exact (Nat.le_of_lt a1))) (by (exact (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne a2 e) (Nat.not_lt.mp h))))
termination_by hi - k
decreasing_by all_goals omega

theorem qs_loop_lt_hi {α : Type} {n : ℕ} (lt : α → α → Bool) (lo hi : ℕ) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : ℕ) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi)
    (h : i < k ∨ ∃ j, ∃ hj : j < n, k ≤ j ∧ j < hi ∧ lt as[j] pivot = false) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).1.1 < hi := by
  rw [Array.qpartition.loop.eq_def]
  by_cases hk : k < hi
  · rw [dite_eq_left hk]
    by_cases hl : lt as[k] pivot = true
    · rw [ite_eq_left hl]
      refine qs_loop_lt_hi lt lo hi hhi pivot _ (i + 1) (k + 1) _ _ _ ?_
      rcases h with h | ⟨j, hj, a1, a2, a3⟩
      · exact Or.inl (by (exact (Nat.add_lt_add_right h 1)))
      · right
        have hjk : j ≠ k := by rintro rfl; simp only [hl, Bool.true_eq_false] at a3
        refine ⟨j, hj, by (exact (Nat.lt_of_le_of_ne a1 (Ne.symm hjk))), a2, ?_⟩
        rw [Vector.getElem_swap, ite_eq_right (by (exact (Nat.ne_of_gt (Nat.lt_of_le_of_lt ik (Nat.lt_of_le_of_ne a1 (Ne.symm hjk)))))), ite_eq_right hjk]
        exact a3
    · rw [ite_eq_right hl]
      exact qs_loop_lt_hi lt lo hi hhi pivot as i (k + 1) _ _ _ (Or.inl (by (exact (Nat.lt_of_le_of_lt ik (Nat.lt_succ_self k)))))
  · rw [dite_eq_right hk]
    show i < hi
    rcases h with h | ⟨j, hj, a1, a2, a3⟩ <;> (first | exact (Nat.lt_of_lt_of_le h w) | exact (Nat.lt_of_le_of_lt (Nat.le_trans ik a1) a2))
termination_by hi - k
decreasing_by all_goals omega

theorem qs_R_ite_swap {α : Type} {n : ℕ} {lo hi : ℕ} {v w : Vector α n} (h : qs_R lo hi v w) (c : Prop)
    [Decidable c] (i k : ℕ) (hi' : i < n) (hk : k < n) (h1 : lo ≤ i) (h2 : i ≤ hi) (h3 : lo ≤ k)
    (h4 : k ≤ hi) : qs_R lo hi v (if c then w.swap i k hi' hk else w) := by
  split_ifs
  · exact qs_R_trans h (qs_R_swap w i k hi' hk h1 h2 h3 h4)
  · exact h

theorem qs_ite_swap_not_lt {α : Type} {n : ℕ} (lt : α → α → Bool)
    (hasymm : ∀ a b, lt a b = true → lt b a = false) (v : Vector α n) (a b : ℕ) (ha : a < n)
    (hb : b < n) (hab : a ≠ b) :
    lt (if lt v[a] v[b] = true then v.swap a b ha hb else v)[a]
      (if lt v[a] v[b] = true then v.swap a b ha hb else v)[b] = false := by
  by_cases hc : lt v[a] v[b] = true
  · simp only [hc, ite_true, Vector.getElem_swap]
    rw [ite_eq_right (Ne.symm hab)]
    exact hasymm _ _ hc
  · rw [ite_eq_right hc]
    simpa only [Bool.not_eq_true] using hc

theorem qs_qpartition_part {α : Type} {n : ℕ} (lt : α → α → Bool) (as : Vector α n) (lo hi : ℕ)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    qs_part lt lo hi hhi as (Array.qpartition as lt lo hi w hlo hhi) := by
  unfold Array.qpartition
  dsimp only
  refine qs_part_of_R ?_ (qs_loop_part lt lo hi hhi _ _ lo lo _ _ _ rfl
    (fun j _ a b ↦ absurd b (by (exact (Nat.not_lt.mpr a)))) (fun j _ a b ↦ absurd b (by (exact (Nat.not_lt.mpr a)))))
  refine qs_R_ite_swap (qs_R_ite_swap (qs_R_ite_swap (qs_R_refl lo hi as) _ _ _ _ _ ?_ ?_ ?_ ?_)
    _ _ _ _ _ ?_ ?_ ?_ ?_) _ _ _ _ _ ?_ ?_ ?_ ?_ <;> first | exact Nat.le_refl _ | exact w | omega

theorem qs_qpartition_lt_hi {α : Type} {n : ℕ} (lt : α → α → Bool)
    (hasymm : ∀ a b, lt a b = true → lt b a = false) (as : Vector α n) (lo hi : ℕ)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (h : lo < hi) :
    (Array.qpartition as lt lo hi w hlo hhi).1.1 < hi := by
  unfold Array.qpartition
  dsimp only
  apply qs_loop_lt_hi
  right
  exact ⟨(lo + hi) / 2, by (exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (by rw [Nat.two_mul]; exact Nat.add_le_add_right (Nat.le_of_lt h) hi)) hhi), by (exact (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_two]; exact Nat.add_le_add_left (Nat.le_of_lt h) lo)), by (exact Nat.div_lt_of_lt_mul (by rw [Nat.two_mul]; exact Nat.add_lt_add_right h hi)),
    qs_ite_swap_not_lt lt hasymm _ _ _ _ _ (by (exact Nat.ne_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.two_mul]; exact Nat.add_lt_add_right h hi))))⟩

theorem qs_sort_R {α : Type} (lt : α → α → Bool) {n : ℕ} (as : Vector α n) (lo hi : ℕ) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : qs_R lo hi as (Array.qsort.sort lt as lo hi w hlo hhi) := by
  rw [Array.qsort.sort.eq_def]
  split
  · rename_i h₁
    have hp := qs_qpartition_part lt as lo hi w hlo hhi
    split
    rename_i mid hmid b heq
    rw [heq] at hp
    split
    · exact hp.1
    · rename_i h₂
      exact qs_R_trans hp.1 (qs_R_trans (qs_R_mono (qs_sort_R lt b lo mid _ _ _) le_rfl (by (exact (Nat.le_of_lt (Nat.not_le.mp h₂)))))
        (qs_R_mono (qs_sort_R lt _ (mid + 1) hi _ _ _) (by (exact (Nat.le_of_lt (Nat.lt_of_le_of_lt hmid.1 (Nat.lt_succ_self mid))))) le_rfl))
  · exact qs_R_refl _ _ _
termination_by hi - lo
decreasing_by all_goals omega

theorem qs_sort_sorted {α : Type} (lt : α → α → Bool)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hasymm : ∀ a b, lt a b = true → lt b a = false) {n : ℕ} (as : Vector α n) (lo hi : ℕ)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (i j : ℕ) (hi' : i < n) (hj : j < n)
    (a1 : lo ≤ i) (a2 : i < j) (a3 : j ≤ hi) :
    lt (Array.qsort.sort lt as lo hi w hlo hhi)[j] (Array.qsort.sort lt as lo hi w hlo hhi)[i] = false := by
  rw [Array.qsort.sort.eq_def]
  split
  · rename_i h₁
    have hp := qs_qpartition_part lt as lo hi w hlo hhi
    have hlt := qs_qpartition_lt_hi lt hasymm as lo hi w hlo hhi h₁
    split
    rename_i mid hmid b heq
    rw [heq] at hp hlt
    dsimp only [qs_part] at hp hlt
    split
    · omega
    · rename_i h₂
      have Rc := qs_sort_R lt b lo mid hmid.1 hlo (by (exact (Nat.lt_trans hlt hhi)))
      have Rd := qs_sort_R lt (Array.qsort.sort lt b lo mid hmid.1 hlo (by (exact (Nat.lt_trans hlt hhi)))) (mid + 1) hi
        (by (exact hlt)) (by (exact (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.add_lt_add_right hlt 1)) hhi))) hhi
      by_cases hA : mid + 1 ≤ i
      · exact qs_sort_sorted lt htrans hasymm _ (mid + 1) hi _ _ _ i j hi' hj hA a2 a3
      by_cases hB : j ≤ mid
      · rw [Rd.2.1 i hi' (by (exact Or.inl (Nat.not_le.mp hA))), Rd.2.1 j hj (by (exact Or.inl (Nat.lt_of_le_of_lt hB (Nat.lt_succ_self mid))))]
        exact qs_sort_sorted lt htrans hasymm b lo mid _ _ _ i j hi' hj a1 a2 hB
      · rw [Rd.2.1 i hi' (by (exact Or.inl (Nat.not_le.mp hA)))]
        obtain ⟨i', hi'', b1, b2, ei⟩ := Rc.2.2 i hi' a1 (by (exact (Nat.le_of_lt_succ (Nat.not_le.mp hA))))
        obtain ⟨j', hj', c1, c2, ej⟩ := Rd.2.2 j hj (by (exact (Nat.not_le.mp hB))) a3
        rw [ei, ej, Rc.2.1 j' hj' (by (exact Or.inr (Nat.lt_of_succ_le c1)))]
        have hr := hp.2.2 j' hj' (by (exact (Nat.lt_of_succ_le c1))) c2
        by_cases e : i' = mid
        · subst e; exact hr
        · have hl := hp.2.1 i' hi'' b1 (by (exact (Nat.lt_of_le_of_ne b2 e)))
          cases hc : lt b[j'] b[i']
          · rfl
          · rw [htrans _ _ _ hc hl] at hr; exact hr
  · omega
termination_by hi - lo
decreasing_by all_goals omega

theorem qs_qsort_sorted {α : Type} (as : Array α) (lt : α → α → Bool)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hasymm : ∀ a b, lt a b = true → lt b a = false) :
    (as.qsort lt).toList.Pairwise fun a b ↦ lt b a = false := by
  unfold Array.qsort
  split
  · rename_i h
    simp only [Array.eq_empty_of_size_eq_zero h, Array.toList_empty, List.Pairwise.nil]
  · rename_i h
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Array.length_toList, Vector.size_toArray] at hi hj
    simp only [Array.getElem_toList, Vector.getElem_toArray]
    exact qs_sort_sorted lt htrans hasymm as.toVector _ _ _ _ _ i j hi hj (by (first | exact Nat.le_trans (Nat.min_le_left _ _) (Nat.zero_le _) | exact Nat.le_trans (Nat.le_sub_one_of_lt hj) (Nat.le_trans (Nat.le_of_eq (Nat.min_self _).symm) (Nat.le_max_right _ _)))) hij (by (first | exact Nat.le_trans (Nat.min_le_left _ _) (Nat.zero_le _) | exact Nat.le_trans (Nat.le_sub_one_of_lt hj) (Nat.le_trans (Nat.le_of_eq (Nat.min_self _).symm) (Nat.le_max_right _ _))))

/-! ## `keysLt` is the strict lexicographic order on `List (ℕ × ℕ)` -/

/-- The body of `keysLt`'s loop, verbatim. -/
def qs_kbody (a b : Array (ℕ × ℕ)) (i : ℕ) (_s : Option Bool × Unit) :
    Id (ForInStep (Option Bool × Unit)) :=
  let x := a.getD i (0, 0)
  let y := b.getD i (0, 0)
  if x.1 < y.1 then pure (ForInStep.done (some true, ()))
  else if x.1 > y.1 then pure (ForInStep.done (some false, ()))
  else if x.2 < y.2 then pure (ForInStep.done (some true, ()))
  else if x.2 > y.2 then pure (ForInStep.done (some false, ()))
  else pure (ForInStep.yield (none, ()))

theorem qs_keysLt_eq (a b : Array (ℕ × ℕ)) :
    keysLt a b = (match (forIn (m := Id) [:min a.size b.size] ((none : Option Bool), ())
      (qs_kbody a b)).run.1 with
      | some r => r
      | none => decide (a.size < b.size)) := by
  unfold keysLt
  simp only [Id.run_bind]
  unfold qs_kbody
  generalize (forIn (m := Id) [:min a.size b.size] ((none : Option Bool), ()) _).run = r
  rcases r with ⟨_ | _, _⟩ <;> rfl

theorem qs_kres (a b : Array (ℕ × ℕ)) (k : ℕ) : ∀ s, s + k = min a.size b.size →
    ((match (forIn (m := Id) (List.range' s k) ((none : Option Bool), ()) (qs_kbody a b)).run.1 with
      | some r => r
      | none => decide (a.size < b.size)) = true ↔
      List.Lex (Prod.Lex (· < ·) (· < ·)) (a.toList.drop s) (b.toList.drop s)) := by
  induction k with
  | zero =>
    intro s hs
    have ha : (a.toList.drop s).length = a.size - s := by simp only [List.length_drop, Array.length_toList]
    have hb : (b.toList.drop s).length = b.size - s := by simp only [List.length_drop, Array.length_toList]
    simp only [List.range'_zero, List.forIn_nil, Id.run_pure]
    cases hA : a.toList.drop s <;> cases hB : b.toList.drop s <;> simp only [hA, List.length_nil, hB, decide_eq_true_eq, List.not_lex_nil, iff_false, not_lt, ge_iff_le, List.length_cons, List.nil_lex_cons', iff_true, gt_iff_lt] at ha hb ⊢ <;> (first | exact Nat.le_trans (Nat.sub_eq_zero_iff_le.1 hb.symm) (Nat.le_trans (Nat.le_of_eq hs) (Nat.min_le_left _ _)) | exact Nat.lt_of_le_of_lt (Nat.sub_eq_zero_iff_le.1 ha.symm) (Nat.lt_of_sub_pos (by rw [← hb]; exact Nat.succ_pos _)) | exact (Nat.lt_irrefl s (Nat.lt_of_lt_of_eq (Nat.lt_min.2 ⟨Nat.lt_of_sub_pos (by rw [← ha]; exact Nat.succ_pos _), Nat.lt_of_sub_pos (by rw [← hb]; exact Nat.succ_pos _)⟩) hs.symm)).elim)
  | succ k ih =>
    intro s hs
    have hsa : s < a.size := by (exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) (Nat.le_of_eq hs)) (Nat.min_le_left _ _))
    have hsb : s < b.size := by (exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) (Nat.le_of_eq hs)) (Nat.min_le_right _ _))
    rw [List.range'_succ, List.forIn_cons,
      List.drop_eq_getElem_cons (l := a.toList) (i := s) (by simpa only [Array.length_toList] using hsa),
      List.drop_eq_getElem_cons (l := b.toList) (i := s) (by simpa only [Array.length_toList] using hsb),
      List.cons_lex_cons_iff, ← ih (s + 1) (by (rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hs))]
    simp only [qs_kbody, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsa,
      Array.getElem?_eq_getElem hsb, Option.getD_some, Array.getElem_toList, Prod.lex_def, Id.run_bind]
    by_cases h1 : a[s].1 < b[s].1
    · simp only [h1, ↓reduceIte, Id.run_pure, true_or]
    by_cases h2 : a[s].1 > b[s].1
    · have hne : a[s] ≠ b[s] := fun e ↦ by rw [e] at h2; (exact Nat.lt_irrefl _ h2)
      simp only [h1, ↓reduceIte, gt_iff_lt, h2, Id.run_pure, Bool.false_eq_true, false_or, hne, false_and,
          or_false, false_iff, not_and, not_lt]; (exact fun e => absurd e (Nat.ne_of_gt h2))
    by_cases h3 : a[s].2 < b[s].2
    · simp only [h1, ↓reduceIte, gt_iff_lt, h2, h3, Id.run_pure, and_true, false_or,
        true_iff]; (exact Or.inl (Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)))
    by_cases h4 : a[s].2 > b[s].2
    · have hne : a[s] ≠ b[s] := fun e ↦ by rw [e] at h4; (exact Nat.lt_irrefl _ h4)
      simp only [h1, ↓reduceIte, gt_iff_lt, h2, h3, h4, Id.run_pure, Bool.false_eq_true, and_false, or_self,
          hne, false_and]
    have e : a[s] = b[s] := Prod.ext (by (exact (Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)))) (by (exact (Nat.le_antisymm (Nat.not_lt.mp h4) (Nat.not_lt.mp h3))))
    simp only [e, lt_self_iff_false, ↓reduceIte, gt_iff_lt, Id.run_pure, and_false, or_self, true_and,
        false_or]

theorem qs_keysLt_iff (a b : Array (ℕ × ℕ)) :
    keysLt a b = true ↔ List.Lex (Prod.Lex (· < ·) (· < ·)) a.toList b.toList := by
  rw [qs_keysLt_eq, Std.Legacy.Range.forIn_eq_forIn_range']
  have := qs_kres a b (min a.size b.size) 0 (by (exact Nat.zero_add _))
  simpa only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one, List.drop_zero] using this

theorem qs_prodLex_trans {x y z : ℕ × ℕ} (h₁ : Prod.Lex (· < ·) (· < ·) x y)
    (h₂ : Prod.Lex (· < ·) (· < ·) y z) : Prod.Lex (· < ·) (· < ·) x z := by
  rw [Prod.lex_def] at *
  (rcases h₁ with h | ⟨e, h⟩ <;> rcases h₂ with h' | ⟨e', h'⟩ <;> first | exact Or.inl (Nat.lt_trans h h') | exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_of_eq e')) | exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq e) h') | exact Or.inr ⟨e.trans e', Nat.lt_trans h h'⟩)

theorem qs_keysLt_trans (a b c : Array (ℕ × ℕ)) :
    keysLt a b = true → keysLt b c = true → keysLt a c = true := by
  simp only [qs_keysLt_iff]
  exact fun h₁ h₂ ↦ List.lex_trans qs_prodLex_trans h₁ h₂

theorem qs_keysLt_asymm (a b : Array (ℕ × ℕ)) : keysLt a b = true → keysLt b a = false := by
  intro h
  rw [qs_keysLt_iff] at h
  rw [Bool.eq_false_iff, ne_eq, qs_keysLt_iff]
  exact List.lex_asymm (fun {x y} h₁ h₂ ↦ by rw [Prod.lex_def] at h₁ h₂; (rcases h₁ with h | ⟨e, h⟩ <;> rcases h₂ with h' | ⟨e', h'⟩ <;> first | exact Nat.lt_asymm h h' | exact Nat.ne_of_lt h e'.symm | exact Nat.ne_of_lt h' e.symm)) h

/-- The use in `mergeAtoms`: the final sort is sorted. -/
example (m2 : Array Atom) :
    (m2.qsort fun a b ↦ keysLt a.keys b.keys).toList.Pairwise
      fun a b ↦ keysLt b.keys a.keys = false :=
  qs_qsort_sorted m2 _ (fun a b c ↦ qs_keysLt_trans a.keys b.keys c.keys)
    (fun a b ↦ qs_keysLt_asymm a.keys b.keys)

/-! ### Lists -/

@[to_additive]

theorem c1_prod_range_ite {M : Type} [CommMonoid M] (k : ℕ) (x : M) :
    ∀ l, ((List.range l).map fun i ↦ if (k == i) = true then x else 1).prod = if k < l then x else 1 := by
  intro l
  induction l with
  | zero => simp only [beq_iff_eq, List.range_zero, List.map_nil, List.prod_nil, not_lt_zero, ↓reduceIte]
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    by_cases h : k < l
    · simp only [h, ↓reduceIte, beq_iff_eq, List.map_cons, show k ≠ l by (exact Nat.ne_of_lt h), List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, show k < l + 1 by (exact Nat.lt_succ_of_lt h)]
    · by_cases h' : k = l
      · simp only [h', lt_self_iff_false, ↓reduceIte, beq_iff_eq, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, one_mul, lt_add_iff_pos_right, Order.lt_one_iff]
      · simp only [h, ↓reduceIte, beq_iff_eq, List.map_cons, h', List.map_nil, List.prod_cons,
          List.prod_nil, mul_one,
          show ¬k < l + 1 by (exact (Nat.not_lt.mpr (Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (Ne.symm h'))))]

@[to_additive c1_regroup_sum]

theorem c1_regroup {β M : Type} [CommMonoid M] (l : ℕ) (φ : ℕ × β → M) :
    ∀ (L : List (ℕ × β)), (∀ p ∈ L, p.1 < l) →
      ((List.range l).map fun i ↦ ((L.filter fun p ↦ p.1 == i).map φ).prod).prod = (L.map φ).prod := by
  intro L
  induction L with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.filter_nil, List.map_nil, List.prod_nil, List.map_const', List.length_range, List.prod_replicate, one_pow, imp_self]
  | cons a L ih =>
    intro h
    have h1 : ∀ i, (((a :: L).filter fun p ↦ p.1 == i).map φ).prod =
        (if (a.1 == i) = true then φ a else 1) * ((L.filter fun p ↦ p.1 == i).map φ).prod := by
      intro i
      rw [List.filter_cons]
      split <;> simp only [List.map_cons, List.prod_cons, one_mul]
    simp only [h1]
    rw [List.prod_map_mul, c1_prod_range_ite, ih (fun p hp ↦ h p (List.mem_cons_of_mem _ hp)),
      if_pos (h a (List.mem_cons_self ..)), List.map_cons, List.prod_cons]

end Lvm.Typed.K
