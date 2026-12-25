import PackedMixture

/- Reuse the random RS rank process and clip/dedup transfer of BalancedProof8.
   Credit three matching labels with 1.5 extra bits and four or more with 2.5. -/
namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
section
variable {A J : Type} [Fintype J] {g r x z a b v : ℝ}

def bonus (c : Nat) : ℝ :=
  if 4 ≤ c then 5 / 2 * Real.log 2 else 3 / 2 * Real.log 2

/-- The degree-independent part of the score. The constants a, b and v
may be rounded down. They are expressed in natural-log units. -/
def useStar (a b v : ℝ) (P : Finset J) (j : J) (c : Nat) : Prop :=
  j ∈ P ∧ 3 ≤ c ∧ v + bonus c ≤ (c : ℝ)*a+b

def roundedScore (a b v : ℝ) (P : Finset J) (j : J) (c : Nat) : ℝ :=
  if useStar a b v P j c then (c : ℝ)*a+b else if 3 ≤ c then v + bonus c else if 2 ≤ c then v else 0

def selected (a b v : ℝ) (P : Finset J) (M : J → Finset A) : Finset J :=
  univ.filter fun j => useStar a b v P j (M j).card

theorem selected_spec (a b v : ℝ) (P : Finset J) (M : J → Finset A) {j : J}
    (h : j ∈ selected a b v P M) : j ∈ P ∧ 3 ≤ (M j).card :=
  ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩

theorem roundedScore_site (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z)) (hz1 : 16 ≤ z)
    (P : Finset J) (M : J → Finset A) (j : J) :
    roundedScore a b v P j (M j).card ≤
    Real.log (siteFactor g r x z (selected a b v P M) M j) := by
  simp only [roundedScore,siteFactor,selected,mem_filter,mem_univ,true_and]
  by_cases h : useStar a b v P j (M j).card
  · rw [ite_eq_left h,ite_eq_left h]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb) ?_
    have h1 : 1 ≤ (M j).card := le_trans (by decide : 1 ≤ 3) h.2.1
    rw [Real.log_div hr.ne' hx.ne',Real.log_mul hg.ne' hx.ne',
        Real.log_div (mul_pos hg (pow_pos hr _)).ne' (pow_pos hx _).ne',
        Real.log_mul hg.ne' (pow_pos hr _).ne',Real.log_pow,Real.log_pow,
        Nat.cast_sub h1,Nat.cast_one]
    exact le_of_eq (by ring)
  · rw [ite_eq_right h,ite_eq_right h]
    split
    · next h3 =>
      by_cases h4 : 4 ≤ (M j).card
      · rw [bonus,ite_eq_left h4]
        have count : 6 ≤ (M j).card * ((M j).card-1) / 2 := by
          have hmul := Nat.mul_le_mul h4 (show 3 ≤ (M j).card-1 by omega)
          omega
        have hc : (6:ℝ) ≤ (((M j).card * ((M j).card-1) / 2 : Nat) : ℝ) := by exact_mod_cast count
        have hsq : (1+z)^2 * (2:ℝ)^5 ≤ (1+6*z)^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hz1) hz]
        have hlog := Real.log_le_log (by positivity) hsq
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow] at hlog
        push_cast at hlog
        refine le_trans (b := Real.log (1+6*z)) (by linarith) ?_
        exact Real.log_le_log (by positivity)
          (add_le_add le_rfl (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc hz))
      rw [bonus,ite_eq_right h4]
      have count : 3 ≤ (M j).card * ((M j).card-1) / 2 := by
        have hmul := Nat.mul_le_mul h3 (show 2 ≤ (M j).card-1 by omega)
        omega
      have hc : (3:ℝ) ≤ (((M j).card * ((M j).card-1) / 2 : Nat) : ℝ) := by exact_mod_cast count
      have hsq : (1+z)^2 * (2:ℝ)^3 ≤ (1+3*z)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz1) hz]
      have hlog := Real.log_le_log (by positivity) hsq
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_pow] at hlog
      push_cast at hlog
      refine le_trans (b := Real.log (1+3*z)) (by linarith) ?_
      exact Real.log_le_log (by positivity)
        (add_le_add le_rfl (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc hz))
    split
    · next h2 =>
      refine hv.trans (Real.log_le_log (by positivity) (add_le_add le_rfl ?_))
      have count : 1 ≤ (M j).card * ((M j).card-1) / 2 := by
        have hmul := Nat.mul_le_mul h2 (show 1 ≤ (M j).card-1 by omega)
        omega
      exact le_mul_of_one_le_right hz (by exact_mod_cast count)
    · apply Real.log_nonneg
      exact le_add_of_nonneg_right (by positivity)

theorem roundedScore_product [Fintype A] (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z)) (hz1 : 16 ≤ z)
    (P : Finset J) (M : J → Finset A) (d : Nat) :
    (∑ j, roundedScore a b v P j (M j).card) +
      (((Fintype.card A - 1) * (d+1) : Nat) : ℝ) * Real.log x ≤
    Real.log (markedFactor g r x z (selected a b v P M) M d) := by
  have pos (j : J) : 0 < siteFactor g r x z (selected a b v P M) M j := by
    unfold siteFactor
    split <;> positivity
  unfold markedFactor
  rw [Real.log_mul (prod_pos (s := univ) (fun j _ => pos j)).ne' (pow_pos hx _).ne',
      Real.log_prod (fun j _ => (pos j).ne'),Real.log_pow]
  exact add_le_add (sum_le_sum fun j _ => roundedScore_site hg hr hx hz ha hb hv hz1 P M j) le_rfl
end
section
variable {J : Type} {a b v K : ℝ}

/-- The first pair, the first star and subsequent star increments are the
only possible sources of positive one-mark gain. -/
theorem roundedScore_step (ha : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v)
    (hs : 3*a+b-v ≤ K) (hk2 : (3 / 2 * Real.log 2) ≤ K) (P : Finset J) (j : J) (n : Nat) :
    roundedScore a b v P j (n+1) ≤ roundedScore a b v P j n + K := by
  have hk := h0.trans hp
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  by_cases small : n < 4
  · by_cases hj : j ∈ P <;> interval_cases n <;> norm_num [roundedScore,useStar,bonus,hj] <;> (try split_ifs) <;> linarith
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have h2' : 2 ≤ n+1 := by omega
  have h3' : 3 ≤ n+1 := by omega
  have h4 : 4 ≤ n := by omega
  have h4a : 4 ≤ n+1 := by omega
  simp only [roundedScore,useStar,bonus,h4,h4a,h2,h3,h2',h3',true_and,ite_true,Nat.cast_add,Nat.cast_one]
  by_cases hj : j ∈ P
  · simp only [hj,true_and]
    split_ifs <;> linarith
  · simp only [hj,false_and,ite_false]
    linarith

theorem roundedScore_lip (ha : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v)
    (hs : 3*a+b-v ≤ K) (hk2 : (3 / 2 * Real.log 2) ≤ K) (P : Finset J) (j : J) (l h : Nat) (le : l ≤ h) :
    roundedScore a b v P j h ≤ roundedScore a b v P j l + K*((h : ℝ)-l) := by
  induction h, le using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    refine (roundedScore_step ha hp h0 hs hk2 P j n).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih]
end
section
variable {F B I J : Type} [Field F] [Fintype B] [Nonempty B] [Fintype I] [Fintype J]
variable {t d m : Nat} [NeZero t] {g r x z a b v K ε : ℝ}
/-- The selected set of star positions may depend on the entire outcome,
including the optimally chosen sublist. The partition uses neither the
marks nor the sublist. -/
theorem iid_point (embed : I ↪ F) (u : J → I)
    (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z)) (hz1 : 16 ≤ z)
    (hK : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v) (hs : 3*a+b-v ≤ K) (hk2 : (3 / 2 * Real.log 2) ≤ K)
    (capacity : t ≤ Fintype.card B)
    (P support : Finset J) (inj : Set.InjOn u ↑support)
    (raw clip : B → Finset J) (sub : ∀ i, clip i ⊆ raw i)
    (valid : ∀ i, raw i ⊆ support) (size : ∀ i, (raw i).card ≤ m)
    (small : ∀ i, (clip i ∩ P).card ≤ d+1)
    (mass : (∑ i, lostMarks raw clip i) ≤ Fintype.card B * ε)
    (shared : ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (d+1), rsSeparate W ∧
        ∀ j i k, j ∈ raw (e i) → j ∈ raw (e k) →
          W ≤ LinearMap.ker (rsRow (d+1) (embed (u j)) i k)) :
    ∃ D : Finset J, Real.exp (iidScore t raw (roundedScore a b v P) +
        (((t - 1) * (d+1) : Nat) : ℝ) * Real.log x -
        K * ((t : ℝ)*ε + (m : ℝ)*t.choose 2 / Fintype.card B)) ≤
      denseZ embed (rsOrderedPairs (univ : Finset (Fin t))) d g r x z
        (starSplit I D u).1 (starSplit I D u).2 := by
  obtain ⟨e,kept,keep,bound⟩ := iid_transfer capacity raw clip sub size mass
    (roundedScore a b v P) (h0.trans hp) (roundedScore_lip hK hp h0 hs hk2 P)
  obtain ⟨W,sep,common⟩ := shared e
  let M := fun j => (univ : Finset (Fin t)).filter fun i => j ∈ kept i
  let D := selected a b v P M
  have wide (j) (hj : j ∈ D) := (selected_spec a b v P M hj).2
  have mem (j i) (hi : i ∈ M j) : j ∈ clip (e i) := keep i (mem_filter.mp hi).2
  have inc : D ⊆ support := by
    intro j hj
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (wide j hj))
    exact valid _ (sub _ (mem j i hi))
  have few (i) : (D.filter fun j => i ∈ M j).card ≤ d+1 := by
    refine le_trans (card_le_card ?_) (small (e i))
    intro j hj
    obtain ⟨hd,hi⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨mem j i hi,(selected_spec a b v P M hd).1⟩
  refine ⟨D,le_trans ?_ (markedFactor_lower embed hg.le hr.le hx le hz u D M
    wide (inj.mono (show (↑D : Set J) ⊆ ↑support from inc)) few W sep
    (fun j i k hi hk => common j i k (sub _ (mem j i hi)) (sub _ (mem j k hk))))⟩
  rw [← Real.le_log_iff_exp_le (markedFactor_pos hg hr hx hz D M d)]
  have score := roundedScore_product hg hr hx hz ha hb hv hz1 P M d
  rw [Fintype.card_fin] at score
  change iidScore t raw (roundedScore a b v P) ≤
    (∑ j, roundedScore a b v P j (M j).card) + _ at bound
  unfold D
  linarith only [score,bound]
end
section
variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
variable {t d m N : Nat} [NeZero t] {g r x z a b v K ε : ℝ}
/-- This is the per-test premise for the dual bound. The same normalized
marks p can be used for tests with different t and different log weights. -/
theorem iid_conditional (embed : I ↪ F)
    (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z)) (hz1 : 16 ≤ z)
    (hK : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v) (hs : 3*a+b-v ≤ K) (hk2 : (3 / 2 * Real.log 2) ≤ K)
    (capacity : t ≤ N)
    (P : (J → I) → Finset J) (p : (J → I) → J → ℝ)
    (bad : Finset (J → I)) (ne : bad.Nonempty)
    (marks : ∀ u ∈ bad, BandMarks embed u (P u) (p u) t d m N ε) :
    (∑ u ∈ bad, ∑ j, binMean t (p u j) (roundedScore a b v (P u) j)) / bad.card ≤
      bandCost (Fintype.card J) (Fintype.card I) t d m N g r x z K ε +
        Real.log ((Fintype.card (J → I) : ℝ) / bad.card) := by
  let score := fun u => ∑ j, binMean t (p u j) (roundedScore a b v (P u) j)
  let rank := (((t-1)*(d+1) : Nat) : ℝ)*Real.log x
  let fee := fun n : Nat => K * ((t : ℝ)*ε + (m : ℝ)*t.choose 2 / n)
  have test (u) (hu : u ∈ bad) :
      ∃ D : Finset J, Real.exp (score u + rank - fee N) ≤
        denseZ embed (rsOrderedPairs (univ : Finset (Fin t))) d g r x z
          (starSplit I D u).1 (starSplit I D u).2 := by
    obtain ⟨n,S,raw,hn,inj,valid,size,freq,loss,shared⟩ := marks u hu
    have pos : 0 < N := (NeZero.pos t).trans_le capacity
    let : NeZero n := ⟨(pos.trans_le hn).ne'⟩
    obtain ⟨clip,sub,small,mass⟩ := clip_marks (ε := ε) raw (P u) (d+1)
      (by simpa only [Fintype.card_fin] using loss)
    have cap : t ≤ Fintype.card (Fin n) := by simpa using capacity.trans hn
    obtain ⟨D,bound⟩ := iid_point embed u hg hr hx le hz ha hb hv hz1 hK hp h0 hs hk2
      cap (P u) S inj raw clip sub valid size small mass shared
    rw [iidScore_eq,Fintype.card_fin] at bound
    have eq : score u = ∑ j, binMean t ((markCount raw j : ℝ)/n)
        (roundedScore a b v (P u) j) := by
      unfold score
      exact sum_congr rfl fun j _ => by rw [freq j]
    have fees : fee n ≤ fee N := by
      apply mul_le_mul_of_nonneg_left _ (h0.trans hp)
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast pos) (by exact_mod_cast hn))
    refine ⟨D,le_trans (Real.exp_le_exp.mpr (sub_le_sub_left fees _)) ?_⟩
    rw [eq]
    exact bound
  choose! D lower using test
  have h := dense_log_test (starSplit I) D embed (rsOrderedPairs (univ : Finset (Fin t)))
    (fun _ he => (mem_rsOrderedPairs.mp he).2.2.ne) d hg.le hr.le hx le hz bad ne
    (fun u => Real.exp (score u + rank - fee N)) (fun _ _ => Real.exp_pos _) lower
  simp only [Real.log_exp,rsOrderedPairs_card,card_univ,Fintype.card_fin,
    sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have pb : (0 : ℝ) < bad.card := by exact_mod_cast card_pos.mpr ne
  rw [sub_div,add_div,mul_div_cancel_left₀ _ pb.ne',mul_div_cancel_left₀ _ pb.ne'] at h
  unfold bandCost
  unfold score rank fee at h
  simp only [Nat.choose_two_right] at h ⊢
  linarith only [h]

end
end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess
