import PackedBundle0084
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

/-- Bernoulli's inequality at the tangent point gives the scalar bound
used in choosing a dense prefix. Here p is one less than E. -/
theorem power_gap (p : ℕ) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    x ^ p * (1 - x) ≤ ((p : ℝ) / (p + 1)) ^ (p + 1) / p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let c : ℝ := (p : ℝ) / (p + 1)
  have hc : 0 < c := by unfold c; positivity
  have h := one_add_mul_sub_le_pow
    (show (-1 : ℝ) ≤ c / x from le_trans (by norm_num) (div_pos hc hx).le) (p+1)
  have h' := mul_le_mul_of_nonneg_left h (pow_pos hx (p+1)).le
  rw [← mul_pow, mul_div_cancel₀ _ hx.ne', pow_succ x, Nat.cast_add, Nat.cast_one] at h'
  have tangent : x * (1 + ((p : ℝ) + 1) * (c / x - 1)) = p * (1 - x) := by
    unfold c
    field_simp
    ring
  rw [mul_assoc, tangent] at h'
  apply (le_div_iff₀ hp').mpr
  calc
    _ = x ^ p * ((p : ℝ) * (1 - x)) := by ring
    _ ≤ _ := h'

/-- The extra unit on the left accounts for the ceiling of a prefix
length. The margin depends only on the numerical parameters. -/
theorem clip_factor (p : ℕ) (hp : 0 < p) {k ε x : ℝ}
    (hk : 0 < k) (hx : 0 < x) (h1 : x ≤ 1)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε) :
    x ^ p * (k * (1 - x) + 1) ≤ ε * k := by
  have pw : x ^ p ≤ 1 := pow_le_one₀ hx.le h1
  have h := mul_le_mul_of_nonneg_right
    ((add_le_add (power_gap p hp hx) (le_refl (1 / k))).trans margin) hk.le
  rw [add_mul, div_mul_cancel₀ _ hk.ne'] at h
  linarith only [pw,h]

variable {A : Type*}

/-- Total excess in a prefix, written as a sum over just its heavy labels. -/
theorem excess_eq (S : Finset A) (X : A → ℝ) (k : ℝ) :
    (∑ i ∈ S, max (X i - k) 0) =
      (∑ i ∈ S.filter (fun i => k < X i), X i) -
        ((S.filter (fun i => k < X i)).card : ℝ) * k := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h.le)
  · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))

/-- If every r-column subprefix has mass at most C, the mean mass on
any larger set is at most C/r. Erasing a minimum-weight column can
only increase the mean. This does not assume any random ordering. -/
theorem subset_average {I : Type*} (w : I → ℝ) (P : Finset I) (r : ℕ)
    (C : ℝ) (hc : 0 ≤ C) (hr : r ≤ P.card)
    (cap : ∀ Q ⊆ P, Q.card = r → (∑ j ∈ Q, w j) ≤ C) :
    (r : ℝ) * (∑ j ∈ P, w j) ≤ (P.card : ℝ) * C := by
  by_cases zr : r = 0
  · rw [zr,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) hc
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases same : P.card = r
    · rw [same]
      exact mul_le_mul_of_nonneg_left (cap P (Subset.rfl) same) (Nat.cast_nonneg _)
    have big : 1 < P.card := by omega
    obtain ⟨i,hi,hmin⟩ := exists_max_image P (fun j => -w j)
      (card_pos.mp (by omega))
    have low : (P.card : ℝ) * w i ≤ ∑ j ∈ P, w j := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := P) (fun j hj => neg_le_neg_iff.mp (hmin j hj)))
    have card : (P.erase i).card = P.card - 1 := card_erase_of_mem hi
    have recBound := ih (P.erase i) (erase_ssubset hi) (by omega : r ≤ (P.erase i).card)
      (fun Q hQ => cap Q (hQ.trans (erase_subset i P)))
    rw [card,Nat.cast_sub (by omega : 1 ≤ P.card),Nat.cast_one] at recBound
    have splitSum := add_sum_erase P w hi
    have cmp : ((P.card : ℝ)-1) * (∑ j ∈ P, w j) ≤
        (P.card : ℝ) * (∑ j ∈ P.erase i, w j) := by
      linarith only [low,congrArg (fun z : ℝ => (P.card : ℝ) * z) splitSum]
    have big' : (1 : ℝ) < P.card := by exact_mod_cast big
    apply le_of_mul_le_mul_left _ (sub_pos.mpr big')
    linarith only [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left recBound (Nat.cast_nonneg P.card)]

/-- Select the sublist maximizing card / length^E. The averaging hypothesis
expresses the test on the prefix one shorter than the shortest prefix of T.
Here X S i counts the marks of label i on the chosen prefix of S. -/
theorem select (U : Finset A) (hu : U.Nonempty) (p : ℕ) (hp : 0 < p)
    (m : Finset A → ℝ) (X : Finset A → A → ℝ) {k ε : ℝ} (hk : 0 < k)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε)
    (size : ∀ S ⊆ U, S.Nonempty → k ≤ m S)
    (width : ∀ S ⊆ U, ∀ i ∈ S, X S i ≤ m S)
    (average : ∀ S ⊆ U, ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, k < X S i) →
      (m T - 1) * (∑ i ∈ T, X S i) ≤ m S * k * (T.card : ℝ)) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * k ^ (p+1) ≤ (S.card : ℝ) * m U ^ (p+1) ∧
      (∑ i ∈ S, max (X S i - k) 0) ≤ ε * k * (S.card : ℝ) := by
  let family := U.powerset.filter fun S => S.Nonempty
  have full : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hu⟩
  obtain ⟨S,hs,best⟩ := exists_max_image family
    (fun S => (S.card : ℝ) / m S ^ (p+1)) ⟨U,full⟩
  obtain ⟨sub,ne⟩ := mem_filter.mp hs
  have su := mem_powerset.mp sub
  have ms := hk.trans_le (size S su ne)
  have mu := hk.trans_le (size U (Subset.rfl) hu)
  refine ⟨S,su,ne,?_,?_⟩
  · have h := (div_le_div_iff₀ (pow_pos mu (p+1)) (pow_pos ms (p+1))).mp (best U full)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (size S su ne) (p+1))
      (Nat.cast_nonneg U.card)).trans h
  rw [excess_eq]
  let T := S.filter fun i => k < X S i
  have ts : T ⊆ S := filter_subset _ _
  have small : 1 ≤ ε * k := by
    have weak : 1 / k ≤ ε := by
      refine le_trans ?_ margin
      exact le_add_of_nonneg_left (by positivity)
    exact (div_le_iff₀ hk).mp weak
  by_cases nt : T.Nonempty
  · have tu := ts.trans su
    have mt := hk.trans_le (size T tu nt)
    have mem : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr tu,nt⟩
    let x := m T / m S
    have hx : 0 < x := div_pos mt ms
    have xm : m S * x = m T := mul_div_cancel₀ _ ms.ne'
    have pot := (div_le_div_iff₀ (pow_pos mt (p+1)) (pow_pos ms (p+1))).mp (best T mem)
    have rel : (T.card : ℝ) ≤ x ^ (p+1) * S.card := by
      unfold x
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ms (p+1)), mul_comm _ (S.card : ℝ)]
      exact pot
    have upper : (∑ i ∈ T, X S i) ≤ (T.card : ℝ) * m S := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := T) (fun i hi => width S su i (ts hi)))
    have av := average S su T ts nt (fun i hi => (mem_filter.mp hi).2)
    have loss : x * ((∑ i ∈ T, X S i) - (T.card : ℝ) * k) ≤
        (k * (1 - x) + 1) * T.card := by
      apply le_of_mul_le_mul_left _ ms
      rw [← mul_assoc, xm]
      have eq := congrArg (fun z : ℝ => z * k * T.card) xm
      linarith only [av,upper,eq]
    apply le_of_mul_le_mul_left _ hx
    refine loss.trans ?_
    by_cases h1 : x ≤ 1
    · have hpos : 0 ≤ k * (1 - x) + 1 := by
        exact add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h1)) zero_le_one
      refine (mul_le_mul_of_nonneg_left rel hpos).trans ?_
      calc
        _ = x * (x ^ p * (k * (1 - x) + 1)) * S.card := by rw [pow_succ]; ring
        _ ≤ x * (ε * k) * S.card := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (clip_factor p hp hk hx h1 margin) hx.le) (Nat.cast_nonneg _)
        _ = _ := by ring
    · have h2 : k * (1 - x) + 1 ≤ 1 := by
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk.le
          (sub_nonpos.mpr (le_of_not_ge h1)))
      have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ts)
      have hr : 1 ≤ x * (ε * k) := one_le_mul_of_one_le_of_one_le (le_of_not_ge h1) small
      rw [← mul_assoc x]
      exact mul_le_mul (h2.trans hr) le (Nat.cast_nonneg _) (zero_le_one.trans hr)
  · have empty := not_nonempty_iff_eq_empty.mp nt
    change (∑ i ∈ T, X S i) - (T.card : ℝ) * k ≤ _
    rw [empty, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (zero_le_one.trans small) (Nat.cast_nonneg _)

/-- Application to an incidence matrix, including the averaging premise of
`select`. P S is any shortest prefix reaching mass k times the label count.
Ordering columns by mass makes it possible to choose such a prefix. -/
theorem select_marks {I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (P : Finset A → Finset I)
    (p : ℕ) (hp : 0 < p) {k ε : ℝ} (hk : 0 < k)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (inside : ∀ S ⊆ U, P S ⊆ D)
    (reaches : ∀ S ⊆ U, S.Nonempty →
      k * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j)
    (shortest : ∀ S ⊆ U, S.Nonempty → ∀ Q ⊆ D,
      k * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Q, w i j) → (P S).card ≤ Q.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * k ^ (p+1) ≤ (S.card : ℝ) * ((P U).card : ℝ) ^ (p+1) ∧
      (∑ i ∈ S, max ((∑ j ∈ P S, w i j) - k) 0) ≤ ε * k * (S.card : ℝ) := by
  have width (S : Finset A) (su : S ⊆ U) (i : A) (hi : i ∈ S) :
      (∑ j ∈ P S, w i j) ≤ ((P S).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P S) (fun j hj => unit i (su hi) j (inside S su hj))
  have size (S : Finset A) (su : S ⊆ U) (ne : S.Nonempty) :
      k ≤ ((P S).card : ℝ) := by
    have cs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    apply le_of_mul_le_mul_right _ cs
    refine (reaches S su ne).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (width S su)
  refine select U hu p hp (fun S => ((P S).card : ℝ))
    (fun S i => ∑ j ∈ P S, w i j) hk margin size width ?_
  intro S su T ts nt heavy
  have tu := ts.trans su
  have len : (P T).card ≤ (P S).card := by
    apply shortest T tu nt (P S) (inside S su)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := T) (fun i hi => (heavy i hi).le))
  have pos : 0 < (P T).card := by exact_mod_cast hk.trans_le (size T tu nt)
  have short := subset_average (fun j => ∑ i ∈ T, w i j) (P S) ((P T).card - 1)
    (k * (T.card : ℝ)) (mul_nonneg hk.le (Nat.cast_nonneg _)) (by omega)
  have bound : ∀ Q ⊆ P S, Q.card = (P T).card - 1 →
      (∑ j ∈ Q, ∑ i ∈ T, w i j) ≤ k * (T.card : ℝ) := by
    intro Q sub lenQ
    rw [sum_comm]
    by_contra! h
    have hlen := shortest T tu nt Q (sub.trans (inside S su)) h.le
    omega
  have ans := short bound
  rw [Nat.cast_sub (by omega : 1 ≤ (P T).card),Nat.cast_one,sum_comm,← mul_assoc] at ans
  exact ans

end
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

/-- Each fixed star subset may have its own exposure order. The selector can see
the entire domain. The common multiplicative bound on the sum over outcomes
can include the number of ordered domains when working with counting measure. -/
theorem adaptive_history {I Ω : Type*} (D : Finset I) (outcomes : Finset Ω)
    (Z : Finset I → Ω → ℝ) (choose : Ω → Finset I)
    (inside : ∀ o ∈ outcomes, choose o ⊆ D)
    (pos : ∀ s ∈ D.powerset, ∀ o ∈ outcomes, 0 ≤ Z s o)
    (C star pair : ℝ)
    (fixed : ∀ s ∈ D.powerset, ∑ o ∈ outcomes, Z s o ≤
      C * (star ^ s.card * pair ^ (D \ s).card)) :
    ∑ o ∈ outcomes, Z (choose o) o ≤ C * (star + pair) ^ D.card := by
  calc
    _ ≤ ∑ o ∈ outcomes, ∑ s ∈ D.powerset, Z s o := by
      refine sum_le_sum fun o ho => ?_
      exact single_le_sum (f := fun s => Z s o) (fun s hs => pos s hs o ho)
        (mem_powerset.mpr (inside o ho))
    _ = ∑ s ∈ D.powerset, ∑ o ∈ outcomes, Z s o := sum_comm
    _ ≤ ∑ s ∈ D.powerset, C * (star ^ s.card * pair ^ (D \ s).card) :=
      sum_le_sum fixed
    _ = _ := by
      rw [← mul_sum]
      have h := Finset.prod_add (fun _ : I => star) (fun _ => pair) D
      simp only [prod_const] at h
      rw [h]

end
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]

/-- A row of the history tests equality of two labels at a single point. -/
def rsRow (k : Nat) (x : F) (a b : A) : (A → degreeLT F k) →ₗ[F] F where
  toFun p := (p a).val.eval x - (p b).val.eval x
  map_add' p q := by simp only [Pi.add_apply,Submodule.coe_add,eval_add]; ring
  map_smul' c p := by simp [eval_smul,mul_sub]

def rsRows (k : Nat) (x : I → F) (a b : I → A) :
    (A → degreeLT F k) →ₗ[F] (I → F) := LinearMap.pi fun i => rsRow k (x i) (a i) (b i)

/-- Independent interpolation for each label realizes any prescribed
vector of star differences. Multiple rows at the same coordinate
consume only one interpolation site per incident label. -/
theorem rs_stars_onto [DecidableEq J] (k : Nat) (x : J → F)
    (edges : I ↪ J × A) (center : J → A) (sites : A → Finset J)
    (inj : ∀ a, Set.InjOn x ↑(sites a)) (small : ∀ a, (sites a).card ≤ k)
    (leaf : ∀ i, (edges i).1 ∈ sites (edges i).2)
    (hub : ∀ i, (edges i).1 ∈ sites (center (edges i).1))
    (proper : ∀ i, (edges i).2 ≠ center (edges i).1) :
    Function.Surjective (rsRows k (fun i => x (edges i).1)
      (fun i => (edges i).2) (fun i => center (edges i).1)) := by
  intro y
  let value := Function.extend edges y (fun _ => 0)
  let r := fun a j => if a = center j then 0 else value (j,a)
  let p : A → degreeLT F k := fun a => ⟨Lagrange.interpolate (sites a) x (r a),
    mem_degreeLT.mpr ((Lagrange.degree_interpolate_lt _ (inj a)).trans_le
      (by exact_mod_cast small a))⟩
  have read (a : A) (j : J) (hj : j ∈ sites a) :
      (p a).val.eval (x j) = r a j := Lagrange.eval_interpolate_at_node _ (inj a) hj
  refine ⟨p,?_⟩
  funext i
  change (p (edges i).2).val.eval (x (edges i).1) -
    (p (center (edges i).1)).val.eval (x (edges i).1) = y i
  rw [read _ _ (leaf i),read _ _ (hub i)]
  simp only [r,if_neg (proper i),ite_true,sub_zero,Prod.mk.eta]
  exact edges.injective.extend_apply y _ i

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable {k : Nat} [Fintype A]

theorem rs_poly_dim (F : Type) [Field F] (k : Nat) :
    finrank F (degreeLT F k) = k := by
  rw [(degreeLTEquiv F k).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_fin]

local instance rs_finite (F : Type) [Field F] (k : Nat) : FiniteDimensional F (degreeLT F k) :=
  (degreeLTEquiv F k).symm.finiteDimensional

abbrev RSSpace (F A : Type) [Field F] (k : Nat) := Submodule F (A → degreeLT F k)

def rsRank (U : RSSpace F A k) : Nat := Fintype.card A * k - finrank F U

theorem rs_dim (F A : Type) [Field F] [Fintype A] (k : Nat) :
    finrank F (A → degreeLT F k) = Fintype.card A * k := by
  rw [finrank_pi_fintype]
  simp [rs_poly_dim]

theorem rs_rank_ker [Fintype I] (M : (A → degreeLT F k) →ₗ[F] (I → F))
    (onto : Function.Surjective M) : rsRank (LinearMap.ker M) = Fintype.card I := by
  have eq := LinearMap.finrank_range_add_finrank_ker M
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fintype_fun_eq_card,rs_dim] at eq
  unfold rsRank
  omega

/-- Adding the same polynomial to every label preserves all differences. -/
theorem rs_rank_cap [Nonempty A] (U : RSSpace F A k)
    (diag : ∀ p : degreeLT F k, (fun _ => p) ∈ U) :
    rsRank U ≤ (Fintype.card A - 1) * k := by
  let M : degreeLT F k →ₗ[F] U :=
    { toFun := fun p => ⟨fun _ => p,diag p⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective M := fun _ _ h =>
    congrFun (congrArg Subtype.val h) (Classical.arbitrary A)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [rs_poly_dim] at le
  rw [rsRank,Nat.sub_mul,one_mul]
  exact Nat.sub_le_sub_left le _

theorem rs_rank_step {U V : RSSpace F A k} (lt : V < U) :
    rsRank U + 1 ≤ rsRank V := by
  have sub := Submodule.finrank_lt_finrank_of_lt lt
  have bound := U.finrank_le
  rw [rs_dim] at bound
  unfold rsRank
  omega

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable {k d : Nat}

def rsSeparate (U : RSSpace F A k) : Prop :=
  ∀ a b : A, a ≠ b → ∃ p ∈ U, p a ≠ p b

def rsAdd (U : RSSpace F A k) (x : F) (a b : A) :=
  U ⊓ LinearMap.ker (rsRow k x a b)

theorem rs_add_mem (U : RSSpace F A k) (x : F) (a b : A) (p : A → degreeLT F k) :
    p ∈ rsAdd U x a b ↔ p ∈ U ∧ (p a).val.eval x = (p b).val.eval x := by
  rw [rsAdd,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => sub_eq_zero

/-- A dependent pair equality at the next coordinate holds for every
solution of the earlier equations. Fix one separating solution before
revealing this coordinate, then count its roots. -/
theorem rs_dependent [Fintype I] (v : I ↪ F) (U : RSSpace F A (d+1))
    (ok : rsSeparate U) {a b : A} (ne : a ≠ b) :
    (univ.filter fun i => rsAdd U (v i) a b = U).card ≤ d := by
  obtain ⟨p,hp,diff⟩ := ok a b ne
  let f := (p a).val - (p b).val
  have nz : f ≠ 0 := sub_ne_zero.mpr (fun e => diff (Subtype.ext e))
  have hd : f.natDegree ≤ d := Nat.le_of_lt_succ
    ((natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp
      ((degreeLT F (d+1)).sub_mem (p a).property (p b).property)))
  let s := univ.filter fun i => rsAdd U (v i) a b = U
  have incl : s.image v ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have mem : p ∈ rsAdd U (v i) a b := by rw [(mem_filter.mp hi).2]; exact hp
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    change f.eval (v i) = 0
    unfold f
    rw [eval_sub, (rs_add_mem _ _ _ _ _ |>.mp mem).2,sub_self]
  change s.card ≤ d
  rw [← card_image_of_injective s v.injective]
  exact (card_le_card incl).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable [Fintype A] [Fintype I] {d : Nat}

theorem rs_pair_sum (v : I ↪ F) (U : RSSpace F A (d+1))
    (ok : rsSeparate U) {a b : A} (ne : a ≠ b) {x : ℝ} (hx : 0 ≤ x) (le : x ≤ 1) :
    (∑ i, x ^ rsRank (rsAdd U (v i) a b)) ≤
      ((d : ℝ) + Fintype.card I * x) * x ^ rsRank U := by
  let dep := fun i => rsAdd U (v i) a b = U
  have bound : ((univ.filter dep).card : ℝ) ≤ d := by exact_mod_cast rs_dependent v U ok ne
  calc
    _ ≤ ∑ i, ((if dep i then (1:ℝ) else 0) + x) * x ^ rsRank U := by
        apply sum_le_sum
        intro i _
        by_cases h : dep i
        · rw [if_pos h,show rsAdd U (v i) a b = U from h]
          exact le_mul_of_one_le_left (pow_nonneg hx _) (le_add_of_nonneg_right hx)
        · rw [if_neg h,zero_add,← pow_succ']
          exact pow_le_pow_of_le_one hx le (rs_rank_step (lt_of_le_of_ne inf_le_left h))
    _ ≤ _ := by
        rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,
          nsmul_eq_mul,nsmul_eq_mul,mul_one]
        exact mul_le_mul_of_nonneg_right (add_le_add_left bound _) (pow_nonneg hx _)

/-- Enumerate one suffix step, keeping only kernels that can still
separate all labels. A skip leaves the current kernel unchanged. -/
def rsNext (pairs : Finset (A × A)) (z : ℝ)
    (w : RSSpace F A (d+1) → ℝ) (U : RSSpace F A (d+1)) (v : F) :=
  if rsSeparate U then w U + z * ∑ e ∈ pairs, w (rsAdd U v e.1 e.2) else 0

def rsFactor (q d C : Nat) (x z : ℝ) : ℝ :=
  q + z * C * ((d : ℝ) + q * x)

theorem rs_next_sum (v : I ↪ F) (pairs : Finset (A × A))
    (distinct : ∀ e ∈ pairs, e.1 ≠ e.2) {x z : ℝ}
    (hx : 0 ≤ x) (le : x ≤ 1) (hz : 0 ≤ z)
    (U : RSSpace F A (d+1)) :
    (∑ i, rsNext pairs z (fun V => x ^ rsRank V) U (v i)) ≤
      rsFactor (Fintype.card I) d pairs.card x z * x ^ rsRank U := by
  by_cases ok : rsSeparate U
  · simp only [rsNext,if_pos ok,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← mul_sum]
    rw [sum_comm]
    have h := sum_le_card_nsmul _ _ _ (fun e he =>
      rs_pair_sum v U ok (distinct e he) hx le)
    rw [nsmul_eq_mul] at h
    refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hz)) ?_
    unfold rsFactor
    exact le_of_eq (by ring)
  · simp only [rsNext,if_neg ok,sum_const_zero]
    unfold rsFactor
    positivity

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

/-- Split the powerset expansion into the empty set, singletons, and larger sets. -/
theorem rs_prefix_mass {α : Type*} (s : Finset α) (r : ℝ) :
    (1 + (s.card : ℝ) * r) + (∑ S ∈ s.powerset.filter (fun S => 2 ≤ S.card), r ^ S.card) =
      (1 + r) ^ s.card := by
  classical
  have small : (s.powerset.filter fun S => ¬ 2 ≤ S.card) =
      s.powersetCard 0 ∪ s.powersetCard 1 := by
    ext S
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    by_cases sub : S ⊆ s
    · simp only [sub, true_and]
      omega
    · simp [sub]
  have dis : Disjoint (s.powersetCard 0) (s.powersetCard 1) := by
    refine disjoint_left.mpr fun S h0 h1 => ?_
    have a := (mem_powersetCard.mp h0).2
    have b := (mem_powersetCard.mp h1).2
    omega
  have one : (∑ S ∈ s.powersetCard 1, r ^ S.card) = (s.card : ℝ) * r := by
    calc
      _ = ∑ _S ∈ s.powersetCard 1, r := by
        refine sum_congr rfl fun S hS => ?_
        rw [(mem_powersetCard.mp hS).2, pow_one]
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, Nat.choose_one_right]
  have expansion : (1 + r) ^ s.card = ∑ S ∈ s.powerset, r ^ S.card := by
    simpa only [prod_const] using (Finset.prod_one_add (f := fun _ : α => r) s)
  rw [expansion, ← sum_filter_add_sum_filter_not s.powerset (fun S => 2 ≤ S.card),
    small, sum_union dis, one, powersetCard_zero, sum_singleton, card_empty, pow_zero,
    add_comm (1 + (s.card : ℝ) * r)]

/-- Total weight for skipping a coordinate or marking at least two labels. -/
theorem rs_prefix_weight (q : Type*) [Fintype q] (r : ℝ) (hr : 0 ≤ r) :
    1 + (∑ S ∈ (univ : Finset q).powerset.filter (fun S => 2 ≤ S.card),
      r ^ S.card / (1 + (Fintype.card q : ℝ) * r)) =
      (1 + r) ^ Fintype.card q / (1 + (Fintype.card q : ℝ) * r) := by
  have pos : 0 < 1 + (Fintype.card q : ℝ) * r := by positivity
  have mass := rs_prefix_mass (univ : Finset q) r
  rw [card_univ] at mass
  rw [← sum_div, ← mass, add_div, div_self pos.ne']

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable [Fintype A] [Fintype I] {d : Nat}

def rsRun (pairs : Finset (A × A)) (x z : ℝ) :
    List F → RSSpace F A (d+1) → ℝ
  | [], U => if rsSeparate U then x ^ rsRank U else 0
  | y :: ys, U => rsNext pairs z (rsRun pairs x z ys) U y

theorem rs_run_sum (v : I ↪ F) (pairs : Finset (A × A))
    (distinct : ∀ e ∈ pairs, e.1 ≠ e.2) {x z : ℝ}
    (hx : 0 ≤ x) (le : x ≤ 1) (hz : 0 ≤ z)
    (n : Nat) (U : RSSpace F A (d+1)) :
    (∑ ys : Fin n → I, rsRun pairs x z (List.ofFn (v ∘ ys)) U) ≤
      rsFactor (Fintype.card I) d pairs.card x z ^ n * x ^ rsRank U := by
  let factor := rsFactor (Fintype.card I) d pairs.card x z
  have pos : 0 ≤ factor := by unfold factor rsFactor; positivity
  induction n generalizing U with
  | zero =>
    simp only [List.ofFn_zero,rsRun,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,pow_zero,one_smul,one_mul]
    split <;> first | exact le_rfl | positivity
  | succ n ih =>
    let f := fun ys : Fin (n+1) → I => rsRun pairs x z (List.ofFn (v ∘ ys)) U
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    have eq := Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl)
    rw [Fintype.sum_prod_type] at eq
    change (∑ ys, f ys) ≤ factor ^ (n+1) * _
    rw [← eq,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rs_next_sum v pairs distinct hx le hz U)
      (pow_nonneg pos n))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have head (ys : Fin n → I) : f (e (i,ys)) =
        rsNext pairs z (rsRun pairs x z (List.ofFn (v ∘ ys))) U (v i) := by
      simp only [f,e,Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,
        Function.comp_apply,Fin.cons_zero,Fin.cons_succ,rsRun]
      rfl
    simp only [head,rsNext]
    by_cases ok : rsSeparate U
    · simp only [if_pos ok,sum_add_distrib,← mul_sum]
      rw [sum_comm,mul_add,mul_left_comm _ z,Finset.mul_sum _ _ (factor ^ n)]
      exact add_le_add (ih U) (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ih _) hz)
    · simp [ok]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable [Fintype A] {d : Nat} {x z : ℝ} (pairs : Finset (A × A))

theorem rs_run_nonneg (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ys : List F) (U : RSSpace F A (d+1)) : 0 ≤ rsRun pairs x z ys U := by
  induction ys generalizing U with
  | nil => rw [rsRun]; split <;> positivity
  | cons y ys ih =>
    rw [rsRun,rsNext]
    split
    · exact add_nonneg (ih U) (mul_nonneg hz (sum_nonneg fun _ _ => ih _))
    · exact le_rfl

def rsPairs (W : RSSpace F A (d+1)) (y : F) : Finset (A × A) :=
  pairs.filter fun e => W ≤ LinearMap.ker (rsRow (d+1) y e.1 e.2)

def rsScore (z : ℝ) (W : RSSpace F A (d+1)) (ys : List F) :=
  (ys.map fun y => 1 + z * (rsPairs pairs W y).card).prod

/-- All marked suffix choices contain the same separating solution
space. This permits a product lower bound without independence of marks. -/
theorem rs_run_lower [Nonempty A] (hx : 0 ≤ x) (le : x ≤ 1) (hz : 0 ≤ z)
    (W : RSSpace F A (d+1)) (sep : rsSeparate W)
    (ys : List F) (U : RSSpace F A (d+1)) (inc : W ≤ U)
    (diag : ∀ p : degreeLT F (d+1), (fun _ => p) ∈ U) :
    rsScore pairs z W ys * x ^ ((Fintype.card A - 1) * (d+1)) ≤ rsRun pairs x z ys U := by
  induction ys generalizing U with
  | nil =>
    have ok : rsSeparate U := by
      intro a b ne
      obtain ⟨p,hp,e⟩ := sep a b ne
      exact ⟨p,inc hp,e⟩
    rw [rsRun,if_pos ok,rsScore,List.map_nil,List.prod_nil,one_mul]
    exact pow_le_pow_of_le_one hx le (rs_rank_cap U diag)
  | cons y ys ih =>
    have ok : rsSeparate U := by
      intro a b ne
      obtain ⟨p,hp,e⟩ := sep a b ne
      exact ⟨p,inc hp,e⟩
    rw [rsRun,rsNext,if_pos ok]
    let m := rsScore pairs z W ys * x ^ ((Fintype.card A - 1) * (d+1))
    have sum : (rsPairs pairs W y).card * m ≤
        ∑ e ∈ pairs, rsRun pairs x z ys (rsAdd U y e.1 e.2) := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ pairs) (fun _ _ _ => rs_run_nonneg pairs hx hz ys _))
      intro e he
      apply ih _ (le_inf inc (mem_filter.mp he).2)
      intro p
      exact (rs_add_mem _ _ _ _ _).mpr ⟨diag p,rfl⟩
    refine le_trans ?_ (add_le_add (ih U inc diag) (mul_le_mul_of_nonneg_left sum hz))
    simp only [m,rsScore,List.map_cons,List.prod_cons]
    exact le_of_eq (by ring)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable [Fintype A] [Fintype I] [Fintype J] {d m n : Nat}

/-- Normalize the suffix weight by the actual prefix rank. This agrees
with the star weighting on independent histories and allows us to keep
dependent prefix choices as well. -/
def rsPartition (v : I ↪ F) (pairs : Finset (A × A)) (x z : ℝ)
    (w : J → ℝ) (U : (Fin m → I) → (Fin m → J) → RSSpace F A (d+1))
    (p : Fin m → I) (s : Fin n → I) : ℝ :=
  ∑ c, (∏ i, w (c i)) * (rsRun pairs x z (List.ofFn (v ∘ s)) (U p c) / x ^ rsRank (U p c))

theorem rs_partition_sum (v : I ↪ F) (pairs : Finset (A × A))
    (distinct : ∀ e ∈ pairs, e.1 ≠ e.2) {x z : ℝ}
    (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (w : J → ℝ) (hw : ∀ c, 0 ≤ w c)
    (U : (Fin m → I) → (Fin m → J) → RSSpace F A (d+1))
    (p : Fin m → I) (n : Nat) :
    (∑ s : Fin n → I, rsPartition v pairs x z w U p s) ≤
      (∑ c, w c) ^ m * rsFactor (Fintype.card I) d pairs.card x z ^ n := by
  let factor := rsFactor (Fintype.card I) d pairs.card x z
  have coeff : (∑ c : Fin m → J, ∏ i, w (c i)) = (∑ j, w j)^m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (j : J) => w j)]
    simp
  unfold rsPartition
  rw [sum_comm,← coeff,Finset.sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [← Finset.mul_sum,← sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hw _)
  exact (div_le_iff₀ (pow_pos hx _)).mpr (rs_run_sum v pairs distinct hx.le le hz n (U p c))

theorem rs_partition_term (v : I ↪ F) (pairs : Finset (A × A)) {x z : ℝ}
    (hx : 0 < x) (hz : 0 ≤ z) (w : J → ℝ) (hw : ∀ c, 0 ≤ w c)
    (U : (Fin m → I) → (Fin m → J) → RSSpace F A (d+1))
    (p : Fin m → I) (s : Fin n → I) (c : Fin m → J) :
    (∏ i, w (c i)) * (rsRun pairs x z (List.ofFn (v ∘ s)) (U p c) / x ^ rsRank (U p c))
      ≤ rsPartition v pairs x z w U p s := by
  exact single_le_sum (f := fun b => (∏ i, w (b i)) *
    (rsRun pairs x z (List.ofFn (v ∘ s)) (U p b) / x ^ rsRank (U p b)))
    (fun b _ => mul_nonneg (prod_nonneg fun i _ => hw _)
      (div_nonneg (rs_run_nonneg pairs hx.le hz _ _) (pow_nonneg hx.le _))) (mem_univ c)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable [Fintype A] [Nonempty A] {m : Nat}

abbrev RSChoice (A : Type) [Fintype A] :=
  Option ↥((univ : Finset A).powerset.filter (fun S => 2 ≤ S.card))

def rsWeight (r : ℝ) : RSChoice A → ℝ
  | none => 1
  | some s => r ^ s.val.card / (1 + (Fintype.card A : ℝ) * r)

theorem rs_weight_sum (r : ℝ) (hr : 0 ≤ r) :
    (∑ c : RSChoice A, rsWeight r c) =
      (1+r)^Fintype.card A / (1 + (Fintype.card A : ℝ) * r) := by
  rw [Fintype.sum_option,← rs_prefix_weight A r hr]
  simp only [rsWeight]
  congr 1
  exact Finset.sum_attach _ (fun S : Finset A => r ^ S.card / (1 + (Fintype.card A : ℝ) * r))

def rsSet (c : RSChoice A) : Finset A := c.elim ∅ Subtype.val

def rsCenter (c : RSChoice A) : A :=
  if h : (rsSet c).Nonempty then h.choose else Classical.arbitrary A

theorem rs_center_mem (c : RSChoice A) (h : (rsSet c).Nonempty) : rsCenter c ∈ rsSet c := by
  rw [rsCenter,dif_pos h]
  exact h.choose_spec

abbrev RSEdges (c : Fin m → RSChoice A) :=
  Σ i, ↥((rsSet (c i)).erase (rsCenter (c i)))

def rsEdges (c : Fin m → RSChoice A) : RSEdges c ↪ Fin m × A where
  toFun e := (e.1,e.2.val)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk i) (Subtype.ext eq)

def rsStart (k : Nat) (v : I ↪ F) (p : Fin m → I) (c : Fin m → RSChoice A) :
    RSSpace F A k :=
  LinearMap.ker (rsRows k (fun e : RSEdges c => v (p e.1))
    (fun e => e.2.val) (fun e => rsCenter (c e.1)))

theorem rs_start_rank (k : Nat) (v : I ↪ F) (p : Fin m → I) (c : Fin m → RSChoice A)
    (sites : A → Finset (Fin m)) (inj : ∀ a, Set.InjOn p ↑(sites a))
    (small : ∀ a, (sites a).card ≤ k) (marked : ∀ i a, a ∈ rsSet (c i) → i ∈ sites a) :
    rsRank (rsStart k v p c) = ∑ i, ((rsSet (c i)).card - 1) := by
  have onto := rs_stars_onto k (v ∘ p) (rsEdges c) (fun i => rsCenter (c i)) sites
    (fun a _ h _ g eq => inj a h g (v.injective eq)) small
    (fun e => marked _ _ (mem_erase.mp e.2.property).2)
    (fun e => marked _ _ (rs_center_mem _ ⟨_,(mem_erase.mp e.2.property).2⟩))
    (fun e => (mem_erase.mp e.2.property).1)
  refine (rs_rank_ker _ onto).trans ?_
  unfold RSEdges
  rw [Fintype.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_coe]
  by_cases h : (rsSet (c i)).Nonempty
  · exact card_erase_of_mem (rs_center_mem _ h)
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

variable {A : Type*} [LinearOrder A]

/-- Keep exactly one orientation of each pair of distinct labels. -/
def rsOrderedPairs (S : Finset A) : Finset (A × A) :=
  (S ×ˢ S).filter fun p => p.1 < p.2

@[simp] theorem mem_rsOrderedPairs {S : Finset A} {p : A × A} :
    p ∈ rsOrderedPairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
  simp only [rsOrderedPairs, mem_filter, mem_product, and_assoc]

theorem rsOrderedPairs_card (S : Finset A) :
    (rsOrderedPairs S).card = S.card * (S.card - 1) / 2 := by
  rw [rsOrderedPairs, card_product_filter_lt, Nat.choose_two_right]

theorem rsOrderedPairs_mono {S T : Finset A} (h : S ⊆ T) :
    rsOrderedPairs S ⊆ rsOrderedPairs T := by
  intro p hp
  obtain ⟨ha, hb, hab⟩ := mem_rsOrderedPairs.mp hp
  exact mem_rsOrderedPairs.mpr ⟨h ha, h hb, hab⟩

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]
variable [Fintype A] [Nonempty A] {m n d : Nat} {x z r : ℝ}


theorem rs_marked_score [LinearOrder A] (v : I ↪ F) (s : Fin n → I) (hz : 0 ≤ z)
    (W : RSSpace F A (d+1)) (S : Fin n → Finset A)
    (keep : ∀ i a b, a ∈ S i → b ∈ S i →
      W ≤ LinearMap.ker (rsRow (d+1) (v (s i)) a b)) :
    (∏ i, (1 + z * (((S i).card * ((S i).card - 1) / 2 : Nat) : ℝ))) ≤
      rsScore (rsOrderedPairs univ) z W (List.ofFn (v ∘ s)) := by
  rw [rsScore,List.map_ofFn,List.prod_ofFn]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  simp only [Function.comp_apply,← rsOrderedPairs_card]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hz)
  intro e he
  obtain ⟨ha,hb,_⟩ := mem_rsOrderedPairs.mp he
  exact mem_filter.mpr ⟨rsOrderedPairs_mono (subset_univ _) he,keep i _ _ ha hb⟩

theorem rs_marked_start (v : I ↪ F) (p : Fin m → I) (c : Fin m → RSChoice A)
    (W : RSSpace F A (d+1)) (keep : ∀ i a b, a ∈ rsSet (c i) → b ∈ rsSet (c i) →
      W ≤ LinearMap.ker (rsRow (d+1) (v (p i)) a b)) : W ≤ rsStart (d+1) v p c := by
  intro q hq
  apply LinearMap.mem_ker.mpr
  funext e
  have ha := (mem_erase.mp e.2.property).2
  exact LinearMap.mem_ker.mp (keep e.1 _ _ ha (rs_center_mem _ ⟨_,ha⟩) hq)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {F A I : Type} [Field F] [Fintype A]
variable {m n d : Nat} {g r x z : ℝ}

/-- The outer sum chooses the star positions. There is no skip or
two-label choice at these positions. Zero weights let us reuse the
existing star-row kernel and its rank normalization. -/
def starWeight (g r : ℝ) : RSChoice A → ℝ
  | none => 0
  | some s => if 3 ≤ s.val.card then g * r ^ s.val.card else 0

theorem starWeight_nonneg (hg : 0 ≤ g) (hr : 0 ≤ r) (c : RSChoice A) :
    0 ≤ starWeight g r c := by
  cases c with
  | none => exact le_rfl
  | some s =>
    simp only [starWeight]
    split <;> positivity

def starMass (t : Nat) (g r : ℝ) : ℝ :=
  g * ((1+r)^t - 1 - t*r - (t.choose 2 : ℝ)*r^2)

theorem starWeight_sum (A : Type) [Fintype A] (g r : ℝ) :
    (∑ c : RSChoice A, starWeight g r c) = starMass (Fintype.card A) g r := by
  let s := (univ : Finset A)
  let t := s.powerset.filter fun S => 2 ≤ S.card
  have two : (t.filter fun S => ¬ 3 ≤ S.card) = s.powersetCard 2 := by
    ext S
    simp only [t,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,h2⟩,h3⟩
      exact ⟨hs, by omega⟩
    · rintro ⟨hs,h2⟩
      exact ⟨⟨hs, by omega⟩, by omega⟩
  have pair : (∑ S ∈ s.powersetCard 2, r ^ S.card) = (s.card.choose 2 : ℝ)*r^2 := by
    calc
      _ = ∑ _S ∈ s.powersetCard 2, r^2 := by
        refine sum_congr rfl fun S hS => ?_
        rw [(mem_powersetCard.mp hS).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]
  have mass := rs_prefix_mass s r
  change 1 + (s.card : ℝ) * r + (∑ S ∈ t, r ^ S.card) = (1+r)^s.card at mass
  rw [← sum_filter_add_sum_filter_not t (fun S => 3 ≤ S.card),two,pair] at mass
  rw [Fintype.sum_option]
  simp only [starWeight,zero_add]
  have attached :
      (∑ S : ↥t, if 3 ≤ S.val.card then g * r ^ S.val.card else 0) =
      (∑ S ∈ t, if 3 ≤ S.card then g * r ^ S.card else 0) :=
    Finset.sum_attach t (fun S : Finset A => if 3 ≤ S.card then g * r ^ S.card else 0)
  rw [attached]
  rw [← sum_filter, ← Finset.mul_sum,starMass]
  congr 1
  change _ = (1+r)^s.card - 1 - (s.card : ℝ)*r - (s.card.choose 2 : ℝ)*r^2
  linarith only [mass]

variable [Nonempty A]

def denseZ (v : I ↪ F) (pairs : Finset (A × A)) (d : Nat) (g r x z : ℝ)
    (p : Fin m → I) (s : Fin n → I) :=
  rsPartition v pairs x z (starWeight g r) (rsStart (d+1) v) p s

theorem denseZ_nonneg (v : I ↪ F) (pairs : Finset (A × A)) (d : Nat)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 < x) (hz : 0 ≤ z)
    (p : Fin m → I) (s : Fin n → I) : 0 ≤ denseZ v pairs d g r x z p s := by
  unfold denseZ rsPartition
  exact sum_nonneg fun c _ => mul_nonneg (prod_nonneg fun _ _ => starWeight_nonneg hg hr _)
    (div_nonneg (rs_run_nonneg pairs hx.le hz _ _) (pow_nonneg hx.le _))

/-- The suffix estimate is conditional on the prefix values. In particular
the prefix values need not be distinct in the upper bound. -/
theorem denseZ_sum [Fintype I] (v : I ↪ F) (pairs : Finset (A × A))
    (distinct : ∀ e ∈ pairs, e.1 ≠ e.2) (d : Nat)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (p : Fin m → I) (n : Nat) :
    (∑ s : Fin n → I, denseZ v pairs d g r x z p s) ≤
      starMass (Fintype.card A) g r ^ m * rsFactor (Fintype.card I) d pairs.card x z ^ n := by
  have h := rs_partition_sum v pairs distinct hx le hz (starWeight g r)
    (starWeight_nonneg hg hr) (rsStart (d+1) v) p n
  rw [starWeight_sum] at h
  exact h

/-- Lower bound with clipped prefix stars and all choices of marked suffix pairs.
The common separating space may use different vectors for different pairs. -/
theorem denseZ_lower [Fintype I] [LinearOrder A] (v : I ↪ F)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (p : Fin m → I) (s : Fin n → I) (c : Fin m → RSChoice A)
    (sites : A → Finset (Fin m)) (inj : ∀ a, Set.InjOn p ↑(sites a))
    (small : ∀ a, (sites a).card ≤ d+1) (marked : ∀ i a, a ∈ rsSet (c i) → i ∈ sites a)
    (W : RSSpace F A (d+1)) (sep : rsSeparate W)
    (keep : ∀ i a b, a ∈ rsSet (c i) → b ∈ rsSet (c i) →
      W ≤ LinearMap.ker (rsRow (d+1) (v (p i)) a b))
    (S : Fin n → Finset A) (tailMarks : ∀ i a b, a ∈ S i → b ∈ S i →
      W ≤ LinearMap.ker (rsRow (d+1) (v (s i)) a b)) :
    (∏ i, starWeight g r (c i) / x ^ ((rsSet (c i)).card - 1)) *
      ((∏ i, (1 + z * (((S i).card * ((S i).card - 1) / 2 : Nat) : ℝ))) *
        x ^ ((Fintype.card A - 1) * (d+1))) ≤
      denseZ v (rsOrderedPairs (univ : Finset A)) d g r x z p s := by
  have inc := rs_marked_start v p c W keep
  refine le_trans ?_ (rs_partition_term v (rsOrderedPairs (univ : Finset A)) hx hz (starWeight g r)
    (starWeight_nonneg hg hr) (rsStart (d+1) v) p s c)
  rw [prod_div_distrib,prod_pow_eq_pow_sum,← rs_start_rank (d+1) v p c sites inj small marked,
    div_mul_eq_mul_div,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (pow_nonneg hx.le _))
    (prod_nonneg fun i _ => starWeight_nonneg hg hr _)
  refine (mul_le_mul_of_nonneg_right (rs_marked_score v s hz W S tailMarks)
    (pow_nonneg hx.le _)).trans (rs_run_lower _ hx.le le hz W sep _ _ inc ?_)
  intro q
  apply LinearMap.mem_ker.mpr
  funext e
  exact sub_self _

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false
set_option maxHeartbeats 550000

/-- A bound on the unconditional mean of a nonnegative test controls its
conditional mean log, with a penalty for the rarity of the conditioning set.
The test only needs to be strictly positive on that set. -/
theorem rs_conditional_log {Ω : Type} [Fintype Ω] (bad : Finset Ω)
    (ne : bad.Nonempty) (Z : Ω → ℝ) {M : ℝ}
    (nonneg : ∀ x, 0 ≤ Z x) (pos : ∀ x ∈ bad, 0 < Z x)
    (cap : (∑ x, Z x) ≤ (Fintype.card Ω : ℝ) * M) :
    (∑ x ∈ bad, Real.log (Z x)) / bad.card ≤
      Real.log M + Real.log ((Fintype.card Ω : ℝ) / bad.card) := by
  have card : 0 < (bad.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have full : 0 < (Fintype.card Ω : ℝ) :=
    card.trans_le (Nat.cast_le.mpr (card_le_univ bad))
  have sub : (∑ x ∈ bad, Z x) ≤ (Fintype.card Ω : ℝ) * M :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun x _ _ => nonneg x)).trans cap
  have sp : 0 < ∑ x ∈ bad, Z x := sum_pos pos ne
  have hm : 0 < M := pos_of_mul_pos_right (sp.trans_le sub) full.le
  let t := M * ((Fintype.card Ω : ℝ) / bad.card)
  have ht : 0 < t := mul_pos hm (div_pos full card)
  have he : (Fintype.card Ω : ℝ) * M = (bad.card : ℝ) * t := by
    unfold t
    rw [mul_left_comm (bad.card : ℝ) M, mul_div_cancel₀ _ card.ne', mul_comm]
  have norm : (∑ x ∈ bad, (Z x / t - 1)) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one, sub_nonpos,
      div_le_iff₀ ht, ← he]
    exact sub
  have point (x : Ω) (hx : x ∈ bad) : Real.log (Z x) - Real.log t ≤ Z x / t - 1 := by
    rw [← Real.log_div (pos x hx).ne' ht.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (pos x hx) ht)
  have bound := (sum_le_sum point).trans norm
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_nonpos, mul_comm (bad.card : ℝ),
    ← div_le_iff₀ card] at bound
  unfold t at bound
  rw [Real.log_mul hm.ne' (div_pos full card).ne'] at bound
  exact bound

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J Ω : Type} [Field F] [Fintype A] [Nonempty A]
variable [Fintype I] [Nonempty I] [Fintype Ω] {m n : Nat} {g r x z : ℝ}

/-- The fixed-position estimate used for one term of the adaptive sum.
The ordering may be different in every term, provided each is a bijection. -/
theorem dense_fixed_sum (split : Ω ≃ (Fin m → I) × (Fin n → I))
    (v : I ↪ F) (pairs : Finset (A × A)) (distinct : ∀ e ∈ pairs, e.1 ≠ e.2)
    (d : Nat) (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z) :
    (∑ u, denseZ v pairs d g r x z (split u).1 (split u).2) ≤
      (Fintype.card Ω : ℝ) * (starMass (Fintype.card A) g r ^ m *
        (1 + pairs.card * z * (x + (d : ℝ)/Fintype.card I))^n) := by
  let Z := fun t : (Fin m → I) × (Fin n → I) => denseZ v pairs d g r x z t.1 t.2
  have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have fact : rsFactor (Fintype.card I) d pairs.card x z / Fintype.card I =
      1 + pairs.card * z * (x + (d : ℝ)/Fintype.card I) := by
    unfold rsFactor
    field_simp
    ring
  change (∑ u, (Z ∘ split) u) ≤ _
  rw [show (∑ u, (Z ∘ split) u) = ∑ t, Z t from Equiv.sum_comp split Z,
      Fintype.sum_prod_type,Fintype.card_congr split,Fintype.card_prod,Nat.cast_mul,mul_assoc,
      ← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm,← fact,div_pow,← mul_div_assoc]
  exact (div_le_iff₀ (pow_pos pos n)).mp (div_le_div_of_nonneg_right
    (denseZ_sum v pairs distinct d hg hr hx le hz p n) (pow_nonneg pos.le _))

variable [Fintype J]

/-- For every possible star set, expose that set first. The actual set
can depend on every oracle value and on the chosen marked witness. -/
theorem dense_log_test
    (split : ∀ S : Finset J, Ω ≃ (Fin S.card → I) × (Fin (univ \ S).card → I))
    (choose : Ω → Finset J)
    (v : I ↪ F) (pairs : Finset (A × A)) (distinct : ∀ e ∈ pairs, e.1 ≠ e.2)
    (d : Nat) (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (bad : Finset Ω) (ne : bad.Nonempty) (score : Ω → ℝ)
    (positive : ∀ u ∈ bad, 0 < score u)
    (lower : ∀ u ∈ bad, score u ≤ denseZ v pairs d g r x z
      (split (choose u) u).1 (split (choose u) u).2) :
    (∑ u ∈ bad, Real.log (score u)) / bad.card ≤
      Real.log ((starMass (Fintype.card A) g r +
        (1 + pairs.card * z * (x + (d : ℝ)/Fintype.card I)))^Fintype.card J) +
      Real.log ((Fintype.card Ω : ℝ) / bad.card) := by
  let Z := fun (S : Finset J) (u : Ω) => denseZ v pairs d g r x z (split S u).1 (split S u).2
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun u hu =>
    Real.log_le_log (positive u hu) (lower u hu)) (Nat.cast_nonneg _))
    (rs_conditional_log bad ne (fun u => Z (choose u) u)
      (fun u => denseZ_nonneg v pairs d hg hr hx hz _ _)
      (fun u hu => (positive u hu).trans_le (lower u hu)) ?_)
  have h := adaptive_history (univ : Finset J) (univ : Finset Ω) Z choose
    (fun u _ => subset_univ _) (fun _ _ _ _ => denseZ_nonneg v pairs d hg hr hx hz _ _)
    (Fintype.card Ω) (starMass (Fintype.card A) g r)
    (1 + pairs.card * z * (x + (d : ℝ)/Fintype.card I))
    (fun S _ => dense_fixed_sum (split S) v pairs distinct d hg hr hx le hz)
  rw [card_univ] at h
  exact h

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F] [Fintype A] [Nonempty A] [LinearOrder A]
variable [Fintype J] {d : Nat} {g r x z : ℝ}

private def starLeft (D : Finset J) : Fin D.card ≃ {j : J // j ∈ D} :=
  (Finset.equivFinOfCardEq (s := D) rfl).symm

private def starRight (D : Finset J) : Fin (univ \ D).card ≃ {j : J // j ∉ D} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun j => j ∈ D),
        card_sdiff_of_subset (subset_univ D),card_univ]
    simp)

def starOrder (D : Finset J) : Fin D.card ⊕ Fin (univ \ D).card ≃ J :=
  (Equiv.sumCongr (starLeft D) (starRight D)).trans (Equiv.sumCompl (fun j => j ∈ D))

def starSplit (I : Type) (D : Finset J) :
    (J → I) ≃ (Fin D.card → I) × (Fin (univ \ D).card → I) :=
  ((starOrder D).symm.arrowCongr (Equiv.refl I)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- D is the subset of positions at which we use an entire star. Every
other position, including a dense column that is better handled with a
pair, can contribute every pair of its marked labels. -/
def siteFactor (g r x z : ℝ) (D : Finset J) (M : J → Finset A) (j : J) : ℝ :=
  if j ∈ D then g * r ^ (M j).card / x ^ ((M j).card - 1)
  else 1 + z * (((M j).card * ((M j).card - 1) / 2 : Nat) : ℝ)

def markedFactor (g r x z : ℝ) (D : Finset J) (M : J → Finset A) (d : Nat) : ℝ :=
  (∏ j, siteFactor g r x z D M j) * x ^ ((Fintype.card A - 1) * (d+1))

theorem markedFactor_pos (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (hz : 0 ≤ z)
    (D : Finset J) (M : J → Finset A) (d : Nat) : 0 < markedFactor g r x z D M d := by
  refine mul_pos (prod_pos fun j _ => ?_) (pow_pos hx _)
  unfold siteFactor
  split <;> positivity

/-- All rank and injectivity conditions concern just the selected star
positions. The paired positions may include unmarked repeated points. -/
theorem markedFactor_lower [Fintype I] (v : I ↪ F)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (u : J → I) (D : Finset J) (M : J → Finset A)
    (wide : ∀ j ∈ D, 3 ≤ (M j).card)
    (inj : Set.InjOn u ↑D) (small : ∀ a, (D.filter fun j => a ∈ M j).card ≤ d+1)
    (W : RSSpace F A (d+1)) (sep : rsSeparate W)
    (keep : ∀ j a b, a ∈ M j → b ∈ M j →
      W ≤ LinearMap.ker (rsRow (d+1) (v (u j)) a b)) :
    markedFactor g r x z D M d ≤ denseZ v (rsOrderedPairs (univ : Finset A)) d g r x z
      (starSplit I D u).1 (starSplit I D u).2 := by
  let L : Fin D.card → J := fun i => starOrder D (.inl i)
  let R : Fin (univ \ D).card → J := fun i => starOrder D (.inr i)
  have left (i) : L i ∈ D := (starLeft D i).property
  have right (i) : R i ∉ D := (starRight D i).property
  have li : Function.Injective L := fun _ _ h => Sum.inl.inj ((starOrder D).injective h)
  let c : Fin D.card → RSChoice A := fun i =>
    some ⟨M (L i),mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      le_trans (by decide : 2 ≤ 3) (wide _ (left i))⟩⟩
  let sites := fun a => univ.filter fun i => a ∈ M (L i)
  have si (a) : (sites a).card ≤ d+1 := by
    refine le_trans (card_le_card_of_injOn L ?_ li.injOn) (small a)
    exact fun i hi => mem_filter.mpr ⟨left i,(mem_filter.mp hi).2⟩
  have pi (a) : Set.InjOn (u ∘ L) ↑(sites a) :=
    fun i _ j _ h => li (inj (left i) (left j) h)
  have marked (i) (a) (ha : a ∈ rsSet (c i)) : i ∈ sites a :=
    mem_filter.mpr ⟨mem_univ _,ha⟩
  have bound := denseZ_lower v hg hr hx le hz (u ∘ L) (u ∘ R) c sites pi si marked W sep
    (fun i a b ha hb => keep (L i) a b ha hb) (M ∘ R)
    (fun i a b ha hb => keep (R i) a b ha hb)
  refine le_trans (le_of_eq ?_) bound
  unfold markedFactor
  rw [← Equiv.prod_comp (starOrder D) (siteFactor g r x z D M), Fintype.prod_sum_type, mul_assoc]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_)
    (congrArg (· * x ^ ((Fintype.card A - 1) * (d+1))) (prod_congr rfl ?_))
  · intro i _
    change siteFactor g r x z D M (L i) =
      (if 3 ≤ (M (L i)).card then g * r ^ (M (L i)).card else 0) / x ^ ((M (L i)).card - 1)
    simp only [siteFactor,if_pos (left i),if_pos (wide _ (left i))]
  · intro i _
    exact if_neg (right i)

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F] [Fintype A] [Nonempty A] [LinearOrder A]
variable [Fintype J] [Fintype I] [Nonempty I]
variable {d : Nat} {g r x z : ℝ}

/-- The original number of columns and the original uniform draw space
are used even when the witness sublist, star positions and their number
vary across bad domains. This is the log-test inequality before charging
the loss for clipping and sampling distinct labels. -/
theorem marked_conditional_log (v : I ↪ F)
    (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (bad : Finset (J → I)) (ne : bad.Nonempty)
    (D : (J → I) → Finset J) (M : (J → I) → J → Finset A)
    (wide : ∀ u ∈ bad, ∀ j ∈ D u, 3 ≤ (M u j).card)
    (inj : ∀ u ∈ bad, Set.InjOn u ↑(D u))
    (small : ∀ u ∈ bad, ∀ a, ((D u).filter fun j => a ∈ M u j).card ≤ d+1)
    (shared : ∀ u ∈ bad, ∃ W : RSSpace F A (d+1), rsSeparate W ∧
        ∀ j a b, a ∈ M u j → b ∈ M u j →
          W ≤ LinearMap.ker (rsRow (d+1) (v (u j)) a b)) :
    (∑ u ∈ bad, Real.log (markedFactor g r x z (D u) (M u) d)) / bad.card ≤
      Real.log ((starMass (Fintype.card A) g r +
        (1 + ((Fintype.card A).choose 2 : ℝ) * z *
          (x + (d : ℝ)/Fintype.card I)))^Fintype.card J) +
      Real.log ((Fintype.card (J → I) : ℝ) / bad.card) := by
  have lower (u) (hu : u ∈ bad) :
      markedFactor g r x z (D u) (M u) d ≤
        denseZ v (rsOrderedPairs (univ : Finset A)) d g r x z
          (starSplit I (D u) u).1 (starSplit I (D u) u).2 := by
    obtain ⟨W,sep,keep⟩ := shared u hu
    exact markedFactor_lower v hg.le hr.le hx le hz u (D u) (M u)
      (wide u hu) (inj u hu) (small u hu) W sep keep
  have h := dense_log_test (starSplit I) D v (rsOrderedPairs (univ : Finset A))
    (fun _ he => (mem_rsOrderedPairs.mp he).2.2.ne) d hg.le hr.le hx le hz bad ne
    (fun u => markedFactor g r x z (D u) (M u) d)
    (fun u _ => markedFactor_pos hg hr hx hz _ _ _) lower
  simpa only [rsOrderedPairs_card,card_univ,Nat.choose_two_right] using h

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {A J : Type} [Fintype J] {g r x z a b v : ℝ}

/-- The degree-independent part of the score. The constants a, b and v
may be rounded down. They are expressed in natural-log units. -/
def useStar (a b v : ℝ) (P : Finset J) (j : J) (c : Nat) : Prop :=
  j ∈ P ∧ 3 ≤ c ∧ v ≤ (c : ℝ)*a+b

def roundedScore (a b v : ℝ) (P : Finset J) (j : J) (c : Nat) : ℝ :=
  if useStar a b v P j c then (c : ℝ)*a+b else if 2 ≤ c then v else 0

def selected (a b v : ℝ) (P : Finset J) (M : J → Finset A) : Finset J :=
  univ.filter fun j => useStar a b v P j (M j).card

theorem selected_spec (a b v : ℝ) (P : Finset J) (M : J → Finset A) {j : J}
    (h : j ∈ selected a b v P M) : j ∈ P ∧ 3 ≤ (M j).card :=
  ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩

theorem roundedScore_site (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z))
    (P : Finset J) (M : J → Finset A) (j : J) :
    roundedScore a b v P j (M j).card ≤
    Real.log (siteFactor g r x z (selected a b v P M) M j) := by
  simp only [roundedScore,siteFactor,selected,mem_filter,mem_univ,true_and]
  by_cases h : useStar a b v P j (M j).card
  · rw [if_pos h,if_pos h]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb) ?_
    have h1 : 1 ≤ (M j).card := le_trans (by decide : 1 ≤ 3) h.2.1
    rw [Real.log_div hr.ne' hx.ne',Real.log_mul hg.ne' hx.ne',
        Real.log_div (mul_pos hg (pow_pos hr _)).ne' (pow_pos hx _).ne',
        Real.log_mul hg.ne' (pow_pos hr _).ne',Real.log_pow,Real.log_pow,
        Nat.cast_sub h1,Nat.cast_one]
    exact le_of_eq (by ring)
  · rw [if_neg h,if_neg h]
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
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z))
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
  exact add_le_add (sum_le_sum fun j _ => roundedScore_site hg hr hx hz ha hb hv P M j) le_rfl

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {B : Type} [Fintype B] {t : Nat}

def collisions (f : Fin t → B) : Finset (Fin t × Fin t) :=
  (rsOrderedPairs univ).filter fun ij => f ij.1 = f ij.2

def repeats (f : Fin t → B) : Finset (Fin t) :=
  (collisions f).image Prod.snd

theorem first_inj (f : Fin t → B) : Set.InjOn f ↑(repeats f)ᶜ := by
  intro i hi j hj eq
  have contra (a b : Fin t) (h : a < b) (same : f a = f b) : b ∈ repeats f :=
    mem_image.mpr ⟨(a,b),mem_filter.mpr
      ⟨mem_rsOrderedPairs.mpr ⟨mem_univ _,mem_univ _,h⟩,same⟩,rfl⟩
  rcases lt_trichotomy i j with h | h | h
  · exact ((mem_compl.mp hj) (contra i j h eq)).elim
  · exact h
  · exact ((mem_compl.mp hi) (contra j i h eq.symm)).elim

/-- Fill repeated slots with unused labels. On every first occurrence
we retain the raw draw. We make no claim that the resulting injection
is uniformly distributed. -/
theorem fill_repeats (capacity : t ≤ Fintype.card B) (f : Fin t → B) :
    ∃ e : Fin t ↪ B, ∀ i ∉ repeats f, e i = f i := by
  let R := repeats f
  let used := Rᶜ.image f
  have room : Fintype.card ↥R ≤ Fintype.card ↥(usedᶜ) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_compl]
    have h : used.card ≤ t - R.card := by
      simpa only [card_compl,Fintype.card_fin] using
        (card_image_le (s := Rᶜ) (f := f))
    have hr : R.card ≤ t := (card_le_univ R).trans_eq (Fintype.card_fin _)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le room
  let y (i : Fin t) := if h : i ∈ R then (g ⟨i,h⟩).val else f i
  have miss (i : Fin t) (h : i ∈ R) : (g ⟨i,h⟩).val ∉ used := mem_compl.mp (g ⟨i,h⟩).property
  have hit (i : Fin t) (h : i ∉ R) : f i ∈ used := mem_image_of_mem f (mem_compl.mpr h)
  have inj : Function.Injective y := by
    intro i j eq
    unfold y at eq
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · rw [dif_pos hi,dif_pos hj] at eq
      exact congrArg Subtype.val (g.injective (Subtype.ext eq))
    · rw [dif_pos hi,dif_neg hj] at eq
      exact (miss i hi (eq.symm ▸ hit j hj)).elim
    · rw [dif_neg hi,dif_pos hj] at eq
      exact (miss j hj (eq ▸ hit i hi)).elim
    · rw [dif_neg hi,dif_neg hj] at eq
      exact first_inj f (mem_compl.mpr hi) (mem_compl.mpr hj) eq
  exact ⟨⟨y,inj⟩,fun i hi => dif_neg hi⟩

/-- Exchange one draw with an independent fresh symbol. This gives
the one-slot marginal and the two-slot collision count without
conditioning on any event defined by the other draws. -/
def swapSlot (i : Fin t) : ((Fin t → B) × B) ≃ ((Fin t → B) × B) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv := by rintro ⟨f,b⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨f,b⟩; simp [Function.update_idem]

theorem slot_sum (i : Fin t) (s : B → ℝ) :
    (∑ f : Fin t → B, s (f i)) * Fintype.card B =
      (Fintype.card (Fin t → B) : ℝ) * ∑ b, s b := by
  have h := Equiv.sum_comp (swapSlot (B := B) i)
    (fun p : (Fin t → B) × B => s (p.1 i))
  simp only [Fintype.sum_prod_type,swapSlot,Equiv.coe_fn_mk,Function.update_self,
    sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_comm,mul_sum]
  exact h.symm

theorem collision_sum (i j : Fin t) (ne : i ≠ j) :
    (∑ f : Fin t → B, if f i = f j then (1:ℝ) else 0) * Fintype.card B =
      (Fintype.card (Fin t → B) : ℝ) := by
  have h := Equiv.sum_comp (swapSlot (B := B) i)
    (fun p : (Fin t → B) × B => if p.1 i = p.1 j then (1:ℝ) else 0)
  simp only [Fintype.sum_prod_type,swapSlot,Equiv.coe_fn_mk,Function.update_self,
    Function.update_of_ne ne.symm] at h
  rw [mul_comm,mul_sum]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine sum_congr rfl fun f _ => ?_
    by_cases he : f i = f j <;> simp [he]
  · have one (f : Fin t → B) : (∑ b : B, if b = f j then (1:ℝ) else 0) = 1 := by
      rw [sum_ite_eq',if_pos (mem_univ _)]
    refine Eq.trans (sum_congr rfl fun f _ => one f) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem repeats_sum (B : Type) [Fintype B] (t : Nat) :
    (∑ f : Fin t → B, ((repeats f).card : ℝ)) * Fintype.card B ≤
      (Fintype.card (Fin t → B) : ℝ) * t.choose 2 := by
  have card : (rsOrderedPairs (univ : Finset (Fin t))).card = t.choose 2 := by
    rw [rsOrderedPairs_card,card_univ,Fintype.card_fin,Nat.choose_two_right]
  refine le_trans (mul_le_mul_of_nonneg_right
    (sum_le_sum (s := univ) (fun f _ => (Nat.cast_le.mpr
      (show (repeats f).card ≤ (collisions f).card from card_image_le) :
      ((repeats f).card : ℝ) ≤ (collisions f).card))) (Nat.cast_nonneg _)) ?_
  have counts (f : Fin t → B) : ((collisions f).card : ℝ) =
      ∑ ij ∈ rsOrderedPairs univ, if f ij.1 = f ij.2 then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [counts]
  rw [sum_comm,sum_mul,← card,mul_comm (Fintype.card (Fin t → B) : ℝ),← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun ij hij =>
    collision_sum (B := B) ij.1 ij.2 (mem_rsOrderedPairs.mp hij).2.2.ne)

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

variable {α β : Type*} [Fintype β] [DecidableEq β]

/-- Count the same marked incidences by coordinate and by label. -/
theorem sum_marked_columns (S : Finset α) (marks : α → Finset β) :
    (∑ i : β, (S.filter fun t => i ∈ marks t).card) =
      ∑ t ∈ S, (marks t).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter]
  congr 1
  ext i
  simp

variable [Fintype α]

def markCount (marks : α → Finset β) (i : β) : Nat :=
  (univ.filter fun t => i ∈ marks t).card

theorem markCount_le (marks : α → Finset β) (i : β) :
    markCount marks i ≤ Fintype.card α := card_le_univ _

/-- The second factorial moment counts ordered pairs of distinct labels
that mark the same coordinate, even when some columns have no marks. -/
theorem mark_pairs (marks : α → Finset β) :
    (∑ i : β, markCount marks i * (markCount marks i - 1)) =
      ∑ p ∈ (univ : Finset α).offDiag, (marks p.1 ∩ marks p.2).card := by
  rw [← sum_marked_columns (univ : Finset α).offDiag
    (fun p => marks p.1 ∩ marks p.2)]
  refine sum_congr rfl fun i _ => ?_
  have eq : ((univ : Finset α).offDiag.filter fun p => i ∈ marks p.1 ∩ marks p.2) =
      (univ.filter fun t => i ∈ marks t).offDiag := by
    ext p
    simp only [mem_filter,mem_offDiag,mem_univ,true_and,mem_inter]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  rw [eq,offDiag_card,markCount,Nat.mul_sub,mul_one]

theorem histogram_bounds (marks : α → Finset β) {a d : Nat}
    (uniform : ∀ t, (marks t).card = a)
    (overlap : ∀ t u, t ≠ u → (marks t ∩ marks u).card ≤ d) :
    (∑ i : β, markCount marks i) = Fintype.card α * a ∧
    (∑ i : β, markCount marks i * (markCount marks i - 1)) ≤
      Fintype.card α * (Fintype.card α - 1) * d := by
  constructor
  · unfold markCount
    rw [sum_marked_columns]
    simp only [uniform,sum_const,card_univ,smul_eq_mul]
  · rw [mark_pairs]
    calc
      _ ≤ ∑ _p ∈ (univ : Finset α).offDiag, d :=
        sum_le_sum fun p hp => overlap p.1 p.2 (mem_offDiag.mp hp).2.2
      _ = _ := by rw [sum_const,smul_eq_mul,offDiag_card,card_univ,Nat.mul_sub,mul_one]

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {B J : Type} [Fintype B] [Fintype J] {t a : Nat} {K ε : ℝ}

/-- Clip every label first, then erase the marks of duplicate slots.
An arbitrary unused label will be assigned to each erased slot. -/
def dedupMarks (clip : B → Finset J) (f : Fin t → B) (i : Fin t) : Finset J :=
  if i ∈ repeats f then ∅ else clip (f i)

def lostMarks (raw clip : B → Finset J) (b : B) : ℝ :=
  ((raw b).card : ℝ) - (clip b).card

theorem marked_sum_eq (marks : Fin t → Finset J) :
    (∑ j, (markCount marks j : ℝ)) = ∑ i, ((marks i).card : ℝ) := by
  exact_mod_cast sum_marked_columns univ marks

theorem dedup_loss (raw clip : B → Finset J) (sub : ∀ b, clip b ⊆ raw b)
    (size : ∀ b, (raw b).card ≤ a) (f : Fin t → B)
    (score : J → Nat → ℝ) (cost : 0 ≤ K)
    (lip : ∀ j l h, l ≤ h → score j h ≤ score j l + K * ((h : ℝ)-l)) :
    (∑ j, score j (markCount (raw ∘ f) j)) ≤
      (∑ j, score j (markCount (dedupMarks clip f) j)) +
      K * ((∑ i, lostMarks raw clip (f i)) + (repeats f).card * (a : ℝ)) := by
  have point (j : J) : markCount (dedupMarks clip f) j ≤ markCount (raw ∘ f) j := by
    refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩
    have mem := (mem_filter.mp hi).2
    unfold dedupMarks at mem
    split at mem
    · exact (notMem_empty _ mem).elim
    · exact sub _ mem
  have total : (∑ j, ((markCount (raw ∘ f) j : ℝ) - markCount (dedupMarks clip f) j)) ≤
      (∑ i, lostMarks raw clip (f i)) + (repeats f).card * (a : ℝ) := by
    rw [sum_sub_distrib,marked_sum_eq,marked_sum_eq,← sum_sub_distrib]
    have count : (repeats f).card * (a : ℝ) =
        ∑ i, if i ∈ repeats f then (a : ℝ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [count,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h : ((clip (f i)).card : ℝ) ≤ a :=
      Nat.cast_le.mpr ((card_le_card (sub _)).trans (size _))
    simp only [Function.comp_apply,lostMarks,dedupMarks]
    split
    · simp only [card_empty,Nat.cast_zero]; linarith
    · linarith
  refine (sum_le_sum (s := univ) (fun j _ => lip j _ _ (point j))).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left total cost)

variable [Nonempty B]

theorem average_lost (raw clip : B → Finset J)
    (mass : (∑ b, lostMarks raw clip b) ≤ Fintype.card B * ε)
    (t a : Nat) :
    (∑ f : Fin t → B, ((∑ i, lostMarks raw clip (f i)) + (repeats f).card * (a : ℝ))) ≤
      Fintype.card (Fin t → B) * ((t : ℝ)*ε + (a : ℝ)*t.choose 2 / Fintype.card B) := by
  have pos : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sum_add_distrib,mul_add]
  refine add_le_add ?_ ?_
  · rw [sum_comm]
    have h (i : Fin t) : (∑ f : Fin t → B, lostMarks raw clip (f i)) ≤
        (Fintype.card (Fin t → B) : ℝ) * ε := by
      apply le_of_mul_le_mul_right _ pos
      rw [slot_sum i (lostMarks raw clip),mul_assoc,mul_comm ε]
      exact mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)
    refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  · rw [← sum_mul,← mul_div_assoc,le_div_iff₀ pos]
    have h := mul_le_mul_of_nonneg_right (repeats_sum B t) (Nat.cast_nonneg a : (0:ℝ) ≤ a)
    linarith only [h]

/-- A pointwise transfer. For every bad word, some distinct test sublist
achieves the iid mean up to the sum of clipping and collision charges.
There is no need for a common sublist or label-count across bad words. -/
theorem iid_transfer (capacity : t ≤ Fintype.card B)
    (raw clip : B → Finset J) (sub : ∀ b, clip b ⊆ raw b)
    (size : ∀ b, (raw b).card ≤ a)
    (mass : (∑ b, lostMarks raw clip b) ≤ Fintype.card B * ε)
    (score : J → Nat → ℝ) (cost : 0 ≤ K)
    (lip : ∀ j l h, l ≤ h → score j h ≤ score j l + K * ((h : ℝ)-l)) :
    ∃ (e : Fin t ↪ B) (kept : Fin t → Finset J), (∀ i, kept i ⊆ clip (e i)) ∧
      (∑ f : Fin t → B, ∑ j, score j (markCount (raw ∘ f) j)) /
        (Fintype.card (Fin t → B) : ℝ) ≤
      (∑ j, score j (markCount kept j)) +
        K * ((t : ℝ)*ε + (a : ℝ)*t.choose 2 / Fintype.card B) := by
  let val (f : Fin t → B) := ∑ j, score j (markCount (dedupMarks clip f) j)
  obtain ⟨f,_,best⟩ := exists_max_image univ val univ_nonempty
  obtain ⟨e,he⟩ := fill_repeats capacity f
  refine ⟨e,dedupMarks clip f,?_,?_⟩
  · intro i
    unfold dedupMarks
    split
    · exact empty_subset _
    · next hi => rw [he i hi]
  · have pos : 0 < (Fintype.card (Fin t → B) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ pos,mul_comm _ (Fintype.card (Fin t → B) : ℝ),mul_add]
    refine (sum_le_sum (s := univ) (fun y _ => dedup_loss raw clip sub size y score cost lip)).trans ?_
    rw [sum_add_distrib,← mul_sum]
    refine add_le_add ?_ ?_
    · simpa only [sum_const,card_univ,nsmul_eq_mul,val] using
        (sum_le_sum (s := univ) (fun y hy => best y hy))
    · rw [mul_left_comm (Fintype.card (Fin t → B) : ℝ) K]
      exact mul_le_mul_of_nonneg_left (average_lost raw clip mass t a) cost

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {J : Type} {a b v K : ℝ}

/-- The first pair, the first star and subsequent star increments are the
only possible sources of positive one-mark gain. -/
theorem roundedScore_step (ha : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v)
    (hs : 3*a+b-v ≤ K) (P : Finset J) (j : J) (n : Nat) :
    roundedScore a b v P j (n+1) ≤ roundedScore a b v P j n + K := by
  have hk := h0.trans hp
  by_cases small : n < 3
  · interval_cases n <;> norm_num [roundedScore,useStar] <;> (try split_ifs) <;> linarith
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have h2' : 2 ≤ n+1 := by omega
  have h3' : 3 ≤ n+1 := by omega
  simp only [roundedScore,useStar,h2,h3,h2',h3',true_and,ite_true,Nat.cast_add,Nat.cast_one]
  by_cases hj : j ∈ P
  · simp only [hj,true_and]
    split_ifs <;> linarith
  · simp only [hj,false_and,ite_false]
    linarith

theorem roundedScore_lip (ha : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v)
    (hs : 3*a+b-v ≤ K) (P : Finset J) (j : J) (l h : Nat) (le : l ≤ h) :
    roundedScore a b v P j h ≤ roundedScore a b v P j l + K*((h : ℝ)-l) := by
  induction h, le using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    refine (roundedScore_step ha hp h0 hs P j n).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

variable {F B I J : Type} [Field F] [Fintype B] [Nonempty B] [Fintype I] [Fintype J]
variable {t d m : Nat} [NeZero t] {g r x z a b v K ε : ℝ}

/-- The iid test score on the raw marks, before clipping and removing repeats. -/
def iidScore (t : Nat) (raw : B → Finset J) (score : J → Nat → ℝ) : ℝ :=
  (∑ f : Fin t → B, ∑ j, score j (markCount (raw ∘ f) j)) /
    (Fintype.card (Fin t → B) : ℝ)

/-- The selected set of star positions may depend on the entire outcome,
including the optimally chosen sublist. The partition uses neither the
marks nor the sublist. -/
theorem iid_point (embed : I ↪ F) (u : J → I)
    (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z))
    (hK : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v) (hs : 3*a+b-v ≤ K)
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
    (roundedScore a b v P) (h0.trans hp) (roundedScore_lip hK hp h0 hs P)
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
  have score := roundedScore_product hg hr hx hz ha hb hv P M d
  rw [Fintype.card_fin] at score
  change iidScore t raw (roundedScore a b v P) ≤
    (∑ j, roundedScore a b v P j (M j).card) + _ at bound
  unfold D
  linarith only [score,bound]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {B J : Type} [Fintype B] [Fintype J] {t : Nat}

def drawSet (D : Finset B) (f : Fin t → B) : Finset (Fin t) :=
  univ.filter fun i => f i ∈ D

theorem drawSet_fiber (D : Finset B) (S : Finset (Fin t)) :
    (univ.filter fun f : Fin t → B => drawSet D f = S).card =
      D.card^S.card * (Fintype.card B - D.card)^(t-S.card) := by
  let choices (i : Fin t) := if i ∈ S then D else Dᶜ
  have eq : (univ.filter fun f : Fin t → B => drawSet D f = S) =
      Fintype.piFinset (δ := fun _ : Fin t => B) choices := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,Finset.ext_iff]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h,drawSet,choices]
  have no : (univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [eq,Fintype.card_piFinset]
  simp only [choices,apply_ite Finset.card,card_compl]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,no,prod_const,prod_const,card_compl,
    Fintype.card_fin]

def binMean (t : Nat) (p : ℝ) (s : Nat → ℝ) : ℝ :=
  ∑ c ∈ range (t+1), (t.choose c : ℝ) * (p^c * (1-p)^(t-c) * s c)

theorem drawSet_mean [Nonempty B] (t : Nat) (D : Finset B) (s : Nat → ℝ) :
    (∑ f : Fin t → B, s (drawSet D f).card) / (Fintype.card (Fin t → B) : ℝ) =
      binMean t ((D.card : ℝ)/Fintype.card B) s := by
  have maps (f : Fin t → B) (_ : f ∈ (univ : Finset (Fin t → B))) :
      drawSet D f ∈ (univ : Finset (Fin t)).powerset :=
    mem_powerset.mpr (subset_univ _)
  have grouped := sum_fiberwise_of_maps_to' maps (fun S => s S.card)
  let term (c : Nat) := (D.card : ℝ)^c * ((Fintype.card B : ℝ) - D.card)^(t-c) * s c
  have counts : (∑ f : Fin t → B, s (drawSet D f).card) =
      ∑ S ∈ (univ : Finset (Fin t)).powerset, term S.card := by
    refine grouped.symm.trans (sum_congr rfl ?_)
    intro S _
    rw [sum_const,nsmul_eq_mul,drawSet_fiber,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_sub (card_le_univ D)]
  rw [counts,sum_powerset_apply_card,card_univ,Fintype.card_fin,sum_div,binMean,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have pos : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  refine sum_congr rfl fun c hc => ?_
  have h : c ≤ t := Nat.le_of_lt_succ (mem_range.mp hc)
  have decomp : (Fintype.card B : ℝ)^t =
      (Fintype.card B : ℝ)^c * (Fintype.card B : ℝ)^(t-c) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  rw [nsmul_eq_mul,show 1 - (D.card : ℝ)/Fintype.card B =
      ((Fintype.card B : ℝ)-D.card)/Fintype.card B by field_simp,
    div_pow,div_pow,decomp]
  unfold term
  ring

/-- Each column individually has a binomial occupancy law. Linearity
of the iid score needs no independence between different columns. -/
theorem iidScore_eq [Nonempty B] (t : Nat) (raw : B → Finset J) (score : J → Nat → ℝ) :
    iidScore t raw score = ∑ j, binMean t ((markCount raw j : ℝ)/Fintype.card B) (score j) := by
  rw [iidScore,sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  let D := univ.filter fun i => j ∈ raw i
  have eq (f : Fin t → B) : markCount (raw ∘ f) j = (drawSet D f).card := by
    simp [markCount,drawSet,D]
  simp_rw [eq]
  exact drawSet_mean t D (score j)

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {B J : Type} [Fintype B] {ε : ℝ}

/-- Erase the exact prefix excess of each label, retaining all other marks. -/
theorem clip_marks (raw : B → Finset J) (P : Finset J) (k : Nat)
    (loss : (∑ i, max (((raw i ∩ P).card : ℝ) - k) 0) ≤ ε * Fintype.card B) :
    ∃ clip : B → Finset J, (∀ i, clip i ⊆ raw i) ∧ (∀ i, (clip i ∩ P).card ≤ k) ∧
      (∑ i, lostMarks raw clip i) ≤ Fintype.card B * ε := by
  choose drop sub card using fun i => exists_subset_card_eq
    (Nat.sub_le (raw i ∩ P).card k)
  have inc (i) : drop i ⊆ raw i := (sub i).trans inter_subset_left
  refine ⟨fun i => raw i \ drop i,fun _ => sdiff_subset,?_,?_⟩
  · intro i
    have eq : (raw i \ drop i) ∩ P = (raw i ∩ P) \ drop i := by
      ext j
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [eq,card_sdiff_of_subset (sub i),card i]
    omega
  · rw [mul_comm]
    refine le_trans (sum_le_sum (s := univ) ?_) loss
    intro i _
    simp only [lostMarks,card_sdiff_of_subset (inc i),Nat.cast_sub (card_le_card (inc i))]
    rw [sub_sub_cancel,card i]
    by_cases h : k ≤ (raw i ∩ P).card
    · rw [Nat.cast_sub h]
      exact le_max_left _ _
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      exact le_max_right _ _

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
variable {t d m N : Nat} [NeZero t] {g r x z a b v K ε : ℝ}

/-- The conditions on each selected sublist in one band. Its size, sites
and marks are all allowed to be functions of the sampled domain. -/
def BandMarks (embed : I ↪ F) (u : J → I) (P : Finset J) (p : J → ℝ)
    (t d m N : Nat) (ε : ℝ) : Prop :=
  ∃ (n : Nat) (support : Finset J) (raw : Fin n → Finset J),
    N ≤ n ∧ Set.InjOn u ↑support ∧ (∀ i, raw i ⊆ support) ∧
    (∀ i, (raw i).card ≤ m) ∧
    (∀ j, p j = (markCount raw j : ℝ) / n) ∧
    (∑ i, max (((raw i ∩ P).card : ℝ) - (d+1 : Nat)) 0) ≤ ε * n ∧
    ∀ e : Fin t ↪ Fin n, ∃ W : RSSpace F (Fin t) (d+1), rsSeparate W ∧
        ∀ j i k, j ∈ raw (e i) → j ∈ raw (e k) →
          W ≤ LinearMap.ker (rsRow (d+1) (embed (u j)) i k)

def bandCost (n q t d m N : Nat) (g r x z K ε : ℝ) : ℝ :=
  Real.log ((starMass t g r + (1 + (t.choose 2 : ℝ) * z *
    (x + (d : ℝ)/q)))^n) - (((t-1)*(d+1) : Nat) : ℝ)*Real.log x +
    K * ((t : ℝ)*ε + (m : ℝ)*t.choose 2 / N)

/-- This is the per-test premise for the dual bound. The same normalized
marks p can be used for tests with different t and different log weights. -/
theorem iid_conditional (embed : I ↪ F)
    (hg : 0 < g) (hr : 0 < r) (hx : 0 < x) (le : x ≤ 1) (hz : 0 ≤ z)
    (ha : a ≤ Real.log (r/x)) (hb : b ≤ Real.log (g*x)) (hv : v ≤ Real.log (1+z))
    (hK : a ≤ K) (hp : v ≤ K) (h0 : 0 ≤ v) (hs : 3*a+b-v ≤ K)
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
    letI : NeZero n := ⟨(pos.trans_le hn).ne'⟩
    obtain ⟨clip,sub,small,mass⟩ := clip_marks (ε := ε) raw (P u) (d+1)
      (by simpa only [Fintype.card_fin] using loss)
    have cap : t ≤ Fintype.card (Fin n) := by simpa using capacity.trans hn
    obtain ⟨D,bound⟩ := iid_point embed u hg hr hx le hz ha hb hv hK hp h0 hs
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
    Nat.choose_two_right,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have pb : (0 : ℝ) < bad.card := by exact_mod_cast card_pos.mpr ne
  rw [sub_div,add_div,mul_div_cancel_left₀ _ pb.ne',mul_div_cancel_left₀ _ pb.ne'] at h
  unfold bandCost
  unfold score rank fee at h
  simp only [Nat.choose_two_right] at h ⊢
  linarith only [h]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {F I J B : Type} [Field F] {t d m N : Nat} {ε : ℝ}

def sublistFreq (S : Finset B) (marks : B → Finset J) (j : J) : ℝ :=
  (∑ i ∈ S, if j ∈ marks i then (1:ℝ) else 0) / S.card

theorem BandMarks.of_sublist (embed : I ↪ F) (u : J → I) (P : Finset J)
    (support : Finset J) (inj : Set.InjOn u ↑support)
    (marks : B → Finset J) (valid : ∀ i, marks i ⊆ support)
    (size : ∀ i, (marks i).card ≤ m)
    (S : Finset B) (hn : N ≤ S.card)
    (loss : (∑ i ∈ S, max ((∑ j ∈ P, if j ∈ marks i then (1 : ℝ) else 0) -
      (d+1 : Nat)) 0) ≤ ε * S.card)
    (shared : ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (d+1), rsSeparate W ∧
        ∀ j i k, j ∈ marks (e i) → j ∈ marks (e k) →
          W ≤ LinearMap.ker (rsRow (d+1) (embed (u j)) i k)) :
    BandMarks embed u P (sublistFreq S marks) t d m N ε := by
  let e : Fin S.card ≃ ↥S := (Finset.equivFinOfCardEq rfl).symm
  let incl : Fin S.card ↪ B := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have reindex (h : B → ℝ) : (∑ i, h (incl i)) = ∑ i ∈ S, h i :=
    (Equiv.sum_comp e (fun i => h i.val)).trans (sum_attach S h)
  refine ⟨S.card,support,marks ∘ incl,hn,inj,fun _ => valid _,fun _ => size _,?_,?_,
    fun f => shared (f.trans incl)⟩
  · intro j
    unfold sublistFreq
    rw [← reindex (fun i => if j ∈ marks i then (1 : ℝ) else 0),← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    rfl
  · refine le_trans ?_ loss
    let h := fun i => max ((∑ j ∈ P, if j ∈ marks i then (1 : ℝ) else 0) -
      (d+1 : Nat)) 0
    rw [← reindex h]
    refine sum_le_sum fun i _ => ?_
    unfold h
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,inter_comm]
    exact le_rfl

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

/-- Among shortest witnesses maximize total mass. A one-coordinate
exchange gives the cutoff needed for the two dual intervals. -/
theorem sorted_prefix {I : Type*} (D : Finset I) (w : I → ℝ)
    (c : ℝ) (total : c ≤ ∑ j ∈ D, w j) :
    ∃ P ⊆ D, c ≤ ∑ j ∈ P, w j ∧
      (∀ Q ⊆ D, c ≤ ∑ j ∈ Q, w j → P.card ≤ Q.card) ∧
      ∀ i ∈ P, ∀ j ∈ D, j ∉ P → w j ≤ w i := by
  let R := D.powerset.filter fun Q => c ≤ ∑ j ∈ Q, w j
  have full : D ∈ R := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,total⟩
  obtain ⟨S,hS,minimal⟩ := exists_min_image R card ⟨D,full⟩
  let C := R.filter fun Q => Q.card = S.card
  obtain ⟨P,hP,best⟩ := exists_max_image C (fun Q => ∑ j ∈ Q, w j)
    ⟨S,mem_filter.mpr ⟨hS,rfl⟩⟩
  obtain ⟨hp,hc⟩ := mem_filter.mp hP
  obtain ⟨sub,large⟩ := mem_filter.mp hp
  have inc := mem_powerset.mp sub
  refine ⟨P,inc,large,fun Q hQ h => hc.trans_le (minimal Q
    (mem_filter.mpr ⟨mem_powerset.mpr hQ,h⟩)),?_⟩
  intro i hi j hj out
  by_contra! gt
  have absent : j ∉ P.erase i := fun h => out (mem_of_mem_erase h)
  have improve : (∑ l ∈ P, w l) < ∑ l ∈ insert j (P.erase i), w l := by
    rw [sum_insert absent,← add_sum_erase P w hi]
    exact add_lt_add_left gt _
  refine (not_lt.mpr (best _ ?_)) improve
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hj ((erase_subset i P).trans inc)),large.trans improve.le⟩,?_⟩
  rw [card_insert_of_notMem absent,card_erase_of_mem hi,← hc]
  have := card_pos.mpr (show P.Nonempty from ⟨i,hi⟩)
  omega

theorem prefix_length {I : Type*} (D P : Finset I) (w : I → ℝ)
    {c : ℝ} (short : ∀ Q ⊆ D, c ≤ ∑ j ∈ Q, w j → P.card ≤ Q.card)
    (r : ℕ) (fits : r ≤ D.card)
    (avg : (D.card : ℝ) * c ≤ r * ∑ j ∈ D, w j) (pos : 0 < D.card) :
    P.card ≤ r := by
  by_contra! h
  obtain ⟨Q,sub,sz⟩ := exists_subset_card_eq fits
  let C := D.powersetCard r
  obtain ⟨M,hm,best⟩ := exists_max_image C (fun S => ∑ j ∈ S, w j)
    ⟨Q,mem_powersetCard.mpr ⟨sub,sz⟩⟩
  obtain ⟨inside,size⟩ := mem_powersetCard.mp hm
  have low : (∑ j ∈ M, w j) < c := lt_of_not_ge fun ge =>
    h.not_ge ((short M inside ge).trans_eq size)
  have p : (0 : ℝ) < D.card := by exact_mod_cast pos
  have top := subset_average w D r (max 0 (∑ j ∈ M, w j)) (le_max_left _ _) fits
    (fun S hs he => (best S (mem_powersetCard.mpr ⟨hs,he⟩)).trans (le_max_right _ _))
  have cp : 0 < c := lt_of_not_ge fun he => by
    have := short ∅ (empty_subset _) (by simpa using he)
    exact h.not_ge (this.trans (by simp))
  exact (mul_lt_mul_of_pos_left (max_lt cp low) p).not_ge (avg.trans top)

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Simultaneous selection of the surviving labels and prefix.
The witness includes an ordering inequality for every remaining column. -/
theorem choose_sorted {A I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (p : ℕ) (hp : 0 < p) {k ε a : ℝ} (hk : 0 < k)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (mass : ∀ i, ∑ j ∈ D, w i j = a) (ak : k ≤ a)
    (r N : ℕ) (suff : D.card * k ≤ (r : ℝ) * a)
    (keep : (N : ℝ) * (r : ℝ) ^ (p+1) ≤ U.card * k ^ (p+1)) :
    ∃ S ⊆ U, S.Nonempty ∧ N ≤ S.card ∧ ∃ P ⊆ D,
      k * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ P, w i j) ∧
      (∑ i ∈ S, max ((∑ j ∈ P, w i j) - k) 0) ≤ ε * k * (S.card : ℝ) ∧
      ∀ i ∈ P, ∀ j ∈ D, j ∉ P → ∑ t ∈ S, w t j ≤ ∑ t ∈ S, w t i := by
  let W := fun (S : Finset A) (j : I) => ∑ i ∈ S, w i j
  have full (S : Finset A) : ∑ j ∈ D, W S j = a * S.card := by
    unfold W
    rw [sum_comm]
    simp only [mass,sum_const,nsmul_eq_mul,mul_comm]
  choose P inside reaches short sorted using fun S => sorted_prefix D (W S)
    (k * S.card) (by rw [full]; exact mul_le_mul_of_nonneg_right ak (Nat.cast_nonneg _))
  have reach (S) : k * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j := by
    rw [sum_comm]
    exact reaches S
  obtain ⟨S,sub,ne,retain,loss⟩ := select_marks U hu D w P p hp hk margin unit
    (fun S _ => inside S) (fun S _ _ => reach S)
    (fun S _ _ Q hQ h => short S Q hQ (by rw [sum_comm] at h; exact h))
  refine ⟨S,sub,ne,?_,P S,inside S,reach S,loss,sorted S⟩
  have pos : 0 < D.card := by
    obtain ⟨i,_⟩ := hu
    by_contra! h
    have := mass i
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty] at this
    linarith
  have len : (P U).card ≤ r := by
    by_cases fits : r ≤ D.card
    · apply prefix_length D _ (W U) (short U) r fits _ pos
      rw [full,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right suff (Nat.cast_nonneg _)
    · exact (card_le_card (inside U)).trans (le_of_not_ge fits)
  have rp : (0 : ℝ) < r := by
    by_contra! h
    have d : (0 : ℝ) < D.card := by exact_mod_cast pos
    exact (mul_pos d hk).not_ge (suff.trans (mul_nonpos_of_nonpos_of_nonneg h (hk.le.trans ak)))
  have cmp := keep.trans (retain.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr len) (p+1)) (Nat.cast_nonneg _)))
  exact_mod_cast le_of_mul_le_mul_right cmp (pow_pos rp (p+1))

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- All tests use the same normalized marks. The surviving list size and
the prefix may depend on the outcome. -/
theorem conditional_dual {Ω I J : Type*} [Fintype I] [Fintype J]
    (bad : Finset Ω) (ne : bad.Nonempty)
    (u pre : Ω → I → ℝ) (score : J → Ω → I → ℝ) (w K : J → ℝ)
    (a k moment D H B target loss : ℝ)
    (first : ∀ o ∈ bad, ∑ i, u o i = a)
    (prefixMass : ∀ o ∈ bad, k ≤ ∑ i, pre o i)
    (second : ∀ o ∈ bad, ∑ i, u o i ^ 2 ≤ moment)
    (weights : ∀ j, 0 ≤ w j) (pos : 0 < ∑ j, w j)
    (signH : H ≤ 0) (signB : 0 ≤ B)
    (dual : ∀ o ∈ bad, ∀ i, u o i ≤
      D + H * pre o i + B * u o i ^ 2 + ∑ j, w j * score j o i)
    (tests : ∀ j, (∑ o ∈ bad, ∑ i, score j o i) / bad.card ≤ K j + loss)
    (budget : (Fintype.card I : ℝ)*D + H*k + B*moment +
      ∑ j, w j * (K j + target) ≤ a) : target ≤ loss := by
  let c := (Fintype.card I : ℝ)*D + H*k + B*moment
  have point (o) (ho : o ∈ bad) :
      a - c ≤ ∑ j, w j * ∑ i, score j o i := by
    have h := sum_le_sum (s := univ) (fun i _ => dual o ho i)
    rw [first o ho, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum,
      sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))] at h
    simp_rw [← mul_sum] at h
    rw [sub_le_iff_le_add,add_comm]
    exact h.trans (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonpos_left (prefixMass o ho) signH))
      (mul_le_mul_of_nonneg_left (second o ho) signB)) le_rfl)
  have size : (0 : ℝ) < bad.card := by exact_mod_cast card_pos.mpr ne
  have avg := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,sum_comm] at avg
  have h : a-c ≤ ∑ j, w j * (K j + loss) := by
    apply le_of_mul_le_mul_left _ size
    refine avg.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (weights j)
    rw [mul_comm (bad.card : ℝ)]
    exact (div_le_iff₀ size).mp (tests j)
  change c + _ ≤ a at budget
  simp only [mul_add,sum_add_distrib,← sum_mul] at budget h
  apply le_of_mul_le_mul_left _ pos
  linarith only [budget,h]

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
set_option autoImplicit false
set_option maxHeartbeats 500000

private theorem cast_pair (b : Nat) :
    ((b * (b-1) : Nat) : ℝ) = (b : ℝ) * ((b : ℝ)-1) := by
  cases b <;> simp

/-- Uniform in the surviving sublist. N can be any common lower bound
so the estimate can be summed across a whole band. -/
theorem normalized_moments {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (marks : A → Finset I) {a d N : ℕ} (pos : 0 < N) (size : N ≤ Fintype.card A)
    (ad : d ≤ a) (uniform : ∀ t, (marks t).card = a)
    (overlap : ∀ t u, t ≠ u → (marks t ∩ marks u).card ≤ d) :
    (∑ i, (markCount marks i : ℝ) / Fintype.card A) = a ∧
    (∑ i, ((markCount marks i : ℝ) / Fintype.card A)^2) ≤
      d + ((a : ℝ)-d)/N := by
  obtain ⟨first,second⟩ := histogram_bounds marks uniform overlap
  have pn : (0 : ℝ) < N := by exact_mod_cast pos
  have sn : (N : ℝ) ≤ Fintype.card A := by exact_mod_cast size
  have pa := pn.trans_le sn
  have E : (∑ i, (markCount marks i : ℝ)) = (Fintype.card A : ℝ) * a := by
    exact_mod_cast first
  constructor
  · rw [← sum_div,E,mul_div_cancel_left₀ _ pa.ne']
  have pair := (Nat.cast_le (α := ℝ)).mpr second
  rw [Nat.cast_sum,Nat.cast_mul] at pair
  simp only [cast_pair] at pair
  have sq : (∑ i, (markCount marks i : ℝ)^2) =
      (∑ i, (markCount marks i : ℝ) * ((markCount marks i : ℝ)-1)) +
        ∑ i, (markCount marks i : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [div_pow,← sum_div]
  refine le_trans ?_ (add_le_add (le_refl (d : ℝ))
    (div_le_div_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr ad)) pn sn))
  rw [div_le_iff₀ (pow_pos pa 2),sq,E]
  exact (add_le_add pair le_rfl).trans_eq (by field_simp; ring)

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Each band can use its own tests. The ambient space in the logarithm
is the original draw space, before observing the selected prefix. -/
theorem band_union {Ω T : Type*} [Fintype Ω] (bad : Finset Ω)
    (bands : Finset T) (small : bands.card ≤ 32) (event : T → Finset Ω)
    (cover : ∀ o ∈ bad, ∃ t ∈ bands, o ∈ event t)
    (bound : ∀ t ∈ bands, (event t).Nonempty →
      Real.log ((2 : ℝ)^261) ≤ Real.log ((Fintype.card Ω : ℝ) / (event t).card)) :
    bad.card * 2^256 ≤ Fintype.card Ω := by
  have count (t) (ht : t ∈ bands) : (event t).card * 2^261 ≤ Fintype.card Ω := by
    rcases (event t).eq_empty_or_nonempty with h|h
    · simp [h]
    have hb : (0 : ℝ) < (event t).card := by exact_mod_cast card_pos.mpr h
    have hn := hb.trans_le (Nat.cast_le.mpr (card_le_univ (event t)))
    have p := (Real.log_le_log_iff (by positivity) (div_pos hn hb)).mp (bound t ht h)
    rw [le_div_iff₀ hb,mul_comm] at p
    exact_mod_cast p
  have incl : bad ⊆ bands.biUnion event := fun o ho => mem_biUnion.mpr (cover o ho)
  have size := (card_le_card incl).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 32)
  rw [Nat.mul_assoc,show 2^256 * 32 = (2:Nat)^261 by decide]
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [sum_mul]
  refine (sum_le_sum count).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ small

end Lvm6.Balanced.Adaptive.DensePrefix

