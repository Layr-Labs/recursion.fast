-- Modified by the submitting authors to implement and certify the wider terminal verifier and builder.
import CombinedCert
import Subfield32Budget
import Subfield32Machine
import LvmXLoop
import LvmXLookup
import Lvm6WhirCommit
import LvmXField
import LvmFieldE2
import Lvm6XDescFold
import CombinedWire
import Subfield32MachineOps
import Subfield32Inverse
import Subfield32Static
import Lvm6FDSemLam
import HPQ2Rep

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD



theorem two_E2 : (2 : E2) = 0 := CharP.cast_eq_zero E2 2

theorem add_self_E2 (x : E2) : x + x = 0 := by rw [← two_mul, two_E2, zero_mul]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ m : ℕ, ∑ x ∈ range (2 * m), g x = ∑ x ∈ range m, (g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_two_mul g m, sum_range_succ, add_assoc]

theorem eqAt_cons (r : E2) (rs : List E2) (a : ℕ) :
    eqAt (r :: rs) a = (if a.testBit 0 then r else 1 + r) * eqAt rs (a / 2) := by
  unfold eqAt
  rw [List.length_cons, prod_range_succ', mul_comm]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp [Nat.testBit_succ]


def fold1 (r : E2) (t : ℕ → E2) (b : ℕ) : E2 := (1 + r) * t (2 * b) + r * t (2 * b + 1)


def ftab : List E2 → (ℕ → E2) → ℕ → E2
  | [], t => t
  | r :: rs, t => ftab rs (fold1 r t)

theorem ftab_append (rs : List E2) (r : E2) : ∀ t, ftab (rs ++ [r]) t = fold1 r (ftab rs t) := by
  induction rs with
  | nil => intro t; rfl
  | cons r' rs ih => intro t; exact ih _

theorem ftab_eq (rs : List E2) : ∀ (t : ℕ → E2) (b : ℕ),
    ftab rs t b = ∑ a ∈ range (2 ^ rs.length), eqAt rs a * t (a + 2 ^ rs.length * b) := by
  induction rs with
  | nil => intro t b; simp [ftab, eqAt]
  | cons r rs ih =>
    intro t b
    rw [ftab, ih, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2, sum_range_two_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [eqAt_cons, eqAt_cons]
    have h0 : (2 * a).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * a + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    rw [h0, h1, show 2 * a / 2 = a by omega, show (2 * a + 1) / 2 = a by omega, fold1]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show 2 * (a + 2 ^ rs.length * b) = 2 * a + 2 * 2 ^ rs.length * b by ring,
      show 2 * a + 1 + 2 * 2 ^ rs.length * b = 2 * a + 2 * 2 ^ rs.length * b + 1 by ring]
    ring


def tsum (rs : List E2) (f w : ℕ → E2) : E2 :=
  ∑ b ∈ range (2 ^ (17 - rs.length)), ftab rs f b * ftab rs w b


noncomputable def qpoly (rs : List E2) (f w : ℕ → E2) : E2[X] :=
  ∑ b ∈ range (2 ^ (16 - rs.length)),
    (C (ftab rs f (2 * b)) + C (ftab rs f (2 * b) + ftab rs f (2 * b + 1)) * X) *
      (C (ftab rs w (2 * b)) + C (ftab rs w (2 * b) + ftab rs w (2 * b + 1)) * X)

theorem qpoly_eval (rs : List E2) (f w : ℕ → E2) (r : E2) (hl : rs.length < 17) :
    (qpoly rs f w).eval r = tsum (rs ++ [r]) f w := by
  rw [tsum, qpoly, eval_finsetSum, List.length_append, List.length_singleton,
    show 17 - (rs.length + 1) = 16 - rs.length by omega]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [ftab_append, ftab_append, fold1, fold1]
  simp only [eval_mul, eval_add, eval_C, eval_X]
  ring

theorem qpoly_sum (rs : List E2) (f w : ℕ → E2) (hl : rs.length < 17) :
    (qpoly rs f w).eval 0 + (qpoly rs f w).eval 1 = tsum rs f w := by
  rw [tsum, show 17 - rs.length = 16 - rs.length + 1 by omega, pow_succ, mul_comm,
    sum_range_two_mul, qpoly, eval_finsetSum, eval_finsetSum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [eval_mul, eval_add, eval_C, eval_X, mul_zero, add_zero, mul_one]
  have e : ∀ x y : E2, x + (x + y) = y := fun x y ↦ by rw [← add_assoc, add_self_E2, zero_add]
  rw [e, e]

theorem natDegree_qpoly (rs : List E2) (f w : ℕ → E2) : (qpoly rs f w).natDegree ≤ 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ ↦ (natDegree_mul_le).trans ?_
  have h : ∀ a c : E2, (C a + C c * X).natDegree ≤ 1 := fun a c ↦
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have := h (ftab rs f (2 * b)) (ftab rs f (2 * b) + ftab rs f (2 * b + 1))
  have := h (ftab rs w (2 * b)) (ftab rs w (2 * b) + ftab rs w (2 * b + 1))
  omega


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem card_round_bad (σ c0 c2 : E2) (q : E2[X]) (hq : q.natDegree ≤ 2)
    (hσ : σ ≠ q.eval 0 + q.eval 1) :
    (univ.filter fun r : E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2 = q.eval r).card ≤ 2 := by
  classical
  set p : E2[X] := C c0 + C (σ + c2) * X + C c2 * X ^ 2
  have hpe : ∀ r, p.eval r = c0 + r * (σ + c2) + r ^ 2 * c2 := fun r ↦ by
    simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
  have hne : p - q ≠ 0 := by
    intro h0
    have := sub_eq_zero.1 h0
    apply hσ
    rw [← this, hpe, hpe]
    have e := add_self_E2 c0
    have e2 := add_self_E2 c2
    linear_combination -e - e2
  have hdeg : (p - q).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hq)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))))) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc (univ.filter fun r : E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2 = q.eval r).card
      ≤ (p - q).roots.toFinset.card := by
        refine card_le_card fun r hr ↦ ?_
        rw [mem_filter] at hr
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, hpe, hr.2, sub_self]
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ 2 := hdeg

end Lvm6.Whir.PQ.Wide17
set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir



theorem testBit_16mul_add (c a j : ℕ) (ha : a < 16) :
    (16 * c + a).testBit j = if j < 4 then a.testBit j else c.testBit (j - 4) := by
  have := Nat.testBit_two_pow_mul_add c (b := a) (i := 4) (by norm_num; omega) j
  rwa [show (2 : ℕ) ^ 4 = 16 by norm_num] at this

theorem testBit_16mul (c j : ℕ) : (16 * c).testBit j = if j < 4 then false else c.testBit (j - 4) := by
  have := testBit_16mul_add c 0 j (by norm_num)
  simpa using this

theorem point_add16 (v a : ℕ) (ha : a < 16) :
    Lvm6.Subfield32.point (16 * v + a) = Lvm6.Subfield32.point (16 * v) + Lvm6.Subfield32.point a := by
  have e : 16 * v + a = (16 * v) ^^^ a := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_16mul_add v a j ha, testBit_16mul]
    split_ifs with hj
    · simp
    · have : a.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
          calc (16 : ℕ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  rw [e, ofBits_xor]

theorem prod_range_mul' {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∀ n, ∏ x ∈ range (n * m), f x = ∏ v ∈ range n, ∏ a ∈ range m, f (m * v + a)
  | 0 => by simp
  | n + 1 => by
    rw [add_mul, one_mul, prod_range_add, prod_range_mul' f m n, prod_range_succ, mul_comm m n]


noncomputable def SK (k : ℕ) : K[X] := ∏ v ∈ range (2 ^ k), (X + C (vanishingAt 4 (Lvm6.Subfield32.point (16 * v))))

theorem SK_comp (k : ℕ) : (SK k).comp (vanishing 4) = vanishing (4 + k) := by
  conv_rhs => rw [vanishing, show 2 ^ (4 + k) = 2 ^ k * 16 by rw [pow_add]; ring, prod_range_mul']
  rw [SK, Polynomial.prod_comp]
  refine prod_congr rfl fun v _ ↦ ?_
  have : ∏ a ∈ range 16, (X + C (Lvm6.Subfield32.point (16 * v + a))) =
      (vanishing 4).comp (X + C (Lvm6.Subfield32.point (16 * v))) := by
    rw [vanishing, Polynomial.prod_comp]
    refine prod_congr rfl fun a ha ↦ ?_
    rw [point_add16 v a (mem_range.1 ha)]
    simp only [add_comp, X_comp, C_comp, C_add]
    ring
  rw [this, vanishing_comp_add]
  simp only [add_comp, X_comp, C_comp]

theorem SK_monic (k : ℕ) : (SK k).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem natDegree_SK (k : ℕ) : (SK k).natDegree = 2 ^ k := by
  rw [SK, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp


noncomputable def PKc (k : ℕ) : K := vanishingAt (4 + k) (basisVec (4 + k))

theorem SK_eval_beta (k : ℕ) : (SK k).eval (vanishingAt 4 (basisVec (4 + k))) = PKc k := by
  have := congrArg (eval (basisVec (4 + k))) (SK_comp k)
  rwa [eval_comp, eval_vanishing, eval_vanishing] at this

theorem PKc_ne_zero {k : ℕ} (hk : k < 60) : PKc k ≠ 0 := vanishingAt_basisVec_ne_zero (by omega)


noncomputable def PK (k : ℕ) : K[X] := C (PKc k)⁻¹ * SK k

theorem PK_comp (k : ℕ) : (PK k).comp (vanishing 4) = normVanishing (4 + k) := by
  rw [PK, mul_comp, C_comp, SK_comp, normVanishing, PKc]

theorem natDegree_PK {k : ℕ} (hk : k < 60) : (PK k).natDegree = 2 ^ k := by
  rw [PK, natDegree_C_mul (inv_ne_zero (PKc_ne_zero hk)), natDegree_SK]

theorem PK_ne_zero {k : ℕ} (hk : k < 60) : PK k ≠ 0 := by
  intro h
  have := natDegree_PK hk
  rw [h, natDegree_zero] at this
  exact (Nat.two_pow_pos k).ne this


noncomputable def XK (c : ℕ) : K[X] := ∏ k ∈ range 6, if c.testBit k then PK k else 1

theorem testBit_16mul_lo (c : ℕ) {j : ℕ} (hj : j < 4) : (16 * c).testBit j = false := by
  rw [testBit_16mul, if_pos hj]

theorem testBit_16mul_hi (c j : ℕ) : (16 * c).testBit (4 + j) = c.testBit j := by
  rw [testBit_16mul, if_neg (by omega), show 4 + j - 4 = j by omega]

theorem testBit_lt16 {c : ℕ} (hc : c < 16) {j : ℕ} (hj : 4 ≤ j) : c.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))

theorem testBit_lt64 {c : ℕ} (hc : c < 64) {j : ℕ} (hj : 6 ≤ j) : c.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))

theorem XK_comp {c : ℕ} (hc : c < 64) : (XK c).comp (vanishing 4) = novel (16 * c) := by
  rw [XK, Polynomial.prod_comp, novel, show 64 = 4 + 60 from rfl, prod_range_add]
  have h1 : ∏ x ∈ range 4, (if (16 * c).testBit x then normVanishing x else 1) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    rw [testBit_16mul_lo c (mem_range.1 hi)]; rfl
  rw [h1, one_mul, show 60 = 6 + 54 from rfl, prod_range_add]
  have h2 : ∏ x ∈ range 54, (if (16 * c).testBit (4 + (6 + x)) then normVanishing (4 + (6 + x))
      else 1) = 1 := by
    refine prod_eq_one fun i _ ↦ ?_
    rw [testBit_16mul_hi, testBit_lt64 hc (by omega)]; rfl
  rw [h2, mul_one]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [testBit_16mul_hi]
  split_ifs
  · exact PK_comp k
  · exact one_comp

theorem novel_16add (c u : ℕ) (hu : u < 16) : novel (16 * c + u) = novel u * novel (16 * c) := by
  rw [novel, novel, novel, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [testBit_16mul_add c u i hu, testBit_16mul]
  by_cases hi : i < 4
  · rw [if_pos hi, if_pos hi]; simp
  · rw [if_neg hi, if_neg hi, testBit_lt16 hu (by omega)]
    simp

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem XK_ne_zero (c : ℕ) : XK c ≠ 0 := by
  rw [XK, prod_ne_zero_iff]
  intro k hk
  split_ifs
  · exact PK_ne_zero (by simp at hk; omega)
  · exact one_ne_zero

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem natDegree_XK {c : ℕ} (hc : c < 64) : (XK c).natDegree = c := by
  rw [XK, natDegree_prod _ _ fun k hk ↦ by
    split_ifs
    · exact PK_ne_zero (by simp at hk; omega)
    · exact one_ne_zero]
  have : ∀ k ∈ range 6, (if c.testBit k then PK k else 1).natDegree = if c.testBit k then 2 ^ k else 0 :=
    fun k hk ↦ by
      split_ifs
      · exact natDegree_PK (by simp at hk; omega)
      · exact natDegree_one
  rw [sum_congr rfl this]
  exact Lvm6.Whir.PQ.TermP1.sum_testBit 6 c hc

end Lvm6.Whir.PQ.Wide17

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.Subfield32.Deployed
  Lvm6.PQFields




noncomputable def XE (c : ℕ) : E2[X] := (XK c).map (algebraMap K E2)


noncomputable def ZE : E2[X] := (SK 6).map (algebraMap K E2)

theorem XE_comp {c : ℕ} (hc : c < 64) : (XE c).comp (Lvm6.Subfield32.Deployed.vanF 4) = (Lvm6.Subfield32.Deployed.novelF (16 * c) : E2[X]) := by
  rw [XE, Lvm6.Subfield32.Deployed.vanF, ← Polynomial.map_comp, XK_comp hc]

theorem ZE_comp : ZE.comp (Lvm6.Subfield32.Deployed.vanF 4) = (Lvm6.Subfield32.Deployed.vanF 10 : E2[X]) := by
  rw [ZE, Lvm6.Subfield32.Deployed.vanF, Lvm6.Subfield32.Deployed.vanF, ← Polynomial.map_comp, SK_comp]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem natDegree_XE {c : ℕ} (hc : c < 64) : (XE c).natDegree = c := by
  rw [XE, natDegree_map, natDegree_XK hc]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem natDegree_ZE : ZE.natDegree = 64 := by rw [ZE, natDegree_map, natDegree_SK]; norm_num

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem XE_ne_zero (c : ℕ) : XE c ≠ 0 := by
  rw [XE, Ne, Polynomial.map_eq_zero_iff (algebraMap K E2).injective]; exact XK_ne_zero c

theorem ZE_ne_zero : ZE ≠ 0 := by
  intro h; have := natDegree_ZE; rw [h, natDegree_zero] at this; exact absurd this (by norm_num)


noncomputable def c4 : K := vanishingAt 4 (basisVec 4)

theorem c4_ne_zero : c4 ≠ 0 := vanishingAt_basisVec_ne_zero (by norm_num)

theorem cE_eq : cE = algebraMap K E2 c4 := cB_coe (le_refl 4)


noncomputable def W4A : K →+ K where
  toFun := vanishingAt 4
  map_zero' := vanishingAt_zero 4
  map_add' := vanishingAt_add 4

theorem point_16mul {k v : ℕ} (hv : v < 2 ^ k) :
    Lvm6.Subfield32.point (16 * v) = ∑ j ∈ range k, if v.testBit j then basisVec (4 + j) else 0 := by
  rw [ofBits_eq_sum (i := 4 + k) (by rw [pow_add]; norm_num; omega), sum_range_add,
    sum_eq_zero (fun i hi ↦ by rw [testBit_16mul_lo _ (mem_range.1 hi)]; rfl), zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [testBit_16mul_hi]

theorem spanPt_eq {k v : ℕ} (hv : v < 2 ^ k) :
    spanPt k v = c4⁻¹ * vanishingAt 4 (Lvm6.Subfield32.point (16 * v)) := by
  rw [spanPt, point_16mul hv, show vanishingAt 4 (∑ j ∈ range k, if v.testBit j then basisVec (4 + j) else 0) =
    W4A (∑ j ∈ range k, if v.testBit j then basisVec (4 + j) else 0) from rfl, map_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [gam', normVanishingAt, c4]; show _ = _ * vanishingAt 4 _; ring
  · simp

theorem PK_map_eval (k : ℕ) (y : E2) : ((PK k).map (algebraMap K E2)).eval y =
    (algebraMap K E2 (PKc k))⁻¹ * ∏ v ∈ range (2 ^ k),
      (y + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))) := by
  simp [PK, SK, Polynomial.map_prod, eval_prod, map_inv₀]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem Pk_eq {k : ℕ} (hk : k < 6) (ζ : E2) : Pk k ζ = ((PK k).map (algebraMap K E2)).eval (cE * ζ) := by
  have ha : algebraMap K E2 c4 ≠ 0 := (_root_.map_ne_zero _).2 c4_ne_zero
  have hnum : ∏ v ∈ range (2 ^ k), (ζ + algebraMap K E2 (spanPt k v)) =
      (algebraMap K E2 c4⁻¹) ^ (2 ^ k) * ∏ v ∈ range (2 ^ k),
        (cE * ζ + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))) := by
    rw [← card_range (2 ^ k), ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv), map_mul, cE_eq, map_inv₀]
    field_simp
  have hden : ∏ v ∈ range (2 ^ k), (gam' k + spanPt k v) = c4⁻¹ ^ (2 ^ k) * PKc k := by
    rw [← SK_eval_beta, SK, eval_prod, ← card_range (2 ^ k), ← prod_const, card_range,
      ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv), gam', normVanishingAt]
    simp only [eval_add, eval_X, eval_C]
    rw [c4]; ring
  rw [PK_map_eval, Pk, hnum, hden, map_mul, map_pow]
  have hP : algebraMap K E2 (PKc k) ≠ 0 := (_root_.map_ne_zero _).2 (PKc_ne_zero (by omega))
  have hb : algebraMap K E2 c4⁻¹ ≠ 0 := (_root_.map_ne_zero _).2 (inv_ne_zero c4_ne_zero)
  field_simp

theorem XE_eval {c : ℕ} (ζ : E2) : (XE c).eval (cE * ζ) = TermP1.xp6 c ζ := by
  rw [XE, XK, Polynomial.map_prod, eval_prod, TermP1.xp6]
  refine prod_congr rfl fun k hk ↦ ?_
  split_ifs
  · rw [Pk_eq (mem_range.1 hk)]
  · simp


noncomputable def hP (hv : List E2) : E2[X] := ∑ c ∈ range 35, C (hv.getD c 0) * XE c

theorem hP_eval (hv : List E2) (ζ : E2) : (hP hv).eval (cE * ζ) = TermP1.hAt17 hv ζ := by
  rw [hP, eval_finsetSum, TermP1.hAt17]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [eval_mul, eval_C, XE_eval]

theorem natDegree_hP (hv : List E2) : (hP hv).natDegree ≤ 34 :=
  natDegree_sum_le_of_forall_le _ _ fun c hc ↦ (natDegree_C_mul_le _ _).trans
    ((natDegree_XE (by simp at hc; omega)).le.trans (by simp at hc; omega))



theorem map_vanB {i : ℕ} (hi : i ≤ 32) : (vanB i).map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.vanF i : E2[X]) := by
  rw [vanB, Lvm6.Subfield32.Deployed.vanF, Lvm6.Subfield32.Whir.vanishing, Polynomial.map_prod, Polynomial.map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  have hv' : v < 2 ^ 32 := lt_of_lt_of_le (mem_range.1 hv) (Nat.pow_le_pow_right (by norm_num) hi)
  simp only [Polynomial.map_add, map_X, map_C]
  rw [show algebraMap B32 E2 (ptB v) = ((ptB v : B32) : E2) from rfl, ptB_coe hv']

theorem map_W4B : W4B.map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.vanF 4 : E2[X]) := map_vanB (by norm_num)

theorem map_WhB {i : ℕ} (hi : i ≤ 4) :
    (WhB i).map (algebraMap B32 E2) = (normVanishing i).map (algebraMap K E2) := by
  rw [WhB, normVanishing, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_vanB (by omega),
    Lvm6.Subfield32.Deployed.vanF, map_inv₀ (algebraMap B32 E2), map_inv₀ (algebraMap K E2), show algebraMap B32 E2 (cB i) = ((cB i : B32) : E2) from rfl, cB_coe hi]

theorem map_novelB {u : ℕ} (hu : u < 16) : (novelB u).map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.novelF u : E2[X]) := by
  rw [novelB, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Whir.novel, Polynomial.map_prod, Polynomial.map_prod, show 64 = 4 + 60 from rfl,
    prod_range_add]
  have h1 : ∏ x ∈ range 60, ((if u.testBit (4 + x) then normVanishing (4 + x) else 1).map
      (algebraMap K E2)) = 1 :=
    prod_eq_one fun i _ ↦ by rw [testBit_lt16 hu (by omega)]; simp
  rw [h1, mul_one]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs
  · exact map_WhB (by simp at hi; omega)
  · simp

theorem splitD_b (u : Fin 16) : ((splitD.b u : degreeLT B32 16) : B32[X]) = novelB u := by
  show ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u
  rw [basisNovel, Module.Basis.mk_apply]


theorem map_asm (Q : B32[X]) : Q.map (algebraMap B32 E2) =
    ∑ u : Fin 16, (Lvm6.Subfield32.Deployed.novelF u : E2[X]) * ((splitD.cmp Q u).map (algebraMap B32 E2)).comp (Lvm6.Subfield32.Deployed.vanF 4) := by
  conv_lhs => rw [← splitD.asm_cmp Q]
  rw [PolyMultLevels.Split.asm, Polynomial.map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Polynomial.map_mul, ← comp_eq_aeval, Polynomial.map_comp, show splitD.sg = W4B from rfl, map_W4B,
    splitD_b, map_novelB u.isLt]

end Lvm6.Whir.PQ.Wide17

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields



section Psi

variable {I W : Type} [Fintype I] [Fintype W] {μ : ℕ} (σ : PolyMultLevels.Split B32 B32 I μ)

theorem cmp_add' (p q : B32[X]) (u : I) : σ.cmp (p + q) u = σ.cmp p u + σ.cmp q u := by
  obtain ⟨l, hl⟩ := σ.cmp_eq u
  rw [hl, hl, hl, σ.lamOf_add]

theorem cmp_semi' (f : B32[X]) (p : B32[X]) (u : I) : σ.cmp (aeval σ.sg f * p) u = f * σ.cmp p u := by
  obtain ⟨l, hl⟩ := σ.cmp_eq u
  rw [hl, hl, σ.lamOf_semi]


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem psi_zero {φ : ProjQuotientTest.Vec B32 W} (hD : φ.1.Monic) (h : E2[X]) (y : W × I → E2)
    (hΨ : ProjQuotientTest.Psi σ hD h (fun j ↦ C (y j)) = 0) :
    h = ∑ j, C (y j) * (σ.cmp (φ.2 j.1 /ₘ φ.1) j.2).map (algebraMap B32 E2) := by
  classical
  obtain ⟨hΔm, -, hdvd⟩ := ProjQuotientTest.Delta_spec σ hD
  set Δ := ProjQuotientTest.Delta σ hD with hΔ
  obtain ⟨K, hK⟩ := hdvd
  have hA0 : aeval σ.sg Δ ≠ 0 := σ.aeval_ne hΔm.ne_zero
  have hK0 : K ≠ 0 := by rintro rfl; rw [mul_zero] at hK; exact hA0 hK
  set e : W × I → B32[X] := fun j ↦ σ.cmp (K * (φ.2 j.1 %ₘ φ.1)) j.2 with he
  set q : W × I → B32[X] := fun j ↦ σ.cmp (φ.2 j.1 /ₘ φ.1) j.2 with hq
  have hP : ∀ j, ProjQuotientTest.Ptil σ hD j = Δ * q j + e j := by
    intro j
    rw [ProjQuotientTest.Ptil, ← hΔ, hK, mul_assoc, mul_divByMonic_cancel_left _ hD]
    conv_lhs => rw [← modByMonic_add_div (φ.2 j.1) φ.1]
    rw [mul_add, ← mul_assoc, mul_comm K φ.1, ← hK, cmp_add', cmp_semi', add_comm]
  have hdeg : ∀ j, (e j).degree < Δ.degree := by
    intro j
    rw [degree_eq_natDegree hΔm.ne_zero]
    refine σ.cmp_deg ?_ j.2
    have h1 : (K * (φ.2 j.1 %ₘ φ.1)).degree < (aeval σ.sg Δ).degree := by
      by_cases hR : φ.2 j.1 %ₘ φ.1 = 0
      · rw [hR, mul_zero, degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hA0
      · rw [hK, degree_mul, degree_mul, add_comm φ.1.degree]
        have h2 : (φ.2 j.1 %ₘ φ.1).degree < φ.1.degree := degree_modByMonic_lt _ hD
        have h3 : K.degree ≠ ⊥ := by rwa [Ne, degree_eq_bot]
        exact WithBot.add_lt_add_left h3 h2
    rw [degree_eq_natDegree hA0, PolyMultLevels.natDegree_aeval, σ.deg, mul_comm Δ.natDegree μ] at h1
    exact h1
  set ΔE := Δ.map (algebraMap B32 E2)
  set X' := h - ∑ j, C (y j) * (q j).map (algebraMap B32 E2)
  set EE := ∑ j, C (y j) * (e j).map (algebraMap B32 E2)
  have hEq : ΔE * X' = EE := by
    have : ProjQuotientTest.Psi σ hD h (fun j ↦ C (y j)) = ΔE * X' - EE := by
      rw [ProjQuotientTest.Psi]
      simp only [hP, Polynomial.map_add, Polynomial.map_mul, mul_add, sum_add_distrib]
      simp only [X', EE, ΔE, mul_sub, mul_sum]
      rw [← hΔ]
      have : ∀ j, C (y j) * (Δ.map (algebraMap B32 E2) * (q j).map (algebraMap B32 E2)) =
          Δ.map (algebraMap B32 E2) * (C (y j) * (q j).map (algebraMap B32 E2)) := fun j ↦ mul_left_comm _ _ _
      simp only [this]
      rw [mul_comm h, sub_add_eq_sub_sub]
    rw [this] at hΨ
    exact (sub_eq_zero.1 hΨ)
  have hΔE : ΔE.degree = Δ.degree := degree_map _ _
  have hEE : EE.degree < ΔE.degree := by
    rw [hΔE]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact hΔm.ne_zero))]
    intro j _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_map_le)) ?_
    rw [zero_add]; exact hdeg j
  by_contra hne
  have hX : X' ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 h0)
  have : ΔE.degree ≤ (ΔE * X').degree := by
    rw [degree_mul]; exact le_add_of_nonneg_right (zero_le_degree_iff.2 hX)
  rw [hEq] at this
  exact absurd hEE (not_lt.2 this)

end Psi

end Lvm6.Whir.PQ.Wide17

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields



theorem XE_mem (c : Fin 64) : XE c ∈ degreeLT E2 64 := by
  rw [mem_degreeLT, degree_eq_natDegree (XE_ne_zero c), natDegree_XE c.isLt]; exact_mod_cast c.isLt

theorem linIndep_XE : LinearIndependent E2 fun c : Fin 64 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 64) :=
  LinearIndependent.of_comp (degreeLT E2 64).subtype
    (CNPD.linIndep_of_natDegree (fun c : Fin 64 ↦ XE c) (fun c ↦ XE_ne_zero c) (fun c ↦ natDegree_XE c.isLt))

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem finrank_degreeLT16E : Module.finrank E2 (degreeLT E2 64) = 64 := by
  rw [(degreeLTEquiv E2 64).finrank_eq, Module.finrank_fin_fun]

theorem span_XE_eq : Submodule.span E2
    (Set.range fun c : Fin 64 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 64)) = ⊤ :=
  LinearIndependent.span_eq_top_of_card_eq_finrank (K := E2) (V := degreeLT E2 64) linIndep_XE
    (by rw [Fintype.card_fin, finrank_degreeLT16E])

theorem span_XE : ⊤ ≤ Submodule.span E2
    (Set.range fun c : Fin 64 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 64)) := span_XE_eq.ge


noncomputable def basisXE : Module.Basis (Fin 64) E2 (degreeLT E2 64) :=
  Module.Basis.mk linIndep_XE span_XE

theorem basisXE_apply (c : Fin 64) : (basisXE c : E2[X]) = XE c := by
  rw [basisXE, Module.Basis.mk_apply]

theorem ZE_monic : ZE.Monic := (SK_monic 6).map _

theorem degree_ZE : ZE.degree = 64 := by rw [degree_eq_natDegree ZE_ne_zero, natDegree_ZE]; rfl

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem rem_mem (p : E2[X]) : p %ₘ ZE ∈ degreeLT E2 64 := by
  rw [mem_degreeLT]
  have := degree_modByMonic_lt p ZE_monic
  rwa [degree_ZE] at this


noncomputable def rem16 : E2[X] →ₗ[E2] degreeLT E2 64 :=
  (modByMonicHom ZE).codRestrict (degreeLT E2 64) rem_mem


noncomputable def kap (c : Fin 64) : E2[X] →ₗ[E2] E2 := basisXE.coord c ∘ₗ rem16

theorem rem_eq (p : E2[X]) : p %ₘ ZE = ∑ c : Fin 64, C (kap c p) * XE c := by
  have := congrArg Subtype.val (basisXE.sum_repr (rem16 p))
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, basisXE_apply, smul_eq_C_mul] at this
  exact this.symm

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem kap_sum (a : Fin 64 → E2) (c : Fin 64) : kap c (∑ c' : Fin 64, C (a c') * XE c') = a c := by
  have hm : (∑ c' : Fin 64, C (a c') * XE c') ∈ degreeLT E2 64 :=
    Submodule.sum_mem _ fun c' _ ↦ by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (XE_mem c')
  have h : rem16 (∑ c' : Fin 64, C (a c') * XE c') = ∑ c', a c' • basisXE c' := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, basisXE_apply, smul_eq_C_mul]
    show _ %ₘ ZE = _
    rw [(modByMonic_eq_self_iff ZE_monic).2 (by rw [degree_ZE]; exact mem_degreeLT.1 hm)]
  simp only [kap, LinearMap.comp_apply, h, Module.Basis.coord_apply, Module.Basis.repr_sum_self]


theorem kap_hP (hv : List E2) (c : Fin 64) : kap c (hP hv) = if c.val < 35 then hv.getD c 0 else 0 := by
  have hh : hP hv = ∑ c' : Fin 64, C (if c'.val < 35 then hv.getD c' 0 else 0) * XE c' := by
    rw [hP, Fin.sum_univ_eq_sum_range (fun i ↦ C (if i < 35 then hv.getD i 0 else 0) * XE i) 64]
    rw [← sum_subset (s₁ := range 35) (s₂ := range 64) (range_mono (by decide)) (fun x _ hx ↦ by simp [show ¬ x < 35 from mt mem_range.mpr hx])]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
  rw [hh, kap_sum]
theorem comp_vanF4 (g : E2[X]) : g.comp (Lvm6.Subfield32.Deployed.vanF 4) =
    ∑ c : Fin 64, C (kap c g) * (Lvm6.Subfield32.Deployed.novelF (16 * c) : E2[X]) +
      Lvm6.Subfield32.Deployed.vanF 10 * (g /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4) := by
  refine (congrArg (fun p : E2[X] ↦ p.comp (Lvm6.Subfield32.Deployed.vanF 4))
    (modByMonic_add_div g ZE).symm).trans ?_
  rw [add_comp]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [rem_eq, Polynomial.sum_comp]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [mul_comp, C_comp, XE_comp c.isLt]
  · rw [mul_comp, ZE_comp]

theorem novelF_mul16 (u c : ℕ) (hu : u < 16) :
    (Lvm6.Subfield32.Deployed.novelF u : E2[X]) * Lvm6.Subfield32.Deployed.novelF (16 * c) =
      Lvm6.Subfield32.Deployed.novelF (16 * c + u) := by
  simp only [Lvm6.Subfield32.Deployed.novelF]
  rw [← Polynomial.map_mul, novel_16add c u hu]


def bv10 (n : ℕ) : Fin 10 → Bool := fun i ↦ n.testBit i

theorem bitsToNat_bv10 {n : ℕ} (hn : n < 1024) : bitsToNat (bv10 n) = n := bitsToNat_testBit (κ := 10) hn

theorem lowMsgF_novelF {n : ℕ} (hn : n < 1024) :
    Lvm6.Subfield32.Deployed.lowMsgF 10 (Lvm6.Subfield32.Deployed.novelF n : E2[X]) = Pi.single (bv10 n) 1 := by
  have := Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add (F := E2) (κ := 10) (by norm_num)
    (Pi.single (bv10 n) 1) 0
  rwa [mul_zero, add_zero, Lvm6.Subfield32.Deployed.msgPolyF_single, bitsToNat_bv10 hn] at this

theorem bv10_inj {n m : ℕ} (hn : n < 1024) (hm : m < 1024) (h : bv10 n = bv10 m) : n = m := by
  rw [← bitsToNat_bv10 hn, ← bitsToNat_bv10 hm, h]


theorem low_mapQ (Q : B32[X]) (u : Fin 16) (c : Fin 64) :
    Lvm6.Subfield32.Deployed.lowMsgF 10 (Q.map (algebraMap B32 E2)) (bv10 (16 * c + u)) =
      kap c ((splitD.cmp Q u).map (algebraMap B32 E2)) := by
  rw [map_asm, Finset.sum_congr rfl (fun u' _ ↦ by rw [comp_vanF4])]
  simp only [mul_add, mul_sum, sum_add_distrib, map_add, map_sum]
  have h2 : ∀ u' : Fin 16, Lvm6.Subfield32.Deployed.lowMsgF 10
      ((Lvm6.Subfield32.Deployed.novelF u' : E2[X]) * (Lvm6.Subfield32.Deployed.vanF 10 *
        (((splitD.cmp Q u').map (algebraMap B32 E2)) /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4))) = 0 :=
    fun u' ↦ by
      rw [mul_left_comm]; exact Lvm6.Subfield32.Deployed.lowMsgF_vanF_mul (by norm_num) _
  simp only [h2, sum_const_zero, add_zero]
  have h1 : ∀ (u' : Fin 16) (c' : Fin 64), Lvm6.Subfield32.Deployed.lowMsgF 10
      ((Lvm6.Subfield32.Deployed.novelF u' : E2[X]) * (C (kap c' ((splitD.cmp Q u').map (algebraMap B32 E2))) *
        Lvm6.Subfield32.Deployed.novelF (16 * c'))) =
      kap c' ((splitD.cmp Q u').map (algebraMap B32 E2)) • Pi.single (bv10 (16 * c' + u')) 1 := fun u' c' ↦ by
    rw [mul_left_comm, novelF_mul16 _ _ u'.isLt, ← smul_eq_C_mul, map_smul,
      lowMsgF_novelF (by omega)]
  simp only [h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single c]
  · rw [if_pos rfl, mul_one]
  · intro c' _ hc'
    rw [if_neg, mul_zero]
    intro h
    exact hc' (Fin.ext (by have := bv10_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ c) h
  · intro u' _ hu'
    refine sum_eq_zero fun c' _ ↦ ?_
    rw [if_neg, mul_zero]
    intro h
    exact hu' (Fin.ext (by have := bv10_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ u) h

end Lvm6.Whir.PQ.Wide17


end
section
set_option maxHeartbeats 2000000
set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields



theorem sum_range_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∀ n, ∑ x ∈ range (n * m), f x = ∑ v ∈ range n, ∑ a ∈ range m, f (m * v + a)
  | 0 => by simp
  | n + 1 => by
    rw [add_mul, one_mul, sum_range_add, sum_range_mul' f m n, sum_range_succ, mul_comm m n]

theorem eqAt_append (r1 r2 : List E2) {a : ℕ} (a' : ℕ) (ha : a < 2 ^ r1.length) :
    eqAt (r1 ++ r2) (2 ^ r1.length * a' + a) = eqAt r1 a * eqAt r2 a' := by
  unfold eqAt
  rw [List.length_append, prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [Nat.testBit_two_pow_mul_add a' ha i, if_pos hi', List.getD_append _ _ _ _ hi']
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [Nat.testBit_two_pow_mul_add a' ha (r1.length + i),
      if_neg (show ¬ (r1.length + i < r1.length) by omega),
      List.getD_append_right _ _ _ _ (by omega), show r1.length + i - r1.length = i by omega]

open Unfolded Lvm6.Subfield32.Deployed
abbrev R := Wide.Row128
def ri (i : R) : Fin 128 := ⟨rowIndex i, rowIndex_lt i⟩
theorem ri_bij : Function.Bijective ri := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j e ↦ rowIndex_inj (congrArg Fin.val e), ?_⟩
  simp [R, Wide.Row128, Fintype.card_fun]
noncomputable def unr (b : ℕ) : R :=
  (Equiv.ofBijective ri ri_bij).symm ⟨b % 128, by omega⟩
theorem unr_eq (i : R) (c : ℕ) : unr (128*c + rowIndex i) = i := by
  have hi : rowIndex i < 128 := rowIndex_lt i
  apply ri_bij.1
  exact (congrArg Fin.val (Equiv.apply_symm_apply (Equiv.ofBijective ri ri_bij)
    ⟨(128*c + rowIndex i) % 128, by omega⟩) |>.trans (by simp [ri, Nat.mod_eq_of_lt hi])) |> Fin.ext

noncomputable def tabU (Q : Rows 5) (b : ℕ) : E2 :=
  Lvm6.Subfield32.Deployed.lowMsgF 10 ((Q (unr b)).map (algebraMap B32 E2)) (bv10 (b / 128))

def wtE (Φ : List E2 → E2) (b : ℕ) : E2 := Φ (bits 17 b)

theorem reindex (g : ℕ → E2) :
    ∑ b ∈ range (2^17), g b = ∑ c ∈ range 1024, ∑ i : R, g (128*c + rowIndex i) := by
  rw [show 2^17 = 1024 * 128 by norm_num, sum_range_mul' _ 128 1024]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ g (128*c+j)) 128]
  exact (Equiv.sum_comp (Equiv.ofBijective ri ri_bij) (fun j ↦ g (128*c+j.val))).symm

theorem bits_append (i : R) (c : Fin 10 → Bool) :
    bits 17 (128 * bitsToNat c + rowIndex i) = bits 7 (rowIndex i) ++ bl c := by
  have hi : rowIndex i < 2^7 := rowIndex_lt i
  apply List.ext_getElem
  · simp [bits, bl]
  intro j h1 h2
  have hj : j < 17 := by simpa [bits] using h1
  simp only [bits, List.getElem_map, List.getElem_range]
  rw [show 128 = 2^7 by norm_num, Nat.testBit_two_pow_mul_add _ hi]
  by_cases h : j < 7
  · rw [List.getElem_append_left (by simpa using h), if_pos h]
    simp
  · rw [List.getElem_append_right (by simpa using h), if_neg h]
    simp only [bl, List.getElem_ofFn, List.length_map, List.length_range]
    rw [show (bitsToNat c).testBit (j - 7) = c ⟨j-7, by omega⟩ from testBit_bitsToNat c ⟨j-7, by omega⟩]

theorem denE_tab (Φ : List E2 → E2) (Q : Rows 5) :
    rowClaim Φ Q = ∑ b ∈ range (2^17), wtE Φ b * tabU Q b := by
  rw [reindex, rowClaim, Finset.sum_comm]
  refine Finset.sum_nbij' bitsToNat bv10 (fun x _ ↦ bitsToNat_lt x |> mem_range.mpr)
    (fun _ _ ↦ mem_univ _) (fun x _ ↦ ?_) (fun b hb ↦ bitsToNat_bv10 (mem_range.mp hb)) (fun x _ ↦ ?_)
  · funext k; exact testBit_bitsToNat x k
  · refine sum_congr rfl fun i _ ↦ ?_
    have hi : rowIndex i < 128 := rowIndex_lt i
    rw [wtE, bits_append, tabU, unr_eq, show (128 * bitsToNat x + rowIndex i) / 128 = bitsToNat x by omega,
      show bv10 (bitsToNat x) = x by funext k; exact testBit_bitsToNat x k]

def yv (rs : List E2) (j : R × Fin 16) : E2 :=
  eqAt (rs.take 7) (rowIndex j.1) * eqAt ((rs.drop 7).take 4) j.2

theorem eqAt_split_11 (rs : List E2) (hl : rs.length = 11) {l u : ℕ} (hl' : l < 128) (hu : u < 16) :
    eqAt rs (128 * u + l) =
      eqAt (rs.take 7) l * eqAt ((rs.drop 7).take 4) u := by
  have h7 : (rs.take 7).length = 7 := by rw [List.length_take]; omega
  have h4 : (rs.drop 7).take 4 = rs.drop 7 := List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [h4]
  conv_lhs => rw [← List.take_append_drop 7 rs]
  rw [show (128 : ℕ) = 2 ^ (rs.take 7).length by rw [h7]; norm_num, eqAt_append _ _ _ (by rw [h7]; omega)]

theorem ftab_tabU_11 (Q : Rows 5) (rs : List E2) (hl : rs.length = 11) (c : ℕ) :
    ftab rs (tabU Q) c =
      ∑ j : R × Fin 16, yv rs j *
        Lvm6.Subfield32.Deployed.lowMsgF 10 ((Q j.1).map (algebraMap B32 E2)) (bv10 (16*c+j.2)) := by
  rw [ftab_eq, hl, show 2^11 = 16 * 128 by norm_num, sum_range_mul' _ 128 16,
    Fintype.sum_prod_type, Finset.sum_comm (s := univ) (t := univ),
    ← Fin.sum_univ_eq_sum_range _ 16]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l ↦ eqAt rs (128 * u + l) * tabU Q (128 * u + l + 16 * 128 * c)) 128,
    ← Equiv.sum_comp (Equiv.ofBijective ri ri_bij)]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : rowIndex i < 128 := rowIndex_lt i
  change eqAt rs (128 * (u : ℕ) + rowIndex i) * tabU Q (128 * (u : ℕ) + rowIndex i + 16 * 128 * c) = _
  rw [eqAt_split_11 rs hl hi u.isLt, show 128 * (u : ℕ) + rowIndex i + 16 * 128 * c = 128 * (16 * c + u) + rowIndex i by ring,
    tabU, unr_eq, show (128*(16*c+u)+rowIndex i)/128 = 16*c+u by omega, yv]

end Lvm6.Whir.PQ.Wide17

end
section
set_option maxHeartbeats 500000
set_option maxRecDepth 32000
namespace Lvm6.Whir.PQ.Wide17
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18
open TermP1 (liftV liftV_injective zeta'_im mem_range_aeval ClFD)
noncomputable def phi17 (o : OutD) (p : B32[X]) : E2 :=
  ∑ u : Fin 16, TermP1.y2 o u * aeval (zeta' o) (splitD.cmp p u)

theorem low_mapQ_nat (Q : B32[X]) (u : Fin 16) {c : ℕ} (hc : c < 64) :
    Lvm6.Subfield32.Deployed.lowMsgF 10 (Q.map (algebraMap B32 E2)) (bv10 (16 * c + u)) =
      kap ⟨c,hc⟩ ((splitD.cmp Q u).map (algebraMap B32 E2)) :=
  low_mapQ Q u ⟨c,hc⟩

theorem core_psi_11 (φ : Vec B32 R) (hD : φ.1.Monic) (hv : List E2)
    (rs : List E2) (hl : rs.length = 11)
    (hΨ : Psi splitD hD (hP hv) (fun j ↦ C (yv rs j)) = 0)
    {c : ℕ} (hc : c < 64) :
    ftab rs (tabU (fun i ↦ φ.2 i /ₘ φ.1)) c = if c < 35 then hv.getD c 0 else 0 := by
  rw [ftab_tabU_11 _ rs hl c]
  have hh := psi_zero splitD hD (hP hv) (yv rs) hΨ
  have key := kap_hP hv ⟨c, hc⟩
  rw [hh, map_sum] at key
  refine (key.symm.trans ?_).symm
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, ← low_mapQ_nat _ j.2 hc]
theorem gPre_spec {z t : E2} (hz : z.im ≠ 0) : aeval z (gPre z t) = t := by
  have h := mem_range_aeval (e := t) hz
  unfold gPre
  rw [dif_pos h]
  exact h.choose_spec

theorem eqAt_15 (rs : List E2) (hl : rs.length = 11) : eqAt ((rs.drop 7).take 4) 15 = TermP1.midProd rs := by
  have h4 : ((rs.drop 7).take 4).length = 4 := by rw [List.length_take, List.length_drop]; omega
  have hb : ∀ i ∈ range 4, Nat.testBit 15 i = true := by decide
  rw [eqAt, h4, prod_congr rfl (fun i hi ↦ by rw [if_pos (hb i hi)])]
  simp only [prod_range_succ, prod_range_zero, one_mul, TermP1.midProd]
  simp [List.getD_eq_getElem?_getD]


theorem sum_V' (rs h V : List E2) (ζ : E2) (hl : rs.length = 11) (hV : V.length = 15) (hr : TermP1.midProd rs ≠ 0) :
    ∑ u : Fin 16, eqAt ((rs.drop 7).take 4) u * (V ++ [TermP1.implied rs h V ζ]).getD u 0 = TermP1.hAt17 h ζ := by
  rw [Fin.sum_univ_eq_sum_range (fun u ↦ eqAt ((rs.drop 7).take 4) u * (V ++ [TermP1.implied rs h V ζ]).getD u 0) 16,
    sum_range_succ, eqAt_15 rs hl, List.getD_append_right _ _ _ _ (by omega), hV]
  have e : ∀ u ∈ range 15, eqAt ((rs.drop 7).take 4) u * (V ++ [TermP1.implied rs h V ζ]).getD u 0 =
      eqAt ((rs.drop 7).take 4) u * V.getD u 0 := fun u hu ↦ by
    rw [List.getD_append _ _ _ _ (by rw [hV]; exact mem_range.1 hu)]
  rw [sum_congr rfl e, Nat.sub_self, TermP1.implied]
  simp only [List.getD_cons_zero]
  rw [mul_div_cancel₀ _ hr, ← add_assoc, add_right_comm, add_self_E2, zero_add]


theorem not_ClFD (bas : Module.Basis (Fin 4) B32 E2) (φ : Vec B32 R) (hD : φ.1.Monic)
    (rs h V : List E2) (ζ : E2) (hl : rs.length = 11) (hV : V.length = 15) (hr : TermP1.midProd rs ≠ 0) (hζ : ζ.im ≠ 0)
    (hΨ : (Psi splitD hD (hP h) (fun j ↦ C (yv rs j))).eval (cE * ζ) ≠ 0) :
    ¬ TermP1.ClFD bas ⟨rs, h, ζ, V ++ [TermP1.implied rs h V ζ]⟩ (TermP1.liftV bas φ).1 (TermP1.liftV bas φ).2 := by
  rintro ⟨χ, hχ, hd⟩
  have hχφ : χ = φ := TermP1.liftV_injective bas hχ
  subst hχφ
  set o : OutD := ⟨rs, h, ζ, V ++ [TermP1.implied rs h V ζ]⟩ with ho
  have hz : (zeta' o).im ≠ 0 := zeta'_im (o := o) hζ
  have hF : Folding splitD (zeta' o) (fun j ↦ C (yv rs j)) (phi17 o) (TermP1.MuD bas o) :=
    folding_product (σ := splitD) (f := fun i ↦ gPre (zeta' o) (TermP1.y1 o i)) (y'' := TermP1.y2 o) fun i u ↦ by
      rw [eval_C, gPre_spec hz]; rfl
  refine bf_defect_ne (σ := splitD) hF hD (h := hP h) hΨ
    (g := ∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) * aeval W4B (gPre (zeta' o) (o.V.getD u 0)))
    ?_ hd
  have hasm : (∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) *
      aeval W4B (gPre (zeta' o) (o.V.getD u 0))) = splitD.asm fun u ↦ gPre (zeta' o) (o.V.getD u 0) := rfl
  rw [hasm, phi17]
  simp only [splitD.cmp_asm, gPre_spec hz]
  rw [show zeta' o = cE * ζ from rfl, hP_eval]
  exact sum_V' rs h V ζ hl hV hr

end Lvm6.Whir.PQ.Wide17



end
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000
set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal
open Lvm6.Whir.PQ.BLD (bFmt)


open Lvm6.Whir.PQ.BLD (bFmt)
theorem zeta17 : thrP (2 ^ 58) * ((37 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εIB_enn := by
  rw [thrP_mul_div_card]; exact ennreal_le_εIB (by norm_num)


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
private theorem sum_divByMonic_map' {B E : Type} [Field B] [Field E] (φ : B →+* E) {ι : Type} (s : Finset ι)
    (c : ι → E) (p : ι → B[X]) {D : B[X]} (hD : D.Monic) :
    (∑ t ∈ s, C (c t) * (p t).map φ) /ₘ D.map φ = ∑ t ∈ s, C (c t) * ((p t /ₘ D).map φ) := by
  refine (div_modByMonic_unique _ (∑ t ∈ s, C (c t) * ((p t %ₘ D).map φ)) (hD.map φ) ⟨?_, ?_⟩).1
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    conv_rhs => rw [← modByMonic_add_div (p t) D]
    rw [Polynomial.map_add, Polynomial.map_mul]
    ring
  · rw [degree_map]
    have hbot : (⊥ : WithBot ℕ) < D.degree := WithBot.bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hD.ne_zero)
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hbot).2 fun t _ ↦ ?_)
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
    rw [zero_add, degree_map]
    exact degree_modByMonic_lt _ hD

theorem rd_liftV (φ : Vec B32 R) (hm : φ.1.Monic) :
    (N2 bFmt).rd (TermP1.liftV bFmt φ).1 (TermP1.liftV bFmt φ).2 = liftT bFmt (fun u ↦ φ.2 u /ₘ φ.1) := by
  funext u
  exact sum_divByMonic_map' (algebraMap B32 E2) univ bFmt (fun t => φ.2 (u,t)) hm

structure Ctx where
  w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)
  σ : E2
  s : Fin (303 + 1) → E2
  v : List E2

variable (X : Ctx)


def Ctx.Bad (cs : List (ℕ × ℕ × Word)) (φ : Vec B32 R) : Prop :=
  φ.1.Monic ∧ nrm 545 φ ≤ 3 ∧ (N2 bFmt).nm ((V2 bFmt).word cs) X.s X.v = some (TermP1.liftV bFmt φ) ∧
    X.w.1 = 12 ∧ Unfolded.rowClaim X.w.2 (fun i ↦ φ.2 i /ₘ φ.1) ≠ X.σ

open Classical in

noncomputable def Ctx.nphi (cs : List (ℕ × ℕ × Word)) : Option (Vec B32 R) :=
  if h : ∃ φ, X.Bad cs φ then some h.choose else none

variable {X}

theorem Ctx.nphi_bad {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 R} (h : X.nphi cs = some φ) : X.Bad cs φ := by
  unfold Ctx.nphi at h
  split_ifs at h with hb
  · cases h; exact hb.choose_spec

theorem Ctx.nphi_of_bad {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 R} (h : X.Bad cs φ) : X.nphi cs = some φ := by
  have hb : ∃ φ, X.Bad cs φ := ⟨φ, h⟩
  unfold Ctx.nphi
  rw [dif_pos hb]
  congr 1
  have h1 := hb.choose_spec.2.2.1
  rw [h.2.2.1, Option.some.injEq] at h1
  exact TermP1.liftV_injective bFmt h1.symm

theorem Ctx.nphi_monic {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 R} (h : X.nphi cs = some φ) : φ.1.Monic :=
  (X.nphi_bad h).1

variable (X)


noncomputable def Ctx.tab (_X : Ctx) (φ : Vec B32 R) : ℕ → E2 := tabU (fun i ↦ φ.2 i /ₘ φ.1)


noncomputable def Ctx.wt : ℕ → E2 := wtE X.w.2


def RInv (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ ∀ φ, X.nphi cs = some φ → st.1 ≠ tsum st.2 (X.tab φ) X.wt


def newS (m : List E2) (st : E2 × List E2) (r : E2) : E2 := m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0


def GoodR (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (m : List E2) (u : Fin (0 + 1) → E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ ∀ φ, X.nphi cs = some φ → newS m st (u 0) ≠ tsum (st.2 ++ [u 0]) (X.tab φ) X.wt

theorem fin1_ext {u u' : Fin (0 + 1) → E2} (h : u 0 = u' 0) : u = u' := by
  funext i; rw [show i = 0 from Fin.ext (by omega)]; exact h

open Classical in
theorem round_esc (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (m : List E2) (hl : st.2.length < 17)
    (cs : List (ℕ × ℕ × Word)) (hI : RInv X J st cs) :
    grpTE E2 (2 ^ 62) 0 (fun u ↦ ¬ GoodR X J st m u cs) ≤ thrP (2 ^ 62) * ((2 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpTE_eq, show (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1) = Fintype.card E2 from pow_one _]
  gcongr
  obtain ⟨hJ, hR⟩ := hI
  rcases hφ : X.nphi cs with _ | φ
  · have : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodR X J st m u cs) = ∅ := by
      refine filter_false_of_mem fun u _ ↦ ?_
      exact not_not.2 ⟨hJ, fun φ h ↦ by rw [hφ] at h; cases h⟩
    rw [this, card_empty]; norm_num
  · set q := qpoly st.2 (X.tab φ) X.wt
    have hσ : st.1 ≠ q.eval 0 + q.eval 1 := by rw [qpoly_sum _ _ _ hl]; exact hR φ hφ
    have hb := card_round_bad st.1 (m.getD 0 0) (m.getD 1 0) q (natDegree_qpoly _ _ _) hσ
    have hle : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodR X J st m u cs).card ≤
        (univ.filter fun r : E2 ↦ m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0 = q.eval r).card := by
      refine card_le_card_of_injOn (fun u ↦ u 0) (fun u hu ↦ ?_) (fun u _ u' _ h ↦ fin1_ext h)
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, GoodR, not_and, not_forall,
        not_not] at hu ⊢
      obtain ⟨φ', hφ', he⟩ := hu hJ
      rw [hφ, Option.some.injEq] at hφ'
      subst hφ'
      rw [qpoly_eval _ _ _ _ hl]
      exact he
    exact_mod_cast hle.trans hb




noncomputable def readsA (Inv : List (ℕ × ℕ × Word) → Prop) (k : ℕ) :
    ASpecFam (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εIB_enn :=
  ASpecFam.ofNoQuery (noQuery_readFs_chalE2 k) (reach_noGrind_zero (noGrind_readFs_chalE2 k))
    ((readFsSpec chalE2 (Inv := Inv) (T := 0) bot_le bot_le k).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by split_ifs <;> simp) le_rfl)


noncomputable def readsL (Inv : List (ℕ × ℕ × Word) → Prop) : (k : ℕ) →
    ASpecFam (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun xs h ↦ Inv (commits h) ∧ xs.length = k) εIB_enn
  | 0 => (ASpecFam.ret (Post := fun (xs : List E2) h ↦ Inv (commits h) ∧ xs.length = 0) []).mono
      (fun _ hp ↦ ⟨hp, rfl⟩) (fun _ _ h ↦ h) le_rfl
  | k + 1 => (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
      (readFSpec chalE2 (Inv := Inv) (T := 0) bot_le)).bind' fun x ↦
      (readsL Inv k).bind' fun xs ↦
        (ASpecFam.ret (Post := fun (ys : List E2) h ↦ Inv (commits h) ∧ ys.length = k + 1) (x :: xs)).mono
          (fun _ hp ↦ ⟨hp.1, by simp [hp.2]⟩) (fun _ _ h ↦ h) le_rfl


noncomputable def grpA (T : ℕ) (hT : T ≤ 2 ^ 64) (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (0 + 1) → E2) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞) (he : e ≤ εIB_enn)
    (hesc : ∀ cs, Inv cs → grpTE E2 T 0 (fun u ↦ ¬ Good u cs) ≤ e) :
    ASpecFam (chalE2T.grpT T 0) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) εIB_enn :=
  (ASpecFam.ofNoQuery (noQuery_grp6T T 0) (reach_noGrind_zero (noGrind_grp6T T 0))
    (chalE2T.grpSpecT T 0 hT Inv Good e (lt_of_le_of_lt he εIB_lt_one) hesc)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) he



noncomputable def roundA (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hl : st.2.length < 17) :
    ASpecFam (roundD st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = st.2.length + 1) εIB_enn := by
  unfold roundD
  refine (readsA (RInv X J st) 2).bind' fun m ↦ ?_
  refine (grpA (2 ^ 62) (by norm_num) (RInv X J st) (GoodR X J st m) _ round_esc_le
    (round_esc X J st m hl)).bind' fun rv ↦ ?_
  exact (ASpecFam.ret (Post := fun (st' : E2 × List E2) h ↦ RInv X J st' (commits h) ∧
      st'.2.length = st.2.length + 1) _).mono
    (fun _ hp ↦ ⟨⟨hp.1, fun φ hφ ↦ hp.2 φ hφ⟩, by simp⟩) (fun _ _ h ↦ h) le_rfl

noncomputable def roundsA (J : List (ℕ × ℕ × Word) → Prop) : (k : ℕ) → (st : E2 × List E2) →
    st.2.length + k = 11 →
    ASpecFam (roundsD k st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = 11) εIB_enn
  | 0, st, hl => (ASpecFam.ret (Post := fun (st' : E2 × List E2) h ↦ RInv X J st' (commits h) ∧
      st'.2.length = 11) st).mono (fun _ hp ↦ ⟨hp, by omega⟩) (fun _ _ h ↦ h) le_rfl
  | k + 1, st, hl => (roundA X J st (by omega)).bind' fun st' ↦
      if hst : st'.2.length = st.2.length + 1 then
        (roundsA J k st' (by omega)).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ (hst hp.2).elim) (fun _ _ h ↦ h) le_rfl

end Lvm6.Whir.PQ.Wide17

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal
open Lvm6.Whir.PQ.BLD (bFmt)

variable (X : Ctx)

theorem tsum_nil (f w : ℕ → E2) : tsum [] f w = ∑ b ∈ range (2 ^ 17), f b * w b := rfl

theorem tsum_11 (rs : List E2) (hl : rs.length = 11) (f w : ℕ → E2) :
    tsum rs f w = ∑ c ∈ range 64, ftab rs f c * ftab rs w c := by
  rw [tsum, hl]; rfl


def Inv2 (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (cs : List (ℕ × ℕ × Word)) :
    Prop :=
  J cs ∧ st.2.length = 11 ∧ ∀ φ (hφ : X.nphi cs = some φ),
    Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv st.2 j)) ≠ 0


def GoodZ (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (u : Fin (0 + 1) → E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 11 ∧ ∀ φ (hφ : X.nphi cs = some φ), (u 0).im ≠ 0 →
    (Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv st.2 j))).eval (cE * u 0) ≠ 0


def Inv3 (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (ζ : E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 11 ∧ ζ.im ≠ 0 ∧ ∀ φ (hφ : X.nphi cs = some φ),
    (Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv st.2 j))).eval (cE * ζ) ≠ 0


def CorePost (J : List (ℕ × ℕ × Word) → Prop) (o : OutD) (h₀ : List Ev) : Prop :=
  J (commits h₀) ∧ admD o ∧ ∀ D P, (N2 bFmt).nm ((V2 bFmt).word (commits h₀)) X.s X.v = some (D, P) →
    X.w.1 = 12 → Unfolded.unpackClaim (m := 5) X.w ((N2 bFmt).rd D P) ≠ X.σ → ¬ TermP1.ClFD bFmt o D P

theorem check_step (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2)
    (cs : List (ℕ × ℕ × Word)) (hI : RInv X J st cs ∧ st.2.length = 11)
    (hc : st.1 = ∑ c ∈ range 35, TermP1.wTil11 X.w.2 st.2 c * hv.getD c 0) : Inv2 X J st hv cs := by
  obtain ⟨⟨hJ, hR⟩, hl⟩ := hI
  refine ⟨hJ, hl, fun φ hφ hΨ ↦ hR φ hφ ?_⟩
  rw [tsum_11 _ hl, hc]
  have pad : ∑ c ∈ range 35, TermP1.wTil11 X.w.2 st.2 c * hv.getD c 0 =
      ∑ c ∈ range 64, TermP1.wTil11 X.w.2 st.2 c * (if c < 35 then hv.getD c 0 else 0) := by
    rw [← sum_subset (s₁ := range 35) (s₂ := range 64) (range_mono (by decide))
      (fun x _ hx ↦ by simp [show ¬ x < 35 from by simpa using hx])]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
  rw [pad]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [show ftab st.2 (X.tab φ) c = ftab st.2 (tabU fun i ↦ φ.2 i /ₘ φ.1) c from rfl,
    core_psi_11 φ _ hv st.2 hl hΨ (mem_range.mp hc), ftab_eq, hl, mul_comm]
  rfl

open Classical in
theorem zeta_esc (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2)
    (cs : List (ℕ × ℕ × Word)) (hI : Inv2 X J st hv cs) :
    grpTE E2 (2 ^ 58) 0 (fun u ↦ ¬ GoodZ X J st hv u cs) ≤
      thrP (2 ^ 58) * ((37 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpTE_eq, show (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1) = Fintype.card E2 from pow_one _]
  gcongr
  obtain ⟨hJ, hl, hΨ⟩ := hI
  rcases hφ : X.nphi cs with _ | φ
  · have : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodZ X J st hv u cs) = ∅ := by
      refine filter_false_of_mem fun u _ ↦ ?_
      exact not_not.2 ⟨hJ, hl, fun φ h ↦ by rw [hφ] at h; cases h⟩
    rw [this, card_empty]; norm_num
  · have hm := Ctx.nphi_monic hφ
    have hn := (X.nphi_bad hφ).2.1
    have hle : (univ.filter fun u : Fin (0 + 1) → E2 ↦ ¬ GoodZ X J st hv u cs).card ≤
        (bfBad splitD hm (hP hv) (fun j ↦ C (yv st.2 j))).card := by
      refine card_le_card_of_injOn (fun u ↦ cE * u 0) (fun u hu ↦ ?_)
        (fun u _ u' _ h ↦ fin1_ext (mul_left_cancel₀ TermP1.cE_ne_zero h))
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, GoodZ, not_and, not_forall,
        not_not] at hu
      obtain ⟨φ', hφ', hζ, he⟩ := hu hJ hl
      rw [hφ, Option.some.injEq] at hφ'
      subst hφ'
      simp only [bfBad, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨TermP1.zeta'_im (o := ⟨[], [], u 0, []⟩) hζ, he⟩
    have hb := card_bfBad_le (d := 545) (r₀ := 3) (e := 0) splitD hm hn (h := hP hv)
      (y := fun j ↦ C (yv st.2 j)) (fun j ↦ by simp) (hΨ φ hφ)
    have h15 := natDegree_hP hv
    have : 3 + max (hP hv).natDegree (0 + 545 / 16) ≤ 37 := by
      rw [show 0 + 545 / 16 = 34 by norm_num, max_eq_right h15]
    exact_mod_cast hle.trans (hb.trans this)

theorem final_step (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (ζ : E2) (V : List E2)
    (h₀ : List Ev) (h3 : Inv3 X J st hv ζ (commits h₀)) (hV : V.length = 15) (hr : TermP1.midProd st.2 ≠ 0) :
    CorePost X J ⟨st.2, hv, ζ, V ++ [TermP1.implied st.2 hv V ζ]⟩ h₀ := by
  obtain ⟨hJ, hl, hζ, hΨ⟩ := h3
  refine ⟨hJ, hζ, fun D P hnm hw hden ↦ ?_⟩
  obtain ⟨φs, φ, hG, rfl, hn, hlift⟩ := nmD_some bFmt hnm
  have hm : φ.1.Monic := (hG.1 φ rfl).1.1
  have hD' : D = (TermP1.liftV bFmt φ).1 := by rw [hlift]
  have hP' : P = (TermP1.liftV bFmt φ).2 := by rw [hlift]
  subst hD' hP'
  have hbad : X.Bad (commits h₀) φ := by
    refine ⟨hm, hn, hnm, hw, ?_⟩

    rw [rd_liftV φ hm] at hden
    exact (Unfolded.unpack_lift (m := 5) X.w (fun i ↦ φ.2 i /ₘ φ.1)) ▸ hden
  have hφ := Ctx.nphi_of_bad hbad
  exact not_ClFD bFmt φ hm st.2 hv V ζ hl hV hr hζ (hΨ φ hφ)


noncomputable def innerCore (J : List (ℕ × ℕ × Word) → Prop) :
    ASpecFam (TermP1.innerD X.w X.σ X.s X.v) (fun h ↦ RInv X J (X.σ, []) (commits h)) (CorePost X J) εIB_enn := by
  unfold TermP1.innerD
  refine (roundsA X J 11 (X.σ, []) rfl).bind' fun st ↦ ?_
  refine (readsA (fun cs ↦ RInv X J st cs ∧ st.2.length = 11) 35).bind' fun hv ↦ ?_
  refine (ASpecFam.require (Post := fun _ h ↦ Inv2 X J st hv (commits h))
    fun h₀ hp hc ↦ check_step X J st hv _ hp hc).bind' fun _ ↦ ?_
  refine (grpA (2 ^ 58) (by norm_num) (Inv2 X J st hv) (GoodZ X J st hv) _ zeta17
    (zeta_esc X J st hv)).bind' fun zv ↦ ?_
  refine (ASpecFam.require (Post := fun _ h ↦ Inv3 X J st hv (gv (k := 1) zv 0) (commits h))
    fun h₀ hp hc ↦ ⟨hp.1, hp.2.1, hc, fun φ hφ ↦ hp.2.2 φ hφ hc⟩).bind' fun _ ↦ ?_
  refine (readsL (Inv3 X J st hv (gv (k := 1) zv 0)) 15).bind' fun V ↦ ?_
  refine (ASpecFam.require (Post := fun _ h ↦ Inv3 X J st hv (gv (k := 1) zv 0) (commits h) ∧ V.length = 15 ∧
    TermP1.midProd st.2 ≠ 0) fun h₀ hp hc ↦ ⟨hp.1, hp.2, hc⟩).bind' fun _ ↦ ?_
  exact (ASpecFam.ret (Post := CorePost X J) _).mono
    (fun h₀ hp ↦ final_step X J st hv _ V h₀ hp.1 hp.2.1 hp.2.2) (fun _ _ h ↦ h) le_rfl

theorem start_inv (J : List (ℕ × ℕ × Word) → Prop) (cs : List (ℕ × ℕ × Word)) (hJ : J cs) :
    RInv X J (X.σ, []) cs := by
  refine ⟨hJ, fun φ hφ ↦ ?_⟩
  have hb := X.nphi_bad hφ
  intro he
  apply hb.2.2.2.2
  rw [denE_tab]
  simp only at he
  rw [he, tsum_nil]
  exact sum_congr rfl fun b _ ↦ mul_comm _ _

end Lvm6.Whir.PQ.Wide17

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Wide17

open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal
open Lvm6.Whir.PQ.BLD (bFmt)


theorem innerASpec_V2_le {εmax : ℝ≥0∞} (hε : εIB_enn ≤ εmax) (h2 : ℕ) :
    Unfolded.InnerASpec (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) εmax (V2 bFmt) h2 := by
  intro w σ s v hw
  let X : Ctx := ⟨w, σ, s, v⟩
  let J : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = (V2 bFmt).i + 1 ∧
    (∃ wd0 Wc, cs[(V2 bFmt).i]? = some (h2, wd0, Wc)) ∧ SmpGood (V2 bFmt).N ((V2 bFmt).word cs) s ∧
    Unfolded.PinViol (V2 bFmt).N ((V2 bFmt).word cs) s v (Unfolded.unpackClaim (m := 5) w) σ
  exact ⟨(innerCore X J).mono (fun h hp ↦ start_inv X J (commits h) hp)
    (fun o h hp ↦ ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.2.1,
      fun D P hnm ↦ hp.2.2 D P hnm hw.1 (hp.1.2.2.2 D P hnm)⟩) hε⟩


theorem innerASpecU_V2_le {εmax : ℝ≥0∞} (hε : εIB_enn ≤ εmax) (h2 : ℕ) :
    Unfolded.InnerASpecU (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) εmax (V2 bFmt) h2 := by
  intro w σ s v Nl
  let X : Ctx := ⟨w, σ, s, v⟩
  let J : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = (V2 bFmt).i + 1 ∧
    (∃ wd0 Wc, cs[(V2 bFmt).i]? = some (h2, wd0, Wc))
  exact ⟨((innerCore X J).frameAll (fun h ↦ Nl ≤ h.length)
    (fun h l hh ↦ le_trans hh (by simp))).mono
    (fun h hp ↦ ⟨start_inv X J (commits h) ⟨hp.1, hp.2.1⟩, hp.2.2.ge⟩)
    (fun o h hp ↦ ⟨hp.1.1.1, hp.1.1.2, hp.2, hp.1.2.1, fun hw D P hnm hcl ↦ by
      by_contra hne
      exact hp.1.2.2 D P hnm hw.1 hne hcl⟩) hε⟩


theorem innerASpec_V2 : Unfolded.InnerASpec (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) εIB_enn (V2 bFmt) 22 :=
  innerASpec_V2_le le_rfl 22


theorem innerASpecU_V2 : Unfolded.InnerASpecU (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) εIB_enn (V2 bFmt) 22 :=
  innerASpecU_V2_le le_rfl 22

end Lvm6.Whir.PQ.Wide17

namespace Lvm6.Whir.PQ.Wide17
open Lvm6.Whir.PQ.BLD (bFmt)
theorem certifiedTerminal : Unfolded.FinOKPQ (h := 22) (WI := Lvm6.Subfield32.Deployed.WtE)
    (@Unfolded.projected) Lvm6.Params17BS.εIB_enn (TermP1.V2 bFmt) :=
  TermP1.finOK_V2 bFmt innerASpec_V2 innerASpecU_V2 TermP1.finHX_holds
end Lvm6.Whir.PQ.Wide17

end
section
namespace Lvm6.Whir.PQ.Int
open Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ.X13 Lvm.X
def layD := wideLay 742
def sBD := wideScratch
def x2PD := x2P layD 1288 64 549 sBD
theorem x2Price : cost x2PD 0 = 267256940971 ∧ sizeIR x2PD = 52390 := priceP1
theorem x2StepF_D (I : Array RecursionFast.Word) (nO : ℕ) :
    X2StepF I x2PD layD.L2 549 nO layD.lo (TermP1.V2 bFmt) (In2PQ (TermP1.V2 bFmt) layD) :=
  x2StepF_x2P I layD 549 nO sBD (TermP1.V2 bFmt) rfl (by change 545 + 3 ≤ 549; decide) layoutP1
theorem x2StepF_P2 (I : Array RecursionFast.Word) (nO : ℕ) :
    X2StepF I (x2P (wideLay 769) 1361 64 595 sBD) (wideLay 769).L2 595 nO (wideLay 769).lo
      (TermP2.V2 bFmt) (In2PQ (TermP2.V2 bFmt) (wideLay 769)) :=
  x2StepF_x2P I (wideLay 769) 595 nO sBD (TermP2.V2 bFmt) rfl (by change 591 + 3 ≤ 595; decide) layoutP2
end Lvm6.Whir.PQ.Int
section

/-!
# CN-BLD: `bFmt.coord 0` is FORMAT's (and `pq2.rs`'s) `τ`

`pq2.rs:56`: `tau(e) = bk(coords(e.c0).0)`, i.e. `expand(lo32(contract(e.c0)))`. In Lean `contract` is the
leader's `decode` on the word's bits (`decode_point`), `expand` is `point`. **`tau_fmt`**:
`bFmt.coord 0 e = point (decode (e.re's bits) mod 2^32)`.

The fact behind it is FORMAT §0's `BASIS[32 + i] = x·BASIS[i]` (`coordinates_x`, kernel-checked on the words),
which gives `point (2^32·h + l) = point l + x·point h` (`point_split`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open LeanVM.Parameters Module Lvm6.PQFields Lvm6.Subfield32

/-- **FORMAT §0's `BASIS[32 + i] = x·BASIS[i]`** on the machine words. -/
theorem coordinates_x : ∀ i : Fin 32, Lvm.FK.x * (⟨(coordinates[i.val]!).toUInt64⟩ : Lvm.FK) =
    ⟨(coordinates[32 + i.val]!).toUInt64⟩ := by
  decide +kernel

theorem ofBits_eq_toBF64 (c : ℕ) : K.ofBits c = Lvm.FK.toBF64 ⟨c.toUInt64⟩ := rfl

/-- `point (2^(32+i)) = x·point (2^i)`. -/
theorem point_two_pow_32 (i : ℕ) (hi : i < 32) : point (2 ^ (32 + i)) = xK * point (2 ^ i) := by
  have e1 : point (2 ^ i) = K.ofBits (coordinates[i]!) := by
    rw [point, coordinates_exact ⟨i, by omega⟩]
  have e2 : point (2 ^ (32 + i)) = K.ofBits (coordinates[32 + i]!) := by
    rw [point, coordinates_exact ⟨32 + i, by omega⟩]
  rw [e1, e2, ofBits_eq_toBF64, ofBits_eq_toBF64, xK, ← Lvm.FK.toBF64_mul]
  exact congrArg Lvm.FK.toBF64 (coordinates_x ⟨i, hi⟩).symm

/-- **`point (2^32·h + l) = point l + x·point h`** for `l < 2^32`, `h < 2^32`. -/
theorem point_split : ∀ n ≤ 32, ∀ h < 2 ^ n, ∀ l < 2 ^ 32, point (2 ^ 32 * h + l) = point l + xK * point h := by
  intro n
  induction n with
  | zero =>
    intro _ h hh l _
    obtain rfl : h = 0 := by simpa using hh
    simp
  | succ n ih =>
    intro hn h hh l hl
    by_cases hlt : h < 2 ^ n
    · exact ih (by omega) h hlt l hl
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have hu : u < 2 ^ n := by rw [pow_succ] at hh; omega
    have hb : 2 ^ 32 * u + l < 2 ^ (32 + n) := by
      rw [pow_add]
      have : 2 ^ 32 * (u + 1) ≤ 2 ^ 32 * 2 ^ n := Nat.mul_le_mul_left _ hu
      rw [mul_add, mul_one] at this
      omega
    have e : 2 ^ 32 * (2 ^ n + u) + l = 2 ^ (32 + n) + (2 ^ 32 * u + l) := by rw [pow_add]; ring
    rw [e, LeanVM.Protocol.Whir.two_pow_add_eq_xor hb, point_xor, ih (by omega) u hu l hl,
      LeanVM.Protocol.Whir.two_pow_add_eq_xor hu, point_xor, point_two_pow_32 n (by omega)]
    ring

/-- `point ∘ decode` is the identity on words: every `k ∈ K` is `point` of its code. -/
theorem point_decode (k : K) : point (decode k.toBitVec.toNat) = k := by
  rw [point, encode_decode]
  show BF64.ofBitVec (BitVec.ofNat 64 k.toBitVec.toNat) = k
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem decode_lt (k : K) : decode k.toBitVec.toNat < 2 ^ 64 :=
  change_bounded (fun s hs ↦ gates_good s (List.mem_reverse.mp hs)) k.toBitVec.isLt

/-- `point v ∈ B32` for `v < 2^32`, as an element of `B32`. -/
noncomputable def ptK (v : ℕ) (hv : v < 2 ^ 32) : B32 := ⟨algebraMap K E2 (point v), point_mem_B32 hv⟩

/-- The four raw halves of `e`: `lo32, hi32` of `contract(re)`, then of `contract(im)`. -/
def codeHalf (e : E2) (t : Fin 4) : ℕ :=
  (if (t : ℕ) < 2 then decode e.re.toBitVec.toNat else decode e.im.toBitVec.toNat) / 2 ^ (32 * ((t : ℕ) % 2)) %
    2 ^ 32

theorem codeHalf_lt (e : E2) (t : Fin 4) : codeHalf e t < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

/-- **All four `bFmt` coordinates are expanded raw halves** (FORMAT §0): coordinate `t` of `e` is
`point (codeHalf e t)`. -/
theorem bFmt_coord_code (e : E2) (t : Fin 4) :
    ((bFmt.coord t e : B32) : E2) = algebraMap K E2 (point (codeHalf e t)) := by
  set c := decode e.re.toBitVec.toNat
  set c' := decode e.im.toBitVec.toNat
  have hc := decode_lt e.re
  have hc' := decode_lt e.im
  have hre : point (2 ^ 32 * (c / 2 ^ 32) + c % 2 ^ 32) = e.re := by
    rw [Nat.div_add_mod]; exact point_decode e.re
  have him : point (2 ^ 32 * (c' / 2 ^ 32) + c' % 2 ^ 32) = e.im := by
    rw [Nat.div_add_mod]; exact point_decode e.im
  have l1 : c % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h1 : c / 2 ^ 32 < 2 ^ 32 := by omega
  have l2 : c' % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : c' / 2 ^ 32 < 2 ^ 32 := by omega
  rw [point_split 32 le_rfl _ h1 _ l1] at hre
  rw [point_split 32 le_rfl _ h2 _ l2] at him
  have key : e = ((ptK _ l1 : B32) : E2) + ((ptK _ h1 : B32) : E2) * xE + ((ptK _ l2 : B32) : E2) * omega +
      ((ptK _ h2 : B32) : E2) * (xE * omega) := by
    conv_lhs => rw [eq_re_add_im e, ← hre, ← him]
    simp only [ptK, xE, map_add, map_mul]
    ring
  have := bFmt_repr ![ptK _ l1, ptK _ h1, ptK _ l2, ptK _ h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at this
  rw [Basis.coord_apply]
  conv_lhs => rw [key, this]
  have hm : c / 2 ^ 32 % 2 ^ 32 = c / 2 ^ 32 := Nat.mod_eq_of_lt h1
  have hm' : c' / 2 ^ 32 % 2 ^ 32 = c' / 2 ^ 32 := Nat.mod_eq_of_lt h2
  have q0 : codeHalf e 0 = c % 2 ^ 32 := by simp [codeHalf, c]
  have q1 : codeHalf e 1 = c / 2 ^ 32 := by
    show (if ((1 : Fin 4) : ℕ) < 2 then c else c') / 2 ^ (32 * (((1 : Fin 4) : ℕ) % 2)) % 2 ^ 32 = _
    rw [if_pos (by decide), show 32 * (((1 : Fin 4) : ℕ) % 2) = 32 from rfl]
    exact hm
  have q2 : codeHalf e 2 = c' % 2 ^ 32 := by simp [codeHalf, c']
  have q3 : codeHalf e 3 = c' / 2 ^ 32 := by
    show (if ((3 : Fin 4) : ℕ) < 2 then c else c') / 2 ^ (32 * (((3 : Fin 4) : ℕ) % 2)) % 2 ^ 32 = _
    rw [if_neg (by decide), show 32 * (((3 : Fin 4) : ℕ) % 2) = 32 from rfl]
    exact hm'
  fin_cases t
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q0).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q1).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q2).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q3).symm

/-- **`τ = bFmt.coord 0` is `pq2.rs`'s `tau`**: `expand(lo32(contract(e.c0)))`. -/
theorem tau_fmt (e : E2) :
    ((bFmt.coord 0 e : B32) : E2) = algebraMap K E2 (point (decode e.re.toBitVec.toNat % 2 ^ 32)) := by
  rw [bFmt_coord_code]
  simp [codeHalf]

end Lvm6.Whir.PQ.BLD


end

end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.TermP1
open LeanVM.Protocol.Compile (Ev)
noncomputable def xiC (s : Fin (303 + 1) → E2) (t : Fin 152) : E2 :=
  if (s (ixi t)).im ≠ 0 then s (ixi t) else omega


def alC (s : Fin (303 + 1) → E2) (t : Fin 152) : E2 := s (ixa t)


def SE (G : (Fin (0 + 5) → Bool) → E2) (α : E2) : E2 := ∑ u, α ^ Wide.idx u * G u



noncomputable def LrE (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (G : (Fin (0+5) → Bool) → E2) : E2 :=
  ∑ i : Wide.Row128, ((b.repr (G i.1) i.2 : B32) : E2) * TermP1.y1 bo i

noncomputable def VpolE (bo : OutD) : E2[X] :=
  ∑ u : Fin 16, C (bo.V.getD u 0) * (novelB u).map (algebraMap B32 E2)


noncomputable def WpolE (bo : OutD) (γ : Fin (167 + 1) → E2) : E2[X] := (gam0 γ * VpolE bo) %ₘ Nz (zeta' bo)


noncomputable def NhatE (bo : OutD) (x : E2) : E2 := ((WhB 4).map (algebraMap B32 E2)).eval x + bo.ζ


noncomputable def GE (b : Module.Basis (Fin 4) B32 E2) (G : (Fin (0 + 5) → Bool) → E2) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2) (x : E2) : E2 :=
  (∑ t : Fin 152, γ ⟨t, by omega⟩ * (SE G (alC s t) + v.getD t 0) / (x + xiC s t)) +
    ((gam0 γ).eval x * LrE b bo G + (WpolE bo γ).eval x) / NhatE bo x


def QwClosed : Prop :=
  ∀ (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (167 + 1) → E2)
    (x : Fin (2 ^ 22)), admD bo →
    qwD bFmt g s v bo γ x =
      ((bFmt.coord 0 (GE bFmt (fun u ↦ g u x) s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x))) : B32) : E2)




def RespCoord : Prop :=
  ∀ (rv : List E2) (c : ℕ), c < 546 →
    ((ptB (codeAt rv c) : B32) : E2) =
      algebraMap K E2 (Lvm6.Subfield32.point
        ((rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ (32 * (c % 2)) % 2 ^ 32))

end Lvm6.Whir.PQ.BLD
namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.TermP1 ProjQuotientTest


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem top_eq {N p D : E2[X]} {x : E2} (hN : N.Monic) (hd : N.natDegree = 16) (hx : N.eval x ≠ 0)
    (hpd : N ∣ (C x - X) * p - D) (g0 : E2[X]) :
    ((g0 * p) %ₘ N).coeff 15 = ((g0 * D) %ₘ N).eval x / N.eval x := by
  set R := (g0 * p) %ₘ N with hR
  set A := (g0 * D) %ₘ N with hA
  have e1 := modByMonic_add_div (g0 * p) N
  have e2 := modByMonic_add_div (g0 * D) N
  have hdvd : N ∣ (C x - X) * R - A := by
    have : (C x - X) * R - A = g0 * ((C x - X) * p - D) - N * ((C x - X) * ((g0 * p) /ₘ N) - (g0 * D) /ₘ N) := by
      linear_combination (C x - X) * e1 - e2
    rw [this]
    exact (dvd_mul_of_dvd_right hpd g0).sub (dvd_mul_right N _)
  obtain ⟨c, hc⟩ := hdvd
  have hRd : R.natDegree ≤ 15 := by
    have := degree_modByMonic_lt (g0 * p) hN
    rw [degree_eq_natDegree hN.ne_zero, hd] at this
    by_cases h0 : R = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hAd : A.natDegree ≤ 15 := by
    have := degree_modByMonic_lt (g0 * D) hN
    rw [degree_eq_natDegree hN.ne_zero, hd] at this
    by_cases h0 : A = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hL : ((C x - X) * R - A).natDegree ≤ 16 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by omega))
    have : (C x - X : E2[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega
  have hcC : c = C (c.coeff 0) := by
    by_cases hc0 : c = 0
    · rw [hc0]; simp
    · have := natDegree_mul hN.ne_zero hc0
      rw [← hc, hd] at this
      exact eq_C_of_natDegree_eq_zero (by omega)
  have h16 : ((C x - X) * R - A).coeff 16 = (N * c).coeff 16 := by rw [hc]
  have hev : ((C x - X) * R - A).eval x = (N * c).eval x := by rw [hc]
  rw [hcC, coeff_mul_C, show (16 : ℕ) = N.natDegree from hd.symm, hN.coeff_natDegree, one_mul] at h16
  rw [hcC, eval_mul, eval_C] at hev
  rw [eval_sub, eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul, zero_sub] at hev
  have hR16 : R.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hA16 : A.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hd, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, hR16, hA16] at h16
  rw [eq_div_iff hx]
  rw [← h16] at hev
  linear_combination hev


theorem gPre_spec {z : E2} (hz : z.im ≠ 0) (t : E2) : aeval z (gPre z t) = t := by
  unfold gPre
  rw [dif_pos (mem_range_aeval hz)]
  exact (mem_range_aeval hz).choose_spec


theorem Nz_dvd_gen (z : E2) : Nz z ∣ (aeval splitD.sg (minpoly B32 z)).map (algebraMap B32 E2) := by
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this


noncomputable def Vrep (o : OutD) : B32[X] :=
  ∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) * aeval W4B (gPre (zeta' o) (o.V.getD u 0))

theorem basisNovel_coe (u : Fin 16) : ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u := by
  rw [basisNovel, Module.Basis.mk_apply]

variable (b : Module.Basis (Fin 4) B32 E2)


theorem defect_fold (bo : OutD) (u : Wide.Row128 → B32) :
    defect (psD b bo) (vD bo) (1, fun i ↦ C (u i)) =
      Ideal.Quotient.mk _ (∑ i, C (u i) * TermP1.MuD b bo i - Vrep bo) := by
  let f := Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))})
  change (∑ i, C (u i) • f (TermP1.MuD b bo i)) - (1 : B32[X]) • f (Vrep bo) =
    f ((∑ i, C (u i) * TermP1.MuD b bo i) - Vrep bo)
  rw [one_smul, map_sub, map_sum]
  exact congrArg (fun z ↦ z - f (Vrep bo)) (sum_congr rfl fun _ _ ↦ rfl)



theorem quo_fold_rep (bo : OutD) (ha : admD bo) (a : B32) (u : Wide.Row128 → B32) (p : B32[X])
    (hp : Ideal.Quotient.mk _ p = quo (psD b bo) (vD bo) a u) :
    Nz (zeta' bo) ∣ (C (algebraMap B32 E2 a) - X) * p.map (algebraMap B32 E2) -
      (∑ i, C (u i) * TermP1.MuD b bo i - Vrep bo).map (algebraMap B32 E2) := by
  have hg : ∀ v : FoldMod splitD (zeta' bo), (C a - X : B32[X]) • v = 0 → v = 0 :=
    ((P18.bf_gap splitD (zeta'_im ha)).mono (by norm_num)).lin' a
  have hsm := smul_inv hg (defect (psD b bo) (vD bo) (1, fun i ↦ C (u i)))
  change (C a - X : B32[X]) • quo (psD b bo) (vD bo) a u = _ at hsm
  have e : (C a - X : B32[X]) • (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) p) =
      Ideal.Quotient.mk _ ((C a - X) * p) := rfl
  rw [← hp, e, defect_fold, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hsm
  have h2 := (Nz_dvd_gen (zeta' bo)).trans (Polynomial.map_dvd (algebraMap B32 E2) hsm)
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X] at h2


theorem Nz_eval (z : E2) (a : B32) :
    (Nz z).eval (algebraMap B32 E2 a) = algebraMap B32 E2 (W4B.eval a) - z := by
  rw [Nz, eval_sub, eval_C, eval_map, eval₂_at_apply]

theorem Nz_eval_ne {bo : OutD} (ha : admD bo) (a : B32) : (Nz (zeta' bo)).eval (algebraMap B32 E2 a) ≠ 0 := by
  rw [Nz_eval]
  intro h
  have him := congrArg QuadraticAlgebra.im h
  have h0 : (algebraMap B32 E2 (W4B.eval a)).im = 0 := im_of_mem_B32 (W4B.eval a).2
  rw [QuadraticAlgebra.im_sub, h0, QuadraticAlgebra.im_zero, zero_sub,
    neg_eq_zero] at him
  exact zeta'_im ha him

theorem MuD_cong (bo : OutD) (ha : admD bo) (i : Wide.Row128) :
    Nz (zeta' bo) ∣ (TermP1.MuD b bo i).map (algebraMap B32 E2) - C (TermP1.y1 bo i) := by
  have := Nz_dvd (zeta' bo) (gPre (zeta' bo) (TermP1.y1 bo i))
  rwa [gPre_spec (zeta'_im ha)] at this

theorem D_cong (bo : OutD) (ha : admD bo) (u : Wide.Row128 → B32) :
    Nz (zeta' bo) ∣ (∑ i, C (u i) * TermP1.MuD b bo i - Vrep bo).map (algebraMap B32 E2) -
      (C (∑ i, (u i : E2) * TermP1.y1 bo i) - VpolE bo) := by
  have key : (∑ i, C (u i) * TermP1.MuD b bo i - Vrep bo).map (algebraMap B32 E2) -
      (C (∑ i, (u i : E2) * TermP1.y1 bo i) - VpolE bo) =
      ∑ i, C (u i : E2) * ((TermP1.MuD b bo i).map (algebraMap B32 E2) - C (TermP1.y1 bo i)) -
        ∑ w : Fin 16, (novelB w).map (algebraMap B32 E2) *
          ((aeval W4B (gPre (zeta' bo) (bo.V.getD w 0))).map (algebraMap B32 E2) - C (bo.V.getD w 0)) := by
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Vrep,
      basisNovel_coe, VpolE, map_sum, C_mul, mul_sub, sum_sub_distrib]
    have e : ∀ w : Fin 16, (novelB w).map (algebraMap B32 E2) * C (bo.V.getD w 0) =
        C (bo.V.getD w 0) * (novelB w).map (algebraMap B32 E2) := fun w ↦ mul_comm _ _
    have e2 : ∀ i, algebraMap B32 E2 (u i) = (u i : E2) := fun _ ↦ rfl
    simp only [e, e2]
    abel
  rw [key]
  refine (dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (MuD_cong b bo ha i) _).sub
    (dvd_sum fun w _ ↦ dvd_mul_of_dvd_right ?_ _)
  have := Nz_dvd (zeta' bo) (gPre (zeta' bo) (bo.V.getD w 0))
  rwa [gPre_spec (zeta'_im ha)] at this


theorem degree_gam0 (γ : Fin (167 + 1) → E2) : (gam0 γ).degree < 16 := by
  have h := degree_gam0_sub γ 0
  have h0 : gam0 0 = 0 := by simp [gam0]
  rwa [h0, sub_zero] at h

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem A_eq (bo : OutD) (γ : Fin (167 + 1) → E2) (Lr : E2) (Dm : E2[X])
    (h : Nz (zeta' bo) ∣ Dm - (C Lr - VpolE bo)) :
    (gam0 γ * Dm) %ₘ Nz (zeta' bo) = C Lr * gam0 γ - WpolE bo γ := by
  have h' : Nz (zeta' bo) ∣ gam0 γ * Dm - (C Lr * gam0 γ - gam0 γ * VpolE bo) := by
    have e : gam0 γ * Dm - (C Lr * gam0 γ - gam0 γ * VpolE bo) = gam0 γ * (Dm - (C Lr - VpolE bo)) := by ring
    rw [e]; exact dvd_mul_of_dvd_right h _
  rw [modByMonic_congr (Nz_monic _) h', sub_modByMonic, WpolE]
  congr 1
  refine (modByMonic_eq_self_iff (Nz_monic _)).2 ?_
  rw [degree_eq_natDegree (Nz_monic _).ne_zero, natDegree_Nz]
  exact (degree_mul_le _ _).trans_lt (by
    have := degree_gam0 γ
    refine (add_le_add_left (degree_C_le (a := Lr)) _).trans_lt ?_
    rw [add_comm, add_zero]; exact_mod_cast this)


theorem fold_val (bo : OutD) (ha : admD bo) (γ : Fin (167 + 1) → E2) (a : B32) (u : Wide.Row128 → B32) :
    lamQ (zeta' bo) (gam0 γ) (quo (psD b bo) (vD bo) a u) =
      cE * ((C (∑ i, (u i : E2) * TermP1.y1 bo i) * gam0 γ - WpolE bo γ).eval (algebraMap B32 E2 a) /
        (Nz (zeta' bo)).eval (algebraMap B32 E2 a)) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (quo (psD b bo) (vD bo) a u)
  rw [← hp, lamQ_mk]
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [top_eq (Nz_monic _) (natDegree_Nz _) (Nz_eval_ne ha a) (quo_fold_rep b bo ha a u p hp),
    A_eq bo γ _ _ (D_cong b bo ha u)]


theorem coinD_xi (s : Fin (303 + 1) → E2) (t : Fin 152) : ((coinD b s t).1 : E2) = xiC s t := by
  by_cases h : (s (ixi t)).im ≠ 0 <;> simp [coinD, xiC, h, gen0]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem xiC_im (s : Fin (303 + 1) → E2) (t : Fin 152) : (xiC s t).im ≠ 0 := by
  unfold xiC
  split_ifs with h
  · exact h
  · rw [omega_im]; exact one_ne_zero

theorem ring_inverse_pi {n : ℕ} (h : Fin n → E2) (hh : ∀ t, h t ≠ 0) (t : Fin n) :
    Ring.inverse h t = (h t)⁻¹ := by
  have hu : IsUnit h := Pi.isUnit_iff.2 fun t ↦ (hh t).isUnit
  have := congrFun (Ring.inverse_mul_cancel h hu) t
  simp only [Pi.mul_apply, Pi.one_apply] at this
  exact eq_inv_of_mul_eq_one_left this

theorem sub_xiC_ne (s : Fin (303 + 1) → E2) (a : B32) (t : Fin 152) : algebraMap B32 E2 a - xiC s t ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  have h0 : (algebraMap B32 E2 a).im = 0 := im_of_mem_B32 a.2
  rw [QuadraticAlgebra.im_sub, h0, QuadraticAlgebra.im_zero, zero_sub, neg_eq_zero] at him
  exact xiC_im s t him


theorem sample_val (s : Fin (303 + 1) → E2) (v : List E2) (γ : Fin (167 + 1) → E2) (a : B32) (u : Wide.Row128 → B32) :
    rfun γ ((Module.AEval.of B32 (Fin 152 → E2) fun l ↦ (coinD b s l).1.1).symm
      (quo ((TermP1.shortD b).psi (coinD b s)) (ansD b s v) a u)) =
    ∑ t : Fin 152, γ ⟨t, by omega⟩ *
      ((∑ i, (u i : E2) * (b i.2 * alC s t ^ Wide.idx i.1) - v.getD t 0) / (algebraMap B32 E2 a - xiC s t)) := by
  have hg : Gap B32 (Module.AEval B32 (Fin 152 → E2) fun l ↦ (coinD b s l).1.1) 2 :=
    gap_pi fun t ↦ by
      rw [P17a.natDegree_minpoly_of_gen ((TermP1.shortD b).gen t _ (coinD b s t).1.2)]; norm_num
  rw [show (TermP1.shortD b).psi (coinD b s) = fun i ↦ Module.AEval.of B32 (Fin 152 → E2) (fun l ↦ (coinD b s l).1.1)
      (fun l ↦ b i.2 * (coinD b s l).2 ^ Wide.idx i.1) from rfl, ansD, quo_alg hg, LinearEquiv.symm_apply_apply]
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun t _ ↦ congrArg (γ _ * ·) ?_
  have hne : ∀ t, ((algebraMap B32 (Fin 152 → E2) a) - fun l ↦ ((coinD b s l).1 : E2)) t ≠ 0 := fun t ↦ by
    rw [Pi.sub_apply, Pi.algebraMap_apply, coinD_xi]; exact sub_xiC_ne s a t
  rw [Pi.mul_apply, ring_inverse_pi _ hne t, div_eq_mul_inv, Pi.sub_apply,
    show ((algebraMap B32 (Fin 152 → E2) a) - fun l ↦ ((coinD b s l).1 : E2)) t = algebraMap B32 E2 a - xiC s t by
      rw [Pi.sub_apply, Pi.algebraMap_apply, coinD_xi], Finset.sum_apply]
  refine congrArg (· * _) (congrArg (· - _) (sum_congr rfl fun i _ ↦ ?_))
  rw [Pi.smul_apply]; rfl


theorem S_eq (g : Wd E2 (2 ^ 22) (0 + 5)) (x : Fin (2 ^ 22)) (α : E2) :
    ∑ i : Wide.Row128, ((rereadU b g x i : B32) : E2) * (b i.2 * α ^ Wide.idx i.1) = SE (fun u ↦ g u x) α := by
  rw [SE, Fintype.sum_prod_type]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  conv_rhs => rw [leaf_eq_sum b g ℓ x, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Subfield.smul_def, smul_eq_mul, show rereadU b g x (ℓ, j) = rereadW b g (ℓ, j) x from rfl]
  generalize ((rereadW b g (ℓ, j) x : B32) : E2) = c
  generalize b j = d
  generalize α ^ Wide.idx ℓ = e
  ring

theorem Lr_eq (g : Wd E2 (2 ^ 22) (0 + 5)) (x : Fin (2 ^ 22)) (bo : OutD) :
    ∑ i : Wide.Row128, ((rereadU b g x i : B32) : E2) * TermP1.y1 bo i = LrE b bo (fun u ↦ g u x) := by
  rfl

theorem qwD_closed (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2) (x : Fin (2 ^ 22)) (ha : admD bo) :
    qwD b g s v bo γ x =
      ((b.coord 0 (GE b (fun u ↦ g u x) s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x))) : B32) : E2) := by
  have hg1 : Gap B32 (Module.AEval B32 (Fin 152 → E2) fun l ↦ (coinD b s l).1.1) 2 :=
    gap_pi fun t ↦ by
      rw [P17a.natDegree_minpoly_of_gen ((TermP1.shortD b).gen t _ (coinD b s t).1.2)]; norm_num
  have hg2 : Gap B32 (FoldMod splitD (zeta' bo)) 2 := (P18.bf_gap splitD (zeta'_im ha)).mono (by norm_num)
  unfold qwD
  refine congrArg (fun e : B32 ↦ (e : E2)) ?_
  rw [ProjQuotientTest.word, quo_pair hg1 hg2]
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearEquiv.coe_coe]
  rw [sample_val, fold_val b bo ha]
  refine congrArg (b.coord 0) ?_
  set xB := domB 22 (by norm_num) x with hxB
  rw [GE, show algebraMap K E2 (Lvm6.Subfield32.point x) = algebraMap B32 E2 xB from rfl]
  simp only [S_eq b g x]
  rw [Lr_eq b g x bo]
  have hN := Nz_eval_ne ha xB
  rw [Nz_eval, zeta'] at hN ⊢
  have hc : algebraMap B32 E2 (cB 4) = cE := rfl
  have hc0 := cE_ne_zero
  rw [NhatE, eval_map, eval₂_at_apply, WhB, eval_mul, eval_C, map_mul, map_inv₀, hc, eval_sub, eval_mul, eval_C]
  simp only [CharTwo.sub_eq_add] at hN ⊢
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ ↦ (mul_div_assoc _ _ _).symm) ?_
  have hN' : cE⁻¹ * algebraMap B32 E2 (eval xB (vanB 4)) + bo.ζ ≠ 0 := by
    intro h0
    apply hN
    have : algebraMap B32 E2 (eval xB W4B) + cE * bo.ζ = cE * (cE⁻¹ * algebraMap B32 E2 (eval xB (vanB 4)) + bo.ζ) := by
      rw [W4B]; field_simp
    rw [this, h0, mul_zero]
  rw [W4B] at hN ⊢
  field_simp



theorem qwClosed : QwClosed := fun g s v bo γ x ha ↦ qwD_closed bFmt g s v bo γ x ha

theorem codeAt_eq (rv : List E2) (c : ℕ) :
    codeAt rv c = (rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ (32 * (c % 2)) % 2 ^ 32 := by
  unfold codeAt
  split_ifs with h
  · rw [h, mul_zero, pow_zero, Nat.div_one]
  · rw [Nat.mod_two_ne_zero.1 h]


theorem respCoord : RespCoord := fun rv c _ ↦ by
  rw [ptB_coe (by rw [codeAt_eq]; exact Nat.mod_lt _ (by positivity)), codeAt_eq]

end Lvm6.Whir.PQ.BLD


end
section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000
namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset
theorem tw_guardP {α β : Type} {R : ByteArray → β → α → Prop} (c : Prop) [Decidable c] (fc : Bool)
    (hc : c ↔ fc = true) {k : VerifierProgram α} {fk : VF β} (hk : fc = true → Twin R k fk) :
    Twin R (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk h π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none

def smpOKF (sv : List FE2) : Bool := (List.range 152).all fun l => decide ((sv.getD (2 * l) 0).im ≠ 0)

theorem toE2_im_ne_zero (a : FE2) : (FE2.toE2 a).im ≠ 0 ↔ a.im ≠ 0 := by
  show FK.toBF64 a.im ≠ 0 ↔ _
  rw [← FK.toBF64_zero, Ne, FK.toBF64_inj]

theorem smpOKF_eq (sv : List FE2) : Lvm6.Whir.PQ.TermP1.smpOKD (Lvm6.Whir.gv (sv.map FE2.toE2)) = smpOKF sv := by
  unfold Lvm6.Whir.PQ.TermP1.smpOKD smpOKF
  have e : ∀ l : Fin 152, (Lvm6.Whir.gv (k := 303 + 1) (sv.map FE2.toE2) (Lvm6.Whir.PQ.TermP1.ixi l)).im ≠ 0 ↔
      (sv.getD (2 * (l : ℕ)) 0).im ≠ 0 := fun l => by
    show ((sv.map FE2.toE2).getD (2 * (l : ℕ)) 0).im ≠ 0 ↔ _
    rw [← toE2_getD, toE2_im_ne_zero]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro h l hl; exact (e ⟨l, hl⟩).mp (h ⟨l, hl⟩)
  · intro h l; exact (e l).mpr (h l l.isLt)
def bitsN (n b : ℕ) : List E2 := (List.range n).map fun i => if b.testBit i then 1 else 0

theorem bitsN_succ (n b : ℕ) :
    bitsN (n + 1) b = (if b.testBit 0 then 1 else 0) :: bitsN n (b / 2) := by
  unfold bitsN
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.testBit_succ]

theorem eqAt_cons (x : E2) (r : List E2) (b : ℕ) :
    Lvm6.Whir.PQ.CNPD.eqAt (x :: r) b =
      (if b.testBit 0 then x else 1 + x) * Lvm6.Whir.PQ.CNPD.eqAt r (b / 2) := by
  unfold Lvm6.Whir.PQ.CNPD.eqAt
  rw [List.length_cons, prod_range_succ', mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [List.getD_cons_succ, Nat.testBit_succ]

theorem sum_range_two_mul (g : ℕ → E2) : ∀ m : ℕ,
    ∑ b ∈ range (2 * m), g b = ∑ b ∈ range m, (g (2 * b) + g (2 * b + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_two_mul g m,
      sum_range_succ, add_assoc]


theorem mle_MA : ∀ (n : ℕ) (f : List E2 → E2), Lvm6.Whir.MA n f → ∀ r : List E2, r.length = n →
    ∑ b ∈ range (2 ^ n), Lvm6.Whir.PQ.CNPD.eqAt r b * f (bitsN n b) = f r
  | 0, f, _, r, hr => by
    rw [List.length_eq_zero_iff] at hr
    subst hr
    simp [Lvm6.Whir.PQ.CNPD.eqAt, bitsN]
  | n + 1, f, hf, r, hr => by
    obtain ⟨x, r', rfl⟩ : ∃ x r', r = x :: r' := by
      cases r with
      | nil => simp at hr
      | cons x r' => exact ⟨x, r', rfl⟩
    have hr' : r'.length = n := by simpa using hr
    rw [pow_succ, mul_comm, sum_range_two_mul]
    have e0 : ∀ b, Lvm6.Whir.PQ.CNPD.eqAt (x :: r') (2 * b) * f (bitsN (n + 1) (2 * b)) =
        (1 + x) * (Lvm6.Whir.PQ.CNPD.eqAt r' b * f (0 :: bitsN n b)) := fun b => by
      rw [eqAt_cons, bitsN_succ]
      have h0 : (2 * b).testBit 0 = false := by simp [Nat.testBit_zero]
      have h1 : 2 * b / 2 = b := by omega
      rw [h0, h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    have e1 : ∀ b, Lvm6.Whir.PQ.CNPD.eqAt (x :: r') (2 * b + 1) * f (bitsN (n + 1) (2 * b + 1)) =
        x * (Lvm6.Whir.PQ.CNPD.eqAt r' b * f (1 :: bitsN n b)) := fun b => by
      rw [eqAt_cons, bitsN_succ]
      have h0 : (2 * b + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have h1 : (2 * b + 1) / 2 = b := by omega
      rw [h0, h1]
      simp only [↓reduceIte]
      ring
    simp only [e0, e1]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, mle_MA n _ (hf.2 0) r' hr', mle_MA n _ (hf.2 1) r' hr',
      hf.1 x r', CharTwo.sub_eq_add]


theorem wTil_eq (Φ : List E2 → E2) (hΦ : Lvm6.Whir.MA 17 Φ) (r : List E2) (hr : r.length = 17) :
    Lvm6.Whir.PQ.TermP1.wTil17 Φ r = Φ r :=
  mle_MA 17 Φ hΦ r hr

theorem MA_suffix : ∀ (m n : ℕ) (Φ : List E2 → E2), Lvm6.Whir.MA (m + n) Φ →
    ∀ s : List E2, Lvm6.Whir.MA m fun x => Φ (x ++ s)
  | 0, _, _, _, _ => trivial
  | m + 1, n, Φ, hΦ, s => by
    rw [Nat.succ_add] at hΦ
    exact ⟨fun X x => hΦ.1 X (x ++ s), fun X => MA_suffix m n (fun x => Φ (X :: x)) (hΦ.2 X) s⟩

theorem bitsN_add (m n a c : ℕ) (ha : a < 2 ^ m) :
    bitsN (m + n) (a + 2 ^ m * c) = bitsN m a ++ bitsN n c := by
  apply List.ext_getElem
  · simp [bitsN]
  · intro j h1 h2
    have hj : j < m + n := by simpa [bitsN] using h1
    simp only [bitsN, List.getElem_map, List.getElem_range]
    rw [Nat.add_comm a (2 ^ m * c), Nat.testBit_two_pow_mul_add _ ha]
    by_cases h : j < m
    · rw [List.getElem_append_left (by simpa using h), if_pos h]
      simp
    · rw [List.getElem_append_right (by simpa using h), if_neg h]
      simp

theorem wTil11_eq (Φ : List E2 → E2) (hΦ : Lvm6.Whir.MA 17 Φ) (r : List E2) (hr : r.length = 11) (c : ℕ) :
    Lvm6.Whir.PQ.TermP1.wTil11 Φ r c = Φ (r ++ bitsN 6 c) := by
  unfold Lvm6.Whir.PQ.TermP1.wTil11
  have hsum : (∑ a ∈ range (2 ^ 11), Lvm6.Whir.PQ.CNPD.eqAt r a * Φ (Lvm6.Whir.PQ.Unfolded.bits 17 (a + 2 ^ 11 * c))) =
      ∑ a ∈ range (2 ^ 11), Lvm6.Whir.PQ.CNPD.eqAt r a * Φ (bitsN 11 a ++ bitsN 6 c) := by
    refine sum_congr rfl fun a ha => ?_
    rw [show Lvm6.Whir.PQ.Unfolded.bits 17 (a + 2 ^ 11 * c) = bitsN (11 + 6) (a + 2 ^ 11 * c) from rfl,
      bitsN_add 11 6 a c (mem_range.mp ha)]
  rw [hsum]
  exact mle_MA 11 (fun x => Φ (x ++ bitsN 6 c)) (MA_suffix 11 6 Φ hΦ (bitsN 6 c)) r hr

def bitsF (n b : ℕ) : List FE2 := (List.range n).map fun i => if b.testBit i then 1 else 0

theorem bitsF_map (n b : ℕ) : (bitsF n b).map FE2.toE2 = bitsN n b := by
  unfold bitsF bitsN
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [toE2_one', toE2_zero']




def eqAtF (r : List FE2) (b : ℕ) : FE2 :=
  ∏ i ∈ range r.length, if b.testBit i then r.getD i 0 else 1 + r.getD i 0

theorem toE2_eqAtF (r : List FE2) (b : ℕ) :
    FE2.toE2 (eqAtF r b) = Lvm6.Whir.PQ.CNPD.eqAt (r.map FE2.toE2) b := by
  unfold eqAtF Lvm6.Whir.PQ.CNPD.eqAt
  rw [← coe_tE, map_prod, List.length_map]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp only [map_add, map_one, coe_tE, toE2_getD]


def gamF (j : ℕ) : FK := (nwF (kOfNat (2 ^ (4 + j)))).getD 4 0

theorem toBF64_gamF (j : ℕ) : FK.toBF64 (gamF j) = Lvm6.Whir.PQ.CNPD.gam' j := by
  rw [gamF, nwF_spec _ 4 (by norm_num), toBF64_kOfNat]
  rfl


def spanPtF (k v : ℕ) : FE2 := ∑ j ∈ range k, if v.testBit j then FE2.ofK (gamF j) else 0

theorem toE2_spanPtF (k v : ℕ) :
    FE2.toE2 (spanPtF k v) = algebraMap K E2 (Lvm6.Whir.PQ.CNPD.spanPt k v) := by
  unfold spanPtF Lvm6.Whir.PQ.CNPD.spanPt
  rw [← coe_tE, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [coe_tE, toE2_ofK', toBF64_gamF]
  · simp


def PkF (k : ℕ) (y : FE2) : FE2 :=
  (∏ v ∈ range (2 ^ k), (y + spanPtF k v)) * (∏ v ∈ range (2 ^ k), (FE2.ofK (gamF k) + spanPtF k v) : FE2)⁻¹

theorem toE2_PkF (k : ℕ) (y : FE2) : FE2.toE2 (PkF k y) = Lvm6.Whir.PQ.CNPD.Pk k (FE2.toE2 y) := by
  unfold PkF Lvm6.Whir.PQ.CNPD.Pk
  have e1 : FE2.toE2 (∏ v ∈ range (2 ^ k), (y + spanPtF k v)) =
      ∏ v ∈ range (2 ^ k), (FE2.toE2 y + algebraMap K E2 (Lvm6.Whir.PQ.CNPD.spanPt k v)) := by
    rw [← coe_tE, map_prod]
    refine prod_congr rfl fun v _ => ?_
    rw [map_add, coe_tE, toE2_spanPtF]
  have e2 : FE2.toE2 (∏ v ∈ range (2 ^ k), (FE2.ofK (gamF k) + spanPtF k v)) =
      algebraMap K E2 (∏ v ∈ range (2 ^ k), (Lvm6.Whir.PQ.CNPD.gam' k + Lvm6.Whir.PQ.CNPD.spanPt k v)) := by
    rw [← coe_tE, map_prod, map_prod]
    refine prod_congr rfl fun v _ => ?_
    rw [map_add, map_add, coe_tE, toE2_spanPtF, toE2_ofK', toBF64_gamF]
  rw [toE2_mul', FE2.toE2_inv, div_eq_mul_inv, e1, e2]


def XpF (c : ℕ) (y : FE2) : FE2 := ∏ k ∈ range 6, if c.testBit k then PkF k y else 1

theorem toE2_XpF (c : ℕ) (y : FE2) : FE2.toE2 (XpF c y) = Lvm6.Whir.PQ.TermP1.xp6 c (FE2.toE2 y) := by
  unfold XpF Lvm6.Whir.PQ.TermP1.xp6
  rw [← coe_tE, map_prod]
  refine prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [coe_tE, toE2_PkF]
  · simp


def hAtF (h : List FE2) (ζ : FE2) : FE2 := ∑ c ∈ range 35, h.getD c 0 * XpF c ζ

theorem toE2_hAtF (h : List FE2) (ζ : FE2) :
    FE2.toE2 (hAtF h ζ) = Lvm6.Whir.PQ.TermP1.hAt17 (h.map FE2.toE2) (FE2.toE2 ζ) := by
  unfold hAtF Lvm6.Whir.PQ.TermP1.hAt17
  rw [← coe_tE, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_mul]
  simp only [coe_tE, toE2_getD, toE2_XpF]

def r58F (rs : List FE2) : FE2 := rs.getD 7 0 * rs.getD 8 0 * rs.getD 9 0 * rs.getD 10 0

theorem toE2_r58F (rs : List FE2) : FE2.toE2 (r58F rs) = Lvm6.Whir.PQ.TermP1.midProd (rs.map FE2.toE2) := by
  unfold r58F Lvm6.Whir.PQ.TermP1.midProd
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, toE2_mul', toE2_getD]


def v15F (rs h V : List FE2) (ζ : FE2) : FE2 :=
  (hAtF h ζ + ∑ u ∈ range 15, eqAtF ((rs.drop 7).take 4) u * V.getD u 0) * (r58F rs)⁻¹

theorem toE2_v15F (rs h V : List FE2) (ζ : FE2) :
    FE2.toE2 (v15F rs h V ζ) =
      Lvm6.Whir.PQ.TermP1.implied (rs.map FE2.toE2) (h.map FE2.toE2) (V.map FE2.toE2) (FE2.toE2 ζ) := by
  unfold v15F Lvm6.Whir.PQ.TermP1.implied
  rw [toE2_mul', FE2.toE2_inv, div_eq_mul_inv, toE2_r58F, toE2_add', toE2_hAtF, ← coe_tE, map_sum]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul]
  simp only [coe_tE, toE2_eqAtF, toE2_getD, List.map_take, List.map_drop]
theorem toE2_ne_zero (a : FE2) : FE2.toE2 a ≠ 0 ↔ a ≠ 0 := by
  rw [Ne, Ne, ← coe_tE, map_eq_zero_iff tE FE2.toE2_injective]




noncomputable def dSt (st : FE2 × List FE2) : E2 × List E2 := (FE2.toE2 st.1, st.2.map FE2.toE2)


def fRoundD (st : FE2 × List FE2) : VF (FE2 × List FE2) :=
  VF.bind (fE2Reads 2) fun m => VF.bind (fGrpT (2 ^ 62) 0) fun rv =>
    VF.pure (m.getD 0 0 + rv.getD 0 0 * (st.1 + m.getD 1 0) + rv.getD 0 0 * rv.getD 0 0 * m.getD 1 0,
      st.2 ++ [rv.getD 0 0])

theorem tw_roundD (st : FE2 × List FE2) :
    TwinP (fun st' => st'.2.length = st.2.length + 1) dSt (Lvm6.Whir.PQ.CNPD.roundD (dSt st)) (fRoundD st) := by
  unfold Lvm6.Whir.PQ.CNPD.roundD fRoundD
  refine tw_bindG (tw_readFs 2) fun m => tw_bindG (tw_grpT (2 ^ 62) 0) fun rv => twP_pure ?_ (by simp)
  simp only [dSt, Lvm6.Whir.gv, toE2_add', toE2_mul', toE2_getD, List.map_append, List.map_cons, List.map_nil,
    pow_two]
  rfl


def fRoundsD : ℕ → FE2 × List FE2 → VF (FE2 × List FE2)
  | 0, st => VF.pure st
  | k + 1, st => VF.bind (fRoundD st) (fRoundsD k)

theorem tw_roundsD : ∀ (k : ℕ) (st : FE2 × List FE2),
    TwinP (fun st' => st'.2.length = st.2.length + k) dSt (Lvm6.Whir.PQ.CNPD.roundsD k (dSt st))
      (fRoundsD k st)
  | 0, st => twP_pure rfl (by simp)
  | k + 1, st => by
    show TwinP _ _ (Lvm6.Whir.PQ.CNPD.roundD (dSt st) >>= Lvm6.Whir.PQ.CNPD.roundsD k)
      (VF.bind (fRoundD st) (fRoundsD k))
    refine twP_bind (tw_roundD st) fun st' h => twin_monoF (tw_roundsD k st') fun _ b a hb => ⟨hb.1, ?_⟩
    have h2 := hb.2
    simp only at h2 ⊢
    omega


structure OutDF where
  rs : List FE2
  h : List FE2
  ζ : FE2
  V : List FE2


noncomputable def OutDF.dec (o : OutDF) : Lvm6.Whir.PQ.CNPD.OutD :=
  ⟨o.rs.map FE2.toE2, o.h.map FE2.toE2, FE2.toE2 o.ζ, o.V.map FE2.toE2⟩

def fInnerD (φ : List FE2 → FE2) (σ : FE2) : VF OutDF :=
  VF.bind (fRoundsD 11 (σ, [])) fun st =>
  VF.bind (fE2Reads 35) fun h =>
  VF.guard (decide (st.1 = ∑ c ∈ range 35, φ (st.2 ++ bitsF 6 c) * h.getD c 0)) <|
  VF.bind (fGrpT (2 ^ 58) 0) fun zv =>
  VF.guard (decide ((zv.getD 0 0).im ≠ 0)) <|
  VF.bind (fE2Reads 15) fun V =>
  VF.guard (decide (r58F st.2 ≠ 0)) <|
  VF.pure ⟨st.2, h, zv.getD 0 0, V ++ [v15F st.2 h V (zv.getD 0 0)]⟩


theorem tw_innerD (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2)
    (s : Fin (303 + 1) → E2) (v : List E2) (hw : WR 12 5 w φ) :
    TwinP (fun o => o.ζ.im ≠ 0) OutDF.dec (Lvm6.Whir.PQ.TermP1.innerD w (FE2.toE2 σ) s v) (fInnerD φ σ) := by
  unfold Lvm6.Whir.PQ.TermP1.innerD fInnerD
  refine twP_bind (tw_roundsD 11 (σ, [])) fun st hst => ?_
  simp only [List.length_nil, Nat.zero_add] at hst
  refine tw_bindG (tw_readFs 35) fun h => tw_guardG _ _ ?_ ?_
  · have hsum : (∑ c ∈ range 35, Lvm6.Whir.PQ.TermP1.wTil11 w.2 (dSt st).2 c * (h.map FE2.toE2).getD c 0) =
        FE2.toE2 (∑ c ∈ range 35, φ (st.2 ++ bitsF 6 c) * h.getD c 0) := by
      rw [← coe_tE, map_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [map_mul, wTil11_eq w.2 hw.1.2 _ (by simp [dSt, hst]) c]
      have hm : (st.2 ++ bitsF 6 c).map FE2.toE2 = (dSt st).2 ++ bitsN 6 c := by
        rw [List.map_append, bitsF_map]; rfl
      rw [← hm, hw.2 (st.2 ++ bitsF 6 c)]
      simp only [coe_tE, toE2_getD]
    rw [hsum, decide_eq_true_iff]
    exact ⟨fun h => FE2.toE2_injective h, fun h => h ▸ rfl⟩
  · refine tw_bindG (tw_grpT (2 ^ 58) 0) fun zv => tw_guardP _ _ ?_ fun hz => ?_
    · show (((zv.map FE2.toE2).getD 0 0).im ≠ 0) ↔ _
      rw [← toE2_getD, toE2_im_ne_zero, decide_eq_true_iff]
    · refine tw_bindG (tw_readFs 15) fun V => tw_guardG _ _ ?_ (twP_pure ?_ ?_)
      · show Lvm6.Whir.PQ.TermP1.midProd (st.2.map FE2.toE2) ≠ 0 ↔ _
        rw [← toE2_r58F, toE2_ne_zero, decide_eq_true_iff]
      · simp only [OutDF.dec, List.map_append, List.map_cons, List.map_nil, toE2_v15F, Lvm6.Whir.gv,
          toE2_getD, dSt]
        rfl
      · show (zv.getD 0 0).im ≠ 0
        simpa using hz

def PvOK (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF : ByteArray → List FE2 → List FE2 → OutDF → List FE2 → RowsF → ℕ → ℕ → FE2) : Prop :=
  ∀ π sv v (bo : OutDF) γv qv (r : RowsF) (k : Fin 9), smpOKF sv = true → bo.ζ.im ≠ 0 →
    FE2.toE2 (pvF π sv v bo γv r k (posNF 22 5 qv k)) =
      Lvm6.Whir.PQ.TermP1.pvD b (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec
        (Lvm6.Whir.gv (γv.map FE2.toE2)) ((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)))
        (r.dec π) k


def RespOK (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (respF : List FE2 → ℕ → FE2) : Prop :=
  ∀ rv qv (k : Fin 9), FE2.toE2 (respF rv (posNF 22 5 qv k)) =
    ((Lvm6.Whir.PQ.TermP1.V2 b).N.Resp (rv.map FE2.toE2)).eval
      ((Lvm6.Whir.PQ.TermP1.V2 b).N.dom ((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k))


def fTermPQ (pvF : ByteArray → List FE2 → List FE2 → OutDF → List FE2 → RowsF → ℕ → ℕ → FE2)
    (respF : List FE2 → ℕ → FE2) (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2Reads 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2220641374847) 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    if (List.finRange 9).all (fun k => pvF π sv v bo γv r k (posNF 22 5 qv k) == respF rv (posNF 22 5 qv k))
    then some (true, tr) else none

set_option maxRecDepth 100000 in
theorem tw_termPQ (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF : ByteArray → List FE2 → List FE2 → OutDF → List FE2 → RowsF → ℕ → ℕ → FE2)
    (respF : List FE2 → ℕ → FE2) (hpv : PvOK b pvF) (hresp : RespOK b respF) (sv v : List FE2) (bo : OutDF)
    (hsv : smpOKF sv = true) (hbo : bo.ζ.im ≠ 0) :
    TwinF id (Lvm6.Whir.PQ.termPQ Lvm6.Whir.chalE2T (Lvm6.Whir.PQ.TermP1.V2 b) (Lvm6.Whir.gv (sv.map FE2.toE2))
      (v.map FE2.toE2) bo.dec) (fTermPQ pvF respF sv v bo) := by
  unfold Lvm6.Whir.PQ.termPQ fTermPQ
  have hps : ∀ qv : List FE2, (List.ofFn fun k =>
      ((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k : ℕ)) = posListF 22 5 9 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 22 5 (1 + 1) 9 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_grpT (2 ^ 60) 167) fun γv => tw_bind (tw_readFs 273) fun rv => tw_bind tw_sep fun _ =>
    tw_bind (tw_grpT (2220641374847) 1) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 1 (posListF 22 5 9 qv)) fun π r rows hr tr => ?_
  subst hr
  have hk : ∀ k : Fin 9, (pvF π sv v bo γv r k (posNF 22 5 qv k) == respF rv (posNF 22 5 qv k)) = true ↔
      Lvm6.Whir.PQ.TermP1.pvD b (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec
        (Lvm6.Whir.gv (γv.map FE2.toE2)) ((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)))
        (r.dec π) k =
      ((Lvm6.Whir.PQ.TermP1.V2 b).N.Resp (rv.map FE2.toE2)).eval
        ((Lvm6.Whir.PQ.TermP1.V2 b).N.dom ((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k)) :=
    fun k => by
      rw [← hpv π sv v bo γv qv r k hsv hbo, ← hresp rv qv k, beq_iff_eq]
      exact ⟨fun h => h ▸ rfl, fun h => FE2.toE2_injective h⟩
  by_cases hall : (List.finRange 9).all
      (fun k => pvF π sv v bo γv r k (posNF 22 5 qv k) == respF rv (posNF 22 5 qv k)) = true
  · rw [if_pos hall]
    split_ifs with hc
    · exact Option.Rel.some ⟨rfl, rfl⟩
    · exact (hc fun k => (hk k).mp (List.all_eq_true.mp hall k (List.mem_finRange k))).elim
  · rw [if_neg hall]
    split_ifs with hc
    · exact (hall (List.all_eq_true.mpr fun k _ => (hk k).mpr (hc k))).elim
    · rw [replayP_fail]
      exact Option.Rel.none




def fFinPQ (pvF : ByteArray → List FE2 → List FE2 → OutDF → List FE2 → RowsF → ℕ → ℕ → FE2)
    (respF : List FE2 → ℕ → FE2) (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQ pvF respF sv v bo

theorem tw_finPQ (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (pvF : ByteArray → List FE2 → List FE2 → OutDF → List FE2 → RowsF → ℕ → ℕ → FE2)
    (respF : List FE2 → ℕ → FE2) (hpv : PvOK b pvF) (hresp : RespOK b respF)
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2)
    (hw : WR 12 5 w φ) (hsv : smpOKF sv = true) :
    TwinF id (Lvm6.Whir.PQ.finPQP Lvm6.Whir.chalE2T (Lvm6.Whir.PQ.TermP1.V2 b) w (FE2.toE2 σ)
      (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2)) (fFinPQ pvF respF φ σ sv v) := by
  unfold Lvm6.Whir.PQ.finPQP fFinPQ
  exact twP_bind (tw_innerD w φ σ (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) hw) fun bo hbo =>
    tw_termPQ b pvF respF hpv hresp sv v bo hsv hbo

end Lvm6.Subfield32.Fast
set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset Polynomial Lvm6.PQFields
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec)



theorem coe_B32 (x : B32) : (x : E2) = algebraMap B32 E2 x := rfl

theorem coe_ptB (v : ℕ) (hv : v < 2 ^ 32) :
    ((Lvm6.Whir.PQ.CNPD.ptB v : B32) : E2) = algebraMap K E2 (Lvm6.Subfield32.point v) := by
  show algebraMap K E2 (Lvm6.Subfield32.point (v % 2 ^ 32)) = _
  rw [Nat.mod_eq_of_lt hv]

theorem coe_vanB_eval (i : ℕ) (hi : i ≤ 32) (y : B32) (a : K) (hy : (y : E2) = algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD.vanB i).eval y : B32) : E2) = algebraMap K E2 (vanishingAt i a) := by
  unfold Lvm6.Whir.PQ.CNPD.vanB vanishingAt
  rw [eval_prod, map_prod]
  change algebraMap B32 E2 (∏ v ∈ range (2 ^ i), _) = _
  rw [map_prod]
  refine prod_congr rfl fun v hv => ?_
  have hv' : v < 2 ^ 32 := lt_of_lt_of_le (mem_range.1 hv) (Nat.pow_le_pow_right (by norm_num) hi)
  rw [eval_add, eval_X, eval_C, map_add, map_add]
  change (y : E2) + ((Lvm6.Whir.PQ.CNPD.ptB v : B32) : E2) = _
  rw [hy, coe_ptB v hv']

theorem coe_WhB_eval (i : ℕ) (hi : i < 32) (y : B32) (a : K) (hy : (y : E2) = algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD.WhB i).eval y : B32) : E2) = algebraMap K E2 (normVanishingAt i a) := by
  have hb : ((Lvm6.Whir.PQ.CNPD.ptB (2 ^ i) : B32) : E2) = algebraMap K E2 (basisVec i) := by
    rw [coe_ptB _ (Nat.pow_lt_pow_right (by norm_num) hi)]
    rfl
  have hc : ((Lvm6.Whir.PQ.CNPD.cB i : B32) : E2) = algebraMap K E2 (vanishingAt i (basisVec i)) :=
    coe_vanB_eval i hi.le _ _ hb
  unfold Lvm6.Whir.PQ.CNPD.WhB normVanishingAt
  rw [eval_mul, eval_C]
  change algebraMap B32 E2 (_ * _) = _
  rw [map_mul, map_inv₀, map_mul, map_inv₀]
  change ((Lvm6.Whir.PQ.CNPD.cB i : B32) : E2)⁻¹ * (((Lvm6.Whir.PQ.CNPD.vanB i).eval y : B32) : E2) = _
  rw [hc, coe_vanB_eval i hi.le y a hy, mul_comm]

set_option maxRecDepth 20000 in
theorem coe_novel8_eval (c : ℕ) (y : B32) (a : K) (hy : (y : E2) = algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.TermP1.novel8 c).eval y : B32) : E2) =
      ∏ i ∈ range 10, if c.testBit i then algebraMap K E2 (normVanishingAt i a) else 1 := by
  unfold Lvm6.Whir.PQ.TermP1.novel8
  rw [eval_prod, coe_B32, map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < 32 := by have := mem_range.1 hi; omega
  split_ifs
  · exact coe_WhB_eval i hi' y a hy
  · simp




def codeF (rv : List FE2) (c : ℕ) : ℕ :=
  if c % 2 = 0 then (FK.toBF64 (rv.getD (c / 2) 0).re).toBitVec.toNat % 2 ^ 32
  else (FK.toBF64 (rv.getD (c / 2) 0).re).toBitVec.toNat / 2 ^ 32 % 2 ^ 32


def respF (rv : List FE2) (x : ℕ) : FE2 :=
  let nw := nwF (kOfNat x)
  ∑ c ∈ range 545, FE2.ofK (kOfNat (codeF rv c)) *
    ∏ i ∈ range 10, if c.testBit i then FE2.ofK (nw.getD i 0) else 1

theorem codeF_eq (rv : List FE2) (c : ℕ) : codeF rv c = Lvm6.Whir.PQ.TermP1.codeAt (rv.map FE2.toE2) c := by
  unfold codeF Lvm6.Whir.PQ.TermP1.codeAt
  rw [← toE2_getD]
  rfl

theorem codeAt_mod (rv : List E2) (c : ℕ) :
    Lvm6.Whir.PQ.TermP1.codeAt rv c % 2 ^ 32 = Lvm6.Whir.PQ.TermP1.codeAt rv c := by
  unfold Lvm6.Whir.PQ.TermP1.codeAt
  split_ifs <;> exact Nat.mod_mod _ _

set_option maxRecDepth 20000 in

theorem toE2_respF (rv : List FE2) (p : Fin (2 ^ 22)) :
    FE2.toE2 (respF rv p) =
      (Lvm6.Whir.PQ.TermP1.RespD (rv.map FE2.toE2)).eval (Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p) := by
  have hp : (domB 22 (by norm_num) p : E2) = algebraMap K E2 (Lvm6.Subfield32.point p) := domB_coe _ _ _
  rw [Lvm6.Whir.PQ.TermP1.RespD, domE_eq_domB 22 (by norm_num), eval_map, eval₂_at_apply]
  unfold Lvm6.Whir.PQ.TermP1.respB respF
  rw [eval_finsetSum, ← coe_tE, map_sum, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [eval_mul, eval_C, map_mul, map_mul, map_prod]
  rw [← coe_B32, ← coe_B32]
  rw [coe_novel8_eval c _ _ hp, ← codeAt_mod, coe_ptB _ (Nat.mod_lt _ (by norm_num)), codeAt_mod, coe_tE, toE2_ofK',
    toBF64_kOfNat, codeF_eq]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  have hi' : i < 20 := by have := mem_range.1 hi; omega
  split_ifs
  · rw [toE2_ofK', nwF_spec _ i hi', toBF64_kOfNat]
  · exact toE2_one'


theorem respOK (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) : RespOK b respF := fun rv qv k => by
  have e := toE2_respF rv ((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k)
  rw [show (((Lvm6.Whir.PQ.TermP1.V2 b).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k : Fin (2 ^ 22)) : ℕ) =
    posNF 22 5 qv k from posE2_val 22 5 (1 + 1) 9 (by norm_num) (by norm_num) qv k] at e
  exact e

end Lvm6.Subfield32.Fast


end
section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1100000
namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset Polynomial Lvm6.PQFields
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec bitsToNat bitsEquiv bitsEquiv_val)




noncomputable abbrev ptE (n : ℕ) : E2 := algebraMap K E2 (Lvm6.Subfield32.point n)


def ptF (n : ℕ) : FE2 := FE2.ofK (kOfNat n)

theorem toE2_ptF (n : ℕ) : FE2.toE2 (ptF n) = ptE n := by
  rw [ptF, toE2_ofK', toBF64_kOfNat]

theorem coe_ptB' (n : ℕ) (hn : n < 2 ^ 32) : ((Lvm6.Whir.PQ.CNPD.ptB n : B32) : E2) = ptE n := coe_ptB n hn

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem ptE_inj {m n : ℕ} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : ptE m = ptE n) : m = n :=
  Lvm6.Subfield32.point_injOn hm hn ((algebraMap K E2).injective h)


noncomputable def novE (a : K) (u : ℕ) : E2 :=
  ∏ i ∈ range 4, if u.testBit i then algebraMap K E2 (normVanishingAt i a) else 1

theorem coe_novelB_eval (u : ℕ) (y : B32) (a : K) (hy : (y : E2) = algebraMap K E2 a) :
    (((Lvm6.Whir.PQ.CNPD.novelB u).eval y : B32) : E2) = novE a u := by
  unfold Lvm6.Whir.PQ.CNPD.novelB novE
  rw [eval_prod, coe_B32, map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < 32 := by have := mem_range.1 hi; omega
  split_ifs
  · exact coe_WhB_eval i hi' y a hy
  · simp


theorem eval_novSum (c : Fin 16 → E2) (n : ℕ) (hn : n < 2 ^ 32) :
    (∑ u : Fin 16, C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2)).eval (ptE n) =
      ∑ u : Fin 16, c u * novE (Lvm6.Subfield32.point n) u := by
  rw [← coe_ptB' n hn, coe_B32, eval_finsetSum]
  refine sum_congr rfl fun u _ => ?_
  rw [eval_mul, eval_C, eval_map, eval₂_at_apply, ← coe_B32, coe_novelB_eval u _ _ (coe_ptB n hn)]


def novF (nw : List FK) (u : ℕ) : FE2 :=
  ∏ i ∈ range 4, if u.testBit i then FE2.ofK (nw.getD i 0) else 1

theorem toE2_novF (n u : ℕ) : FE2.toE2 (novF (nwF (kOfNat n)) u) = novE (Lvm6.Subfield32.point n) u := by
  unfold novF novE
  rw [← coe_tE, map_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < 20 := by have := mem_range.1 hi; omega
  split_ifs
  · rw [coe_tE, toE2_ofK', nwF_spec _ i hi', toBF64_kOfNat]
  · exact toE2_one'


def polyF (c : ℕ → FE2) (n : ℕ) : FE2 :=
  let nw := nwF (kOfNat n)
  ∑ u ∈ range 16, c u * novF nw u

theorem toE2_polyF (c : ℕ → FE2) (n : ℕ) :
    FE2.toE2 (polyF c n) = ∑ u : Fin 16, FE2.toE2 (c u) * novE (Lvm6.Subfield32.point n) u := by
  unfold polyF
  rw [← coe_tE, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ => ?_
  simp only [map_mul, coe_tE, toE2_novF]


theorem lag_eval (f : E2[X]) (hf : f.degree < 16) (ν : ℕ → E2) (hν : Set.InjOn ν (range 16 : Finset ℕ))
    (x : E2) :
    f.eval x = ∑ i ∈ range 16, f.eval (ν i) * (∏ j ∈ (range 16).erase i, (x - ν j)) *
      (∏ j ∈ (range 16).erase i, (ν i - ν j))⁻¹ := by
  conv_lhs => rw [Lagrange.eq_interpolate (f := f) hν (by rw [card_range]; exact_mod_cast hf)]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod, mul_assoc]
  congr 1
  rw [← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, mul_comm]


def lagF (r ν : ℕ → FE2) (x : FE2) : FE2 :=
  ∑ i ∈ range 16, r i * (∏ j ∈ (range 16).erase i, (x - ν j)) * (∏ j ∈ (range 16).erase i, (ν i - ν j))⁻¹

theorem toE2_lagF (r ν : ℕ → FE2) (x : FE2) :
    FE2.toE2 (lagF r ν x) = ∑ i ∈ range 16, FE2.toE2 (r i) *
      (∏ j ∈ (range 16).erase i, (FE2.toE2 x - FE2.toE2 (ν j))) *
      (∏ j ∈ (range 16).erase i, (FE2.toE2 (ν i) - FE2.toE2 (ν j)))⁻¹ := by
  unfold lagF
  rw [← coe_tE, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, coe_tE, FE2.toE2_inv, ← coe_tE, map_prod, map_prod]
  simp only [map_sub, coe_tE]




def W4F (n : ℕ) : FE2 := ∏ v ∈ range 16, (ptF n + ptF v)

theorem toE2_W4F (n : ℕ) : FE2.toE2 (W4F n) = ∏ v ∈ range 16, (ptE n + ptE v) := by
  unfold W4F
  rw [← coe_tE, map_prod]
  refine prod_congr rfl fun v _ => ?_
  simp only [map_add, coe_tE, toE2_ptF]

theorem eval_W4 (n : ℕ) (hn : n < 2 ^ 32) :
    (Lvm6.Whir.PQ.CNPD.W4B.map (algebraMap B32 E2)).eval (ptE n) = ∏ v ∈ range 16, (ptE n + ptE v) := by
  rw [← coe_ptB' n hn, coe_B32, eval_map, eval₂_at_apply, ← coe_B32, Lvm6.Whir.PQ.CNPD.W4B,
    coe_vanB_eval 4 (by norm_num) _ _ (coe_ptB n hn), vanishingAt, map_prod]
  simp only [map_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
  rw [← coe_B32, coe_ptB' n hn]

theorem cE_eq : Lvm6.Whir.PQ.CNPD.cE = FE2.toE2 (W4F 16) := by
  rw [toE2_W4F, Lvm6.Whir.PQ.CNPD.cE, Lvm6.Whir.PQ.CNPD.cB,
    coe_vanB_eval 4 (by norm_num) _ (Lvm6.Subfield32.point (2 ^ 4)) (coe_ptB _ (by norm_num)), vanishingAt,
    map_prod]
  simp only [map_add, show (2 : ℕ) ^ 4 = 16 by norm_num]


theorem injA : Set.InjOn (fun i => ptE i) (range 16 : Finset ℕ) := fun i hi j hj h =>
  ptE_inj (by have := mem_range.1 hi; omega) (by have := mem_range.1 hj; omega) h

theorem injQ : Set.InjOn (fun i => ptE (16 + i)) (range 16 : Finset ℕ) := fun i hi j hj h => by
  have := ptE_inj (m := 16 + i) (n := 16 + j) (by have := mem_range.1 hi; omega)
    (by have := mem_range.1 hj; omega) h
  omega

theorem W4_root (i : ℕ) (hi : i < 16) : ∏ v ∈ range 16, (ptE i + ptE v) = 0 :=
  prod_eq_zero (mem_range.2 hi) (CharTwo.add_self_eq_zero _)

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem W4_ne (l : ℕ) (hl : l < 16) : ∏ v ∈ range 16, (ptE (16 + l) + ptE v) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro v hv h
  have hv' := mem_range.1 hv
  rw [CharTwo.add_eq_zero] at h
  have := ptE_inj (m := 16 + l) (n := v) (by omega) (by omega) h
  omega


def WF (g0 V : ℕ → FE2) (z : FE2) (x : ℕ) : FE2 :=
  let Pn := fun n => polyF g0 n * polyF V n
  let A := fun y => lagF Pn (fun i => ptF i) y
  let Qb := fun l => (Pn (16 + l) - A (ptF (16 + l))) * (W4F (16 + l))⁻¹
  A (ptF x) + z * lagF Qb (fun i => ptF (16 + i)) (ptF x)

theorem degree_novSum (c : Fin 16 → E2) :
    (∑ u : Fin 16, C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2)).degree < 16 := by
  have h := Lvm6.Whir.PQ.BLD.degree_gam0 (fun i => if h : 152 ≤ (i : ℕ) then c ⟨i - 152, by omega⟩ else 0)
  unfold Lvm6.Whir.PQ.TermP1.gam0 at h
  convert h using 3 with u
  simp

theorem natDegree_le_15 {f : E2[X]} (hf : f.degree < 16) : f.natDegree ≤ 15 := by
  by_cases h0 : f = 0
  · simp [h0]
  · have := (natDegree_lt_iff_degree_lt (n := 16) h0).2 hf; omega


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem eval_mod (c d : Fin 16 → E2) (g0F VF : ℕ → FE2) (hc : ∀ u : Fin 16, FE2.toE2 (g0F u) = c u)
    (hd : ∀ u : Fin 16, FE2.toE2 (VF u) = d u) (zF : FE2) (x : ℕ) :
    (((∑ u : Fin 16, C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2)) *
        (∑ u : Fin 16, C (d u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2))) %ₘ
        Lvm6.Whir.PQ.TermP1.Nz (FE2.toE2 zF)).eval (ptE x) = FE2.toE2 (WF g0F VF zF x) := by
  set G := ∑ u : Fin 16, C (c u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2) with hG
  set D := ∑ u : Fin 16, C (d u) * (Lvm6.Whir.PQ.CNPD.novelB u).map (algebraMap B32 E2) with hD
  set z := FE2.toE2 zF
  set N4 := Lvm6.Whir.PQ.CNPD.W4B.map (algebraMap B32 E2)
  have hN4 : N4.Monic := Lvm6.Whir.PQ.TermP1.W4B_monic.map _
  have hN4d : N4.natDegree = 16 := Lvm6.Whir.PQ.TermP1.natDegree_W4map
  set P := G * D
  set A := P %ₘ N4
  set Q := P /ₘ N4
  have hP : A + N4 * Q = P := modByMonic_add_div P N4
  have hA : A.degree < 16 := by
    have := degree_modByMonic_lt P hN4
    rwa [degree_eq_natDegree hN4.ne_zero, hN4d] at this
  have hGd : G.natDegree ≤ 15 := natDegree_le_15 (degree_novSum c)
  have hDd : D.natDegree ≤ 15 := natDegree_le_15 (degree_novSum d)
  have hPd : P.natDegree ≤ 30 := (natDegree_mul_le).trans (by omega)
  have hQ : Q.degree < 16 := by
    have hq := natDegree_divByMonic P hN4
    refine degree_le_natDegree.trans_lt ?_
    rw [hq, hN4d]; exact_mod_cast (by omega : P.natDegree - 16 < 16)
  have hNz : (Lvm6.Whir.PQ.TermP1.Nz z).degree = 16 := by
    rw [degree_eq_natDegree (Lvm6.Whir.PQ.TermP1.Nz_monic z).ne_zero, Lvm6.Whir.PQ.TermP1.natDegree_Nz]; rfl
  have hW : P %ₘ Lvm6.Whir.PQ.TermP1.Nz z = A + C z * Q := by
    refine (div_modByMonic_unique Q _ (Lvm6.Whir.PQ.TermP1.Nz_monic z) ⟨?_, ?_⟩).2
    · rw [← hP, Lvm6.Whir.PQ.TermP1.Nz]; ring
    · rw [hNz]
      have hCQ : (C z * Q).degree < 16 := by
        by_cases hz : z = 0
        · rw [hz, C_0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_C_mul hz]; exact hQ
      exact (degree_add_le _ _).trans_lt (max_lt hA hCQ)
  have hPev : ∀ n, n < 2 ^ 32 → P.eval (ptE n) =
      FE2.toE2 (polyF g0F n) * FE2.toE2 (polyF VF n) := fun n hn => by
    rw [eval_mul, hG, hD, eval_novSum c n hn, eval_novSum d n hn, toE2_polyF, toE2_polyF]
    simp only [hc, hd]
  have hAev : ∀ y, A.eval y = ∑ i ∈ range 16, FE2.toE2 (polyF g0F i) * FE2.toE2 (polyF VF i) *
      (∏ j ∈ (range 16).erase i, (y - ptE j)) * (∏ j ∈ (range 16).erase i, (ptE i - ptE j))⁻¹ := fun y => by
    rw [lag_eval A hA (fun i => ptE i) injA y]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have h1 := congrArg (eval (ptE i)) hP
    rw [eval_add, eval_mul, eval_W4 i (by omega), W4_root i hi', zero_mul, add_zero,
      hPev i (by omega)] at h1
    rw [h1]
  have hQb : ∀ l, l < 16 → Q.eval (ptE (16 + l)) =
      (FE2.toE2 (polyF g0F (16 + l)) * FE2.toE2 (polyF VF (16 + l)) - A.eval (ptE (16 + l))) *
        (∏ v ∈ range 16, (ptE (16 + l) + ptE v))⁻¹ := fun l hl => by
    have h1 := congrArg (eval (ptE (16 + l))) hP
    rw [eval_add, eval_mul, eval_W4 _ (by omega), hPev _ (by omega)] at h1
    rw [← h1, add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ (W4_ne l hl), one_mul]
  rw [hW, eval_add, eval_mul, eval_C, lag_eval Q hQ (fun i => ptE (16 + i)) injQ (ptE x), hAev]
  simp only [WF, toE2_add', toE2_mul', toE2_lagF, toE2_sub', FE2.toE2_inv, toE2_ptF, toE2_W4F]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl (sum_congr rfl fun l hl => ?_))
  rw [hQb l (mem_range.1 hl), hAev]



theorem toE2_sum {ι : Type} (s : Finset ι) (f : ι → FE2) :
    FE2.toE2 (∑ i ∈ s, f i) = ∑ i ∈ s, FE2.toE2 (f i) := by
  rw [← coe_tE, map_sum]


def powF (a : FE2) : ℕ → FE2
  | 0 => 1
  | n + 1 => powF a n * a

theorem toE2_powF (a : FE2) : ∀ n, FE2.toE2 (powF a n) = FE2.toE2 a ^ n
  | 0 => toE2_one'
  | n + 1 => by rw [powF, toE2_mul', toE2_powF a n, pow_succ]


theorem laneN_bits (u : Fin 5 → Bool) : Lvm6.Whir.PQ.Wide.idx u = bitsToNat u := rfl
theorem sum_cube (f : ℕ → E2) :
    ∑ u : Fin (0 + 5) → Bool, f (Lvm6.Whir.PQ.Wide.idx u) = ∑ j ∈ range 32, f j := by
  rw [show (∑ u : Fin (0 + 5) → Bool, f (Lvm6.Whir.PQ.Wide.idx u)) =
      ∑ u : Fin 5 → Bool, f (bitsToNat u) from sum_congr rfl fun u _ => by rw [laneN_bits]]
  rw [Fintype.sum_equiv (bitsEquiv 5) _ (fun j : Fin (2 ^ 5) => f j) (fun u => by rw [bitsEquiv_val]),
    Fin.sum_univ_eq_sum_range (fun j => f j) (2 ^ 5)]
  rfl

def tauF (e : FE2) : FE2 := ptF (Lvm6.Subfield32.decode (FK.toBF64 e.re).toBitVec.toNat % 2 ^ 32)

theorem toE2_tauF (e : FE2) :
    FE2.toE2 (tauF e) = ((Lvm6.Whir.PQ.BLD.bFmt.coord 0 (FE2.toE2 e) : B32) : E2) := by
  rw [Lvm6.Whir.PQ.BLD.tau_fmt, tauF, toE2_ptF]
  rfl


def coordF (e : FE2) (t : Fin 4) : FE2 :=
  ptF ((if (t : ℕ) < 2 then Lvm6.Subfield32.decode (FK.toBF64 e.re).toBitVec.toNat
    else Lvm6.Subfield32.decode (FK.toBF64 e.im).toBitVec.toNat) / 2 ^ (32 * ((t : ℕ) % 2)) % 2 ^ 32)

theorem toE2_coordF (e : FE2) (t : Fin 4) :
    FE2.toE2 (coordF e t) = ((Lvm6.Whir.PQ.BLD.bFmt.coord t (FE2.toE2 e) : B32) : E2) := by
  rw [Lvm6.Whir.PQ.BLD.bFmt_coord_code, coordF, toE2_ptF]
  rfl
def GEF (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) : FE2 :=
  let G := fun j => laneF64 false π r r.os[k]? j
  let xF := ptF x
  let T1 := ∑ t ∈ range 152, γv.getD t 0 *
    ((∑ j ∈ range 32, powF (sv.getD (2 * t + 1) 0) j * G j) + v.getD t 0) * (xF + sv.getD (2 * t) 0)⁻¹
  let g0 := fun u => γv.getD (152 + u) 0

  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordF (G j) a * eqAtF (bo.rs.take 7) (4*j+a.val)
  let W := WF g0 (fun u => bo.V.getD u 0) (W4F 16 * bo.ζ) x
  let Nh := FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹


def pvF (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) : FE2 :=
  tauF (GEF π sv v bo γv r k x)

set_option maxRecDepth 20000 in
theorem toE2_GEF (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k : Fin 9) (x : ℕ)
    (hx : x < 2 ^ 32) (hsv : smpOKF sv = true) :
    FE2.toE2 (GEF π sv v bo γv r k x) =
      Lvm6.Whir.PQ.BLD.GE Lvm6.Whir.PQ.BLD.bFmt (fun u => Lvm6.Subfield32.Deployed.laneVal false
          (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u))
        (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec (Lvm6.Whir.gv (γv.map FE2.toE2)) (ptE x) := by
  have hG : ∀ u : Fin (0 + 5) → Bool, Lvm6.Subfield32.Deployed.laneVal false
      (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u) =
      FE2.toE2 (laneF64 false π r r.os[(k : ℕ)]? (Lvm6.Whir.PQ.Wide.idx u)) := fun u => by
    rw [laneN_bits]; exact laneVal64_eq false π r k _
  have him : ∀ t : Fin 152,
      ((Lvm6.Whir.gv (k := 303 + 1) (sv.map FE2.toE2)) (Lvm6.Whir.PQ.TermP1.ixi t)).im ≠ 0 := fun t => by
    have h := List.all_eq_true.mp hsv t (List.mem_range.2 t.isLt)
    show (((sv.map FE2.toE2).getD (2 * t) 0)).im ≠ 0
    rw [← toE2_getD, toE2_im_ne_zero]
    simpa using h
  have hS : ∀ α : E2, Lvm6.Whir.PQ.BLD.SE (fun u => Lvm6.Subfield32.Deployed.laneVal false
      (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u)) α =
      ∑ j ∈ range 32, α ^ j * FE2.toE2 (laneF64 false π r r.os[(k : ℕ)]? j) := fun α => by
    unfold Lvm6.Whir.PQ.BLD.SE
    simp only [hG]
    exact sum_cube (fun j => α ^ j * FE2.toE2 (laneF64 false π r r.os[(k : ℕ)]? j))

  have hL : Lvm6.Whir.PQ.BLD.LrE Lvm6.Whir.PQ.BLD.bFmt bo.dec (fun u => Lvm6.Subfield32.Deployed.laneVal false
      (Lvm6.Subfield32.Deployed.rowAt (r.dec π) k) (bitsToNat u)) =
      ∑ j ∈ range 32, ∑ a : Fin 4,
        ((Lvm6.Whir.PQ.BLD.bFmt.coord a (FE2.toE2 (laneF64 false π r r.os[(k : ℕ)]? j)) : B32) : E2) *
        Lvm6.Whir.PQ.CNPD.eqAt ((bo.rs.map FE2.toE2).take 7) (4*j+a.val) := by
    unfold Lvm6.Whir.PQ.BLD.LrE
    rw [Fintype.sum_prod_type]
    simp only [hG]
    exact sum_cube (fun j => ∑ a : Fin 4,
      ((Lvm6.Whir.PQ.BLD.bFmt.coord a (FE2.toE2 (laneF64 false π r r.os[(k : ℕ)]? j)) : B32) : E2) *
        Lvm6.Whir.PQ.CNPD.eqAt ((bo.rs.map FE2.toE2).take 7) (4*j+a.val))
  unfold Lvm6.Whir.PQ.BLD.GE
  dsimp only [GEF]
  rw [toE2_add', toE2_mul', toE2_add', toE2_mul', FE2.toE2_inv, div_eq_mul_inv]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (congrArg (·⁻¹) ?_))
  · rw [toE2_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun t _ => ?_
    rw [div_eq_mul_inv, Lvm6.Whir.PQ.BLD.xiC, if_pos (him t), hS, Lvm6.Whir.PQ.BLD.alC]
    simp only [toE2_mul', toE2_add', toE2_sum, FE2.toE2_inv, toE2_powF, toE2_ptF]
    simp only [Lvm6.Whir.gv, Lvm6.Whir.PQ.TermP1.ixa, Lvm6.Whir.PQ.TermP1.ixi, toE2_getD]
  · rw [toE2_polyF, Lvm6.Whir.PQ.TermP1.gam0, eval_novSum _ x hx]
    refine sum_congr rfl fun u _ => ?_
    rw [toE2_getD]
    rfl
  · rw [hL, toE2_sum]
    refine sum_congr rfl fun j _ => ?_

    rw [toE2_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [toE2_mul', toE2_coordF, toE2_eqAtF, List.map_take]
  · have hz : Lvm6.Whir.PQ.CNPD.zeta' bo.dec = FE2.toE2 (W4F 16 * bo.ζ) := by
      rw [Lvm6.Whir.PQ.CNPD.zeta', cE_eq, toE2_mul']
      rfl
    rw [Lvm6.Whir.PQ.BLD.WpolE, Lvm6.Whir.PQ.BLD.VpolE, Lvm6.Whir.PQ.TermP1.gam0, hz]
    exact (eval_mod _ _ _ _ (fun u => by rw [toE2_getD]; rfl) (fun u => by rw [toE2_getD]; rfl) _ x).symm
  · rw [Lvm6.Whir.PQ.BLD.NhatE, toE2_add', toE2_ofK', nwF_spec _ 4 (by norm_num), toBF64_kOfNat,
      ← coe_ptB' x hx, coe_B32, eval_map, eval₂_at_apply, ← coe_B32,
      coe_WhB_eval 4 (by norm_num) _ _ (coe_ptB x hx)]
    rfl




theorem pvOK : PvOK Lvm6.Whir.PQ.BLD.bFmt pvF := by
  intro π sv v bo γv qv r k hsv hbo
  have hpos : (((Lvm6.Whir.PQ.TermP1.V2 Lvm6.Whir.PQ.BLD.bFmt).pos (Lvm6.Whir.gv (qv.map FE2.toE2)) k :
      Fin (2 ^ 22)) : ℕ) = posNF 22 5 qv k := posE2_val 22 5 (1 + 1) 9 (by norm_num) (by norm_num) qv k
  have hlt : posNF 22 5 qv k < 2 ^ 32 := by
    rw [← hpos]; exact lt_of_lt_of_le (Fin.isLt _) (by norm_num)
  unfold Lvm6.Whir.PQ.TermP1.pvD
  rw [pvF, toE2_tauF, toE2_GEF π sv v bo γv r k _ hlt hsv,
    Lvm6.Whir.PQ.BLD.qwD_closed Lvm6.Whir.PQ.BLD.bFmt _ _ _ bo.dec _ _
      (show (FE2.toE2 bo.ζ).im ≠ 0 from (toE2_im_ne_zero bo.ζ).2 hbo), hpos]

end Lvm6.Subfield32.Fast

end
section

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

namespace Lvm6.Whir.PQ.BLD
def scB : ℕ := 8400000000
def xsB : ℕ := scB
def scS : ℕ := scB + 2048
def scM : ℕ := scB + 100000000
def scEnd : ℕ := scB + 2000000000
def mXK : ℕ := scM
def mW : ℕ := scM + 2048
def mStage : ℕ := scM + 4096
def mSF : ℕ := scM + 300000
theorem map_ok : xsB + 1288 ≤ scS ∧ scS < mXK ∧ mXK + 1288 ≤ mW ∧ mW + 1288 ≤ mStage ∧
    mStage + 2 * (168 * 743) ≤ mSF ∧ mSF < scEnd ∧ scEnd ≤ 2 ^ 34 := by decide +kernel
end Lvm6.Whir.PQ.BLD
-- ===== module BLDConv =====
section

/-!
# CN-BLD item 4, phase C: the staging's `E2` values to the matrix words

For row `r < 96`, column `j < 441`, the staging value `e` at `mStage + 2(441 r + j)` becomes the four words
`point (codeHalf e t)` at `mA + 441 (4r + t) + j` (`t < 4`): decode `re` and `im` (the inverse shear circuit), take
the low and high `32` bits, encode (the shear circuit).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

/-! ## Registers -/

/-- . -/ def cvS : ℕ := 144
/-- . -/ def cvD : ℕ := 145
/-- . -/ def cvA : ℕ := 146
/-- . -/ def cvW : ℕ := 150
/-- . -/ def cvW2 : ℕ := 151
/-- . -/ def cvV : ℕ := 152
/-- . -/ def cvM : ℕ := 153
/-- . -/ def cv32 : ℕ := 154
/-- . -/ def c257 : ℕ := 157
/-- . -/ def c514 : ℕ := 158
/-- . -/ def c771 : ℕ := 159
/-- . -/ def c2 : ℕ := 155
/-- . -/ def cvZ : ℕ := 147
/-- . -/ def cvC1 : ℕ := 140
/-- . -/ def cvN1 : ℕ := 141
/-- . -/ def cvC2 : ℕ := 142
/-- . -/ def cvN2 : ℕ := 143

/-- Decode in place. -/ def decW (r : ℕ) : XIR := basisCode r gates.reverse
/-- Encode in place. -/ def encW (r : ℕ) : XIR := basisCode r gates

theorem gatesR_bounded : ∀ g ∈ gates.reverse, g.Good ∧ g.bit < 64 :=
  fun g hg ↦ gates_bounded g (List.mem_reverse.1 hg)

/-! ## Word facts -/

theorem and_mask_toWord {a : ℕ} (ha : a < 2 ^ 64) :
    XOp.and.eval (toWord a) (toWord (2 ^ 32 - 1)) = toWord (a % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and, toNat_toWord ha, toNat_toWord (by norm_num), Nat.and_two_pow_sub_one_eq_mod,
    toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]

theorem lok_basis' (r : ℕ) (hr : r < regs) : ∀ gs, LoK (basisCode r gs)
  | [] => by simp [basisCode, LoK]
  | g :: gs => ⟨fun p hp => by
      simp only [shearCode, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [regs] at hr
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prim.dst, regs] <;> omega,
    lok_basis' r hr gs⟩

/-! ## Encode and store -/

/-- `encW cvV ; store p cvV` writes `point h` at `x`. -/
theorem encStore_sem (I : Array Word) (s : St) (hM : Inv s.M) {p x h : ℕ} (hp : p ≠ cvV) (hp7 : p ≠ 7)
    (hp8 : p ≠ 8) (hpr : p < regs) (hpT : p ≠ cTmp) (hV : rd s.M cvV = toWord h) (hh : h < 2 ^ 64)
    (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x < 2 ^ 64) (hxs : x < s.M.size) :
    rdK (semXIR I (.seq (encW cvV) (.store p cvV)) s).M x = point h ∧
      (∀ i, i ≠ x → regs ≤ i → rd (semXIR I (.seq (encW cvV) (.store p cvV)) s).M i = rd s.M i) ∧
      (∀ i < regs, i ≠ cvV → i ≠ 7 → i ≠ 8 → i ≠ cTmp →
        rd (semXIR I (.seq (encW cvV) (.store p cvV)) s).M i = rd s.M i) ∧
      Inv (semXIR I (.seq (encW cvV) (.store p cvV)) s).M := by
  rw [semXIR_seq]
  set s1 := semXIR I (encW cvV) s with hs1
  have hwf : WF (encW cvV) := basis_wf cvV (by decide) gates
  have hM1 : Inv s1.M := inv_sem I hwf hM
  have hv1 : rd s1.M cvV = toWord (encode h) := by
    rw [hs1, encW, basis_sem cvV (by decide) (by decide) gates gates_bounded I s hM, hV, toNat_toWord hh]; rfl
  have hp1 : rd s1.M p = toWord x := by
    rw [hs1, encW, basis_get cvV p (by decide) hpr hp hp7 hp8 gates I s hM, hP]
  have hsz : x < s1.M.size := by rw [hs1, size_sem]; exact hxs
  obtain ⟨st1, st2, st3⟩ := store_sem I s1 hM1 (v := cvV) hpT (by decide) hp1 hx hx2 hsz
  refine ⟨?_, fun i hi hir ↦ ?_, fun i hi h1 h2 h3 h4 ↦ ?_, st3⟩
  · rw [rdK_toWord (st1.trans hv1)]; rfl
  · rw [st2 i hi (by simp only [cTmp, regs] at *; omega), hs1]
    exact hframeK I _ s (lok_basis' cvV (by decide) gates) i hir
  · rw [st2 i (by omega) h4, hs1, encW, basis_get cvV i (by decide) hi h1 h2 h3 gates I s hM]

/-! ## One half: shift, mask, encode, store -/

/-- `cvV := (cvW >> kr) & mask; cvA := cvD + orr; encode cvV; M[cvA] := cvV`. -/
def halfC (kr orr : ℕ) : XIR :=
  .seq (.blk [.op .shr cvV cvW kr, .op .and cvV cvV cvM, .op .add cvA cvD orr])
    (.seq (encW cvV) (.store cvA cvV))

theorem halfC_wf (kr orr : ℕ) : WF (halfC kr orr) :=
  ⟨by simp [WF, Prim.dst, cvV, cvA], basis_wf cvV (by decide) gates, by simp [WF, cvA, cTmp]⟩

theorem halfC_sem (I : Array Word) (s : St) (hM : Inv s.M) {kr orr w k d o : ℕ} (hor : orr ≠ cvV)
    (hW : rd s.M cvW = toWord w) (hw : w < 2 ^ 64) (hK : rd s.M kr = toWord k) (hk : k < 64)
    (hMk : rd s.M cvM = toWord (2 ^ 32 - 1)) (hD : rd s.M cvD = toWord d) (hO : rd s.M orr = toWord o)
    (hx : regs ≤ d + o) (hx2 : d + o < 2 ^ 64) (hxs : d + o < s.M.size) :
    rdK (semXIR I (halfC kr orr) s).M (d + o) = point (w / 2 ^ k % 2 ^ 32) ∧
      (∀ i, i ≠ cvV → i ≠ cvA → i ≠ 7 → i ≠ 8 → i ≠ cTmp → i ≠ d + o →
        rd (semXIR I (halfC kr orr) s).M i = rd s.M i) ∧
      Inv (semXIR I (halfC kr orr) s).M := by
  rw [halfC, semXIR_seq]
  set s1 := semXIR I (.blk [.op .shr cvV cvW kr, .op .and cvV cvV cvM, .op .add cvA cvD orr]) s with hs1
  have hz : 256 ≤ s.M.size := hM.1
  have hM1 : Inv s1.M := inv_sem I (halfC_wf kr orr).1 hM
  have hsz : s1.M.size = s.M.size := by rw [hs1, semBlk]; simp [runPrims, Prim.run, List.foldl]
  have hv : rd s1.M cvV = toWord (w / 2 ^ k % 2 ^ 32) := by
    rw [hs1, semBlk]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, cvV, cvA, cvW, cvM, cvD]; omega)) only
      [runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, hW, hK, rd_set_ne hor.symm, hMk]
    rw [shr_toWord hw hk, and_mask_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hw)]
  have ha : rd s1.M cvA = toWord (d + o) := by
    rw [hs1, semBlk]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, cvV, cvA, cvW, cvM, cvD]; omega)) only
      [runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, rd_set_ne hor.symm, hD, hO, add_toWord]
  have hf1 : ∀ i, i ≠ cvV → i ≠ cvA → rd s1.M i = rd s.M i := fun i h1 h2 ↦ by
    rw [hs1, semBlk]
    refine rd_runPrims_of_not_writes (fun p hp ↦ ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega
  obtain ⟨e1, e2, e3, e4⟩ := encStore_sem I s1 hM1 (p := cvA) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv (by
      exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)) ha hx hx2 (hsz ▸ hxs)
  refine ⟨e1, fun i h1 h2 h3 h4 h5 h6 ↦ ?_, e4⟩
  rcases Nat.lt_or_ge i regs with hi | hi
  · rw [e3 i hi h1 h3 h4 h5, hf1 i h1 h2]
  · rw [e2 i h6 hi, hf1 i h1 h2]

/-! ## Frames -/

/-- `M'` agrees with `M` outside `S`. -/
def Fr (M M' : Mem) (S : ℕ → Prop) : Prop := ∀ i, ¬ S i → rd M' i = rd M i

theorem Fr.trans {M1 M2 M3 : Mem} {S T : ℕ → Prop} (h1 : Fr M1 M2 S) (h2 : Fr M2 M3 T) :
    Fr M1 M3 (fun i ↦ S i ∨ T i) := fun i hi ↦ by
  rw [h2 i (fun h ↦ hi (Or.inr h)), h1 i (fun h ↦ hi (Or.inl h))]

theorem Fr.mono {M M' : Mem} {S T : ℕ → Prop} (h : Fr M M' S) (hST : ∀ i, S i → T i) : Fr M M' T :=
  fun i hi ↦ h i (fun h' ↦ hi (hST i h'))

/-! ## Load and decode -/

theorem decode_lt' (w : Word) : decode w.toNat < 2 ^ 64 :=
  change_bounded (fun s hs ↦ gates_good s (List.mem_reverse.mp hs)) w.isLt

/-- `cvW := M[M[pr]]; decode cvW`. -/
def ldDec (pr : ℕ) : XIR := .seq (.load cvW pr) (decW cvW)

theorem ldDec_wf (pr : ℕ) : WF (ldDec pr) := ⟨by simp [WF, cvW], basis_wf cvW (by decide) _⟩

theorem ldDec_sem (I : Array Word) (s : St) (hM : Inv s.M) {pr a : ℕ} (hP : rd s.M pr = toWord a)
    (ha : a < 2 ^ 64) :
    rd (semXIR I (ldDec pr) s).M cvW = toWord (decode (rd s.M a).toNat) ∧
      Fr s.M (semXIR I (ldDec pr) s).M (fun i ↦ i = cvW ∨ i = 7 ∨ i = 8) ∧
      Inv (semXIR I (ldDec pr) s).M := by
  rw [ldDec, semXIR_seq]
  obtain ⟨l1, l2, l3⟩ := load_sem I s hM (d := cvW) (by decide) (by decide) hP ha
  refine ⟨?_, fun i hi ↦ ?_, inv_sem I (basis_wf cvW (by decide) _) l3⟩
  · rw [decW, basis_sem cvW (by decide) (by decide) _ gatesR_bounded I _ l3, l1]; rfl
  · simp only [not_or] at hi
    rcases Nat.lt_or_ge i regs with h | h
    · rw [decW, basis_get cvW i (by decide) h hi.1 hi.2.1 hi.2.2 _ I _ l3, l2 i hi.1]
    · rw [decW, hframeK I _ _ (lok_basis' cvW (by decide) _) i h, l2 i hi.1]

/-! ## One staging entry -/

end Lvm6.Whir.PQ.BLD
end
-- ===== module E2Kit =====
section
-- CN-E2K (H-PQ2 level-2 builder, item 1): the `E2 = Quad K g = GF(2^128)` kit on pairs of `K`
-- registers, in CN-BLD's calling convention (`BLDMap.lean`). New file; imports the dev tree read-only.

/-!
# `E2` arithmetic macros (`List Prim`)

An `E2` value `re + im·ω` (`ω² = 1 + g·ω`, `g = x` the generator of `K`) lives in registers
`r, r + 1` and is read by the dev tree's `Lvm6.X.rdE2 M r = ⟨rdK M r, rdK M (r + 1)⟩`.

## Calling convention (CN-BLD, `BLDMap.lean`)

Operands and results lie in `[24, 255]` (`d + 1 < 256`). A routine writes only the registers
`5 … 23` (the `K` kit: `mulKC` `5 … 8`, `invKC` `5 … 11`; this kit's scratch `12 … 15`) and
`d, d + 1`. `mulE2C`, `invE2C` read every input before they write `d` or `d + 1`, so any aliasing
of the output with the inputs is allowed (`d = a`, `d = b`, `a = b`, overlaps). `addE2C` and
`mulE2KC` are two-statement-per-coordinate forms and need `d ≠ a + 1` (and `d ≠ b + 1`,
resp. `k ∉ {d}`); `d = a`, `d = b` are allowed.

| routine | statements (`length`) | steps as one `.blk` (`2n − 1`) |
|---|---|---|
| `addE2C d a b` | 2 | 3 |
| `mulE2KC d a k` (`E2 × K`) | 14 | 27 |
| `mulE2C d a b` (Karatsuba: 3 products, 1 by `g`) | 35 | 69 |
| `sqE2C d a` (`(a₀² + a₁²) + g a₁² ω`) | 23 | 45 |
| `invE2C d a` (`conj · N⁻¹`, one `K` inverse; `0 ↦ 0`) | 555 | 1109 |

## Statements (for each routine `X`)

* `X_spec`: `Inv M → rdE2 (runPrims (X …) M) d = …` (`invE2C_spec`: `(rdE2 M a)⁻¹`, the field's
  inverse, `0⁻¹ = 0`, i.e. `Ring.inverse`);
* `X_frame`: `i < 5 ∨ 24 ≤ i`, `i ∉ {d, d + 1}` → `rd` unchanged; `X_inv`: `Inv` is preserved;
  `X_dst`: every statement's destination is `≥ 5` (so `≥ 4`, `WF`), `< 24` or in `{d, d + 1}`;
* `len_X`: the statement count, checked by `decide +kernel` on a closed instance (`lens_checked`).

The general layer: `KOp` (a `K` operation: `xor`, `cst`, `mov`, `mulKC`, `invKC`), `kCode`, and
`kSim`: a `KOp` list runs on the memory as the pure `kRun` on register files.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X LeanVM.Parameters

namespace E2K

/-! ## `K` operations and their pure semantics -/

/-- A `K` operation on cells. -/
inductive KOp where
  /-- `M[d] := M[a] + M[b]`. -/
  | xor (d a b : ℕ)
  /-- `M[d] := w`. -/
  | cst (d : ℕ) (w : Word)
  /-- `M[d] := M[a]`. -/
  | mov (d a : ℕ)
  /-- `M[d] := M[a] · M[b]` (`mulKC`). -/
  | mul (d a b : ℕ)
  /-- `M[d] := M[a]⁻¹` (`invKC`, `0⁻¹ = 0`). -/
  | inv (d a : ℕ)

namespace KOp

/-- The machine block of an operation. -/
def code : KOp → List Prim
  | xor d a b => [.op .xor d a b]
  | cst d w => [.const d w]
  | mov d a => [.op .or d a a]
  | mul d a b => mulKC d a b
  | inv d a => invKC d a

/-- The destination cell. -/
def dst : KOp → ℕ
  | xor d _ _ => d
  | cst d _ => d
  | mov d _ => d
  | mul d _ _ => d
  | inv d _ => d

/-- Every address is at least `12` (above the field scratch). -/
def Lo : KOp → Prop
  | xor d a b => 12 ≤ d ∧ 12 ≤ a ∧ 12 ≤ b
  | cst d _ => 12 ≤ d
  | mov d a => 12 ≤ d ∧ 12 ≤ a
  | mul d a b => 12 ≤ d ∧ 12 ≤ a ∧ 12 ≤ b
  | inv d a => 12 ≤ d ∧ 12 ≤ a

/-- One operation on a register file with values in `R` (`K` with `c = wK` on the machine). -/
def step {R : Type*} [Add R] [Mul R] [Inv R] (c : Word → R) (f : ℕ → R) : KOp → ℕ → R
  | xor d a b => Function.update f d (f a + f b)
  | cst d w => Function.update f d (c w)
  | mov d a => Function.update f d (f a)
  | mul d a b => Function.update f d (f a * f b)
  | inv d a => Function.update f d (f a)⁻¹

/-- The statement count of an operation. -/
def len : KOp → ℕ
  | mul .. => 7
  | inv .. => 517
  | _ => 1

theorem len_code : ∀ o : KOp, o.code.length = o.len
  | xor .. => rfl
  | cst .. => rfl
  | mov .. => rfl
  | mul .. => rfl
  | inv d a => len_invKC d a

theorem code_dst : ∀ (o : KOp), ∀ p ∈ o.code, p.dst = o.dst ∨ (5 ≤ p.dst ∧ p.dst < 12)
  | xor .., p, hp => by simp only [code, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | cst .., p, hp => by simp only [code, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | mov .., p, hp => by simp only [code, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | mul d a b, p, hp => by have := mulKC_dst d a b p hp; simp only [dst]; omega
  | inv d a, p, hp => invKC_dst d a p hp

end KOp

/-- The block of a list of operations. -/
def kCode : List KOp → List Prim
  | [] => []
  | o :: os => o.code ++ kCode os

/-- The pure run. -/
def kRun {R : Type*} [Add R] [Mul R] [Inv R] (c : Word → R) : List KOp → (ℕ → R) → ℕ → R
  | [], f => f
  | o :: os, f => kRun c os (o.step c f)

/-- The statement count. -/
def kLen : List KOp → ℕ
  | [] => 0
  | o :: os => o.len + kLen os

/-- **A list of operations as `XIR`**: one straight-line block. -/
def kIR (os : List KOp) : XIR := .blk (kCode os)

theorem kCode_append (os qs : List KOp) : kCode (os ++ qs) = kCode os ++ kCode qs := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, kCode, ih, List.append_assoc]

theorem kRun_append (os qs : List KOp) (f : ℕ → K) : kRun wK (os ++ qs) f = kRun wK qs (kRun wK os f) := by
  induction os generalizing f with
  | nil => rfl
  | cons o os ih => exact ih _

theorem kLen_append (os qs : List KOp) : kLen (os ++ qs) = kLen os + kLen qs := by
  induction os with
  | nil => simp [kLen]
  | cons o os ih => simp only [List.cons_append, kLen, ih]; omega

theorem len_kCode : ∀ os : List KOp, (kCode os).length = kLen os
  | [] => rfl
  | o :: os => by rw [kCode, List.length_append, KOp.len_code, len_kCode os, kLen]

theorem kCode_dst : ∀ (os : List KOp), ∀ p ∈ kCode os,
    (∃ o ∈ os, p.dst = o.dst) ∨ (5 ≤ p.dst ∧ p.dst < 12)
  | [], p, hp => by simp [kCode] at hp
  | o :: os, p, hp => by
    rcases List.mem_append.1 hp with h | h
    · rcases KOp.code_dst o p h with h' | h'
      · exact Or.inl ⟨o, List.mem_cons_self, h'⟩
      · exact Or.inr h'
    · rcases kCode_dst os p h with ⟨o', ho', h'⟩ | h'
      · exact Or.inl ⟨o', List.mem_cons_of_mem _ ho', h'⟩
      · exact Or.inr h'

/-! ## The `K` routines at any address below the memory size (heap cells included) -/

/-- `mulKC_run` with `d < M.size` in place of `d < regs`. -/
theorem mulKC_run' {M : Mem} (hM : Inv M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < M.size)
    (ha : 9 ≤ a) (hb : 9 ≤ b) :
    rd (runPrims (mulKC d a b) M) d = mulKW (rd M a) (rd M b) := by
  obtain ⟨hs, h0, h2, h3⟩ := inv_consts hM
  simp only [mulKC, redC, List.cons_append, List.nil_append, runPrims_cons, runPrims_nil,
    Prim.run, cRed, mulKW, redW]
  simp (disch := first | decide | ((try simp only [size_set]); omega)) only [rd_set_self, rd_set_ne, h2,
    eval_clmul, eval_clmulh, eval_xor]

/-- `mulKC_spec` with `d < M.size`. -/
theorem mulKC_spec' {M : Mem} (hM : Inv M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < M.size)
    (ha : 9 ≤ a) (hb : 9 ≤ b) : rdK (runPrims (mulKC d a b) M) d = rdK M a * rdK M b := by
  rw [rdK, mulKC_run' hM hd hd' ha hb, mulKW_spec]; rfl

/-- `invKC_spec` with `d < M.size`. -/
theorem invKC_spec' {M : Mem} (hM : Inv M) {d a : ℕ} (hd : 12 ≤ d) (hd' : d < M.size) :
    rdK (runPrims (invKC d a) M) d = (rdK M a)⁻¹ := by
  have hs : 11 < M.size := by have := hM.1; simp only [regs] at this; omega
  set x := rdK M a
  have h0 : ChainSt (runPrims [.op .or 9 a a, .op .or 10 9 9] M) x x (rdK M 11) := by
    refine ⟨inv_runPrims (by simp [Prim.dst]) hM, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | ((try simp only [size_set]); omega)) only [runPrims_cons,
        runPrims_nil, Prim.run, rdK, x, rd_set_self, rd_set_ne, eval_or, BitVec.or_self]
  have h1 := (stepC_chain h0 1).1
  have h2 := (stepC_chain h1 1).1
  have h3 := (stepC_chain (copy_chain h2) 3).2
  have h4 := (stepC_chain h3 1).1
  have h5 := (stepC_chain (copy_chain h4) 7).2
  have h6 := (stepC_chain h5 1).1
  have h7 := (stepC_chain (copy_chain h6) 15).2
  have h8 := (stepC_chain h7 1).1
  have h9 := (stepC_chain (copy_chain h8) 31).2
  have h10 := (stepC_chain h9 1).1
  delta invKC
  simp only [runPrims_append]
  rw [mulKC_spec' h10.1 (by omega) (by simp only [size_runPrims]; exact hd') (by omega) (by omega),
    inv_eq_chainK, h10.2.2.1]
  rfl

/-! ## The simulation -/

theorem op_sim (o : KOp) {M : Mem} (hM : Inv M) (hL : o.Lo) (hd : o.dst < M.size) {f : ℕ → K}
    (hf : ∀ r, 12 ≤ r → rdK M r = f r) :
    Inv (runPrims o.code M) ∧ ∀ r, 12 ≤ r → rdK (runPrims o.code M) r = o.step wK f r := by
  have hI : Inv (runPrims o.code M) := inv_runPrims (fun p hp => by
    have := KOp.code_dst o p hp
    cases o <;> simp only [KOp.Lo, KOp.dst] at hL this <;> omega) hM
  refine ⟨hI, fun r hr => ?_⟩
  cases o with
  | xor d a b =>
    obtain ⟨h1, h2, h3⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, runPrims_cons, runPrims_nil, Prim.run, rdK,
      Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [rd_set_self hd, if_pos rfl, eval_xor, wK_xor]; exact congrArg₂ _ (hf a h2) (hf b h3)
    · rw [rd_set_ne (Ne.symm e), if_neg e]; exact hf r hr
  | cst d w =>
    simp only [KOp.code, KOp.step, KOp.dst, runPrims_cons, runPrims_nil, Prim.run, rdK,
      Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [rd_set_self hd, if_pos rfl]
    · rw [rd_set_ne (Ne.symm e), if_neg e]; exact hf r hr
  | mov d a =>
    obtain ⟨h1, h2⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, runPrims_cons, runPrims_nil, Prim.run, rdK,
      Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [rd_set_self hd, if_pos rfl, eval_or, BitVec.or_self]; exact hf a h2
    · rw [rd_set_ne (Ne.symm e), if_neg e]; exact hf r hr
  | mul d a b =>
    obtain ⟨h1, h2, h3⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [if_pos rfl, mulKC_spec' hM (by omega) hd (by omega) (by omega), hf a h2, hf b h3]
    · rw [if_neg e, rdK, mulKC_frame d a b (by omega) e]; exact hf r hr
  | inv d a =>
    obtain ⟨h1, h2⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [if_pos rfl, invKC_spec' hM h1 hd, hf a h2]
    · rw [if_neg e, rdK, invKC_frame d a (by omega) e]; exact hf r hr

/-- **The simulation**: the block of `os` computes `kRun os` on the cells from `12`. -/
theorem kSim : ∀ (os : List KOp) {M : Mem} (f : ℕ → K), Inv M → (∀ o ∈ os, o.Lo ∧ o.dst < M.size) →
    (∀ r, 12 ≤ r → rdK M r = f r) →
    Inv (runPrims (kCode os) M) ∧ ∀ r, 12 ≤ r → rdK (runPrims (kCode os) M) r = kRun wK os f r
  | [], _, _, hM, _, hf => ⟨hM, hf⟩
  | o :: os, M, f, hM, hok, hf => by
    obtain ⟨h1, h2⟩ := op_sim o hM (hok o List.mem_cons_self).1 (hok o List.mem_cons_self).2 hf
    rw [kCode, runPrims_append]
    exact kSim os (o.step wK f) h1 (fun o' ho' => by
      rw [size_runPrims]; exact hok o' (List.mem_cons_of_mem _ ho')) h2

/-- **The frame**: a cell outside the field scratch `5 … 11` that no operation names is unchanged. -/
theorem kFrame (os : List KOp) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 12 ≤ i) (h : ∀ o ∈ os, o.dst ≠ i) :
    rd (runPrims (kCode os) M) i = rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by
    rcases kCode_dst os p hp with ⟨o, ho, e⟩ | e
    · rw [e]; exact h o ho
    · omega) M

theorem wf_kIR (os : List KOp) (h : ∀ o ∈ os, o.Lo) : WF (kIR os) := fun p hp => by
  rcases kCode_dst os p hp with ⟨o, ho, e⟩ | e
  · have := h o ho; rw [e]; cases o <;> simp only [KOp.Lo, KOp.dst] at this ⊢ <;> omega
  · omega

theorem sem_kIR (I : Array Word) (os : List KOp) (s : St) :
    semXIR I (kIR os) s = ⟨runPrims (kCode os) s.M, s.o⟩ := rfl

theorem steps_kIR (I : Array Word) (os : List KOp) (s : St) :
    steps I (kIR os) s = blkSteps (kLen os) := by rw [kIR, steps, len_kCode]

theorem cost_kIR (os : List KOp) (t : ℕ) : cost (kIR os) t = blkSteps (kLen os) := by
  rw [kIR, cost, len_kCode]

theorem size_kIR (os : List KOp) : sizeIR (kIR os) = blkSteps (kLen os) := by
  rw [kIR, sizeIR, len_kCode]

/-- **Termination**: the compiled block runs in exactly `steps` steps. -/
theorem runs_kIR (I : Array Word) (os : List KOp) (h : ∀ o ∈ os, o.Lo) (s : St) (hM : Inv s.M) :
    XStmt.Runs I (compile (kIR os)) s.M s.o (steps I (kIR os) s) (semXIR I (kIR os) s).M
      (semXIR I (kIR os) s).o :=
  compile_correct (kIR os) s (wf_kIR os h) hM

/-! ## `E2` identities -/

private theorem K_two : (2 : K) = 0 := CharP.cast_eq_zero K 2

theorem wK_two : wK 2 = g := rfl

/-- The norm `a₀(a₀ + g a₁) + a₁²` of `a₀ + a₁ω`. -/
def nrm (a₀ a₁ : K) : K := a₀ * (g * a₁ + a₀) + a₁ * a₁

theorem mul_conj (a₀ a₁ : K) :
    (⟨a₀, a₁⟩ : E2) * ⟨g * a₁ + a₀, a₁⟩ = ⟨nrm a₀ a₁, 0⟩ := by
  apply QuadraticAlgebra.ext
  · rw [Lvm.Quad.re_mul, nrm]
  · rw [Lvm.Quad.im_mul]; dsimp only
    linear_combination (a₀ * a₁ + g * a₁ * a₁) * K_two

/-- **`E2`'s inverse**: `(a₀ + a₁ω)⁻¹ = ((a₀ + g a₁) + a₁ ω) · N⁻¹` (both sides `0` at `0`). -/
theorem inv_formula (a₀ a₁ : K) :
    (⟨a₀, a₁⟩ : E2)⁻¹ = ⟨(g * a₁ + a₀) * (nrm a₀ a₁)⁻¹, a₁ * (nrm a₀ a₁)⁻¹⟩ := by
  by_cases hz : (⟨a₀, a₁⟩ : E2) = 0
  · have h0 : a₀ = 0 := congrArg QuadraticAlgebra.re hz
    have h1 : a₁ = 0 := congrArg QuadraticAlgebra.im hz
    rw [hz, inv_zero]; subst h0; subst h1
    apply QuadraticAlgebra.ext <;> simp
  · have hN : nrm a₀ a₁ ≠ 0 := by
      intro hN
      have h := mul_conj a₀ a₁
      rw [hN] at h
      have hc : (⟨g * a₁ + a₀, a₁⟩ : E2) = 0 :=
        (mul_eq_zero.1 (h.trans (QuadraticAlgebra.ext rfl rfl))).resolve_left hz
      have h1 : a₁ = 0 := congrArg QuadraticAlgebra.im hc
      have h0 : g * a₁ + a₀ = 0 := congrArg QuadraticAlgebra.re hc
      rw [h1, mul_zero, zero_add] at h0
      exact hz (by rw [h0, h1]; rfl)
    apply inv_eq_of_mul_eq_one_right
    have h := mul_conj a₀ a₁
    apply QuadraticAlgebra.ext
    · rw [Lvm.Quad.re_mul]; dsimp only
      have := congrArg QuadraticAlgebra.re h
      rw [Lvm.Quad.re_mul] at this; dsimp only at this
      rw [show a₀ * ((g * a₁ + a₀) * (nrm a₀ a₁)⁻¹) + a₁ * (a₁ * (nrm a₀ a₁)⁻¹) =
        (a₀ * (g * a₁ + a₀) + a₁ * a₁) * (nrm a₀ a₁)⁻¹ by ring, this, mul_inv_cancel₀ hN]; rfl
    · rw [Lvm.Quad.im_mul]; dsimp only
      have := congrArg QuadraticAlgebra.im h
      rw [Lvm.Quad.im_mul] at this; dsimp only at this
      rw [show a₀ * (a₁ * (nrm a₀ a₁)⁻¹) + a₁ * ((g * a₁ + a₀) * (nrm a₀ a₁)⁻¹) +
          g * a₁ * (a₁ * (nrm a₀ a₁)⁻¹) =
        (a₀ * a₁ + a₁ * (g * a₁ + a₀) + g * a₁ * a₁) * (nrm a₀ a₁)⁻¹ by ring, this, zero_mul]; rfl

theorem sq_formula (a₀ a₁ : K) :
    (⟨a₀, a₁⟩ : E2) ^ 2 = ⟨a₀ * a₀ + a₁ * a₁, g * (a₁ * a₁)⟩ := by
  rw [sq]
  apply QuadraticAlgebra.ext
  · rw [Lvm.Quad.re_mul]
  · rw [Lvm.Quad.im_mul]; dsimp only
    linear_combination (a₀ * a₁) * K_two

theorem mulK_formula (a₀ a₁ k : K) :
    (⟨a₀, a₁⟩ : E2) * algebraMap K E2 k = ⟨a₀ * k, a₁ * k⟩ := by
  apply QuadraticAlgebra.ext
  · rw [← Lvm.Quad.C_eq_algebraMap, Lvm.Quad.re_mul_C]
  · rw [← Lvm.Quad.C_eq_algebraMap, Lvm.Quad.im_mul_C]

/-! ## The macros (operations; scratch `12 … 15`) -/

/-- `d := a + b`. -/
def addOps (d a b : ℕ) : List KOp := [.xor d a b, .xor (d + 1) (a + 1) (b + 1)]

/-- `d := a · k`, `k` a `K` register. -/
def mulKOps (d a k : ℕ) : List KOp := [.mul d a k, .mul (d + 1) (a + 1) k]

/-- `d := a · b` (Karatsuba: `m₀ = a₀b₀`, `m₁ = a₁b₁`, `m₂ = (a₀ + a₁)(b₀ + b₁)`,
`d = (m₀ + m₁) + (m₂ + m₀ + m₁ + g m₁) ω`). -/
def mulOps (d a b : ℕ) : List KOp :=
  [.mul 12 a b, .mul 13 (a + 1) (b + 1), .xor 14 a (a + 1), .xor 15 b (b + 1),
    .mul 14 14 15, .cst 15 2, .mul 15 15 13, .xor d 12 13,
    .xor 14 14 12, .xor 14 14 13, .xor (d + 1) 14 15]

/-- `d := a²` (`(a₀² + a₁²) + g a₁² ω`). -/
def sqOps (d a : ℕ) : List KOp :=
  [.mul 12 a a, .mul 13 (a + 1) (a + 1), .cst 14 2, .xor d 12 13, .mul (d + 1) 14 13]

/-- `d := a⁻¹` (`((a₀ + g a₁) + a₁ ω) · N⁻¹`, `N = a₀(a₀ + g a₁) + a₁²`; `0 ↦ 0`). -/
def invOps (d a : ℕ) : List KOp :=
  [.cst 12 2, .mul 13 12 (a + 1), .xor 13 13 a, .mul 14 a 13,
    .mul 15 (a + 1) (a + 1), .xor 14 14 15, .inv 15 14,
    .mul (d + 1) (a + 1) 15, .mul d 13 15]

end E2K

open E2K

/-- **`E2` sum** `M[d … d+1] := M[a … a+1] + M[b … b+1]` (2 statements). -/
def addE2C (d a b : ℕ) : List Prim := kCode (addOps d a b)
/-- **`E2 × K`** `M[d … d+1] := M[a … a+1] · M[k]` (14 statements). -/
def mulE2KC (d a k : ℕ) : List Prim := kCode (mulKOps d a k)
/-- **`E2` product** `M[d … d+1] := M[a … a+1] · M[b … b+1]` (35 statements). -/
def mulE2C (d a b : ℕ) : List Prim := kCode (mulOps d a b)
/-- **`E2` square** `M[d … d+1] := M[a … a+1]²` (23 statements). -/
def sqE2C (d a : ℕ) : List Prim := kCode (sqOps d a)
/-- **`E2` inverse** `M[d … d+1] := M[a … a+1]⁻¹`, `0 ↦ 0` (555 statements). -/
def invE2C (d a : ℕ) : List Prim := kCode (invOps d a)

namespace E2K

/-! ## Pure coordinates (over any `R`: no `K` arithmetic is unfolded) -/

section Pure

variable {R : Type*} [Add R] [Mul R] [Inv R] (c : Word → R) (f : ℕ → R)

theorem addOps_run {d a b : ℕ} (ha : d ≠ a + 1) (hb : d ≠ b + 1) :
    kRun c (addOps d a b) f d = f a + f b ∧
      kRun c (addOps d a b) f (d + 1) = f (a + 1) + f (b + 1) := by
  constructor <;> simp (disch := omega) only [addOps, kRun, KOp.step, Function.update_self,
    Function.update_of_ne]

theorem mulKOps_run {d a k : ℕ} (ha : d ≠ a + 1) (hk : d ≠ k) :
    kRun c (mulKOps d a k) f d = f a * f k ∧
      kRun c (mulKOps d a k) f (d + 1) = f (a + 1) * f k := by
  constructor <;> simp (disch := omega) only [mulKOps, kRun, KOp.step, Function.update_self,
    Function.update_of_ne]

theorem mulOps_run {d a b : ℕ} (ha : 16 ≤ a) (hb : 16 ≤ b) (hd : 16 ≤ d) :
    kRun c (mulOps d a b) f d = f a * f b + f (a + 1) * f (b + 1) ∧
      kRun c (mulOps d a b) f (d + 1) =
        (f a + f (a + 1)) * (f b + f (b + 1)) + f a * f b + f (a + 1) * f (b + 1) +
          c 2 * (f (a + 1) * f (b + 1)) := by
  constructor <;> simp (disch := first | decide | omega) only [mulOps, kRun, KOp.step, ↓Function.update_self,
    ↓Function.update_of_ne]

theorem sqOps_run {d a : ℕ} (ha : 16 ≤ a) (hd : 16 ≤ d) :
    kRun c (sqOps d a) f d = f a * f a + f (a + 1) * f (a + 1) ∧
      kRun c (sqOps d a) f (d + 1) = c 2 * (f (a + 1) * f (a + 1)) := by
  constructor <;> simp (disch := omega) only [sqOps, kRun, KOp.step, Function.update_self,
    Function.update_of_ne]

theorem invOps_run {d a : ℕ} (ha : 16 ≤ a) (hd : 16 ≤ d) :
    kRun c (invOps d a) f d = (c 2 * f (a + 1) + f a) *
        (f a * (c 2 * f (a + 1) + f a) + f (a + 1) * f (a + 1))⁻¹ ∧
      kRun c (invOps d a) f (d + 1) = f (a + 1) *
        (f a * (c 2 * f (a + 1) + f a) + f (a + 1) * f (a + 1))⁻¹ := by
  constructor <;> simp (disch := first | decide | omega) only [invOps, kRun, KOp.step, ↓Function.update_self,
    ↓Function.update_of_ne]

end Pure

/-! ## On the machine -/

/-- Operand range of the convention: `24 ≤ r`, `r + 1 < 256`. -/
abbrev Opnd (r : ℕ) : Prop := 24 ≤ r ∧ r + 1 < regs

theorem kSim' (os : List KOp) {M : Mem} (hM : Inv M) (hok : ∀ o ∈ os, o.Lo ∧ o.dst < M.size) :
    Inv (runPrims (kCode os) M) ∧
      ∀ r, 12 ≤ r → rdK (runPrims (kCode os) M) r = kRun wK os (rdK M) r :=
  kSim os (rdK M) hM hok fun _ _ => rfl

theorem size_ge {M : Mem} (hM : Inv M) : regs ≤ M.size := hM.1

/-- The pure value at `d`, `d + 1` is the `E2` value read on the machine. -/
theorem rdE2_sim {M : Mem} (os : List KOp) (hM : Inv M) (hok : ∀ o ∈ os, o.Lo ∧ o.dst < M.size)
    {d : ℕ} (hd : 12 ≤ d) :
    Lvm6.X.rdE2 (runPrims (kCode os) M) d = ⟨kRun wK os (rdK M) d, kRun wK os (rdK M) (d + 1)⟩ := by
  have h := (kSim' os hM hok).2
  show (⟨_, _⟩ : E2) = _
  rw [h d hd, h (d + 1) (by omega)]

end E2K

open E2K

variable {M : Mem}

section Specs

/-- **`E2` sum.** -/
theorem addE2C_spec (hM : Inv M) {d a b : ℕ} (hd : Opnd d) (ha : Opnd a) (hb : Opnd b)
    (had : d ≠ a + 1) (hbd : d ≠ b + 1) :
    Lvm6.X.rdE2 (runPrims (addE2C d a b) M) d = Lvm6.X.rdE2 M a + Lvm6.X.rdE2 M b := by
  have hs := size_ge hM
  rw [addE2C, rdE2_sim _ hM (by
    simp only [addOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := addOps_run wK (rdK M) had hbd
  rw [h0, h1]; rfl

/-- **`E2 × K`**: `rdE2 M a · k` with `k = rdK M k` embedded in `E2`. -/
theorem mulE2KC_spec (hM : Inv M) {d a k : ℕ} (hd : Opnd d) (ha : Opnd a) (hk : 24 ≤ k)
    (had : d ≠ a + 1) (hkd : d ≠ k) :
    Lvm6.X.rdE2 (runPrims (mulE2KC d a k) M) d = Lvm6.X.rdE2 M a * algebraMap K E2 (rdK M k) := by
  have hs := size_ge hM
  rw [mulE2KC, rdE2_sim _ hM (by
    simp only [mulKOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := mulKOps_run wK (rdK M) had hkd
  rw [h0, h1, Lvm6.X.rdE2, mulK_formula]

/-- **`E2` product** (any aliasing of `d` with `a`, `b`). -/
theorem mulE2C_spec (hM : Inv M) {d a b : ℕ} (hd : Opnd d) (ha : Opnd a) (hb : Opnd b) :
    Lvm6.X.rdE2 (runPrims (mulE2C d a b) M) d = Lvm6.X.rdE2 M a * Lvm6.X.rdE2 M b := by
  have hs := size_ge hM
  rw [mulE2C, rdE2_sim _ hM (by
    simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := mulOps_run wK (rdK M) (by omega) (by omega) (by omega) (d := d) (a := a) (b := b)
  rw [h0, h1, Lvm6.X.rdE2, Lvm6.X.rdE2, Lvm.Quad.karatsuba, wK_two]

/-- **`E2` square** (any aliasing). -/
theorem sqE2C_spec (hM : Inv M) {d a : ℕ} (hd : Opnd d) (ha : Opnd a) :
    Lvm6.X.rdE2 (runPrims (sqE2C d a) M) d = Lvm6.X.rdE2 M a ^ 2 := by
  have hs := size_ge hM
  rw [sqE2C, rdE2_sim _ hM (by
    simp only [sqOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := sqOps_run wK (rdK M) (by omega) (by omega) (d := d) (a := a)
  rw [h0, h1, Lvm6.X.rdE2, sq_formula, wK_two]

/-- **`E2` inverse** (any aliasing; `0 ↦ 0`, the field's `0⁻¹ = 0`). -/
theorem invE2C_spec (hM : Inv M) {d a : ℕ} (hd : Opnd d) (ha : Opnd a) :
    Lvm6.X.rdE2 (runPrims (invE2C d a) M) d = (Lvm6.X.rdE2 M a)⁻¹ := by
  have hs := size_ge hM
  rw [invE2C, rdE2_sim _ hM (by
    simp only [invOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := invOps_run wK (rdK M) (by omega) (by omega) (d := d) (a := a)
  rw [h0, h1, Lvm6.X.rdE2, inv_formula, wK_two, nrm]

/-- `0⁻¹ = 0` (`Ring.inverse`): `invE2C` agrees with `Ring.inverse` on every input. -/
theorem invE2C_spec_ring (hM : Inv M) {d a : ℕ} (hd : Opnd d) (ha : Opnd a) :
    Lvm6.X.rdE2 (runPrims (invE2C d a) M) d = Ring.inverse (Lvm6.X.rdE2 M a) := by
  rw [Ring.inverse_eq_inv', invE2C_spec hM hd ha]

end Specs

/-! ## Destinations, frame, invariant -/

section Frame

/-- Destinations of a routine: `5 … 23` or `d, d + 1`. -/
abbrev DstOk (d : ℕ) (ps : List Prim) : Prop :=
  ∀ p ∈ ps, (5 ≤ p.dst ∧ p.dst < 24) ∨ p.dst = d ∨ p.dst = d + 1

theorem dstOk_kCode {d : ℕ} (os : List KOp)
    (h : ∀ o ∈ os, (12 ≤ o.dst ∧ o.dst < 24) ∨ o.dst = d ∨ o.dst = d + 1) : DstOk d (kCode os) :=
  fun p hp => by
    rcases kCode_dst os p hp with ⟨o, ho, e⟩ | e
    · rw [e]; have := h o ho; omega
    · omega

theorem addE2C_dst (d a b : ℕ) : DstOk d (addE2C d a b) := dstOk_kCode (d := d) _ (by
  simp only [addOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem mulE2KC_dst (d a k : ℕ) : DstOk d (mulE2KC d a k) := dstOk_kCode (d := d) _ (by
  simp only [mulKOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem mulE2C_dst (d a b : ℕ) : DstOk d (mulE2C d a b) := dstOk_kCode (d := d) _ (by
  simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem sqE2C_dst (d a : ℕ) : DstOk d (sqE2C d a) := dstOk_kCode (d := d) _ (by
  simp only [sqOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem invE2C_dst (d a : ℕ) : DstOk d (invE2C d a) := dstOk_kCode (d := d) _ (by
  simp only [invOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)

/-- **The dst bound** `4 ≤ dst` (for `WF`), given `4 ≤ d`. -/
theorem dst_ge4 {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : 4 ≤ d) : ∀ p ∈ ps, 4 ≤ p.dst :=
  fun p hp => by have := h p hp; omega

/-- **The frame** of a routine. -/
theorem frame_of_dstOk {d : ℕ} {ps : List Prim} (h : DstOk d ps) (M : Mem) {i : ℕ}
    (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d) (h1 : i ≠ d + 1) : rd (runPrims ps M) i = rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by have := h p hp; omega) M

/-- **The invariant** is preserved, given `4 ≤ d`. -/
theorem inv_of_dstOk {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : 4 ≤ d) (hM : Inv M) :
    Inv (runPrims ps M) :=
  inv_runPrims (dst_ge4 h hd) hM

theorem addE2C_frame (d a b : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (addE2C d a b) M) i = rd M i :=
  frame_of_dstOk (addE2C_dst d a b) M hi h0 h1
theorem mulE2KC_frame (d a k : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (mulE2KC d a k) M) i = rd M i :=
  frame_of_dstOk (mulE2KC_dst d a k) M hi h0 h1
theorem mulE2C_frame (d a b : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (mulE2C d a b) M) i = rd M i :=
  frame_of_dstOk (mulE2C_dst d a b) M hi h0 h1
theorem sqE2C_frame (d a : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (sqE2C d a) M) i = rd M i :=
  frame_of_dstOk (sqE2C_dst d a) M hi h0 h1
theorem invE2C_frame (d a : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (invE2C d a) M) i = rd M i :=
  frame_of_dstOk (invE2C_dst d a) M hi h0 h1

theorem addE2C_inv (d a b : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (addE2C d a b) M) :=
  inv_of_dstOk (addE2C_dst d a b) hd hM
theorem mulE2KC_inv (d a k : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (mulE2KC d a k) M) :=
  inv_of_dstOk (mulE2KC_dst d a k) hd hM
theorem mulE2C_inv (d a b : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (mulE2C d a b) M) :=
  inv_of_dstOk (mulE2C_dst d a b) hd hM
theorem sqE2C_inv (d a : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (sqE2C d a) M) :=
  inv_of_dstOk (sqE2C_dst d a) hd hM
theorem invE2C_inv (d a : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (invE2C d a) M) :=
  inv_of_dstOk (invE2C_dst d a) hd hM

end Frame

/-! ## Lengths (exact; `decide +kernel` on closed instances) -/

theorem len_addE2C_eq (d a b : ℕ) : (addE2C d a b).length = (addE2C 0 0 0).length := by
  rw [addE2C, addE2C, len_kCode, len_kCode]; rfl
theorem len_mulE2KC_eq (d a k : ℕ) : (mulE2KC d a k).length = (mulE2KC 0 0 0).length := by
  rw [mulE2KC, mulE2KC, len_kCode, len_kCode]; rfl
theorem len_mulE2C_eq (d a b : ℕ) : (mulE2C d a b).length = (mulE2C 0 0 0).length := by
  rw [mulE2C, mulE2C, len_kCode, len_kCode]; rfl
theorem len_sqE2C_eq (d a : ℕ) : (sqE2C d a).length = (sqE2C 0 0).length := by
  rw [sqE2C, sqE2C, len_kCode, len_kCode]; rfl
theorem len_invE2C_eq (d a : ℕ) : (invE2C d a).length = (invE2C 0 0).length := by
  rw [invE2C, invE2C, len_kCode, len_kCode]; rfl

/-- The closed lengths, and the steps / size of each routine as one block. -/
theorem lens_checked :
    (addE2C 0 0 0).length = 2 ∧ (mulE2KC 0 0 0).length = 14 ∧ (mulE2C 0 0 0).length = 35 ∧
      (sqE2C 0 0).length = 23 ∧ (invE2C 0 0).length = 555 ∧
      cost (.blk (mulE2C 0 0 0)) 0 = 69 ∧ sizeIR (.blk (mulE2C 0 0 0)) = 69 ∧
      cost (.blk (invE2C 0 0)) 0 = 1109 ∧ sizeIR (.blk (invE2C 0 0)) = 1109 := by
  decide +kernel

@[simp] theorem len_addE2C (d a b : ℕ) : (addE2C d a b).length = 2 := by
  rw [len_addE2C_eq]; exact lens_checked.1
@[simp] theorem len_mulE2KC (d a k : ℕ) : (mulE2KC d a k).length = 14 := by
  rw [len_mulE2KC_eq]; exact lens_checked.2.1
@[simp] theorem len_mulE2C (d a b : ℕ) : (mulE2C d a b).length = 35 := by
  rw [len_mulE2C_eq]; exact lens_checked.2.2.1
@[simp] theorem len_sqE2C (d a : ℕ) : (sqE2C d a).length = 23 := by
  rw [len_sqE2C_eq]; exact lens_checked.2.2.2.1
@[simp] theorem len_invE2C (d a : ℕ) : (invE2C d a).length = 555 := by
  rw [len_invE2C_eq]; exact lens_checked.2.2.2.2.1

/-- A routine as one block: `cost = steps = sizeIR = 2·length − 1`, and it terminates. -/
theorem blk_runs (I : Array Word) (ps : List Prim) (s : St) :
    XStmt.Runs I (compile (.blk ps)) s.M s.o (blkSteps ps.length) (runPrims ps s.M) s.o :=
  runs_stmts ps s.M s.o

end Lvm6.Whir.PQ.BLD

end

-- ===== module MQ =====
section

/-!
# CN-MATSF: `Q`, a small `E2`/index language compiled to `XIR`, and its simulation

SF is written in `Q`: `E2` cells (registers `24..63`, even, and heap cells of the write zone `Zw`), index
registers `160..175` (words), and read-only input words (every heap cell outside `Zw`). Loads are guarded
(`regs ≤ a < 2^34`, else `0`), stores are guarded by the zone (`Zw a`, `a` even, else nothing), so the
heap outside `Zw` never changes. **`sim`**: the compiled program keeps the relation `Rel` between the
machine memory and the pure state `evalQ`.
Machine registers: temps `176..180`, loop counters `182 + 2d`, `183 + 2d` (depth `d < 5`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD

/-! ## Zones -/

/-- The heap write zone: the staging and SF's scratch. -/
def Zw (a : ℕ) : Prop := (8500004096 ≤ a ∧ a < 8500253744) ∨ (8500300000 ≤ a ∧ a < 10400000000)

instance (a : ℕ) : Decidable (Zw a) := by unfold Zw; infer_instance

theorem zw_eq : Zw = fun a ↦ (mStage ≤ a ∧ a < mStage + 2 * (168 * 743)) ∨ (mSF ≤ a ∧ a < scEnd) := rfl

/-- `E2` register cells. -/
def ER (a : ℕ) : Prop := 24 ≤ a ∧ a < 64 ∧ a % 2 = 0
/-- Index registers. -/
def IR (r : ℕ) : Prop := 160 ≤ r ∧ r < 176
/-- The cells the relation constrains (`E2` and index registers, the heap). -/
def Kp (a : ℕ) : Prop := (24 ≤ a ∧ a < 64) ∨ (160 ≤ a ∧ a < 176) ∨ 256 ≤ a

/-- The load guard. -/
def Gd (a : ℕ) : Prop := 256 ≤ a ∧ a < 2 ^ 34

instance (a : ℕ) : Decidable (Gd a) := by unfold Gd; infer_instance

/-! ## The language -/

/-- **`Q` statements.** -/
inductive Q where
  | mulE (d a b : ℕ)
  | addE (d a b : ℕ)
  | invE (d a : ℕ)
  | movE (d a : ℕ)
  | cstE (d : ℕ) (w0 w1 : Word)
  | ptE (d r : ℕ)
  | ldE (d r : ℕ)
  | ldK (d r : ℕ)
  | ldI (d r : ℕ)
  | stE (r d : ℕ)
  | setI (d : ℕ) (w : Word)
  | opI (o : XOp) (d a b : ℕ)
  | imI (r d : ℕ)
  | seq (p q : Q)
  | ite (r : ℕ) (p q : Q)
  | loop (n : ℕ) (b : Q)

/-- The pure state. -/
structure QS where
  /-- `E2` cells. -/
  e : ℕ → E2
  /-- Index registers. -/
  i : ℕ → Word

/-- The word at a heap address. -/
def wv (inp : ℕ → Word) (st : QS) (a : ℕ) : Word :=
  if Zw a then (if a % 2 = 0 then (st.e a).re.toBitVec else (st.e (a - 1)).im.toBitVec) else inp a

/-- An index operand (`0..3` the constants). -/
def iv (st : QS) (a : ℕ) : Word := if a < 4 then kval a else st.i a

/-- A guarded `E2` load. -/
def ldv (inp : ℕ → Word) (st : QS) (a : ℕ) : E2 :=
  if Gd a then ⟨wK (wv inp st a), wK (wv inp st (a + 1))⟩ else 0

/-- A guarded `K` load (`im = 0`). -/
def ldk (inp : ℕ → Word) (st : QS) (a : ℕ) : E2 := if Gd a then ⟨wK (wv inp st a), 0⟩ else 0

/-- A guarded word load. -/
def ldw (inp : ℕ → Word) (st : QS) (a : ℕ) : Word := if Gd a then wv inp st a else 0

/-- **The pure semantics.** -/
def evalQ (inp : ℕ → Word) : Q → QS → QS
  | .mulE d a b, st => { st with e := Function.update st.e d (st.e a * st.e b) }
  | .addE d a b, st => { st with e := Function.update st.e d (st.e a + st.e b) }
  | .invE d a, st => { st with e := Function.update st.e d (st.e a)⁻¹ }
  | .movE d a, st => { st with e := Function.update st.e d (st.e a) }
  | .cstE d w0 w1, st => { st with e := Function.update st.e d ⟨wK w0, wK w1⟩ }
  | .ptE d r, st => { st with e := Function.update st.e d ⟨Lvm6.Subfield32.point (st.i r).toNat, 0⟩ }
  | .ldE d r, st => { st with e := Function.update st.e d (ldv inp st (st.i r).toNat) }
  | .ldK d r, st => { st with e := Function.update st.e d (ldk inp st (st.i r).toNat) }
  | .ldI d r, st => { st with i := Function.update st.i d (ldw inp st (st.i r).toNat) }
  | .stE r d, st => if Zw (st.i r).toNat ∧ (st.i r).toNat % 2 = 0 then
      { st with e := Function.update st.e (st.i r).toNat (st.e d) } else st
  | .setI d w, st => { st with i := Function.update st.i d w }
  | .opI o d a b, st => { st with i := Function.update st.i d (o.eval (iv st a) (iv st b)) }
  | .imI r d, st => { st with i := Function.update st.i r (st.e d).im.toBitVec }
  | .seq p q, st => evalQ inp q (evalQ inp p st)
  | .ite r p q, st => if st.i r = 0 then evalQ inp q st else evalQ inp p st
  | .loop n b, st => (evalQ inp b)^[n] st

/-- The load guard's flag `180`. -/
def gPs (r : ℕ) : List Prim :=
  [.const 177 (toWord (2 ^ 34)), .op .ltu 180 r 177, .op .ltu 178 r cBase, .op .xor 178 178 cOne,
    .op .and 180 180 178]

/-- The store guard's flag `180`. -/
def zPs (r : ℕ) : List Prim :=
  [.const 177 (toWord 8500004096), .op .ltu 180 r 177, .const 177 (toWord 8500253744), .op .ltu 178 r 177,
    .op .xor 180 180 cOne, .op .and 180 180 178,
    .const 177 (toWord 8500300000), .op .ltu 178 r 177, .const 177 (toWord 10400000000), .op .ltu 179 r 177,
    .op .xor 178 178 cOne, .op .and 178 178 179, .op .or 180 180 178,
    .op .and 178 r cOne, .op .xor 178 178 cOne, .op .and 180 180 178]

/-- **The compiler** (at loop depth `d`). -/
def comp : ℕ → Q → XIR
  | _, .mulE d a b => .blk (mulE2C d a b)
  | _, .addE d a b => .blk (addE2C d a b)
  | _, .invE d a => .blk (invE2C d a)
  | _, .movE d a => .blk [.op .or d a a, .op .or (d + 1) (a + 1) (a + 1)]
  | _, .cstE d w0 w1 => .blk [.const d w0, .const (d + 1) w1]
  | _, .ptE d r => .seq (Lvm6.Subfield32.Machine.copyPoint d r) (.blk [.const (d + 1) 0])
  | _, .ldE d r => .seq (.blk (gPs r)) (.ite 180
      (.seq (.load d r) (.seq (.blk [.op .add 176 r cOne]) (.load (d + 1) 176)))
      (.blk [.const d 0, .const (d + 1) 0]))
  | _, .ldK d r => .seq (.blk (gPs r)) (.ite 180 (.seq (.load d r) (.blk [.const (d + 1) 0]))
      (.blk [.const d 0, .const (d + 1) 0]))
  | _, .ldI d r => .seq (.blk (gPs r)) (.ite 180 (.load d r) (.blk [.const d 0]))
  | _, .stE r d => .seq (.blk (zPs r)) (.ite 180
      (.seq (.store r d) (.seq (.blk [.op .add 176 r cOne]) (.store 176 (d + 1)))) (.blk []))
  | _, .setI d w => .blk [.const d w]
  | _, .opI o d a b => .blk [.op o d a b]
  | _, .imI r d => .blk [.op .or r (d + 1) (d + 1)]
  | k, .seq p q => .seq (comp k p) (comp k q)
  | k, .ite r p q => .ite r (comp k p) (comp k q)
  | k, .loop n b => .seq (.blk [.const (183 + 2 * k) (toWord n)])
      (.loopK (182 + 2 * k) (183 + 2 * k) (toWord n) (comp (k + 1) b))

/-- **Register discipline.** -/
def WFQ : ℕ → Q → Prop
  | _, .mulE d a b => ER d ∧ ER a ∧ ER b
  | _, .addE d a b => ER d ∧ ER a ∧ ER b
  | _, .invE d a => ER d ∧ ER a
  | _, .movE d a => ER d ∧ ER a
  | _, .cstE d _ _ => ER d
  | _, .ptE d r => ER d ∧ IR r
  | _, .ldE d r => ER d ∧ IR r
  | _, .ldK d r => ER d ∧ IR r
  | _, .ldI d r => IR d ∧ IR r
  | _, .stE r d => IR r ∧ ER d
  | _, .setI d _ => IR d
  | _, .opI _ d a b => IR d ∧ (IR a ∨ a < 4) ∧ (IR b ∨ b < 4)
  | _, .imI r d => IR r ∧ ER d
  | k, .seq p q => WFQ k p ∧ WFQ k q
  | k, .ite r p q => IR r ∧ WFQ k p ∧ WFQ k q
  | k, .loop n b => k < 5 ∧ n < 2 ^ 64 ∧ WFQ (k + 1) b

/-! ## The relation -/

/-- **The relation** between a memory and a pure state, for the input words `inp`. -/
structure Rel (inp : ℕ → Word) (M : Mem) (st : QS) : Prop where
  inv : Inv M
  sz : 2 ^ 34 ≤ M.size
  er : ∀ a, ER a → rdE2 M a = st.e a
  ez : ∀ a, Zw a → a % 2 = 0 → rdE2 M a = st.e a
  ir : ∀ r, IR r → rd M r = st.i r
  hp : ∀ a, 256 ≤ a → ¬ Zw a → rd M a = inp a

theorem wK_toBitVec (w : Word) : (wK w).toBitVec = w := BF64.toBitVec_ofBitVec w

theorem rd_of_rdK {M : Mem} {a : ℕ} {x : K} (h : rdK M a = x) : rd M a = x.toBitVec := by
  rw [← h, rdK, wK_toBitVec]

theorem zw_odd {a : ℕ} (h : Zw a) (ho : ¬ a % 2 = 0) : Zw (a - 1) ∧ (a - 1) % 2 = 0 := by
  unfold Zw at *; omega

theorem zw_lt {a : ℕ} (h : Zw a) : 256 ≤ a ∧ a + 1 < 2 ^ 34 := by unfold Zw at h; omega

theorem Rel.rd_wv {inp : ℕ → Word} {M : Mem} {st : QS} (h : Rel inp M st) {a : ℕ} (ha : 256 ≤ a) :
    rd M a = wv inp st a := by
  unfold wv
  split_ifs with hz he
  · exact rd_of_rdK (congrArg QuadraticAlgebra.re (h.ez a hz he))
  · obtain ⟨h1, h2⟩ := zw_odd hz he
    have := congrArg QuadraticAlgebra.im (h.ez _ h1 h2)
    unfold rdE2 at this
    rw [show a - 1 + 1 = a by omega] at this
    exact rd_of_rdK this
  · exact h.hp a ha hz

theorem rdE2_eq {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold rdE2 rdK; rw [h0, h1]

/-- **Frame**: only cells outside `Kp` changed. -/
theorem Rel.frame {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) (hI : Inv M')
    (hs : M'.size = M.size) (hf : ∀ a, Kp a → rd M' a = rd M a) : Rel inp M' st where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    rw [rdE2_eq (hf a (by unfold ER at ha; unfold Kp; omega)) (hf _ (by unfold ER at ha; unfold Kp; omega))]
    exact h.er a ha
  ez a ha he := by
    try dsimp only
    have := zw_lt ha
    rw [rdE2_eq (hf a (by unfold Kp; omega)) (hf _ (by unfold Kp; omega))]
    exact h.ez a ha he
  ir r hr := by rw [hf r (by unfold IR at hr; unfold Kp; omega)]; exact h.ir r hr
  hp a ha hz := by rw [hf a (by unfold Kp; omega)]; exact h.hp a ha hz

/-- **An `E2` register written.** -/
theorem Rel.setE {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) {d : ℕ} (hd : ER d) {x : E2}
    (hI : Inv M') (hs : M'.size = M.size) (hx : rdE2 M' d = x)
    (hf : ∀ a, Kp a → a ≠ d → a ≠ d + 1 → rd M' a = rd M a) :
    Rel inp M' { st with e := Function.update st.e d x } where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    by_cases e : a = d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e]
      unfold ER at ha hd
      rw [rdE2_eq (hf a (by unfold Kp; omega) e (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
      exact h.er a (by unfold ER; omega)
  ez a ha he := by
    try dsimp only
    have := zw_lt ha
    unfold ER at hd
    rw [Function.update_of_ne (by omega)]
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
    exact h.ez a ha he
  ir r hr := by
    try dsimp only
    unfold IR at hr; unfold ER at hd
    rw [hf r (by unfold Kp; omega) (by omega) (by omega)]; exact h.ir r (by unfold IR; omega)
  hp a ha hz := by
    try dsimp only
    unfold ER at hd
    rw [hf a (by unfold Kp; omega) (by omega) (by omega)]; exact h.hp a ha hz

/-- **An index register written.** -/
theorem Rel.setI {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) {d : ℕ} (hd : IR d) {w : Word}
    (hI : Inv M') (hs : M'.size = M.size) (hx : rd M' d = w)
    (hf : ∀ a, Kp a → a ≠ d → rd M' a = rd M a) :
    Rel inp M' { st with i := Function.update st.i d w } where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    unfold ER at ha; unfold IR at hd
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega))]
    exact h.er a (by unfold ER; omega)
  ez a ha he := by
    try dsimp only
    have := zw_lt ha
    unfold IR at hd
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega))]
    exact h.ez a ha he
  ir r hr := by
    try dsimp only
    by_cases e : r = d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e, hf r (by unfold IR at hr; unfold Kp; omega) e]; exact h.ir r hr
  hp a ha hz := by
    try dsimp only
    unfold IR at hd
    rw [hf a (by unfold Kp; omega) (by omega)]; exact h.hp a ha hz

/-- **A zone cell written.** -/
theorem Rel.setZ {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) {d : ℕ} (hd : Zw d)
    (he : d % 2 = 0) {x : E2} (hI : Inv M') (hs : M'.size = M.size) (hx : rdE2 M' d = x)
    (hf : ∀ a, Kp a → a ≠ d → a ≠ d + 1 → rd M' a = rd M a) :
    Rel inp M' { st with e := Function.update st.e d x } where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    have := zw_lt hd
    unfold ER at ha
    rw [Function.update_of_ne (by omega)]
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
    exact h.er a (by unfold ER; omega)
  ez a ha he' := by
    try dsimp only
    have := zw_lt ha
    by_cases e : a = d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e]
      rw [rdE2_eq (hf a (by unfold Kp; omega) e (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
      exact h.ez a ha he'
  ir r hr := by
    try dsimp only
    have := zw_lt hd
    unfold IR at hr
    rw [hf r (by unfold Kp; omega) (by omega) (by omega)]; exact h.ir r (by unfold IR; omega)
  hp a ha hz := by
    try dsimp only
    have h1 : a ≠ d := fun e ↦ hz (e ▸ hd)
    have h2 : a ≠ d + 1 := fun e ↦ hz (by subst e; unfold Zw at hd ⊢; omega)
    rw [hf a (by unfold Kp; omega) h1 h2]; exact h.hp a ha hz

/-! ## Word facts -/

theorem ltu_eval (w v : Word) : XOp.ltu.eval w v = if w.toNat < v.toNat then 1 else 0 := by
  simp only [XOp.eval, BitVec.lt_def]

theorem toWord_toNat (w : Word) : toWord w.toNat = w := by
  simp [toWord]

theorem and_one_eval (w : Word) : XOp.and.eval w 1 = if w.toNat % 2 = 0 then 0 else 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval, BitVec.toNat_and]
  have h1 : (1 : Word).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  split_ifs with h <;> simp [h]
  omega

theorem w01_xor (p : Prop) [Decidable p] : ((if p then (1 : Word) else 0) ^^^ 1) = if ¬ p then 1 else 0 := by
  by_cases h : p <;> simp only [h, if_true, if_false, not_true, not_false_eq_true] <;> decide

theorem w01_and (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : Word) else 0) &&& (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases h : p <;> by_cases h' : q <;> simp only [h, h', if_true, if_false, and_true, and_false,
    true_and, false_and] <;> decide

theorem w01_or (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : Word) else 0) ||| (if q then 1 else 0)) = if p ∨ q then 1 else 0 := by
  by_cases h : p <;> by_cases h' : q <;> simp only [h, h', if_true, if_false, or_true, or_false,
    true_or, false_or] <;> decide

theorem and_one_eval' (w : Word) : XOp.and.eval w 1 = if ¬ w.toNat % 2 = 0 then 1 else 0 := by
  rw [and_one_eval]; by_cases h : w.toNat % 2 = 0 <;> simp [h]

theorem w_and_one (w : Word) : (w &&& 1) = if ¬ w.toNat % 2 = 0 then 1 else 0 := and_one_eval' w

theorem eval_and' (a b : Word) : XOp.and.eval a b = a &&& b := rfl

theorem kval_lt {M : Mem} (hM : Inv M) {a : ℕ} (ha : a < 4) : rd M a = kval a := hM.2 a ha

theorem Rel.iv {inp : ℕ → Word} {M : Mem} {st : QS} (h : Rel inp M st) {a : ℕ} (ha : IR a ∨ a < 4) :
    rd M a = iv st a := by
  unfold MQ.iv
  split_ifs with h4
  · exact h.inv.2 a h4
  · exact h.ir a (ha.resolve_right h4)

/-- The guard flags. -/
theorem gPs_run {M : Mem} (hM : Inv M) {r : ℕ} (hr : 160 ≤ r ∧ r < 176) :
    rd (runPrims (gPs r) M) 180 = (if Gd (rd M r).toNat then 1 else 0) ∧
      (∀ a, a ≠ 177 → a ≠ 178 → a ≠ 180 → rd (runPrims (gPs r) M) a = rd M a) ∧
      Inv (runPrims (gPs r) M) ∧ (runPrims (gPs r) M).size = M.size := by
  have hs : 256 ≤ M.size := hM.1
  have h0 : rd M cOne = 1 := hM.2 0 (by decide)
  have h1 : rd M cBase = 256 := hM.2 1 (by decide)
  refine ⟨?_, fun a h1 h2 h3 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [gPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega) M,
    inv_runPrims (fun p hp ↦ by
      simp only [gPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega) hM, size_runPrims _ _⟩
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [gPs, runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, h0, h1, ltu_eval, eval_xor, eval_and', w01_xor, w01_and]
  have e1 : (toWord (2 ^ 34)).toNat = 2 ^ 34 := rfl
  have e2 : (256 : Word).toNat = 256 := rfl
  rw [e1, e2]
  unfold Gd
  split_ifs <;> first | rfl | (exfalso; omega)

theorem zPs_run {M : Mem} (hM : Inv M) {r : ℕ} (hr : 160 ≤ r ∧ r < 176) :
    rd (runPrims (zPs r) M) 180 = (if Zw (rd M r).toNat ∧ (rd M r).toNat % 2 = 0 then 1 else 0) ∧
      (∀ a, a ≠ 177 → a ≠ 178 → a ≠ 179 → a ≠ 180 → rd (runPrims (zPs r) M) a = rd M a) ∧
      Inv (runPrims (zPs r) M) ∧ (runPrims (zPs r) M).size = M.size := by
  have hs : 256 ≤ M.size := hM.1
  have h0 : rd M cOne = 1 := hM.2 0 (by decide)
  refine ⟨?_, fun a h1 h2 h3 h4 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [zPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [Prim.dst] <;> omega) M,
    inv_runPrims (fun p hp ↦ by
      simp only [zPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [Prim.dst] <;> omega) hM, size_runPrims _ _⟩
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [zPs, runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, h0, ltu_eval, and_one_eval', eval_xor, eval_and',
    eval_or, w_and_one, w01_xor, w01_and, w01_or]
  have e1 : (toWord 8500004096).toNat = 8500004096 := rfl
  have e2 : (toWord 8500253744).toNat = 8500253744 := rfl
  have e3 : (toWord 8500300000).toNat = 8500300000 := rfl
  have e4 : (toWord 10400000000).toNat = 10400000000 := rfl
  rw [e1, e2, e3, e4]
  unfold Zw
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ## The simulation, case by case -/

section Cases

variable {inp : ℕ → Word} {M : Mem} {st : QS}

theorem opnd_of {x : ℕ} (hx : ER x) : E2K.Opnd x := by unfold ER at hx; unfold E2K.Opnd regs; omega

theorem kp_of {x : ℕ} (hx : Kp x) : x < 5 ∨ 24 ≤ x := by unfold Kp at hx; omega

theorem sim_mulE (h : Rel inp M st) {d a b : ℕ} (hw : ER d ∧ ER a ∧ ER b) :
    Rel inp (runPrims (mulE2C d a b) M) (evalQ inp (.mulE d a b) st) := by
  obtain ⟨hd, ha, hb⟩ := hw
  refine h.setE hd (mulE2C_inv d a b (by unfold ER at hd; omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ mulE2C_frame d a b M (kp_of hx) h1 h2
  rw [mulE2C_spec h.inv (opnd_of hd) (opnd_of ha) (opnd_of hb), h.er a ha, h.er b hb]

theorem sim_addE (h : Rel inp M st) {d a b : ℕ} (hw : ER d ∧ ER a ∧ ER b) :
    Rel inp (runPrims (addE2C d a b) M) (evalQ inp (.addE d a b) st) := by
  obtain ⟨hd, ha, hb⟩ := hw
  refine h.setE hd (addE2C_inv d a b (by unfold ER at hd; omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ addE2C_frame d a b M (kp_of hx) h1 h2
  rw [addE2C_spec h.inv (opnd_of hd) (opnd_of ha) (opnd_of hb) (by unfold ER at hd ha; omega)
    (by unfold ER at hd hb; omega), h.er a ha, h.er b hb]

theorem sim_invE (h : Rel inp M st) {d a : ℕ} (hw : ER d ∧ ER a) :
    Rel inp (runPrims (invE2C d a) M) (evalQ inp (.invE d a) st) := by
  obtain ⟨hd, ha⟩ := hw
  refine h.setE hd (invE2C_inv d a (by unfold ER at hd; omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ invE2C_frame d a M (kp_of hx) h1 h2
  rw [invE2C_spec h.inv (opnd_of hd) (opnd_of ha), h.er a ha]

theorem sim_movE (h : Rel inp M st) {d a : ℕ} (hw : ER d ∧ ER a) :
    Rel inp (runPrims [.op .or d a a, .op .or (d + 1) (a + 1) (a + 1)] M) (evalQ inp (.movE d a) st) := by
  obtain ⟨hd, ha⟩ := hw
  have hs : 256 ≤ M.size := h.inv.1
  unfold ER at hd ha
  refine h.setE (by unfold ER; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) M
  rw [← h.er a (by unfold ER; omega)]
  unfold rdE2 rdK
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, eval_or, BitVec.or_self]

theorem sim_cstE (h : Rel inp M st) {d : ℕ} {w0 w1 : Word} (hd : ER d) :
    Rel inp (runPrims [.const d w0, .const (d + 1) w1] M) (evalQ inp (.cstE d w0 w1) st) := by
  have hs : 256 ≤ M.size := h.inv.1
  unfold ER at hd
  refine h.setE (by unfold ER; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) M
  unfold rdE2 rdK
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne]

theorem sim_setI (h : Rel inp M st) {d : ℕ} {w : Word} (hd : IR d) :
    Rel inp (runPrims [.const d w] M) (evalQ inp (.setI d w) st) := by
  have hs : 256 ≤ M.size := h.inv.1
  unfold IR at hd
  refine h.setI (by unfold IR; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self]

theorem sim_opI (h : Rel inp M st) {o : XOp} {d a b : ℕ} (hw : IR d ∧ (IR a ∨ a < 4) ∧ (IR b ∨ b < 4)) :
    Rel inp (runPrims [.op o d a b] M) (evalQ inp (.opI o d a b) st) := by
  obtain ⟨hd, ha, hb⟩ := hw
  have hs : 256 ≤ M.size := h.inv.1
  have hd' := hd
  unfold IR at hd'
  refine h.setI hd (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self]
  rw [h.iv ha, h.iv hb]

theorem sim_imI (h : Rel inp M st) {r d : ℕ} (hw : IR r ∧ ER d) :
    Rel inp (runPrims [.op .or r (d + 1) (d + 1)] M) (evalQ inp (.imI r d) st) := by
  obtain ⟨hr, hd⟩ := hw
  have hs : 256 ≤ M.size := h.inv.1
  have hr' := hr
  unfold IR at hr'
  refine h.setI hr (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, eval_or, BitVec.or_self]
  exact rd_of_rdK (congrArg QuadraticAlgebra.im (h.er d hd))


theorem eval_add' (a b : Word) : XOp.add.eval a b = a + b := rfl

theorem hc1 : cOne = 0 := rfl

theorem w10 : ((1 : Word) = 0) ↔ False := by decide

theorem wK_zero' : (⟨wK 0, wK 0⟩ : E2) = 0 := rfl

theorem toNat_succ {w : Word} {a : ℕ} (hw : w.toNat = a) (ha : a + 1 < 2 ^ 64) : (w + 1).toNat = a + 1 := by
  rw [BitVec.toNat_add, hw]; exact Nat.mod_eq_of_lt ha

theorem sem_seq (I : Array Word) (p q : XIR) (s : St) :
    semXIR I (.seq p q) s = semXIR I q (semXIR I p s) := rfl

theorem sem_blk_eq (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl

theorem sim_ptE (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : ER d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ptE d r)) s).M (evalQ inp (.ptE d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have h8 : 8 < d := by omega
  have hdr : d < regs := by unfold regs; omega
  have c1 := Lvm6.Subfield32.Machine.copyPoint_eq d r h8 hdr I s h.inv
  have c2 := fun q hq hqd ↦ Lvm6.Subfield32.Machine.copyPoint_frame d r q h8 hdr hq hqd I s h.inv
  have c3 := inv_sem I (Lvm6.Subfield32.Machine.copyPoint_wf d r h8) h.inv
  have c4 := size_sem I (Lvm6.Subfield32.Machine.copyPoint d r) s
  rw [comp, sem_seq, sem_blk_eq]
  generalize (semXIR I (Lvm6.Subfield32.Machine.copyPoint d r) s) = s1 at c1 c2 c3 c4
  have hs : 256 ≤ s1.M.size := c3.1
  dsimp only
  refine h.setE hd (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) c3) (by rw [size_runPrims, c4]) ?_
    fun x hx h1 h2 ↦ by
      rw [runPrims_cons, runPrims_nil, Prim.run, rd_set_ne (Ne.symm h2)]
      exact c2 x (by unfold Kp at hx; omega) h1
  unfold rdE2 rdK
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, c1]
  rw [h.ir r hr]; rfl

/-- The `ite` of a compiled guard. -/
theorem sem_ite (I : Array Word) (c : ℕ) (p q : XIR) (s : St) :
    semXIR I (.ite c p q) s = if rd s.M c = 0 then semXIR I q s else semXIR I p s := rfl

theorem sim_ldE (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : ER d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ldE d r)) s).M (evalQ inp (.ldE d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := gPs_run h.inv hr'
  have h1 : Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (gPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 256 ≤ M1.size := h1.inv.1
  have hz : rd M1 0 = 1 := h1.inv.2 0 (by decide)
  simp only [evalQ, ldv]
  by_cases hg : Gd (st.i r).toNat
  · simp only [hg, if_true, w10, if_false]
    have hg' := hg
    unfold Gd at hg'
    have hsucc : (st.i r + 1).toNat = (st.i r).toNat + 1 := toNat_succ rfl (by omega)
    simp only [semXIR, runPrims_cons, runPrims_nil, Prim.run]
    refine h1.setE hd ?_ (by simp only [size_set]) ?_ fun x hx h1' h2' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by omega), rd_set_ne (by omega), rd_set_ne (by omega)]
    · unfold rdE2 rdK
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, hR, hc1, eval_add']
      rw [hz, hsucc]
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, h1.rd_wv hg'.1, h1.rd_wv (show 256 ≤ (st.i r).toNat + 1 by omega)]
    · have : x ≠ 176 := by unfold Kp at hx; omega
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg, if_true, if_false]
    show Rel inp (runPrims [.const d 0, .const (d + 1) 0] M1) _
    rw [← wK_zero']
    exact sim_cstE h1 hd

theorem sim_ldK (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : ER d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ldK d r)) s).M (evalQ inp (.ldK d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := gPs_run h.inv hr'
  have h1 : Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (gPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 256 ≤ M1.size := h1.inv.1
  simp only [evalQ, ldk]
  by_cases hg : Gd (st.i r).toNat
  · simp only [hg, if_true, w10, if_false]
    have hg' := hg
    unfold Gd at hg'
    simp only [semXIR, runPrims_cons, runPrims_nil, Prim.run]
    refine h1.setE hd ?_ (by simp only [size_set]) ?_ fun x hx h1' h2' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by omega), rd_set_ne (by omega)]
    · unfold rdE2 rdK
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, hR, h1.rd_wv hg'.1]
      rfl
    · simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg, if_true, if_false]
    show Rel inp (runPrims [.const d 0, .const (d + 1) 0] M1) _
    rw [← wK_zero']
    exact sim_cstE h1 hd

theorem sim_ldI (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : IR d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ldI d r)) s).M (evalQ inp (.ldI d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold IR at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := gPs_run h.inv hr'
  have h1 : Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (gPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 256 ≤ M1.size := h1.inv.1
  simp only [evalQ, ldw]
  by_cases hg : Gd (st.i r).toNat
  · simp only [hg, if_true, w10, if_false]
    have hg' := hg
    unfold Gd at hg'
    simp only [semXIR]
    refine h1.setI hd ?_ (by simp only [size_set]) ?_ fun x hx h1' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by omega)]
    · simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, hR, h1.rd_wv hg'.1]
    · simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg, if_true, if_false]
    exact sim_setI h1 hd

theorem sim_stE (I : Array Word) {s : St} (h : Rel inp s.M st) {r d : ℕ} (hw : IR r ∧ ER d) (k : ℕ) :
    Rel inp (semXIR I (comp k (.stE r d)) s).M (evalQ inp (.stE r d) st) := by
  obtain ⟨hr, hd⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := zPs_run h.inv hr'
  have h1 : Rel inp (runPrims (zPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (zPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 2 ^ 34 ≤ M1.size := h1.sz
  simp only [evalQ]
  by_cases hg : Zw (st.i r).toNat ∧ (st.i r).toNat % 2 = 0
  · simp only [hg, and_self, if_true, w10, if_false]
    have hz := zw_lt hg.1
    set a := (st.i r).toNat with ha
    have hra : rd M1 r = toWord a := by rw [hR, ha, toWord_toNat]
    have hc4 : cTmp = 4 := rfl
    obtain ⟨q1, q2, q3⟩ := store_sem I ⟨M1, s.o⟩ h1.inv (p := r) (v := d) (x := a)
      (by omega) (by omega) hra (by unfold regs; omega) (by omega) (by show a < M1.size; omega)
    have hs2 : (semXIR I (.store r d) ⟨M1, s.o⟩).M.size = M1.size := size_sem I _ _
    set s2 := semXIR I (.store r d) ⟨M1, s.o⟩
    have hz2 : rd s2.M cOne = 1 := q3.2 0 (by decide)
    have hr2 : rd s2.M r = toWord a := by rw [q2 r (by omega) (by omega)]; exact hra
    set s3 := semXIR I (.blk [.op .add 176 r cOne]) s2
    have hs3 : s3.M.size = M1.size := by rw [size_sem, hs2]
    have hi3 : Inv s3.M := inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) q3
    have hsz2 : 2 ^ 34 ≤ s2.M.size := by rw [hs2]; exact hs
    have h176 : rd s3.M 176 = toWord (a + 1) := by
      show rd (runPrims [.op .add 176 r cOne] s2.M) 176 = _
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
        runPrims_nil, Prim.run, rd_set_self, hr2, hz2]
      simp [XOp.eval, toWord, BitVec.ofNat_add]
    have f3 : ∀ x, x ≠ 176 → rd s3.M x = rd s2.M x := fun x hx ↦ by
      show rd (runPrims [.op .add 176 r cOne] s2.M) x = _
      simp (disch := omega) only [runPrims_cons, runPrims_nil, Prim.run, rd_set_ne]
    obtain ⟨p1, p2, p3⟩ := store_sem I s3 hi3 (p := 176) (v := d + 1) (x := a + 1)
      (by omega) (by omega) h176 (by unfold regs; omega) (by omega) (by rw [hs3]; omega)
    show Rel inp (semXIR I (.store 176 (d + 1)) s3).M _
    refine h1.setZ hg.1 hg.2 p3 (by rw [size_sem, hs3]) ?_ fun x hx hx1 hx2 ↦ ?_
    · rw [← h1.er d hd]
      unfold rdE2 rdK
      rw [p1, p2 a (by omega) (by omega), f3 a (by omega), q1, f3 (d + 1) (by omega),
        q2 (d + 1) (by omega) (by omega)]
    · have : x ≠ 176 := by unfold Kp at hx; omega
      have : x ≠ cTmp := by unfold Kp at hx; omega
      rw [p2 x hx2 (by assumption), f3 x (by assumption), q2 x hx1 (by assumption)]
  · simp only [hg, if_false]
    exact h1


/-- **The simulation.** -/
theorem sim (I : Array Word) : ∀ (c : Q) (k : ℕ) (s : St) (st : QS), WFQ k c → Rel inp s.M st →
    Rel inp (semXIR I (comp k c) s).M (evalQ inp c st)
  | .mulE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_mulE h hw
  | .addE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_addE h hw
  | .invE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_invE h hw
  | .movE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_movE h hw
  | .cstE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_cstE h hw
  | .ptE .., k, _, _, hw, h => sim_ptE I h hw k
  | .ldE .., k, _, _, hw, h => sim_ldE I h hw k
  | .ldK .., k, _, _, hw, h => sim_ldK I h hw k
  | .ldI .., k, _, _, hw, h => sim_ldI I h hw k
  | .stE .., k, _, _, hw, h => sim_stE I h hw k
  | .setI .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_setI h hw
  | .opI .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_opI h hw
  | .imI .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_imI h hw
  | .seq p q, k, s, st, hw, h => sim I q k _ _ hw.2 (sim I p k s st hw.1 h)
  | .ite r p q, k, s, st, hw, h => by
    rw [comp, sem_ite]
    simp only [evalQ, h.ir r hw.1]
    split_ifs
    · exact sim I q k s st hw.2.2 h
    · exact sim I p k s st hw.2.1 h
  | .loop n b, k, s, st, hw, h => by
    obtain ⟨hk, hn, hb⟩ := hw
    rw [comp, sem_seq, sem_blk_eq]
    have hs : 256 ≤ s.M.size := h.inv.1
    have h1 : Rel inp (runPrims [.const (183 + 2 * k) (toWord n)] s.M) st :=
      h.frame (inv_runPrims (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _)
        fun a ha ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl <;> simp only [Prim.dst]; unfold Kp at ha; omega) _
    have hN : rd (runPrims [.const (183 + 2 * k) (toWord n)] s.M) (183 + 2 * k) = toWord n := by
      simp (disch := omega) only [runPrims_cons, runPrims_nil, Prim.run, rd_set_self]
    generalize runPrims [.const (183 + 2 * k) (toWord n)] s.M = M1 at h1 hN
    simp only [evalQ]
    refine loopK_run I (comp (k + 1) b) (fun j s' ↦ Rel inp s'.M ((evalQ inp b)^[j] st)) ⟨M1, s.o⟩
      h1.inv (by omega) (by unfold regs; omega) (by omega) hN hn ?_ ?_
    · exact h1.frame (inv_entryK h1.inv (by omega)) (size_entryK ..) fun a ha ↦
        entryK_frame _ (by unfold Kp at ha; omega) (by unfold Kp cTmp at *; omega)
    · intro j s' _ hP
      rw [Function.iterate_succ_apply']
      have h2 := sim I b (k + 1) s' _ hb hP
      exact h2.frame (inv_decS h2.inv (by omega)) (size_decS ..) fun a ha ↦
        rd_decS (by unfold Kp at ha; omega) _

end Cases

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MQP =====
section

/-!
# CN-MATSF: reasoning about `evalQ`

Syntactic write sets (`wrI`, `wrE`, `hasSt`) with their frame lemmas, the counted loop `forQ` and its
invariant rule, address macros, and the guarded loads on input and zone cells.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD

/-- Index registers a statement names as a destination. -/
def wrI : Q → ℕ → Bool
  | .ldI d _, r => d == r
  | .setI d _, r => d == r
  | .opI _ d _ _, r => d == r
  | .imI d _, r => d == r
  | .seq p q, r => wrI p r || wrI q r
  | .ite _ p q, r => wrI p r || wrI q r
  | .loop _ b, r => wrI b r
  | _, _ => false

/-- `E2` registers a statement names as a destination. -/
def wrE : Q → ℕ → Bool
  | .mulE d _ _, a => d == a
  | .addE d _ _, a => d == a
  | .invE d _, a => d == a
  | .movE d _, a => d == a
  | .cstE d _ _, a => d == a
  | .ptE d _, a => d == a
  | .ldE d _, a => d == a
  | .ldK d _, a => d == a
  | .seq p q, a => wrE p a || wrE q a
  | .ite _ p q, a => wrE p a || wrE q a
  | .loop _ b, a => wrE b a
  | _, _ => false

/-- Whether a statement stores. -/
def hasSt : Q → Bool
  | .stE .. => true
  | .seq p q => hasSt p || hasSt q
  | .ite _ p q => hasSt p || hasSt q
  | .loop _ b => hasSt b
  | _ => false

variable {inp : ℕ → Word}

/-- A goal about a state, kept unreduced (so `sq` can match it). -/
def At (P : QS → Prop) (y : QS) : Prop := P y

theorem iterate_inv {α : Type} (f : α → α) (P : α → Prop) (h : ∀ x, P x → P (f x)) :
    ∀ n x, P x → P (f^[n] x)
  | 0, _, hx => hx
  | n + 1, x, hx => by rw [Function.iterate_succ_apply']; exact h _ (iterate_inv f P h n x hx)

theorem i_of_wrI {r : ℕ} : ∀ (c : Q) (st : QS), wrI c r = false → (evalQ inp c st).i r = st.i r
  | .mulE .., _, _ | .addE .., _, _ | .invE .., _, _ | .movE .., _, _ | .cstE .., _, _
  | .ptE .., _, _ | .ldE .., _, _ | .ldK .., _, _ => rfl
  | .stE .., st, _ => by simp only [evalQ]; split <;> rfl
  | .ldI d _, _, h | .setI d _, _, h | .opI _ d _ _, _, h | .imI d _, _, h => by
    simp only [wrI, beq_eq_false_iff_ne] at h
    simp only [evalQ]; exact Function.update_of_ne (Ne.symm h) _ _
  | .seq p q, st, h => by
    simp only [wrI, Bool.or_eq_false_iff] at h
    simp only [evalQ]; rw [i_of_wrI q _ h.2, i_of_wrI p _ h.1]
  | .ite _ p q, st, h => by
    simp only [wrI, Bool.or_eq_false_iff] at h
    simp only [evalQ]; split
    · exact i_of_wrI q _ h.2
    · exact i_of_wrI p _ h.1
  | .loop n b, st, h => by
    simp only [wrI] at h
    simp only [evalQ]
    exact iterate_inv _ (fun x : QS ↦ x.i r = st.i r) (fun x hx ↦ (i_of_wrI b x h).trans hx) n st rfl

theorem e_of_wrE {a : ℕ} : ∀ (c : Q) (st : QS), wrE c a = false → (a < 256 ∨ hasSt c = false) →
    (evalQ inp c st).e a = st.e a
  | .ldI .., _, _, _ | .setI .., _, _, _ | .opI .., _, _, _ | .imI .., _, _, _ => rfl
  | .stE r d, st, _, h => by
    simp only [evalQ]; split
    · rename_i hz
      have := zw_lt hz.1
      rcases h with h | h
      · exact Function.update_of_ne (by omega) _ _
      · simp [hasSt] at h
    · rfl
  | .mulE d _ _, _, h, _ | .addE d _ _, _, h, _ | .invE d _, _, h, _ | .movE d _, _, h, _
  | .cstE d _ _, _, h, _ | .ptE d _, _, h, _ | .ldE d _, _, h, _ | .ldK d _, _, h, _ => by
    simp only [wrE, beq_eq_false_iff_ne] at h
    simp only [evalQ]; exact Function.update_of_ne (Ne.symm h) _ _
  | .seq p q, st, h, h' => by
    simp only [wrE, Bool.or_eq_false_iff] at h
    simp only [hasSt, Bool.or_eq_false_iff] at h'
    simp only [evalQ]
    rw [e_of_wrE q _ h.2 (h'.imp id And.right), e_of_wrE p _ h.1 (h'.imp id And.left)]
  | .ite _ p q, st, h, h' => by
    simp only [wrE, Bool.or_eq_false_iff] at h
    simp only [hasSt, Bool.or_eq_false_iff] at h'
    simp only [evalQ]; split
    · exact e_of_wrE q _ h.2 (h'.imp id And.right)
    · exact e_of_wrE p _ h.1 (h'.imp id And.left)
  | .loop n b, st, h, h' => by
    simp only [wrE] at h
    simp only [hasSt] at h'
    simp only [evalQ]
    exact iterate_inv _ (fun x : QS ↦ x.e a = st.e a) (fun x hx ↦ (e_of_wrE b x h h').trans hx) n st rfl

/-! ## Words -/

theorem toWord_add (a b : ℕ) : toWord a + toWord b = toWord (a + b) := (BitVec.ofNat_add a b).symm

theorem toWord_mul (a b : ℕ) : toWord a * toWord b = toWord (a * b) := (BitVec.ofNat_mul a b).symm

theorem tn {a : ℕ} (h : a < 2 ^ 64) : (toWord a).toNat = a := Nat.mod_eq_of_lt h

theorem xor_toWord_eq {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (toWord a ^^^ toWord b) = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 h)
    rwa [tn ha, tn hb] at this
  · rintro rfl; exact BitVec.xor_self

theorem wK_inj' (x : K) : wK x.toBitVec = x := BF64.toBitVec_injective (wK_toBitVec _)

theorem wK_eq_zero' {w : Word} : wK w = 0 ↔ w = 0 := by
  constructor
  · intro h; rw [← wK_toBitVec w, h]; rfl
  · rintro rfl; rfl

/-! ## The counted loop -/

/-- `r := r + 1` (scratch `174`). -/
def inc (r : ℕ) : Q := .seq (.setI 174 1) (.opI .add r r 174)

/-- `for r < n: b`. -/
def forQ (r n : ℕ) (b : Q) : Q := .seq (.setI r 0) (.loop n (.seq b (inc r)))

/-- An index register set. -/
def setIs (st : QS) (r : ℕ) (w : Word) : QS := { st with i := Function.update st.i r w }

theorem inc_eval (y : QS) {r : ℕ} (h174 : r ≠ 174) (h4 : 4 ≤ r) :
    evalQ inp (inc r) y = setIs (setIs y 174 1) r (y.i r + 1) := by
  simp only [inc, evalQ, iv, setIs, if_neg (show ¬ r < 4 by omega), if_neg (show ¬ (174 : ℕ) < 4 by omega),
    Function.update_self, Function.update_of_ne h174]
  rfl

theorem toWord_succ (j : ℕ) : toWord j + 1 = toWord (j + 1) := toWord_add j 1

/-- **The loop rule**: an invariant `P j` that ignores the scratch `174` and the counter `r`. -/
theorem forQ_spec {r n : ℕ} {b : Q} (hr : wrI b r = false) (h174 : r ≠ 174) (h4 : 4 ≤ r)
    (hn : n < 2 ^ 64) (P : ℕ → QS → Prop)
    (hst : ∀ j st w1 w2, P j st → P j (setIs (setIs st 174 w1) r w2))
    (st : QS) (h0 : P 0 st)
    (hs : ∀ j < n, ∀ st', st'.i r = toWord j → P j st' → At (P (j + 1)) (evalQ inp b st')) :
    P n (evalQ inp (forQ r n b) st) ∧ (evalQ inp (forQ r n b) st).i r = toWord n := by
  simp only [forQ, evalQ]
  suffices H : ∀ j ≤ n, P j ((evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)) ∧
      ((evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)).i r = toWord j from H n le_rfl
  intro j hj
  induction j with
  | zero =>
    refine ⟨?_, by simp [setIs]; rfl⟩
    have := hst 0 st (st.i 174) 0 h0
    simp only [setIs, Function.update_eq_self] at this
    exact this
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize (evalQ inp (.seq b (inc r)))^[j] (setIs st r 0) = x at h1 h2
    have hb := hs j (by omega) x h2 h1
    have hbi : (evalQ inp b x).i r = toWord j := (i_of_wrI b x hr).trans h2
    simp only [evalQ]
    rw [inc_eval _ h174 h4, hbi, toWord_succ]
    exact ⟨hst (j + 1) _ 1 _ hb, by simp [setIs]⟩

/-! ## Addresses -/

/-- `d := m·r + base` (scratch `174`). -/
def adr (d base m r : ℕ) : Q :=
  .seq (.setI 174 (toWord m)) (.seq (.opI .mul d 174 r) (.seq (.setI 174 (toWord base)) (.opI .add d d 174)))

/-- `d := m₁·r₁ + base + m₂·r₂` (scratch `173`, `174`). -/
def adr2 (d base m1 r1 m2 r2 : ℕ) : Q :=
  .seq (adr d base m1 r1) (.seq (.setI 174 (toWord m2)) (.seq (.opI .mul 173 174 r2) (.opI .add d d 173)))

theorem adr_i {d base m r j : ℕ} (st : QS) (hr : st.i r = toWord j) (hd : 4 ≤ d) (hd' : d ≠ 174)
    (hr4 : 4 ≤ r) (hr' : r ≠ 174) :
    (evalQ inp (adr d base m r) st).i = Function.update (Function.update st.i 174 (toWord base)) d
      (toWord (m * j + base)) := by
  simp only [adr, evalQ, iv]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [Function.update_self, Function.update_of_ne hd', Function.update_of_ne (Ne.symm hd'),
    Function.update_of_ne hr', hr, toWord_mul, toWord_add]
  funext x
  by_cases h1 : x = d
  · subst h1; simp only [Function.update_self]; show toWord m * toWord j + toWord base = _
    rw [toWord_mul, toWord_add]
  · by_cases h2 : x = 174
    · subst h2; simp [Function.update_of_ne (Ne.symm hd')]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem adr_e (d base m r : ℕ) (st : QS) : (evalQ inp (adr d base m r) st).e = st.e := rfl


theorem adr_eval {d base m r : ℕ} (st : QS) (hd : 4 ≤ d) (hd' : d ≠ 174) (hr4 : 4 ≤ r) (hr' : r ≠ 174) :
    evalQ inp (adr d base m r) st =
      setIs (setIs st 174 (toWord base)) d (toWord m * st.i r + toWord base) := by
  simp only [adr, evalQ, iv, setIs]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1
  funext x
  by_cases h1 : x = d
  · subst h1
    simp only [Function.update_self, Function.update_of_ne hd']
    rw [Function.update_of_ne hr']; rfl
  · by_cases h2 : x = 174
    · subst h2; simp [Function.update_of_ne (Ne.symm hd')]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem adr2_eval {d base m1 r1 m2 r2 : ℕ} (st : QS) (hd : 4 ≤ d) (hd' : d ≠ 174) (hd'' : d ≠ 173)
    (hr4 : 4 ≤ r1) (hr1 : r1 ≠ 174) (hr2 : 4 ≤ r2) (h1 : r2 ≠ 174) (h2 : r2 ≠ d) (h3 : r2 ≠ 173) :
    evalQ inp (adr2 d base m1 r1 m2 r2) st =
      setIs (setIs (setIs st 174 (toWord m2)) 173 (toWord m2 * st.i r2)) d
        (toWord m1 * st.i r1 + toWord base + toWord m2 * st.i r2) := by
  simp only [adr2, evalQ]
  rw [adr_eval st hd hd' hr4 hr1]
  simp only [evalQ, iv, setIs]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne hd', Function.update_of_ne (Ne.symm hd''), Function.update_of_ne hd'',
    Function.update_of_ne h3]
  congr 1
  funext x
  by_cases e1 : x = d
  · subst e1; simp [Function.update_of_ne hd', Function.update_of_ne hd'']; rfl
  · by_cases e2 : x = 173
    · subst e2; simp [Function.update_of_ne (Ne.symm hd''), Function.update_of_ne (show (173 : ℕ) ≠ 174 by decide)]; rfl
    · by_cases e3 : x = 174
      · subst e3; simp [Function.update_of_ne (Ne.symm hd')]
      · simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3]

@[simp] theorem setIs_e (st : QS) (r : ℕ) (w : Word) : (setIs st r w).e = st.e := rfl
@[simp] theorem setIs_i (st : QS) (r : ℕ) (w : Word) : (setIs st r w).i = Function.update st.i r w := rfl

/-- An input `E2` value. -/
def inE (inp : ℕ → Word) (a : ℕ) : E2 := ⟨wK (inp a), wK (inp (a + 1))⟩

theorem ldv_inp {st : QS} {a : ℕ} (hg : Gd a) (h0 : ¬ Zw a) (h1 : ¬ Zw (a + 1)) : ldv inp st a = inE inp a := by
  simp only [ldv, wv, if_pos hg, if_neg h0, if_neg h1, inE]

theorem ldv_zone {st : QS} {a : ℕ} (hz : Zw a) (he : a % 2 = 0) : ldv inp st a = st.e a := by
  have := zw_lt hz
  have h1 : Zw (a + 1) := by unfold Zw at *; omega
  simp only [ldv, wv, if_pos (show Gd a by unfold Gd; omega), if_pos hz, if_pos he, if_pos h1,
    if_neg (show ¬ (a + 1) % 2 = 0 by omega), show a + 1 - 1 = a by omega, wK_inj']

theorem ldk_inp {st : QS} {a : ℕ} (hg : Gd a) (h0 : ¬ Zw a) : ldk inp st a = ⟨wK (inp a), 0⟩ := by
  simp only [ldk, wv, if_pos hg, if_neg h0]

theorem ldw_inp {st : QS} {a : ℕ} (hg : Gd a) (h0 : ¬ Zw a) : ldw inp st a = inp a := by
  simp only [ldw, wv, if_pos hg, if_neg h0]

theorem stE_eval {st : QS} {r d a : ℕ} (hr : (st.i r).toNat = a) (hz : Zw a) (he : a % 2 = 0) :
    evalQ inp (.stE r d) st = { st with e := Function.update st.e a (st.e d) } := by
  simp only [evalQ, hr, hz, he, and_self, if_true]


theorem ev_seq (p q : Q) (st : QS) : evalQ inp (.seq p q) st = evalQ inp q (evalQ inp p st) := rfl
theorem ev_mulE (d a b : ℕ) (st : QS) :
    evalQ inp (.mulE d a b) st = { st with e := Function.update st.e d (st.e a * st.e b) } := rfl
theorem ev_addE (d a b : ℕ) (st : QS) :
    evalQ inp (.addE d a b) st = { st with e := Function.update st.e d (st.e a + st.e b) } := rfl
theorem ev_cstE (d : ℕ) (w0 w1 : Word) (st : QS) :
    evalQ inp (.cstE d w0 w1) st = { st with e := Function.update st.e d ⟨wK w0, wK w1⟩ } := rfl
theorem ev_ldE (d r : ℕ) (st : QS) :
    evalQ inp (.ldE d r) st = { st with e := Function.update st.e d (ldv inp st (st.i r).toNat) } := rfl
theorem ev_ldK (d r : ℕ) (st : QS) :
    evalQ inp (.ldK d r) st = { st with e := Function.update st.e d (ldk inp st (st.i r).toNat) } := rfl
theorem ev_ldI (d r : ℕ) (st : QS) :
    evalQ inp (.ldI d r) st = setIs st d (ldw inp st (st.i r).toNat) := rfl
theorem ev_ite (r : ℕ) (p q : Q) (st : QS) :
    evalQ inp (.ite r p q) st = if st.i r = 0 then evalQ inp q st else evalQ inp p st := rfl


/-! ## Step facts (one statement at a time; the state stays atomic)

Each `F_*` gives the facts `R x … y` of one statement's result `y`; `sq` chains them: a goal `P (evalQ (p; q) x)`
becomes `∀ y, R y → P (evalQ q y)`. -/

theorem sq {P R : QS → Prop} {p q : Q} {x : QS} (h : R (evalQ inp p x)) (k : ∀ y, R y → At P (evalQ inp q y)) :
    At P (evalQ inp (.seq p q) x) := k _ h

theorem sq1 {P R : QS → Prop} {p : Q} {x : QS} (h : R (evalQ inp p x)) (k : ∀ y, R y → P y) :
    At P (evalQ inp p x) := k _ h

/-- The facts of an address computation. -/
def FA (x : QS) (d : ℕ) (w : Word) (y : QS) : Prop :=
  y.e = x.e ∧ y.i d = w ∧ ∀ r', r' ≠ d → r' ≠ 173 → r' ≠ 174 → y.i r' = x.i r'

theorem F_adr (x : QS) {d base m r j : ℕ} (hx : x.i r = toWord j) (hd : 4 ≤ d) (hd' : d ≠ 174) (hr4 : 4 ≤ r)
    (hr' : r ≠ 174) : FA x d (toWord (m * j + base)) (evalQ inp (adr d base m r) x) := by
  rw [adr_eval x hd hd' hr4 hr']
  refine ⟨rfl, ?_, fun r' h1 _ h2 ↦ ?_⟩
  · simp only [setIs_i, Function.update_self, hx, toWord_mul, toWord_add]
  · simp only [setIs_i, Function.update_of_ne h1, Function.update_of_ne h2]

theorem F_adr2 (x : QS) {d base m1 r1 m2 r2 j1 j2 : ℕ} (hx1 : x.i r1 = toWord j1) (hx2 : x.i r2 = toWord j2)
    (hd : 4 ≤ d) (hd' : d ≠ 174) (hd'' : d ≠ 173) (hr4 : 4 ≤ r1) (hr1 : r1 ≠ 174) (hr2 : 4 ≤ r2)
    (h1 : r2 ≠ 174) (h2 : r2 ≠ d) (h3 : r2 ≠ 173) :
    FA x d (toWord (m1 * j1 + base + m2 * j2)) (evalQ inp (adr2 d base m1 r1 m2 r2) x) := by
  rw [adr2_eval x hd hd' hd'' hr4 hr1 hr2 h1 h2 h3]
  refine ⟨rfl, ?_, fun r' e1 e2 e3 ↦ ?_⟩
  · simp only [setIs_i, Function.update_self, hx1, hx2, toWord_mul, toWord_add]
  · simp only [setIs_i, Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3]

/-- The facts of an `E2` cell write. -/
def FE (x : QS) (d : ℕ) (v : E2) (y : QS) : Prop := y.i = x.i ∧ y.e d = v ∧ ∀ c, c ≠ d → y.e c = x.e c

theorem F_E {x : QS} {d : ℕ} {v : E2} : FE x d v { x with e := Function.update x.e d v } :=
  ⟨rfl, Function.update_self .., fun _ h ↦ Function.update_of_ne h ..⟩

theorem F_mulE (x : QS) (d a b : ℕ) : FE x d (x.e a * x.e b) (evalQ inp (.mulE d a b) x) := F_E
theorem F_addE (x : QS) (d a b : ℕ) : FE x d (x.e a + x.e b) (evalQ inp (.addE d a b) x) := F_E
theorem F_invE (x : QS) (d a : ℕ) : FE x d (x.e a)⁻¹ (evalQ inp (.invE d a) x) := F_E
theorem F_movE (x : QS) (d a : ℕ) : FE x d (x.e a) (evalQ inp (.movE d a) x) := F_E
theorem F_cstE (x : QS) (d : ℕ) (w0 w1 : Word) : FE x d ⟨wK w0, wK w1⟩ (evalQ inp (.cstE d w0 w1) x) := F_E
theorem F_ptE (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FE x d ⟨Lvm6.Subfield32.point a, 0⟩ (evalQ inp (.ptE d r) x) := by
  show FE x d _ { x with e := Function.update x.e d ⟨Lvm6.Subfield32.point (x.i r).toNat, 0⟩ }
  rw [hx, tn ha]; exact F_E
theorem F_ldE (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FE x d (ldv inp x a) (evalQ inp (.ldE d r) x) := by
  show FE x d _ { x with e := Function.update x.e d (ldv inp x (x.i r).toNat) }
  rw [hx, tn ha]; exact F_E
theorem F_ldK (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FE x d (ldk inp x a) (evalQ inp (.ldK d r) x) := by
  show FE x d _ { x with e := Function.update x.e d (ldk inp x (x.i r).toNat) }
  rw [hx, tn ha]; exact F_E

/-- The facts of an index register write. -/
def FI (x : QS) (d : ℕ) (w : Word) (y : QS) : Prop := y.e = x.e ∧ y.i d = w ∧ ∀ r, r ≠ d → y.i r = x.i r

theorem F_I {x : QS} {d : ℕ} {w : Word} : FI x d w (setIs x d w) :=
  ⟨rfl, Function.update_self .., fun _ h ↦ Function.update_of_ne h ..⟩

theorem F_setI (x : QS) (d : ℕ) (w : Word) : FI x d w (evalQ inp (.setI d w) x) := F_I
theorem F_ldI (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FI x d (ldw inp x a) (evalQ inp (.ldI d r) x) := by
  show FI x d _ (setIs x d (ldw inp x (x.i r).toNat))
  rw [hx, tn ha]; exact F_I
theorem F_opI (x : QS) (o : XOp) (d a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    FI x d (o.eval (x.i a) (x.i b)) (evalQ inp (.opI o d a b) x) := by
  show FI x d _ (setIs x d (o.eval (iv x a) (iv x b)))
  simp only [iv, if_neg (show ¬ a < 4 by omega), if_neg (show ¬ b < 4 by omega)]
  exact F_I
theorem F_imI (x : QS) (r d : ℕ) : FI x r (x.e d).im.toBitVec (evalQ inp (.imI r d) x) := F_I

theorem F_stE (x : QS) (r d : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) (hz : Zw a)
    (he : a % 2 = 0) : FE x a (x.e d) (evalQ inp (.stE r d) x) := by
  have : (x.i r).toNat = a := by rw [hx, tn ha]
  rw [stE_eval this hz he]
  exact F_E

/-- A two-way branch on a flag. -/
theorem F_ite {R : QS → Prop} {r : ℕ} {p q : Q} {x : QS} (h1 : x.i r ≠ 0 → R (evalQ inp p x))
    (h2 : x.i r = 0 → R (evalQ inp q x)) : R (evalQ inp (.ite r p q) x) := by
  rw [ev_ite]; split
  · exact h2 ‹_›
  · exact h1 ‹_›

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module ScanDsl =====
section

/-!
# CN-SCAN: a verified compiler for `E2` expressions with sums, products and lets

`EE` is an `E2` expression language over the heap (cells, points of words), with `Σ`/`Π` over
`range n`, word-guarded `if`, `let` and `τ`. `comp e d` compiles it to `XIR` (no stores) at depth `d`;
`comp_spec`: run from a context `Ctx`, it leaves `eden e d …` in the pair `D d`, writes only `InW d`,
and keeps every heap cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2)

/-! ## Registers -/

/-- Word temporaries `T k = 40 + k` (`k < 24`). -/ def T (k : ℕ) : ℕ := 40 + k
/-- The column register (`rX` of the scan). -/ def xR : ℕ := 66
/-- `E2` pairs `D d = 72 + 2d` (`d < 40`). -/ def D (d : ℕ) : ℕ := 72 + 2 * d
/-- Loop variables `V d = 152 + d`. -/ def V (d : ℕ) : ℕ := 152 + d
/-- Loop counters `C d = 192 + d`. -/ def C (d : ℕ) : ℕ := 192 + d
/-- The loop count register. -/ def NR : ℕ := 232

/-! ## Word expressions -/

/-- Word expressions: literals, the column, loop variables, heap loads, operations. -/
inductive WE where
  | lit (w : Word)
  | col
  | var (j : ℕ)
  | ld (a : WE)
  | op (o : XOp) (a b : WE)

/-- The temporaries a word expression needs above its own. -/
def WE.dep : WE → ℕ
  | .ld a => a.dep
  | .op _ a b => max a.dep (b.dep + 1)
  | _ => 0

/-- Compile a word expression into `T k`. -/
def wc : WE → ℕ → XIR
  | .lit w, k => .blk [.const (T k) w]
  | .col, k => .blk [.op .or (T k) xR xR]
  | .var j, k => .blk [.op .or (T k) (V j) (V j)]
  | .ld a, k => .seq (wc a k) (.load (T k) (T k))
  | .op o a b, k => .seq (wc a k) (.seq (wc b (k + 1)) (.blk [.op o (T k) (T k) (T (k + 1))]))

/-- The value of a word expression (`hp`: the heap). -/
def wden (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) : WE → Word
  | .lit w => w
  | .col => xw
  | .var j => venv j
  | .ld a => hp (wden venv xw hp a).toNat
  | .op o a b => o.eval (wden venv xw hp a) (wden venv xw hp b)

/-- Loads read the heap (`≥ regs`). -/
def wok (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) : WE → Prop
  | .ld a => wok venv xw hp a ∧ regs ≤ (wden venv xw hp a).toNat
  | .op _ a b => wok venv xw hp a ∧ wok venv xw hp b
  | _ => True

/-- The loop variables a word expression names lie in `Vs`. -/
def WRf (Vs : ℕ → Prop) : WE → Prop
  | .var j => Vs j
  | .ld a => WRf Vs a
  | .op _ a b => WRf Vs a ∧ WRf Vs b
  | _ => True

theorem regs_eq : regs = 256 := rfl

theorem wc_wf : ∀ (a : WE) (k : ℕ), WF (wc a k)
  | .lit _, k => by simp [wc, WF, Prim.dst, T]; omega
  | .col, k => by simp [wc, WF, Prim.dst, T]; omega
  | .var _, k => by simp [wc, WF, Prim.dst, T]; omega
  | .ld a, k => ⟨wc_wf a k, by show 4 ≤ T k; simp only [T]; omega⟩
  | .op _ a b, k => ⟨wc_wf a k, wc_wf b (k + 1), by simp [WF, Prim.dst, T]; omega⟩

theorem wc_writes : ∀ (a : WE) (k i : ℕ), Writes (wc a k) i → T k ≤ i ∧ i < T (k + a.dep + 1)
  | .lit _, k, i, h => by simp [wc, Writes, Prim.dst, T, WE.dep] at h ⊢; omega
  | .col, k, i, h => by simp [wc, Writes, Prim.dst, T, WE.dep] at h ⊢; omega
  | .var _, k, i, h => by simp [wc, Writes, Prim.dst, T, WE.dep] at h ⊢; omega
  | .ld a, k, i, h => by
    rcases h with h | h
    · have := wc_writes a k i h; simp only [WE.dep]; exact this
    · simp only [Writes] at h; subst h; simp only [T, WE.dep]; omega
  | .op _ a b, k, i, h => by
    rcases h with h | h | h
    · have := wc_writes a k i h; simp only [WE.dep, T] at this ⊢; omega
    · have := wc_writes b (k + 1) i h; simp only [WE.dep, T] at this ⊢; omega
    · simp [Writes, Prim.dst, T, WE.dep] at h ⊢; omega

theorem wc_lok : ∀ (a : WE) (k : ℕ), k + a.dep < 24 → LoK (wc a k)
  | .lit _, k, h => by simp [wc, LoK, Prim.dst, T, regs]; omega
  | .col, k, h => by simp [wc, LoK, Prim.dst, T, regs]; omega
  | .var _, k, h => by simp [wc, LoK, Prim.dst, T, regs]; omega
  | .ld a, k, h => ⟨wc_lok a k (by simpa [WE.dep] using h), by simp only [LoK, T, regs]; omega⟩
  | .op _ a b, k, h => by
    simp only [WE.dep] at h
    exact ⟨wc_lok a k (by omega), wc_lok b (k + 1) (by omega), by simp [LoK, Prim.dst, T, regs]; omega⟩

/-- **Word expressions compute their value** into `T k`. -/
theorem wc_spec (I : Array Word) {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {Vs : ℕ → Prop} :
    ∀ (a : WE) (k : ℕ) (s : St), Inv s.M → k + a.dep < 24 → WRf Vs a → wok venv xw hp a →
      (∀ j, Vs j → j < 40 ∧ rd s.M (V j) = venv j) → rd s.M xR = xw → (∀ i, regs ≤ i → rd s.M i = hp i) →
      rd (semXIR I (wc a k) s).M (T k) = wden venv xw hp a
  | .lit w, k, s, hM, hk, _, _, _, _, _ => by
    have hs := hM.1
    simp only [wc, semXIR, runPrims, List.foldl, Prim.run, wden]
    exact rd_set_self (by simp only [T, regs] at *; omega)
  | .col, k, s, hM, hk, _, _, _, hx, _ => by
    have hs := hM.1
    simp only [wc, semXIR, runPrims, List.foldl, Prim.run, wden]
    rw [rd_set_self (by simp only [T, regs] at *; omega), hx]; simp
  | .var j, k, s, hM, hk, hR, _, hV, _, _ => by
    have hs := hM.1
    simp only [wc, semXIR, runPrims, List.foldl, Prim.run, wden]
    rw [rd_set_self (by simp only [T, regs] at *; omega), (hV j hR).2]; simp
  | .ld a, k, s, hM, hk, hR, ho, hV, hx, hh => by
    have hs := hM.1
    have ha := wc_spec I a k s hM (by simpa [WE.dep] using hk) hR ho.1 hV hx hh
    have hI1 : Inv (semXIR I (wc a k) s).M := inv_sem I (wc_wf a k) hM
    have hs1 := hI1.1
    show rd ((semXIR I (wc a k) s).M.setIfInBounds (T k)
      (rd (semXIR I (wc a k) s).M (rd (semXIR I (wc a k) s).M (T k)).toNat)) (T k) = _
    rw [rd_set_self (by simp only [T, regs] at *; omega), ha, hframeK I _ s _ _ ho.2, hh _ ho.2]
    · rfl
    · exact wc_lok a k (by simpa [WE.dep] using hk)
  | .op o a b, k, s, hM, hk, hR, ho, hV, hx, hh => by
    simp only [WE.dep] at hk
    have hs := hM.1
    have ha := wc_spec I a k s hM (by omega) hR.1 ho.1 hV hx hh
    set s1 := semXIR I (wc a k) s
    have hI1 : Inv s1.M := inv_sem I (wc_wf a k) hM
    have hfr1 : ∀ i, i < regs → ¬ (T k ≤ i ∧ i < T (k + a.dep + 1)) → rd s1.M i = rd s.M i :=
      fun i hi hn => frame I _ s (wc_wf a k) hM i hi fun h => hn (wc_writes a k i h)
    have hV1 : ∀ j, Vs j → j < 40 ∧ rd s1.M (V j) = venv j := fun j hj =>
      ⟨(hV j hj).1, by rw [hfr1 _ (by have := (hV j hj).1; simp only [V, regs]; omega)
        (by have := (hV j hj).1; simp only [V, T]; omega)]; exact (hV j hj).2⟩
    have hx1 : rd s1.M xR = xw := by rw [hfr1 _ (by decide) (by simp only [xR, T]; omega)]; exact hx
    have hh1 : ∀ i, regs ≤ i → rd s1.M i = hp i := fun i hi => by
      rw [hframeK I _ s (wc_lok a k (by omega)) i hi]; exact hh i hi
    have hb := wc_spec I b (k + 1) s1 hI1 (by omega) hR.2 ho.2 hV1 hx1 hh1
    set s2 := semXIR I (wc b (k + 1)) s1
    have hI2 : Inv s2.M := inv_sem I (wc_wf b (k + 1)) hI1
    have hs2 := hI2.1
    have ha2 : rd s2.M (T k) = wden venv xw hp a := by
      rw [frame I _ s1 (wc_wf b (k + 1)) hI1 _ (by simp only [T, regs]; omega)
        (fun h => by have := wc_writes b (k + 1) _ h; simp only [T] at this; omega)]
      exact ha
    show rd (runPrims [.op o (T k) (T k) (T (k + 1))] s2.M) (T k) = _
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [T, regs] at *; omega), ha2, hb]
    rfl

/-! ## `E2` expressions -/

/-- `E2` expressions: constants, heap pairs, points of words, let variables, ring operations,
`Σ`/`Π` over `range n` (the variable at the binder's depth), a word-guarded `if`, `let`, `τ`. -/
inductive EE where
  | cst (a b : Word)
  | cell (A : WE)
  | pt (A : WE)
  | lv (j : ℕ)
  | add (a b : EE)
  | mul (a b : EE)
  | inv (a : EE)
  | sum (n : ℕ) (e : EE)
  | prod (n : ℕ) (e : EE)
  | ite (c : WE) (a b : EE)
  | letE (a b : EE)
  | tau (a : EE)

/-- The depth an expression needs above its own. -/
def EE.dep : EE → ℕ
  | .add a b => max a.dep (b.dep + 1)
  | .mul a b => max a.dep (b.dep + 1)
  | .inv a => a.dep
  | .tau a => a.dep
  | .sum _ e => e.dep + 1
  | .prod _ e => e.dep + 1
  | .ite _ a b => max a.dep b.dep
  | .letE a b => max a.dep (b.dep + 1)
  | _ => 0

/-- The largest word-expression depth inside. -/
def EE.wd : EE → ℕ
  | .cell A => A.dep
  | .pt A => A.dep
  | .add a b => max a.wd b.wd
  | .mul a b => max a.wd b.wd
  | .letE a b => max a.wd b.wd
  | .inv a => a.wd
  | .tau a => a.wd
  | .sum _ a => a.wd
  | .prod _ a => a.wd
  | .ite c a b => max c.dep (max a.wd b.wd)
  | _ => 0

/-- The mask `2^32 − 1`. -/ def mask32 : Word := toWord (2 ^ 32 - 1)

/-- `D d := D j`. -/
def movD (d j : ℕ) : List Prim := [.op .or (D d) (D j) (D j), .op .or (D d + 1) (D j + 1) (D j + 1)]

/-- **The compiler**: the value of `e` into `D d`. -/
def comp : EE → ℕ → XIR
  | .cst a b, d => .blk [.const (D d) a, .const (D d + 1) b]
  | .cell A, d => .seq (wc A 0) (.seq (.load (D d) (T 0))
      (.seq (.blk [.op .add (T 0) (T 0) cOne]) (.load (D d + 1) (T 0))))
  | .pt A, d => .seq (wc A 0) (.seq (copyPoint (D d) (T 0)) (.blk [.const (D d + 1) 0]))
  | .lv j, d => .blk (movD d j)
  | .add a b, d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (addE2C (D d) (D d) (D (d + 1)))))
  | .mul a b, d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (mulE2C (D d) (D d) (D (d + 1)))))
  | .inv a, d => .seq (comp a d) (.blk (invE2C (D d) (D d)))
  | .sum n e, d => .seq (.blk [.const (D d) 0, .const (D d + 1) 0, .const NR (toWord n)])
      (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
        (.seq (comp e (d + 1)) (.blk (addE2C (D d) (D d) (D (d + 1)))))))
  | .prod n e, d => .seq (.blk [.const (D d) 1, .const (D d + 1) 0, .const NR (toWord n)])
      (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
        (.seq (comp e (d + 1)) (.blk (mulE2C (D d) (D d) (D (d + 1)))))))
  | .ite c a b, d => .seq (wc c 0) (.ite (T 0) (comp a d) (comp b d))
  | .letE a b, d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (movD d (d + 1))))
  | .tau a, d => .seq (comp a d) (.seq (.blk [.op .or (T 0) (D d) (D d)])
      (.seq (basisCode (T 0) gates.reverse) (.seq (.blk [.const (T 1) mask32, .op .and (T 0) (T 0) (T 1)])
        (.seq (copyPoint (D d) (T 0)) (.blk [.const (D d + 1) 0])))))

/-- **The value** of an expression at depth `d` (`env`: lets, `venv`: loop variables, `xw`: the
column word, `hp`: the heap). -/
noncomputable def eden : EE → ℕ → (ℕ → E2) → (ℕ → Word) → Word → (ℕ → Word) → E2
  | .cst a b, _, _, _, _, _ => ⟨wK a, wK b⟩
  | .cell A, _, _, venv, xw, hp =>
      ⟨wK (hp (wden venv xw hp A).toNat), wK (hp ((wden venv xw hp A).toNat + 1))⟩
  | .pt A, _, _, venv, xw, hp => ⟨wK (toWord (encode (wden venv xw hp A).toNat)), wK 0⟩
  | .lv j, _, env, _, _, _ => env j
  | .add a b, d, env, venv, xw, hp => eden a d env venv xw hp + eden b (d + 1) env venv xw hp
  | .mul a b, d, env, venv, xw, hp => eden a d env venv xw hp * eden b (d + 1) env venv xw hp
  | .inv a, d, env, venv, xw, hp => (eden a d env venv xw hp)⁻¹
  | .sum n e, d, env, venv, xw, hp =>
      ∑ v ∈ range n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .prod n e, d, env, venv, xw, hp =>
      ∏ v ∈ range n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .ite c a b, d, env, venv, xw, hp =>
      if wden venv xw hp c = 0 then eden b d env venv xw hp else eden a d env venv xw hp
  | .letE a b, d, env, venv, xw, hp =>
      eden b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp
  | .tau a, d, env, venv, xw, hp =>
      ⟨wK (toWord (encode (decode (eden a d env venv xw hp).re.toBitVec.toNat % 2 ^ 32))), wK 0⟩

/-- **Run-time validity**: heap reads at `≥ regs` (no wrap), loop counts below `2^64`. -/
def eok : EE → ℕ → (ℕ → E2) → (ℕ → Word) → Word → (ℕ → Word) → Prop
  | .cst _ _, _, _, _, _, _ => True
  | .cell A, _, _, venv, xw, hp => wok venv xw hp A ∧ regs ≤ (wden venv xw hp A).toNat ∧
      (wden venv xw hp A).toNat + 1 < 2 ^ 64
  | .pt A, _, _, venv, xw, hp => wok venv xw hp A
  | .lv _, _, _, _, _, _ => True
  | .add a b, d, env, venv, xw, hp => eok a d env venv xw hp ∧ eok b (d + 1) env venv xw hp
  | .mul a b, d, env, venv, xw, hp => eok a d env venv xw hp ∧ eok b (d + 1) env venv xw hp
  | .inv a, d, env, venv, xw, hp => eok a d env venv xw hp
  | .sum n e, d, env, venv, xw, hp =>
      n < 2 ^ 64 ∧ ∀ v < n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .prod n e, d, env, venv, xw, hp =>
      n < 2 ^ 64 ∧ ∀ v < n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .ite c a b, d, env, venv, xw, hp => wok venv xw hp c ∧
      (if wden venv xw hp c = 0 then eok b d env venv xw hp else eok a d env venv xw hp)
  | .letE a b, d, env, venv, xw, hp => eok a d env venv xw hp ∧
      eok b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp
  | .tau a, d, env, venv, xw, hp => eok a d env venv xw hp

/-- **Scoping**: let variables in `L`, loop variables in `Vs` (binders extend them at their depth). -/
def Rf : EE → ℕ → (ℕ → Prop) → (ℕ → Prop) → Prop
  | .cst _ _, _, _, _ => True
  | .cell A, _, _, Vs => WRf Vs A
  | .pt A, _, _, Vs => WRf Vs A
  | .lv j, _, L, _ => L j
  | .add a b, d, L, Vs => Rf a d L Vs ∧ Rf b (d + 1) L Vs
  | .mul a b, d, L, Vs => Rf a d L Vs ∧ Rf b (d + 1) L Vs
  | .inv a, d, L, Vs => Rf a d L Vs
  | .tau a, d, L, Vs => Rf a d L Vs
  | .sum _ e, d, L, Vs => Rf e (d + 1) L (fun j => Vs j ∨ j = d)
  | .prod _ e, d, L, Vs => Rf e (d + 1) L (fun j => Vs j ∨ j = d)
  | .ite c a b, d, L, Vs => WRf Vs c ∧ Rf a d L Vs ∧ Rf b d L Vs
  | .letE a b, d, L, Vs => Rf a d L Vs ∧ Rf b (d + 1) (fun j => L j ∨ j = d) Vs

/-! ## The context and the written registers -/

/-- The registers a compiled expression at depth `d` may write. -/
def InW (d i : ℕ) : Prop :=
  (4 ≤ i ∧ i < 24) ∨ (40 ≤ i ∧ i < 64) ∨ (D d ≤ i ∧ i < 152) ∨ (V d ≤ i ∧ i < 192) ∨
    (C d ≤ i ∧ i < 232) ∨ i = NR

/-- **The context** at depth `d`. -/
structure Ctx (d : ℕ) (L Vs : ℕ → Prop) (env : ℕ → E2) (venv : ℕ → Word) (xw : Word)
    (hp : ℕ → Word) (M : Mem) : Prop where
  inv : Inv M
  lets : ∀ j, L j → j < d ∧ rdE2 M (D j) = env j
  vars : ∀ j, Vs j → j < d ∧ rd M (V j) = venv j
  col : rd M xR = xw
  heap : ∀ i, regs ≤ i → rd M i = hp i

theorem rdE2_congr' {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold Lvm6.X.rdE2 rdK
  rw [h0, h1]

theorem Ctx.frame {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M M' : Mem}
    (h : Ctx d L Vs env venv xw hp M) (hd : d ≤ 39) (hI : Inv M')
    (hr : ∀ i, i < regs → ¬ InW d i → rd M' i = rd M i) (hh : ∀ i, regs ≤ i → rd M' i = rd M i) :
    Ctx d L Vs env venv xw hp M' := by
  refine ⟨hI, fun j hj => ⟨(h.lets j hj).1, ?_⟩, fun j hj => ⟨(h.vars j hj).1, ?_⟩, ?_, fun i hi => ?_⟩
  · have := (h.lets j hj).1
    rw [rdE2_congr' (hr (D j) (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))
      (hr (D j + 1) (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))]
    exact (h.lets j hj).2
  · have := (h.vars j hj).1
    rw [hr _ (by simp only [V, regs]; omega) (by simp only [InW, D, V, C, NR]; omega)]
    exact (h.vars j hj).2
  · rw [hr _ (by decide) (by simp only [InW, D, V, C, NR, xR]; omega)]; exact h.col
  · rw [hh i hi]; exact h.heap i hi

theorem Ctx.mono {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem}
    (h : Ctx d L Vs env venv xw hp M) : Ctx (d + 1) L Vs env venv xw hp M :=
  ⟨h.inv, fun j hj => ⟨by have := (h.lets j hj).1; omega, (h.lets j hj).2⟩,
    fun j hj => ⟨by have := (h.vars j hj).1; omega, (h.vars j hj).2⟩, h.col, h.heap⟩

theorem Ctx.bindL {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem}
    (h : Ctx d L Vs env venv xw hp M) {a : E2} (ha : rdE2 M (D d) = a) :
    Ctx (d + 1) (fun j => L j ∨ j = d) Vs (Function.update env d a) venv xw hp M := by
  refine ⟨h.inv, fun j hj => ?_, fun j hj => ⟨by have := (h.vars j hj).1; omega, (h.vars j hj).2⟩,
    h.col, h.heap⟩
  rcases hj with hj | rfl
  · have := (h.lets j hj).1
    refine ⟨by omega, ?_⟩
    rw [Function.update_of_ne (show j ≠ d by omega)]; exact (h.lets j hj).2
  · exact ⟨by omega, by rw [Function.update_self]; exact ha⟩

theorem Ctx.bindV {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem}
    (h : Ctx d L Vs env venv xw hp M) {w : Word} (hw : rd M (V d) = w) :
    Ctx (d + 1) L (fun j => Vs j ∨ j = d) env (Function.update venv d w) xw hp M := by
  refine ⟨h.inv, fun j hj => ⟨by have := (h.lets j hj).1; omega, (h.lets j hj).2⟩, fun j hj => ?_,
    h.col, h.heap⟩
  rcases hj with hj | rfl
  · have := (h.vars j hj).1
    refine ⟨by omega, ?_⟩
    rw [Function.update_of_ne (show j ≠ d by omega)]; exact (h.vars j hj).2
  · exact ⟨by omega, by rw [Function.update_self]; exact hw⟩

/-- **A program writing only `InW d`** (and no heap) keeps the context. -/
theorem Ctx.run (I : Array Word) {P : XIR} {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {s : St}
    (h : Ctx d L Vs env venv xw hp s.M) (hd : d ≤ 39) (hwf : WF P) (hlo : LoK P)
    (hw : ∀ i, Writes P i → InW d i) : Ctx d L Vs env venv xw hp (semXIR I P s).M :=
  h.frame hd (inv_sem I hwf h.inv) (fun i hi hn => Lvm.X.frame I P s hwf h.inv i hi fun hW => hn (hw i hW))
    (fun i hi => hframeK I P s hlo i hi)

/-! ## Static facts of the compiled code -/

theorem lok_basis (r : ℕ) (hr : r < regs) : ∀ gs, LoK (basisCode r gs)
  | [] => by simp [basisCode, LoK]
  | g :: gs => ⟨by simp [LoK, shearCode, Prim.dst, regs] at hr ⊢; omega, lok_basis r hr gs⟩

theorem writes_basis {r i : ℕ} (gs : List Shear) (h : Writes (basisCode r gs) i) :
    i = r ∨ i = 7 ∨ i = 8 := by
  by_contra hn
  simp only [not_or] at hn
  exact basis_no_write r i hn.1 hn.2.1 hn.2.2 gs h

theorem lok_copyPoint (d b : ℕ) (hd : d < regs) : LoK (copyPoint d b) :=
  ⟨by simp [LoK, Prim.dst]; exact hd, lok_basis d hd gates⟩

theorem writes_copyPoint {d b i : ℕ} (h : Writes (copyPoint d b) i) : i = d ∨ i = 7 ∨ i = 8 := by
  rcases h with h | h
  · simp [Writes, Prim.dst] at h; omega
  · exact writes_basis gates h

theorem dstOk_writes {d i : ℕ} {ps : List Prim} (h : DstOk d ps) (hw : Writes (.blk ps) i) :
    (5 ≤ i ∧ i < 24) ∨ i = d ∨ i = d + 1 := by
  obtain ⟨p, hp, rfl⟩ := hw
  exact h p hp

theorem dstOk_lok {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : d + 1 < regs) : LoK (.blk ps) :=
  fun p hp => by have := h p hp; simp only [regs] at *; omega

theorem dstOk_wf {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : 4 ≤ d) : WF (.blk ps) :=
  fun p hp => by have := h p hp; omega

theorem InW_mono {d i : ℕ} (h : InW (d + 1) i) : InW d i := by
  simp only [InW, D, V, C, NR] at *; omega

theorem wc_InW {A : WE} {d i : ℕ} (hA : A.dep ≤ 20) (h : Writes (wc A 0) i) : InW d i := by
  have := wc_writes A 0 i h; simp only [InW, T] at *; omega

/-- **What compiled code writes.** -/
theorem comp_writes : ∀ (e : EE) (d : ℕ), d + e.dep ≤ 38 → e.wd ≤ 20 → ∀ i, Writes (comp e d) i → InW d i
  | .cst _ _, d, _, _, i, h => by
    simp [comp, Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
  | .cell A, d, hd, hw, i, h => by
    simp only [EE.wd] at hw
    rcases h with h | h | h | h
    · exact wc_InW hw h
    · simp only [Writes] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
    · simp [Writes, Prim.dst, T] at h; simp only [InW]; omega
    · simp only [Writes] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
  | .pt A, d, hd, hw, i, h => by
    simp only [EE.wd] at hw
    rcases h with h | h | h
    · exact wc_InW hw h
    · rcases writes_copyPoint h with h | h | h <;> simp only [InW, D, V, C, NR, EE.dep] at * <;> omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
  | .lv j, d, hd, _, i, h => by
    simp [comp, movD, Writes, Prim.dst] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
  | .add a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact InW_mono (comp_writes b (d + 1) (by omega) (by omega) i h)
    · rcases dstOk_writes (addE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .mul a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact InW_mono (comp_writes b (d + 1) (by omega) (by omega) i h)
    · rcases dstOk_writes (mulE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .inv a, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · rcases dstOk_writes (invE2C_dst _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .sum n e, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · simp only [InW, D, V, C, NR] at *; omega
    · simp only [cTmp] at h; simp only [InW]; omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · exact InW_mono (comp_writes e (d + 1) (by omega) hw i h)
    · rcases dstOk_writes (addE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .prod n e, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · simp only [InW, D, V, C, NR] at *; omega
    · simp only [cTmp] at h; simp only [InW]; omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · exact InW_mono (comp_writes e (d + 1) (by omega) hw i h)
    · rcases dstOk_writes (mulE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .ite c a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact wc_InW (by omega) h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact comp_writes b d (by omega) (by omega) i h
  | .letE a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact InW_mono (comp_writes b (d + 1) (by omega) (by omega) i h)
    · simp [movD, Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
  | .tau a, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · simp [Writes, Prim.dst] at h; simp only [InW, T] at *; omega
    · rcases writes_basis _ h with h | h | h <;> simp only [InW, T] at * <;> omega
    · simp [Writes, Prim.dst] at h; simp only [InW, T] at *; omega
    · rcases writes_copyPoint h with h | h | h <;> simp only [InW, D, V, C, NR, EE.dep] at * <;> omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega

theorem body_not_C {e : EE} {d : ℕ} (hd : d + 1 + e.dep ≤ 38) (hw : e.wd ≤ 20) (M : List Prim)
    (hM : DstOk (D d) M) :
    ¬ Writes (.seq (.blk [.op .sub (V d) (C d) cOne]) (.seq (comp e (d + 1)) (.blk M))) (C d) := by
  rintro (h | h | h)
  · simp [Writes, Prim.dst, V, C] at h
  · have := comp_writes e (d + 1) hd hw _ h; simp only [InW, D, V, C, NR] at this; omega
  · rcases dstOk_writes hM h with h | h | h <;> simp only [D, C] at h <;> omega

theorem comp_wf : ∀ (e : EE) (d : ℕ), d + e.dep ≤ 38 → e.wd ≤ 20 → WF (comp e d)
  | .cst _ _, d, _, _ => by simp [comp, WF, Prim.dst, D]; omega
  | .cell A, d, _, _ => ⟨wc_wf A 0, by show 4 ≤ D d; simp only [D]; omega,
      by simp [WF, Prim.dst, T], by show 4 ≤ D d + 1; simp only [D]; omega⟩
  | .pt A, d, _, _ => ⟨wc_wf A 0, copyPoint_wf _ _ (by simp only [D]; omega),
      by simp [WF, Prim.dst, D]; omega⟩
  | .lv j, d, _, _ => by simp [comp, movD, WF, Prim.dst, D]; omega
  | .add a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), comp_wf b (d + 1) (by omega) (by omega),
      dstOk_wf (addE2C_dst _ _ _) (by simp only [D]; omega)⟩
  | .mul a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), comp_wf b (d + 1) (by omega) (by omega),
      dstOk_wf (mulE2C_dst _ _ _) (by simp only [D]; omega)⟩
  | .inv a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), dstOk_wf (invE2C_dst _ _) (by simp only [D]; omega)⟩
  | .sum n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    refine ⟨by simp [WF, Prim.dst, D, NR]; omega, ⟨by simp only [C, NR, cTmp]; omega,
      by simp only [C, regs]; omega, body_not_C (by omega) hw _ (addE2C_dst _ _ _),
      by simp [WF, Prim.dst, V]; omega, comp_wf e (d + 1) (by omega) hw,
      dstOk_wf (addE2C_dst _ _ _) (by simp only [D]; omega)⟩⟩
  | .prod n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    refine ⟨by simp [WF, Prim.dst, D, NR]; omega, ⟨by simp only [C, NR, cTmp]; omega,
      by simp only [C, regs]; omega, body_not_C (by omega) hw _ (mulE2C_dst _ _ _),
      by simp [WF, Prim.dst, V]; omega, comp_wf e (d + 1) (by omega) hw,
      dstOk_wf (mulE2C_dst _ _ _) (by simp only [D]; omega)⟩⟩
  | .ite c a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_wf c 0, comp_wf a d (by omega) (by omega), comp_wf b d (by omega) (by omega)⟩
  | .letE a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), comp_wf b (d + 1) (by omega) (by omega),
      by simp [movD, WF, Prim.dst, D]; omega⟩
  | .tau a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), by simp [WF, Prim.dst, T],
      basis_wf _ (by simp only [T]; omega) _, by simp [WF, Prim.dst, T],
      copyPoint_wf _ _ (by simp only [D]; omega), by simp [WF, Prim.dst, D]; omega⟩

theorem comp_lok : ∀ (e : EE) (d : ℕ), d + e.dep ≤ 38 → e.wd ≤ 20 → LoK (comp e d)
  | .cst _ _, d, hd, _ => by simp [comp, LoK, Prim.dst, D, regs, EE.dep] at *; omega
  | .cell A, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_lok A 0 (by omega), by simp only [LoK, D, regs]; omega,
      by simp [LoK, Prim.dst, T, regs], by simp only [LoK, D, regs]; omega⟩
  | .pt A, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_lok A 0 (by omega), lok_copyPoint _ _ (by simp only [D, regs]; omega),
      by simp [LoK, Prim.dst, D, regs]; omega⟩
  | .lv j, d, hd, _ => by simp [comp, movD, LoK, Prim.dst, D, regs, EE.dep] at *; omega
  | .add a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), comp_lok b (d + 1) (by omega) (by omega),
      dstOk_lok (addE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .mul a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), comp_lok b (d + 1) (by omega) (by omega),
      dstOk_lok (mulE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .inv a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), dstOk_lok (invE2C_dst _ _) (by simp only [D, regs]; omega)⟩
  | .sum n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨by simp [LoK, Prim.dst, D, NR, regs]; omega, by simp only [C, regs]; omega,
      by simp [LoK, Prim.dst, V, regs]; omega, comp_lok e (d + 1) (by omega) hw,
      dstOk_lok (addE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .prod n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨by simp [LoK, Prim.dst, D, NR, regs]; omega, by simp only [C, regs]; omega,
      by simp [LoK, Prim.dst, V, regs]; omega, comp_lok e (d + 1) (by omega) hw,
      dstOk_lok (mulE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .ite c a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_lok c 0 (by omega), comp_lok a d (by omega) (by omega), comp_lok b d (by omega) (by omega)⟩
  | .letE a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), comp_lok b (d + 1) (by omega) (by omega),
      by simp [movD, LoK, Prim.dst, D, regs]; omega⟩
  | .tau a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), by simp [LoK, Prim.dst, T, regs],
      lok_basis _ (by simp only [T, regs]; omega) _, by simp [LoK, Prim.dst, T, regs],
      lok_copyPoint _ _ (by simp only [D, regs]; omega), by simp [LoK, Prim.dst, D, regs]; omega⟩

/-! ## The compiler is correct -/

theorem rdE2_mk (M : Mem) (r : ℕ) : rdE2 M r = ⟨wK (rd M r), wK (rd M (r + 1))⟩ := rfl

theorem sem_blk (I : Array Word) (ps : List Prim) (t : St) : semXIR I (.blk ps) t = ⟨runPrims ps t.M, t.o⟩ :=
  rfl

theorem sem_seq (I : Array Word) (p q : XIR) (t : St) : semXIR I (.seq p q) t = semXIR I q (semXIR I p t) :=
  rfl

theorem sem_load (I : Array Word) (d a : ℕ) (t : St) :
    semXIR I (.load d a) t = ⟨t.M.setIfInBounds d (rd t.M (rd t.M a).toNat), t.o⟩ := rfl

theorem Ctx.wcV {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem} (h : Ctx d L Vs env venv xw hp M)
    (hd : d ≤ 39) : ∀ j, Vs j → j < 40 ∧ rd M (V j) = venv j :=
  fun j hj => ⟨by have := (h.vars j hj).1; omega, (h.vars j hj).2⟩

theorem cOne_val {M : Mem} (hM : Inv M) : rd M cOne = 1 := hM.2 0 (by decide)

theorem toNat_add_one {w : Word} (h : w.toNat + 1 < 2 ^ 64) : (XOp.add.eval w 1).toNat = w.toNat + 1 := by
  show (w + 1).toNat = _
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem and_mask_toNat {n : ℕ} (hn : n < 2 ^ 64) : (XOp.and.eval (toWord n) mask32).toNat = n % 2 ^ 32 := by
  show (toWord n &&& toWord (2 ^ 32 - 1)).toNat = _
  rw [BitVec.toNat_and, toNat_toWord hn, toNat_toWord (by norm_num), Nat.and_two_pow_sub_one_eq_mod]

theorem sub_one_word {m : ℕ} (hm : m + 1 < 2 ^ 64) : XOp.sub.eval (toWord (m + 1)) 1 = toWord m := by
  rw [show (1 : Word) = toWord 1 from rfl, sub_toWord hm (by omega)]; rfl

/-- **The loop of a `Σ`/`Π`.** -/
theorem loop_fold (I : Array Word) {d n : ℕ} {e : EE} {L Vs : ℕ → Prop} {env venv xw hp}
    (hn : n < 2 ^ 64) (hd : d + 1 + e.dep ≤ 38) (hw : e.wd ≤ 20) (f : ℕ → E2)
    (IH : ∀ v < n, ∀ t : St, Ctx (d + 1) L (fun j => Vs j ∨ j = d) env (Function.update venv d (toWord v)) xw hp t.M →
      rdE2 (semXIR I (comp e (d + 1)) t).M (D (d + 1)) = f v)
    (Mc : List Prim) (hMc : DstOk (D d) Mc) (g : E2 → E2 → E2)
    (hg : ∀ M : Mem, Inv M → rdE2 (runPrims Mc M) (D d) = g (rdE2 M (D d)) (rdE2 M (D (d + 1))))
    (F : ℕ → E2) (hF : ∀ m < n, F m = g (F (m + 1)) (f m))
    (s : St) (hs : Ctx d L Vs env venv xw hp s.M) (h0 : rdE2 s.M (D d) = F n) (hN : rd s.M NR = toWord n) :
    let r := semXIR I (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
      (.seq (comp e (d + 1)) (.blk Mc)))) s
    rdE2 r.M (D d) = F 0 ∧ Ctx d L Vs env venv xw hp r.M := by
  intro r
  have hd39 : d ≤ 39 := by omega
  let P : ℕ → St → Prop := fun j t =>
    Ctx d L Vs env venv xw hp t.M ∧ rd t.M (C d) = toWord (n - j) ∧ rdE2 t.M (D d) = F (n - j)
  have hfin : P n r := by
    refine loopK_run I _ P s hs.inv (by simp only [C]; omega) (by simp only [C, regs]; omega)
      (by simp only [NR, C]; omega) hN hn ?_ ?_
    · have hfr : ∀ i, i ≠ C d → i ≠ cTmp → rd (entryK (C d) NR (toWord n) s.M) i = rd s.M i :=
        fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
      refine ⟨hs.frame hd39 (inv_entryK hs.inv (by simp only [C]; omega))
        (fun i _ hn' => hfr i (fun h => hn' (by simp only [InW, h, C]; omega))
          (fun h => hn' (by simp only [InW, h, cTmp]; omega)))
        (fun i hi => hfr i (by simp only [C, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)),
        ?_, ?_⟩
      · exact entryK_count hs.inv (by simp only [C]; omega) (by simp only [C, regs]; omega)
          (by simp only [NR, C]; omega) hN
      · show rdE2 (entryK (C d) NR (toWord n) s.M) (D d) = F (n - 0)
        rw [rdE2_congr' (hfr _ (by simp only [D, C]; omega) (by simp only [D, cTmp]; omega))
          (hfr _ (by simp only [D, C]; omega) (by simp only [D, cTmp]; omega)), h0, Nat.sub_zero]
    · intro j t hj ⟨hc, hC, hA⟩
      have hs := hc.inv.1
      set m := n - j - 1 with hm
      have hnj : n - j = m + 1 := by omega
      -- the loop variable
      set t1 := semXIR I (.blk [.op .sub (V d) (C d) cOne]) t
      have hv1 : rd t1.M (V d) = toWord m := by
        show rd (runPrims [.op .sub (V d) (C d) cOne] t.M) (V d) = _
        simp only [runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [V, regs] at *; omega), hC, cOne_val hc.inv, hnj,
          sub_one_word (by omega)]
      have hfr1 : ∀ i, i ≠ V d → rd t1.M i = rd t.M i := fun i hi => by
        show rd (runPrims [.op .sub (V d) (C d) cOne] t.M) i = _
        simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)
      have hw1 : WF (.blk [.op .sub (V d) (C d) cOne]) := by simp [WF, Prim.dst, V]; omega
      have hl1 : LoK (.blk [.op .sub (V d) (C d) cOne]) := by simp [LoK, Prim.dst, V, regs]; omega
      have hc1 : Ctx d L Vs env venv xw hp t1.M := hc.run I hd39 hw1 hl1 (fun i h => by
        obtain ⟨p, hp, rfl⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; simp only [InW, Prim.dst, V]; omega)
      -- the body
      set t2 := semXIR I (comp e (d + 1)) t1
      have hval := IH m (by omega) t1 (hc1.bindV hv1)
      have hwf2 := comp_wf e (d + 1) (by omega) hw
      have hfr2 : ∀ i, i < regs → ¬ InW (d + 1) i → rd t2.M i = rd t1.M i := fun i hi hn' =>
        Lvm.X.frame I _ t1 hwf2 hc1.inv i hi fun h => hn' (comp_writes e (d + 1) (by omega) hw i h)
      have hc2 : Ctx d L Vs env venv xw hp t2.M := hc1.run I hd39 hwf2 (comp_lok e (d + 1) (by omega) hw)
        (fun i h => InW_mono (comp_writes e (d + 1) (by omega) hw i h))
      have hA2 : rdE2 t2.M (D d) = F (m + 1) := by
        rw [rdE2_congr' (hfr2 _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))
          (hfr2 _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega)),
          rdE2_congr' (hfr1 _ (by simp only [D, V]; omega)) (hfr1 _ (by simp only [D, V]; omega)), hA, hnj]
      have hC2 : rd t2.M (C d) = toWord (m + 1) := by
        rw [hfr2 _ (by simp only [C, regs]; omega) (by simp only [InW, D, V, C, NR]; omega),
          hfr1 _ (by simp only [C, V]; omega), hC, hnj]
      -- the combine
      set t3 := semXIR I (.blk Mc) t2
      have hA3 : rdE2 t3.M (D d) = F m := by
        show rdE2 (runPrims Mc t2.M) (D d) = _
        rw [hg _ hc2.inv, hA2, hval, ← hF m (by omega)]
      have hc3 : Ctx d L Vs env venv xw hp t3.M := hc2.run I hd39 (dstOk_wf hMc (by simp only [D]; omega))
        (dstOk_lok hMc (by simp only [D, regs]; omega))
        (fun i h => by rcases dstOk_writes hMc h with h | h | h <;> simp only [InW, D] at h ⊢ <;> omega)
      have hC3 : rd t3.M (C d) = toWord (m + 1) := by
        rw [show t3.M = runPrims Mc t2.M from rfl,
          frame_of_dstOk hMc _ (by simp only [C]; omega) (by simp only [C, D]; omega)
            (by simp only [C, D]; omega), hC2]
      -- the decrement
      have e3 : semXIR I (.seq (.blk [.op .sub (V d) (C d) cOne]) (.seq (comp e (d + 1)) (.blk Mc))) t = t3 :=
        rfl
      rw [e3]
      have hs3 := hc3.inv.1
      refine ⟨hc3.frame hd39 (inv_decS hc3.inv (by simp only [C]; omega))
        (fun i _ hn' => rd_decS (fun h => hn' (by simp only [InW, ← h, C]; omega)) _)
        (fun i hi => rd_decS (by simp only [C, regs] at *; omega) _), ?_, ?_⟩
      · rw [show n - (j + 1) = m by omega]
        exact rd_decS_self hc3.inv (by simp only [C, regs]; omega) hC3 (by omega)
      · rw [show n - (j + 1) = m by omega, rdE2_congr' (rd_decS (by simp only [C, D]; omega) _)
          (rd_decS (by simp only [C, D]; omega) _)]
        exact hA3
  obtain ⟨hc, -, hA⟩ := hfin
  rw [Nat.sub_self] at hA
  exact ⟨hA, hc⟩

theorem e2_zero : (⟨wK 0, wK 0⟩ : E2) = 0 := rfl
theorem e2_one : (⟨wK 1, wK 0⟩ : E2) = 1 := rfl

theorem Ctx.runC (I : Array Word) {e : EE} {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {s : St}
    (h : Ctx d L Vs env venv xw hp s.M) (hd : d + e.dep ≤ 38) (hw : e.wd ≤ 20) :
    Ctx d L Vs env venv xw hp (semXIR I (comp e d) s).M :=
  h.run I (by omega) (comp_wf e d hd hw) (comp_lok e d hd hw) (comp_writes e d hd hw)

/-- After `comp b (d + 1)`, the pair `D d` is unchanged. -/
theorem comp_keepD (I : Array Word) {b : EE} {d : ℕ} (hd : d + 1 + b.dep ≤ 38) (hw : b.wd ≤ 20) (t : St)
    (ht : Inv t.M) : rdE2 (semXIR I (comp b (d + 1)) t).M (D d) = rdE2 t.M (D d) := by
  have hfr : ∀ i, i < regs → ¬ InW (d + 1) i → rd (semXIR I (comp b (d + 1)) t).M i = rd t.M i :=
    fun i hi hn' => Lvm.X.frame I _ t (comp_wf b (d + 1) hd hw) ht i hi fun h =>
      hn' (comp_writes b (d + 1) hd hw i h)
  exact rdE2_congr' (hfr _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))
    (hfr _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))

theorem opnd_D {d : ℕ} (hd : d ≤ 39) : E2K.Opnd (D d) := by simp only [E2K.Opnd, D, regs]; omega

theorem rd_load_self (I : Array Word) {d a : ℕ} {t : St} (hd : d < t.M.size) :
    rd (semXIR I (.load d a) t).M d = rd t.M (rd t.M a).toNat := rd_set_self hd

theorem rd_load_ne (I : Array Word) {d a i : ℕ} {t : St} (hi : d ≠ i) :
    rd (semXIR I (.load d a) t).M i = rd t.M i := rd_set_ne hi

theorem size_load (I : Array Word) (d a : ℕ) (t : St) : (semXIR I (.load d a) t).M.size = t.M.size :=
  size_set ..

theorem rd_op_self (I : Array Word) {o : XOp} {d a b : ℕ} {t : St} (hd : d < t.M.size) :
    rd (semXIR I (.blk [.op o d a b]) t).M d = o.eval (rd t.M a) (rd t.M b) := rd_set_self hd

theorem rd_op_ne (I : Array Word) {o : XOp} {d a b i : ℕ} {t : St} (hi : d ≠ i) :
    rd (semXIR I (.blk [.op o d a b]) t).M i = rd t.M i := rd_set_ne hi

theorem movD_spec {M : Mem} (hM : Inv M) {d j : ℕ} (hd : D d + 1 < regs) (hj : D d ≠ D j + 1) :
    rdE2 (runPrims (movD d j) M) (D d) = rdE2 M (D j) := by
  have hs := hM.1
  have h1 : D d < M.size := by omega
  have h2 : D d + 1 < M.size := by omega
  have n1 : D d + 1 ≠ D d := by omega
  rw [rdE2_mk, rdE2_mk]
  simp [movD, runPrims, Prim.run, rd_set, h1, h2, n1, hj]

theorem init_spec (I : Array Word) {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {s : St}
    (h : Ctx d L Vs env venv xw hp s.M) (hd : d ≤ 38) (a : Word) (n : ℕ) :
    let t := semXIR I (.blk [.const (D d) a, .const (D d + 1) 0, .const NR (toWord n)]) s
    Ctx d L Vs env venv xw hp t.M ∧ rdE2 t.M (D d) = ⟨wK a, wK 0⟩ ∧ rd t.M NR = toWord n := by
  intro t
  have hs := h.inv.1
  refine ⟨h.run I (by omega) (by simp [WF, Prim.dst, D, NR]; omega) (by simp [LoK, Prim.dst, D, NR, regs]; omega)
    (fun i hW => by
      obtain ⟨p, hp', rfl⟩ := hW
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;> simp only [Prim.dst, InW, D, V, C, NR] <;> first | omega | simp), ?_, ?_⟩
  · have h1 : D d < s.M.size := by simp only [D, regs] at *; omega
    have h2 : D d + 1 < s.M.size := by simp only [D, regs] at *; omega
    have h3 : NR < s.M.size := by simp only [NR, regs] at *; omega
    have n1 : D d + 1 ≠ D d := by omega
    have n2 : NR ≠ D d := by simp only [NR, D]; omega
    have n3 : NR ≠ D d + 1 := by simp only [NR, D]; omega
    show rdE2 (runPrims _ s.M) (D d) = _
    rw [rdE2_mk]
    simp [runPrims, Prim.run, rd_set, h1, h2, h3, n1, n2, n3]
  · have h3 : NR < s.M.size := by simp only [NR, regs] at *; omega
    show rd (runPrims _ s.M) NR = _
    simp [runPrims, Prim.run, rd_set, h3]

/-- **The compiler is correct**: from a context at depth `d`, `comp e d` leaves `eden e d …` in `D d`. -/
theorem comp_spec (I : Array Word) : ∀ (e : EE) (d : ℕ) (L Vs : ℕ → Prop) (env : ℕ → E2) (venv : ℕ → Word)
    (xw : Word) (hp : ℕ → Word) (s : St), Ctx d L Vs env venv xw hp s.M → Rf e d L Vs →
      eok e d env venv xw hp → d + e.dep ≤ 38 → e.wd ≤ 20 →
      rdE2 (semXIR I (comp e d) s).M (D d) = eden e d env venv xw hp
  | .cst a b, d, L, Vs, env, venv, xw, hp, s, h, _, _, hd, _ => by
    have hs := h.inv.1
    show rdE2 (runPrims [.const (D d) a, .const (D d + 1) b] s.M) (D d) = _
    rw [rdE2_mk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by simp only [D]; omega), rd_set_self (by simp only [size_set, D, regs, EE.dep] at *; omega),
      rd_set_self (by simp only [size_set, D, regs, EE.dep] at *; omega)]
    rfl
  | .cell A, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    obtain ⟨hoA, hge, hlt⟩ := ho
    have hs := h.inv.1
    have hc1 := h.run I (by omega) (wc_wf A 0) (wc_lok A 0 (by omega)) (fun i hW => wc_InW (d := d) hw hW)
    have hT := wc_spec I A 0 s h.inv (by omega) hR hoA (h.wcV (by omega)) h.col h.heap
    have hs1 := hc1.inv.1
    have h2 : rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M (D d) =
        hp (wden venv xw hp A).toNat := by
      rw [rd_load_self I (by simp only [D, regs] at *; omega), hT, hc1.heap _ hge]
    have hT2 : rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M (T 0) = wden venv xw hp A := by
      rw [rd_load_ne I (by simp only [D, T]; omega), hT]
    have h1' : rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M cOne = 1 := by
      rw [rd_load_ne I (by simp only [D, cOne]; omega)]; exact cOne_val hc1.inv
    have hsz2 : regs ≤ (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M.size := by
      rw [size_load]; exact hs1
    have hT3 : (rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M (T 0)).toNat =
        (wden venv xw hp A).toNat + 1 := by
      rw [rd_op_self I (by simp only [T, regs] at *; omega), hT2, h1']
      exact toNat_add_one hlt
    have h3 : rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M (D d) = hp (wden venv xw hp A).toNat := by
      rw [rd_op_ne I (by simp only [D, T]; omega), h2]
    have hh3 : rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M ((wden venv xw hp A).toNat + 1) =
        hp ((wden venv xw hp A).toNat + 1) := by
      rw [rd_op_ne I (by simp only [T, regs] at *; omega), rd_load_ne I (by simp only [D, regs] at *; omega)]
      exact hc1.heap _ (by omega)
    have hsz3 : regs ≤ (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M.size := by
      show regs ≤ (runPrims _ _).size
      rw [size_runPrims]; exact hsz2
    show rdE2 (semXIR I (.load (D d + 1) (T 0)) (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)))).M (D d) = _
    rw [rdE2_mk, rd_load_ne I (by omega), rd_load_self I (by simp only [D, regs] at *; omega), h3, hT3, hh3]
    rfl
  | .pt A, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have hc1 := h.run I (by omega) (wc_wf A 0) (wc_lok A 0 (by omega)) (fun i hW => wc_InW (d := d) hw hW)
    have hT := wc_spec I A 0 s h.inv (by omega) hR ho (h.wcV (by omega)) h.col h.heap
    have hcp := copyPoint_eq (D d) (T 0) (by simp only [D]; omega) (by simp only [D, regs]; omega) I _ hc1.inv
    have hI2 := inv_sem I (copyPoint_wf (D d) (T 0) (by simp only [D]; omega)) hc1.inv
    have hs2 := hI2.1
    simp only [comp, sem_seq, sem_blk]
    rw [rdE2_mk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega), rd_set_self (by simp only [D, regs] at *; omega), hcp, hT]
    rfl
  | .lv j, d, L, Vs, env, venv, xw, hp, s, h, hR, _, hd, _ => by
    simp only [Rf] at hR
    have hj := (h.lets j hR).1
    simp only [comp, sem_seq, sem_blk]
    rw [movD_spec h.inv (by simp only [D, regs]; omega) (by simp only [D]; omega)]
    exact (h.lets j hR).2
  | .add a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hb := comp_spec I b (d + 1) L Vs env venv xw hp _ hc1.mono hR.2 ho.2 (by omega) (by omega)
    have hk := comp_keepD I (b := b) (d := d) (by omega) (by omega) _ hc1.inv
    have hI2 := inv_sem I (comp_wf b (d + 1) (by omega) (by omega)) hc1.inv
    simp only [comp, sem_seq, sem_blk]
    rw [addE2C_spec hI2 (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega)) (by simp only [D]; omega)
      (by simp only [D]; omega), hk, ha, hb]
    rfl
  | .mul a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hb := comp_spec I b (d + 1) L Vs env venv xw hp _ hc1.mono hR.2 ho.2 (by omega) (by omega)
    have hk := comp_keepD I (b := b) (d := d) (by omega) (by omega) _ hc1.inv
    have hI2 := inv_sem I (comp_wf b (d + 1) (by omega) (by omega)) hc1.inv
    simp only [comp, sem_seq, sem_blk]
    rw [mulE2C_spec hI2 (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega)), hk, ha, hb]
    rfl
  | .inv a, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR ho (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    simp only [comp, sem_seq, sem_blk]
    rw [invE2C_spec hc1.inv (opnd_D (by omega)) (opnd_D (by omega)), ha]
    rfl
  | .sum n e, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    obtain ⟨hn, ho⟩ := ho
    obtain ⟨hc1, h0, hN⟩ := init_spec I h (by omega) 0 n
    have hl := loop_fold I hn (by omega) hw (fun v => eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun v hv t ht => comp_spec I e (d + 1) L _ env _ xw hp t ht hR (ho v hv) (by omega) hw)
      (addE2C (D d) (D d) (D (d + 1))) (addE2C_dst _ _ _) (· + ·)
      (fun M hM => addE2C_spec hM (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega))
        (by simp only [D]; omega) (by simp only [D]; omega))
      (fun m => ∑ v ∈ Ico m n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun m hm => by rw [Finset.sum_eq_sum_Ico_succ_bot hm, add_comm])
      _ hc1 (by rw [h0, Finset.Ico_self, sum_empty]; rfl) hN
    exact hl.1.trans (by simp only [eden, range_eq_Ico])
  | .prod n e, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    obtain ⟨hn, ho⟩ := ho
    obtain ⟨hc1, h0, hN⟩ := init_spec I h (by omega) 1 n
    have hl := loop_fold I hn (by omega) hw (fun v => eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun v hv t ht => comp_spec I e (d + 1) L _ env _ xw hp t ht hR (ho v hv) (by omega) hw)
      (mulE2C (D d) (D d) (D (d + 1))) (mulE2C_dst _ _ _) (· * ·)
      (fun M hM => mulE2C_spec hM (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega)))
      (fun m => ∏ v ∈ Ico m n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun m hm => by rw [Finset.prod_eq_prod_Ico_succ_bot hm, mul_comm])
      _ hc1 (by rw [h0, Finset.Ico_self, prod_empty]; rfl) hN
    exact hl.1.trans (by simp only [eden, range_eq_Ico])
  | .ite c a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have hc1 := h.run I (by omega) (wc_wf c 0) (wc_lok c 0 (by omega))
      (fun i hW => wc_InW (d := d) (by omega) hW)
    have hT := wc_spec I c 0 s h.inv (by omega) hR.1 ho.1 (h.wcV (by omega)) h.col h.heap
    rw [show comp (.ite c a b) d = .seq (wc c 0) (.ite (T 0) (comp a d) (comp b d)) from rfl, sem_seq,
      show ∀ t, semXIR I (.ite (T 0) (comp a d) (comp b d)) t =
        if rd t.M (T 0) = 0 then semXIR I (comp b d) t else semXIR I (comp a d) t from fun _ => rfl, hT]
    simp only [eden]
    have ho2 := ho.2
    split_ifs with hz
    · rw [if_pos hz] at ho2
      exact comp_spec I b d L Vs env venv xw hp _ hc1 hR.2.2 ho2 (by omega) (by omega)
    · rw [if_neg hz] at ho2
      exact comp_spec I a d L Vs env venv xw hp _ hc1 hR.2.1 ho2 (by omega) (by omega)
  | .letE a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hb := comp_spec I b (d + 1) _ Vs _ venv xw hp _ (hc1.bindL ha) hR.2 ho.2 (by omega) (by omega)
    have hI2 := inv_sem I (comp_wf b (d + 1) (by omega) (by omega)) hc1.inv
    simp only [comp, sem_seq, sem_blk]
    rw [movD_spec hI2 (by simp only [D, regs]; omega) (by simp only [D]; omega), hb]
    rfl
  | .tau a, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR ho (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hs1 := hc1.inv.1
    -- T0 := re
    have hI2 := inv_sem I (P := .blk [.op .or (T 0) (D d) (D d)]) (by simp [WF, Prim.dst, T]) hc1.inv
    have h2 : rd (semXIR I (.blk [.op .or (T 0) (D d) (D d)]) (semXIR I (comp a d) s)).M (T 0) =
        rd (semXIR I (comp a d) s).M (D d) := by
      rw [rd_op_self I (by simp only [T, regs] at *; omega)]; simp only [eval_or, BitVec.or_self]
    -- decode
    have hg : ∀ g ∈ gates.reverse, g.Good ∧ g.bit < 64 := fun g hg => gates_bounded g (List.mem_reverse.mp hg)
    have h3 := basis_sem (T 0) (by simp only [T]; omega) (by simp only [T]; omega) gates.reverse hg I _ hI2
    rw [h2] at h3
    have hI3 := inv_sem I (basis_wf (T 0) (by simp only [T]; omega) gates.reverse) hI2
    have hs3 := hI3.1
    -- mask
    have hdec : decode (rd (semXIR I (comp a d) s).M (D d)).toNat < 2 ^ 64 :=
      change_bounded (fun g hg' => (hg g hg').1) (rd _ _).isLt
    have h4 : (rd (semXIR I (.blk [.const (T 1) mask32, .op .and (T 0) (T 0) (T 1)])
        (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s)))).M (T 0)).toNat = decode (rd (semXIR I (comp a d) s).M (D d)).toNat % 2 ^ 32 := by
      have a0 : T 0 < (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s))).M.size := by simp only [T, regs] at *; omega
      have a1 : T 1 < (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s))).M.size := by simp only [T, regs] at *; omega
      rw [sem_blk]
      simp only [runPrims, List.foldl, Prim.run, rd_set, size_set, a0, a1, and_true, if_true,
        show T 1 ≠ T 0 by simp only [T]; omega, if_false, show T 0 ≠ T 1 by simp only [T]; omega]
      rw [h3]
      exact and_mask_toNat hdec
    have hI4 := inv_sem I (P := .blk [.const (T 1) mask32, .op .and (T 0) (T 0) (T 1)])
      (by simp [WF, Prim.dst, T]) hI3
    have h5 := copyPoint_eq (D d) (T 0) (by simp only [D]; omega) (by simp only [D, regs]; omega) I _ hI4
    have hI5 := inv_sem I (copyPoint_wf (D d) (T 0) (by simp only [D]; omega)) hI4
    have hs5 := hI5.1
    simp only [comp, sem_seq]
    rw [sem_blk, rdE2_mk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega), rd_set_self (by simp only [D, regs] at *; omega), h5, h4]
    simp only [eden, ← ha]
    rw [show (rdE2 (semXIR I (comp a d) s).M (D d)).re = rdK (semXIR I (comp a d) s).M (D d) from rfl, rdK_word]

end Lvm6.Whir.PQ.BLD.Scan.Dsl


end


end

section
-- Matrix

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module BLDKer =====
section

/-!
# CN-BLD core (machine-independent): the `E2`-span of the lifted `𝒩(S)` is a laid-out system

`In2PQ` asks for `span_E2 K = SysSet dom g S nr dD A` with `K = V2.N.ker … S = TermP1.liftV b '' 𝒩(S)`. Here `𝒩(S)`
(crypto-notes `NS`, `O = ∅`) is the part of `𝒱_S` (`deg D < |S| − d`, `deg P_i < |S|`, `P = D·U` on `S`) where the
defect `∂(D, P) = Σ_i P_i ψ_i − D v` vanishes.

**`span_liftV_NS`**: if the `B32` matrix `A` (`nr` rows, `dD + 1` columns, `|S| = d + dD + 1`) cuts out exactly
the defect's kernel on `𝒱_S` (`hA`: for every `φ ∈ 𝒱_S`, `A·coeff(φ.1) = 0 ↔ ∂φ = 0`), then the `E2`-span of
`TermP1.liftV b '' 𝒩(S)` is `SysSet` of `A` (entries mapped to `E2`). Generic in the module `M`, the rows `ψ`, the claim
`v`, the basis `b` and the word `g`. The `⊇` direction splits an `E2` solution `D` into its `b`-coordinates
`D_t ∈ B32[X]`; each solves the `B32` system (the rows have `B32` entries and `b` is independent), so with the
interpolants `P_t = Interp_S(D_t·U)` it lies in `𝒩(S)`, and `Σ_t b_t·TermP1.liftV(D_t, P_t) = (D, P)` (the lanes agree on
the `|S|` points of `S` and have degree `< |S|`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest

variable {M : Type} [AddCommGroup M] [Module B32 M] [Module B32[X] M] [IsScalarTower B32 B32[X] M]

/-- The positions as `B32` points. -/
noncomputable abbrev xB : Fin (2 ^ 22) → B32 := fun p ↦ domB 22 (by norm_num) p

theorem injOn_xB (S : Finset (Fin (2 ^ 22))) : Set.InjOn xB (S : Set (Fin (2 ^ 22))) :=
  fun _ _ _ _ h ↦ domB_injective 22 (by norm_num) h

theorem domE_eq (p : Fin (2 ^ 22)) :
    Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p = ((xB p : B32) : E2) := rfl

/-- `𝒩(S)` membership with `O = ∅`. -/
theorem mem_NS_iff (d : ℕ) (U : Fin (2 ^ 22) → Wide.Row128 → B32) (ψ : Wide.Row128 → M) (v : M)
    (S : Finset (Fin (2 ^ 22))) (φ : Vec B32 Wide.Row128) :
    φ ∈ NS d xB U ∅ ψ v S ↔ φ ∈ VS d xB U S ∧ defect ψ v φ = 0 := by
  simp only [NS, kerOn, Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, fun i ↦ absurd i.2 (Finset.notMem_empty _)⟩

/-- `𝒱_S` membership. -/
theorem mem_VS_iff (d : ℕ) (U : Fin (2 ^ 22) → Wide.Row128 → B32) (S : Finset (Fin (2 ^ 22))) (φ : Vec B32 Wide.Row128) :
    φ ∈ VS d xB U S ↔ φ.1.degree < (S.card - d : ℕ) ∧ (∀ i, (φ.2 i).degree < (d + (S.card - d) : ℕ)) ∧
      ∀ p ∈ S, Fits xB U φ p := Iff.rfl

/-- The lifted lanes evaluate as `D·g` on `S`. -/
theorem eval_liftT (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 22) (0 + 5)) (φ : Vec B32 Wide.Row128)
    (p : Fin (2 ^ 22)) (hφ : Fits xB (rereadU b g) φ p) (u : Fin (0 + 5) → Bool) :
    (liftT b φ.2 u).eval ((xB p : B32) : E2) =
      (φ.1.map (algebraMap B32 E2)).eval ((xB p : B32) : E2) * g u p := by
  have e : ∀ q : B32[X], aeval ((xB p : B32) : E2) q = ((q.eval (xB p) : B32) : E2) := fun q ↦
    aeval_algebraMap_apply_eq_algebraMap_eval (xB p) q
  simp only [liftT, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, e]
  conv_rhs => rw [← b.sum_repr (g u p)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hφ (u, t), Subfield.coe_mul, Subfield.smul_def]
  show b t * (_ * ((b.repr (g u p) t : B32) : E2)) = _
  ring

/-- `SysSet` contains `0`. -/
theorem sysSet_zero (dom : Fin (2 ^ 22) ↪ E2) (g : Wd E2 (2 ^ 22) (0 + 5)) (S : Finset (Fin (2 ^ 22)))
    (nr dD : ℕ) (A : ℕ → ℕ → E2) :
    (0 : E2[X] × Tup E2 (0 + 5)) ∈ SysSet dom g S nr dD A := by
  refine ⟨by simp, fun i _ ↦ by simp, fun u ↦ ⟨?_, fun x _ ↦ by simp⟩⟩
  simp only [Prod.snd_zero, Pi.zero_apply, degree_zero]
  exact WithBot.bot_lt_coe _

/-- `SysSet` is closed under `+`. -/
theorem sysSet_add (dom : Fin (2 ^ 22) ↪ E2) (g : Wd E2 (2 ^ 22) (0 + 5)) (S : Finset (Fin (2 ^ 22)))
    (nr dD : ℕ) (A : ℕ → ℕ → E2) {χ χ' : E2[X] × Tup E2 (0 + 5)} (h : χ ∈ SysSet dom g S nr dD A)
    (h' : χ' ∈ SysSet dom g S nr dD A) : χ + χ' ∈ SysSet dom g S nr dD A := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨(natDegree_add_le _ _).trans (max_le h1 h1'), fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · simp only [Prod.fst_add, coeff_add, mul_add, sum_add_distrib, h2 i hi, h2' i hi, add_zero]
  · exact (degree_add_le _ _).trans_lt (max_lt (h3 u).1 (h3' u).1)
  · simp only [Prod.snd_add, Pi.add_apply, eval_add, Prod.fst_add, (h3 u).2 x hx, (h3' u).2 x hx]
    ring

/-- `SysSet` is closed under `E2`-scaling. -/
theorem sysSet_smul (dom : Fin (2 ^ 22) ↪ E2) (g : Wd E2 (2 ^ 22) (0 + 5)) (S : Finset (Fin (2 ^ 22)))
    (nr dD : ℕ) (A : ℕ → ℕ → E2) (c : E2) {χ : E2[X] × Tup E2 (0 + 5)} (h : χ ∈ SysSet dom g S nr dD A) :
    c • χ ∈ SysSet dom g S nr dD A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(natDegree_smul_le _ _).trans h1, fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · simp only [Prod.smul_fst, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [show ∑ j ∈ range (dD + 1), A i j * (c * χ.1.coeff j) =
        c * ∑ j ∈ range (dD + 1), A i j * χ.1.coeff j by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, h2 i hi, mul_zero]
  · exact (degree_smul_le _ _).trans_lt (h3 u).1
  · simp only [Prod.smul_snd, Pi.smul_apply, eval_smul, Prod.smul_fst, smul_eq_mul, (h3 u).2 x hx]
    ring

/-- **The core**: the `E2`-span of the lifted `𝒩(S)` is the laid-out system of a `B32` matrix that cuts out the
defect's kernel on `𝒱_S`. -/
theorem span_liftV_NS (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 22) (0 + 5)) (ψ : Wide.Row128 → M) (v : M)
    (d dD nr : ℕ) (S : Finset (Fin (2 ^ 22))) (hS : S.card = d + (dD + 1)) (A : ℕ → ℕ → B32)
    (hA : ∀ φ ∈ VS d xB (rereadU b g) S,
      ((∀ i < nr, ∑ j ∈ range (dD + 1), A i j * φ.1.coeff j = 0) ↔ defect ψ v φ = 0)) :
    ((Submodule.span E2 (TermP1.liftV b '' (NS d xB (rereadU b g) ∅ ψ v S : Set (Vec B32 Wide.Row128)))) :
        Set (E2[X] × Tup E2 (0 + 5))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S nr dD (fun i j ↦ ((A i j : B32) : E2)) := by
  have hj : S.card - d = dD + 1 := by omega
  apply Set.Subset.antisymm
  · intro χ hχ
    refine Submodule.span_induction (p := fun χ _ ↦ χ ∈ SysSet _ g S nr dD _) ?_ ?_ ?_ ?_ hχ
    · rintro _ ⟨φ, hφ, rfl⟩
      rw [SetLike.mem_coe, mem_NS_iff, mem_VS_iff, hj] at hφ
      obtain ⟨⟨hd, hP, hF⟩, hdef⟩ := hφ
      have hrow := (hA φ ((mem_VS_iff _ _ _ _).2 ⟨hj ▸ hd, hj ▸ hP, hF⟩)).2 hdef
      refine ⟨?_, fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
      · simp only [TermP1.liftV]
        rw [natDegree_map]
        by_cases h0 : φ.1 = 0
        · simp [h0]
        · have := (natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast hd); omega
      · simp only [TermP1.liftV, coeff_map]
        have := congrArg (fun z : B32 ↦ (z : E2)) (hrow i hi)
        have h2 : ∑ x ∈ range (dD + 1), ((A i x : B32) : E2) * ((φ.1.coeff x : B32) : E2) = 0 := by
          simpa using this
        exact h2
      · simp only [TermP1.liftV, liftT]
        refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t _ ↦ ?_)
        rw [← smul_eq_C_mul]
        refine (degree_smul_le _ _).trans_lt ?_
        rw [degree_map]
        have := hP (u, t)
        rw [show d + (dD + 1) = S.card by omega] at this
        exact this
      · simp only [TermP1.liftV]
        rw [domE_eq]
        exact eval_liftT b g φ x (hF x hx) u
    · exact sysSet_zero _ g S nr dD _
    · intro _ _ _ _ h h'; exact sysSet_add _ g S nr dD _ h h'
    · intro c _ _ h; exact sysSet_smul _ g S nr dD _ c h
  · rintro ⟨D, P⟩ ⟨hD, hrow, hP⟩
    have hD' : D.natDegree ≤ dD := hD
    set Dt : Fin 4 → B32[X] := fun t ↦ coordPoly b D t with hDt
    set Pt : Fin 4 → Wide.Row128 → B32[X] := fun t i ↦
      Lagrange.interpolate S xB (fun p ↦ (Dt t).eval (xB p) * rereadU b g p i) with hPt
    have hVS : ∀ t, ((Dt t, Pt t) : Vec B32 Wide.Row128) ∈ VS d xB (rereadU b g) S := fun t ↦ by
      rw [mem_VS_iff, hj]
      refine ⟨?_, fun i ↦ ?_, fun p hp i ↦ ?_⟩
      · have h1 := natDegree_coordPoly_le b D t
        exact (degree_le_natDegree).trans_lt (by exact_mod_cast (show (Dt t).natDegree < dD + 1 by
          simp only [hDt]; omega))
      · rw [show d + (dD + 1) = S.card by omega]
        exact Lagrange.degree_interpolate_lt _ (injOn_xB S)
      · simp only [hPt]
        rw [Lagrange.eval_interpolate_at_node _ (injOn_xB S) hp]
    have hrowt : ∀ t, ∀ i < nr, ∑ j ∈ range (dD + 1), A i j * (Dt t).coeff j = 0 := by
      intro t i hi
      have h := hrow i hi
      have e : ∑ j ∈ range (dD + 1), ((A i j : B32) : E2) * D.coeff j =
          ∑ t, (∑ j ∈ range (dD + 1), A i j * (Dt t).coeff j) • b t := by
        simp only [hDt, coeff_coordPoly, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← b.sum_repr (D.coeff j), Finset.mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        simp only [Subfield.smul_def, smul_eq_mul, Subfield.coe_mul]
        ring
      rw [e] at h
      exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h t
    have hNS : ∀ t, ((Dt t, Pt t) : Vec B32 Wide.Row128) ∈ NS d xB (rereadU b g) ∅ ψ v S := fun t ↦
      (mem_NS_iff _ _ _ _ _ _).2 ⟨hVS t, (hA _ (hVS t)).1 (hrowt t)⟩
    have hsum : ((D, P) : E2[X] × Tup E2 (0 + 5)) = ∑ t, b t • TermP1.liftV b (Dt t, Pt t) := by
      refine Prod.ext ?_ ?_
      · simp only [TermP1.liftV, Prod.fst_sum, Prod.smul_fst, smul_eq_C_mul]
        exact (sum_coordPoly b D).symm
      · funext u
        simp only [TermP1.liftV, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
        have hR : (∑ t, b t • liftT b (Pt t) u).degree < S.card := by
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t _ ↦ ?_)
          refine (degree_smul_le _ _).trans_lt ?_
          simp only [liftT]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t' _ ↦ ?_)
          rw [← smul_eq_C_mul]
          refine (degree_smul_le _ _).trans_lt ?_
          rw [degree_map]
          exact Lagrange.degree_interpolate_lt _ (injOn_xB S)
        have hinj : Set.InjOn (fun p ↦ Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p) (S : Set _) :=
          fun _ _ _ _ h ↦ (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)).injective h
        refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (S.image fun p ↦
          Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p) ?_ ?_
        · rw [card_image_of_injOn hinj]
          exact (degree_sub_le _ _).trans_lt (max_lt (hP u).1 hR)
        · intro y hy
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
          rw [(hP u).2 p hp, eval_finsetSum, domE_eq]
          simp only [eval_smul, smul_eq_mul]
          have e : ∀ t, (liftT b (Pt t) u).eval ((xB p : B32) : E2) =
              ((Dt t).map (algebraMap B32 E2)).eval ((xB p : B32) : E2) * g u p := fun t ↦
            eval_liftT b g (Dt t, Pt t) p (((mem_VS_iff _ _ _ _).1 (hVS t)).2.2 p hp) u
          simp only [e, ← mul_assoc, ← Finset.sum_mul]
          congr 1
          conv_lhs => rw [← sum_coordPoly b D]
          simp only [eval_finsetSum, eval_mul, eval_C, hDt]
    rw [hsum]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hNS t, rfl⟩)

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDDef =====
section

/-!
# CN-BLD: the defect rows (`hA` of `span_liftV_NS` for the deployed final claim)

The defect of `φ = (D, P) ∈ 𝒱_S` at the deployed rows `ψ_i = (ψ_i^smp, [Mu_i])`, claim `(ans, v')` splits:
* **sample part** (factor `l` of `E2^152`, `X ↦ ξ_l`): `Σ_i P_i(ξ_l) λ_i α_l^{a_i} − D(ξ_l) v_l`;
* **fold part** (`FoldMod = B32[X]/(minpoly(ζ')∘W_4)`): `[Σ_i P_i Mu_i − D v']`, which `foldE` maps injectively to
  `E2[X]/(N)`, `N = W_4 − ζ'`, where `Mu_i ≡ y'_i` and `v' ≡ V(X)`.
With `P_i = Interp_S(D·U_i)`, both are `B32`-linear in the coefficients of `D`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

/-! ## `FoldMod ↪ E2[X]/(N)` -/

/-- `N ∣ minpoly(z)∘W_4` (mapped to `E2`). -/
theorem Nz_dvd_fold (z : E2) : Nz z ∣ (aeval splitD.sg (minpoly B32 z)).map (algebraMap B32 E2) := by
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

/-- **`foldE`**: `[q] ↦ [q mapped to E2] mod N`. -/
noncomputable def foldE (z : E2) : FoldMod splitD z →ₐ[B32] (E2[X] ⧸ Ideal.span {Nz z}) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ B32 (Ideal.span {Nz z})).comp (mapAlg B32 E2)) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, mapAlg_eq_map, Polynomial.map_mul]
    exact dvd_mul_of_dvd_left (Nz_dvd_fold z) _)

theorem foldE_mk (z : E2) (q : B32[X]) :
    foldE z (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (q.map (algebraMap B32 E2)) := by
  rfl

theorem foldE_surjective {z : E2} (hz : z.im ≠ 0) : Function.Surjective (foldE z) := by
  intro y
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨a + c, by rw [map_add, ha, hc, map_add]⟩
  | monomial n e =>
    obtain ⟨G, hG⟩ := mem_range_aeval (e := e) hz
    refine ⟨Ideal.Quotient.mk _ (aeval W4B G * X ^ n), ?_⟩
    rw [foldE_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.map_mul, Polynomial.map_pow,
      map_X, ← C_mul_X_pow_eq_monomial, ← hG,
      show (aeval W4B G).map (algebraMap B32 E2) * X ^ n - C (aeval z G) * X ^ n =
        ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * X ^ n by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd z G) _

theorem finrank_quotN (z : E2) : Module.finrank B32 (E2[X] ⧸ Ideal.span {Nz z}) = 64 := by
  show Module.finrank B32 (AdjoinRoot (Nz z)) = 64
  rw [← Module.finrank_mul_finrank B32 E2 (AdjoinRoot (Nz z)), finrank_B32,
    (AdjoinRoot.powerBasis' (Nz_monic z)).finrank, AdjoinRoot.powerBasis'_dim, natDegree_Nz]

theorem foldE_injective (bo : OutD) (ha : admD bo) : Function.Injective (foldE (zeta' bo)) := by
  have : Module.Finite B32 (FoldMod splitD (zeta' bo)) := Module.Finite.of_finite
  have h1 := finrank_foldMod bo ha
  have h2 := finrank_quotN (zeta' bo)
  have : Module.Finite B32 (E2[X] ⧸ Ideal.span {Nz (zeta' bo)}) :=
    Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)
    (f := (foldE (zeta' bo)).toLinearMap)).2 (foldE_surjective (zeta'_im ha))

/-! ## Interpolation on `𝒱_S` -/

variable (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 22) (0 + 5))

/-- On `𝒱_S` every lane is the interpolant of `D·U` on `S`. -/
theorem lane_interp {d : ℕ} {S : Finset (Fin (2 ^ 22))} (hd : d ≤ S.card) {φ : Vec B32 Wide.Row128}
    (hφ : φ ∈ VS d xB (rereadU b g) S) (i : Wide.Row128) :
    φ.2 i = ∑ p ∈ S, C (φ.1.eval (xB p) * rereadU b g p i) * Lagrange.basis S xB p := by
  rw [mem_VS_iff] at hφ
  have h := Lagrange.eq_interpolate (injOn_xB S) (f := φ.2 i) (by
    have := hφ.2.1 i; rwa [show d + (S.card - d) = S.card by omega] at this)
  rw [h, Lagrange.interpolate_apply]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← hφ.2.2 p hp i]

/-- `D(y) = Σ_{j<n} D_j y^j` for `deg D < n`. -/
theorem aeval_eq_range {n : ℕ} {D : B32[X]} (hD : D.degree < n) (y : E2) :
    aeval y D = ∑ j ∈ range n, algebraMap B32 E2 (D.coeff j) * y ^ j := by
  by_cases h0 : D = 0
  · subst h0; simp
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hD)]
  exact sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]

/-! ## The sample part -/

/-- `H_l(p) = Σ_i U_{p,i} λ_i α_l^{a_i}` (`= Σ_u α_l^{⟨u⟩} g_u(p)`). -/
noncomputable def Hs (o : (TermP1.shortD b).Coins) (l : Fin 152) (p : Fin (2 ^ 22)) : E2 :=
  ∑ i : Wide.Row128, algebraMap B32 E2 (rereadU b g p i) * ((TermP1.shortD b).lam i * (o l).2 ^ (TermP1.shortD b).a i)

/-- **The sample rows**: column `j` of factor `l`, `Σ_{p∈S} x_p^j L_p(ξ_l) H_l(p) − ξ_l^j v_l`. -/
noncomputable def Rs (o : (TermP1.shortD b).Coins) (vv : Fin 152 → E2) (S : Finset (Fin (2 ^ 22))) (l : Fin 152)
    (j : ℕ) : E2 :=
  ∑ p ∈ S, algebraMap B32 E2 (xB p) ^ j * aeval (o l).1.1 (Lagrange.basis S xB p) * Hs b g o l p -
    (o l).1.1 ^ j * vv l

theorem smp_formula {d : ℕ} {S : Finset (Fin (2 ^ 22))} (hd : d ≤ S.card) (o : (TermP1.shortD b).Coins)
    (vv : Fin 152 → E2) {φ : Vec B32 Wide.Row128} (hφ : φ ∈ VS d xB (rereadU b g) S) (l : Fin 152) :
    (Module.AEval.of B32 (Fin 152 → E2) fun l ↦ (o l).1.1).symm
        (∑ i, φ.2 i • (TermP1.shortD b).psi o i - φ.1 • Module.AEval.of B32 (Fin 152 → E2) _ vv) l =
      ∑ j ∈ range (S.card - d), algebraMap B32 E2 (φ.1.coeff j) * Rs b g o vv S l j := by
  have hD : φ.1.degree < (S.card - d : ℕ) := ((mem_VS_iff _ _ _ _).1 hφ).1
  simp only [map_sub, map_sum, Module.AEval.of_symm_smul, Short.psi, LinearEquiv.symm_apply_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, aeval_pi_apply₂]
  have hn : φ.1.natDegree < S.card - d ∨ φ.1 = 0 := by
    by_cases h0 : φ.1 = 0
    · exact Or.inr h0
    · exact Or.inl ((natDegree_lt_iff_degree_lt h0).2 hD)
  have hev : ∀ p, φ.1.eval (xB p) = ∑ j ∈ range (S.card - d), φ.1.coeff j * xB p ^ j := fun p ↦ by
    rcases hn with hn | h0
    · exact eval_eq_sum_range' hn _
    · simp [h0]
  rw [aeval_eq_range hD]
  simp only [lane_interp b g hd hφ, map_sum, map_mul, aeval_C, hev, map_pow]
  simp only [Rs, Hs, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  refine congrArg₂ (fun a c : E2 ↦ a - c) ?_ ?_
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by ring
  · exact sum_congr rfl fun j _ ↦ by ring

/-! ## The fold part -/

theorem aeval_gPre {z t : E2} (hz : z.im ≠ 0) : aeval z (gPre z t) = t := by
  have h := mem_range_aeval (e := t) hz
  unfold gPre
  rw [dif_pos h]
  exact h.choose_spec

/-- `Y(p) = Σ_i U_{p,i} y'_i`. -/
noncomputable def Hf (bo : OutD) (p : Fin (2 ^ 22)) : E2 :=
  ∑ i : Wide.Row128, algebraMap B32 E2 (rereadU b g p i) * TermP1.y1 bo i

/-- `V(X) = Σ_u V_u X_u` (novel basis, over `E2`). -/
noncomputable def VpolB (bo : OutD) : E2[X] :=
  ∑ u : Fin 16, C (bo.V.getD u 0) * ((basisNovel u : degreeLT B32 16) : B32[X]).map (algebraMap B32 E2)

/-- **The fold column polynomial** `j`: `Σ_{p∈S} x_p^j Y(p) L_p(X) − X^j V(X)` (to be reduced mod `N`). -/
noncomputable def Rf (bo : OutD) (S : Finset (Fin (2 ^ 22))) (j : ℕ) : E2[X] :=
  ∑ p ∈ S, C (algebraMap B32 E2 (xB p) ^ j * Hf b g bo p) * (Lagrange.basis S xB p).map (algebraMap B32 E2) -
    X ^ j * VpolB bo

theorem smul_mkQ {I : Ideal B32[X]} (P q : B32[X]) :
    P • (Ideal.Quotient.mk I q) = Ideal.Quotient.mk I (P * q) := by
  rw [← smul_eq_mul, ← Ideal.Quotient.mkₐ_eq_mk B32[X], map_smul]

theorem defect_fold_mk (bo : OutD) (φ : Vec B32 Wide.Row128) :
    ∑ i, φ.2 i • psD b bo i - φ.1 • vD bo = Ideal.Quotient.mk _ (∑ i, φ.2 i * TermP1.MuD b bo i -
      φ.1 * ∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) * aeval W4B (gPre (zeta' bo) (bo.V.getD u 0))) := by
  simp only [psD, vD, map_sub, map_sum, Finset.mul_sum, Finset.smul_sum, smul_mkQ]

theorem fold_poly {d : ℕ} {S : Finset (Fin (2 ^ 22))} (hd : d ≤ S.card) (bo : OutD) {φ : Vec B32 Wide.Row128}
    (hφ : φ ∈ VS d xB (rereadU b g) S) :
    ∑ i, (φ.2 i).map (algebraMap B32 E2) * C (TermP1.y1 bo i) - φ.1.map (algebraMap B32 E2) * VpolB bo =
      ∑ j ∈ range (S.card - d), C (algebraMap B32 E2 (φ.1.coeff j)) * Rf b g bo S j := by
  have hD : φ.1.degree < (S.card - d : ℕ) := ((mem_VS_iff _ _ _ _).1 hφ).1
  have hev : ∀ p, φ.1.eval (xB p) = ∑ j ∈ range (S.card - d), φ.1.coeff j * xB p ^ j := fun p ↦ by
    by_cases h0 : φ.1 = 0
    · simp [h0]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hD) _
  have hDm : φ.1.map (algebraMap B32 E2) =
      ∑ j ∈ range (S.card - d), C (algebraMap B32 E2 (φ.1.coeff j)) * X ^ j := by
    by_cases h0 : φ.1 = 0
    · simp [h0]
    · rw [(φ.1.map (algebraMap B32 E2)).as_sum_range' (S.card - d) (by
        rw [natDegree_map]; exact (natDegree_lt_iff_degree_lt h0).2 hD)]
      simp only [coeff_map, C_mul_X_pow_eq_monomial]
  rw [hDm]
  simp only [lane_interp b g hd hφ, Polynomial.map_sum, Polynomial.map_mul, map_C, hev, map_sum, map_mul,
    map_pow, Polynomial.map_pow]
  simp only [Rf, Hf, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, map_sum, map_mul]
  refine congrArg₂ (fun a c : E2[X] ↦ a - c) ?_ ?_
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by rw [C_pow]; ring
  · exact sum_congr rfl fun j _ ↦ by ring

theorem Nz_dvd_gPre {z t : E2} (hz : z.im ≠ 0) :
    Nz z ∣ (aeval W4B (gPre z t)).map (algebraMap B32 E2) - C t := by
  have := Nz_dvd z (gPre z t)
  rwa [aeval_gPre hz] at this

/-- **The fold part**: under `foldE`, the defect's `FoldMod` component is `[Σ_j D_j·Rf_j] mod N`. -/
theorem fold_formula {d : ℕ} {S : Finset (Fin (2 ^ 22))} (hd : d ≤ S.card) (bo : OutD) (ha : admD bo)
    {φ : Vec B32 Wide.Row128} (hφ : φ ∈ VS d xB (rereadU b g) S) :
    foldE (zeta' bo) (∑ i, φ.2 i • psD b bo i - φ.1 • vD bo) =
      Ideal.Quotient.mk _ (∑ j ∈ range (S.card - d), C (algebraMap B32 E2 (φ.1.coeff j)) * Rf b g bo S j) := by
  have hz := zeta'_im ha
  rw [defect_fold_mk, foldE_mk, ← fold_poly b g hd bo hφ, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have key : (∑ i, φ.2 i * TermP1.MuD b bo i - φ.1 * ∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) *
        aeval W4B (gPre (zeta' bo) (bo.V.getD u 0))).map (algebraMap B32 E2) -
      (∑ i, (φ.2 i).map (algebraMap B32 E2) * C (TermP1.y1 bo i) - φ.1.map (algebraMap B32 E2) * VpolB bo) =
      ∑ i, (φ.2 i).map (algebraMap B32 E2) * ((TermP1.MuD b bo i).map (algebraMap B32 E2) - C (TermP1.y1 bo i)) -
        φ.1.map (algebraMap B32 E2) * ∑ u : Fin 16,
          (((basisNovel u : degreeLT B32 16) : B32[X]).map (algebraMap B32 E2) *
            (aeval W4B (gPre (zeta' bo) (bo.V.getD u 0))).map (algebraMap B32 E2) -
          C (bo.V.getD u 0) * ((basisNovel u : degreeLT B32 16) : B32[X]).map (algebraMap B32 E2)) := by
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, VpolB, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [key]
  refine dvd_sub (dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (Nz_dvd_gPre hz) _)
    (dvd_mul_of_dvd_right (dvd_sum fun u _ ↦ ?_) _)
  rw [show ∀ a c e : E2[X], a * c - e * a = a * (c - e) from fun a c e ↦ by ring]
  exact dvd_mul_of_dvd_right (Nz_dvd_gPre hz) _

/-! ## The rows -/

/-- **The fold rows**: coefficient `k < 16` of `Rf_j mod N`. -/
noncomputable def RfK (bo : OutD) (S : Finset (Fin (2 ^ 22))) (k j : ℕ) : E2 :=
  ((Rf b g bo S j) %ₘ Nz (zeta' bo)).coeff k

theorem mk_N_eq_zero_iff (z : E2) {n : ℕ} (a : ℕ → E2) (R : ℕ → E2[X]) :
    Ideal.Quotient.mk (Ideal.span {Nz z}) (∑ j ∈ range n, C (a j) * R j) = 0 ↔
      ∀ k < 16, ∑ j ∈ range n, a j * ((R j) %ₘ Nz z).coeff k = 0 := by
  have e : ∀ k, ((∑ j ∈ range n, C (a j) * R j) %ₘ Nz z).coeff k =
      ∑ j ∈ range n, a j * ((R j) %ₘ Nz z).coeff k := fun k ↦ by
    rw [← modByMonicHom_apply, map_sum, finsetSum_coeff]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← modByMonic_eq_zero_iff_dvd (Nz_monic z)]
  constructor
  · intro h k _; rw [← e, h, coeff_zero]
  · intro h
    refine Polynomial.ext fun k ↦ ?_
    rw [coeff_zero]
    by_cases hk : k < 16
    · rw [e]; exact h k hk
    · refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (Nz_monic z)).trans_le ?_)
      rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
      exact_mod_cast not_lt.1 hk

/-- **The deployed defect** vanishes iff the sample rows and the fold rows (over `E2`) vanish. -/
theorem defect_zero_iff {d : ℕ} {S : Finset (Fin (2 ^ 22))} (hd : d ≤ S.card) (s : Fin (303 + 1) → E2)
    (v : List E2) (bo : OutD) (ha : admD bo) {φ : Vec B32 Wide.Row128} (hφ : φ ∈ VS d xB (rereadU b g) S) :
    defect (fun i ↦ ((TermP1.shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) φ = 0 ↔
      (∀ l, ∑ j ∈ range (S.card - d), algebraMap B32 E2 (φ.1.coeff j) *
          Rs b g (coinD b s) (fun t ↦ v.getD t 0) S l j = 0) ∧
        ∀ k < 16, ∑ j ∈ range (S.card - d), algebraMap B32 E2 (φ.1.coeff j) * RfK b g bo S k j = 0 := by
  have e : defect (fun i ↦ ((TermP1.shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) φ =
      (∑ i, φ.2 i • (TermP1.shortD b).psi (coinD b s) i - φ.1 • ansD b s v, ∑ i, φ.2 i • psD b bo i - φ.1 • vD bo) := by
    refine Prod.ext ?_ ?_ <;> simp [defect, Prod.fst_sum, Prod.snd_sum]
  rw [e, Prod.mk_eq_zero]
  refine and_congr ?_ ?_
  · rw [← (Module.AEval.of B32 (Fin 152 → E2) fun l ↦ (coinD b s l).1.1).symm.map_eq_zero_iff, funext_iff]
    refine forall_congr' fun l ↦ ?_
    rw [Pi.zero_apply, ← smp_formula b g hd (coinD b s) (fun t ↦ v.getD t 0) hφ l]
    rfl
  · rw [← _root_.map_eq_zero_iff (foldE (zeta' bo)) (foldE_injective bo ha), fold_formula b g hd bo ha hφ,
      mk_N_eq_zero_iff]
    rfl

/-- An `E2` element vanishes iff its `b`-coordinates do; coordinates of `B32`-combinations. -/
theorem sum_eq_zero_iff_coord {n : ℕ} (D : ℕ → B32) (R : ℕ → E2) :
    ∑ j ∈ range n, algebraMap B32 E2 (D j) * R j = 0 ↔ ∀ t, ∑ j ∈ range n, b.coord t (R j) * D j = 0 := by
  have e : ∀ t, b.coord t (∑ j ∈ range n, algebraMap B32 E2 (D j) * R j) =
      ∑ j ∈ range n, b.coord t (R j) * D j := fun t ↦ by
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  constructor
  · intro h t; rw [← e, h, map_zero]
  · intro h
    refine b.ext_elem fun t ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    exact (e t).trans (h t)

/-- **The deployed matrix**: rows `4l + t` (`l < 152`) are coordinate `t` of the sample rows, rows
`608 + 4k + t` (`k < 16`) coordinate `t` of the fold rows; the others vanish. -/
noncomputable def Amat (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 22)))
    (i j : ℕ) : B32 :=
  if h : i < 608 then b.coord ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
      (Rs b g (coinD b s) (fun t ↦ v.getD t 0) S ⟨i / 4, by omega⟩ j)
  else if i < 672 then b.coord ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩ (RfK b g bo S ((i - 608) / 4) j)
  else 0

theorem Amat_smp (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 22)))
    (l : Fin 152) (t : Fin 4) (j : ℕ) :
    Amat b g s v bo S (4 * l + t) j = b.coord t (Rs b g (coinD b s) (fun t ↦ v.getD t 0) S l j) := by
  have h : 4 * (l : ℕ) + t < 608 := by omega
  have e1 : (⟨(4 * l + t) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = t :=
    Fin.ext (show (4 * (l : ℕ) + t) % 4 = t by omega)
  have e2 : (⟨(4 * l + t) / 4, by omega⟩ : Fin 152) = l := Fin.ext (show (4 * (l : ℕ) + t) / 4 = l by omega)
  simp only [Amat, dif_pos h, e1, e2]

theorem Amat_fold (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 22)))
    (k : ℕ) (hk : k < 16) (t : Fin 4) (j : ℕ) :
    Amat b g s v bo S (608 + 4 * k + t) j = b.coord t (RfK b g bo S k j) := by
  have h : ¬ 608 + 4 * k + (t : ℕ) < 608 := by omega
  have h' : 608 + 4 * k + (t : ℕ) < 672 := by omega
  have e1 : (⟨(608 + 4 * k + t) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = t :=
    Fin.ext (show (608 + 4 * k + (t : ℕ)) % 4 = t by omega)
  have e2 : (608 + 4 * k + t - 608) / 4 = k := by omega
  simp only [Amat, dif_neg h, if_pos h', e1, e2]

theorem Amat_rows {d : ℕ} {S : Finset (Fin (2 ^ 22))} (hd : d ≤ S.card) (s : Fin (303 + 1) → E2)
    (v : List E2) (bo : OutD) (ha : admD bo) {nr : ℕ} (hnr : 672 ≤ nr) (φ : Vec B32 Wide.Row128)
    (hφ : φ ∈ VS d xB (rereadU b g) S) :
    (∀ i < nr, ∑ j ∈ range (S.card - d), Amat b g s v bo S i j * φ.1.coeff j = 0) ↔
      defect (fun i ↦ ((TermP1.shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) φ = 0 := by
  rw [defect_zero_iff b g hd s v bo ha hφ]
  simp only [sum_eq_zero_iff_coord b]
  constructor
  · intro h
    refine ⟨fun l t ↦ ?_, fun k hk t ↦ ?_⟩
    · have := h (4 * l + t) (by omega)
      simpa only [Amat_smp] using this
    · have := h (608 + 4 * k + (t : ℕ)) (by omega)
      simp only [Amat_fold b g s v bo S k hk] at this
      exact this
  · rintro ⟨h1, h2⟩ i hi
    by_cases c1 : i < 608
    · obtain ⟨l, t, rfl⟩ : ∃ (l : Fin 152) (t : Fin 4), i = 4 * (l : ℕ) + t :=
        ⟨⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩, by simp only []; omega⟩
      simp only [Amat_smp]
      exact h1 l t
    · by_cases c2 : i < 672
      · obtain ⟨k, t, rfl⟩ : ∃ (k : ℕ) (t : Fin 4), i = 608 + 4 * k + (t : ℕ) :=
          ⟨(i - 608) / 4, ⟨i % 4, by omega⟩, by simp only []; omega⟩
        have hk : k < 16 := by omega
        simp only [Amat_fold b g s v bo S k hk]
        exact h2 k hk t
      · simp [Amat, c1, c2]

/-! ## The deployed system -/

set_option maxRecDepth 20000 in
/-- **`span_E2 K = SysSet`** for the deployed `ker` (`|S| = Θ = 1288`, `dD = 256`, any `nr ≥ 672` rows). -/
theorem span_kerD (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (167 + 1) → E2)
    (S : Finset (Fin (2 ^ 22))) (hS : S.card = 1288) (ha : admD bo) {nr : ℕ} (hnr : 672 ≤ nr) :
    ((Submodule.span E2 (kerD b g s v bo γ S)) : Set (E2[X] × Tup E2 (0 + 5))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S nr 742
        (fun i j ↦ ((Amat b g s v bo S i j : B32) : E2)) := by
  have hd : TermP1.rowD.d = 545 := rfl
  have e : S.card - TermP1.rowD.d = 742 + 1 := by rw [hS, hd]
  refine span_liftV_NS b g _ _ TermP1.rowD.d 742 nr S (by rw [hS, hd]) (Amat b g s v bo S) fun φ hφ ↦ ?_
  have := Amat_rows b g (show TermP1.rowD.d ≤ S.card by rw [hS, hd]; norm_num) s v bo ha hnr φ hφ
  rw [e] at this
  exact this

/-- The matrix as `K = BF64` entries (`B32 ⊂ K`). -/
noncomputable def AmatK (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 22)))
    (i j : ℕ) : K :=
  ((Amat b g s v bo S i j : B32) : E2).re

theorem algebraMap_AmatK (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 22)))
    (i j : ℕ) : algebraMap K E2 (AmatK b g s v bo S i j) = ((Amat b g s v bo S i j : B32) : E2) :=
  (eq_algebraMap_of_im (im_of_mem_B32 (Amat b g s v bo S i j).2)).symm

/-- `span_kerD` with the `K` entries `In2PQ` lays out (`algebraMap BF64 E2 (A i j)`). -/
theorem span_kerD_K (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (167 + 1) → E2)
    (S : Finset (Fin (2 ^ 22))) (hS : S.card = 1288) (ha : admD bo) {nr : ℕ} (hnr : 672 ≤ nr) :
    ((Submodule.span E2 (kerD b g s v bo γ S)) : Set (E2[X] × Tup E2 (0 + 5))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S nr 742
        (fun i j ↦ algebraMap K E2 (AmatK b g s v bo S i j)) := by
  simp only [algebraMap_AmatK]
  exact span_kerD b g s v bo γ S hS ha hnr

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDNum =====
section

/-!
# CN-BLD item 4, numerics: the matrix in the closed forms the machine computes

* `Hs = S_l(p) = Σ_u α_l^{⟨u⟩} g_u(p)` and `Hf = Y(p) = Lr(p) = Σ_u eq(r_1..4; ⟨u⟩) g_u(p)` (basis-free);
* `L_p(ξ) = Π_{q ∈ S∖p} (x_p − x_q)⁻¹ (ξ − x_q)` and `L_p(X) = Π_{q ∈ S∖p} (x_p − x_q)⁻¹ (X − x_q)`;
* the fold column `Rf_j mod N = Σ_p x_p^j Y(p) (L_p mod N) − (X^j V) mod N`;
* `AmatK` entries are `point` of the raw halves (`codeHalf`) of the `E2` row values.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable (g : Wd E2 (2 ^ 22) (0 + 5))

/-- `H_l(p) = S_l(p)` (basis-free). -/
theorem Hs_eq (b : Module.Basis (Fin 4) B32 E2) (o : (TermP1.shortD b).Coins) (l : Fin 152) (p : Fin (2 ^ 22)) :
    Hs b g o l p = SE (fun u ↦ g u p) (o l).2 := by
  unfold Hs SE
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ ?_
  have e : ∀ t : Fin 4, algebraMap B32 E2 (rereadU b g p (u, t)) * ((TermP1.shortD b).lam (u, t) * (o l).2 ^
      (TermP1.shortD b).a (u, t)) = (o l).2 ^ Wide.idx u * (b.repr (g u p) t • b t) := fun t ↦ by
    simp only [rereadU, rereadW, TermP1.shortD, Wide.shortD, Algebra.smul_def]; ring
  simp only [e, ← Finset.mul_sum, b.sum_repr]

/-- `Y(p) = Lr(p)` (basis-free). -/
theorem Hf_eq (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (p : Fin (2 ^ 22)) :
    Hf b g bo p = LrE b bo (fun u ↦ g u p) := by
  rfl
/-- The `E2` points of the columns. -/
noncomputable abbrev xE2 (p : Fin (2 ^ 22)) : E2 := algebraMap B32 E2 (xB p)

/-- `L_p(ξ) = Π_{q ∈ S∖p} (x_p − x_q)⁻¹ (ξ − x_q)`. -/
theorem aeval_basis (S : Finset (Fin (2 ^ 22))) (p : Fin (2 ^ 22)) (ξ : E2) :
    aeval ξ (Lagrange.basis S xB p) = ∏ q ∈ S.erase p, (xE2 p - xE2 q)⁻¹ * (ξ - xE2 q) := by
  rw [Lagrange.basis, map_prod]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [Lagrange.basisDivisor, map_mul, aeval_C, map_sub, aeval_X, aeval_C, map_inv₀, map_sub]

/-- `L_p(X)` over `E2`. -/
theorem map_basis (S : Finset (Fin (2 ^ 22))) (p : Fin (2 ^ 22)) :
    (Lagrange.basis S xB p).map (algebraMap B32 E2) =
      ∏ q ∈ S.erase p, C (xE2 p - xE2 q)⁻¹ * (X - C (xE2 q)) := by
  rw [Lagrange.basis, Polynomial.map_prod]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.map_mul, map_C, Polynomial.map_sub, map_X, map_C, map_inv₀, map_sub]

/-- **The sample rows in closed form**. -/
theorem Rs_eq (b : Module.Basis (Fin 4) B32 E2) (o : (TermP1.shortD b).Coins) (vv : Fin 152 → E2)
    (S : Finset (Fin (2 ^ 22))) (l : Fin 152) (j : ℕ) :
    Rs b g o vv S l j = ∑ p ∈ S, xE2 p ^ j * (∏ q ∈ S.erase p, (xE2 p - xE2 q)⁻¹ * ((o l).1.1 - xE2 q)) *
      SE (fun u ↦ g u p) (o l).2 - (o l).1.1 ^ j * vv l := by
  unfold Rs
  simp only [aeval_basis, Hs_eq]

/-- **The fold rows in closed form**: `Rf_j mod N = Σ_p x_p^j Y(p) (L_p mod N) − (X^j V) mod N`. -/
theorem Rf_mod_eq (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (S : Finset (Fin (2 ^ 22))) (j : ℕ) :
    Rf b g bo S j %ₘ Nz (zeta' bo) =
      ∑ p ∈ S, C (xE2 p ^ j * LrE b bo (fun u ↦ g u p)) *
          ((∏ q ∈ S.erase p, C (xE2 p - xE2 q)⁻¹ * (X - C (xE2 q))) %ₘ Nz (zeta' bo)) -
        (X ^ j * VpolB bo) %ₘ Nz (zeta' bo) := by
  unfold Rf
  rw [← modByMonicHom_apply, map_sub, map_sum]
  simp only [modByMonicHom_apply, map_basis, Hf_eq]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]

/-- **`AmatK` entries are expanded raw halves** of the `E2` row values. -/
theorem AmatK_eq (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 22))) (i j : ℕ) :
    AmatK bFmt g s v bo S i j =
      if h : i < 608 then Lvm6.Subfield32.point (codeHalf
          (Rs bFmt g (coinD bFmt s) (fun t ↦ v.getD t 0) S ⟨i / 4, by omega⟩ j) ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩)
      else if i < 672 then Lvm6.Subfield32.point (codeHalf (RfK bFmt g bo S ((i - 608) / 4) j)
          ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩)
      else 0 := by
  unfold AmatK Amat
  split_ifs
  · rw [bFmt_coord_code]; rfl
  · rw [bFmt_coord_code]; rfl
  · rfl

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDAlg =====
section

/-!
# CN-BLD item 4, the algorithm: the matrix from the columns `xs 0, …, xs 511`

Indexing `S = xs[0, 1288)` (`xs` injective on `[0, 1288)`), with `X_k = x_{xs k}`:
* `wA k = (Π_{k' ≠ k} (X_k − X_k'))⁻¹`;
* sample `l` (`ξ, α, v`): `cA k = wA k · Π_{k' ≠ k} (ξ − X_k') · S(g(xs k), α)`, `RsA j = Σ_k X_k^j cA k − ξ^j v`;
* fold: `LbA k = (wA k · Π_{k' ≠ k} (X − X_k')) mod N`, `RfA j = Σ_k X_k^j Y_k · LbA k − (X^j V) mod N`.
**`Rs_alg`, `Rf_alg`**: these are BLDDef's rows. **`mulXsub_mod`**: one step `t ↦ ((X − c)·t) mod N` on a residue
`t` (`deg t < 16`) is `X·t − c·t − t_15·N` (coefficient `i`: `t_{i−1} − c t_i − t_15 N_i`), the machine's step.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable (g : Wd E2 (2 ^ 22) (0 + 5)) (xs : ℕ → Fin (2 ^ 22))

/-- `X_k`. -/
noncomputable abbrev XA (k : ℕ) : E2 := xE2 (xs k)

/-- `wA k = (Π_{k' ≠ k} (X_k − X_k'))⁻¹`. -/
noncomputable def wA (k : ℕ) : E2 := (∏ k' ∈ (range 1288).erase k, (XA xs k - XA xs k'))⁻¹

/-- The sample coefficients `cA k`. -/
noncomputable def cA (ξ α : E2) (k : ℕ) : E2 :=
  wA xs k * (∏ k' ∈ (range 1288).erase k, (ξ - XA xs k')) * SE (fun u ↦ g u (xs k)) α

/-- The sample row values. -/
noncomputable def RsA (ξ α vl : E2) (j : ℕ) : E2 :=
  ∑ k ∈ range 1288, XA xs k ^ j * cA g xs ξ α k - ξ ^ j * vl

/-- The fold residues `LbA k`. -/
noncomputable def LbA (N : E2[X]) (k : ℕ) : E2[X] :=
  (C (wA xs k) * ∏ k' ∈ (range 1288).erase k, (X - C (XA xs k'))) %ₘ N

/-- The fold column residues. -/
noncomputable def RfA (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (j : ℕ) : E2[X] :=
  ∑ k ∈ range 1288, C (XA xs k ^ j * LrE b bo (fun u ↦ g u (xs k))) * LbA xs (Nz (zeta' bo)) k -
    (X ^ j * VpolB bo) %ₘ Nz (zeta' bo)

variable {xs}

theorem prod_erase_image (hinj : Set.InjOn xs ((range 1288 : Finset ℕ) : Set ℕ)) {k : ℕ} (hk : k < 1288)
    {β : Type} [CommMonoid β] (f : Fin (2 ^ 22) → β) :
    ∏ q ∈ ((range 1288).image xs).erase (xs k), f q = ∏ k' ∈ (range 1288).erase k, f (xs k') := by
  have e : ((range 1288).image xs).erase (xs k) = ((range 1288).erase k).image xs := by
    ext q
    simp only [mem_erase, mem_image, mem_range]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h ↦ hne (h ▸ rfl), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h ↦ hne (hinj (by simpa using ha) (by simpa using hk) h), a, ha, rfl⟩
  rw [e, prod_image]
  intro a ha c hc h
  exact hinj (by simpa using (mem_erase.1 ha).2) (by simpa using (mem_erase.1 hc).2) h

theorem Rs_alg (hinj : Set.InjOn xs ((range 1288 : Finset ℕ) : Set ℕ)) (b : Module.Basis (Fin 4) B32 E2)
    (o : (TermP1.shortD b).Coins) (vv : Fin 152 → E2) (l : Fin 152) (j : ℕ) :
    Rs b g o vv ((range 1288).image xs) l j = RsA g xs (o l).1.1 (o l).2 (vv l) j := by
  rw [Rs_eq, sum_image (fun a ha c hc e ↦ hinj ha hc e), RsA]
  refine congrArg₂ (fun a c : E2 ↦ a - c) ?_ rfl
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_erase_image hinj (mem_range.1 hk), cA, wA, prod_mul_distrib, prod_inv_distrib]
  ring

theorem Rf_alg (hinj : Set.InjOn xs ((range 1288 : Finset ℕ) : Set ℕ)) (b : Module.Basis (Fin 4) B32 E2)
    (bo : OutD) (j : ℕ) :
    Rf b g bo ((range 1288).image xs) j %ₘ Nz (zeta' bo) = RfA g xs b bo j := by
  rw [Rf_mod_eq, sum_image (fun a ha c hc e ↦ hinj ha hc e), RfA]
  refine congrArg₂ (fun a c : E2[X] ↦ a - c) ?_ rfl
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_erase_image hinj (mem_range.1 hk), LbA, wA, prod_mul_distrib, ← map_prod C, prod_inv_distrib]

/-- **One machine step on a residue**: for `deg t < 16`, `((X − c)·t) mod N = X·t − c·t − t_15·N`. -/
theorem mulXsub_mod (z c : E2) {t : E2[X]} (ht : t.natDegree < 16) :
    ((X - C c) * t) %ₘ Nz z = X * t - C c * t - C (t.coeff 15) * Nz z := by
  have hN := Nz_monic z
  have hd := natDegree_Nz z
  have e : (X - C c) * t = (X * t - C c * t - C (t.coeff 15) * Nz z) + C (t.coeff 15) * Nz z := by ring
  rw [e, add_modByMonic, (modByMonic_eq_zero_iff_dvd hN).2 (dvd_mul_left _ _), add_zero,
    (modByMonic_eq_self_iff hN).2]
  rw [degree_eq_natDegree hN.ne_zero, hd]
  refine (degree_le_iff_coeff_zero _ 15).2 (fun m hm ↦ ?_) |>.trans_lt (by exact_mod_cast (by norm_num : 15 < 16))
  have hm' : 16 ≤ m := by exact_mod_cast hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [coeff_sub, coeff_X_mul, coeff_C_mul]
  rw [coeff_eq_zero_of_natDegree_lt (show t.natDegree < m' + 1 by omega), mul_zero, sub_zero]
  rcases Nat.lt_or_ge 15 m' with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (Nz z).natDegree < m' + 1), mul_zero, sub_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : t.natDegree < m')]
  · obtain rfl : m' = 15 := by omega
    rw [show 15 + 1 = (Nz z).natDegree by rw [hd], hN.coeff_natDegree, mul_one, sub_self]

/-- Residues compose: `((X − c)·(t mod N)) mod N = ((X − c)·t) mod N`. -/
theorem mul_modByMonic_right (z : E2) (a t : E2[X]) : (a * (t %ₘ Nz z)) %ₘ Nz z = (a * t) %ₘ Nz z := by
  rw [modByMonic_congr (Nz_monic z)]
  rw [modByMonic_eq_sub_mul_div t (Nz z)]
  exact ⟨-(a * (t /ₘ Nz z)), by ring⟩

end Lvm6.Whir.PQ.BLD


end


end

section
-- Conv

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
def Checked (P : XIR) (C Z : ℕ) : Prop :=
  Lvm6.Subfield32.Static.wellFormed P = true ∧ Lvm6.Subfield32.Static.fixed P = true ∧
    Lvm6.FD.hasOutF P = false ∧ cost P 0 ≤ C ∧ sizeIR P ≤ Z

/-- Caps of `scan`: cost `85000000000000`, size `60000`. -/ def cScan : ℕ := 85000000000000
/-- . -/ def zScan : ℕ := 60000
/-- Caps of `wr`: cost `10^10`, size `6000`. -/ def cWr : ℕ := 10000000000
/-- . -/ def zWr : ℕ := 6000
/-- Caps of `mat`: cost `87000000000000`, size `110000`. -/ def cMat : ℕ := 87000000000000
/-- . -/ def zMat : ℕ := 110000

/-- **The builder**. -/
def bldOf (scan wr mat : XIR) : XIR := .seq scan (.seq wr mat)

theorem checked_seq {P Q : XIR} {C Z C' Z' : ℕ} (hP : Checked P C Z) (hQ : Checked Q C' Z') :
    Checked (.seq P Q) (C + C' + 1) (Z + Z' + 1) := by
  obtain ⟨w, f, o, c, z⟩ := hP
  obtain ⟨w', f', o', c', z'⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Lvm6.Subfield32.Static.wellFormed, w, w']
  · simp [Lvm6.Subfield32.Static.fixed, f, f']
  · simp [Lvm6.FD.hasOutF, o, o']
  · simp only [cost]; omega
  · simp only [sizeIR]; omega

theorem checked_bldOf {scan wr mat : XIR} (h2 : Checked scan cScan zScan) (h3 : Checked wr cWr zWr)
    (h4 : Checked mat cMat zMat) :
    Checked (bldOf scan wr mat) (cScan + (cWr + cMat + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_seq h2 (checked_seq h3 h4)

theorem rdE2_congr {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold rdE2 rdK; rw [h0, h1]

def XsAt (M : Mem) (xs : ℕ → Fin (2 ^ 22)) : Prop :=
  (∀ k < 1288, (rd M (xsB + k)).toNat = xs k) ∧ ∀ k k', k < k' → k' < 1288 → xs k < xs k'
def WOut (M : Mem) (xs : ℕ → Fin (2 ^ 22)) : Prop :=
  ∀ k < 1288, algebraMap BF64 E2 (rdK M (mXK + k)) = XA xs k ∧ algebraMap BF64 E2 (rdK M (mW + k)) = wA xs k
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

/-- The registers `C` reads and keeps. -/
def CK (M : Mem) : Prop :=
  rd M cvZ = toWord 0 ∧ rd M cv32 = toWord 32 ∧ rd M cvM = toWord (2 ^ 32 - 1) ∧ rd M c257 = toWord 743 ∧
    rd M c514 = toWord 1486 ∧ rd M c771 = toWord 2229 ∧ rd M c2 = toWord 2

/-- One entry: `re` to rows `t = 0, 1`, `im` to rows `t = 2, 3`. -/
def cvBody : XIR :=
  .seq (ldDec cvS) (.seq (halfC cvZ cvZ) (.seq (halfC cv32 c257) (.seq (.blk [.op .add cvA cvS cOne])
    (.seq (ldDec cvA) (.seq (halfC cvZ c514) (.seq (halfC cv32 c771)
      (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne])))))))

theorem cvBody_wf : WF cvBody :=
  ⟨ldDec_wf _, halfC_wf _ _, halfC_wf _ _, by simp [WF, Prim.dst, cvA], ldDec_wf _, halfC_wf _ _,
    halfC_wf _ _, by simp [WF, Prim.dst, cvS, cvD]⟩

/-- The cells one entry writes. -/
def BW (d i : ℕ) : Prop :=
  i = cvW ∨ i = 7 ∨ i = 8 ∨ i = cvV ∨ i = cvA ∨ i = cTmp ∨ i = cvS ∨ i = cvD ∨ i = d ∨ i = d + 743 ∨
    i = d + 1486 ∨ i = d + 2229

/-- `codeHalf` of a stored value, with the branch on `t` still open (definitional, heads aligned). -/
theorem codeHalf_rd (M : Mem) (p : ℕ) (t : Fin 4) : codeHalf (rdE2 M p) t =
    (if (t : ℕ) < 2 then decode (rd M p).toNat else decode (rd M (p + 1)).toNat) / 2 ^ (32 * ((t : ℕ) % 2)) %
      2 ^ 32 := rfl

theorem one_toWord : (1 : Word) = toWord 1 := rfl

/-- `a := b + c`. -/
theorem add1_sem (I : Array Word) (s : St) {a b c : ℕ} (ha : 4 ≤ a) (har : a < regs) (hz : regs ≤ s.M.size) :
    rd (semXIR I (.blk [.op .add a b c]) s).M a = XOp.add.eval (rd s.M b) (rd s.M c) ∧
      Fr s.M (semXIR I (.blk [.op .add a b c]) s).M (fun i ↦ i = a) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_self (by simp only [regs] at *; omega)
  · rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)

-- (tactic `frd` expanded in place at its uses)

theorem cvBody_sem (I : Array Word) (s : St) (hM : Inv s.M) (hK : CK s.M) {p d : ℕ}
    (hS : rd s.M cvS = toWord p) (hD : rd s.M cvD = toWord d) (hd : regs ≤ d) (hdp : d + 2229 < p)
    (hp : p + 2 < 2 ^ 40) (hds : d + 2229 < s.M.size) :
    (∀ t : Fin 4, rdK (semXIR I cvBody s).M (d + 743 * t) = point (codeHalf (rdE2 s.M p) t)) ∧
      rd (semXIR I cvBody s).M cvS = toWord (p + 2) ∧ rd (semXIR I cvBody s).M cvD = toWord (d + 1) ∧
      Fr s.M (semXIR I cvBody s).M (BW d) ∧ Inv (semXIR I cvBody s).M := by
  obtain ⟨kZ, k32, kM, k257, k514, k771, k2⟩ := hK
  have hz : regs ≤ s.M.size := hM.1
  have hd' : 256 ≤ d := hd
  have h1 : rd s.M cOne = toWord 1 := hM.2 0 (by decide)
  simp only [cvBody, semXIR_seq]
  -- 1: load and decode `re`
  obtain ⟨a1, f1, i1⟩ := ldDec_sem I s hM hS (by omega)
  have z1 : (semXIR I (ldDec cvS) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (ldDec cvS) s = s1 at a1 f1 i1 z1 ⊢
  -- 2: row `t = 0`
  obtain ⟨b2, f2, i2⟩ := halfC_sem I s1 i1 (kr := cvZ) (orr := cvZ) (k := 0) (d := d) (o := 0) (by decide)
    a1 (decode_lt' _) (by rw [f1 _ (by decide), kZ]) (by norm_num) (by rw [f1 _ (by decide), kM])
    (by rw [f1 _ (by decide), hD]) (by rw [f1 _ (by decide), kZ]) (by omega) (by omega) (by omega)
  have z2 : (semXIR I (halfC cvZ cvZ) s1).M.size = s.M.size := (size_sem ..).trans z1
  generalize semXIR I (halfC cvZ cvZ) s1 = s2 at b2 f2 i2 z2 ⊢
  have f2' : Fr s1.M s2.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 0) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f2 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e2 := f1.trans f2'
  -- 3: row `t = 1`
  obtain ⟨b3, f3, i3⟩ := halfC_sem I s2 i2 (kr := cv32) (orr := c257) (k := 32) (d := d) (o := 743)
    (by decide) (by rw [f2' _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]; exact a1) (decode_lt' _) (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k32]) (by norm_num)
    (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kM]) (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]) (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k257]) (by omega)
    (by omega) (by omega)
  have z3 : (semXIR I (halfC cv32 c257) s2).M.size = s.M.size := (size_sem ..).trans z2
  generalize semXIR I (halfC cv32 c257) s2 = s3 at b3 f3 i3 z3 ⊢
  have f3' : Fr s2.M s3.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 743) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f3 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e3 := e2.trans f3'
  -- 4: `cvA := cvS + 1`
  obtain ⟨b4, f4⟩ := add1_sem I s3 (a := cvA) (b := cvS) (c := cOne) (by decide) (by decide) (z3 ▸ hz)
  rw [e3 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), e3 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hS, h1, add_toWord] at b4
  have i4 : Inv (semXIR I (.blk [.op .add cvA cvS cOne]) s3).M := inv_sem I (by simp [WF, Prim.dst, cvA]) i3
  have z4 : (semXIR I (.blk [.op .add cvA cvS cOne]) s3).M.size = s.M.size := (size_sem ..).trans z3
  generalize semXIR I (.blk [.op .add cvA cvS cOne]) s3 = s4 at b4 f4 i4 z4 ⊢
  have e4 := e3.trans f4
  -- 5: load and decode `im`
  obtain ⟨a5, f5, i5⟩ := ldDec_sem I s4 i4 b4 (by omega)
  rw [e4 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))] at a5
  have z5 : (semXIR I (ldDec cvA) s4).M.size = s.M.size := (size_sem ..).trans z4
  generalize semXIR I (ldDec cvA) s4 = s5 at a5 f5 i5 z5 ⊢
  have e5 := e4.trans f5
  -- 6: row `t = 2`
  obtain ⟨b6, f6, i6⟩ := halfC_sem I s5 i5 (kr := cvZ) (orr := c514) (k := 0) (d := d) (o := 1486) (by decide)
    a5 (decode_lt' _) (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kZ]) (by norm_num) (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kM])
    (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]) (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k514]) (by omega) (by omega) (by omega)
  have z6 : (semXIR I (halfC cvZ c514) s5).M.size = s.M.size := (size_sem ..).trans z5
  generalize semXIR I (halfC cvZ c514) s5 = s6 at b6 f6 i6 z6 ⊢
  have f6' : Fr s5.M s6.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 1486) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f6 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e6 := e5.trans f6'
  -- 7: row `t = 3`
  obtain ⟨b7, f7, i7⟩ := halfC_sem I s6 i6 (kr := cv32) (orr := c771) (k := 32) (d := d) (o := 2229)
    (by decide) (by rw [f6' _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]; exact a5) (decode_lt' _) (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k32]) (by norm_num)
    (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kM]) (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]) (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k771]) (by omega)
    (by omega) (by omega)
  have z7 : (semXIR I (halfC cv32 c771) s6).M.size = s.M.size := (size_sem ..).trans z6
  generalize semXIR I (halfC cv32 c771) s6 = s7 at b7 f7 i7 z7 ⊢
  have f7' : Fr s6.M s7.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 2229) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f7 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e7 := e6.trans f7'
  -- 8: the pointers
  have z7' : regs ≤ s7.M.size := z7 ▸ hz
  have hS7 : rd s7.M cvS = toWord p := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hS]
  have hD7 : rd s7.M cvD = toWord d := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]
  have h27 : rd s7.M c2 = toWord 2 := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k2]
  have h17 : rd s7.M cOne = toWord 1 := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), h1]
  have i8 : Inv (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M :=
    inv_sem I (by simp [WF, Prim.dst, cvS, cvD]) i7
  have f8 : Fr s7.M (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M
      (fun i ↦ i = cvS ∨ i = cvD) := fun i hi ↦ by
    simp only [not_or] at hi
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm hi.2), rd_set_ne (Ne.symm hi.1)]
  have b8S : rd (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M cvS = toWord (p + 2) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by exact lt_of_lt_of_le (by decide : cvS < regs) i7.1),
      hS7, h27, add_toWord]
  have b8D : rd (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M cvD = toWord (d + 1) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by rw [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide : cvD < regs) i7.1), rd_set_ne (by decide),
      rd_set_ne (by decide), hD7, h17, add_toWord]
  generalize semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7 = s8 at i8 f8 b8S b8D ⊢
  have e8 := e7.trans f8
  refine ⟨fun t ↦ ?_, b8S, b8D, e8.mono (fun i hi ↦ by clear * - hi; simp only [BW, Nat.add_zero]; rcases hi with h | h <;> tauto), i8⟩
  have r0 : rdK s8.M (d + 0) = rdK s2.M (d + 0) := by unfold rdK; rw [(f3'.trans f4 |>.trans f5 |>.trans f6' |>.trans f7' |>.trans f8) _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  have r1 : rdK s8.M (d + 743) = rdK s3.M (d + 743) := by unfold rdK; rw [(f4.trans f5 |>.trans f6' |>.trans f7' |>.trans f8) _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  have r2 : rdK s8.M (d + 1486) = rdK s6.M (d + 1486) := by unfold rdK; rw [(f7'.trans f8) _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  have r3 : rdK s8.M (d + 2229) = rdK s7.M (d + 2229) := by unfold rdK; rw [f8 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  rw [codeHalf_rd]
  rcases t with ⟨t, ht⟩
  interval_cases t
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r0.trans b2
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r1.trans b3
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r2.trans b6
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r3.trans b7

end Lvm6.Whir.PQ.BLD

end

-- ===== module BLDConvL =====
section

/-! # CN-BLD item 4, phase C: the loops over the staging -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

/-! ## The loops -/

attribute [local irreducible] entryK storeM in
/-- **A `loopK` by an invariant on the memory** that ignores the counter and `cTmp` (as cnint's `loopK_inv`). -/
theorem loopK_invB (I : Array Word) {c n K : ℕ} (b : XIR) (hb : WF b) (P : ℕ → Mem → Prop)
    (s : St) (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (hP : ∀ j M M', (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → P j M →
      P j M')
    (h0 : P 0 s.M)
    (hstep : ∀ j (s' : St), j < K → Inv s'.M → P j s'.M → P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M := by
  have := loopK_run I b (fun j (s' : St) => Inv s'.M ∧ P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc, hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s' : St) hj ⟨h1, h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by omega),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2, this.1⟩

/-- `layD.mA`. -/ def mA0 : ℕ := 1000000000

theorem mA0_eq : Lvm6.Whir.PQ.Int.layD.mA = mA0 := rfl

/-- One row: `743` entries, then the pointer to the next row block. -/
def cvRow : XIR :=
  .seq (.blk [.const cvN2 (toWord 743)]) (.seq (.loopK cvC2 cvN2 (toWord 743) cvBody)
    (.blk [.op .add cvD cvD c771]))

/-- C's constants and pointers. -/
def cvInit : List Prim :=
  [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0),
      .const cv32 (toWord 32), .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743),
      .const c514 (toWord 1486), .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)]

/-- **Phase C**: the `168 × 743` staging values to the rows `0..527` of the matrix. -/
def convC : XIR := .seq (.blk cvInit) (.loopK cvC1 cvN1 (toWord 168) cvRow)

/-- The loop state: constants, pointers at entry `(r, j)`, size, cells below `hi` of the window may change, the
entries before `(r, j)` written. -/
def QC (M0 : Mem) (r j hi : ℕ) (M : Mem) : Prop :=
  CK M ∧ rd M cvS = toWord (mStage + 1486 * r + 2 * j) ∧ rd M cvD = toWord (mA0 + 2972 * r + j) ∧
    2 ^ 34 ≤ M.size ∧ (∀ x, regs ≤ x → ¬ (mA0 ≤ x ∧ x < hi) → rd M x = rd M0 x) ∧
    ∀ r' j' (t : Fin 4), (r' < r ∨ (r' = r ∧ j' < j)) → j' < 743 →
      rdK M (mA0 + 2972 * r' + j' + 743 * t) = point (codeHalf (rdE2 M0 (mStage + 2 * (743 * r' + j'))) t)

theorem QC_congr {M0 M M' : Mem} {r j hi : ℕ} (h : ∀ i, (regs ≤ i ∨ i = cvZ ∨ i = cv32 ∨ i = cvM ∨ i = c257 ∨
    i = c514 ∨ i = c771 ∨ i = c2 ∨ i = cvS ∨ i = cvD) → rd M' i = rd M i) (hs : M'.size = M.size)
    (hQ : QC M0 r j hi M) : QC M0 r j hi M' := by
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, hS, hD, hz, hf, hd⟩ := hQ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hs ▸ hz, fun x hx hn ↦ ?_, fun r' j' t h1 h2 ↦ ?_⟩
  · rw [h _ (Or.inr (Or.inl rfl))]; exact k1
  · rw [h _ (Or.inr (Or.inr (Or.inl rfl)))]; exact k2
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact k3
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact k4
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact k5
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; exact k6
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))]; exact k7
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]; exact hS
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))]; exact hD
  · rw [h x (Or.inl hx), hf x hx hn]
  · have hr : regs ≤ mA0 + 2972 * r' + j' + 743 * ↑t := by
      have : regs ≤ mA0 := by decide
      omega
    unfold rdK; rw [h _ (Or.inl hr)]; exact hd r' j' t h1 h2

-- (tactic `frd2` expanded in place at its uses)

theorem QC_mono {M0 M : Mem} {r j hi hi' : ℕ} (h : hi ≤ hi') (hQ : QC M0 r j hi M) : QC M0 r j hi' M :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, fun x hx hn ↦ hQ.2.2.2.2.1 x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩),
    hQ.2.2.2.2.2⟩

theorem cvBody_step (I : Array Word) (M0 : Mem) {r j : ℕ} (hr : r < 168) (hj : j < 743) (s : St)
    (hM : Inv s.M) (hQ : QC M0 r j (mA0 + 2972 * r + 2229 + j) s.M) :
    QC M0 r (j + 1) (mA0 + 2972 * r + 2229 + (j + 1)) (semXIR I cvBody s).M := by
  obtain ⟨hK, hS, hD, hz, hf, hd⟩ := hQ
  have hz' : 17179869184 ≤ s.M.size := hz
  have e1 : mStage = 8500004096 := rfl
  have e2 : mA0 = 1000000000 := rfl
  have e3 : regs = 256 := rfl
  obtain ⟨b1, b2, b3, b4, -⟩ := cvBody_sem I s hM hK (p := mStage + 1486 * r + 2 * j) (d := mA0 + 2972 * r + j)
    hS hD (by omega) (by omega) (by rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega) (by omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun x hx hn ↦ ?_, fun r' j' t h1 h2 ↦ ?_⟩
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k1
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k2
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k3
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k4
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k5
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k6
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k7
  · rw [b2]; congr 1
  · rw [b3]; rfl
  · rw [size_sem]; exact hz
  · have hx' : 256 ≤ x := hx
    rw [b4 x (by simp only [mA0] at hn; ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega))), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · have ht := t.isLt
    rcases (show (r' < r ∨ (r' = r ∧ j' < j)) ∨ (r' = r ∧ j' = j) by omega) with h | ⟨rfl, rfl⟩
    · unfold rdK
      rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]
      exact hd r' j' t h h2
    · rw [b1 t, show mStage + 1486 * r' + 2 * j' = mStage + 2 * (743 * r' + j') by ring,
        rdE2_congr (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))]

theorem cvRow_wf : WF cvRow := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

theorem convC_wf : WF convC := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

theorem cvRow_step (I : Array Word) (M0 : Mem) {r : ℕ} (hr : r < 168) (s : St) (hM : Inv s.M)
    (hQ : QC M0 r 0 (mA0 + 2972 * r) s.M) :
    QC M0 (r + 1) 0 (mA0 + 2972 * (r + 1)) (semXIR I cvRow s).M := by
  have e3 : regs = 256 := rfl
  have hwf := cvRow_wf
  rw [cvRow, semXIR_seq, semXIR_seq]
  have hz : regs ≤ s.M.size := hM.1
  have i1 : Inv (semXIR I (.blk [.const cvN2 (toWord 743)]) s).M := inv_sem I hwf.1 hM
  have n1 : rd (semXIR I (.blk [.const cvN2 (toWord 743)]) s).M cvN2 = toWord 743 := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_self (by simp only [cvN2]; omega)
  have q1 : QC M0 r 0 (mA0 + 2972 * r + 2229 + 0) (semXIR I (.blk [.const cvN2 (toWord 743)]) s).M := by
    refine QC_mono (by omega) (QC_congr (fun i hi ↦ ?_) (by rw [semBlk]; simp [runPrims, Prim.run]) hQ)
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    refine rd_set_ne ?_
    simp only [cvN2, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD] at hi ⊢; omega
  generalize semXIR I (.blk [.const cvN2 (toWord 743)]) s = s1 at i1 n1 q1 ⊢
  obtain ⟨q2, i2⟩ := loopK_invB I cvBody cvBody_wf (fun j M ↦ QC M0 r j (mA0 + 2972 * r + 2229 + j) M) s1 i1
    (c := cvC2) (n := cvN2) (K := 743) (by decide) (by decide) (by decide) n1 (by norm_num)
    (fun j M M' h hs hQ ↦ QC_congr (fun i hi ↦ h i
      (by simp only [cvC2, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD] at hi ⊢; omega)
      (by simp only [cTmp, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD] at hi ⊢; omega)) hs hQ)
    q1 (fun j s' hj hM' hQ ↦ cvBody_step I M0 hr hj s' hM' hQ)
  generalize semXIR I (.loopK cvC2 cvN2 (toWord 743) cvBody) s1 = s2 at q2 i2 ⊢
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, hS, hD, hz2, hf, hd⟩ := q2
  have hz2' : 256 ≤ s2.M.size := le_trans (by norm_num) hz2
  have fr : ∀ i, i ≠ cvD → rd (semXIR I (.blk [.op .add cvD cvD c771]) s2).M i = rd s2.M i := fun i hi ↦ by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)
  have dD : rd (semXIR I (.blk [.op .add cvD cvD c771]) s2).M cvD = toWord (mA0 + 2972 * (r + 1) + 0) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [cvD]; omega), hD, k6, add_toWord]; congr 1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, dD, ?_, fun x hx hn ↦ ?_, fun r' j' t h1 h2 ↦ ?_⟩
  · rw [fr _ (by decide)]; exact k1
  · rw [fr _ (by decide)]; exact k2
  · rw [fr _ (by decide)]; exact k3
  · rw [fr _ (by decide)]; exact k4
  · rw [fr _ (by decide)]; exact k5
  · rw [fr _ (by decide)]; exact k6
  · rw [fr _ (by decide)]; exact k7
  · rw [fr _ (by decide), hS]; congr 1
  · rw [size_sem]; exact hz2
  · rw [fr x (by simp only [cvD] at *; omega), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · have ht := t.isLt
    have e2 : mA0 = 1000000000 := rfl
    unfold rdK; rw [fr _ (by simp only [cvD]; omega)]
    exact hd r' j' t (by omega) h2

-- (tactic `dsc` expanded in place at its uses)

end Lvm6.Whir.PQ.BLD

end

-- ===== module BLDConvM =====
section

/-! # CN-BLD item 4, phase C: the whole pass -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

theorem rd_runPrims_last (pre post : List Prim) {i : ℕ} {w : Word} (hpost : ∀ p ∈ post, p.dst ≠ i) (M : Mem)
    (hi : i < M.size) : rd (runPrims (pre ++ Prim.const i w :: post) M) i = w := by
  rw [runPrims_append, runPrims_cons, rd_runPrims_of_not_writes hpost, Prim.run,
    rd_set_self (by rw [size_runPrims]; exact hi)]

theorem cvInit_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 34 ≤ s.M.size) :
    QC s.M 0 0 (mA0 + 2972 * 0) (semXIR I (.blk cvInit) s).M ∧
      rd (semXIR I (.blk cvInit) s).M cvN1 = toWord 168 := by
  have hz' : 256 ≤ s.M.size := hM.1
  rw [semBlk]; dsimp only
  have hf : ∀ x, regs ≤ x → rd (runPrims cvInit s.M) x = rd s.M x := fun x hx ↦
    rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [cvInit, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [regs] at hx
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Prim.dst, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cvN1] <;> omega) _
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun x hx _ ↦ hf x hx, fun r' j' t h1 _ ↦ by omega⟩, ?_⟩
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0)] ++ .const cvZ (toWord 0) :: [.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvZ]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0)] ++ .const cv32 (toWord 32) :: [
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cv32]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32)] ++ .const cvM (toWord (2 ^ 32 - 1)) :: [
      .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvM]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1))] ++ .const c257 (toWord 743) :: [.const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c257]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743)] ++ .const c514 (toWord 1486) :: [
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c514]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486)] ++ .const c771 (toWord 2229) :: [
      .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c771]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229)] ++ .const c2 (toWord 2) :: [.const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c2]; omega)
  · rw [show cvInit = [] ++ .const cvS (toWord mStage) :: [.const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvS]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage)] ++ .const cvD (toWord mA0) :: [.const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2), .const cvN1 (toWord 168)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvD]; omega)
  · rw [size_runPrims]; exact hz
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 743), .const c514 (toWord 1486),
      .const c771 (toWord 2229), .const c2 (toWord 2)] ++ .const cvN1 (toWord 168) :: [] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvN1]; omega)

theorem convC_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 34 ≤ s.M.size) :
    Inv (semXIR I convC s).M ∧
      (∀ x, regs ≤ x → ¬ (mA0 ≤ x ∧ x < mA0 + 2972 * 168) → rd (semXIR I convC s).M x = rd s.M x) ∧
      ∀ r < 168, ∀ j < 743, ∀ t : Fin 4, rdK (semXIR I convC s).M (mA0 + 2972 * r + j + 743 * t) =
        point (codeHalf (rdE2 s.M (mStage + 2 * (743 * r + j))) t) := by
  have hwf := convC_wf
  rw [convC, semXIR_seq]
  have i1 := inv_sem I hwf.1 hM
  obtain ⟨q1, n1⟩ := cvInit_sem I s hM hz
  generalize semXIR I (.blk cvInit) s = s1 at i1 q1 n1 ⊢
  obtain ⟨q2, i2⟩ := loopK_invB I cvRow cvRow_wf (fun r M ↦ QC s.M r 0 (mA0 + 2972 * r) M) s1 i1
    (c := cvC1) (n := cvN1) (K := 168) (by decide) (by decide) (by decide) n1 (by norm_num)
    (fun j M M' h hs hQ ↦ QC_congr (fun i hi ↦ h i
      (by simp only [cvC1, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD, regs] at hi ⊢; omega)
      (by simp only [cTmp, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD, regs] at hi ⊢; omega)) hs hQ)
    q1 (fun r s' hr hM' hQ ↦ cvRow_step I s.M hr s' hM' hQ)
  refine ⟨i2, fun x hx hn ↦ q2.2.2.2.2.1 x hx hn, fun r hr j hj t ↦ q2.2.2.2.2.2 r j t (Or.inl hr) hj⟩

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDZero =====
section

/-!
# CN-BLD item 4, phase Z: the rows `528 ≤ i < 2^19` of the matrix are zero

One store per cell of `[zS, zS + zN)`, `zS = mA + 257·528`, `zN = 257·(2^19 − 528)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X

/-- . -/ def zD : ℕ := 130
/-- . -/ def zZ : ℕ := 131
/-- . -/ def zC : ℕ := 132
/-- . -/ def zNr : ℕ := 133
/-- The first zero cell, `mA + 257·528`. -/ def zS : ℕ := mA0 + 2972 * 168
/-- The number of zero cells. -/ def zCnt : ℕ := 743 * 1024 - 2972 * 168

/-- One cell. -/ def zBody : XIR := .seq (.store zD zZ) (.blk [.op .add zD zD cOne])

/-- **Phase Z**. -/
def zeroZ : XIR :=
  .seq (.blk [.const zD (toWord zS), .const zZ (toWord 0), .const zNr (toWord zCnt)])
    (.loopK zC zNr (toWord zCnt) zBody)

theorem zBody_wf : WF zBody := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide)

theorem zeroZ_wf : WF zeroZ := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide)

/-- The loop state after `j` cells. -/
def QZ (M0 : Mem) (j : ℕ) (M : Mem) : Prop :=
  rd M zD = toWord (zS + j) ∧ rd M zZ = toWord 0 ∧ 2 ^ 34 ≤ M.size ∧
    (∀ x, regs ≤ x → ¬ (zS ≤ x ∧ x < zS + j) → rd M x = rd M0 x) ∧ ∀ x, zS ≤ x → x < zS + j → rd M x = toWord 0

theorem zBody_step (I : Array Word) (M0 : Mem) {j : ℕ} (hj : j < zCnt) (s : St) (hM : Inv s.M)
    (hQ : QZ M0 j s.M) : QZ M0 (j + 1) (semXIR I zBody s).M := by
  obtain ⟨hD, hZ, hz, hf, h0⟩ := hQ
  have e1 : zS = 1000499296 := rfl
  have e2 : zCnt = 261536 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 17179869184 ≤ s.M.size := hz
  rw [zBody, semXIR_seq]
  obtain ⟨st1, st2, st3⟩ := store_sem I s hM (p := zD) (v := zZ) (x := zS + j) (by decide) (by decide) hD
    (by omega) (by omega) (by omega)
  have z1 : (semXIR I (.store zD zZ) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.store zD zZ) s = s1 at st1 st2 st3 z1 ⊢
  have hz1 : 256 ≤ s1.M.size := st3.1
  have fr : ∀ i, i ≠ zD → rd (semXIR I (.blk [.op .add zD zD cOne]) s1).M i = rd s1.M i := fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)
  have h1 : rd s1.M cOne = toWord 1 := st3.2 0 (by decide)
  refine ⟨?_, ?_, ?_, fun x hx hn ↦ ?_, fun x h1 h2 ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [zD]; omega), st2 _ (by simp only [zD]; omega) (by decide), hD, h1, add_toWord]
    rfl
  · rw [fr _ (by decide), st2 _ (by simp only [zZ]; omega) (by decide), hZ]
  · rw [size_sem, z1]; exact hz
  · rw [fr _ (by simp only [zD]; omega), st2 _ (by omega) (by simp only [cTmp]; omega),
      hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · rw [fr _ (by simp only [zD]; omega)]
    rcases Nat.lt_or_ge x (zS + j) with h | h
    · rw [st2 _ (by omega) (by simp only [cTmp]; omega), h0 x h1 h]
    · rw [show x = zS + j by omega, st1, hZ]

theorem zeroZ_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 34 ≤ s.M.size) :
    Inv (semXIR I zeroZ s).M ∧
      (∀ x, regs ≤ x → ¬ (zS ≤ x ∧ x < zS + zCnt) → rd (semXIR I zeroZ s).M x = rd s.M x) ∧
      ∀ x, zS ≤ x → x < zS + zCnt → rd (semXIR I zeroZ s).M x = toWord 0 := by
  have hwf := zeroZ_wf
  rw [zeroZ, semXIR_seq]
  have hz' : 256 ≤ s.M.size := hM.1
  have i1 := inv_sem I hwf.1 hM
  have hR : ∀ i, regs ≤ i → rd (semXIR I (.blk [.const zD (toWord zS), .const zZ (toWord 0),
      .const zNr (toWord zCnt)]) s).M i = rd s.M i := fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [zNr]; omega), rd_set_ne (by simp only [zZ]; omega),
      rd_set_ne (by simp only [zD]; omega)]
  have q1 : QZ s.M 0 (semXIR I (.blk [.const zD (toWord zS), .const zZ (toWord 0),
      .const zNr (toWord zCnt)]) s).M := by
    refine ⟨?_, ?_, ?_, fun x hx _ ↦ hR x hx, fun x h1 h2 ↦ by omega⟩
    · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [zD]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, zZ]; omega)]
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1 : rd (semXIR I (.blk [.const zD (toWord zS), .const zZ (toWord 0),
      .const zNr (toWord zCnt)]) s).M zNr = toWord zCnt := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, zNr]; omega)]
  generalize semXIR I (.blk [.const zD (toWord zS), .const zZ (toWord 0), .const zNr (toWord zCnt)]) s = s1
    at i1 q1 n1 ⊢
  have hP : ∀ j M M', (∀ i, i ≠ zC → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QZ s.M j M →
      QZ s.M j M' := by
    intro j M M' h hs ⟨a, b, c, d, e⟩
    have hr : ∀ x, regs ≤ x → rd M' x = rd M x := fun x hx ↦
      h x (by simp only [zC, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)
    refine ⟨?_, ?_, hs ▸ c, fun x hx hn ↦ ?_, fun x h1 h2 ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [hr x hx]; exact d x hx hn
    · rw [hr x (le_trans (by decide) h1)]; exact e x h1 h2
  obtain ⟨q2, i2⟩ := loopK_invB I zBody zBody_wf (fun j M ↦ QZ s.M j M) s1 i1 (c := zC) (n := zNr) (K := zCnt)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ zBody_step I s.M hj s' hM' hQ)
  exact ⟨i2, q2.2.2.2.1, q2.2.2.2.2⟩

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDW =====
section

/-!
# CN-BLD item 4, phase W: the points `X_k` and the weights `w_k`

* `W1`: `X_k = point (xs k)` at `mXK + k` (load the column, encode, store);
* `W2`: `w_k = (∏_{k' ≠ k} (X_k + X_k'))⁻¹` at `mW + k` (`1288 × 511` `K` products, `1288` inversions; in
  characteristic `2`, `X_k + X_k' = X_k − X_k'`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2)

/-- . -/ def wP : ℕ := 128
/-- . -/ def wQr : ℕ := 129
/-- . -/ def wC1 : ℕ := 130
/-- . -/ def wN1 : ℕ := 131
/-- . -/ def wC2 : ℕ := 132
/-- . -/ def wN2 : ℕ := 133
/-- . -/ def wAc : ℕ := 134
/-- . -/ def wXr : ℕ := 135
/-- . -/ def wY : ℕ := 136
/-- . -/ def wTr : ℕ := 137
/-- . -/ def wF : ℕ := 138
/-- . -/ def wKr : ℕ := 139
/-- . -/ def wJr : ℕ := 140
/-- . -/ def wR : ℕ := 141
/-- . -/ def wS : ℕ := 142
/-- . -/ def wI : ℕ := 143
/-- . -/ def wC3 : ℕ := 144
/-- . -/ def wN3 : ℕ := 145

/-! ## W1: the points -/

/-- One column: `cvV := M[wP]; encode; M[wQr] := cvV`. -/
def w1Body : XIR :=
  .seq (.load cvV wP) (.seq (.seq (encW cvV) (.store wQr cvV)) (.blk [.op .add wP wP cOne, .op .add wQr wQr cOne]))

/-- **W1**. -/
def phW1 : XIR :=
  .seq (.blk [.const wP (toWord xsB), .const wQr (toWord mXK), .const wN1 (toWord 1288)])
    (.loopK wC1 wN1 (toWord 1288) w1Body)

theorem w1Body_wf : WF w1Body := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem phW1_wf : WF phW1 := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

theorem toWord_toNat (w : Word) : toWord w.toNat = w := by
  simp only [toWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- W1's loop state after `k` columns. -/
def QW1 (M0 : Mem) (k : ℕ) (M : Mem) : Prop :=
  rd M wP = toWord (xsB + k) ∧ rd M wQr = toWord (mXK + k) ∧ 2 ^ 34 ≤ M.size ∧
    (∀ x, regs ≤ x → ¬ (mXK ≤ x ∧ x < mXK + k) → rd M x = rd M0 x) ∧
    ∀ k' < k, rdK M (mXK + k') = point (rd M0 (xsB + k')).toNat

theorem w1Body_step (I : Array Word) (M0 : Mem) {k : ℕ} (hk : k < 1288) (s : St) (hM : Inv s.M)
    (hQ : QW1 M0 k s.M) : QW1 M0 (k + 1) (semXIR I w1Body s).M := by
  obtain ⟨hP, hQ', hz, hf, hd⟩ := hQ
  have e1 : xsB = 8400000000 := rfl
  have e2 : mXK = 8500000000 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 17179869184 ≤ s.M.size := hz
  rw [w1Body, semXIR_seq, semXIR_seq]
  obtain ⟨l1, l2, l3⟩ := load_sem I s hM (d := cvV) (by decide) (by decide) hP (by omega)
  have z1 : (semXIR I (.load cvV wP) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load cvV wP) s = s1 at l1 l2 l3 z1 ⊢
  rw [hf _ (by omega) (by omega)] at l1
  obtain ⟨e1', e2', e3', e4'⟩ := encStore_sem I s1 l3 (p := wQr) (x := mXK + k) (h := (rd M0 (xsB + k)).toNat)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [l1, toWord_toNat]) (BitVec.isLt _)
    (by rw [l2 _ (by decide), hQ']) (by omega) (by omega) (by omega)
  have z2 : (semXIR I (.seq (encW cvV) (.store wQr cvV)) s1).M.size = s.M.size := (size_sem ..).trans z1
  generalize semXIR I (.seq (encW cvV) (.store wQr cvV)) s1 = s2 at e1' e2' e3' e4' z2 ⊢
  have hz2 : 256 ≤ s2.M.size := e4'.1
  have h1 : rd s2.M cOne = toWord 1 := e4'.2 0 (by decide)
  have fr : ∀ i, i ≠ wP → i ≠ wQr → rd (semXIR I (.blk [.op .add wP wP cOne, .op .add wQr wQr cOne]) s2).M i =
      rd s2.M i := fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  have rP : rd s2.M wP = toWord (xsB + k) := by
    rw [e3' _ (by decide) (by decide) (by decide) (by decide) (by decide), l2 _ (by decide), hP]
  have rQ : rd s2.M wQr = toWord (mXK + k) := by
    rw [e3' _ (by decide) (by decide) (by decide) (by decide) (by decide), l2 _ (by decide), hQ']
  refine ⟨?_, ?_, ?_, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [wP]; omega), rP, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wQr]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), rQ, h1, add_toWord]; rfl
  · rw [size_sem, z2]; exact hz
  · rw [fr x (by simp only [wP]; omega) (by simp only [wQr]; omega), e2' x (by omega) hx,
      l2 x (by simp only [cvV]; omega), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · unfold rdK
    rw [fr _ (by simp only [wP]; omega) (by simp only [wQr]; omega)]
    rcases Nat.lt_or_ge k' k with h | h
    · rw [e2' _ (by omega) (by omega), l2 _ (by simp only [cvV]; omega)]
      exact hd k' h
    · obtain rfl : k' = k := by omega
      exact e1'

theorem phW1_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 34 ≤ s.M.size) :
    Inv (semXIR I phW1 s).M ∧ 2 ^ 34 ≤ (semXIR I phW1 s).M.size ∧
      (∀ x, regs ≤ x → ¬ (mXK ≤ x ∧ x < mXK + 1288) → rd (semXIR I phW1 s).M x = rd s.M x) ∧
      ∀ k < 1288, rdK (semXIR I phW1 s).M (mXK + k) = point (rd s.M (xsB + k)).toNat := by
  have hwf := phW1_wf
  rw [phW1, semXIR_seq]
  have hz' : 256 ≤ s.M.size := hM.1
  have i1 := inv_sem I hwf.1 hM
  have hR : ∀ i, regs ≤ i → rd (semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK),
      .const wN1 (toWord 1288)]) s).M i = rd s.M i := fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [wN1]; omega), rd_set_ne (by simp only [wQr]; omega),
      rd_set_ne (by simp only [wP]; omega)]
  have q1 : QW1 s.M 0 (semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK),
      .const wN1 (toWord 1288)]) s).M := by
    refine ⟨?_, ?_, ?_, fun x hx _ ↦ hR x hx, fun k' hk ↦ by omega⟩
    · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [wP]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wQr]; omega)]; rfl
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1 : rd (semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK),
      .const wN1 (toWord 1288)]) s).M wN1 = toWord 1288 := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wN1]; omega)]
  generalize semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK), .const wN1 (toWord 1288)]) s = s1
    at i1 q1 n1 ⊢
  have hP : ∀ j M M', (∀ i, i ≠ wC1 → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QW1 s.M j M →
      QW1 s.M j M' := by
    intro j M M' h hs ⟨a, b, c, d, e⟩
    have hr : ∀ x, regs ≤ x → rd M' x = rd M x := fun x hx ↦
      h x (by simp only [wC1, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)
    refine ⟨?_, ?_, hs ▸ c, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [hr x hx]; exact d x hx hn
    · unfold rdK; rw [hr _ (le_trans (by decide) (Nat.le_add_right _ _))]; exact e k' hk'
  obtain ⟨q2, i2⟩ := loopK_invB I w1Body w1Body_wf (fun j M ↦ QW1 s.M j M) s1 i1 (c := wC1) (n := wN1) (K := 1288)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ w1Body_step I s.M hj s' hM' hQ)
  exact ⟨i2, q2.2.2.1, q2.2.2.2.1, q2.2.2.2.2⟩

/-! ## W2: the weights -/

/-- One factor `k'`: `wTr := X_k + X_k'`, multiplied in unless `k' = k`. -/
def w2In : XIR :=
  .seq (.load wY wR) (.seq (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr])
    (.seq (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) (.blk [.op .add wR wR cOne, .op .add wJr wJr cOne])))

/-- One weight `k`. -/
def w2Out : XIR :=
  .seq (.blk [.const wAc (toWord 1), .const wR (toWord mXK), .const wJr (toWord 0), .const wN2 (toWord 1288)])
    (.seq (.load wXr wQr) (.seq (.loopK wC2 wN2 (toWord 1288) w2In) (.seq (.blk (invKC wI wAc))
      (.seq (.store wS wI) (.blk [.op .add wS wS cOne, .op .add wQr wQr cOne, .op .add wKr wKr cOne])))))

/-- **W2**. -/
def phW2 : XIR :=
  .seq (.blk [.const wQr (toWord mXK), .const wS (toWord mW), .const wKr (toWord 0), .const wN3 (toWord 1288)])
    (.loopK wC3 wN3 (toWord 1288) w2Out)

theorem w2In_wf : WF w2In := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem w2Out_wf : WF w2Out := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem phW2_wf : WF phW2 := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

/-- The product of the first `j` factors. -/
noncomputable def prW (M1 : Mem) (k j : ℕ) : BF64 :=
  ∏ k' ∈ (range j).filter (· ≠ k), (rdK M1 (mXK + k) + rdK M1 (mXK + k'))

/-- The inner loop state: registers `wQr wS wKr wXr` and the heap as at `M1`, the product so far. -/
def QI (M1 : Mem) (k j : ℕ) (M : Mem) : Prop :=
  (∀ i, (regs ≤ i ∨ i = wQr ∨ i = wS ∨ i = wKr ∨ i = wXr) → rd M i = rd M1 i) ∧
    rd M wR = toWord (mXK + j) ∧ rd M wJr = toWord j ∧ 2 ^ 34 ≤ M.size ∧ rdK M wAc = prW M1 k j

theorem toWord_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : toWord a = toWord b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_toWord ha, toNat_toWord hb] at this

theorem w2In_step (I : Array Word) (M1 : Mem) {k j : ℕ} (hk : k < 1288) (hj : j < 1288)
    (hX : rd M1 wXr = rd M1 (mXK + k)) (hK : rd M1 wKr = toWord k) (s : St) (hM : Inv s.M)
    (hQ : QI M1 k j s.M) : QI M1 k (j + 1) (semXIR I w2In s).M := by
  obtain ⟨hf, hR, hJ, hz, hA⟩ := hQ
  have e2 : mXK = 8500000000 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 17179869184 ≤ s.M.size := hz
  rw [w2In, semXIR_seq, semXIR_seq, semXIR_seq]
  obtain ⟨l1, l2, l3⟩ := load_sem I s hM (d := wY) (by decide) (by decide) hR (by omega)
  have z1 : (semXIR I (.load wY wR) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load wY wR) s = s1 at l1 l2 l3 z1 ⊢
  rw [hf _ (Or.inl (by omega))] at l1
  -- the block
  have i2 : Inv (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M := inv_sem I w2In_wf.2.1 l3
  have z2 : (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M.size = s.M.size := (size_sem ..).trans z1
  have hz1 : 256 ≤ s1.M.size := l3.1
  have bT : rdK (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M wTr =
      rdK M1 (mXK + k) + rdK M1 (mXK + j) := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    unfold rdK
    rw [rd_set_ne (by decide), rd_set_self (by simp only [wTr]; omega), l1, l2 _ (by decide),
      hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hX]
    exact wK_xor _ _
  have bF : rd (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M wF =
      if k = j then 1 else 0 := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wF]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), l2 _ (by decide), l2 _ (by decide), hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hK, hJ]
    simp only [XOp.eval]
    by_cases h : k = j
    · simp [h]
    · rw [if_neg (fun e ↦ h (toWord_inj (by omega) (by omega) e)), if_neg h]
  have fB : ∀ i, i ≠ wTr → i ≠ wF → rd (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M i =
      rd s1.M i := fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  generalize semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1 = s2 at i2 z2 bT bF fB ⊢
  -- the product
  have hz2 : 256 ≤ s2.M.size := i2.1
  have iteE : semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2 =
      if k = j then s2 else ⟨runPrims (mulKC wAc wAc wTr) s2.M, s2.o⟩ := by
    show (if rd s2.M wF = 0 then semXIR I (.blk (mulKC wAc wAc wTr)) s2 else semXIR I (.blk []) s2) = _
    rw [bF]
    by_cases h : k = j
    · rw [if_pos h, if_neg (by decide), if_pos h, semBlk]; rfl
    · rw [if_neg h, if_pos rfl, if_neg h, semBlk]
  have i3 : Inv (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M := inv_sem I w2In_wf.2.2.1 i2
  have z3 : (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M.size = s.M.size :=
    (size_sem ..).trans z2
  have f3 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ wAc → rd (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M i =
      rd s2.M i := fun i h1 h2 ↦ by
    rw [iteE]; split
    · rfl
    · dsimp only; exact mulKC_frame _ _ _ h1 h2 _
  have pA : rdK s2.M wAc = prW M1 k j := by
    unfold rdK; rw [fB _ (by decide) (by decide), l2 _ (by decide)]; exact hA
  have a3 : rdK (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M wAc = prW M1 k (j + 1) := by
    rw [iteE, prW, Finset.range_add_one, filter_insert]
    by_cases h : k = j
    · rw [if_pos h, if_neg (by simp [h])]; exact pA
    · rw [if_neg h, if_pos (Ne.symm h), prod_insert (by simp)]
      dsimp only
      rw [mulKC_spec i2 (by decide) (by decide) (by decide) (by decide), pA, bT, prW, mul_comm]
  generalize semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2 = s3 at i3 z3 f3 a3 ⊢
  -- the pointers
  have hz3 : 256 ≤ s3.M.size := i3.1
  have h1 : rd s3.M cOne = toWord 1 := i3.2 0 (by decide)
  have fr : ∀ i, i ≠ wR → i ≠ wJr → rd (semXIR I (.blk [.op .add wR wR cOne, .op .add wJr wJr cOne]) s3).M i =
      rd s3.M i := fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  have back : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ wAc → i ≠ wTr → i ≠ wF → i ≠ wY → rd s3.M i = rd s.M i :=
    fun i a b c d e ↦ by rw [f3 i a b, fB i c d, l2 i e]
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [fr i (by simp only [wR, wQr, wS, wKr, wXr, regs] at *; omega) (by simp only [wJr, wQr, wS, wKr, wXr, regs] at *; omega),
      back i (by simp only [wQr, wS, wKr, wXr, regs] at *; omega) (by simp only [wAc, wQr, wS, wKr, wXr, regs] at *; omega)
        (by simp only [wTr, wQr, wS, wKr, wXr, regs] at *; omega) (by simp only [wF, wQr, wS, wKr, wXr, regs] at *; omega)
        (by simp only [wY, wQr, wS, wKr, wXr, regs] at *; omega), hf i hi]
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [wR]; omega),
      back _ (by decide) (by decide) (by decide) (by decide) (by decide), hR, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wJr]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), back _ (by decide) (by decide) (by decide) (by decide) (by decide), hJ, h1, add_toWord]
  · rw [size_sem, z3]; exact hz
  · unfold rdK; rw [fr _ (by decide) (by decide)]; exact a3

/-- W2's loop state after `k` weights. -/
def QW2 (M1 : Mem) (k : ℕ) (M : Mem) : Prop :=
  rd M wQr = toWord (mXK + k) ∧ rd M wS = toWord (mW + k) ∧ rd M wKr = toWord k ∧ 2 ^ 34 ≤ M.size ∧
    (∀ x, regs ≤ x → ¬ (mW ≤ x ∧ x < mW + k) → rd M x = rd M1 x) ∧
    ∀ k' < k, rdK M (mW + k') = (prW M1 k' 1288)⁻¹

theorem w2Out_step (I : Array Word) (M1 : Mem) {k : ℕ} (hk : k < 1288) (s : St) (hM : Inv s.M)
    (hQ : QW2 M1 k s.M) : QW2 M1 (k + 1) (semXIR I w2Out s).M := by
  obtain ⟨hQr, hS, hK, hz, hf, hd⟩ := hQ
  have e2 : mXK = 8500000000 := rfl
  have e4 : mW = 8500002048 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 17179869184 ≤ s.M.size := hz
  have hz0 : 256 ≤ s.M.size := hM.1
  have hwf := w2Out_wf
  rw [w2Out, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- the constants
  set B1 : List Prim := [.const wAc (toWord 1), .const wR (toWord mXK), .const wJr (toWord 0),
    .const wN2 (toWord 1288)] with hB1
  have i1 : Inv (semXIR I (.blk B1) s).M := inv_sem I hwf.1 hM
  have z1 : (semXIR I (.blk B1) s).M.size = s.M.size := size_sem ..
  have f1 : ∀ i, i ≠ wAc → i ≠ wR → i ≠ wJr → i ≠ wN2 → rd (semXIR I (.blk B1) s).M i = rd s.M i :=
    fun i a b c d ↦ by
      rw [semBlk]; dsimp only; simp only [hB1, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (Ne.symm d), rd_set_ne (Ne.symm c), rd_set_ne (Ne.symm b), rd_set_ne (Ne.symm a)]
  have v1 : rd (semXIR I (.blk B1) s).M wAc = toWord 1 ∧ rd (semXIR I (.blk B1) s).M wR = toWord (mXK + 0) ∧
      rd (semXIR I (.blk B1) s).M wJr = toWord 0 ∧ rd (semXIR I (.blk B1) s).M wN2 = toWord 1288 := by
    rw [semBlk]; dsimp only; simp only [hB1, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [wAc]; omega)]
    · rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wR]; omega)]
      rfl
    · rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wJr]; omega)]
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds, wN2]; omega)]
  generalize semXIR I (.blk B1) s = s1 at i1 z1 f1 v1 ⊢
  obtain ⟨vA, vR, vJ, vN⟩ := v1
  -- the point `X_k`
  obtain ⟨l1, l2, l3⟩ := load_sem I s1 i1 (d := wXr) (by decide) (by decide)
    (by rw [f1 wQr (by decide) (by decide) (by decide) (by decide)]; exact hQr) (by omega)
  have z2 : (semXIR I (.load wXr wQr) s1).M.size = s.M.size := (size_sem ..).trans z1
  generalize semXIR I (.load wXr wQr) s1 = s2 at l1 l2 l3 z2 ⊢
  have hX : rd s2.M wXr = rd s2.M (mXK + k) := by
    rw [l1, l2 _ (by simp only [wXr]; omega)]
  have hXM : ∀ x, regs ≤ x → rd s2.M x = rd s.M x := fun x hx ↦ by
    rw [l2 x (by simp only [wXr, regs] at *; omega), f1 x (by simp only [wAc, regs] at *; omega)
      (by simp only [wR, regs] at *; omega) (by simp only [wJr, regs] at *; omega)
      (by simp only [wN2, regs] at *; omega)]
  have hK2 : rd s2.M wKr = toWord k := by
    rw [l2 _ (by decide), f1 _ (by decide) (by decide) (by decide) (by decide), hK]
  -- the product
  have q0 : QI s2.M k 0 s2.M := ⟨fun _ _ ↦ rfl, by rw [l2 _ (by decide)]; exact vR,
    by rw [l2 _ (by decide)]; exact vJ, z2 ▸ hz, by
      unfold rdK; rw [l2 _ (by decide), vA]; simp [prW]; rfl⟩
  have hPI : ∀ j M M', (∀ i, i ≠ wC2 → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QI s2.M k j M →
      QI s2.M k j M' := by
    intro j M M' h hs ⟨a, b, c, d, e⟩
    refine ⟨fun i hi ↦ ?_, ?_, ?_, hs ▸ d, ?_⟩
    · rw [h i (by simp only [wC2, wQr, wS, wKr, wXr, regs] at *; omega)
        (by simp only [cTmp, wQr, wS, wKr, wXr, regs] at *; omega)]; exact a i hi
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [h _ (by decide) (by decide)]; exact c
    · unfold rdK; rw [h _ (by decide) (by decide)]; exact e
  obtain ⟨q3, i3⟩ := loopK_invB I w2In w2In_wf (fun j M ↦ QI s2.M k j M) s2 l3 (c := wC2) (n := wN2) (K := 1288)
    (by decide) (by decide) (by decide) (by rw [l2 _ (by decide)]; exact vN) (by decide) hPI q0
    (fun j s' hj hM' hQ ↦ w2In_step I s2.M hk hj hX hK2 s' hM' hQ)
  have z3 : (semXIR I (.loopK wC2 wN2 (toWord 1288) w2In) s2).M.size = s.M.size := (size_sem ..).trans z2
  generalize semXIR I (.loopK wC2 wN2 (toWord 1288) w2In) s2 = s3 at q3 i3 z3 ⊢
  obtain ⟨g3, -, -, -, a3⟩ := q3
  have pr : prW s2.M k 1288 = prW M1 k 1288 := by
    unfold prW rdK
    refine prod_congr rfl fun k' hk' ↦ ?_
    have hk'' : k' < 1288 := mem_range.1 (mem_filter.1 hk').1
    rw [hXM _ (by omega), hXM _ (by omega), hf _ (by omega) (by omega), hf _ (by omega) (by omega)]
  -- the inverse
  have hz3 : 256 ≤ s3.M.size := i3.1
  have a4 : rdK (semXIR I (.blk (invKC wI wAc)) s3).M wI = (prW M1 k 1288)⁻¹ := by
    rw [semBlk]; dsimp only; rw [invKC_spec i3 (by decide) (by decide), a3, pr]
  have f4 : ∀ i, (i < 5 ∨ 12 ≤ i) → i ≠ wI → rd (semXIR I (.blk (invKC wI wAc)) s3).M i = rd s3.M i :=
    fun i h1 h2 ↦ by rw [semBlk]; dsimp only; exact invKC_frame _ _ h1 h2 _
  have i4 : Inv (semXIR I (.blk (invKC wI wAc)) s3).M := inv_sem I hwf.2.2.2.1 i3
  have z4 : (semXIR I (.blk (invKC wI wAc)) s3).M.size = s.M.size := (size_sem ..).trans z3
  generalize semXIR I (.blk (invKC wI wAc)) s3 = s4 at a4 f4 i4 z4 ⊢
  have back : ∀ i, (regs ≤ i ∨ i = wQr ∨ i = wS ∨ i = wKr) → rd s4.M i = rd s.M i := fun i hi ↦ by
    rw [f4 i (by simp only [wQr, wS, wKr, regs] at *; omega) (by simp only [wI, wQr, wS, wKr, regs] at *; omega),
      g3 i (by rcases hi with h | h | h | h <;> simp only [h, true_or, or_true])]
    rcases hi with h | h | h | h
    · exact hXM i h
    all_goals (subst h; rw [l2 _ (by decide), f1 _ (by decide) (by decide) (by decide) (by decide)])
  -- the store
  obtain ⟨st1, st2, st3⟩ := store_sem I s4 i4 (p := wS) (v := wI) (x := mW + k) (by decide) (by decide)
    (by rw [back _ (Or.inr (Or.inr (Or.inl rfl))), hS]) (by omega) (by omega) (by omega)
  have z5 : (semXIR I (.store wS wI) s4).M.size = s.M.size := (size_sem ..).trans z4
  generalize semXIR I (.store wS wI) s4 = s5 at st1 st2 st3 z5 ⊢
  have hz5 : 256 ≤ s5.M.size := st3.1
  have h1 : rd s5.M cOne = toWord 1 := st3.2 0 (by decide)
  have b5 : ∀ i, (i = wQr ∨ i = wS ∨ i = wKr) → rd s5.M i = rd s.M i := fun i hi ↦ by
    rw [st2 i (by rcases hi with h | h | h <;> (subst h; simp only [wQr, wS, wKr]; omega)) (by rcases hi with h | h | h <;> (subst h; decide)),
      back i (Or.inr hi)]
  -- the pointers
  have fr : ∀ i, i ≠ wS → i ≠ wQr → i ≠ wKr →
      rd (semXIR I (.blk [.op .add wS wS cOne, .op .add wQr wQr cOne, .op .add wKr wKr cOne]) s5).M i = rd s5.M i :=
    fun i a b c ↦ by
      rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (Ne.symm c), rd_set_ne (Ne.symm b), rd_set_ne (Ne.symm a)]
  refine ⟨?_, ?_, ?_, ?_, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wQr]; omega),
      rd_set_ne (by decide), rd_set_ne (by decide), b5 _ (Or.inl rfl), hQr, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [wS]; omega),
      b5 _ (Or.inr (Or.inl rfl)), hS, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wKr]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide),
      b5 _ (Or.inr (Or.inr rfl)), hK, h1, add_toWord]
  · rw [size_sem, z5]; exact hz
  · rw [fr x (by simp only [wS, regs] at *; omega) (by simp only [wQr, regs] at *; omega)
      (by simp only [wKr, regs] at *; omega), st2 x (by omega) (by simp only [cTmp, regs] at *; omega),
      back x (Or.inl hx), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · unfold rdK
    rw [fr _ (by simp only [wS]; omega) (by simp only [wQr]; omega) (by simp only [wKr]; omega)]
    rcases Nat.lt_or_ge k' k with h | h
    · rw [st2 _ (by omega) (by simp only [cTmp]; omega), back _ (Or.inl (by omega))]
      exact hd k' h
    · obtain rfl : k' = k := by omega
      rw [st1]; exact a4

theorem phW2_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 34 ≤ s.M.size) :
    Inv (semXIR I phW2 s).M ∧ 2 ^ 34 ≤ (semXIR I phW2 s).M.size ∧
      (∀ x, regs ≤ x → ¬ (mW ≤ x ∧ x < mW + 1288) → rd (semXIR I phW2 s).M x = rd s.M x) ∧
      ∀ k < 1288, rdK (semXIR I phW2 s).M (mW + k) = (prW s.M k 1288)⁻¹ := by
  have hwf := phW2_wf
  rw [phW2, semXIR_seq]
  have hz' : 256 ≤ s.M.size := hM.1
  have i1 := inv_sem I hwf.1 hM
  set B : List Prim := [.const wQr (toWord mXK), .const wS (toWord mW), .const wKr (toWord 0),
    .const wN3 (toWord 1288)] with hB
  have hR : ∀ i, regs ≤ i → rd (semXIR I (.blk B) s).M i = rd s.M i := fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [wN3]; omega), rd_set_ne (by simp only [wKr]; omega),
      rd_set_ne (by simp only [wS]; omega), rd_set_ne (by simp only [wQr]; omega)]
  have q1 : QW2 s.M 0 (semXIR I (.blk B) s).M := by
    refine ⟨?_, ?_, ?_, ?_, fun x hx _ ↦ hR x hx, fun k' hk ↦ by omega⟩
    · rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide),
        rd_set_self (by simp only [wQr]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide),
        rd_set_self (by simp only [Array.size_setIfInBounds, wS]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wKr]; omega)]
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1 : rd (semXIR I (.blk B) s).M wN3 = toWord 1288 := by
    rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wN3]; omega)]
  generalize semXIR I (.blk B) s = s1 at i1 q1 n1 ⊢
  have hP : ∀ j M M', (∀ i, i ≠ wC3 → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QW2 s.M j M →
      QW2 s.M j M' := by
    intro j M M' h hs ⟨a, b, c, d, e, f⟩
    have hr : ∀ x, regs ≤ x → rd M' x = rd M x := fun x hx ↦
      h x (by simp only [wC3, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)
    refine ⟨?_, ?_, ?_, hs ▸ d, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [h _ (by decide) (by decide)]; exact c
    · rw [hr x hx]; exact e x hx hn
    · unfold rdK; rw [hr _ (le_trans (by decide) (Nat.le_add_right _ _))]; exact f k' hk'
  obtain ⟨q2, i2⟩ := loopK_invB I w2Out w2Out_wf (fun j M ↦ QW2 s.M j M) s1 i1 (c := wC3) (n := wN3) (K := 1288)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ w2Out_step I s.M hj s' hM' hQ)
  exact ⟨i2, q2.2.2.2.1, q2.2.2.2.2.1, q2.2.2.2.2.2⟩

/-- **Phase W**. -/
def phW : XIR := .seq phW1 phW2

theorem XA_eq (xs : ℕ → Fin (2 ^ 22)) (k : ℕ) : XA xs k = algebraMap BF64 E2 (point (xs k)) := rfl

theorem phW_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 34 ≤ s.M.size) :
    Inv (semXIR I phW s).M ∧ 2 ^ 34 ≤ (semXIR I phW s).M.size ∧
      (∀ x, regs ≤ x → ¬ (mXK ≤ x ∧ x < mXK + 4096) → rd (semXIR I phW s).M x = rd s.M x) ∧
      ∀ xs : ℕ → Fin (2 ^ 22), XsAt s.M xs → WOut (semXIR I phW s).M xs := by
  rw [phW, semXIR_seq]
  obtain ⟨i1, z1, f1, v1⟩ := phW1_sem I s hM hz
  obtain ⟨i2, z2, f2, v2⟩ := phW2_sem I _ i1 z1
  have e2 : mXK = 8500000000 := rfl
  have e4 : mW = 8500002048 := rfl
  refine ⟨i2, z2, fun x hx hn ↦ by rw [f2 x hx (by omega), f1 x hx (by omega)], fun xs hxs k hk ↦ ⟨?_, ?_⟩⟩
  · unfold rdK; rw [f2 _ (by simp only [regs]; omega) (by omega)]
    rw [show Lvm.X.wK (rd (semXIR I phW1 s).M (mXK + k)) = rdK (semXIR I phW1 s).M (mXK + k) from rfl, v1 k hk,
      hxs.1 k hk, XA_eq]
  · rw [v2 k hk, prW, map_inv₀, map_prod, wA, Finset.filter_ne']
    refine congrArg Inv.inv (prod_congr rfl fun k' hk' ↦ ?_)
    have hk'' : k' < 1288 := mem_range.1 (mem_of_mem_erase hk')
    rw [v1 k hk, v1 k' hk'', hxs.1 k hk, hxs.1 k' hk'', XA_eq, XA_eq, ← map_sub, CharTwo.sub_eq_add, map_add]

end Lvm6.Whir.PQ.BLD


end

end

section
-- Write

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
/-- **Item 3 (`wr`)**: from `Inv` and the extractor's size it keeps `Inv`, the output and every cell of
`[regs, ∞)` outside the windows `mX`, `mY`; from a word held at `wB6 1` and columns at `xsB` it writes the points
to `mX` and the lanes' `K` coordinates to `mY` (`In2PQ`'s layout). -/
def WriteOK (wr : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St), Inv s.M → 2 ^ 34 ≤ s.M.size →
    (Inv (semXIR I wr s).M ∧ (semXIR I wr s).o = s.o ∧
      ∀ x, regs ≤ x → ¬ (Lvm6.Whir.PQ.Int.layD.mX ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mX + 1288) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mY ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mY + 1288 * 64) →
        rd (semXIR I wr s).M x = rd s.M x) ∧
    ∀ (W : Wd E2 (2 ^ 22) (0 + 5)) (xs : ℕ → Fin (2 ^ 22)),
      HoldsW s.M (XGB.wB6 1) 22 (0 + 5) W → XsAt s.M xs →
      (∀ k < 1288, algebraMap BF64 E2 (rdK (semXIR I wr s).M (Lvm6.Whir.PQ.Int.layD.mX + k)) =
        Lvm6.Subfield32.Deployed.domE 22 (by norm_num) (xs k)) ∧
      ∀ k < 1288, ∀ u (i : Fin 2),
        rdK (semXIR I wr s).M (Lvm6.Whir.PQ.Int.layD.mY + 1288 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k) =
          basisE2.coord i (W u (xs k))

end Lvm6.Whir.PQ.BLD
end
-- ===== module Write =====
section

/-!
# CN-WR: item 3 of the level-2 builder, the program `wr` and `WriteOK wr`

`wr` runs over the `1288` columns `x_k` held at `xsB + k`:
* `mX + k := K(x_k)` (`copyPoint`, the domain point of `x_k`);
* `mY + 1288·j + k := M[wB6 1 + 64·x_k + j]` for `j < 64` (the word's cell `j` at position `x_k`, i.e.
  coordinate `j % 2` of lane `j / 2`, as `HoldsW` lays the word out).

Registers written: `4` (`cTmp`), `7`, `8` (`copyPoint`'s scratch) and `192 … 204`. Heap written: the
cells `mX + k` and `mY + 1288·j + k`, `k < 1288`, `j < 64`.

* **`wr_writeOK`**: `WriteOK wr` (BLDMap, verbatim).
* **`wr_checked`**: `Checked wr cWr zWr`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD
open Lvm6.Subfield32.Machine (copyPoint)

/-! ## Registers (`192 … 223` are `wr`'s) -/

/-- The column loop's counter. -/ def wK0 : ℕ := 192
/-- The column loop's count. -/ def wKn : ℕ := 193
/-- The pointer `xsB + k`. -/ def wPs : ℕ := 194
/-- The pointer `mX + k`. -/ def wPX : ℕ := 195
/-- The pointer `mY + k`. -/ def wPY : ℕ := 196
/-- The column `x_k`. -/ def wX : ℕ := 197
/-- The point `K(x_k)`. -/ def wPt : ℕ := 198
/-- The source pointer `wB6 1 + 64·x_k + j`. -/ def wB : ℕ := 199
/-- The target pointer `mY + 1288·j + k`. -/ def wQ : ℕ := 200
/-- The cell loop's counter. -/ def wJ : ℕ := 201
/-- The cell loop's count. -/ def wJn : ℕ := 202
/-- The cell value. -/ def wV : ℕ := 203
/-- A temporary. -/ def wT : ℕ := 204

/-! ## The program -/

/-- One cell: `M[q] := M[b]`, `b += 1`, `q += 1288`. -/
def innerB : XIR :=
  .seq (.load wV wB) (.seq (.store wQ wV)
    (.blk [.op .add wB wB cOne, .const wT (toWord 1288), .op .add wQ wQ wT]))

/-- One column `k`: the point to `mX + k`, the `64` cells to `mY + 1288·j + k`. -/
def outerB : XIR :=
  .seq (.load wX wPs) (.seq (copyPoint wPt wX) (.seq (.store wPX wPt)
    (.seq (.blk [.const wT (toWord 64), .op .mul wB wX wT, .const wT (toWord (XGB.wB6 1)),
        .op .add wB wB wT, .op .or wQ wPY wPY, .const wJn (toWord 64)])
      (.seq (.loopK wJ wJn (toWord 64) innerB)
        (.blk [.op .add wPs wPs cOne, .op .add wPX wPX cOne, .op .add wPY wPY cOne])))))

/-- **The program `wr`.** -/
def wr : XIR :=
  .seq (.blk [.const wPs (toWord xsB), .const wPX (toWord Lvm6.Whir.PQ.Int.layD.mX),
      .const wPY (toWord Lvm6.Whir.PQ.Int.layD.mY), .const wKn (toWord 1288)])
    (.loopK wK0 wKn (toWord 1288) outerB)

/-! ## The static facts -/

/-- **`Checked wr cWr zWr`**. -/
theorem wr_checked : Checked wr cWr zWr := by
  unfold Checked
  decide +kernel

theorem wf_wr : WF wr := (Lvm6.Subfield32.Static.wellFormed_iff wr).1 wr_checked.1

theorem wf_innerB : WF innerB := wf_wr.2.2.2.2.2.2.2.2.1.2.2.2

theorem wf_outerB : WF outerB := wf_wr.2.2.2.2


/-! ## Helpers -/

theorem wtn (w : Word) : toWord w.toNat = w := BitVec.eq_of_toNat_eq (toNat_toWord w.isLt)

theorem one_w {M : Mem} (hM : Inv M) : rd M cOne = toWord 1 := hM.2 0 (by decide)

/-- A `loopK` by an invariant on the memory that ignores the counter and `cTmp` (P13 `Build`). -/
theorem loopK_inv' (I : Array Word) {c n K : ℕ} (b : XIR) (hb : WF b) (P : ℕ → Mem → Prop)
    (s : St) (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (hP : ∀ j M M', (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → P j M →
      P j M')
    (h0 : P 0 s.M)
    (hstep : ∀ j (s' : St), j < K → Inv s'.M → P j s'.M → P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M := by
  have := loopK_run I b (fun j (s' : St) => Inv s'.M ∧ P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc, hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s' : St) hj ⟨h1, h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by omega),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2, this.1⟩

/-! ## One cell -/

theorem innerB_step (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size) {q : ℕ}
    (hQ : rd s.M wQ = toWord q) (hq : regs ≤ q) (hq2 : q < 2 ^ 34) :
    rd (semXIR I innerB s).M q = rd s.M (rd s.M wB).toNat ∧
    (∀ i, regs ≤ i → i ≠ q → rd (semXIR I innerB s).M i = rd s.M i) ∧
    rd (semXIR I innerB s).M wB = toWord ((rd s.M wB).toNat + 1) ∧
    rd (semXIR I innerB s).M wQ = toWord (q + 1288) := by
  have hr : regs = 256 := rfl
  rw [innerB, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := wV) (p := wB) (x := (rd s.M wB).toNat) (by decide)
    (by decide) (wtn _).symm (BitVec.isLt _)
  have z1 : (semXIR I (.load wV wB) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load wV wB) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨t1, t2, hM2⟩ := store_sem I s1 hM1 (p := wQ) (v := wV) (x := q) (by decide) (by decide)
    (by rw [l2 _ (by decide)]; exact hQ) hq (by omega) (by omega)
  have z2 : (semXIR I (.store wQ wV) s1).M.size = s1.M.size := size_sem ..
  generalize semXIR I (.store wQ wV) s1 = s2 at t1 t2 hM2 z2
  have hs2 : regs ≤ s2.M.size := hM2.1
  simp only [hr] at hs2
  have hB2 : rd s2.M wB = rd s.M wB := by
    rw [t2 _ (by simp only [wB, hr] at *; omega) (by decide), l2 _ (by decide)]
  have hQ2 : rd s2.M wQ = toWord q := by
    rw [t2 _ (by simp only [wQ, hr] at *; omega) (by decide), l2 _ (by decide), hQ]
  have h12 : rd s2.M cOne = toWord 1 := one_w hM2
  refine ⟨?_, fun i hi hiq => ?_, ?_, ?_⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, wB, wT, wQ, hr] at hq ⊢; omega), t1, l1]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, wB, wT, wQ, hr] at hi ⊢; omega),
      t2 i hiq (by simp only [cTmp, hr] at *; omega), l2 i (by simp only [wV, hr] at *; omega)]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hB2, h12, ← wtn (rd s.M wB), add_toWord, wtn]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hQ2, add_toWord]

/-! ## The cell loop -/

theorem inner_loop (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size) {Q0 : ℕ}
    (hQ : rd s.M wQ = toWord Q0) (hq : regs ≤ Q0) (hq2 : Q0 + 1288 * 64 ≤ 2 ^ 34)
    (hJn : rd s.M wJn = toWord 64) (B0 : ℕ) :
    Inv (semXIR I (.loopK wJ wJn (toWord 64) innerB) s).M ∧
    (∀ i, regs ≤ i → (∀ j < 64, i ≠ Q0 + 1288 * j) →
      rd (semXIR I (.loopK wJ wJn (toWord 64) innerB) s).M i = rd s.M i) ∧
    (rd s.M wB = toWord B0 → regs ≤ B0 → B0 + 64 ≤ Q0 →
      ∀ j < 64, rd (semXIR I (.loopK wJ wJn (toWord 64) innerB) s).M (Q0 + 1288 * j) =
        rd s.M (B0 + j)) := by
  have hr : regs = 256 := rfl
  let D : Prop := rd s.M wB = toWord B0 ∧ regs ≤ B0 ∧ B0 + 64 ≤ Q0
  let P : ℕ → Mem → Prop := fun j M => rd M wQ = toWord (Q0 + 1288 * j) ∧ 2 ^ 34 ≤ M.size ∧
    (∀ i, regs ≤ i → (∀ j' < j, i ≠ Q0 + 1288 * j') → rd M i = rd s.M i) ∧
    (D → rd M wB = toWord (B0 + j) ∧ ∀ j' < j, rd M (Q0 + 1288 * j') = rd s.M (B0 + j'))
  have hfin := loopK_inv' I innerB wf_innerB P s hM (c := wJ) (n := wJn) (K := 64) (by decide)
    (by decide) (by decide) hJn (by norm_num)
    (fun j M M' hag hs ⟨p1, p2, p3, p4⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide), p1], by rw [hs]; exact p2,
        fun i hi hj => by
          rw [hag _ (by simp only [wJ, hr] at *; omega) (by simp only [cTmp, hr] at *; omega),
            p3 i hi hj],
        fun hD => ⟨by rw [hag _ (by decide) (by decide), (p4 hD).1], fun j' hj' => by
          rw [hag _ (by simp only [wJ, hr] at *; omega) (by simp only [cTmp, hr] at *; omega),
            (p4 hD).2 j' hj']⟩⟩)
    ⟨by rw [hQ, Nat.mul_zero, Nat.add_zero], hsz, fun i _ _ => rfl,
      fun hD => ⟨by rw [hD.1, Nat.add_zero], fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩⟩
    (fun j s' hj hM' ⟨p1, p2, p3, p4⟩ => by
      obtain ⟨e1, e2, e3, e4⟩ := innerB_step I s' hM' p2 p1 (by omega) (by omega)
      refine ⟨by rw [e4]; ring_nf, by rw [size_sem]; exact p2, fun i hi hj' => ?_, fun hD => ?_⟩
      · rw [e2 i hi (hj' j (by omega)), p3 i hi (fun j'' h'' => hj' j'' (by omega))]
      · obtain ⟨d1, d2, d3⟩ := hD
        obtain ⟨w1, w2⟩ := p4 ⟨d1, d2, d3⟩
        have hb : (rd s'.M wB).toNat = B0 + j := by rw [w1, toNat_toWord (by omega)]
        refine ⟨by rw [e3, hb, Nat.add_assoc], fun j' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · rw [e2 _ (by omega) (by omega), w2 j' h]
        · subst h
          rw [e1, hb, p3 _ (by omega) (fun j'' _ => by omega)])
  obtain ⟨⟨-, -, f3, f4⟩, hInv⟩ := hfin
  exact ⟨hInv, fun i hi hj => f3 i hi (fun j' hj' => hj j' hj'),
    fun h1 h2 h3 j hj => (f4 ⟨h1, h2, h3⟩).2 j hj⟩

/-! ## One column -/

local notation "mXw" => Lvm6.Whir.PQ.Int.layD.mX
local notation "mYw" => Lvm6.Whir.PQ.Int.layD.mY

theorem not_writes_of {P : XIR} {r : ℕ} (h : Lvm6.Subfield32.Static.writesB P r = false) :
    ¬ Writes P r := fun hw => by
  rw [(Lvm6.Subfield32.Static.writesB_iff P r).2 hw] at h; exact Bool.noConfusion h

theorem wf_innerL : WF (.loopK wJ wJn (toWord 64) innerB) := wf_outerB.2.2.2.2.1

theorem outerB_step (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size) {k : ℕ}
    (hk : k < 1288) (hPs : rd s.M wPs = toWord (xsB + k)) (hPX : rd s.M wPX = toWord (mXw + k))
    (hPY : rd s.M wPY = toWord (mYw + k)) :
    rd (semXIR I outerB s).M wPs = toWord (xsB + (k + 1)) ∧
    rd (semXIR I outerB s).M wPX = toWord (mXw + (k + 1)) ∧
    rd (semXIR I outerB s).M wPY = toWord (mYw + (k + 1)) ∧
    (∀ i, regs ≤ i → i ≠ mXw + k → (∀ j < 64, i ≠ mYw + k + 1288 * j) →
      rd (semXIR I outerB s).M i = rd s.M i) ∧
    rd (semXIR I outerB s).M (mXw + k) =
      toWord (Lvm6.Subfield32.encode (rd s.M (xsB + k)).toNat) ∧
    ((rd s.M (xsB + k)).toNat < 2 ^ 22 → ∀ j < 64,
      rd (semXIR I outerB s).M (mYw + k + 1288 * j) =
        rd s.M (XGB.wB6 1 + 64 * (rd s.M (xsB + k)).toNat + j)) := by
  have hr : regs = 256 := rfl
  have hmX : mXw = 2000000000 := rfl
  have hmY : mYw = 3000000000 := rfl
  have hxs : xsB = 8400000000 := rfl
  have hw : XGB.wB6 1 = 2080374784 := rfl
  set xv := (rd s.M (xsB + k)).toNat with hxv
  -- the load
  rw [outerB, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := wX) (p := wPs) (x := xsB + k) (by decide)
    (by decide) hPs (by omega)
  have z1 : (semXIR I (.load wX wPs) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load wX wPs) s = s1 at l1 l2 hM1 z1
  -- the point
  rw [semXIR_seq]
  have c1 := Lvm6.Subfield32.Machine.copyPoint_eq wPt wX (by decide) (by decide) I s1 hM1
  have c2 := fun q hq hqd =>
    Lvm6.Subfield32.Machine.copyPoint_frame wPt wX q (by decide) (by decide) hq hqd I s1 hM1
  have hM2 := inv_sem I (Lvm6.Subfield32.Machine.copyPoint_wf wPt wX (by decide)) hM1
  have z2 : (semXIR I (copyPoint wPt wX) s1).M.size = s1.M.size := size_sem ..
  rw [l1] at c1
  generalize semXIR I (copyPoint wPt wX) s1 = s2 at c1 c2 hM2 z2
  -- its store
  rw [semXIR_seq]
  obtain ⟨t1, t2, hM3⟩ := store_sem I s2 hM2 (p := wPX) (v := wPt) (x := mXw + k) (by decide)
    (by decide) (by rw [c2 _ (by decide) (by decide), l2 _ (by decide), hPX]) (by omega) (by omega)
    (by omega)
  have z3 : (semXIR I (.store wPX wPt) s2).M.size = s2.M.size := size_sem ..
  generalize semXIR I (.store wPX wPt) s2 = s3 at t1 t2 hM3 z3
  have rg : ∀ r, r < regs → r ≠ wPt → 9 ≤ r → r ≠ wX → rd s3.M r = rd s.M r := fun r h1 h2 h3 h4 => by
    rw [t2 _ (by omega) (by simp only [cTmp]; omega), c2 _ (Or.inr h3) h2, l2 _ h4]
  have hp : ∀ i, regs ≤ i → i ≠ mXw + k → rd s3.M i = rd s.M i := fun i h1 h2 => by
    rw [t2 _ h2 (by simp only [cTmp]; omega), c2 _ (Or.inr (by omega)) (by simp only [wPt]; omega),
      l2 _ (by simp only [wX]; omega)]
  have hX3 : rd s3.M wX = toWord xv := by
    rw [t2 _ (by simp only [wX, hmX]; omega) (by decide), c2 _ (by decide) (by decide), l1, wtn]
  have hPY3 : rd s3.M wPY = toWord (mYw + k) := by rw [rg _ (by decide) (by decide) (by decide) (by decide), hPY]
  have hPs3 : rd s3.M wPs = toWord (xsB + k) := by rw [rg _ (by decide) (by decide) (by decide) (by decide), hPs]
  have hPX3 : rd s3.M wPX = toWord (mXw + k) := by rw [rg _ (by decide) (by decide) (by decide) (by decide), hPX]
  have hmX3 : rd s3.M (mXw + k) = toWord (Lvm6.Subfield32.encode xv) := by rw [t1, c1]
  clear t1 t2 c1 c2 l1 l2 hM1 hM2
  -- the pointers
  rw [semXIR_seq]
  set B6 : List Prim := [.const wT (toWord 64), .op .mul wB wX wT, .const wT (toWord (XGB.wB6 1)),
    .op .add wB wB wT, .op .or wQ wPY wPY, .const wJn (toWord 64)] with hB6
  have hs3 := hM3.1
  simp only [hr] at hs3
  have b1 : rd (semXIR I (.blk B6) s3).M wB = toWord (xv * 64 + XGB.wB6 1) := by
    simp only [hB6, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ, wJn]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hX3, mul_toWord, add_toWord]
  have b2 : rd (semXIR I (.blk B6) s3).M wQ = toWord (mYw + k) := by
    simp only [hB6, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ, wJn]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPY3]; exact BitVec.or_self
  have b3 : rd (semXIR I (.blk B6) s3).M wJn = toWord 64 := by
    simp only [hB6, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ, wJn]; omega)) only
      [rd_set_self, rd_set_ne]
  have b4 : ∀ r, (∀ p ∈ B6, p.dst ≠ r) → rd (semXIR I (.blk B6) s3).M r = rd s3.M r :=
    fun r h => rd_blk_of_not_dst I _ s3 h
  have hM4 := inv_sem I (P := .blk B6) wf_outerB.2.2.2.1 hM3
  have z4 : (semXIR I (.blk B6) s3).M.size = s3.M.size := size_sem ..
  have hp4 : ∀ i, regs ≤ i → i ≠ mXw + k → rd (semXIR I (.blk B6) s3).M i = rd s.M i :=
    fun i h1 h2 => by
      rw [b4 i (by simp [hB6, Prim.dst, wT, wB, wQ, wJn, hr] at h1 ⊢; omega), hp i h1 h2]
  have hPs4 : rd (semXIR I (.blk B6) s3).M wPs = toWord (xsB + k) := by
    rw [b4 _ (by simp +decide [hB6, Prim.dst, wT, wB, wQ, wJn, wPs]), hPs3]
  have hPX4 : rd (semXIR I (.blk B6) s3).M wPX = toWord (mXw + k) := by
    rw [b4 _ (by simp +decide [hB6, Prim.dst, wT, wB, wQ, wJn, wPX]), hPX3]
  have hPY4 : rd (semXIR I (.blk B6) s3).M wPY = toWord (mYw + k) := by
    rw [b4 _ (by simp +decide [hB6, Prim.dst, wT, wB, wQ, wJn, wPY]), hPY3]
  have hmX4 : rd (semXIR I (.blk B6) s3).M (mXw + k) = toWord (Lvm6.Subfield32.encode xv) := by
    rw [b4 _ (by simp [hB6, Prim.dst, wT, wB, wQ, wJn, hmX]; omega), hmX3]
  generalize semXIR I (.blk B6) s3 = s4 at b1 b2 b3 hM4 z4 hp4 hPs4 hPX4 hPY4 hmX4
  clear b4
  -- the cells
  rw [semXIR_seq]
  obtain ⟨i1, i2, i3⟩ := inner_loop I s4 hM4 (by omega) b2 (by omega) (by omega) b3
    (xv * 64 + XGB.wB6 1)
  have i4 := fun r hr hnw => frame I (.loopK wJ wJn (toWord 64) innerB) s4 wf_innerL hM4 r hr hnw
  have hPs5 := (i4 wPs (by decide) (not_writes_of (by decide))).trans hPs4
  have hPX5 := (i4 wPX (by decide) (not_writes_of (by decide))).trans hPX4
  have hPY5 := (i4 wPY (by decide) (not_writes_of (by decide))).trans hPY4
  generalize semXIR I (.loopK wJ wJn (toWord 64) innerB) s4 = s5 at i1 i2 i3 i4 hPs5 hPX5 hPY5
  -- the increments
  have hs5 := i1.1
  simp only [hr] at hs5
  have h15 : rd s5.M cOne = toWord 1 := one_w i1
  have e5 : ∀ i, regs ≤ i →
      rd (semXIR I (.blk [.op .add wPs wPs cOne, .op .add wPX wPX cOne, .op .add wPY wPY cOne]) s5).M i
        = rd s5.M i := fun i hi =>
    rd_blk_of_not_dst I _ s5 (by simp [Prim.dst, wPs, wPX, wPY, hr] at hi ⊢; omega)
  refine ⟨?_, ?_, ?_, fun i hi h1 h2 => ?_, ?_, fun hx j hj => ?_⟩
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPs5, h15, add_toWord, Nat.add_assoc]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPX5, h15, add_toWord, Nat.add_assoc]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPY5, h15, add_toWord, Nat.add_assoc]
  · rw [e5 i hi, i2 i hi (fun j hj => by have := h2 j hj; omega), hp4 i hi h1]
  · rw [e5 _ (by omega), i2 _ (by omega) (fun j hj => by omega), hmX4]
  · rw [e5 _ (by omega), show mYw + k + 1288 * j = (mYw + k) + 1288 * j by ring,
      i3 b1 (by omega) (by omega) j hj, hp4 _ (by omega) (by omega)]
    congr 1; ring

/-! ## The column loop -/

theorem wr_sem (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size) :
    Inv (semXIR I wr s).M ∧
    (∀ i, regs ≤ i → ¬ (mXw ≤ i ∧ i < mXw + 1288) → ¬ (mYw ≤ i ∧ i < mYw + 1288 * 64) →
      rd (semXIR I wr s).M i = rd s.M i) ∧
    (∀ k < 1288, rd (semXIR I wr s).M (mXw + k) =
      toWord (Lvm6.Subfield32.encode (rd s.M (xsB + k)).toNat)) ∧
    ((∀ k < 1288, (rd s.M (xsB + k)).toNat < 2 ^ 22) → ∀ k < 1288, ∀ j < 64,
      rd (semXIR I wr s).M (mYw + k + 1288 * j) =
        rd s.M (XGB.wB6 1 + 64 * (rd s.M (xsB + k)).toNat + j)) := by
  have hr : regs = 256 := rfl
  have hmX : mXw = 2000000000 := rfl
  have hmY : mYw = 3000000000 := rfl
  have hxs : xsB = 8400000000 := rfl
  have hw : XGB.wB6 1 = 2080374784 := rfl
  have hs := hM.1
  simp only [hr] at hs
  rw [wr, semXIR_seq]
  set B4 : List Prim := [.const wPs (toWord xsB), .const wPX (toWord mXw), .const wPY (toWord mYw),
    .const wKn (toWord 1288)] with hB4
  have hM0 := inv_sem I (P := .blk B4) wf_wr.1 hM
  have v0 : rd (semXIR I (.blk B4) s).M wPs = toWord xsB ∧ rd (semXIR I (.blk B4) s).M wPX = toWord mXw ∧
      rd (semXIR I (.blk B4) s).M wPY = toWord mYw ∧ rd (semXIR I (.blk B4) s).M wKn = toWord 1288 := by
    simp only [hB4, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY, wKn]; omega)) only
      [rd_set_self, rd_set_ne]
  have k0 : ∀ i, regs ≤ i → rd (semXIR I (.blk B4) s).M i = rd s.M i := fun i hi =>
    rd_blk_of_not_dst I _ s (by simp [hB4, Prim.dst, wPs, wPX, wPY, wKn, hr] at hi ⊢; omega)
  have z0 : (semXIR I (.blk B4) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.blk B4) s = s0 at hM0 v0 k0 z0
  let xv : ℕ → ℕ := fun k => (rd s.M (xsB + k)).toNat
  let Hx : Prop := ∀ k < 1288, xv k < 2 ^ 22
  let P : ℕ → Mem → Prop := fun k M => rd M wPs = toWord (xsB + k) ∧
    rd M wPX = toWord (mXw + k) ∧ rd M wPY = toWord (mYw + k) ∧ 2 ^ 34 ≤ M.size ∧
    (∀ i, regs ≤ i → ¬ (mXw ≤ i ∧ i < mXw + k) → (∀ k' < k, ∀ j < 64, i ≠ mYw + k' + 1288 * j) →
      rd M i = rd s.M i) ∧
    (∀ k' < k, rd M (mXw + k') = toWord (Lvm6.Subfield32.encode (xv k'))) ∧
    (Hx → ∀ k' < k, ∀ j < 64, rd M (mYw + k' + 1288 * j) = rd s.M (XGB.wB6 1 + 64 * xv k' + j))
  have hfin := loopK_inv' I outerB wf_outerB P s0 hM0 (c := wK0) (n := wKn) (K := 1288) (by decide)
    (by decide) (by decide) v0.2.2.2 (by norm_num)
    (fun j M M' hag hsz' ⟨p1, p2, p3, p4, p5, p6, p7⟩ => by
      have hh : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
        hag i (by simp only [wK0, hr] at *; omega) (by simp only [cTmp, hr] at *; omega)
      refine ⟨by rw [hag _ (by decide) (by decide), p1], by rw [hag _ (by decide) (by decide), p2],
        by rw [hag _ (by decide) (by decide), p3], by rw [hsz']; exact p4,
        fun i hi h1 h2 => by rw [hh i hi, p5 i hi h1 h2],
        fun k' hk' => by rw [hh _ (by omega), p6 k' hk'],
        fun hx k' hk' j hj => by rw [hh _ (by omega), p7 hx k' hk' j hj]⟩)
    ⟨by rw [v0.1, Nat.add_zero], by rw [v0.2.1, Nat.add_zero], by rw [v0.2.2.1, Nat.add_zero],
      by omega, fun i hi _ _ => k0 i hi, fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun _ k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    (fun k s' hk hM' ⟨p1, p2, p3, p4, p5, p6, p7⟩ => by
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := outerB_step I s' hM' p4 hk p1 p2 p3
      have hxk : rd s'.M (xsB + k) = rd s.M (xsB + k) :=
        p5 _ (by omega) (by omega) (fun k' _ j _ => by omega)
      refine ⟨e1, e2, e3, by rw [size_sem]; exact p4, fun i hi h1 h2 => ?_, fun k' hk' => ?_,
        fun hx k' hk' j hj => ?_⟩
      · rw [e4 i hi (by omega) (fun j hj => h2 k (by omega) j hj),
          p5 i hi (by omega) (fun k' hk' j hj => h2 k' (by omega) j hj)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · rw [e4 _ (by omega) (by omega) (fun j _ => by omega), p6 k' h]
        · subst h; rw [e5, hxk]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · rw [e4 _ (by omega) (by omega) (fun j' _ => by omega), p7 hx k' h j hj]
        · subst h
          have hx' : xv k' < 2 ^ 22 := hx k' hk
          have hxe : xv k' = (rd s.M (xsB + k')).toNat := rfl
          rw [e6 (by rw [hxk]; exact hx') j hj, hxk]
          exact p5 _ (by omega) (by omega) (fun k'' _ j' _ => by omega))
  obtain ⟨⟨-, -, -, -, f5, f6, f7⟩, hInv⟩ := hfin
  exact ⟨hInv, fun i hi h1 h2 => f5 i hi (by omega) (fun k' hk' j hj => by omega), f6,
    fun hx k hk j hj => f7 hx k hk j hj⟩

/-! ## `WriteOK wr` -/

/-- **Item 3: `WriteOK wr`.** -/
theorem wr_writeOK : WriteOK wr := by
  intro I s hM hsz
  obtain ⟨h1, h2, h3, h4⟩ := wr_sem I s hM hsz
  refine ⟨⟨h1, Lvm6.FD.sem_oF I wr s wr_checked.2.2.1, h2⟩, fun W xs hW hX => ⟨fun k hk => ?_,
    fun k hk u i => ?_⟩⟩
  · rw [rdK, h3 k hk, hX.1 k hk]
    rfl
  · have hxk : ∀ k < 1288, (rd s.M (xsB + k)).toNat < 2 ^ 22 := fun k hk => by
      rw [hX.1 k hk]; exact (xs k).isLt
    have hu := LeanVM.Protocol.Whir.bitsToNat_lt u
    have hi := i.isLt
    norm_num at hu
    have e := hW (xs k) u
    rw [show Lvm6.Whir.PQ.Int.layD.mY + 1288 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k =
      Lvm6.Whir.PQ.Int.layD.mY + k + 1288 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) by ring,
      rdK, h4 hxk k hk _ (by omega), hX.1 k hk]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Lvm6.X.coord0_E2, ← e]
      simp only [Lvm6.X.rdE2, rdK]
      congr 2
      norm_num
      ring
    · rw [Lvm6.X.coord1_E2, ← e]
      simp only [Lvm6.X.rdE2, rdK]
      congr 2
      norm_num
      ring

end Lvm6.Whir.PQ.BLD


end

end

section
-- Decode

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.TermP1
open LeanVM.Protocol.Compile (Ev)

/-! ## (b) The level-2 log -/

/-- **The value of event `k`** of a log: `e2OfE x` for a read `x` or a sample `x`, `0` otherwise (the value
CN-REP's `EvCell` puts at `bL2 + 2k`). -/
def l2Val (l : List Ev) (k : ℕ) : E2 :=
  match l[k]? with
  | some (.read x) => e2OfE x
  | some (.sample x) => e2OfE x
  | _ => 0
/-- **The event indices of the level-2 run** (FORMAT §1 `[E(2) G(2)]x17 E(35) G(5) E(15) G(4) D(167) K(273)`; a
group is its nonce read, then its draws): round `r < 17` reads `c0, c2` at `4r, 4r+1`, its nonce at `4r+2`, its
challenge `r_{r+1}` at `4r+3`; `h_c` at `68 + c`; `ζ`'s nonce at `103`, `ζ` at `104`; `V_u` at `105 + u` (`u < 15`);
`γ`'s nonce at `120`, `γ_k` at `121 + k` (`k < 168`); the response word `k` at `289 + k` (`k < 273`). -/
noncomputable def decBo (e : ℕ → E2) : OutD :=
  let rs := List.ofFn fun r : Fin 11 ↦ e (4 * r + 3)
  let h := List.ofFn fun c : Fin 35 ↦ e (44 + c)
  let V := List.ofFn fun u : Fin 15 ↦ e (81 + u)
  ⟨rs, h, e 80, V ++ [TermP1.implied rs h V (e 80)]⟩

/-- The `168` projection draws. -/
def decGam (e : ℕ → E2) : List E2 := List.ofFn fun k : Fin 168 ↦ e (97 + k)

/-- The `273` response words. -/
def decRv (e : ℕ → E2) : List E2 := List.ofFn fun k : Fin 273 ↦ e (265 + k)

/-- **(b) The level-2 run is read off its log**: for every run of `V2 b`, the first `538` events are reads or
samples, and the inner output, the projection draws and the response are `decBo`, `decGam`, `decRv` of the
events' values; the inner output is admissible (`TermP1.innerD` refuses `ζ.im = 0`). -/
def DecodeL2 (b : Module.Basis (Fin 4) B32 E2) : Prop :=
  ∀ (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (σ : E2) (s : Fin (303 + 1) → E2) (v : List E2) (l : List Ev)
    (bo : OutD) (γv rv : List E2), RunFinPQ (V2 b) w σ s v l bo γv rv →
    (∀ k < 538, (∃ x, l[k]? = some (.read x)) ∨ (∃ x, l[k]? = some (.sample x))) ∧
    bo = decBo (l2Val l) ∧ admD bo ∧ γv = decGam (l2Val l) ∧ rv = decRv (l2Val l)

def LogRS (l2 : List Ev) : Prop :=
  ∀ k < 538, (∃ x, l2[k]? = some (.read x)) ∨ (∃ x, l2[k]? = some (.sample x))


end Lvm6.Whir.PQ.BLD
end
-- ===== module ProofsBLDb =====
section

/-!
# CN-BLDb: the level-2 run is read off its log (`decodeL2`)

Proves `DecodeL2 b` (BLDSpec (b)): under `RunFinPQ (V2 b)`, the first `306` events of the log are reads or
samples, and the inner output, `γ` and the response are `decBo`, `decGam`, `decRv` of `l2Val l`.

Each piece of the run (`readFs`, a threshold group, a round, the 12 rounds, `TermP1.innerD`) is taken apart into its
events: their number, that each is a read or a sample, and the returned values as `l2Val` of the piece's log.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Protocol.Compile

/-- A read or a sample. -/
def RS (e : Ev) : Prop := (∃ x, e = .read x) ∨ (∃ x, e = .sample x)

/-- Every event of `l` is a read or a sample. -/
def AllRS (l : List Ev) : Prop := ∀ e ∈ l, RS e

theorem allRS_append {A B : List Ev} (hA : AllRS A) (hB : AllRS B) : AllRS (A ++ B) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  exacts [hA e h, hB e h]

theorem allRS_nil : AllRS [] := fun _ h ↦ absurd h List.not_mem_nil

/-! ## `l2Val` on appended logs -/

theorem l2Val_app_l {A B : List Ev} {k : ℕ} (h : k < A.length) : l2Val (A ++ B) k = l2Val A k := by
  unfold l2Val; rw [List.getElem?_append_left h]

theorem l2Val_app_r {A B : List Ev} {k j : ℕ} (h : A.length + j = k) : l2Val (A ++ B) k = l2Val B j := by
  subst h; unfold l2Val; rw [List.getElem?_append_right (by omega)]; simp

theorem l2Val_cons {e : Ev} {A : List Ev} {k : ℕ} : l2Val (e :: A) (k + 1) = l2Val A k := by
  simp [l2Val]

theorem l2Val_read0 {x : E} {A : List Ev} : l2Val (.read x :: A) 0 = e2OfE x := by simp [l2Val]

theorem l2Val_sample0 {x : E} {A : List Ev} : l2Val (.sample x :: A) 0 = e2OfE x := by simp [l2Val]

theorem ofFn_l2Val_samples (cs : List E) :
    List.ofFn (fun i : Fin cs.length ↦ l2Val (cs.map Ev.sample) i) = cs.map e2OfE := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [l2Val]

/-! ## The pieces of a run -/

variable {α β : Type}

theorem abr {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev} {b : β}
    (h : (p >>= f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) :=
  after_bind_ret h

theorem pure_run {a b : α} {l : List Ev} (h : (pure a : VerifierProgram α).after l = some (.ret b)) :
    l = [] ∧ b = a := by
  obtain ⟨rfl, h⟩ := after_ret_eq h
  cases h
  exact ⟨rfl, rfl⟩

theorem after_fail {l : List Ev} {a : α} : (VerifierProgram.fail : VerifierProgram α).after l ≠ some (.ret a) := by
  cases l with
  | nil => simp [VerifierProgram.after]
  | cons e es => cases e <;> simp [VerifierProgram.after]

theorem require_run {c : Prop} [Decidable c] {l : List Ev} {u : Unit}
    (h : (VerifierProgram.require c).after l = some (.ret u)) : l = [] ∧ c := by
  unfold VerifierProgram.require at h
  split_ifs at h with hc
  · exact ⟨(after_ret_eq h).1, hc⟩
  · exact (after_fail h).elim

theorem readScalar_run {l : List Ev} {x : E} (h : VerifierProgram.readScalar.after l = some (.ret x)) :
    l = [.read x] := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.readScalar, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readScalar, VerifierProgram.after] at h
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    cases h2
    rfl

theorem rd_chalE2T (x : E) : chalE2T.toChalIface.rd x = e2OfE x := rfl

theorem readF_run {l : List Ev} {y : E2} (h : (readF chalE2T.toChalIface).after l = some (.ret y)) :
    ∃ x, l = [.read x] ∧ y = e2OfE x := by
  obtain ⟨x, l₁, l₂, rfl, h1, h2⟩ := abr h
  obtain ⟨rfl, rfl⟩ := pure_run h2
  exact ⟨x, by rw [readScalar_run h1]; rfl, rd_chalE2T x⟩

theorem readFs_run : ∀ (k : ℕ) {l : List Ev} {xs : List E2},
    (readFs chalE2T.toChalIface k).after l = some (.ret xs) →
    l.length = k ∧ AllRS l ∧ xs = List.ofFn (fun i : Fin k ↦ l2Val l i)
  | 0, l, xs, h => by
    obtain ⟨rfl, rfl⟩ := pure_run h
    exact ⟨rfl, allRS_nil, rfl⟩
  | k + 1, l, xs, h => by
    obtain ⟨y, l₁, l₂, rfl, h1, h2⟩ := abr h
    obtain ⟨x, rfl, rfl⟩ := readF_run h1
    obtain ⟨ys, l₃, l₄, rfl, h3, h4⟩ := abr h2
    obtain ⟨rfl, rfl⟩ := pure_run h4
    obtain ⟨hl, hr, rfl⟩ := readFs_run k h3
    refine ⟨by simp [hl], ?_, ?_⟩
    · simp only [List.append_nil]
      exact allRS_append (fun e he ↦ by simp at he; exact Or.inl ⟨x, he⟩) hr
    · simp only [List.append_nil, List.singleton_append, List.ofFn_succ, Fin.val_zero, l2Val_read0,
        Fin.val_succ, l2Val_cons]

theorem drawN_run' {γ : Type} {f : List E → VerifierProgram γ} {c : γ} :
    ∀ (n : ℕ) (l : List Ev), (Lvm6.drawN n f).after l = some (.ret c) →
      ∃ cs l', cs.length = n ∧ l = cs.map Ev.sample ++ l' ∧ (f cs).after l' = some (.ret c)
  | 0, l, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, l, h => by
    rcases l with _ | ⟨e, es⟩
    · simp [Lvm6.drawN, VerifierProgram.after] at h
    · cases e <;> simp [Lvm6.drawN, VerifierProgram.after] at h
      rename_i c₀
      obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run' (f := fun cs ↦ f (c₀ :: cs)) n es h
      exact ⟨c₀ :: cs, l', by simp [hlen], rfl, hf⟩

/-- **A run of a group** (`grp6P`): the nonce, the ground draw, `k` draws. -/
theorem grp6P_run (pw : E → Prop) [DecidablePred pw] {k : ℕ} {l : List Ev} {ys : List E2}
    (h : (Lvm6.grp6P pw k).after l = some (.ret ys)) :
    ∃ (x c : E) (cs : List E), l = Ev.read x :: Ev.sample c :: cs.map Ev.sample ∧ cs.length = k ∧
      ys = e2OfE c :: cs.map e2OfE := by
  rcases l with _ | ⟨e, es⟩
  · simp [Lvm6.grp6P, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [Lvm6.grp6P, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    rcases es with _ | ⟨e, es⟩
    · simp [Lvm6.draws6P, VerifierProgram.after] at h
    · cases e <;> simp [Lvm6.draws6P, VerifierProgram.after] at h
      rename_i c
      split at h
      · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run' k es h
        obtain ⟨rfl, hr⟩ := after_ret_eq hf
        exact ⟨x, c, cs, by simp, hlen,
          (by simpa using hr.symm : e2OfE c :: cs.map e2OfE = ys).symm⟩
      · cases es <;> simp [VerifierProgram.after] at h

/-- **A threshold group of `chalE2T`**: `k + 2` reads or samples; its values are events `1..k+1`. -/
theorem grpT_run (T k : ℕ) {l : List Ev} {ys : List E2} (h : (chalE2T.grpT T k).after l = some (.ret ys)) :
    l.length = k + 2 ∧ AllRS l ∧ ys = List.ofFn (fun i : Fin (k + 1) ↦ l2Val l (i + 1)) := by
  obtain ⟨x, c, cs, rfl, rfl, rfl⟩ := grp6P_run (Lvm6.powOKT T) (k := k) h
  refine ⟨by simp, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_map] at he
    rcases he with rfl | rfl | ⟨y, -, rfl⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨c, rfl⟩, Or.inr ⟨y, rfl⟩]
  · rw [List.ofFn_succ]
    simp only [Fin.val_zero, zero_add, l2Val_cons, l2Val_sample0, Fin.val_succ]
    congr 1
    exact (ofFn_l2Val_samples cs).symm

theorem roundD_run {st st' : E2 × List E2} {l : List Ev} (h : (roundD st).after l = some (.ret st')) :
    l.length = 4 ∧ AllRS l ∧ st'.2 = st.2 ++ [l2Val l 3] := by
  unfold roundD at h
  obtain ⟨m, l₁, l₂, rfl, h1, h2⟩ := abr h
  obtain ⟨rv, l₃, l₄, rfl, h3, h4⟩ := abr h2
  obtain ⟨rfl, rfl⟩ := pure_run h4
  obtain ⟨hl1, hr1, -⟩ := readFs_run 2 h1
  obtain ⟨hl3, hr3, rfl⟩ := grpT_run _ _ h3
  simp only [List.append_nil]
  refine ⟨by simp [hl1, hl3], allRS_append hr1 hr3, ?_⟩
  simp only [gv, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [l2Val_app_r (show l₁.length + 1 = 3 by omega)]

theorem roundsD_run : ∀ (k : ℕ) {st st' : E2 × List E2} {l : List Ev},
    (roundsD k st).after l = some (.ret st') →
    l.length = 4 * k ∧ AllRS l ∧ st'.2 = st.2 ++ List.ofFn (fun r : Fin k ↦ l2Val l (4 * r + 3))
  | 0, st, st', l, h => by
    obtain ⟨rfl, rfl⟩ := pure_run h
    exact ⟨rfl, allRS_nil, by simp⟩
  | k + 1, st, st', l, h => by
    simp only [roundsD] at h
    obtain ⟨st₁, l₁, l₂, rfl, h1, h2⟩ := abr h
    obtain ⟨hl1, hr1, e1⟩ := roundD_run h1
    obtain ⟨hl2, hr2, e2⟩ := roundsD_run k h2
    refine ⟨by simp [hl1, hl2]; ring, allRS_append hr1 hr2, ?_⟩
    rw [e2, e1, List.ofFn_succ, List.append_assoc, List.singleton_append]
    simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ]
    rw [l2Val_app_l (by omega)]
    congr 2
    congr 1; funext r
    exact (l2Val_app_r (by omega)).symm

/-- **A run of `TermP1.innerD`**: `120` reads or samples; the output is admissible and is `decBo` of the log's values,
whatever follows. -/
theorem TermP1.innerD_run {w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)} {σ : E2} {s : Fin (303 + 1) → E2}
    {v : List E2} {l : List Ev} {bo : OutD} (h : (TermP1.innerD w σ s v).after l = some (.ret bo)) :
    l.length = 96 ∧ AllRS l ∧ admD bo ∧ ∀ L : List Ev, bo = decBo (l2Val (l ++ L)) := by
  unfold TermP1.innerD at h
  obtain ⟨st, la, r1, rfl, ha, hA⟩ := abr h
  obtain ⟨hh, lb, r2, rfl, hb, hB⟩ := abr hA
  obtain ⟨_, lc, r3, rfl, hc, hC⟩ := abr hB
  obtain ⟨rfl, -⟩ := require_run hc
  obtain ⟨zv, ld, r4, rfl, hd, hD⟩ := abr hC
  obtain ⟨_, le, r5, rfl, he, hE⟩ := abr hD
  obtain ⟨rfl, hz⟩ := require_run he
  obtain ⟨V, lf, r6, rfl, hf, hF⟩ := abr hE
  obtain ⟨_, lg, r7, rfl, hg, hG⟩ := abr hF
  obtain ⟨rfl, -⟩ := require_run hg
  obtain ⟨rfl, rfl⟩ := pure_run hG
  obtain ⟨hla, hra, est⟩ := roundsD_run 11 ha
  obtain ⟨hlb, hrb, rfl⟩ := readFs_run 35 hb
  obtain ⟨hld, hrd, rfl⟩ := grpT_run _ _ hd
  obtain ⟨hlf, hrf, rfl⟩ := readFs_run 15 hf
  simp only [List.nil_append, List.append_nil]
  refine ⟨by simp [hla, hlb, hld, hlf], allRS_append hra (allRS_append hrb (allRS_append hrd hrf)),
    hz, fun L ↦ ?_⟩
  simp only [List.append_assoc]
  have e1 : (List.ofFn fun r : Fin 11 ↦ l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) (4 * r + 3)) = st.2 := by
    rw [est, List.nil_append]
    congr 1; funext r
    exact l2Val_app_l (by omega)
  have e2 : (List.ofFn fun c : Fin 35 ↦ l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) (44 + c)) =
      List.ofFn (fun i : Fin 35 ↦ l2Val lb i) := by
    congr 1; funext c
    rw [l2Val_app_r (show la.length + c = 44 + c by omega), l2Val_app_l (by omega)]
  have e3 : l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) 80 =
      gv (k := 1) (List.ofFn (fun i : Fin (0 + 1) ↦ l2Val ld (i + 1))) 0 := by
    rw [l2Val_app_r (show la.length + 36 = 80 by omega), l2Val_app_r (show lb.length + 1 = 36 by omega),
      l2Val_app_l (by omega)]
    simp [gv]
  have e4 : (List.ofFn fun u : Fin 15 ↦ l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) (81 + u)) =
      List.ofFn (fun i : Fin 15 ↦ l2Val lf i) := by
    congr 1; funext u
    rw [l2Val_app_r (show la.length + (37 + u) = 81 + u by omega),
      l2Val_app_r (show lb.length + (2 + u) = 37 + u by omega),
      l2Val_app_r (show ld.length + u = 2 + u by omega), l2Val_app_l (by omega)]
  simp only [decBo, e1, e2, e3, e4]

/-- **(b) CN-BLDb: the level-2 run is read off its log.** -/
theorem decodeL2 (b : Module.Basis (Fin 4) B32 E2) : DecodeL2 b := by
  intro w σ s v l bo γv rv ⟨l₁, l₃, l₄, l₅, hl, h1, h3, h4⟩
  subst hl
  change (TermP1.innerD w σ s v).after l₁ = some (.ret bo) at h1
  change (chalE2T.grpT (2 ^ 60) 167).after l₃ = some (.ret γv) at h3
  change (readFs chalE2T.toChalIface 273).after l₄ = some (.ret rv) at h4
  obtain ⟨hl1, hr1, hadm, hbo⟩ := TermP1.innerD_run h1
  obtain ⟨hl3, hr3, rfl⟩ := grpT_run _ _ h3
  obtain ⟨hl4, hr4, rfl⟩ := readFs_run 273 h4
  refine ⟨fun k hk ↦ ?_, hbo _, hadm, ?_, ?_⟩
  · have hP : AllRS (l₁ ++ (l₃ ++ l₄)) := allRS_append hr1 (allRS_append hr3 hr4)
    have hk' : k < (l₁ ++ (l₃ ++ l₄)).length := by simp [hl1, hl3, hl4]; omega
    have e : (l₁ ++ (l₃ ++ (l₄ ++ l₅)))[k]? = some (l₁ ++ (l₃ ++ l₄))[k] := by
      rw [show l₁ ++ (l₃ ++ (l₄ ++ l₅)) = (l₁ ++ (l₃ ++ l₄)) ++ l₅ by simp,
        List.getElem?_append_left hk', List.getElem?_eq_getElem hk']
    rw [e]
    rcases hP _ (List.getElem_mem hk') with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨x, by rw [hx]⟩
    · exact Or.inr ⟨x, by rw [hx]⟩
  · show _ = List.ofFn (n := 167 + 1) _
    congr 1; funext i
    rw [l2Val_app_r (show l₁.length + (1 + i) = 97 + i by omega),
      l2Val_app_l (by omega), add_comm]
  · show _ = List.ofFn (n := 273) _
    congr 1; funext i
    rw [l2Val_app_r (show l₁.length + (169 + i) = 265 + i by omega),
      l2Val_app_r (show l₃.length + i = 169 + i by omega), l2Val_app_l (by omega)]

end Lvm6.Whir.PQ.BLD


end


section
namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

/-- Cells of the level-1 sample `o.s` (`160` `E2` values, two words each). -/
def bS : ℕ := 33600000
/-- Cells of the level-1 answers `o.v` (`80` `E2` values). -/
def bV : ℕ := 33601000
/-- Cells of the level-2 run's first `nL2` events (one `E2` value, two words, per event). -/
def bL2 : ℕ := 33602000
def nL2 : ℕ := 538

/-- **An event's value in a cell**: a read `x` or a sample `c` holds `e2OfE x` (resp. `e2OfE c`) at `a, a + 1`;
other events constrain nothing. -/
def EvCell (M : Mem) (a : ℕ) : Ev → Prop
  | .read x => rdE2 M a = e2OfE x
  | .sample c => rdE2 M a = e2OfE c
  | _ => True


structure BldIn (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 5 303) (M : Mem)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (ss : Fin (303 + 1) → E2) (v : List E2)
    (l2 : List Ev) : Prop where
  word : HoldsW M (XGB.wB6 1) 22 (0 + 5) (V2.word (cs.take (V2.i + 1)))
  smp : ∀ k : Fin (303 + 1), rdE2 M (bS + 2 * (k : ℕ)) = ss k
  ans : ∀ k < 152, rdE2 M (bV + 2 * k) = v.getD k 0
  evs : ∀ k < nL2, ∀ e, l2[k]? = some e → EvCell M (bL2 + 2 * k) e
end Lvm6.Whir.PQ.Rep
end
end

section
-- MS

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module MS =====
section

/-!
# CN-MATSF phase S: the sample rows

For each sample `l < 152` (`ξ = coinD`'s `ξ_l`, `α = d_{2l+1}`, `v_l`): the table `α^ℓ` (`ℓ < 32`) at `tA`; for
each point `k < 1288` the coefficient `c_k = w_k · Π_{k' ≠ k} (ξ − X_k') · Σ_ℓ α^ℓ G(xs k, ℓ)` at `tC + 2k`; then
for `j < 743` the row value `Σ_k X_k^j c_k − ξ^j v_l` at the staging (the coefficients are multiplied by `X_k`
in place).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset

/-- The `α`-power table. -/ def tA : ℕ := 8500300000
/-- The coefficients `c_k`. -/ def tC : ℕ := 8500300128
/-- Level 2's word. -/ def wB2 : ℕ := 2080374784
/-- The points `X_k` (`mXK`). -/ def aX : ℕ := 8500000000
/-- The weights `w_k` (`mW`). -/ def aW : ℕ := 8500002048
/-- The columns `xs k` (`xsB`). -/ def aXs : ℕ := 8400000000
/-- The sample (`bS`). -/ def aS : ℕ := 33600000
/-- The answers (`bV`). -/ def aV : ℕ := 33601000
/-- The staging (`mStage`). -/ def aSt : ℕ := 8500004096

/-- `P := 1`; `tA[ℓ] := P`, `P := P·α` for `ℓ < 32`. -/
def sPow : Q := .seq (.cstE 28 1 0) (forQ 164 32 (.seq (adr 170 tA 2 164) (.seq (.stE 170 28) (.mulE 28 28 26))))

variable {inp : ℕ → Word}

theorem cst_one : (⟨wK 1, wK 0⟩ : E2) = 1 := rfl

theorem sPow_spec (st : QS) :
    (∀ ℓ < 32, (evalQ inp sPow st).e (tA + 2 * ℓ) = st.e 26 ^ ℓ) ∧
      ∀ a, a ≠ 28 → ¬ (tA ≤ a ∧ a < tA + 64) → (evalQ inp sPow st).e a = st.e a := by
  rw [sPow, ev_seq, ev_cstE]
  have := forQ_spec (inp := inp) (r := 164) (n := 32)
    (b := .seq (adr 170 tA 2 164) (.seq (.stE 170 28) (.mulE 28 28 26))) (by decide) (by decide) (by decide)
    (by decide)
    (fun j x ↦ x.e 28 = st.e 26 ^ j ∧ (∀ ℓ < j, x.e (tA + 2 * ℓ) = st.e 26 ^ ℓ) ∧
      ∀ a, a ≠ 28 → ¬ (tA ≤ a ∧ a < tA + 2 * j) → x.e a = st.e a)
    (fun _ _ _ _ h ↦ h) { st with e := Function.update st.e 28 ⟨wK 1, wK 0⟩ } ?_ ?_
  · obtain ⟨⟨-, h1, h2⟩, -⟩ := this
    exact ⟨h1, fun a h h' ↦ h2 a h (by omega)⟩
  · dsimp only
    exact ⟨by rw [Function.update_self, pow_zero]; exact cst_one, fun ℓ h ↦ absurd h (by omega),
      fun a h _ ↦ Function.update_of_ne h _ _⟩
  · rintro j hj x hx ⟨h1, h2, h3⟩
    unfold At
    rw [ev_seq, ev_seq]
    rw [adr_eval x (by decide) (by decide) (by decide) (by decide)]
    rw [stE_eval (a := 2 * j + tA) (by simp [hx, toWord_mul, toWord_add, tn (show 2 * j + tA < 2 ^ 64 by
      unfold tA; omega)]) (by unfold Zw tA; omega) (by unfold tA; omega)]
    have e26 : x.e 26 = st.e 26 := h3 26 (by decide) (by unfold tA; omega)
    rw [ev_mulE]
    dsimp only
    simp only [setIs_e]
    refine ⟨?_, fun ℓ hℓ ↦ ?_, fun a ha ha' ↦ ?_⟩
    · rw [Function.update_self, Function.update_of_ne (by unfold tA; omega), Function.update_of_ne
        (by unfold tA; omega), h1, e26, pow_succ]
    · rw [Function.update_of_ne (by unfold tA; omega)]
      by_cases e : ℓ = j
      · subst e; rw [show tA + 2 * ℓ = 2 * ℓ + tA by omega, Function.update_self, h1]
      · rw [Function.update_of_ne (by omega), h2 ℓ (by omega)]
    · rw [Function.update_of_ne ha, Function.update_of_ne (by omega), h3 a ha (by omega)]


/-- `out := Σ_{ℓ<32} tab[ℓ]·G(q, ℓ)`, `q` the column in index register `169`. -/
def sDot (tab : ℕ) : Q :=
  .seq (.cstE 34 0 0) (forQ 164 32 (.seq (adr2 170 wB2 64 169 2 164) (.seq (.ldE 36 170)
    (.seq (adr 167 tab 2 164) (.seq (.ldE 38 167) (.seq (.mulE 36 36 38) (.addE 34 34 36)))))))

/-- Lane `ℓ` of column `q` of level 2's word, as the machine reads it. -/
def Gw (inp : ℕ → Word) (q ℓ : ℕ) : E2 := inE inp (wB2 + 2 * (q * 32 + ℓ))

theorem cst_zero : (⟨wK 0, wK 0⟩ : E2) = 0 := rfl

theorem ev_stE (r d : ℕ) (st : QS) : evalQ inp (.stE r d) st = if Zw (st.i r).toNat ∧ (st.i r).toNat % 2 = 0 then
    { st with e := Function.update st.e (st.i r).toNat (st.e d) } else st := rfl

-- (tactic `qd` expanded in place at its uses)

theorem sDot_spec (st : QS) {tab q : ℕ} (htab : Zw tab ∧ Zw (tab + 63) ∧ tab % 2 = 0)
    (hq : st.i 169 = toWord q) (hq' : q < 2 ^ 22) :
    (evalQ inp (sDot tab) st).e 34 = ∑ ℓ ∈ range 32, Gw inp q ℓ * st.e (tab + 2 * ℓ) := by
  rw [sDot, ev_seq, ev_cstE]
  have hz := zw_lt htab.1
  have ht : ∀ ℓ < 32, Zw (tab + 2 * ℓ) := fun ℓ hℓ ↦ by unfold Zw at *; omega
  have := forQ_spec (inp := inp) (r := 164) (n := 32)
    (b := .seq (adr2 170 wB2 64 169 2 164) (.seq (.ldE 36 170)
      (.seq (adr 167 tab 2 164) (.seq (.ldE 38 167) (.seq (.mulE 36 36 38) (.addE 34 34 36))))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun j x ↦ x.e 34 = ∑ ℓ ∈ range j, Gw inp q ℓ * st.e (tab + 2 * ℓ) ∧ x.i 169 = toWord q ∧
      ∀ ℓ < 32, x.e (tab + 2 * ℓ) = st.e (tab + 2 * ℓ))
    (fun _ _ _ _ h ↦ ⟨h.1, by simp only [setIs_i]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact h.2.1, h.2.2⟩)
    { st with e := Function.update st.e 34 ⟨wK 0, wK 0⟩ } ?_ ?_
  · exact this.1.1
  · dsimp only
    refine ⟨by rw [Function.update_self, sum_range_zero]; exact cst_zero, hq, fun ℓ hℓ ↦ ?_⟩
    rw [Function.update_of_ne (by omega)]
  · rintro j hj x hx ⟨h1, h2, h3⟩
    have a1 : 64 * q + wB2 + 2 * j < 2 ^ 64 := by unfold wB2; omega
    have a2 : 2 * j + tab < 2 ^ 64 := by omega
    have hz2 : Zw (2 * j + tab) := by rw [show 2 * j + tab = tab + 2 * j by omega]; exact ht j hj
    refine sq (F_adr2 x h2 hx (d := 170) (base := wB2) (m1 := 64) (m2 := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldE y1 36 170 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    have hx2 : y2.i 164 = toWord j := by rw [i2, f1 164 (by decide) (by decide) (by decide)]; exact hx
    refine sq (F_adr y2 hx2 (d := 167) (base := tab) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y3 ⟨e3, i3, f3⟩ ↦ ?_
    refine sq (F_ldE y3 38 167 i3 a2) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
    refine sq (F_mulE y4 36 36 38) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_addE y5 34 34 36) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have fr : ∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → y6.e c = x.e c := fun c h1 h2 h3 ↦ by
      rw [f6 c h1, f5 c h2, f4 c h3, e3, f2 c h2, e1]
    have hg : Gd (64 * q + wB2 + 2 * j) := by unfold Gd wB2; omega
    have v2 : y2.e 36 = Gw inp q j := by
      rw [e2, ldv_inp hg (by unfold Zw wB2; omega) (by unfold Zw wB2; omega), Gw,
        show wB2 + 2 * (q * 32 + j) = 64 * q + wB2 + 2 * j by ring]
    have v4 : y4.e 38 = st.e (tab + 2 * j) := by
      rw [e4, ldv_zone hz2 (by omega), e3, f2 _ (by omega), e1, show 2 * j + tab = tab + 2 * j by omega, h3 j hj]
    refine ⟨?_, ?_, fun ℓ hℓ ↦ ?_⟩
    · rw [e6, f5 34 (by decide), e5, f4 34 (by decide), f4 36 (by decide), v4, e3, f2 34 (by decide), v2, e1, h1,
        sum_range_succ]
    · rw [i6, i5, i4, f3 169 (by decide) (by decide) (by decide), i2, f1 169 (by decide) (by decide) (by decide)]
      exact h2
    · have := ht ℓ hℓ
      have := zw_lt this
      rw [fr _ (by omega) (by omega) (by omega), h3 ℓ hℓ]


/-! ## The coin `ξ_l`, `α_l` -/

/-- `ξ_l` (`ω` when `d_{2l}` is in the base field). -/
def sXi : Q := .seq (adr 166 aS 4 160) (.seq (.ldE 24 166) (.seq (.imI 165 24) (.ite 165 (.setI 173 0) (.cstE 24 0 1))))

/-- `α_l`. -/
def sAl : Q := .seq (adr 166 (aS + 2) 4 160) (.ldE 26 166)

/-- The machine's `ξ_l`. -/
def xiM (inp : ℕ → Word) (l : ℕ) : E2 := if (inE inp (aS + 4 * l)).im ≠ 0 then inE inp (aS + 4 * l) else ⟨wK 0, wK 1⟩

theorem im_bits {x : E2} : x.im.toBitVec = 0 ↔ x.im = 0 := by
  constructor
  · intro h; rw [← wK_inj' x.im, h]; rfl
  · intro h; rw [h]; rfl

theorem sXi_spec (x : QS) {l : ℕ} (hl : l < 152) (hx : x.i 160 = toWord l) :
    At (fun y ↦ y.e 24 = xiM inp l ∧ (∀ c, c ≠ 24 → y.e c = x.e c) ∧
      ∀ r, r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sXi x) := by
  have a1 : 4 * l + aS < 2 ^ 64 := by unfold aS; omega
  unfold sXi
  refine sq (F_adr x hx (d := 166) (base := aS) (m := 4) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 24 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_imI y2 165 24) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  have v : y2.e 24 = inE inp (aS + 4 * l) := by
    rw [e2, ldv_inp (by unfold Gd aS; omega) (by unfold Zw aS; omega) (by unfold Zw aS; omega),
      show 4 * l + aS = aS + 4 * l by omega]
  refine F_ite (fun h ↦ sq1 (F_setI y3 173 0) fun y4 ⟨e4, i4, f4⟩ ↦ ?_)
    fun h ↦ sq1 (F_cstE y3 24 0 1) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  · rw [i3, ne_eq, im_bits, v] at h
    refine ⟨by rw [e4, e3, v, xiM, if_pos h], fun c hc ↦ ?_, fun r h1 h2 h3 h4 ↦ ?_⟩
    · rw [e4, e3, f2 c hc, e1]
    · rw [f4 r h3, f3 r h1, i2, f1 r h2 h3 h4]
  · rw [i3, im_bits, v] at h
    refine ⟨by rw [e4, xiM, if_neg (not_not.2 h)], fun c hc ↦ ?_, fun r h1 h2 h3 h4 ↦ ?_⟩
    · rw [f4 c hc, e3, f2 c hc, e1]
    · rw [i4, f3 r h1, i2, f1 r h2 h3 h4]

theorem sAl_spec (x : QS) {l : ℕ} (hl : l < 152) (hx : x.i 160 = toWord l) :
    At (fun y ↦ y.e 26 = inE inp (aS + 2 * (2 * l + 1)) ∧ (∀ c, c ≠ 26 → y.e c = x.e c) ∧
      ∀ r, r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sAl x) := by
  have a1 : 4 * l + (aS + 2) < 2 ^ 64 := by unfold aS; omega
  unfold sAl
  refine sq (F_adr x hx (d := 166) (base := aS + 2) (m := 4) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq1 (F_ldE y1 26 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine ⟨?_, fun c hc ↦ by rw [f2 c hc, e1], fun r h1 h2 h3 ↦ by rw [i2, f1 r h1 h2 h3]⟩
  rw [e2, ldv_inp (by unfold Gd aS; omega) (by unfold Zw aS; omega) (by unfold Zw aS; omega),
    show 4 * l + (aS + 2) = aS + 2 * (2 * l + 1) by ring]

/-! ## The product `Π_{k' ≠ k} (ξ − X_k')` -/

/-- `X_k` as the machine reads it. -/
def XK (inp : ℕ → Word) (k : ℕ) : E2 := ⟨wK (inp (aX + k)), 0⟩

/-- `c := c · Π_{k' ≠ k} (ξ + X_k')` (`k` in `161`, `ξ` in `24`, `c` in `30`). -/
def sPr : Q := forQ 162 1288 (.seq (adr 166 aX 1 162) (.seq (.ldK 32 166) (.seq (.addE 32 32 24)
  (.seq (.opI .xor 165 161 162) (.ite 165 (.mulE 30 30 32) (.setI 173 0))))))

theorem prod_step (f : ℕ → E2) (k j : ℕ) : ∏ k' ∈ (range (j + 1)).erase k, f k' =
    if j = k then ∏ k' ∈ (range j).erase k, f k' else f j * ∏ k' ∈ (range j).erase k, f k' := by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [erase_insert_eq_erase]
  · rename_i h
    rw [erase_insert_of_ne h, prod_insert (by simp)]

theorem xor_ne {k j : ℕ} (hk : k < 2 ^ 64) (hj : j < 2 ^ 64) : (XOp.xor.eval (toWord k) (toWord j) = 0) ↔ k = j :=
  xor_toWord_eq hk hj

theorem sPr_spec (x : QS) {k : ℕ} (hk : k < 1288) (hx : x.i 161 = toWord k) :
    (evalQ inp sPr x).e 30 = x.e 30 * ∏ k' ∈ (range 1288).erase k, (x.e 24 + XK inp k') ∧
      (∀ c, c ≠ 30 → c ≠ 32 → (evalQ inp sPr x).e c = x.e c) ∧
      ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → (evalQ inp sPr x).i r = x.i r := by
  unfold sPr
  have := forQ_spec (inp := inp) (r := 162) (n := 1288) (b := .seq (adr 166 aX 1 162) (.seq (.ldK 32 166)
    (.seq (.addE 32 32 24) (.seq (.opI .xor 165 161 162) (.ite 165 (.mulE 30 30 32) (.setI 173 0))))))
    (by decide) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = x.e 30 * ∏ k' ∈ (range j).erase k, (x.e 24 + XK inp k') ∧
      (∀ c, c ≠ 30 → c ≠ 32 → y.e c = x.e c) ∧
      ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by simp, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact this.1
  · rintro j hj y hy ⟨h1, h2, h3⟩
    have a1 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
    refine sq (F_adr y hy (d := 166) (base := aX) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldK y1 32 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    refine sq (F_addE y2 32 32 24) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    refine sq (F_opI y3 .xor 165 161 162 (by decide) (by decide)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    have v3 : y3.e 32 = x.e 24 + XK inp j := by
      rw [e3, f2 24 (by decide), e1, h2 24 (by decide) (by decide), e2,
        ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), XK, add_comm, show 1 * j + aX = aX + j by omega]
    have hf : y4.i 165 = XOp.xor.eval (toWord k) (toWord j) := by
      rw [i4, i3, i2, f1 161 (by decide) (by decide) (by decide), h3 161 (by decide) (by decide) (by decide)
        (by decide) (by decide), hx, f1 162 (by decide) (by decide) (by decide), hy]
    have fe : ∀ c, c ≠ 30 → c ≠ 32 → y4.e c = x.e c := fun c c1 c2 ↦ by
      rw [e4, f3 c c2, f2 c c2, e1, h2 c c1 c2]
    have fi : ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y4.i r = x.i r := fun r r1 r2 r3 r4 r5 ↦ by
      rw [f4 r r2, i3, i2, f1 r r3 r4 r5, h3 r r1 r2 r3 r4 r5]
    have y30 : y4.e 30 = y.e 30 := by rw [e4, f3 30 (by decide), f2 30 (by decide), e1]
    refine F_ite (fun h ↦ sq1 (F_mulE y4 30 30 32) fun y5 ⟨i5, e5, f5⟩ ↦ ?_)
      fun h ↦ sq1 (F_setI y4 173 0) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
    · rw [hf, ne_eq, xor_ne (by omega) (by omega)] at h
      refine ⟨?_, fun c c1 c2 ↦ by rw [f5 c c1, fe c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
        rw [i5, fi r r1 r2 r3 r4 r5]⟩
      rw [e5, y30, h1, prod_step, if_neg (Ne.symm h), e4, v3]; ring
    · rw [hf, xor_ne (by omega) (by omega)] at h
      refine ⟨?_, fun c c1 c2 ↦ by rw [e5, fe c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
        rw [f5 r r4, fi r r1 r2 r3 r4 r5]⟩
      rw [e5, y30, h1, prod_step, if_pos h.symm]


theorem sDotA (st : QS) {tab q : ℕ} (htab : Zw tab ∧ Zw (tab + 63) ∧ tab % 2 = 0)
    (hq : st.i 169 = toWord q) (hq' : q < 2 ^ 22) :
    At (fun y ↦ y.e 34 = ∑ ℓ ∈ range 32, Gw inp q ℓ * st.e (tab + 2 * ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = st.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = st.i r) (evalQ inp (sDot tab) st) :=
  ⟨sDot_spec st htab hq hq', fun c h1 h2 h3 ↦ e_of_wrE _ _
      (by simp [sDot, forQ, adr, adr2, inc, wrE, Ne.symm h1, Ne.symm h2, Ne.symm h3])
      (Or.inr (by simp [sDot, forQ, adr, adr2, inc, hasSt])),
    fun r h1 h2 h3 h4 h5 ↦ i_of_wrI _ _ (by simp [sDot, forQ, adr, adr2, inc, wrI, Ne.symm h1, Ne.symm h2,
      Ne.symm h3, Ne.symm h4, Ne.symm h5])⟩

theorem sPrA (x : QS) {k : ℕ} (hk : k < 1288) (hx : x.i 161 = toWord k) :
    At (fun y ↦ y.e 30 = x.e 30 * ∏ k' ∈ (range 1288).erase k, (x.e 24 + XK inp k') ∧
      (∀ c, c ≠ 30 → c ≠ 32 → y.e c = x.e c) ∧
      ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sPr x) :=
  sPr_spec x hk hx

/-! ## The coefficients `c_k` -/

/-- `w_k` as the machine reads it. -/
def WK (inp : ℕ → Word) (k : ℕ) : E2 := ⟨wK (inp (aW + k)), 0⟩

/-- `xs k` as the machine reads it. -/
def QK (inp : ℕ → Word) (k : ℕ) : ℕ := (inp (aXs + k)).toNat

/-- The machine's `c_k`. -/
def cS (inp : ℕ → Word) (ξ α : E2) (k : ℕ) : E2 :=
  WK inp k * (∏ k' ∈ (range 1288).erase k, (ξ + XK inp k')) * ∑ ℓ ∈ range 32, Gw inp (QK inp k) ℓ * α ^ ℓ

/-- `tC[k] := c_k` for `k < 1288`. -/
def sCk : Q := forQ 161 1288 (.seq (adr 166 aW 1 161) (.seq (.ldK 30 166) (.seq sPr (.seq (adr 166 aXs 1 161)
  (.seq (.ldI 169 166) (.seq (sDot tA) (.seq (.mulE 30 30 34) (.seq (adr 166 tC 2 161) (.stE 166 30)))))))))

theorem sCk_spec (x : QS) {α : E2} (hq : ∀ k < 1288, QK inp k < 2 ^ 22) (htA : ∀ ℓ < 32, x.e (tA + 2 * ℓ) = α ^ ℓ) :
    (∀ k < 1288, (evalQ inp sCk x).e (tC + 2 * k) = cS inp (x.e 24) α k) ∧
      ∀ c, c < tC → c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → (evalQ inp sCk x).e c = x.e c := by
  unfold sCk
  have := forQ_spec (inp := inp) (r := 161) (n := 1288) (b := .seq (adr 166 aW 1 161) (.seq (.ldK 30 166)
    (.seq sPr (.seq (adr 166 aXs 1 161) (.seq (.ldI 169 166) (.seq (sDot tA) (.seq (.mulE 30 30 34)
    (.seq (adr 166 tC 2 161) (.stE 166 30)))))))))
    (by simp [wrI, adr, sPr, forQ, inc, sDot, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j, y.e (tC + 2 * k) = cS inp (x.e 24) α k) ∧
      ∀ c, c < tC → c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = x.e c)
    (fun j y w1 w2 h ↦ h) x ⟨fun k hk ↦ absurd hk (by omega), fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact this.1
  · rintro j hj y hy ⟨h1, h2⟩
    have a1 : 1 * j + aW < 2 ^ 64 := by unfold aW; omega
    refine sq (F_adr y hy (d := 166) (base := aW) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldK y1 30 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    have hy2 : y2.i 161 = toWord j := by rw [i2, f1 161 (by decide) (by decide) (by decide), hy]
    refine sq (sPrA y2 hj hy2) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
    have hy3 : y3.i 161 = toWord j := by
      rw [g3 161 (by decide) (by decide) (by decide) (by decide) (by decide), hy2]
    have a2 : 1 * j + aXs < 2 ^ 64 := by unfold aXs; omega
    refine sq (F_adr y3 hy3 (d := 166) (base := aXs) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldI y4 169 166 i4 a2) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
    have hq5 : y5.i 169 = toWord (QK inp j) := by
      rw [i5, ldw_inp (by unfold Gd aXs; omega) (by unfold Zw aXs; omega), QK, show 1 * j + aXs = aXs + j by omega,
        toWord_toNat]
    have hz : Zw tA ∧ Zw (tA + 63) ∧ tA % 2 = 0 := by unfold Zw tA; omega
    refine sq (sDotA y5 hz hq5 (hq j hj)) fun y6 ⟨e6, f6, g6⟩ ↦ ?_
    refine sq (F_mulE y6 30 30 34) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    have hy7 : y7.i 161 = toWord j := by
      rw [i7, g6 161 (by decide) (by decide) (by decide) (by decide) (by decide), f5 161 (by decide),
        f4 161 (by decide) (by decide) (by decide), hy3]
    have a3 : 2 * j + tC < 2 ^ 64 := by unfold tC; omega
    refine sq (F_adr y7 hy7 (d := 166) (base := tC) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y8 ⟨e8, i8, f8⟩ ↦ ?_
    refine sq1 (F_stE y8 166 30 i8 a3 (by unfold Zw tC; omega) (by unfold tC; omega)) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
    -- the frame of `y7` against `y`
    have fr : ∀ c, c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → y7.e c = y.e c := fun c c1 c2 c3 c4 c5 ↦ by
      rw [f7 c c1, f6 c c3 c4 c5, e5, e4, f3 c c1 c2, f2 c c1, e1]
    have hA : ∀ ℓ < 32, y5.e (tA + 2 * ℓ) = α ^ ℓ := fun ℓ hℓ ↦ by
      have : tA + 2 * ℓ < tC := by unfold tA tC; omega
      rw [e5, e4, f3 _ (by unfold tA; omega) (by unfold tA; omega), f2 _ (by unfold tA; omega), e1,
        h2 _ this (by unfold tA; omega) (by unfold tA; omega) (by unfold tA; omega) (by unfold tA; omega)
        (by unfold tA; omega), htA ℓ hℓ]
    have s6 : y6.e 34 = ∑ ℓ ∈ range 32, Gw inp (QK inp j) ℓ * α ^ ℓ := by
      rw [e6]; exact sum_congr rfl fun ℓ hℓ ↦ by rw [hA ℓ (mem_range.1 hℓ)]
    have w2 : y2.e 30 = WK inp j := by
      rw [e2, ldk_inp (by unfold Gd aW; omega) (by unfold Zw aW; omega), WK, show 1 * j + aW = aW + j by omega]
    have x2 : y2.e 24 = x.e 24 := by
      rw [f2 24 (by decide), e1, h2 24 (by unfold tC; omega) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    have v7 : y7.e 30 = cS inp (x.e 24) α j := by
      rw [e7, f6 30 (by decide) (by decide) (by decide), s6, e5, e4, e3, w2, x2, cS]
    refine ⟨fun k hk ↦ ?_, fun c c0 c1 c2 c3 c4 c5 ↦ ?_⟩
    · rw [show tC + 2 * k = 2 * k + tC by omega]
      by_cases e : k = j
      · subst e; rw [e9, e8, v7]
      · rw [f9 _ (by omega), e8, fr _ (by unfold tC; omega) (by unfold tC; omega) (by unfold tC; omega)
          (by unfold tC; omega) (by unfold tC; omega), show 2 * k + tC = tC + 2 * k by omega, h1 k (by omega)]
    · rw [f9 _ (by omega), e8, fr c c1 c2 c3 c4 c5, h2 c c0 c1 c2 c3 c4 c5]


/-! ## The rows -/

/-- `acc += Σ_k T_k`, `T_k := T_k · X_k` (`T_k` at `tC + 2k`, `acc` in `40`). -/
def sAcc : Q := forQ 161 1288 (.seq (adr 166 tC 2 161) (.seq (.ldE 44 166) (.seq (.addE 40 40 44)
  (.seq (adr 167 aX 1 161) (.seq (.ldK 46 167) (.seq (.mulE 44 44 46) (.stE 166 44)))))))

theorem sAcc_spec (x : QS) (f : ℕ → E2) (hf : ∀ k < 1288, x.e (tC + 2 * k) = f k) :
    At (fun y ↦ y.e 40 = x.e 40 + ∑ k ∈ range 1288, f k ∧ (∀ k < 1288, y.e (tC + 2 * k) = f k * XK inp k) ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 166 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sAcc x) := by
  unfold sAcc
  have := forQ_spec (inp := inp) (r := 161) (n := 1288) (b := .seq (adr 166 tC 2 161) (.seq (.ldE 44 166)
    (.seq (.addE 40 40 44) (.seq (adr 167 aX 1 161) (.seq (.ldK 46 167) (.seq (.mulE 44 44 46) (.stE 166 44)))))))
    (by decide) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = x.e 40 + ∑ k ∈ range j, f k ∧
      (∀ k < 1288, y.e (tC + 2 * k) = if k < j then f k * XK inp k else f k) ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 166 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h4 r e1 e2 e3 e4 e5⟩)
    x ⟨by simp, fun k hk ↦ by rw [if_neg (by omega), hf k hk], fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := this
    exact ⟨h1, fun k hk ↦ by rw [h2 k hk, if_pos hk], h3, h4⟩
  · rintro j hj y hy ⟨h1, h2, h3, h4⟩
    have a1 : 2 * j + tC < 2 ^ 64 := by unfold tC; omega
    have a2 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
    have hz : Zw (2 * j + tC) := by unfold Zw tC; omega
    refine sq (F_adr y hy (d := 166) (base := tC) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldE y1 44 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    refine sq (F_addE y2 40 40 44) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    have hy3 : y3.i 161 = toWord j := by rw [i3, i2, f1 161 (by decide) (by decide) (by decide), hy]
    refine sq (F_adr y3 hy3 (d := 167) (base := aX) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldK y4 46 167 i4 a2) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq (F_mulE y5 44 44 46) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have hy6 : y6.i 166 = toWord (2 * j + tC) := by
      rw [i6, i5, f4 166 (by decide) (by decide) (by decide), i3, i2, i1]
    refine sq1 (F_stE y6 166 44 hy6 a1 hz (by unfold tC; omega)) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    have v2 : y2.e 44 = f j := by
      rw [e2, ldv_zone hz (by unfold tC; omega), e1, show 2 * j + tC = tC + 2 * j by omega, h2 j hj, if_neg (by omega)]
    have v6 : y6.e 44 = f j * XK inp j := by
      rw [e6, f5 44 (by decide), e5, ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), e4, f3 44 (by decide),
        v2, XK, show 1 * j + aX = aX + j by omega]
    have fr : ∀ c, c ≠ 40 → c ≠ 44 → c ≠ 46 → y6.e c = y.e c := fun c c1 c2 c3 ↦ by
      rw [f6 c c2, f5 c c3, e4, f3 c c1, f2 c c2, e1]
    refine ⟨?_, fun k hk ↦ ?_, fun c c0 c1 c2 c3 ↦ ?_, fun r r1 r2 r3 r4 r5 ↦ ?_⟩
    · rw [f7 40 (by unfold tC; omega), f6 40 (by decide), f5 40 (by decide), e4, e3, f2 40 (by decide), e1, h1, v2,
        sum_range_succ, add_assoc]
    · rw [show tC + 2 * k = 2 * k + tC by omega]
      by_cases e : k = j
      · subst e; rw [e7, v6, if_pos (by omega)]
      · rw [f7 _ (by omega), fr _ (by unfold tC; omega) (by unfold tC; omega) (by unfold tC; omega),
          show 2 * k + tC = tC + 2 * k by omega, h2 k hk]
        by_cases e' : k < j
        · rw [if_pos e', if_pos (by omega)]
        · rw [if_neg e', if_neg (by omega)]
    · rw [f7 _ (by omega), fr c c1 c2 c3, h3 c c0 c1 c2 c3]
    · rw [i7, i6, i5, f4 r r3 r4 r5, i3, i2, f1 r r2 r4 r5, h4 r r1 r2 r3 r4 r5]

/-- The machine's row value `j` of a sample. -/
def RS (inp : ℕ → Word) (ξ α v : E2) (j : ℕ) : E2 := ∑ k ∈ range 1288, XK inp k ^ j * cS inp ξ α k + ξ ^ j * v

/-- The rows `j < 743` of sample `l` (`160`) at the staging. -/
def sRow : Q := forQ 163 743 (.seq (.cstE 40 0 0) (.seq sAcc (.seq (.addE 40 40 42)
  (.seq (adr2 168 aSt 1486 160 2 163) (.seq (.stE 168 40) (.mulE 42 42 24))))))

/-- Row `l`'s cells. -/
def InRow (l c : ℕ) : Prop := aSt + 1486 * l ≤ c ∧ c < aSt + 1486 * l + 1486

theorem sRow_spec (x : QS) {l : ℕ} {α : E2} (hl : l < 152) (hx : x.i 160 = toWord l)
    (hc : ∀ k < 1288, x.e (tC + 2 * k) = cS inp (x.e 24) α k) :
    At (fun y ↦ (∀ j < 743, y.e (aSt + 2 * (743 * l + j)) = RS inp (x.e 24) α (x.e 42) j) ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ InRow l c → y.e c = x.e c) ∧
      y.i 160 = x.i 160) (evalQ inp sRow x) := by
  unfold sRow
  have := forQ_spec (inp := inp) (r := 163) (n := 743) (b := .seq (.cstE 40 0 0) (.seq sAcc (.seq (.addE 40 40 42)
    (.seq (adr2 168 aSt 1486 160 2 163) (.seq (.stE 168 40) (.mulE 42 42 24))))))
    (by simp [wrI, sAcc, forQ, adr, adr2, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < 1288, y.e (tC + 2 * k) = XK inp k ^ j * cS inp (x.e 24) α k) ∧
      y.e 42 = x.e 24 ^ j * x.e 42 ∧
      (∀ j' < j, y.e (aSt + 2 * (743 * l + j')) = RS inp (x.e 24) α (x.e 42) j') ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ InRow l c → y.e c = x.e c) ∧
      y.i 160 = x.i 160)
    (fun j y w1 w2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h5⟩)
    x ⟨fun k hk ↦ by rw [pow_zero, one_mul, hc k hk], by rw [pow_zero, one_mul], fun j h ↦ absurd h (by omega),
      fun _ _ _ _ _ _ _ ↦ rfl, rfl⟩ ?_
  · obtain ⟨⟨-, -, h3, h4, h5⟩, -⟩ := this
    exact ⟨h3, h4, h5⟩
  · rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
    have x24 : y.e 24 = x.e 24 := h4 24 (by unfold tC; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold InRow aSt; omega)
    refine sq (F_cstE y 40 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
    refine sq (sAcc_spec y1 (fun k ↦ XK inp k ^ j * cS inp (x.e 24) α k) fun k hk ↦ by
      rw [f1 _ (by unfold tC; omega), h1 k hk]) fun y2 ⟨e2, g2, f2, k2⟩ ↦ ?_
    refine sq (F_addE y2 40 40 42) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    have hl3 : y3.i 160 = toWord l := by
      rw [i3, k2 160 (by decide) (by decide) (by decide) (by decide) (by decide), i1, h5, hx]
    have hj3 : y3.i 163 = toWord j := by
      rw [i3, k2 163 (by decide) (by decide) (by decide) (by decide) (by decide), i1, hy]
    have a1 : 1486 * l + aSt + 2 * j < 2 ^ 64 := by unfold aSt; omega
    refine sq (F_adr2 y3 hl3 hj3 (d := 168) (base := aSt) (m1 := 1486) (m2 := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_stE y4 168 40 i4 a1 (by unfold Zw aSt; omega) (by unfold aSt; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_mulE y5 42 42 24) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have r1 : ¬ InRow l (1486 * l + aSt + 2 * j) → False := fun h ↦ h (by unfold InRow aSt; omega)
    have v40 : y4.e 40 = RS inp (x.e 24) α (x.e 42) j := by
      rw [e4, e3, e2, e1, f2 42 (by unfold tC; omega) (by decide) (by decide) (by decide), f1 42 (by decide), h2,
        cst_zero, zero_add, RS]
    have fr : ∀ c, c < tC → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → c ≠ 1486 * l + aSt + 2 * j → y6.e c = y.e c :=
      fun c c0 c1 c2 c3 c4 c5 ↦ by
        rw [f6 c c2, f5 c c5, e4, f3 c c1, f2 c c0 c1 c3 c4, f1 c c1]
    refine ⟨fun k hk ↦ ?_, ?_, fun j' hj' ↦ ?_, fun c c0 c1 c2 c3 c4 c5 ↦ ?_, ?_⟩
    · have : tC + 2 * k ≠ 1486 * l + aSt + 2 * j := by unfold tC aSt; omega
      rw [f6 _ (by unfold tC; omega), f5 _ this, e4, f3 _ (by unfold tC; omega), g2 k hk, pow_succ]; ring
    · rw [e6, f5 42 (by unfold aSt; omega), f5 24 (by unfold aSt; omega), e4, f3 42 (by decide), f3 24 (by decide),
        f2 42 (by unfold tC; omega) (by decide) (by decide) (by decide),
        f2 24 (by unfold tC; omega) (by decide) (by decide) (by decide), f1 42 (by decide), f1 24 (by decide), h2,
        x24, pow_succ]; ring
    · rw [f6 _ (by unfold aSt; omega)]
      by_cases e : j' = j
      · subst e; rw [show aSt + 2 * (743 * l + j') = 1486 * l + aSt + 2 * j' by ring, e5, v40]
      · rw [f5 _ (by omega), e4, f3 _ (by unfold aSt; omega),
          f2 _ (by unfold aSt tC; omega) (by unfold aSt; omega) (by unfold aSt; omega) (by unfold aSt; omega),
          f1 _ (by unfold aSt; omega), h3 j' (by omega)]
    · rw [fr c c0 c1 c2 c3 c4 (fun e ↦ c5 (e ▸ by unfold InRow aSt; omega)), h4 c c0 c1 c2 c3 c4 c5]
    · rw [i6, i5, f4 160 (by decide) (by decide) (by decide), i3, k2 160 (by decide) (by decide) (by decide)
        (by decide) (by decide), i1, h5]


/-! ## A sample, and all samples -/

theorem sPowA (st : QS) :
    At (fun y ↦ (∀ ℓ < 32, y.e (tA + 2 * ℓ) = st.e 26 ^ ℓ) ∧
      (∀ a, a ≠ 28 → ¬ (tA ≤ a ∧ a < tA + 64) → y.e a = st.e a) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 174 → y.i r = st.i r) (evalQ inp sPow st) :=
  ⟨(sPow_spec st).1, (sPow_spec st).2, fun r h1 h2 h3 ↦ i_of_wrI _ _
    (by simp [sPow, forQ, adr, inc, wrI, Ne.symm h1, Ne.symm h2, Ne.symm h3])⟩

theorem sCkA (x : QS) {α : E2} (hq : ∀ k < 1288, QK inp k < 2 ^ 22) (htA : ∀ ℓ < 32, x.e (tA + 2 * ℓ) = α ^ ℓ) :
    At (fun y ↦ (∀ k < 1288, y.e (tC + 2 * k) = cS inp (x.e 24) α k) ∧
      (∀ c, c < tC → c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = x.e c) ∧ y.i 160 = x.i 160)
      (evalQ inp sCk x) :=
  ⟨(sCk_spec x hq htA).1, (sCk_spec x hq htA).2, i_of_wrI _ _ (by decide)⟩

/-- One sample's rows. -/
def sOne : Q := .seq sXi (.seq sAl (.seq sPow (.seq sCk (.seq (adr 166 aV 2 160) (.seq (.ldE 42 166) sRow)))))

/-- The machine's row `j` of sample `l`. -/
def RSl (inp : ℕ → Word) (l j : ℕ) : E2 :=
  RS inp (xiM inp l) (inE inp (aS + 2 * (2 * l + 1))) (inE inp (aV + 2 * l)) j

theorem sOne_spec (x : QS) {l : ℕ} (hl : l < 152) (hx : x.i 160 = toWord l) (hq : ∀ k < 1288, QK inp k < 2 ^ 22) :
    At (fun y ↦ (∀ j < 743, y.e (aSt + 2 * (743 * l + j)) = RSl inp l j) ∧
      (∀ c, 64 ≤ c → c < tA → ¬ InRow l c → y.e c = x.e c) ∧ y.i 160 = x.i 160) (evalQ inp sOne x) := by
  unfold sOne
  refine sq (sXi_spec x hl hx) fun y1 ⟨e1, f1, g1⟩ ↦ ?_
  have h1 : y1.i 160 = toWord l := by rw [g1 160 (by decide) (by decide) (by decide) (by decide), hx]
  refine sq (sAl_spec y1 hl h1) fun y2 ⟨e2, f2, g2⟩ ↦ ?_
  refine sq (sPowA y2) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
  refine sq (sCkA y3 hq e3) fun y4 ⟨e4, f4, g4⟩ ↦ ?_
  have h4 : y4.i 160 = toWord l := by
    rw [g4, g3 160 (by decide) (by decide) (by decide), g2 160 (by decide) (by decide) (by decide), h1]
  have a1 : 2 * l + aV < 2 ^ 64 := by unfold aV; omega
  refine sq (F_adr y4 h4 (d := 166) (base := aV) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq (F_ldE y5 42 166 i5 a1) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  have h6 : y6.i 160 = toWord l := by rw [i6, f5 160 (by decide) (by decide) (by decide), h4]
  have x6 : y6.e 24 = xiM inp l := by
    rw [f6 24 (by decide), e5, f4 24 (by unfold tC; omega) (by decide) (by decide) (by decide) (by decide)
      (by decide), f3 24 (by decide) (by unfold tA; omega), f2 24 (by decide), e1]
  have c6 : ∀ k < 1288, y6.e (tC + 2 * k) = cS inp (y6.e 24) (y2.e 26) k := fun k hk ↦ by
    rw [f6 _ (by unfold tC; omega), e5, e4 k hk, x6, f3 24 (by decide) (by unfold tA; omega),
      f2 24 (by decide), e1]
  refine sq1 (sRow_spec y6 hl h6 c6) fun y7 ⟨e7, f7, g7⟩ ↦ ?_
  have v6 : y6.e 42 = inE inp (aV + 2 * l) := by
    rw [e6, ldv_inp (by unfold Gd aV; omega) (by unfold Zw aV; omega) (by unfold Zw aV; omega),
      show 2 * l + aV = aV + 2 * l by omega]
  refine ⟨fun j hj ↦ by rw [e7 j hj, x6, e2, v6]; rfl, fun c c0 c1 c2 ↦ ?_, ?_⟩
  · have t1 : c < tC := by unfold tA tC at *; omega
    rw [f7 c t1 (by omega) (by omega) (by omega) (by omega) c2, f6 c (by omega), e5,
      f4 c t1 (by omega) (by omega) (by omega) (by omega) (by omega), f3 c (by omega) (by omega), f2 c (by omega),
      f1 c (by omega)]
  · rw [g7, h6, hx]

/-- **Phase S**: the `152 × 743` sample rows. -/
def sPh : Q := forQ 160 152 sOne

theorem sPh_spec (x : QS) (hq : ∀ k < 1288, QK inp k < 2 ^ 22) :
    (∀ l < 152, ∀ j < 743, (evalQ inp sPh x).e (aSt + 2 * (743 * l + j)) = RSl inp l j) ∧
      ∀ c, 64 ≤ c → c < tA → ¬ (aSt ≤ c ∧ c < aSt + 1486 * 152) → (evalQ inp sPh x).e c = x.e c := by
  unfold sPh
  have := forQ_spec (inp := inp) (r := 160) (n := 152) (b := sOne) (by decide) (by decide) (by decide) (by decide)
    (fun l y ↦ (∀ r < l, ∀ j < 743, y.e (aSt + 2 * (743 * r + j)) = RSl inp r j) ∧
      ∀ c, 64 ≤ c → c < tA → ¬ (aSt ≤ c ∧ c < aSt + 1486 * l) → y.e c = x.e c)
    (fun _ _ _ _ h ↦ h) x ⟨fun r h ↦ absurd h (by omega), fun _ _ _ _ ↦ rfl⟩ ?_
  · obtain ⟨⟨h1, h2⟩, -⟩ := this
    exact ⟨h1, h2⟩
  · rintro l hl y hy ⟨h1, h2⟩
    refine sq1 (sOne_spec y hl hy hq) fun z ⟨e1, f1, _⟩ ↦ ⟨fun r hr j hj ↦ ?_, fun c c0 c1 c2 ↦ ?_⟩
    · by_cases e : r = l
      · subst e; exact e1 j hj
      · rw [f1 _ (by unfold aSt; omega) (by unfold aSt tA; omega) (by unfold InRow; omega), h1 r (by omega) j hj]
    · rw [f1 c c0 c1 (by unfold InRow; omega), h2 c c0 c1 (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF =====
section

/-!
# CN-MATSF phase F: the fold coefficients

The `16`-coefficient step `t'_m = t_{m−1} + c·t_m + t_15·M_m` (`sSt`): with `M = N`'s coefficients it is
`((X − c)·t) mod N` (`mulXsub_mod`), with `M = 0` it is `(X + c)·t` below degree `16`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- An array of `16` `E2` cells at `ta` holds `t`. -/
def Arr (y : QS) (ta : ℕ) (t : ℕ → E2) : Prop := ∀ m < 16, y.e (ta + 2 * m) = t m

/-- An array zone: `32` cells inside SF's scratch, even. -/
def AZ (ta : ℕ) : Prop := 8500300000 ≤ ta ∧ ta + 32 ≤ 10400000000 ∧ ta % 2 = 0

/-- The step's value. -/
def stv (c : E2) (t M : ℕ → E2) (m : ℕ) : E2 := (if m = 0 then 0 else t (m - 1)) + c * t m + t 15 * M m

/-- `ta := step(ta)` with `c` in `48`, `M` at `tm`. -/
def sSt (ta tm : ℕ) : Q :=
  .seq (.setI 170 (toWord (ta + 30))) (.seq (.ldE 50 170) (.seq (.cstE 52 0 0)
  (forQ 164 16 (.seq (adr 170 ta 2 164) (.seq (.ldE 54 170) (.seq (.mulE 56 54 48) (.seq (.addE 56 56 52)
    (.seq (adr 167 tm 2 164) (.seq (.ldE 52 167) (.seq (.mulE 52 52 50) (.seq (.addE 56 56 52)
    (.seq (.stE 170 56) (.movE 52 54)))))))))))))

theorem az_zw {ta m : ℕ} (h : AZ ta) (hm : m < 16) : Zw (ta + 2 * m) ∧ (ta + 2 * m) % 2 = 0 ∧ ta + 2 * m < 2 ^ 64 := by
  unfold AZ at h; unfold Zw; omega

theorem sSt_spec (x : QS) {ta tm : ℕ} {t M : ℕ → E2} (hta : AZ ta) (htm : AZ tm)
    (hd : ta + 32 ≤ tm ∨ tm + 32 ≤ ta) (ht : Arr x ta t) (hM : Arr x tm M) :
    At (fun y ↦ Arr y ta (stv (x.e 48) t M) ∧
      (∀ c, c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sSt ta tm) x) := by
  unfold sSt
  have hA := hta; have hB := htm
  unfold AZ at hA hB
  obtain ⟨z15, -, a15⟩ := az_zw hta (show 15 < 16 by omega)
  refine sq (F_setI x 170 (toWord (ta + 30))) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 50 170 i1 (by unfold AZ at hta; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have v2 : y2.e 50 = t 15 := by rw [e2, ldv_zone (by simpa using z15) (by unfold AZ at hta; omega), e1, ← ht 15 (by omega)]
  refine sq (F_cstE y2 52 0 0) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  have H := (forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 ta 2 164) (.seq (.ldE 54 170)
    (.seq (.mulE 56 54 48) (.seq (.addE 56 56 52) (.seq (adr 167 tm 2 164) (.seq (.ldE 52 167) (.seq (.mulE 52 52 50)
    (.seq (.addE 56 56 52) (.seq (.stE 170 56) (.movE 52 54))))))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16, y.e (ta + 2 * m) = if m < j then stv (x.e 48) t M m else t m) ∧
      y.e 52 = (if j = 0 then 0 else t (j - 1)) ∧ y.e 50 = t 15 ∧
      (∀ c, c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h5 r e1 e2 e3 e4 e5⟩)
    y3 ⟨fun m hm ↦ by
        have := az_zw hta hm
        rw [if_neg (by omega), f3 _ (by omega), f2 _ (by omega), e1, ht m hm],
      by rw [e3, if_pos rfl]; exact cst_zero, by rw [f3 50 (by decide), v2],
      fun c c1 c2 c3 c4 c5 ↦ by rw [f3 c c2, f2 c c1, e1],
      fun r r1 r2 r3 r4 r5 ↦ by rw [i3, i2, f1 r r2]⟩ ?_)
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm, if_pos hm], H.1.2.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨zj, ej, aj⟩ := az_zw hta hj
  obtain ⟨zj', ej', aj'⟩ := az_zw htm hj
  refine sq (F_adr y hy (d := 170) (base := ta) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 54 170 i1 (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 56 54 48) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (F_addE y3 56 56 52) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  have hy4 : y4.i 164 = toWord j := by rw [i4, i3, i2, f1 164 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y4 hy4 (d := 167) (base := tm) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq (F_ldE y5 52 167 i5 (by omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq (F_mulE y6 52 52 50) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_addE y7 56 56 52) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  have hy8 : y8.i 170 = toWord (2 * j + ta) := by
    rw [i8, i7, i6, f5 170 (by decide) (by decide) (by decide), i4, i3, i2, i1]
  refine sq (F_stE y8 170 56 hy8 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
  refine sq1 (F_movE y9 52 54) fun y10 ⟨i10, e10, f10⟩ ↦ ?_
  have tj : ∀ m < 16, ¬ (2 * j + ta = ta + 2 * m) → m ≠ j := fun m _ h e ↦ h (by omega)
  have v2 : y2.e 54 = t j := by
    rw [e2, ldv_zone (by rw [add_comm]; exact zj) (by omega), e1, add_comm, h1 j hj, if_neg (by omega)]
  have v6 : y6.e 52 = M j := by
    have hne : ¬ (ta ≤ 2 * j + tm ∧ 2 * j + tm < ta + 32) := by omega
    rw [e6, ldv_zone (by rw [add_comm]; exact zj') (by omega), e5, f4 _ (by omega), f3 _ (by omega), f2 _ (by omega),
      e1, h4 _ (by omega) (by omega) (by omega) (by omega) hne, add_comm, hM j hj]
  have v8 : y8.e 56 = stv (x.e 48) t M j := by
    have x48 : y2.e 48 = x.e 48 := by
      rw [f2 48 (by decide), e1, h4 48 (by decide) (by decide) (by decide) (by decide)
        (by unfold AZ at hta; omega)]
    rw [e8, f7 56 (by decide), e7, f6 56 (by decide), f6 50 (by decide), v6, e5, e4, f4 50 (by decide), e3,
      f3 52 (by decide), f3 50 (by decide), v2, x48, f2 52 (by decide), f2 50 (by decide), e1, h2, h3, stv]
    split_ifs <;> ring
  refine ⟨fun m hm ↦ ?_, ?_, ?_, fun c c1 c2 c3 c4 c5 ↦ ?_, fun r r1 r2 r3 r4 r5 ↦ ?_⟩
  · have := az_zw hta hm
    rw [f10 _ (by omega)]
    by_cases e : m = j
    · subst e; rw [add_comm, e9, v8, if_pos (by omega)]
    · rw [f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), e5, f4 _ (by omega),
        f3 _ (by omega), f2 _ (by omega), e1, h1 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [e10, f9 54 (by omega), f8 54 (by decide), f7 54 (by decide), f6 54 (by decide), e5, f4 54 (by decide),
      f3 54 (by decide), v2, if_neg (by omega), Nat.add_sub_cancel]
  · rw [f10 50 (by decide), f9 50 (by omega), f8 50 (by decide), f7 50 (by decide), f6 50 (by decide), e5,
      f4 50 (by decide), f3 50 (by decide), f2 50 (by decide), e1, h3]
  · rw [f10 c c2, f9 c (by omega), f8 c c4, f7 c c2, f6 c c2, e5, f4 c c4, f3 c c4, f2 c c3, e1, h4 c c1 c2 c3 c4 c5]
  · rw [i10, i9, i8, i7, i6, f5 r r3 r4 r5, i4, i3, i2, f1 r r2 r4 r5, h5 r r1 r2 r3 r4 r5]


/-! ## The step's algebra -/


theorem coeff_Xmul (p : E2[X]) (m : ℕ) : (X * p).coeff m = if m = 0 then 0 else p.coeff (m - 1) := by
  rcases m with _ | m
  · simp
  · simp [coeff_X_mul]

/-- **The mod step**: `((X − c)·t) mod N` coefficient `m < 16` (`deg t < 16`). -/
theorem step_mod (z c : E2) {t : E2[X]} (ht : t.natDegree < 16) (m : ℕ) :
    (((X - C c) * t) %ₘ Nz z).coeff m = stv c t.coeff (Nz z).coeff m := by
  rw [mulXsub_mod z c ht, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_Xmul, stv, CharTwo.sub_eq_add,
    CharTwo.sub_eq_add]

theorem step_deg (z c : E2) (t : E2[X]) : (((X - C c) * t) %ₘ Nz z).natDegree < 16 := by
  have := natDegree_modByMonic_lt ((X - C c) * t) (Nz_monic z) (fun h ↦ by
    have := natDegree_Nz z; rw [h, natDegree_one] at this; omega)
  rwa [natDegree_Nz] at this

/-- **The product step**: `(X + c)·p` coefficient `m`. -/
theorem step_mul (c : E2) (p : E2[X]) (m : ℕ) : ((X + C c) * p).coeff m = stv c p.coeff (fun _ ↦ 0) m := by
  rw [add_mul, coeff_add, coeff_C_mul, coeff_Xmul, stv, mul_zero, add_zero]

/-! ## Small routines -/

/-- `ta := 0`. -/
def sZero (ta : ℕ) : Q := .seq (.cstE 58 0 0) (forQ 164 16 (.seq (adr 170 ta 2 164) (.stE 170 58)))

theorem sZero_spec (x : QS) {ta : ℕ} (hta : AZ ta) :
    At (fun y ↦ Arr y ta (fun _ ↦ 0) ∧ (∀ c, c ≠ 58 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sZero ta) x) := by
  unfold sZero
  have hA := hta; unfold AZ at hA
  refine sq (F_cstE x 58 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 ta 2 164) (.stE 170 58))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (ta + 2 * m) = 0) ∧ y.e 58 = 0 ∧
      (∀ c, c ≠ 58 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun r e1 e2 e3 e4 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e4]; exact h4 r e1 e2 e3 e4⟩)
    y1 ⟨fun m h ↦ absurd h (by omega), by rw [e1]; exact cst_zero, fun c c1 c2 ↦ f1 c c1,
      fun r _ _ _ _ ↦ by rw [i1]⟩ ?_
  · exact ⟨H.1.1, H.1.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  obtain ⟨zj, ej, aj⟩ := az_zw hta hj
  refine sq (F_adr y hy (d := 170) (base := ta) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq1 (F_stE y1 170 58 i1 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, by rw [f2 58 (by omega), e1, h2], fun c c1 c2 ↦ by rw [f2 c (by omega), e1, h3 c c1 c2],
    fun r r1 r2 r3 r4 ↦ by rw [i2, f1 r r2 r3 r4, h4 r r1 r2 r3 r4]⟩
  by_cases e : m = j
  · subst e; rw [add_comm, e2, e1, h2]
  · rw [f2 _ (by omega), e1, h1 m (by omega)]

/-- `ta := [1, 0, …]`. -/
def sOneA (ta : ℕ) : Q := .seq (sZero ta) (.seq (.cstE 58 1 0) (.seq (.setI 170 (toWord ta)) (.stE 170 58)))

theorem sOneA_spec (x : QS) {ta : ℕ} (hta : AZ ta) :
    At (fun y ↦ Arr y ta (fun m ↦ if m = 0 then 1 else 0) ∧ (∀ c, c ≠ 58 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sOneA ta) x) := by
  unfold sOneA
  have hA := hta; unfold AZ at hA
  refine sq (sZero_spec x hta) fun y1 ⟨a1, f1, g1⟩ ↦ ?_
  refine sq (F_cstE y1 58 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_setI y2 170 (toWord ta)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  obtain ⟨z0, e0, a0⟩ := az_zw hta (show 0 < 16 by omega)
  simp only [mul_zero, add_zero] at z0 e0 a0
  refine sq1 (F_stE y3 170 58 i3 a0 z0 e0) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ by rw [f4 c (by omega), e3, f2 c c1, f1 c c1 c2],
    fun r r1 r2 r3 r4 ↦ by rw [i4, f3 r r2, i2, g1 r r1 r2 r3 r4]⟩
  by_cases e : m = 0
  · subst e; dsimp only; rw [if_pos rfl, mul_zero, add_zero, e4, e3, e2]; exact cst_one
  · dsimp only; rw [if_neg e, f4 _ (by omega), e3, f2 _ (by omega), a1 m hm]

/-- The machine's `point v` in `E2`. -/
def ptM (v : ℕ) : E2 := ⟨Lvm6.Subfield32.point v, 0⟩

/-- `d := Π_{v < n} (a + point v)` (counter `163`, scratch `58`). -/
def sProd (a n d : ℕ) : Q := .seq (.cstE d 1 0) (forQ 163 n (.seq (.ptE 58 163) (.seq (.addE 58 58 a) (.mulE d d 58))))

theorem sProd_spec (x : QS) {a n d : ℕ} (hn : n ≤ 2 ^ 32) (ha : a ≠ 58) (hd : d ≠ 58) (had : a ≠ d) :
    At (fun y ↦ y.e d = ∏ v ∈ range n, (x.e a + ptM v) ∧ (∀ c, c ≠ 58 → c ≠ d → y.e c = x.e c) ∧
      ∀ r, r ≠ 163 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sProd a n d) x) := by
  unfold sProd
  refine sq (F_cstE x d 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := n) (b := .seq (.ptE 58 163) (.seq (.addE 58 58 a) (.mulE d d 58)))
    (by simp [wrI]) (by decide) (by decide) (by omega)
    (fun j y ↦ y.e d = ∏ v ∈ range j, (x.e a + ptM v) ∧ (∀ c, c ≠ 58 → c ≠ d → y.e c = x.e c) ∧
      ∀ r, r ≠ 163 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e2]; exact h3 r e1 e2⟩)
    y1 ⟨by rw [e1, prod_range_zero]; exact cst_one, fun c c1 c2 ↦ f1 c c2, fun r _ _ ↦ by rw [i1]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_ptE y 58 163 hy (by omega)) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (F_addE y1 58 58 a) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq1 (F_mulE y2 d d 58) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine ⟨?_, fun c c1 c2 ↦ by rw [f3 c c2, f2 c c1, f1 c c1, h2 c c1 c2],
    fun r r1 r2 ↦ by rw [i3, i2, i1, h3 r r1 r2]⟩
  rw [e3, f2 d hd, e2, f1 d hd, e1, f1 a ha, h1, h2 a ha had, prod_range_succ]
  exact congrArg (HMul.hMul _) (add_comm _ _)

/-! ## `W_4 = Π_{v < 16} (X + point v)` -/

/-- The zero array. -/ def tZ : ℕ := 8500304000
/-- `N`. -/ def tN : ℕ := 8500304200

/-- The machine's `W_4`. -/
noncomputable def W4m : E2[X] := ∏ v ∈ range 16, (X + C (ptM v))

/-- `tZ := 0`, `tN := W_4` (below degree `16`). -/
def sW4 : Q := .seq (sZero tZ) (.seq (sOneA tN) (forQ 161 16 (.seq (.ptE 48 161) (sSt tN tZ))))

theorem sW4_spec (x : QS) :
    At (fun y ↦ Arr y tN W4m.coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, c < 8500300000 → c ≠ 48 → c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → c ≠ 58 → y.e c = x.e c))
      (evalQ inp sW4 x) := by
  unfold sW4
  have hZ : AZ tZ := by unfold AZ tZ; omega
  have hN : AZ tN := by unfold AZ tN; omega
  refine sq (sZero_spec x hZ) fun y1 ⟨a1, f1, _⟩ ↦ ?_
  refine sq (sOneA_spec y1 hN) fun y2 ⟨a2, f2, _⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 161) (n := 16) (b := .seq (.ptE 48 161) (sSt tN tZ))
    (by simp [wrI, sSt, forQ, adr, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tN (∏ v ∈ range j, (X + C (ptM v)) : E2[X]).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, c < 8500300000 → c ≠ 48 → c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → c ≠ 58 → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y2 ⟨fun m hm ↦ by rw [a2 m hm, prod_range_zero, coeff_one],
      fun m hm ↦ by rw [f2 _ (by unfold tZ; omega) (by unfold tN tZ; omega), a1 m hm],
      fun c c0 _ _ _ _ _ c6 ↦ by rw [f2 c c6 (by unfold tN; omega), f1 c c6 (by unfold tZ; omega)]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_ptE y 48 161 hy (by omega)) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have t1 : Arr y1 tN (∏ v ∈ range j, (X + C (ptM v)) : E2[X]).coeff := fun m hm ↦ by
    rw [f1 _ (by unfold tN; omega), h1 m hm]
  have t2 : Arr y1 tZ (fun _ ↦ 0) := fun m hm ↦ by rw [f1 _ (by unfold tZ; omega), h2 m hm]
  refine sq1 (sSt_spec y1 hN hZ (by unfold tN tZ; omega) t1 t2) fun y2 ⟨a3, f3, _⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun c c0 c1 c2 c3 c4 c5 c6 ↦ ?_⟩
  · rw [a3 m hm, e1, prod_range_succ, mul_comm, ← step_mul]; rfl
  · rw [f3 _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega)
      (by unfold tN tZ; omega), t2 m hm]
  · rw [f3 c c2 c3 c4 c5 (by unfold tN; omega), f1 c c1, h3 c c0 c1 c2 c3 c4 c5 c6]


/-! ## `N = W_4 + ζ'`, `ζ' = c_E ζ` -/

/-- The level-2 log (`bL2`). -/ def aL : ℕ := 33602000

/-- The machine's `c_E = W_4(point 16)`. -/
def cEm : E2 := ∏ v ∈ range 16, (ptM 16 + ptM v)

/-- The machine's `ζ` (event `65`). -/
def zM (inp : ℕ → Word) : E2 := inE inp (aL + 160)

/-- The machine's `N`. -/
noncomputable def Nm (inp : ℕ → Word) : E2[X] := W4m + C (cEm * zM inp)

def sNz : Q := .seq sW4 (.seq (.setI 172 16) (.seq (.ptE 44 172) (.seq (sProd 44 16 28)
  (.seq (.setI 166 (toWord (aL + 160))) (.seq (.ldE 24 166) (.seq (.mulE 26 28 24) (.seq (.setI 170 (toWord tN))
  (.seq (.ldE 58 170) (.seq (.addE 58 58 26) (.stE 170 58))))))))))

theorem sNz_spec (x : QS) :
    At (fun y ↦ Arr y tN (Nm inp).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧ y.e 24 = zM inp ∧ y.e 28 = cEm ∧
      (∀ c, c < 8500300000 → 64 ≤ c → y.e c = x.e c)) (evalQ inp sNz x) := by
  unfold sNz
  have hN : AZ tN := by unfold AZ tN; omega
  refine sq (sW4_spec x) fun y1 ⟨a1, z1, f1⟩ ↦ ?_
  refine sq (F_setI y1 172 16) fun y2 ⟨e2, i2, f2⟩ ↦ ?_
  refine sq (F_ptE y2 44 172 (a := 16) i2 (by omega)) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (sProd_spec y3 (by omega) (by decide) (by decide) (by decide)) fun y4 ⟨e4, f4, _⟩ ↦ ?_
  refine sq (F_setI y4 166 (toWord (aL + 160))) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq (F_ldE y5 24 166 i5 (by unfold aL; omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq (F_mulE y6 26 28 24) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_setI y7 170 (toWord tN)) fun y8 ⟨e8, i8, f8⟩ ↦ ?_
  obtain ⟨z0, ez0, a0⟩ := az_zw hN (show 0 < 16 by omega)
  simp only [mul_zero, add_zero] at z0 ez0 a0
  refine sq (F_ldE y8 58 170 i8 a0) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
  refine sq (F_addE y9 58 58 26) fun y10 ⟨i10, e10, f10⟩ ↦ ?_
  refine sq1 (F_stE y10 170 58 (by rw [i10, i9]; exact i8) a0 z0 ez0) fun y11 ⟨i11, e11, f11⟩ ↦ ?_
  have v28 : y6.e 28 = cEm := by
    rw [f6 28 (by decide), e5, e4, e3, cEm]; rfl
  have v24 : y6.e 24 = zM inp := by
    rw [e6, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega), zM]
  -- the frame from `y1` to `y10`, away from `tN`'s first cell and the registers
  have fr : ∀ c, c ≠ 24 → c ≠ 26 → c ≠ 44 → c ≠ 58 → c ≠ 28 → y10.e c = y1.e c := fun c c1 c2 c3 c4 c5 ↦ by
    rw [f10 c c4, f9 c c4, e8, f7 c c2, f6 c c1, e5, f4 c c4 c5, f3 c c3, e2]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_, ?_, fun c c0 c1 ↦ ?_⟩
  · by_cases e : m = 0
    · subst e
      rw [mul_zero, add_zero, e11, e10, f9 26 (by decide), e9, ldv_zone z0 ez0, e8, e7, v28, v24, f7 tN (by unfold tN; omega),
        f6 tN (by unfold tN; omega), e5, f4 _ (by unfold tN; omega) (by unfold tN; omega),
        f3 _ (by unfold tN; omega), e2, (by simpa using a1 0 (by omega) : y1.e tN = W4m.coeff 0), Nm, coeff_add,
        coeff_C_zero]
    · rw [f11 _ (by unfold tN; omega), fr _ (by unfold tN; omega) (by unfold tN; omega) (by unfold tN; omega)
        (by unfold tN; omega) (by unfold tN; omega), a1 m hm, Nm, coeff_add, coeff_C, if_neg e, add_zero]
  · rw [f11 _ (by unfold tN tZ; omega), fr _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega)
      (by unfold tZ; omega) (by unfold tZ; omega), z1 m hm]
  · rw [f11 24 (by unfold tN; omega), f10 24 (by decide), f9 24 (by decide), e8, f7 24 (by decide), v24]
  · rw [f11 28 (by unfold tN; omega), f10 28 (by decide), f9 28 (by decide), e8, f7 28 (by decide), v28]
  · rw [f11 c (by unfold tN; omega), fr c (by omega) (by omega) (by omega) (by omega) (by omega),
      f1 c c0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

end

section
-- MF

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module MF2 =====
section

/-!
# CN-MATSF phase F, part 2: the eq tables, `Y_k`, `V_15`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

theorem bit_flag {l i : ℕ} (hl : l < 2 ^ 64) (hi : i < 64) :
    XOp.and.eval (XOp.shr.eval (toWord l) (toWord i)) 1 = 0 ↔ l.testBit i = false := by
  rw [shr_toWord hl hi, and_one_toWord (by
    have := Nat.div_le_self l (2 ^ i); omega), bit_eq]
  split <;> simp_all <;> decide

/-- The eq weight `Π_{i<4} (bit i of ℓ ? r_i : 1 + r_i)`. -/
def eqm (r : ℕ → E2) (l : ℕ) : E2 := ∏ i ∈ range 4, if l.testBit i then r i else 1 + r i

/-- `tab[ℓ] := eqm r ℓ`, `r_i` at `base + 8i`. -/
def sEqI (base : ℕ) : Q := forQ 164 4 (.seq (adr 170 base 8 164) (.seq (.ldE 60 170)
  (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
  (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))

def sEq (base tab : ℕ) : Q := forQ 163 16 (.seq (.cstE 58 1 0) (.seq (sEqI base) (.seq (adr 170 tab 2 163) (.stE 170 58))))

/-- The input cells below the zones. -/
def Inp (a : ℕ) : Prop := 256 ≤ a ∧ a + 32 < 8500004096

theorem sEqI_spec (x : QS) {base l : ℕ} (hb : Inp base) (hl : l < 16) (hx : x.i 163 = toWord l) :
    At (fun y ↦ y.e 58 = x.e 58 * eqm (fun i ↦ inE inp (base + 8 * i)) l ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sEqI base) x) := by
  unfold sEqI
  have hB := hb; unfold Inp at hB
  have H := forQ_spec (inp := inp) (r := 164) (n := 4) (b := .seq (adr 170 base 8 164) (.seq (.ldE 60 170)
    (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
    (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 58 = x.e 58 * ∏ i ∈ range j, (if l.testBit i then inE inp (base + 8 * i) else
        1 + inE inp (base + 8 * i)) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero, mul_one], fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := base) (m := 8) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 60 170 i1 (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_opI y2 .shr 172 163 164 (by decide) (by decide)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_setI y3 173 1) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_opI y4 .and 172 172 173 (by decide) (by decide)) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  have hl5 : y2.i 163 = toWord l := by
    rw [i2, f1 163 (by decide) (by decide) (by decide), h3 163 (by decide) (by decide) (by decide) (by decide)
      (by decide), hx]
  have hj5 : y2.i 164 = toWord j := by rw [i2, f1 164 (by decide) (by decide) (by decide), hy]
  have fl : y5.i 172 = XOp.and.eval (XOp.shr.eval (toWord l) (toWord j)) 1 := by
    rw [i5, f4 172 (by decide), i3, i4, hl5, hj5]
  have v60 : y5.e 60 = inE inp (base + 8 * j) := by
    rw [e5, e4, e3, e2, ldv_inp (by unfold Gd; omega) (by unfold Zw; omega) (by unfold Zw; omega),
      show 8 * j + base = base + 8 * j by omega]
  have v58 : y5.e 58 = y.e 58 := by rw [e5, e4, e3, f2 58 (by decide), e1]
  have fe : ∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y5.e c = x.e c := fun c c1 c2 c3 ↦ by
    rw [e5, e4, e3, f2 c c2, e1, h2 c c1 c2 c3]
  have fi : ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y5.i r = x.i r := fun r r1 r2 r3 r4 r5 ↦ by
    rw [f5 r r3, f4 r r4, f3 r r3, i2, f1 r r2 r4 r5, h3 r r1 r2 r3 r4 r5]
  refine F_ite (fun h ↦ sq1 (F_mulE y5 58 58 60) fun y6 ⟨i6, e6, f6⟩ ↦ ?_) fun h ↦ ?_
  · rw [fl, ne_eq, bit_flag (by omega) (by omega)] at h
    refine ⟨?_, fun c c1 c2 c3 ↦ by rw [f6 c c1, fe c c1 c2 c3], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, fi r r1 r2 r3 r4 r5]⟩
    rw [e6, v58, v60, h1, prod_range_succ, if_pos (by simpa using h), mul_assoc]
  · rw [fl, bit_flag (by omega) (by omega)] at h
    refine sq (F_cstE y5 62 1 0) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine sq (F_addE y6 62 62 60) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    refine sq1 (F_mulE y7 58 58 62) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 c3 ↦ by rw [f8 c c1, f7 c c3, f6 c c3, fe c c1 c2 c3], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i8, i7, i6, fi r r1 r2 r3 r4 r5]⟩
    rw [e8, e7, f7 58 (by decide), f6 58 (by decide), f6 60 (by decide), e6, v58, v60, h1, prod_range_succ,
      if_neg (by simp [h]), cst_one, mul_assoc]

theorem sEq_spec (x : QS) {base tab : ℕ} (hb : Inp base) (htab : AZ tab) :
    At (fun y ↦ Arr y tab (eqm (fun i ↦ inE inp (base + 8 * i))) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tab ≤ c ∧ c < tab + 32) → y.e c = x.e c))
      (evalQ inp (sEq base tab) x) := by
  unfold sEq
  have hA := htab; unfold AZ at hA
  have H := forQ_spec (inp := inp) (r := 163) (n := 16)
    (b := .seq (.cstE 58 1 0) (.seq (sEqI base) (.seq (adr 170 tab 2 163) (.stE 170 58))))
    (by simp [wrI, adr, sEqI, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (tab + 2 * m) = eqm (fun i ↦ inE inp (base + 8 * i)) m) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tab ≤ c ∧ c < tab + 32) → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro j hj y hy ⟨h1, h2⟩
  obtain ⟨zj, ej, aj⟩ := az_zw htab hj
  refine sq (F_cstE y 58 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (sEqI_spec y1 hb hj (by rw [i1]; exact hy)) fun y2 ⟨e2, f2, g2⟩ ↦ ?_
  have hy2 : y2.i 163 = toWord j := by
    rw [g2 163 (by decide) (by decide) (by decide) (by decide) (by decide), i1, hy]
  refine sq (F_adr y2 hy2 (d := 170) (base := tab) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq1 (F_stE y3 170 58 i3 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun c c1 c2 c3 c4 ↦ by
    rw [f4 c (by omega), e3, f2 c c1 c2 c3, f1 c c1, h2 c c1 c2 c3 c4]⟩
  by_cases e : m = j
  · subst e; rw [add_comm, e4, e3, e2, e1, cst_one, one_mul]
  · rw [f4 _ (by omega), e3, f2 _ (by omega) (by omega) (by omega), f1 _ (by omega), h1 m (by omega)]

/-! ## `Y_k = Σ_ℓ eq(r_1..4; ℓ) G(xs k, ℓ)` -/

/-- The eq table of `r_1..r_4`. -/ def tE : ℕ := 8500304400
/-- The eq table of `r_5..r_8`. -/ def tE2 : ℕ := 8500304600
/-- `Y_k`. -/ def tY : ℕ := 8500306000


end Lvm6.Whir.PQ.BLD.MQ
end
-- ===== module MF3 =====
section

/-!
# CN-MATSF phase F, part 3: `V_15 = (h(ζ) + Σ_{u<15} eq(r_5..8; u) V_u) / (r_5 r_6 r_7 r_8)`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- A bit test of `rv` at `ri` (flag `172`, scratch `173`). -/
def sBit (rv ri : ℕ) (p q : Q) : Q :=
  .seq (.opI .shr 172 rv ri) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173) (.ite 172 p q)))

/-- The facts of a bit test. -/
def FB (x y : QS) : Prop := y.e = x.e ∧ ∀ r, r ≠ 172 → r ≠ 173 → y.i r = x.i r

theorem F_bit {P : QS → Prop} (x : QS) {rv ri v i : ℕ} {p q : Q} (hv : x.i rv = toWord v) (hi : x.i ri = toWord i)
    (hv' : v < 2 ^ 64) (hi' : i < 64) (h1 : 4 ≤ rv) (h2 : 4 ≤ ri) (h3 : rv ≠ 172) (h4 : ri ≠ 172)
    (hp : ∀ y, FB x y → v.testBit i = true → At P (evalQ inp p y))
    (hq : ∀ y, FB x y → v.testBit i = false → At P (evalQ inp q y)) : At P (evalQ inp (sBit rv ri p q) x) := by
  unfold sBit
  refine sq (F_opI x .shr 172 rv ri h1 h2) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_setI y1 173 1) fun y2 ⟨e2, i2, f2⟩ ↦ ?_
  refine sq (F_opI y2 .and 172 172 173 (by decide) (by decide)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  have fl : y3.i 172 = XOp.and.eval (XOp.shr.eval (toWord v) (toWord i)) 1 := by
    rw [i3, f2 172 (by decide), i1, i2, hv, hi]
  have fb : FB x y3 := ⟨by rw [e3, e2, e1], fun r r1 r2 ↦ by rw [f3 r r1, f2 r r2, f1 r r1]⟩
  refine F_ite (fun h ↦ hp y3 fb ?_) fun h ↦ hq y3 fb ?_
  · rw [fl, ne_eq, bit_flag hv' hi'] at h; simpa using h
  · rwa [fl, bit_flag hv' hi'] at h

/-! ## `γ'_j` -/

/-- `γ'_j` (`j < 6`). -/ def tG : ℕ := 8500304800
/-- `P_k(ζ)` (`k < 6`). -/ def tPk : ℕ := 8500305000

/-- The machine's `γ'_j`. -/
def gM (j : ℕ) : E2 := (∏ v ∈ range 16, (ptM (2 ^ (4 + j)) + ptM v)) * cEm⁻¹

def sGj (j : ℕ) : Q := .seq (.setI 172 (toWord (2 ^ (4 + j)))) (.seq (.ptE 44 172) (.seq (sProd 44 16 46)
  (.seq (.mulE 46 46 40) (.seq (.setI 170 (toWord (tG + 2 * j))) (.stE 170 46)))))

theorem sGj_spec (x : QS) {j : ℕ} (hj : j < 6) (h40 : x.e 40 = cEm⁻¹) :
    At (fun y ↦ y.e (tG + 2 * j) = gM j ∧ (∀ c, c ≠ 44 → c ≠ 46 → c ≠ 58 → c ≠ tG + 2 * j → y.e c = x.e c))
      (evalQ inp (sGj j) x) := by
  unfold sGj
  have hp : 2 ^ (4 + j) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have ha : tG + 2 * j < 2 ^ 64 := by unfold tG; omega
  refine sq (F_setI x 172 _) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ptE y1 44 172 i1 hp) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (sProd_spec y2 (by omega) (by decide) (by decide) (by decide)) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
  refine sq (F_mulE y3 46 46 40) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq (F_setI y4 170 _) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq1 (F_stE y5 170 46 i5 ha (by unfold Zw tG; omega) (by unfold tG; omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine ⟨?_, fun c c1 c2 c3 c4 ↦ by rw [f6 c c4, e5, f4 c c2, f3 c c3 c2, f2 c c1, e1]⟩
  rw [e6, e5, e4, e3, e2, f3 40 (by decide) (by decide), f2 40 (by decide), e1, h40, gM]; rfl

def sGam : Q := .seq (.invE 40 28) (.seq (sGj 0) (.seq (sGj 1) (.seq (sGj 2) (.seq (sGj 3) (.seq (sGj 4) (sGj 5))))))

theorem sGam_spec (x : QS) (h28 : x.e 28 = cEm) :
    At (fun y ↦ (∀ j < 6, y.e (tG + 2 * j) = gM j) ∧
      (∀ c, c ≠ 40 → c ≠ 44 → c ≠ 46 → c ≠ 58 → ¬ (tG ≤ c ∧ c < tG + 12) → y.e c = x.e c))
      (evalQ inp sGam x) := by
  unfold sGam
  refine sq (F_invE x 40 28) fun y0 ⟨i0, e0, f0⟩ ↦ ?_
  rw [h28] at e0
  refine sq (sGj_spec y0 (j := 0) (by omega) e0) fun y1 ⟨a1, f1⟩ ↦ ?_
  have e1 : y1.e 40 = cEm⁻¹ := by rw [f1 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e0]
  refine sq (sGj_spec y1 (j := 1) (by omega) e1) fun y2 ⟨a2, f2⟩ ↦ ?_
  have e2 : y2.e 40 = cEm⁻¹ := by rw [f2 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e1]
  refine sq (sGj_spec y2 (j := 2) (by omega) e2) fun y3 ⟨a3, f3⟩ ↦ ?_
  have e3 : y3.e 40 = cEm⁻¹ := by rw [f3 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e2]
  refine sq (sGj_spec y3 (j := 3) (by omega) e3) fun y4 ⟨a4, f4⟩ ↦ ?_
  have e4 : y4.e 40 = cEm⁻¹ := by rw [f4 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e3]
  refine sq (sGj_spec y4 (j := 4) (by omega) e4) fun y5 ⟨a5, f5⟩ ↦ ?_
  have e5 : y5.e 40 = cEm⁻¹ := by rw [f5 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e4]
  refine sq1 (sGj_spec y5 (j := 5) (by omega) e5) fun y6 ⟨a6, f6⟩ ↦ ⟨fun j hj ↦ ?_, fun c c1 c2 c3 c4 c5 ↦ ?_⟩
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f4 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f3 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f2 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a1]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f4 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f3 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a2]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f4 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a3]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a4]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a5]
    · rw [a6]
  · rw [f6 c c2 c3 c4 (by omega), f5 c c2 c3 c4 (by omega), f4 c c2 c3 c4 (by omega), f3 c c2 c3 c4 (by omega), f2 c c2 c3 c4 (by omega), f1 c c2 c3 c4 (by omega),
      f0 c c1]


/-! ## `P_k(ζ)` -/

/-- The machine's `spanPt k v`. -/
def spanM (k v : ℕ) : E2 := ∑ j ∈ range k, if v.testBit j then gM j else 0

/-- `46 := spanPt k v` (`v` in `163`). -/
def sSpan (k : ℕ) : Q := .seq (.cstE 46 0 0) (forQ 164 k (sBit 163 164
  (.seq (adr 170 tG 2 164) (.seq (.ldE 32 170) (.addE 46 46 32))) (.setI 173 0)))

theorem sSpan_spec (x : QS) {k v : ℕ} (hk : k ≤ 6) (hv : v < 2 ^ 64) (hx : x.i 163 = toWord v)
    (hG : ∀ j < 6, x.e (tG + 2 * j) = gM j) :
    At (fun y ↦ y.e 46 = spanM k v ∧ (∀ c, c ≠ 32 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sSpan k) x) := by
  unfold sSpan
  refine sq (F_cstE x 46 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 164) (n := k) (b := sBit 163 164
    (.seq (adr 170 tG 2 164) (.seq (.ldE 32 170) (.addE 46 46 32))) (.setI 173 0))
    (by simp [wrI, adr, sBit]) (by decide) (by decide) (by omega)
    (fun j y ↦ y.e 46 = spanM j v ∧ (∀ c, c ≠ 32 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    y1 ⟨by rw [e1, spanM, sum_range_zero]; exact cst_zero, fun c c1 c2 ↦ f1 c c2, fun r _ _ _ _ _ ↦ by rw [i1]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  have hv' : y.i 163 = toWord v := by rw [h3 163 (by decide) (by decide) (by decide) (by decide) (by decide), hx]
  refine F_bit y hv' hy hv (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun y0 ⟨b1, b2⟩ hb ↦ ?_) fun y0 ⟨b1, b2⟩ hb ↦ ?_
  · have hy0 : y0.i 164 = toWord j := by rw [b2 164 (by decide) (by decide), hy]
    refine sq (F_adr y0 hy0 (d := 170) (base := tG) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldE y4 32 170 i4 (by unfold tG; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_addE y5 46 46 32) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [f6 c c2, f5 c c1, e4, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, i5, f4 r r2 r4 r5, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, f5 46 (by decide), e5, e4, b1, h1, ldv_zone (by unfold Zw tG; omega) (by unfold tG; omega), e4, b1,
      h2 _ (by unfold tG; omega) (by unfold tG; omega), show 2 * j + tG = tG + 2 * j by omega, hG j (by omega),
      spanM, spanM, sum_range_succ, if_pos hb]
  · refine sq1 (F_setI y0 173 0) fun y6 ⟨e6, i6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [e6, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [f6 r r4, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, b1, h1, spanM, spanM, sum_range_succ, if_neg (by simp [hb]), add_zero]

/-- The machine's `P_k(y)`. -/
def PkM (k : ℕ) (y : E2) : E2 :=
  (∏ v ∈ range (2 ^ k), (y + spanM k v)) * (∏ v ∈ range (2 ^ k), (gM k + spanM k v))⁻¹

def sPkk (k : ℕ) : Q := .seq (.cstE 40 1 0) (.seq (.cstE 42 1 0) (.seq (.setI 170 (toWord (tG + 2 * k)))
  (.seq (.ldE 44 170) (.seq (forQ 163 (2 ^ k) (.seq (sSpan k) (.seq (.addE 32 24 46) (.seq (.mulE 40 40 32)
  (.seq (.addE 32 44 46) (.mulE 42 42 32)))))) (.seq (.invE 42 42) (.seq (.mulE 40 40 42)
  (.seq (.setI 170 (toWord (tPk + 2 * k))) (.stE 170 40))))))))

theorem sPkk_spec (x : QS) {k : ℕ} (hk : k < 6) (hG : ∀ j < 6, x.e (tG + 2 * j) = gM j) :
    At (fun y ↦ y.e (tPk + 2 * k) = PkM k (x.e 24) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → c ≠ tPk + 2 * k → y.e c = x.e c))
      (evalQ inp (sPkk k) x) := by
  unfold sPkk
  have hpk : 2 ^ k ≤ 32 := by
    have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  refine sq (F_cstE x 40 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (F_cstE y1 42 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_setI y2 170 _) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_ldE y3 44 170 i3 (by unfold tG; omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  have v44 : y4.e 44 = gM k := by
    rw [e4, ldv_zone (by unfold Zw tG; omega) (by unfold tG; omega), e3, f2 _ (by unfold tG; omega),
      f1 _ (by unfold tG; omega), hG k hk]
  have H := forQ_spec (inp := inp) (r := 163) (n := 2 ^ k) (b := .seq (sSpan k) (.seq (.addE 32 24 46)
    (.seq (.mulE 40 40 32) (.seq (.addE 32 44 46) (.mulE 42 42 32)))))
    (by simp [wrI, adr, sSpan, sBit, forQ, inc]) (by decide) (by decide) (by omega)
    (fun j y ↦ y.e 40 = ∏ v ∈ range j, (x.e 24 + spanM k v) ∧ y.e 42 = ∏ v ∈ range j, (gM k + spanM k v) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧ y.e 44 = gM k)
    (fun j y w1 w2 h ↦ h) y4 ⟨by rw [f4 40 (by decide), e3, f2 40 (by decide), e1, prod_range_zero]; exact cst_one,
      by rw [f4 42 (by decide), e3, e2, prod_range_zero]; exact cst_one,
      fun c c1 c2 c3 c4 c5 ↦ by rw [f4 c c4, e3, f2 c c3, f1 c c2], v44⟩ ?_
  · refine sq (R := fun y ↦ y.e 40 = ∏ v ∈ range (2 ^ k), (x.e 24 + spanM k v) ∧
      y.e 42 = ∏ v ∈ range (2 ^ k), (gM k + spanM k v) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧ y.e 44 = gM k) H.1
      fun y5 ⟨a5, b5, f5, g5⟩ ↦ ?_
    refine sq (F_invE y5 42 42) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine sq (F_mulE y6 40 40 42) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    refine sq (F_setI y7 170 _) fun y8 ⟨e8, i8, f8⟩ ↦ ?_
    refine sq1 (F_stE y8 170 40 i8 (by unfold tPk; omega) (by unfold Zw tPk; omega) (by unfold tPk; omega))
      fun y9 ⟨i9, e9, f9⟩ ↦ ⟨?_, fun c c1 c2 c3 c4 c5 c6 ↦ ?_⟩
    · rw [e9, e8, e7, f6 40 (by decide), e6, a5, b5, PkM]
    · rw [f9 c c6, e8, f7 c c2, f6 c c3, f5 c c1 c2 c3 c4 c5]
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  have hG' : ∀ j < 6, y.e (tG + 2 * j) = gM j := fun j hj ↦ by
    rw [h3 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega)
      (by unfold tG; omega), hG j hj]
  refine sq (sSpan_spec y (by omega) (by omega) hy hG') fun y1 ⟨a1, f1, _⟩ ↦ ?_
  refine sq (F_addE y1 32 24 46) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 32) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (F_addE y3 32 44 46) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq1 (F_mulE y4 42 42 32) fun y5 ⟨i5, e5, f5⟩ ↦ ⟨?_, ?_, fun c c1 c2 c3 c4 c5 ↦ ?_, ?_⟩
  · rw [f5 40 (by decide), f4 40 (by decide), e3, f2 40 (by decide), e2, f1 40 (by decide) (by decide), a1,
      f1 24 (by decide) (by decide), h1, h3 24 (by decide) (by decide) (by decide) (by decide) (by decide),
      prod_range_succ]
  · rw [e5, f4 42 (by decide), e4, f3 42 (by decide), f3 44 (by decide), f3 46 (by decide), f2 42 (by decide), f2 44 (by decide),
      f2 46 (by decide), a1, f1 42 (by decide) (by decide), f1 44 (by decide) (by decide), h2, h4, prod_range_succ]
  · rw [f5 c c3, f4 c c1, f3 c c2, f2 c c1, f1 c c1 c5, h3 c c1 c2 c3 c4 c5]
  · rw [f5 44 (by decide), f4 44 (by decide), f3 44 (by decide), f2 44 (by decide), f1 44 (by decide) (by decide), h4]

def sPks : Q := .seq (sPkk 0) (.seq (sPkk 1) (.seq (sPkk 2) (.seq (sPkk 3) (.seq (sPkk 4) (sPkk 5)))))

theorem sPks_spec (x : QS) (hG : ∀ j < 6, x.e (tG + 2 * j) = gM j) :
    At (fun y ↦ (∀ k < 6, y.e (tPk + 2 * k) = PkM k (x.e 24)) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y.e c = x.e c))
      (evalQ inp sPks x) := by
  unfold sPks
  have fG : ∀ y : QS, (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) →
      y.e c = x.e c) → ∀ j < 6, y.e (tG + 2 * j) = gM j := fun y h j hj ↦ by
    rw [h _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega)
      (by unfold tG; omega) (by unfold tG tPk; omega), hG j hj]
  refine sq (sPkk_spec x (k := 0) (by omega) hG) fun y1 ⟨a1, f1⟩ ↦ ?_
  have g1 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y1.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ f1 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega)
  have z1 : y1.e 24 = x.e 24 := g1 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y1 (k := 1) (by omega) (fG y1 g1)) fun y2 ⟨a2, f2⟩ ↦ ?_
  have g2 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y2.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f2 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g1 c c1 c2 c3 c4 c5 c6]
  have z2 : y2.e 24 = x.e 24 := g2 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y2 (k := 2) (by omega) (fG y2 g2)) fun y3 ⟨a3, f3⟩ ↦ ?_
  have g3 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y3.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f3 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g2 c c1 c2 c3 c4 c5 c6]
  have z3 : y3.e 24 = x.e 24 := g3 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y3 (k := 3) (by omega) (fG y3 g3)) fun y4 ⟨a4, f4⟩ ↦ ?_
  have g4 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y4.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f4 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g3 c c1 c2 c3 c4 c5 c6]
  have z4 : y4.e 24 = x.e 24 := g4 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y4 (k := 4) (by omega) (fG y4 g4)) fun y5 ⟨a5, f5⟩ ↦ ?_
  have g5 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y5.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f5 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g4 c c1 c2 c3 c4 c5 c6]
  have z5 : y5.e 24 = x.e 24 := g5 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq1 (sPkk_spec y5 (k := 5) (by omega) (fG y5 g5)) fun y6 ⟨a6, f6⟩ ↦ ⟨fun k hk ↦ ?_, fun c c1 c2 c3 c4 c5 c6 ↦ ?_⟩
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f4 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f3 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f2 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a1]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f4 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f3 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a2, z1]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f4 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a3, z2]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a4, z3]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a5, z4]
    · rw [a6, z5]
  · rw [f6 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g5 c c1 c2 c3 c4 c5 c6]


/-! ## `h(ζ)`, the eq sum, `r_5 r_6 r_7 r_8` -/

/-- The machine's `X'_c(ζ)` from the table `P`. -/
def XpM (P : ℕ → E2) (c : ℕ) : E2 := ∏ k ∈ range 6, if c.testBit k then P k else 1

def sXpI : Q := forQ 164 6 (sBit 163 164 (.seq (adr 170 tPk 2 164) (.seq (.ldE 42 170) (.mulE 40 40 42)))
  (.setI 173 0))

theorem sXpI_spec (x : QS) {c : ℕ} {P : ℕ → E2} (hc : c < 35) (hx : x.i 163 = toWord c)
    (hP : ∀ k < 6, x.e (tPk + 2 * k) = P k) :
    At (fun y ↦ y.e 40 = x.e 40 * XpM P c ∧ (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sXpI x) := by
  unfold sXpI
  have H := forQ_spec (inp := inp) (r := 164) (n := 6) (b := sBit 163 164 (.seq (adr 170 tPk 2 164)
    (.seq (.ldE 42 170) (.mulE 40 40 42))) (.setI 173 0))
    (by simp [wrI, adr, sBit]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = x.e 40 * ∏ k ∈ range j, (if c.testBit k then P k else 1) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero, mul_one], fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  have hv' : y.i 163 = toWord c := by rw [h3 163 (by decide) (by decide) (by decide) (by decide) (by decide), hx]
  refine F_bit y hv' hy (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun y0 ⟨b1, b2⟩ hb ↦ ?_) fun y0 ⟨b1, b2⟩ hb ↦ ?_
  · have hy0 : y0.i 164 = toWord j := by rw [b2 164 (by decide) (by decide), hy]
    refine sq (F_adr y0 hy0 (d := 170) (base := tPk) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldE y4 42 170 i4 (by unfold tPk; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_mulE y5 40 40 42) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [f6 c c1, f5 c c2, e4, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, i5, f4 r r2 r4 r5, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, f5 40 (by decide), e5, e4, b1, h1, ldv_zone (by unfold Zw tPk; omega) (by unfold tPk; omega), e4, b1,
      h2 _ (by unfold tPk; omega) (by unfold tPk; omega), show 2 * j + tPk = tPk + 2 * j by omega, hP j (by omega),
      prod_range_succ, if_pos hb, mul_assoc]
  · refine sq1 (F_setI y0 173 0) fun y6 ⟨e6, i6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [e6, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [f6 r r4, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, b1, h1, prod_range_succ, if_neg (by simp [hb]), mul_one]

/-- `h_c` (event `48 + c`). -/
def hM (inp : ℕ → Word) (c : ℕ) : E2 := inE inp (aL + 88 + 2 * c)

def sHat : Q := .seq (.cstE 30 0 0) (forQ 163 35 (.seq (.cstE 40 1 0) (.seq sXpI (.seq (adr 166 (aL + 88) 2 163)
  (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40)))))))

theorem sHat_spec (x : QS) {P : ℕ → E2} (hP : ∀ k < 6, x.e (tPk + 2 * k) = P k) :
    At (fun y ↦ y.e 30 = ∑ c ∈ range 35, XpM P c * hM inp c ∧ (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → y.e c = x.e c))
      (evalQ inp sHat x) := by
  unfold sHat
  refine sq (F_cstE x 30 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := 35) (b := .seq (.cstE 40 1 0) (.seq sXpI
    (.seq (adr 166 (aL + 88) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40))))))
    (by simp [wrI, adr, sXpI, sBit, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = ∑ c ∈ range j, XpM P c * hM inp c ∧ (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [e1, sum_range_zero]; exact cst_zero, fun c c1 c2 c3 ↦ f1 c c1⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2⟩
  refine sq (F_cstE y 40 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have hP2 : ∀ k < 6, y2.e (tPk + 2 * k) = P k := fun k hk ↦ by
    rw [f2 _ (by unfold tPk; omega), h2 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega),
      hP k hk]
  refine sq (sXpI_spec y2 hj (by rw [i2]; exact hy) hP2) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
  have hy3 : y3.i 163 = toWord j := by
    rw [g3 163 (by decide) (by decide) (by decide) (by decide) (by decide), i2, hy]
  refine sq (F_adr y3 hy3 (d := 166) (base := aL + 88) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 166 i4 (by unfold aL; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  refine sq (F_mulE y5 40 40 42) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq1 (F_addE y6 30 30 40) fun y7 ⟨i7, e7, f7⟩ ↦ ⟨?_, fun c c1 c2 c3 ↦ ?_⟩
  · rw [e7, f6 30 (by decide), e6, f5 40 (by decide), f5 30 (by decide), e5, e4, e3, f3 30 (by decide) (by decide),
      f2 30 (by decide), e2, h1, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega),
      cst_one, one_mul, sum_range_succ, hM, show 2 * j + (aL + 88) = aL + 88 + 2 * j by omega]
  · rw [f7 c c1, f6 c c2, f5 c c3, e4, f3 c c2 c3, f2 c c2, h2 c c1 c2 c3]

/-- The `r_5..r_8` (events `19, 23, 27, 31`). -/
def rM (inp : ℕ → Word) (i : ℕ) : E2 := inE inp (aL + 62 + 8 * i)

/-- `V_u` (event `66 + u`). -/
def VM (inp : ℕ → Word) (u : ℕ) : E2 := inE inp (aL + 162 + 2 * u)

def sSV : Q := .seq (sEq (aL + 62) tE2) (forQ 163 15 (.seq (adr 170 tE2 2 163) (.seq (.ldE 40 170)
  (.seq (adr 166 (aL + 162) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40)))))))

theorem sSV_spec (x : QS) :
    At (fun y ↦ y.e 30 = x.e 30 + ∑ u ∈ range 15, eqm (rM inp) u * VM inp u ∧
      (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tE2 ≤ c ∧ c < tE2 + 32) → y.e c = x.e c))
      (evalQ inp sSV x) := by
  unfold sSV
  have hE : AZ tE2 := by unfold AZ tE2; omega
  refine sq (sEq_spec x (base := aL + 62) (by unfold Inp aL; omega) hE) fun y1 ⟨a1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := 15) (b := .seq (adr 170 tE2 2 163) (.seq (.ldE 40 170)
    (.seq (adr 166 (aL + 162) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = x.e 30 + ∑ u ∈ range j, eqm (rM inp) u * VM inp u ∧
      (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tE2 ≤ c ∧ c < tE2 + 32) → y.e c = x.e c) ∧
      Arr y tE2 (eqm (rM inp)))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [sum_range_zero, add_zero, f1 30 (by decide) (by decide) (by decide)
      (by unfold tE2; omega)],
      fun c c1 c2 c3 c4 c5 c6 c7 ↦ f1 c c4 c5 c6 c7, fun m hm ↦ by rw [a1 m hm]; rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2.1⟩
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tE2) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 40 170 i4 (by unfold tE2; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have hy5 : y5.i 163 = toWord j := by rw [i5, f4 163 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y5 hy5 (d := 166) (base := aL + 162) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y6 ⟨e6, i6, f6⟩ ↦ ?_
  refine sq (F_ldE y6 42 166 i6 (by unfold aL; omega)) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_mulE y7 40 40 42) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  refine sq1 (F_addE y8 30 30 40) fun y9 ⟨i9, e9, f9⟩ ↦ ⟨?_, fun c c1 c2 c3 c4 c5 c6 c7 ↦ ?_, fun m hm ↦ ?_⟩
  · rw [e9, f8 30 (by decide), e8, f7 30 (by decide), f7 40 (by decide), e7, e6, f5 30 (by decide), e5, e4, h1,
      ldv_zone (by unfold Zw tE2; omega) (by unfold tE2; omega), e4, show 2 * j + tE2 = tE2 + 2 * j by omega,
      h3 j (by omega), ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega),
      sum_range_succ, VM, add_assoc, show 2 * j + (aL + 162) = aL + 162 + 2 * j by omega]
  · rw [f9 c c1, f8 c c2, f7 c c3, e6, f5 c c2, e4, h2 c c1 c2 c3 c4 c5 c6 c7]
  · rw [f9 _ (by unfold tE2; omega), f8 _ (by unfold tE2; omega), f7 _ (by unfold tE2; omega), e6,
      f5 _ (by unfold tE2; omega), e4, h3 m hm]

def sR58 : Q := .seq (.cstE 40 1 0) (.seq (forQ 164 4 (.seq (adr 170 (aL + 62) 8 164) (.seq (.ldE 42 170)
  (.mulE 40 40 42)))) (.seq (.invE 40 40) (.mulE 30 30 40)))

theorem sR58_spec (x : QS) :
    At (fun y ↦ y.e 30 = x.e 30 * (∏ i ∈ range 4, rM inp i)⁻¹ ∧ (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → y.e c = x.e c))
      (evalQ inp sR58 x) := by
  unfold sR58
  refine sq (F_cstE x 40 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 164) (n := 4) (b := .seq (adr 170 (aL + 62) 8 164) (.seq (.ldE 42 170)
    (.mulE 40 40 42))) (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = ∏ i ∈ range j, rM inp i ∧ (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [e1, prod_range_zero]; exact cst_one, fun c c1 c2 ↦ f1 c c1⟩ ?_
  · refine sq (R := fun y ↦ y.e 40 = ∏ i ∈ range 4, rM inp i ∧ (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c)) H.1
      fun y2 ⟨a2, f2⟩ ↦ ?_
    refine sq (F_invE y2 40 40) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    refine sq1 (F_mulE y3 30 30 40) fun y4 ⟨i4, e4, f4⟩ ↦ ⟨?_, fun c c1 c2 c3 ↦ ?_⟩
    · rw [e4, e3, f3 30 (by decide), a2, f2 30 (by decide) (by decide)]
    · rw [f4 c c1, f3 c c2, f2 c c2 c3]
  rintro j hj y hy ⟨h1, h2⟩
  refine sq (F_adr y hy (d := 170) (base := aL + 62) (m := 8) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 170 i4 (by unfold aL; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  refine sq1 (F_mulE y5 40 40 42) fun y6 ⟨i6, e6, f6⟩ ↦ ⟨?_, fun c c1 c2 ↦ ?_⟩
  · rw [e6, e5, f5 40 (by decide), e4, h1, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega)
      (by unfold Zw aL; omega), prod_range_succ, rM, show 8 * j + (aL + 62) = aL + 62 + 8 * j by omega]
  · rw [f6 c c1, f5 c c2, e4, h2 c c1 c2]

/-- The machine's `V_15`. -/
def V15M (inp : ℕ → Word) (ζ : E2) : E2 :=
  (∑ c ∈ range 35, XpM (fun k ↦ PkM k ζ) c * hM inp c + ∑ u ∈ range 15, eqm (rM inp) u * VM inp u) *
    (∏ i ∈ range 4, rM inp i)⁻¹

def sV15 : Q := .seq sGam (.seq sPks (.seq sHat (.seq sSV sR58)))

/-- SF's prep scratch for `V_15`. -/
def InV (c : ℕ) : Prop := (tG ≤ c ∧ c < tG + 12) ∨ (tPk ≤ c ∧ c < tPk + 12) ∨ (tE2 ≤ c ∧ c < tE2 + 32)

theorem sV15_spec (x : QS) (h28 : x.e 28 = cEm) :
    At (fun y ↦ y.e 30 = V15M inp (x.e 24) ∧ (∀ c, 64 ≤ c → ¬ InV c → y.e c = x.e c)) (evalQ inp sV15 x) := by
  unfold sV15
  refine sq (sGam_spec x h28) fun y1 ⟨a1, f1⟩ ↦ ?_
  refine sq (sPks_spec y1 a1) fun y2 ⟨a2, f2⟩ ↦ ?_
  refine sq (sHat_spec y2 a2) fun y3 ⟨a3, f3⟩ ↦ ?_
  refine sq (sSV_spec y3) fun y4 ⟨a4, f4⟩ ↦ ?_
  refine sq1 (sR58_spec y4) fun y5 ⟨a5, f5⟩ ↦ ⟨?_, fun c c0 c1 ↦ ?_⟩
  · rw [a5, a4, a3, V15M, f1 24 (by decide) (by decide) (by decide) (by decide) (by unfold tG; omega)]
  · unfold InV at c1
    rw [f5 c (by omega) (by omega) (by omega), f4 c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), f3 c (by omega) (by omega) (by omega), f2 c (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), f1 c (by omega) (by omega) (by omega) (by omega) (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

end

section
-- UnpackQ
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Subfield32 Lvm6.Subfield32.Machine
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {inp : ℕ → Word}

def shearQ (g : Shear) : Q :=
  .seq (.setI 173 (toWord g.bit)) (.seq (.opI .shr 174 170 173) (.seq (.opI .and 174 174 cOne)
    (.seq (.setI 173 (toWord g.targets)) (.seq (.opI .mul 174 174 173) (.opI .xor 170 170 174)))))

def decodeQ : List Shear → Q
  | [] => .setI 173 0
  | g :: gs => .seq (shearQ g) (decodeQ gs)

theorem shearQ_val (g : Shear) (x : QS) (hg : g.bit < 64) (n : ℕ) (hn : n < 2^64)
    (hx : x.i 170 = toWord n) : (evalQ inp (shearQ g) x).i 170 = toWord (g.run n) := by
  simp (disch := decide) only [shearQ, evalQ, iv, cOne, Function.update_self,
    Function.update_of_ne, ↓reduceIte, hx]
  exact shear_word g hg n hn

theorem decodeQ_val (gs : List Shear) (hg : ∀ g ∈ gs, g.Good ∧ g.bit < 64)
    (x : QS) (n : ℕ) (hn : n < 2^64) (hx : x.i 170 = toWord n) :
    (evalQ inp (decodeQ gs) x).i 170 = toWord (change gs n) := by
  induction gs generalizing n x with
  | nil => simpa [decodeQ, evalQ, change] using hx
  | cons g gs ih =>
    have hh := hg g (by simp)
    exact ih (fun a h ↦ hg a (by simp [h])) _ _ (g.bounded hh.1 hn) (shearQ_val g x hh.2 n hn hx)

@[simp] theorem decodeQ_wrI (gs : List Shear) (r : ℕ) (h1 : r ≠ 170) (h2 : r ≠ 173) (h3 : r ≠ 174) :
    wrI (decodeQ gs) r = false := by
  induction gs <;> simp_all [decodeQ, shearQ, wrI, Ne.symm h1, Ne.symm h2, Ne.symm h3]

@[simp] theorem decodeQ_wrE (gs : List Shear) (r : ℕ) : wrE (decodeQ gs) r = false := by
  induction gs <;> simp_all [decodeQ, shearQ, wrE]

@[simp] theorem decodeQ_hasSt (gs : List Shear) : hasSt (decodeQ gs) = false := by
  induction gs <;> simp_all [decodeQ, shearQ, hasSt]

def rawAt (inp : ℕ → Word) (q j : ℕ) : ℕ :=
  decode (inp (64*q+wB2+j/2)).toNat / 2^(32*(j%2)) % 2^32
def rawE (inp : ℕ → Word) (q j : ℕ) : E2 := ⟨point (rawAt inp q j),0⟩

def addrQ : Q := .seq (.setI 173 1) (.seq (.opI .shr 167 164 173) (adr2 170 wB2 64 169 1 167))
def halfQ : Q := .seq (.opI .and 173 164 cOne) (.seq (.setI 174 (toWord 32)) (.seq (.opI .mul 173 174 173)
  (.seq (.opI .shr 170 170 173) (.seq (.setI 174 (toWord (2^32-1))) (.opI .and 170 170 174)))))
def rawQ : Q := .seq addrQ (.seq (.ldI 170 170) (.seq (decodeQ gates.reverse) (.seq halfQ (.ptE 36 170))))

theorem halfQ_val (x : QS) {n j : ℕ} (hn : n < 2^64) (hj : j < 128)
    (hx : x.i 170 = toWord n) (hy : x.i 164 = toWord j) :
    (evalQ inp halfQ x).i 170 = toWord (n / 2^(32*(j%2)) % 2^32) := by
  simp (disch := decide) only [halfQ, evalQ, iv, cOne, Function.update_self, Function.update_of_ne,
    ↓reduceIte, hx, hy]
  have he : kval 0 = 1 := rfl
  simp only [Nat.reduceLT, ↓reduceIte, he]
  rw [and_one_toWord (by omega : j < 2^64)]
  change XOp.and.eval (XOp.shr.eval (toWord n) (toWord 32 * toWord (j%2))) _ = _
  rw [toWord_mul, shr_toWord hn (by omega), BLD.and_mask_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem addrQ_val (x : QS) {q j : ℕ} (hj : j < 128) (hq : x.i 169 = toWord q) (hx : x.i 164 = toWord j) :
    (evalQ inp addrQ x).i 170 = toWord (64*q+wB2+j/2) := by
  let y := evalQ inp (.opI .shr 167 164 173) (evalQ inp (.setI 173 1) x)
  have e : y.i 167 = toWord (j/2) := by
    simp (disch := decide) only [y,evalQ,iv,Function.update_self,Function.update_of_ne,↓reduceIte,hx]
    exact shr_toWord (by omega : j < 2^64) (by decide : 1 < 64)
  have e' : y.i 169 = toWord q := by simpa [y,evalQ] using hq
  change (evalQ inp (adr2 170 wB2 64 169 1 167) y).i 170 = _
  simpa only [one_mul] using (F_adr2 (inp:=inp) y e' e (d := 170) (base := wB2) (m1 := 64)
    (m2 := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.1

theorem rawQ_spec (x : QS) {q j : ℕ} (hj : j < 128) (hqp : q < 2^22)
    (hq : x.i 169 = toWord q) (hx : x.i 164 = toWord j) :
    At (fun y ↦ (∀ r, r = 164 ∨ r = 169 → y.i r = x.i r) ∧ y.e 36 = rawE inp q j ∧
      ∀ c, c ≠ 36 → y.e c = x.e c) (evalQ inp rawQ x) := by
  refine ⟨fun r hr ↦ i_of_wrI _ _ (by rcases hr with rfl|rfl <;>
    simp (disch:=decide) [wrI,rawQ,addrQ,adr2,adr,halfQ]), ?_,
    fun c hc ↦ e_of_wrE _ _ (by simp [rawQ,wrE,addrQ,adr2,adr,halfQ,Ne.symm hc])
      (Or.inr (by simp [rawQ,hasSt,addrQ,adr2,adr,halfQ]))⟩
  let a := 64*q+wB2+j/2
  let y := evalQ inp addrQ x
  let z := evalQ inp (.ldI 170 170) y
  let w := evalQ inp (decodeQ gates.reverse) z
  have hy : y.i 170 = toWord a := addrQ_val x hj hq hx
  have hz : z.i 170 = toWord (inp a).toNat := by
    rw [toWord_toNat]
    exact (F_ldI (inp:=inp) y 170 170 hy (by unfold a wB2; omega)).2.1.trans
      (ldw_inp (by unfold Gd a wB2; omega) (by unfold Zw a wB2; omega))
  have hw : w.i 170 = toWord (decode (inp a).toNat) :=
    decodeQ_val _ gatesR_bounded z _ (inp a).isLt hz
  have hwr : w.i 164 = toWord j := by
    rw [show w.i 164 = x.i 164 from i_of_wrI (inp:=inp)
      (.seq addrQ (.seq (.ldI 170 170) (decodeQ gates.reverse))) x
      (by simp (disch:=decide) [addrQ, adr2, adr, wrI])]
    exact hx
  have hn : decode (inp a).toNat < 2^64 := change_bounded (fun g h ↦ (gatesR_bounded g h).1) (inp a).isLt
  have hh : (evalQ inp halfQ w).i 170 = toWord (rawAt inp q j) := halfQ_val w hn hj hw hwr
  exact (F_ptE (inp:=inp) _ 36 170 hh (by unfold rawAt; omega)).2.1

end Lvm6.Whir.PQ.BLD.MQ
end

section
-- Y

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section

/-!
# CN-MATSF phase F, part 2: the eq tables, `Y_k`, `V_15`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

open Lvm6.Subfield32
def Arr7 (y : QS) (ta : ℕ) (t : ℕ → E2) : Prop := ∀ m < 128, y.e (ta + 2 * m) = t m

/-- An array zone: `256` cells inside SF's scratch, even. -/
def AZ7 (ta : ℕ) : Prop := 8500300000 ≤ ta ∧ ta + 256 ≤ 10400000000 ∧ ta % 2 = 0
theorem az7_zw {ta m : ℕ} (h : AZ7 ta) (hm : m < 128) : Zw (ta + 2 * m) ∧ (ta + 2 * m) % 2 = 0 ∧ ta + 2 * m < 2 ^ 64 := by
  unfold AZ7 at h; unfold Zw; omega

def eq7m (r : ℕ → E2) (l : ℕ) : E2 := ∏ i ∈ range 7, if l.testBit i then r i else 1 + r i

/-- `tab[ℓ] := eq7m r ℓ`, `r_i` at `base + 8i`. -/
def sEq7I (base : ℕ) : Q := forQ 164 7 (.seq (adr 170 base 8 164) (.seq (.ldE 60 170)
  (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
  (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))

def sEq7 (base tab : ℕ) : Q := forQ 163 128 (.seq (.cstE 58 1 0) (.seq (sEq7I base) (.seq (adr 170 tab 2 163) (.stE 170 58))))

/-- The input cells below the zones. -/
def Inp7 (a : ℕ) : Prop := 256 ≤ a ∧ a + 56 < 8500004096

theorem sEq7I_spec (x : QS) {base l : ℕ} (hb : Inp7 base) (hl : l < 128) (hx : x.i 163 = toWord l) :
    At (fun y ↦ y.e 58 = x.e 58 * eq7m (fun i ↦ inE inp (base + 8 * i)) l ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sEq7I base) x) := by
  unfold sEq7I
  have hB := hb; unfold Inp7 at hB
  have H := forQ_spec (inp := inp) (r := 164) (n := 7) (b := .seq (adr 170 base 8 164) (.seq (.ldE 60 170)
    (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
    (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 58 = x.e 58 * ∏ i ∈ range j, (if l.testBit i then inE inp (base + 8 * i) else
        1 + inE inp (base + 8 * i)) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero, mul_one], fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := base) (m := 8) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 60 170 i1 (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_opI y2 .shr 172 163 164 (by decide) (by decide)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_setI y3 173 1) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_opI y4 .and 172 172 173 (by decide) (by decide)) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  have hl5 : y2.i 163 = toWord l := by
    rw [i2, f1 163 (by decide) (by decide) (by decide), h3 163 (by decide) (by decide) (by decide) (by decide)
      (by decide), hx]
  have hj5 : y2.i 164 = toWord j := by rw [i2, f1 164 (by decide) (by decide) (by decide), hy]
  have fl : y5.i 172 = XOp.and.eval (XOp.shr.eval (toWord l) (toWord j)) 1 := by
    rw [i5, f4 172 (by decide), i3, i4, hl5, hj5]
  have v60 : y5.e 60 = inE inp (base + 8 * j) := by
    rw [e5, e4, e3, e2, ldv_inp (by unfold Gd; omega) (by unfold Zw; omega) (by unfold Zw; omega),
      show 8 * j + base = base + 8 * j by omega]
  have v58 : y5.e 58 = y.e 58 := by rw [e5, e4, e3, f2 58 (by decide), e1]
  have fe : ∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y5.e c = x.e c := fun c c1 c2 c3 ↦ by
    rw [e5, e4, e3, f2 c c2, e1, h2 c c1 c2 c3]
  have fi : ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y5.i r = x.i r := fun r r1 r2 r3 r4 r5 ↦ by
    rw [f5 r r3, f4 r r4, f3 r r3, i2, f1 r r2 r4 r5, h3 r r1 r2 r3 r4 r5]
  refine F_ite (fun h ↦ sq1 (F_mulE y5 58 58 60) fun y6 ⟨i6, e6, f6⟩ ↦ ?_) fun h ↦ ?_
  · rw [fl, ne_eq, bit_flag (by omega) (by omega)] at h
    refine ⟨?_, fun c c1 c2 c3 ↦ by rw [f6 c c1, fe c c1 c2 c3], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, fi r r1 r2 r3 r4 r5]⟩
    rw [e6, v58, v60, h1, prod_range_succ, if_pos (by simpa using h), mul_assoc]
  · rw [fl, bit_flag (by omega) (by omega)] at h
    refine sq (F_cstE y5 62 1 0) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine sq (F_addE y6 62 62 60) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    refine sq1 (F_mulE y7 58 58 62) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 c3 ↦ by rw [f8 c c1, f7 c c3, f6 c c3, fe c c1 c2 c3], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i8, i7, i6, fi r r1 r2 r3 r4 r5]⟩
    rw [e8, e7, f7 58 (by decide), f6 58 (by decide), f6 60 (by decide), e6, v58, v60, h1, prod_range_succ,
      if_neg (by simp [h]), cst_one, mul_assoc]

theorem sEq7_spec (x : QS) {base tab : ℕ} (hb : Inp7 base) (htab : AZ7 tab) :
    At (fun y ↦ Arr7 y tab (eq7m (fun i ↦ inE inp (base + 8 * i))) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tab ≤ c ∧ c < tab + 256) → y.e c = x.e c))
      (evalQ inp (sEq7 base tab) x) := by
  unfold sEq7
  have hA := htab; unfold AZ7 at hA
  have H := forQ_spec (inp := inp) (r := 163) (n := 128)
    (b := .seq (.cstE 58 1 0) (.seq (sEq7I base) (.seq (adr 170 tab 2 163) (.stE 170 58))))
    (by simp [wrI, adr, sEq7I, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (tab + 2 * m) = eq7m (fun i ↦ inE inp (base + 8 * i)) m) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tab ≤ c ∧ c < tab + 256) → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro j hj y hy ⟨h1, h2⟩
  obtain ⟨zj, ej, aj⟩ := az7_zw htab hj
  refine sq (F_cstE y 58 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (sEq7I_spec y1 hb hj (by rw [i1]; exact hy)) fun y2 ⟨e2, f2, g2⟩ ↦ ?_
  have hy2 : y2.i 163 = toWord j := by
    rw [g2 163 (by decide) (by decide) (by decide) (by decide) (by decide), i1, hy]
  refine sq (F_adr y2 hy2 (d := 170) (base := tab) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq1 (F_stE y3 170 58 i3 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun c c1 c2 c3 c4 ↦ by
    rw [f4 c (by omega), e3, f2 c c1 c2 c3, f1 c c1, h2 c c1 c2 c3 c4]⟩
  by_cases e : m = j
  · subst e; rw [add_comm, e4, e3, e2, e1, cst_one, one_mul]
  · rw [f4 _ (by omega), e3, f2 _ (by omega) (by omega) (by omega), f1 _ (by omega), h1 m (by omega)]

def sRawDot (tab : ℕ) : Q :=
  .seq (.cstE 34 0 0) (forQ 164 128 ( .seq rawQ (.seq (adr 167 tab 2 164) (.seq (.ldE 38 167) (.seq (.mulE 36 36 38) (.addE 34 34 36))))))
theorem sRawDot_spec (st : QS) {tab q : ℕ} (htab : Zw tab ∧ Zw (tab + 255) ∧ tab % 2 = 0)
    (hq : st.i 169 = toWord q) (hq' : q < 2 ^ 22) :
    (evalQ inp (sRawDot tab) st).e 34 = ∑ ℓ ∈ range 128, rawE inp q ℓ * st.e (tab + 2 * ℓ) := by
  rw [sRawDot, ev_seq, ev_cstE]
  have hz := zw_lt htab.1
  have ht : ∀ ℓ < 128, Zw (tab + 2 * ℓ) := fun ℓ hℓ ↦ by unfold Zw at *; omega
  have := forQ_spec (inp := inp) (r := 164) (n := 128)
    (b :=  .seq rawQ (.seq (adr 167 tab 2 164) (.seq (.ldE 38 167) (.seq (.mulE 36 36 38) (.addE 34 34 36)))))
    (by simp (disch:=decide) [wrI,rawQ,addrQ,halfQ,adr,adr2]) (by decide) (by decide) (by decide)
    (fun j x ↦ x.e 34 = ∑ ℓ ∈ range j, rawE inp q ℓ * st.e (tab + 2 * ℓ) ∧ x.i 169 = toWord q ∧
      ∀ ℓ < 128, x.e (tab + 2 * ℓ) = st.e (tab + 2 * ℓ))
    (fun _ _ _ _ h ↦ ⟨h.1, by simp only [setIs_i]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact h.2.1, h.2.2⟩)
    { st with e := Function.update st.e 34 ⟨wK 0, wK 0⟩ } ?_ ?_
  · exact this.1.1
  · dsimp only
    refine ⟨by rw [Function.update_self, sum_range_zero]; exact cst_zero, hq, fun ℓ hℓ ↦ ?_⟩
    rw [Function.update_of_ne (by omega)]
  · rintro j hj x hx ⟨h1, h2, h3⟩

    have a2 : 2 * j + tab < 2 ^ 64 := by omega
    have hz2 : Zw (2 * j + tab) := by rw [show 2 * j + tab = tab + 2 * j by omega]; exact ht j hj
    refine sq (rawQ_spec x hj hq' h2 hx) fun y2 ⟨i2, v2, f2⟩ ↦ ?_
    have hx2 : y2.i 164 = toWord j := by rw [i2 _ (by simp)]; exact hx
    refine sq (F_adr y2 hx2 (d := 167) (base := tab) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y3 ⟨e3, i3, f3⟩ ↦ ?_
    refine sq (F_ldE y3 38 167 i3 a2) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
    refine sq (F_mulE y4 36 36 38) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_addE y5 34 34 36) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have fr : ∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → y6.e c = x.e c := fun c h1 h2 h3 ↦ by
      rw [f6 c h1, f5 c h2, f4 c h3, e3, f2 c h2]
    have v4 : y4.e 38 = st.e (tab + 2 * j) := by
      rw [e4, ldv_zone hz2 (by omega), e3, f2 _ (by omega), show 2 * j + tab = tab + 2 * j by omega, h3 j hj]
    refine ⟨?_, ?_, fun ℓ hℓ ↦ ?_⟩
    · rw [e6, f5 34 (by decide), e5, f4 34 (by decide), f4 36 (by decide), v4, e3, f2 34 (by decide), v2, h1,
        sum_range_succ]
    · rw [i6, i5, i4, f3 169 (by decide) (by decide) (by decide), i2 _ (by simp)]
      exact h2
    · have := ht ℓ hℓ
      have := zw_lt this
      rw [fr _ (by omega) (by omega) (by omega), h3 ℓ hℓ]
theorem sRawDotA (st : QS) {tab q : ℕ} (htab : Zw tab ∧ Zw (tab + 255) ∧ tab % 2 = 0)
    (hq : st.i 169 = toWord q) (hq' : q < 2 ^ 22) :
    At (fun y ↦ y.e 34 = ∑ ℓ ∈ range 128, rawE inp q ℓ * st.e (tab + 2 * ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = st.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = st.i r) (evalQ inp (sRawDot tab) st) :=
  ⟨sRawDot_spec st htab hq hq', fun c h1 h2 h3 ↦ e_of_wrE _ _
      (by simp [rawQ,addrQ,halfQ,sRawDot, forQ, adr, adr2, inc, wrE, Ne.symm h1, Ne.symm h2, Ne.symm h3])
      (Or.inr (by simp [rawQ,addrQ,halfQ,sRawDot, forQ, adr, adr2, inc, hasSt])),
    fun r h1 h2 h3 h4 h5 ↦ i_of_wrI _ _ (by simp [rawQ,addrQ,halfQ,sRawDot, forQ, adr, adr2, inc, wrI, Ne.symm h1, Ne.symm h2,
      Ne.symm h3, Ne.symm h4, Ne.symm h5, decodeQ_wrI _ _ h2 h4 h5])⟩
def sYk : Q := forQ 160 1288 (.seq (adr 166 aXs 1 160) (.seq (.ldI 169 166) (.seq (sRawDot tE)
  (.seq (adr 166 tY 2 160) (.stE 166 34)))))

theorem sYk_spec (x : QS) {E : ℕ → E2} (hq : ∀ k < 1288, QK inp k < 2 ^ 22) (hE : Arr7 x tE E) :
    At (fun y ↦ (∀ k < 1288, y.e (tY + 2 * k) = ∑ ℓ ∈ range 128, rawE inp (QK inp k) ℓ * E ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → ¬ (tY ≤ c ∧ c < tY + 2576) → y.e c = x.e c)) (evalQ inp sYk x) := by
  unfold sYk
  have H := forQ_spec (inp := inp) (r := 160) (n := 1288)
    (b := .seq (adr 166 aXs 1 160) (.seq (.ldI 169 166) (.seq (sRawDot tE) (.seq (adr 166 tY 2 160) (.stE 166 34)))))
    (by simp (disch:=decide) [rawQ,addrQ,halfQ,wrI, adr, sRawDot, forQ, inc, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j, y.e (tY + 2 * k) = ∑ ℓ ∈ range 128, rawE inp (QK inp k) ℓ * E ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → ¬ (tY ≤ c ∧ c < tY + 2576) → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro j hj y hy ⟨h1, h2⟩
  have a2 : 1 * j + aXs < 2 ^ 64 := by unfold aXs; omega
  refine sq (F_adr y hy (d := 166) (base := aXs) (m := 1) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldI y4 169 166 i4 a2) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  have hq5 : y5.i 169 = toWord (QK inp j) := by
    rw [i5, ldw_inp (by unfold Gd aXs; omega) (by unfold Zw aXs; omega), QK, show 1 * j + aXs = aXs + j by omega,
      toWord_toNat]
  have hz : Zw tE ∧ Zw (tE + 255) ∧ tE % 2 = 0 := by unfold Zw tE; omega
  refine sq (sRawDotA y5 hz hq5 (hq j hj)) fun y6 ⟨e6, f6, g6⟩ ↦ ?_
  have hy6 : y6.i 160 = toWord j := by
    rw [g6 160 (by decide) (by decide) (by decide) (by decide) (by decide), f5 160 (by decide),
      f4 160 (by decide) (by decide) (by decide), hy]
  have a3 : 2 * j + tY < 2 ^ 64 := by unfold tY; omega
  refine sq (F_adr y6 hy6 (d := 166) (base := tY) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y8 ⟨e8, i8, f8⟩ ↦ ?_
  refine sq1 (F_stE y8 166 34 i8 a3 (by unfold Zw tY; omega) (by unfold tY; omega)) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
  have v : y6.e 34 = ∑ ℓ ∈ range 128, rawE inp (QK inp j) ℓ * E ℓ := by
    rw [e6]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    have := mem_range.1 hℓ
    rw [e5, e4, h2 _ (by unfold tE; omega) (by unfold tE; omega) (by unfold tE; omega) (by unfold tE tY; omega),
      hE ℓ this]
  refine ⟨fun k hk ↦ ?_, fun c c1 c2 c3 c4 ↦ ?_⟩
  · rw [show tY + 2 * k = 2 * k + tY by omega]
    by_cases e : k = j
    · subst e; rw [e9, e8, v]
    · rw [f9 _ (by omega), e8, f6 _ (by unfold tY; omega) (by unfold tY; omega) (by unfold tY; omega), e5, e4,
        show 2 * k + tY = tY + 2 * k by omega, h1 k (by omega)]
  · rw [f9 _ (by omega), e8, f6 c c1 c2 c3, e5, e4, h2 c c1 c2 c3 c4]

end Lvm6.Whir.PQ.BLD.MQ

end

end

section
-- Fold

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module MF4 =====
section

/-!
# CN-MATSF phase F, part 4: `V(X) = Σ_u V_u X_u` (`X_u` the novel basis)
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- The novel polynomial scratch. -/ def tP : ℕ := 8500305200
/-- `V`'s coefficients. -/ def tV : ℕ := 8500305400

/-- The machine's `W_i`. -/
noncomputable def WiM (i : ℕ) : E2[X] := ∏ v ∈ range (2 ^ i), (X + C (ptM v))

/-- The machine's `W_i(β_i)`. -/
def cBM (i : ℕ) : E2 := ∏ v ∈ range (2 ^ i), (ptM (2 ^ i) + ptM v)

/-- `tP := (X + point v)·tP` for `v < n` (`M = tZ`). -/
def sPW (n : ℕ) : Q := forQ 161 n (.seq (.ptE 48 161) (sSt tP tZ))

/-- The `E2` cells `42..58`. -/
def Rg (c : ℕ) : Prop := 42 ≤ c ∧ c ≤ 58

/-- The `E2` cells `48..56` (the step's). -/
def RgS (c : ℕ) : Prop := 48 ≤ c ∧ c ≤ 56

theorem sPW_spec (x : QS) {n : ℕ} {p : E2[X]} (hn : n ≤ 2 ^ 32) (hP : Arr x tP p.coeff) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP ((∏ v ∈ range n, (X + C (ptM v))) * p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, ¬ RgS c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sPW n) x) := by
  unfold sPW
  have hZ' : AZ tZ := by unfold AZ tZ; omega
  have hP' : AZ tP := by unfold AZ tP; omega
  have H := forQ_spec (inp := inp) (r := 161) (n := n) (b := .seq (.ptE 48 161) (sSt tP tZ))
    (by simp [wrI, sSt, forQ, adr, inc]) (by decide) (by decide) (by omega)
    (fun j y ↦ Arr y tP ((∏ v ∈ range j, (X + C (ptM v)) : E2[X]) * p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, ¬ RgS c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun r e1 e2 e3 e4 e5 e6 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e6]; exact h4 r e1 e2 e3 e4 e5 e6⟩)
    x ⟨by rw [prod_range_zero, one_mul]; exact hP, hZ, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  refine sq (F_ptE y 48 161 hy (by omega)) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have t1 : Arr y1 tP ((∏ v ∈ range j, (X + C (ptM v)) : E2[X]) * p).coeff := fun m hm ↦ by
    rw [f1 _ (by unfold tP; omega), h1 m hm]
  have t2 : Arr y1 tZ (fun _ ↦ 0) := fun m hm ↦ by rw [f1 _ (by unfold tZ; omega), h2 m hm]
  refine sq1 (sSt_spec y1 hP' hZ' (by unfold tP tZ; omega) t1 t2) fun y2 ⟨a3, f3, g3⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, fun r r1 r2 r3 r4 r5 r6 ↦ ?_⟩
  · rw [a3 m hm, e1, prod_range_succ, mul_comm _ (X + C _), mul_assoc, ← step_mul]; rfl
  · rw [f3 _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega)
      (by unfold tP tZ; omega), t2 m hm]
  · unfold RgS at c1
    rw [f3 c (by omega) (by omega) (by omega) (by omega) c2, f1 c (by omega), h3 c (by unfold RgS; omega) c2]
  · rw [g3 r r2 r3 r4 r5 r6, i1, h4 r r1 r2 r3 r4 r5 r6]

/-- Bit `i` of `u` (`162`): `tP := W_i·tP`, `44 := 44·W_i(β_i)`. -/
def sNb (i : ℕ) : Q := .seq (.setI 175 (toWord i)) (sBit 162 175
  (.seq (sPW (2 ^ i)) (.seq (.setI 172 (toWord (2 ^ i))) (.seq (.ptE 46 172) (.seq (sProd 46 (2 ^ i) 42)
    (.mulE 44 44 42))))) (.setI 173 0))

theorem sNb_spec (x : QS) {i u : ℕ} {p : E2[X]} (hi : i < 4) (hu : u < 16) (hx : x.i 162 = toWord u)
    (hP : Arr x tP p.coeff) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP (if u.testBit i then WiM i * p else p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      y.e 44 = x.e 44 * (if u.testBit i then cBM i else 1) ∧
      (∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162) (evalQ inp (sNb i) x) := by
  unfold sNb
  have hpi : 2 ^ i ≤ 8 := by
    have : 2 ^ i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  refine sq (F_setI x 175 (toWord i)) fun y0 ⟨e0, i0, f0⟩ ↦ ?_
  have hu0 : y0.i 162 = toWord u := by rw [f0 162 (by decide), hx]
  refine F_bit y0 hu0 i0 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun y1 ⟨b1, b2⟩ hb ↦ ?_) fun y1 ⟨b1, b2⟩ hb ↦ ?_
  · have hP1 : Arr y1 tP p.coeff := fun m hm ↦ by rw [b1, e0, hP m hm]
    have hZ1 : Arr y1 tZ (fun _ ↦ 0) := fun m hm ↦ by rw [b1, e0, hZ m hm]
    refine sq (sPW_spec y1 (by omega) hP1 hZ1) fun y2 ⟨a2, z2, f2, g2⟩ ↦ ?_
    refine sq (F_setI y2 172 _) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
    refine sq (F_ptE y3 46 172 i3 (by omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
    refine sq (sProd_spec y4 (by omega) (by decide) (by decide) (by decide)) fun y5 ⟨e5, f5, g5⟩ ↦ ?_
    refine sq1 (F_mulE y5 44 44 42) fun y6 ⟨i6, e6, f6⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · rw [f6 _ (by unfold tP; omega), f5 _ (by unfold tP; omega) (by unfold tP; omega), f4 _ (by unfold tP; omega),
        e3, a2 m hm, if_pos hb]; rfl
    · rw [f6 _ (by unfold tZ; omega), f5 _ (by unfold tZ; omega) (by unfold tZ; omega), f4 _ (by unfold tZ; omega),
        e3, z2 m hm]
    · rw [e6, e5, f5 44 (by decide) (by decide), f4 44 (by decide), e4, e3,
        f2 44 (by unfold RgS; omega) (by unfold tP; omega), b1, e0, if_pos hb, cBM]; rfl
    · unfold Rg at c1
      rw [f6 c (by omega), f5 c (by omega) (by omega), f4 c (by omega), e3, f2 c (by unfold RgS; omega) c2, b1, e0]
    · rw [i6, g5 162 (by decide) (by decide), i4, f3 162 (by decide),
        g2 162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), b2 162 (by decide) (by decide),
        f0 162 (by decide)]
  · refine sq1 (F_setI y1 173 0) fun y6 ⟨e6, i6, f6⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · rw [e6, b1, e0, if_neg (by simp [hb]), hP m hm]
    · rw [e6, b1, e0, hZ m hm]
    · rw [e6, b1, e0, if_neg (by simp [hb]), mul_one]
    · rw [e6, b1, e0]
    · rw [f6 162 (by decide), b2 162 (by decide) (by decide), f0 162 (by decide)]


theorem sNb_spec' (x : QS) {i u : ℕ} {p : E2[X]} (hi : i < 4) (hu : u < 16) (hx : x.i 162 = toWord u)
    (hP : Arr x tP p.coeff) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP ((if u.testBit i then WiM i else 1) * p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      y.e 44 = (if u.testBit i then cBM i else 1) * x.e 44 ∧
      (∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162) (evalQ inp (sNb i) x) := by
  refine sq1 (sNb_spec x hi hu hx hP hZ) fun y ⟨a, b, c, d, e⟩ ↦ ⟨fun m hm ↦ ?_, b, ?_, d, e⟩
  · rw [a m hm]; split_ifs <;> simp
  · rw [c, mul_comm]

/-- `tV += w·tP` (`w` in `44`). -/
def sAcV : Q := forQ 164 16 (.seq (adr 170 tP 2 164) (.seq (.ldE 40 170) (.seq (.mulE 40 40 44)
  (.seq (adr 167 tV 2 164) (.seq (.ldE 42 167) (.seq (.addE 42 42 40) (.stE 167 42)))))))

theorem sAcV_spec (x : QS) {a P : ℕ → E2} (hV : Arr x tV a) (hP : Arr x tP P) :
    At (fun y ↦ Arr y tV (fun m ↦ a m + x.e 44 * P m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162)
      (evalQ inp sAcV x) := by
  unfold sAcV
  have H := forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 tP 2 164) (.seq (.ldE 40 170)
    (.seq (.mulE 40 40 44) (.seq (adr 167 tV 2 164) (.seq (.ldE 42 167) (.seq (.addE 42 42 40) (.stE 167 42)))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16, y.e (tV + 2 * m) = if m < j then a m + x.e 44 * P m else a m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m hm ↦ by rw [if_neg (by omega), hV m hm], fun _ _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm, if_pos hm], H.1.2⟩
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tP) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tP; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 44) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  have hy3 : y3.i 164 = toWord j := by rw [i3, i2, f1 164 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y3 hy3 (d := 167) (base := tV) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 167 i4 (by unfold tV; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  refine sq (F_addE y5 42 42 40) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  have hy6 : y6.i 167 = toWord (2 * j + tV) := by rw [i6, i5]; exact i4
  refine sq1 (F_stE y6 167 42 hy6 (by unfold tV; omega) (by unfold Zw tV; omega)
    (by unfold tV; omega)) fun y7 ⟨i7, e7, f7⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 c3 ↦ ?_, ?_⟩
  · by_cases e : m = j
    · subst e
      have v40 : y5.e 40 = P m * x.e 44 := by
        rw [f5 40 (by decide), e4, e3, e2, ldv_zone (by unfold Zw tP; omega) (by unfold tP; omega), f2 44 (by decide),
          e1, add_comm (2 * m), h2 _ (by unfold tP; omega) (by unfold tP; omega) (by unfold tP tV; omega),
          h2 44 (by decide) (by decide) (by unfold tV; omega), hP m hm]
      have v42 : y5.e 42 = a m := by
        rw [e5, ldv_zone (by unfold Zw tV; omega) (by unfold tV; omega), e4, f3 _ (by unfold tV; omega),
          f2 _ (by unfold tV; omega), e1, add_comm (2 * m), h1 m hm, if_neg (by omega)]
      rw [add_comm, e7, e6, v40, v42, if_pos (by omega), mul_comm (P m)]
    · rw [f7 _ (by omega), f6 _ (by unfold tV; omega), f5 _ (by unfold tV; omega), e4, f3 _ (by unfold tV; omega),
        f2 _ (by unfold tV; omega), e1, h1 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [f7 c (by omega), f6 c c2, f5 c c2, e4, f3 c c1, f2 c c1, e1, h2 c c1 c2 c3]
  · rw [i7, i6, i5, f4 162 (by decide) (by decide) (by decide), i3, i2, f1 162 (by decide) (by decide) (by decide), h3]

theorem F_iteS {P : QS → Prop} {r : ℕ} {p q t : Q} {x : QS} (h1 : x.i r ≠ 0 → At P (evalQ inp (.seq p t) x))
    (h2 : x.i r = 0 → At P (evalQ inp (.seq q t) x)) : At P (evalQ inp (.seq (.ite r p q) t) x) := by
  unfold At at *; rw [ev_seq, ev_ite]; split
  · exact h2 ‹_›
  · exact h1 ‹_›

theorem sqL {P : QS → Prop} {a b t : Q} {x : QS} (h : At P (evalQ inp (.seq a (.seq b t)) x)) :
    At P (evalQ inp (.seq (.seq a b) t) x) := h

/-- The machine's novel polynomial `X_u` (up to its scalar). -/
noncomputable def NovM (u : ℕ) : E2[X] := ∏ i ∈ range 4, if u.testBit i then WiM i else 1

/-- The machine's scalar `Π_{bits} W_i(β_i)⁻¹`. -/
def scM (u : ℕ) : E2 := (∏ i ∈ range 4, if u.testBit i then cBM i else 1)⁻¹

/-- The machine's `V_u`. -/
def VuM (inp : ℕ → Word) (v15 : E2) (u : ℕ) : E2 := if u = 15 then v15 else VM inp u

def sVu : Q := .seq (sOneA tP) (.seq (.cstE 44 1 0) (.seq (sNb 0) (.seq (sNb 1) (.seq (sNb 2) (.seq (sNb 3)
  (.seq (.invE 44 44) (.seq (.setI 172 15) (.seq (.opI .xor 165 162 172)
  (.seq (.ite 165 (.seq (adr 166 (aL + 162) 2 162) (.ldE 46 166)) (.movE 46 30))
  (.seq (.mulE 44 44 46) sAcV))))))))))

theorem prod4 (g : ℕ → E2[X]) (p : E2[X]) : g 3 * (g 2 * (g 1 * (g 0 * p))) = (∏ i ∈ range 4, g i) * p := by
  simp only [prod_range_succ, prod_range_zero]; ring

theorem prod4' (g : ℕ → E2) (p : E2) : g 3 * (g 2 * (g 1 * (g 0 * p))) = (∏ i ∈ range 4, g i) * p := by
  simp only [prod_range_succ, prod_range_zero]; ring

theorem sVu_spec (x : QS) {u : ℕ} {A : E2[X]} (hu : u < 16) (hx : x.i 162 = toWord u) (hV : Arr x tV A.coeff)
    (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tV (A + C (VuM inp (x.e 30) u * scM u) * NovM u).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧
      y.e 30 = x.e 30 ∧ y.i 162 = x.i 162) (evalQ inp sVu x) := by
  unfold sVu
  have hP' : AZ tP := by unfold AZ tP; omega
  refine sq (sOneA_spec x hP') fun y1 ⟨a1, f1, g1⟩ ↦ ?_
  refine sq (F_cstE y1 44 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have hu2 : y2.i 162 = toWord u := by
    rw [i2, g1 162 (by decide) (by decide) (by decide) (by decide), hx]
  have P2 : Arr y2 tP (1 : E2[X]).coeff := fun m hm ↦ by
    rw [f2 _ (by unfold tP; omega), a1 m hm, coeff_one]
  have Z2 : Arr y2 tZ (fun _ ↦ 0) := fun m hm ↦ by
    rw [f2 _ (by unfold tZ; omega), f1 _ (by unfold tZ; omega) (by unfold tZ tP; omega), hZ m hm]
  refine sq (sNb_spec' y2 (i := 0) (by omega) hu hu2 P2 Z2) fun y3 ⟨P3, Z3, c3, f3, g3⟩ ↦ ?_
  refine sq (sNb_spec' y3 (i := 1) (by omega) hu (g3.trans hu2) P3 Z3) fun y4 ⟨P4, Z4, c4, f4, g4⟩ ↦ ?_
  refine sq (sNb_spec' y4 (i := 2) (by omega) hu (g4.trans (g3.trans hu2)) P4 Z4) fun y5 ⟨P5, Z5, c5, f5, g5⟩ ↦ ?_
  refine sq (sNb_spec' y5 (i := 3) (by omega) hu (g5.trans (g4.trans (g3.trans hu2))) P5 Z5)
    fun y6 ⟨P6, Z6, c6, f6, g6⟩ ↦ ?_
  have fr6 : ∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → y6.e c = y2.e c := fun c h1 h2 ↦ by
    rw [f6 c h1 h2, f5 c h1 h2, f4 c h1 h2, f3 c h1 h2]
  refine sq (F_invE y6 44 44) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_setI y7 172 15) fun y8 ⟨e8, i8, f8⟩ ↦ ?_
  refine sq (F_opI y8 .xor 165 162 172 (by decide) (by decide)) fun y9 ⟨e9, i9, f9⟩ ↦ ?_
  have hu9 : y9.i 165 = XOp.xor.eval (toWord u) (toWord 15) := by
    rw [i9, i8, f8 162 (by decide), i7, g6, g5, g4, g3, hu2]; rfl
  have x30 : y9.e 30 = x.e 30 := by
    rw [e9, e8, f7 30 (by decide), fr6 30 (by unfold Rg; omega) (by unfold tP; omega), f2 30 (by decide),
      f1 30 (by decide) (by unfold tP; omega)]
  have w9 : y9.e 44 = scM u := by
    rw [e9, e8, e7, c6, c5, c4, c3, e2, cst_one, scM]; simp only [prod_range_succ, prod_range_zero]; ring
  have P9 : Arr y9 tP (NovM u).coeff := fun m hm ↦ by
    have : ((if u.testBit 3 then WiM 3 else 1) * ((if u.testBit 2 then WiM 2 else 1) *
        ((if u.testBit 1 then WiM 1 else 1) * ((if u.testBit 0 then WiM 0 else 1) * 1))) : E2[X]) = NovM u := by
      simp only [NovM, prod_range_succ, prod_range_zero]; ring
    rw [e9, e8, f7 _ (by unfold tP; omega), P6 m hm, this]
  have V9 : Arr y9 tV A.coeff := fun m hm ↦ by
    rw [e9, e8, f7 _ (by unfold tV; omega), fr6 _ (by unfold Rg tV; omega) (by unfold tP tV; omega),
      f2 _ (by unfold tV; omega), f1 _ (by unfold tV; omega) (by unfold tP tV; omega), hV m hm]
  have fr9 : ∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → c ≠ 58 → y9.e c = x.e c := fun c h1 h2 h3 ↦ by
    rw [e9, e8, f7 c (by unfold Rg at h1; omega), fr6 c h1 h2, f2 c (by unfold Rg at h1; omega), f1 c h3 h2]
  have k : ∀ y10 : QS, (∀ c, c ≠ 46 → y10.e c = y9.e c) → y10.e 46 = VuM inp (x.e 30) u → y10.i 162 = y9.i 162 →
      At (fun y ↦ Arr y tV (A + C (VuM inp (x.e 30) u * scM u) * NovM u).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧
      y.e 30 = x.e 30 ∧ y.i 162 = x.i 162) (evalQ inp (.seq (.mulE 44 44 46) sAcV) y10) := fun y10 f10 v10 g10 ↦ by
    refine sq (F_mulE y10 44 44 46) fun y11 ⟨i11, e11, f11⟩ ↦ ?_
    have V11 : Arr y11 tV A.coeff := fun m hm ↦ by
      rw [f11 _ (by unfold tV; omega), f10 _ (by unfold tV; omega), V9 m hm]
    have P11 : Arr y11 tP (NovM u).coeff := fun m hm ↦ by
      rw [f11 _ (by unfold tP; omega), f10 _ (by unfold tP; omega), P9 m hm]
    refine sq1 (sAcV_spec y11 V11 P11) fun y12 ⟨a12, f12, g12⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_,
      fun c c0 c1 c2 ↦ ?_, ?_, ?_⟩
    · rw [a12 m hm, e11, v10, f10 44 (by decide), w9, coeff_add, coeff_C_mul, mul_comm (scM u)]
    · rw [f12 _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ tV; omega), f11 _ (by unfold tZ; omega),
        f10 _ (by unfold tZ; omega), e9, e8, f7 _ (by unfold tZ; omega), Z6 m hm]
    · rw [f12 c (by omega) (by omega) c2, f11 c (by omega), f10 c (by omega),
        fr9 c (by unfold Rg; omega) c1 (by omega)]
    · rw [f12 30 (by decide) (by decide) (by unfold tV; omega), f11 30 (by decide), f10 30 (by decide), x30]
    · rw [g12, i11, g10, f9 162 (by decide), f8 162 (by decide), i7, g6, g5, g4, g3, hu2, hx]
  refine F_iteS (fun h ↦ ?_) fun h ↦ ?_
  · rw [hu9, ne_eq, xor_ne (by omega) (by omega)] at h
    refine sqL (sq (F_adr y9 (j := u) (d := 166) (base := aL + 162) (m := 2) (by
      rw [f9 162 (by decide), f8 162 (by decide), i7, g6, g5, g4, g3, hu2]) (by decide) (by decide) (by decide)
      (by decide)) fun y10 ⟨e10, i10, f10⟩ ↦ ?_)
    refine sq (F_ldE y10 46 166 i10 (by unfold aL; omega)) fun y11 ⟨i11, e11, f11⟩ ↦ k y11 (fun c hc ↦ by
      rw [f11 c hc, e10]) ?_ (by rw [i11, f10 162 (by decide) (by decide) (by decide)])
    rw [e11, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega), VuM, if_neg h, VM,
      show 2 * u + (aL + 162) = aL + 162 + 2 * u by omega]
  · rw [hu9, xor_ne (by omega) (by omega)] at h
    refine sq (F_movE y9 46 30) fun y10 ⟨i10, e10, f10⟩ ↦ k y10 f10 ?_ (by rw [i10])
    rw [e10, x30, VuM, if_pos h]


/-- The machine's `V(X)`. -/
noncomputable def VcM (inp : ℕ → Word) (v15 : E2) : E2[X] :=
  ∑ u ∈ range 16, C (VuM inp v15 u * scM u) * NovM u

def sVc : Q := .seq (sZero tV) (forQ 162 16 sVu)

theorem sVc_spec (x : QS) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tV (VcM inp (x.e 30)).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c)) (evalQ inp sVc x) := by
  unfold sVc
  have hV' : AZ tV := by unfold AZ tV; omega
  refine sq (sZero_spec x hV') fun y1 ⟨a1, f1, _⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := sVu)
    (by simp [wrI, sVu, sOneA, sZero, sNb, sBit, sPW, sSt, sProd, sAcV, forQ, adr, inc]) (by decide) (by decide)
    (by decide)
    (fun j y ↦ Arr y tV (∑ u ∈ range j, C (VuM inp (x.e 30) u * scM u) * NovM u).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧ y.e 30 = x.e 30)
    (fun j y w1 w2 h ↦ h) y1 ⟨fun m hm ↦ by rw [a1 m hm, sum_range_zero, coeff_zero],
      fun m hm ↦ by rw [f1 _ (by unfold tZ; omega) (by unfold tZ tV; omega), hZ m hm],
      fun c c0 c1 c2 ↦ f1 c (by omega) c2, f1 30 (by decide) (by unfold tV; omega)⟩ ?_
  · exact ⟨H.1.1, H.1.2.1, H.1.2.2.1⟩
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  refine sq1 (sVu_spec y hj hy h1 h2) fun z ⟨a, b, c, d, _⟩ ↦ ⟨fun m hm ↦ ?_, b, fun c' c0 c1 c2 ↦ ?_, ?_⟩
  · rw [a m hm, h4, sum_range_succ]
  · rw [c c' c0 c1 c2, h3 c' c0 c1 c2]
  · rw [d, h4]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF5 =====
section

/-!
# CN-MATSF phase F, part 5: the residues `L_k = (w_k Π_{k'≠k} (X − X_k')) mod N`, `T_k = Y_k L_k`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- The residue. -/ def tR : ℕ := 8500305600
/-- `T_k[m]` at `tT + 32k + 2m`. -/ def tT : ℕ := 8500310000

theorem mod_deg (z : E2) (p : E2[X]) : (p %ₘ Nz z).natDegree < 16 := by
  have := natDegree_modByMonic_lt p (Nz_monic z) (fun h ↦ by
    have := natDegree_Nz z; rw [h, natDegree_one] at this; omega)
  rwa [natDegree_Nz] at this

theorem C_mod (z w : E2) : (C w) %ₘ Nz z = C w := by
  rw [(modByMonic_eq_self_iff (Nz_monic z)).2]
  rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
  exact (degree_C_le).trans_lt (by exact_mod_cast (show (0 : ℕ) < 16 by omega))

theorem prod_stepP (f : ℕ → E2[X]) (k j : ℕ) : ∏ k' ∈ (range (j + 1)).erase k, f k' =
    if j = k then ∏ k' ∈ (range j).erase k, f k' else f j * ∏ k' ∈ (range j).erase k, f k' := by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [erase_insert_eq_erase]
  · rename_i h
    rw [erase_insert_of_ne h, prod_insert (by simp)]

/-- The residue after `j` factors. -/
noncomputable def Rj (inp : ℕ → Word) (z : E2) (k j : ℕ) : E2[X] :=
  (C (WK inp k) * ∏ k' ∈ (range j).erase k, (X - C (XK inp k'))) %ₘ Nz z

def sRk : Q := forQ 161 1288 (.seq (.opI .xor 165 160 161)
  (.ite 165 (.seq (adr 166 aX 1 161) (.seq (.ldK 48 166) (sSt tR tN))) (.setI 173 0)))

theorem sRk_spec (x : QS) {k : ℕ} {z : E2} (hk : k < 1288) (hx : x.i 160 = toWord k) (hN : Arr x tN (Nz z).coeff)
    (hR : Arr x tR (Rj inp z k 0).coeff) :
    At (fun y ↦ Arr y tR (Rj inp z k 1288).coeff ∧
      (∀ c, ¬ RgS c → ¬ (tR ≤ c ∧ c < tR + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160) (evalQ inp sRk x) := by
  unfold sRk
  have hR' : AZ tR := by unfold AZ tR; omega
  have hN' : AZ tN := by unfold AZ tN; omega
  have H := forQ_spec (inp := inp) (r := 161) (n := 1288) (b := .seq (.opI .xor 165 160 161)
    (.ite 165 (.seq (adr 166 aX 1 161) (.seq (.ldK 48 166) (sSt tR tN))) (.setI 173 0)))
    (by simp [wrI, adr, sSt, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tR (Rj inp z k j).coeff ∧
      (∀ c, ¬ RgS c → ¬ (tR ≤ c ∧ c < tR + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨hR, fun _ _ _ ↦ rfl, rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_opI y .xor 165 160 161 (by decide) (by decide)) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  have fl : y1.i 165 = XOp.xor.eval (toWord k) (toWord j) := by rw [i1, h3, hx, hy]
  refine F_ite (fun h ↦ ?_) fun h ↦ ?_
  · rw [fl, ne_eq, xor_ne (by omega) (by omega)] at h
    have a2 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
    refine sq (F_adr y1 (j := j) (d := 166) (base := aX) (m := 1) (by rw [f1 161 (by decide)]; exact hy)
      (by decide) (by decide) (by decide) (by decide)) fun y2 ⟨e2, i2, f2⟩ ↦ ?_
    refine sq (F_ldK y2 48 166 i2 a2) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    have R3 : Arr y3 tR (Rj inp z k j).coeff := fun m hm ↦ by
      rw [f3 _ (by unfold tR; omega), e2, e1, h1 m hm]
    have N3 : Arr y3 tN (Nz z).coeff := fun m hm ↦ by
      rw [f3 _ (by unfold tN; omega), e2, e1, h2 _ (by unfold RgS tN; omega) (by unfold tN tR; omega), hN m hm]
    refine sq1 (sSt_spec y3 hR' hN' (by unfold tR tN; omega) R3 N3) fun y4 ⟨a4, f4, g4⟩ ↦
      ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · have hd : (Rj inp z k j).natDegree < 16 := mod_deg z _
      rw [a4 m hm, e3, ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), ← step_mod z _ hd,
        Rj, Rj, mul_modByMonic_right, prod_stepP, if_neg (Ne.symm h), show 1 * j + aX = aX + j by omega]
      rw [mul_left_comm]; rfl
    · unfold RgS at c1
      rw [f4 c (by omega) (by omega) (by omega) (by omega) c2, f3 c (by omega), e2, e1, h2 c (by unfold RgS; omega) c2]
    · rw [g4 160 (by decide) (by decide) (by decide) (by decide) (by decide), i3,
        f2 160 (by decide) (by decide) (by decide), f1 160 (by decide), h3]
  · rw [fl, xor_ne (by omega) (by omega)] at h
    refine sq1 (F_setI y1 173 0) fun y2 ⟨e2, i2, f2⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · rw [e2, e1, h1 m hm, Rj, Rj, prod_stepP, if_pos h.symm]
    · rw [e2, e1, h2 c c1 c2]
    · rw [f2 160 (by decide), f1 160 (by decide), h3]


/-- `T_k[m] := Y_k·R[m]`. -/
def sTk : Q := forQ 162 16 (.seq (adr 170 tR 2 162) (.seq (.ldE 40 170) (.seq (.mulE 40 40 44)
  (.seq (adr2 167 tT 32 160 2 162) (.stE 167 40)))))

theorem sTk_spec (x : QS) {k : ℕ} {R : ℕ → E2} (hk : k < 1288) (hx : x.i 160 = toWord k) (hR : Arr x tR R) :
    At (fun y ↦ (∀ m < 16, y.e (tT + 32 * k + 2 * m) = x.e 44 * R m) ∧
      (∀ c, c ≠ 40 → ¬ (tT + 32 * k ≤ c ∧ c < tT + 32 * k + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160)
      (evalQ inp sTk x) := by
  unfold sTk
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := .seq (adr 170 tR 2 162) (.seq (.ldE 40 170)
    (.seq (.mulE 40 40 44) (.seq (adr2 167 tT 32 160 2 162) (.stE 167 40)))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (tT + 32 * k + 2 * m) = x.e 44 * R m) ∧
      (∀ c, c ≠ 40 → ¬ (tT + 32 * k ≤ c ∧ c < tT + 32 * k + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tR) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tR; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 44) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  have k3 : y3.i 160 = toWord k := by rw [i3, i2, f1 160 (by decide) (by decide) (by decide), h3, hx]
  have j3 : y3.i 162 = toWord j := by rw [i3, i2, f1 162 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr2 y3 k3 j3 (d := 167) (base := tT) (m1 := 32) (m2 := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq1 (F_stE y4 167 40 i4 (by unfold tT; omega) (by unfold Zw tT; omega) (by unfold tT; omega))
    fun y5 ⟨i5, e5, f5⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, ?_⟩
  · by_cases e : m = j
    · subst e
      rw [show tT + 32 * k + 2 * m = 32 * k + tT + 2 * m by omega, e5, e4, e3, e2, f2 44 (by decide), e1,
        ldv_zone (by unfold Zw tR; omega) (by unfold tR; omega), e1, show 2 * m + tR = tR + 2 * m by omega,
        h2 _ (by unfold tR; omega) (by unfold tR tT; omega), hR m hj, h2 44 (by decide) (by unfold tT; omega),
        mul_comm]
    · rw [f5 _ (by omega), e4, f3 _ (by unfold tT; omega), f2 _ (by unfold tT; omega), e1, h1 m (by omega)]
  · rw [f5 c (by omega), e4, f3 c c1, f2 c c1, e1, h2 c c1 c2]
  · rw [i5, f4 160 (by decide) (by decide) (by decide), i3, i2, f1 160 (by decide) (by decide) (by decide), h3]

def sMk : Q := .seq (sZero tR) (.seq (adr 166 aW 1 160) (.seq (.ldK 58 166) (.seq (.setI 170 (toWord tR))
  (.seq (.stE 170 58) (.seq sRk (.seq (adr 166 tY 2 160) (.seq (.ldE 44 166) sTk)))))))

theorem sMk_spec (x : QS) {k : ℕ} {z : E2} {Y : ℕ → E2} (hk : k < 1288) (hx : x.i 160 = toWord k)
    (hN : Arr x tN (Nz z).coeff) (hY : x.e (tY + 2 * k) = Y k) :
    At (fun y ↦ (∀ m < 16, y.e (tT + 32 * k + 2 * m) = Y k * (Rj inp z k 1288).coeff m) ∧
      (∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → ¬ (tT + 32 * k ≤ c ∧ c < tT + 32 * k + 32) → y.e c = x.e c) ∧
      y.i 160 = x.i 160) (evalQ inp sMk x) := by
  unfold sMk
  have hR' : AZ tR := by unfold AZ tR; omega
  refine sq (sZero_spec x hR') fun y1 ⟨a1, f1, g1⟩ ↦ ?_
  have k1 : y1.i 160 = toWord k := by rw [g1 160 (by decide) (by decide) (by decide) (by decide), hx]
  have a2 : 1 * k + aW < 2 ^ 64 := by unfold aW; omega
  refine sq (F_adr y1 k1 (d := 166) (base := aW) (m := 1) (by decide) (by decide) (by decide) (by decide))
    fun y2 ⟨e2, i2, f2⟩ ↦ ?_
  refine sq (F_ldK y2 58 166 i2 a2) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (F_setI y3 170 (toWord tR)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_stE y4 170 58 (a := tR) i4 (by unfold tR; omega) (by unfold Zw tR; omega) (by unfold tR; omega))
    fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have k5 : y5.i 160 = toWord k := by
    rw [i5, f4 160 (by decide), i3, f2 160 (by decide) (by decide) (by decide), k1]
  have N5 : Arr y5 tN (Nz z).coeff := fun m hm ↦ by
    rw [f5 _ (by unfold tN tR; omega), e4, f3 _ (by unfold tN; omega), e2, f1 _ (by unfold tN; omega)
      (by unfold tN tR; omega), hN m hm]
  have R5 : Arr y5 tR (Rj inp z k 0).coeff := fun m hm ↦ by
    rw [Rj, Finset.range_zero, erase_empty, prod_empty, mul_one, C_mod, coeff_C]
    by_cases e : m = 0
    · subst e; rw [if_pos rfl, mul_zero, add_zero, e5, e4, e3, ldk_inp (by unfold Gd aW; omega)
        (by unfold Zw aW; omega), WK, show 1 * k + aW = aW + k by omega]
    · rw [if_neg e, f5 _ (by omega), e4, f3 _ (by unfold tR; omega), e2, a1 m hm]
  refine sq (sRk_spec y5 hk k5 N5 R5) fun y6 ⟨a6, f6, g6⟩ ↦ ?_
  have k6 : y6.i 160 = toWord k := by rw [g6, k5]
  have a7 : 2 * k + tY < 2 ^ 64 := by unfold tY; omega
  refine sq (F_adr y6 k6 (d := 166) (base := tY) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y7 ⟨e7, i7, f7⟩ ↦ ?_
  refine sq (F_ldE y7 44 166 i7 a7) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  have k8 : y8.i 160 = toWord k := by rw [i8, f7 160 (by decide) (by decide) (by decide), k6]
  have R8 : Arr y8 tR (Rj inp z k 1288).coeff := fun m hm ↦ by
    rw [f8 _ (by unfold tR; omega), e7, a6 m hm]
  -- the frame up to `y6`, away from the registers, `tR`
  have fr6 : ∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → y6.e c = x.e c := fun c c0 c1 ↦ by
    rw [f6 c (by unfold RgS; omega) c1, f5 c (by unfold tR at *; omega), e4, f3 c (by omega), e2, f1 c (by omega) c1]
  refine sq1 (sTk_spec y8 hk k8 R8) fun y9 ⟨a9, f9, g9⟩ ↦ ⟨fun m hm ↦ ?_, fun c c0 c1 c2 ↦ ?_, ?_⟩
  · rw [a9 m hm, e8, ldv_zone (by unfold Zw tY; omega) (by unfold tY; omega), e7,
      fr6 _ (by unfold tY; omega) (by unfold tY tR; omega), show 2 * k + tY = tY + 2 * k by omega, hY]
  · rw [f9 c (by omega) c2, f8 c (by omega), e7, fr6 c c0 c1]
  · rw [g9, k8, hx]

/-- **The residues**: `T_k = Y_k · L_k` for `k < 1288`. -/
def sMain : Q := forQ 160 1288 sMk

theorem sMain_spec (x : QS) {z : E2} {Y : ℕ → E2} (hN : Arr x tN (Nz z).coeff)
    (hY : ∀ k < 1288, x.e (tY + 2 * k) = Y k) :
    At (fun y ↦ (∀ k < 1288, ∀ m < 16, y.e (tT + 32 * k + 2 * m) = Y k * (Rj inp z k 1288).coeff m) ∧
      (∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → ¬ (tT ≤ c ∧ c < tT + 41216) → y.e c = x.e c))
      (evalQ inp sMain x) := by
  unfold sMain
  have H := forQ_spec (inp := inp) (r := 160) (n := 1288) (b := sMk)
    (by simp [wrI, sMk, sZero, sRk, sSt, sTk, forQ, adr, adr2, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j, ∀ m < 16, y.e (tT + 32 * k + 2 * m) = Y k * (Rj inp z k 1288).coeff m) ∧
      (∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → ¬ (tT ≤ c ∧ c < tT + 32 * j) → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun k h ↦ absurd h (by omega), fun _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, fun c c0 c1 c2 ↦ H.1.2 c c0 c1 (by omega)⟩
  rintro j hj y hy ⟨h1, h2⟩
  have hN' : Arr y tN (Nz z).coeff := fun m hm ↦ by
    rw [h2 _ (by unfold tN; omega) (by unfold tN tR; omega) (by unfold tN tT; omega), hN m hm]
  have hY' : y.e (tY + 2 * j) = Y j := by
    rw [h2 _ (by unfold tY; omega) (by unfold tY tR; omega) (by unfold tY tT; omega), hY j hj]
  refine sq1 (sMk_spec y hj hy hN' hY') fun y1 ⟨a1, f1, _⟩ ↦ ⟨fun k hk m hm ↦ ?_, fun c c0 c1 c2 ↦ ?_⟩
  · by_cases e : k = j
    · subst e; exact a1 m hm
    · rw [f1 _ (by unfold tT; omega) (by unfold tT tR; omega) (by omega), h1 k (by omega) m hm]
  · rw [f1 c c0 c1 (by omega), h2 c c0 c1 (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF6 =====
section

/-!
# CN-MATSF phase F, part 6: the fold rows `Σ_k X_k^j T_k[m] + ((X^j V) mod N)[m]`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- `(X^j V) mod N`. -/ def tU : ℕ := 8500305800
/-- The row accumulator. -/ def tAc : ℕ := 8500309200

/-- `T_k[m]`'s cell. -/
def tTc (k m : ℕ) : ℕ := tT + 32 * k + 2 * m

theorem tTc_lt {k m : ℕ} (hk : k < 1288) (hm : m < 16) : tT ≤ tTc k m ∧ tTc k m < tT + 41216 ∧ tTc k m % 2 = 0 := by
  unfold tTc tT; omega

theorem tTc_inj {k m k' m' : ℕ} (hm : m < 16) (hm' : m' < 16) (h : tTc k m = tTc k' m') : k = k' ∧ m = m' := by
  unfold tTc at h; omega

def sAk : Q := forQ 162 16 (.seq (adr2 167 tT 32 160 2 162) (.seq (.ldE 40 167) (.seq (adr 170 tAc 2 162)
  (.seq (.ldE 42 170) (.seq (.addE 42 42 40) (.seq (.stE 170 42) (.seq (.mulE 40 40 44) (.stE 167 40))))))))

theorem sAk_spec (x : QS) {k : ℕ} {a T : ℕ → E2} (hk : k < 1288) (hx : x.i 160 = toWord k) (hA : Arr x tAc a)
    (hT : ∀ m < 16, x.e (tTc k m) = T m) :
    At (fun y ↦ Arr y tAc (fun m ↦ a m + T m) ∧ (∀ m < 16, y.e (tTc k m) = T m * x.e 44) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ (∃ m < 16, c = tTc k m) → y.e c = x.e c) ∧
      y.i 160 = x.i 160 ∧ y.i 163 = x.i 163) (evalQ inp sAk x) := by
  unfold sAk
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := .seq (adr2 167 tT 32 160 2 162) (.seq (.ldE 40 167)
    (.seq (adr 170 tAc 2 162) (.seq (.ldE 42 170) (.seq (.addE 42 42 40) (.seq (.stE 170 42) (.seq (.mulE 40 40 44)
    (.stE 167 40))))))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16, y.e (tAc + 2 * m) = if m < j then a m + T m else a m) ∧
      (∀ m < 16, y.e (tTc k m) = if m < j then T m * x.e 44 else T m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ (∃ m < 16, c = tTc k m) → y.e c = x.e c) ∧
      y.i 160 = x.i 160 ∧ y.i 163 = x.i 163)
    (fun j y w1 w2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h4, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h5⟩)
    x ⟨fun m hm ↦ by rw [if_neg (by omega), hA m hm], fun m hm ↦ by rw [if_neg (by omega), hT m hm],
      fun _ _ _ _ _ ↦ rfl, rfl, rfl⟩ ?_
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm, if_pos hm], fun m hm ↦ by rw [H.1.2.1 m hm, if_pos hm], H.1.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
  have k0 : y.i 160 = toWord k := by rw [h4, hx]
  obtain ⟨t1, t2, t3⟩ := tTc_lt hk hj
  refine sq (F_adr2 y k0 hy (d := 167) (base := tT) (m1 := 32) (m2 := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 167 i1 (by unfold tT; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have j2 : y2.i 162 = toWord j := by rw [i2, f1 162 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y2 j2 (d := 170) (base := tAc) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_ldE y3 42 170 i3 (by unfold tAc; omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq (F_addE y4 42 42 40) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have i5' : y5.i 170 = toWord (2 * j + tAc) := by rw [i5, i4]; exact i3
  refine sq (F_stE y5 170 42 i5' (by unfold tAc; omega) (by unfold Zw tAc; omega)
    (by unfold tAc; omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq (F_mulE y6 40 40 44) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  have i7' : y7.i 167 = toWord (32 * k + tT + 2 * j) := by
    rw [i7, i6, i5, i4, f3 167 (by decide) (by decide) (by decide), i2, i1]
  have z7 : Zw (32 * k + tT + 2 * j) := by unfold Zw tT; omega
  refine sq1 (F_stE y7 167 40 i7' (by unfold tT; omega) z7 (by unfold tT; omega)) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  have ce : 32 * k + tT + 2 * j = tTc k j := by unfold tTc; omega
  have v40 : y2.e 40 = T j := by
    rw [e2, ldv_zone z7 (by unfold tT; omega), e1, ce, h2 j hj, if_neg (by omega)]
  have v42 : y4.e 42 = a j := by
    rw [e4, ldv_zone (by unfold Zw tAc; omega) (by unfold tAc; omega), e3, f2 _ (by unfold tAc; omega), e1,
      show 2 * j + tAc = tAc + 2 * j by omega, h1 j hj, if_neg (by omega)]
  have s5 : y5.e 42 = a j + T j := by rw [e5, v42, f4 40 (by decide), e3, v40]
  have x44 : y.e 44 = x.e 44 := h3 44 (by decide) (by decide) (by unfold tAc; omega)
    (fun ⟨m', _, h⟩ ↦ by unfold tTc tT at h; omega)
  have s7 : y7.e 40 = T j * x.e 44 := by
    rw [e7, f6 40 (by unfold tAc; omega), f6 44 (by unfold tAc; omega), f5 40 (by decide), f5 44 (by decide),
      f4 40 (by decide), f4 44 (by decide), e3, v40, f2 44 (by decide), e1, x44]
  have fr8 : ∀ c, c ≠ 40 → c ≠ 42 → c ≠ 2 * j + tAc → c ≠ tTc k j → y8.e c = y.e c := fun c c1 c2 c3 c4 ↦ by
    rw [f8 c (by rw [ce]; exact c4), f7 c c1, f6 c c3, f5 c c2, f4 c c2, e3, f2 c c1, e1]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun c c1 c2 c3 c4 ↦ ?_, ?_, ?_⟩
  · have := tTc_lt hk hj
    by_cases e : m = j
    · subst e
      rw [f8 _ (by rw [ce]; unfold tTc tAc tT; omega), f7 _ (by unfold tAc; omega),
        show tAc + 2 * m = 2 * m + tAc by omega, e6, s5, if_pos (by omega)]
    · rw [fr8 _ (by unfold tAc; omega) (by unfold tAc; omega) (by omega) (by unfold tTc tAc tT; omega), h1 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · have := tTc_lt hk hm
    by_cases e : m = j
    · subst e
      rw [← ce, e8, s7, if_pos (by omega)]
    · rw [fr8 _ (by unfold tT at this; omega) (by unfold tT at this; omega) (by unfold tTc tAc tT; omega) (fun h ↦ e (tTc_inj hm hj h).2), h2 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [fr8 c c1 c2 (fun h ↦ c3 (by unfold tAc at *; omega)) (fun h ↦ c4 ⟨j, hj, h⟩), h3 c c1 c2 c3 c4]
  · rw [i8, i7, i6, i5, i4, f3 160 (by decide) (by decide) (by decide), i2, f1 160 (by decide) (by decide)
      (by decide), h4]
  · rw [i8, i7, i6, i5, i4, f3 163 (by decide) (by decide) (by decide), i2, f1 163 (by decide) (by decide)
      (by decide), h5]


def sAll : Q := forQ 160 1288 (.seq (adr 166 aX 1 160) (.seq (.ldK 44 166) sAk))

/-- The `T` region. -/
def InT (c : ℕ) : Prop := tT ≤ c ∧ c < tT + 41216

theorem sAll_spec (x : QS) {a : ℕ → E2} {T : ℕ → ℕ → E2} (hA : Arr x tAc a)
    (hT : ∀ k < 1288, ∀ m < 16, x.e (tTc k m) = T k m) :
    At (fun y ↦ Arr y tAc (fun m ↦ a m + ∑ k ∈ range 1288, T k m) ∧
      (∀ k < 1288, ∀ m < 16, y.e (tTc k m) = T k m * XK inp k) ∧
      (∀ c, 64 ≤ c → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ InT c → y.e c = x.e c) ∧ y.i 163 = x.i 163)
      (evalQ inp sAll x) := by
  unfold sAll
  have H := forQ_spec (inp := inp) (r := 160) (n := 1288) (b := .seq (adr 166 aX 1 160) (.seq (.ldK 44 166) sAk))
    (by simp [wrI, adr, adr2, sAk, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tAc (fun m ↦ a m + ∑ k ∈ range j, T k m) ∧
      (∀ k < 1288, ∀ m < 16, y.e (tTc k m) = if k < j then T k m * XK inp k else T k m) ∧
      (∀ c, 64 ≤ c → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ InT c → y.e c = x.e c) ∧ y.i 163 = x.i 163)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h4⟩)
    x ⟨fun m hm ↦ by simp only [sum_range_zero, add_zero]; exact hA m hm, fun k hk m hm ↦ by rw [if_neg (by omega), hT k hk m hm],
      fun _ _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨H.1.1, fun k hk m hm ↦ by rw [H.1.2.1 k hk m hm, if_pos hk], H.1.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  have a2 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
  refine sq (F_adr y hy (d := 166) (base := aX) (m := 1) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldK y1 44 166 i1 a2) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have A2 : Arr y2 tAc (fun m ↦ a m + ∑ k ∈ range j, T k m) := fun m hm ↦ by
    rw [f2 _ (by unfold tAc; omega), e1, h1 m hm]
  have T2 : ∀ m < 16, y2.e (tTc j m) = T j m := fun m hm ↦ by
    have := tTc_lt hj hm
    rw [f2 _ (by unfold tT at this; omega), e1, h2 j hj m hm, if_neg (by omega)]
  refine sq1 (sAk_spec y2 hj (by rw [i2, f1 160 (by decide) (by decide) (by decide)]; exact hy) A2 T2)
    fun y3 ⟨a3, t3, f3, g3, k3⟩ ↦ ⟨fun m hm ↦ ?_, fun k hk m hm ↦ ?_, fun c c0 c1 c2 ↦ ?_, ?_⟩
  · rw [a3 m hm]; dsimp only; rw [sum_range_succ, add_assoc]
  · have := tTc_lt hk hm
    by_cases e : k = j
    · subst e
      rw [t3 m hm, e2, ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), if_pos (by omega), XK,
        show 1 * k + aX = aX + k by omega]
    · rw [f3 _ (by unfold tT at this; omega) (by unfold tT at this; omega) (by unfold tT at this; unfold tAc; omega)
        (fun ⟨m', hm', h⟩ ↦ e (tTc_inj hm hm' h).1), f2 _ (by unfold tT at this; omega), e1, h2 k hk m hm]
      by_cases e' : k < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [f3 c (by omega) (by omega) c1 (fun ⟨m', hm', h⟩ ↦ c2 (by have := tTc_lt hj hm'; rw [h]; exact ⟨this.1,
      this.2.1⟩)), f2 c (by omega), e1, h3 c c0 c1 c2]
  · rw [k3, i2, f1 163 (by decide) (by decide) (by decide), h4]

/-- The fold rows' base `mStage + 2·743·116`. -/ def aR : ℕ := 8500229968

/-- The stage cell of fold row `m`, column `j`. -/
def stc (m j : ℕ) : ℕ := aR + 1486 * m + 2 * j

def sOut : Q := forQ 162 16 (.seq (adr 170 tAc 2 162) (.seq (.ldE 40 170) (.seq (adr 167 tU 2 162)
  (.seq (.ldE 42 167) (.seq (.addE 40 40 42) (.seq (adr2 168 aR 1486 162 2 163) (.stE 168 40)))))))

theorem sOut_spec (x : QS) {j : ℕ} {A U : ℕ → E2} (hj : j < 743) (hx : x.i 163 = toWord j) (hA : Arr x tAc A)
    (hU : Arr x tU U) :
    At (fun y ↦ (∀ m < 16, y.e (stc m j) = A m + U m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (∃ m < 16, c = stc m j) → y.e c = x.e c) ∧ y.i 163 = x.i 163)
      (evalQ inp sOut x) := by
  unfold sOut
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := .seq (adr 170 tAc 2 162) (.seq (.ldE 40 170)
    (.seq (adr 167 tU 2 162) (.seq (.ldE 42 167) (.seq (.addE 40 40 42) (.seq (adr2 168 aR 1486 162 2 163)
    (.stE 168 40)))))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun i y ↦ (∀ m < i, y.e (stc m j) = A m + U m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (∃ m < 16, c = stc m j) → y.e c = x.e c) ∧ y.i 163 = x.i 163)
    (fun i y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro i hi y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tAc) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tAc; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have i2' : y2.i 162 = toWord i := by rw [i2, f1 162 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y2 i2' (d := 167) (base := tU) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_ldE y3 42 167 i3 (by unfold tU; omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq (F_addE y4 40 40 42) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have i5a : y5.i 162 = toWord i := by rw [i5, i4, f3 162 (by decide) (by decide) (by decide), i2']
  have i5b : y5.i 163 = toWord j := by
    rw [i5, i4, f3 163 (by decide) (by decide) (by decide), i2, f1 163 (by decide) (by decide) (by decide), h3, hx]
  refine sq (F_adr2 y5 i5a i5b (d := 168) (base := aR) (m1 := 1486) (m2 := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y6 ⟨e6, i6, f6⟩ ↦ ?_
  have ce : 1486 * i + aR + 2 * j = stc i j := by unfold stc; omega
  refine sq1 (F_stE y6 168 40 i6 (by unfold aR; omega) (by unfold Zw aR; omega) (by unfold aR; omega))
    fun y7 ⟨i7, e7, f7⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 c3 ↦ ?_, ?_⟩
  · by_cases e : m = i
    · subst e
      have vA : y2.e 40 = A m := by
        rw [e2, ldv_zone (by unfold Zw tAc; omega) (by unfold tAc; omega), e1,
          h2 _ (by unfold tAc; omega) (by unfold tAc; omega) (fun ⟨m', _, h⟩ ↦ by unfold stc aR tAc at h; omega),
          show 2 * m + tAc = tAc + 2 * m by omega, hA m (by omega)]
      have vU : y4.e 42 = U m := by
        rw [e4, ldv_zone (by unfold Zw tU; omega) (by unfold tU; omega), e3, f2 _ (by unfold tU; omega), e1,
          h2 _ (by unfold tU; omega) (by unfold tU; omega) (fun ⟨m', _, h⟩ ↦ by unfold stc aR tU at h; omega),
          show 2 * m + tU = tU + 2 * m by omega, hU m (by omega)]
      rw [← ce, e7, e6, e5, vU, f4 40 (by decide), e3, vA]
    · rw [f7 _ (by unfold stc aR; omega), e6, f5 _ (by unfold stc aR; omega), f4 _ (by unfold stc aR; omega), e3,
        f2 _ (by unfold stc aR; omega), e1, h1 m (by omega)]
  · rw [f7 c (fun h ↦ c3 ⟨i, hi, h.trans ce⟩), e6, f5 c c1, f4 c c2, e3, f2 c c1, e1, h2 c c1 c2 c3]
  · rw [i7, f6 163 (by decide) (by decide) (by decide), i5b, hx]

def sCp : Q := forQ 164 16 (.seq (adr 170 tV 2 164) (.seq (.ldE 40 170) (.seq (adr 167 tU 2 164) (.stE 167 40))))

theorem sCp_spec (x : QS) {V : ℕ → E2} (hV : Arr x tV V) :
    At (fun y ↦ Arr y tU V ∧ (∀ c, c ≠ 40 → ¬ (tU ≤ c ∧ c < tU + 32) → y.e c = x.e c)) (evalQ inp sCp x) := by
  unfold sCp
  have H := forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 tV 2 164) (.seq (.ldE 40 170)
    (.seq (adr 167 tU 2 164) (.stE 167 40))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun i y ↦ (∀ m < i, y.e (tU + 2 * m) = V m) ∧ (∀ c, c ≠ 40 → ¬ (tU ≤ c ∧ c < tU + 32) → y.e c = x.e c))
    (fun i y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro i hi y hy ⟨h1, h2⟩
  refine sq (F_adr y hy (d := 170) (base := tV) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tV; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have i2' : y2.i 164 = toWord i := by rw [i2, f1 164 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y2 i2' (d := 167) (base := tU) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq1 (F_stE y3 167 40 i3 (by unfold tU; omega) (by unfold Zw tU; omega) (by unfold tU; omega))
    fun y4 ⟨i4, e4, f4⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_⟩
  · by_cases e : m = i
    · subst e
      rw [show tU + 2 * m = 2 * m + tU by omega, e4, e3, e2, ldv_zone (by unfold Zw tV; omega) (by unfold tV; omega),
        e1, h2 _ (by unfold tV; omega) (by unfold tV tU; omega), show 2 * m + tV = tV + 2 * m by omega,
        hV m (by omega)]
    · rw [f4 _ (by omega), e3, f2 _ (by unfold tU; omega), e1, h1 m (by omega)]
  · rw [f4 c (by omega), e3, f2 c c1, e1, h2 c c1 c2]


-- (tactic `qo` expanded in place at its uses)

def sRF : Q := .seq sCp (forQ 163 743 (.seq (sZero tAc) (.seq sAll (.seq sOut (.seq (.cstE 48 0 0) (sSt tU tN))))))

theorem stc_lt {m j : ℕ} (hm : m < 16) (hj : j < 743) : aR ≤ stc m j ∧ stc m j < 8500253744 ∧ stc m j % 2 = 0 := by
  unfold stc aR; omega

theorem stc_inj {m j m' j' : ℕ} (hj : j < 743) (hj' : j' < 743) (h : stc m j = stc m' j') : m = m' ∧ j = j' := by
  unfold stc at h; omega

theorem sRF_spec (x : QS) {V : E2[X]} {z : E2} {T : ℕ → ℕ → E2} (hVd : V.natDegree < 16) (hV : Arr x tV V.coeff)
    (hN : Arr x tN (Nz z).coeff) (hT : ∀ k < 1288, ∀ m < 16, x.e (tTc k m) = T k m) :
    At (fun y ↦ (∀ m < 16, ∀ j < 743, y.e (stc m j) =
        ∑ k ∈ range 1288, XK inp k ^ j * T k m + ((X ^ j * V) %ₘ Nz z).coeff m) ∧
      (∀ c, 64 ≤ c → c < aR → y.e c = x.e c)) (evalQ inp sRF x) := by
  unfold sRF
  have hAc : AZ tAc := by unfold AZ tAc; omega
  have hU' : AZ tU := by unfold AZ tU; omega
  have hN' : AZ tN := by unfold AZ tN; omega
  refine sq (sCp_spec x hV) fun y1 ⟨a1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := 743)
    (b := .seq (sZero tAc) (.seq sAll (.seq sOut (.seq (.cstE 48 0 0) (sSt tU tN)))))
    (by simp [wrI, sZero, sAll, sAk, sOut, sSt, forQ, adr, adr2, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < 1288, ∀ m < 16, y.e (tTc k m) = XK inp k ^ j * T k m) ∧
      Arr y tU ((X ^ j * V) %ₘ Nz z).coeff ∧ Arr y tN (Nz z).coeff ∧
      (∀ j' < j, ∀ m < 16, y.e (stc m j') =
        ∑ k ∈ range 1288, XK inp k ^ j' * T k m + ((X ^ j' * V) %ₘ Nz z).coeff m) ∧
      (∀ c, 64 ≤ c → c < aR → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨fun k hk m hm ↦ by
        have := tTc_lt hk hm
        rw [f1 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), pow_zero, one_mul, hT k hk m hm],
      fun m hm ↦ by
        rw [a1 m hm, pow_zero, one_mul, (modByMonic_eq_self_iff (Nz_monic z)).2]
        rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
        exact (degree_le_natDegree).trans_lt (by exact_mod_cast hVd),
      fun m hm ↦ by rw [f1 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), hN m hm],
      fun j h ↦ absurd h (by omega), fun c c0 c1 ↦ f1 c (by omega) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))⟩ ?_
  · exact ⟨fun m hm j hj ↦ H.1.2.2.2.1 j hj m hm, H.1.2.2.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
  refine sq (sZero_spec y hAc) fun y2 ⟨a2, f2, g2⟩ ↦ ?_
  have T2 : ∀ k < 1288, ∀ m < 16, y2.e (tTc k m) = XK inp k ^ j * T k m := fun k hk m hm ↦ by
    have := tTc_lt hk hm
    rw [f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h1 k hk m hm]
  refine sq (sAll_spec y2 a2 T2) fun y3 ⟨a3, t3, f3, g3⟩ ↦ ?_
  have j3 : y3.i 163 = toWord j := by rw [g3, g2 163 (by decide) (by decide) (by decide) (by decide), hy]
  have U3 : Arr y3 tU ((X ^ j * V) %ₘ Nz z).coeff := fun m hm ↦ by
    rw [f3 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h2 m hm]
  refine sq (sOut_spec y3 hj j3 a3 U3) fun y4 ⟨a4, f4, g4⟩ ↦ ?_
  refine sq (F_cstE y4 48 0 0) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have nst : ∀ c, (64 ≤ c ∧ c < aR) ∨ 8500253744 ≤ c → ¬ (∃ m < 16, c = stc m j) := fun c hc ⟨m, hm, h⟩ ↦ by
    have := stc_lt hm hj; unfold aR at *; omega
  have U5 : Arr y5 tU ((X ^ j * V) %ₘ Nz z).coeff := fun m hm ↦ by
    rw [f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (nst _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))),
      U3 m hm]
  have N5 : Arr y5 tN (Nz z).coeff := fun m hm ↦ by
    rw [f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (nst _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))),
      f3 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h3 m hm]
  refine sq1 (sSt_spec y5 hU' hN' (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) U5 N5) fun y6 ⟨a6, f6, g6⟩ ↦
    ⟨fun k hk m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun j' hj' m hm ↦ ?_, fun c c0 c1 ↦ ?_⟩
  · have := tTc_lt hk hm
    rw [f6 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (nst _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))),
      t3 k hk m hm, pow_succ]; ring
  · rw [a6 m hm, e5, show (⟨wK 0, wK 0⟩ : E2) = 0 from cst_zero, ← step_mod z 0 (mod_deg z _), map_zero, sub_zero,
      mul_modByMonic_right, ← mul_assoc, ← pow_succ']
  · rw [f6 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), N5 m hm]
  · have := stc_lt hm (show j' < 743 by omega)
    rw [f6 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))]
    by_cases e : j' = j
    · subst e; rw [a4 m hm]; simp only [zero_add]
    · rw [f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
        (fun ⟨m', hm', h⟩ ↦ e (stc_inj (by omega) hj h).2),
        f3 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
        f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h4 j' (by omega) m hm]
  · rw [f6 c (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f5 c (by omega),
      f4 c (by omega) (by omega) (nst c (Or.inl ⟨c0, c1⟩)),
      f3 c c0 (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f2 c (by omega) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h5 c c0 c1]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF7 =====
section

/-! # CN-MATSF phase F, assembled -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- The machine's `Y_k`. -/
def YM (inp : ℕ → Word) (k : ℕ) : E2 :=
  ∑ ℓ ∈ range 128, rawE inp (QK inp k) ℓ * eq7m (fun i ↦ inE inp (aL + 6 + 8 * i)) ℓ

/-- **Phase F**. -/
def sF : Q := .seq sNz (.seq (sEq7 (aL + 6) tE) (.seq sYk (.seq sV15 (.seq sVc (.seq sMain sRF)))))

theorem sF_spec (x : QS) {z : E2} (hq : ∀ k < 1288, QK inp k < 2 ^ 22) (hNz : Nm inp = Nz z)
    (hVd : (VcM inp (V15M inp (zM inp))).natDegree < 16) :
    At (fun y ↦ (∀ m < 16, ∀ j < 743, y.e (stc m j) = ∑ k ∈ range 1288, XK inp k ^ j * (YM inp k *
        (Rj inp z k 1288).coeff m) + ((X ^ j * VcM inp (V15M inp (zM inp))) %ₘ Nz z).coeff m) ∧
      (∀ c, 64 ≤ c → c < aR → y.e c = x.e c)) (evalQ inp sF x) := by
  unfold sF
  have hE : AZ7 tE := by unfold AZ7 tE; omega
  refine sq (sNz_spec x) fun y1 ⟨N1, Z1, z1, c1, f1⟩ ↦ ?_
  rw [hNz] at N1
  refine sq (sEq7_spec y1 (base := aL + 6) (by unfold Inp7 aL; omega) hE) fun y2 ⟨E2', f2⟩ ↦ ?_
  refine sq (sYk_spec y2 hq E2') fun y3 ⟨Y3, f3⟩ ↦ ?_
  have g3 : ∀ c, 64 ≤ c → ¬ (tE ≤ c ∧ c < tE + 256) → ¬ (tY ≤ c ∧ c < tY + 2576) → y3.e c = y1.e c :=
    fun c c0 c1 c2 ↦ by rw [f3 c (by omega) (by omega) (by omega) c2, f2 c (by omega) (by omega) (by omega) c1]
  have r3 : ∀ c, c < 64 → c ≠ 34 → c ≠ 36 → c ≠ 38 → c ≠ 58 → c ≠ 60 → c ≠ 62 → y3.e c = y1.e c :=
    fun c c0 c1 c2 c3 c4 c5 c6 ↦ by
      rw [f3 c c1 c2 c3 (by unfold tY; omega), f2 c c4 c5 c6 (by unfold tE; omega)]
  have h28 : y3.e 28 = cEm := by rw [r3 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega), c1]
  refine sq (sV15_spec y3 h28) fun y4 ⟨v4, f4⟩ ↦ ?_
  rw [r3 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), z1] at v4
  have Z4 : Arr y4 tZ (fun _ ↦ 0) := fun m hm ↦ by
    rw [f4 _ (by unfold tZ; omega) (by unfold InV tZ tG tPk tE2; omega), g3 _ (by unfold tZ; omega)
      (by unfold tZ tE; omega) (by unfold tZ tY; omega), Z1 m hm]
  refine sq (sVc_spec y4 Z4) fun y5 ⟨V5, _, f5⟩ ↦ ?_
  rw [v4] at V5
  have g5 : ∀ c, 64 ≤ c → c < 8500305200 ∨ 8500305464 ≤ c → ¬ InV c → ¬ (tE ≤ c ∧ c < tE + 256) →
      ¬ (tY ≤ c ∧ c < tY + 2576) → y5.e c = y1.e c := fun c c0 c1 c2 c3 c4 ↦ by
    rw [f5 c c0 (by unfold tP; omega) (by unfold tV; omega), f4 c c0 c2, g3 c c0 c3 c4]
  have N5 : Arr y5 tN (Nz z).coeff := fun m hm ↦ by
    rw [g5 _ (by unfold tN; omega) (by unfold tN; omega) (by unfold InV tN tG tPk tE2; omega)
      (by unfold tN tE; omega) (by unfold tN tY; omega), N1 m hm]
  have Y5 : ∀ k < 1288, y5.e (tY + 2 * k) = YM inp k := fun k hk ↦ by
    rw [f5 _ (by unfold tY; omega) (by unfold tY tP; omega) (by unfold tY tV; omega),
      f4 _ (by unfold tY; omega) (by unfold InV tY tG tPk tE2; omega), Y3 k hk]
    rfl
  refine sq (sMain_spec y5 N5 Y5) fun y6 ⟨T6, f6⟩ ↦ ?_
  have V6 : Arr y6 tV (VcM inp (V15M inp (zM inp))).coeff := fun m hm ↦ by
    rw [f6 _ (by unfold tV; omega) (by unfold tV tR; omega) (by unfold tV tT; omega), V5 m hm]
  have N6 : Arr y6 tN (Nz z).coeff := fun m hm ↦ by
    rw [f6 _ (by unfold tN; omega) (by unfold tN tR; omega) (by unfold tN tT; omega), N5 m hm]
  refine sq1 (sRF_spec y6 hVd V6 N6 (fun k hk m hm ↦ T6 k hk m hm)) fun y7 ⟨a7, f7⟩ ↦ ⟨a7, fun c c0 c1 ↦ ?_⟩
  have := c1; unfold aR at this
  rw [f7 c c0 c1, f6 c c0 (by unfold tR; omega) (by unfold tT; omega), g5 c c0 (by omega)
    (by unfold InV tG tPk tE2; omega) (by unfold tE; omega) (by unfold tY; omega), f1 c (by omega) c0]

end Lvm6.Whir.PQ.BLD.MQ

end

end

section
-- Iface

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

def BuildOK (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (bld : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 34 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 b) s.M cs ss vv l2 →
      SysOKPQ (Lvm6.Whir.PQ.TermP1.V2 b) Lvm6.Whir.PQ.Int.layD (semXIR I bld s) cs ss vv l2 ∧
      Inv (semXIR I bld s).M ∧ (semXIR I bld s).o = s.o ∧
      ∀ x, regs ≤ x → x < XGB.bDep →
        ¬ (Lvm6.Whir.PQ.Int.layD.mA ≤ x ∧
          x < Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mX ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mX + 1288) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mY ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mY + 1288 * 64) →
        rd (semXIR I bld s).M x = rd s.M x

end Lvm6.Whir.PQ.Rep
namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
noncomputable def wordOf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Wd E2 (2 ^ 22) (0 + 5) :=
  (Lvm6.Whir.PQ.TermP1.V2 bFmt).word (cs.take ((Lvm6.Whir.PQ.TermP1.V2 bFmt).i + 1))

/-- The agreement set of the decoded run (`SysOKPQ`'s). -/
noncomputable def agreeOf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev) : Finset (Fin (2 ^ 22)) :=
  agreeSet (Lvm6.Whir.PQ.TermP1.V2 bFmt).N.dom ((Lvm6.Whir.PQ.TermP1.V2 bFmt).N.Resp (decRv (l2Val l2)))
    ((Lvm6.Whir.PQ.TermP1.V2 bFmt).N.qw (wordOf cs) ss vv (decBo (l2Val l2)) (gv (decGam (l2Val l2))))

/-- **Item 2 (`scan`)**: from `Inv`, the extractor's size and the builder's inputs it keeps `Inv`, the output and
every cell of `[regs, scB)`; for a decodable log with an admissible output, when at least `1288` columns agree, it
holds `1288` agreeing columns in increasing order at `xsB`. -/
def ScanOK (scan : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 34 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 →
      (Inv (semXIR I scan s).M ∧ (semXIR I scan s).o = s.o ∧
        ∀ x, regs ≤ x → x < scB → rd (semXIR I scan s).M x = rd s.M x) ∧
      (LogRS l2 → Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) → 1288 ≤ (agreeOf cs ss vv l2).card →
        ∃ xs : ℕ → Fin (2 ^ 22), (∀ k < 1288, xs k ∈ agreeOf cs ss vv l2) ∧ XsAt (semXIR I scan s).M xs)

/-- **Item 4 (`mat`)**: from `Inv`, the extractor's size and the builder's inputs it keeps `Inv`, the output and
every cell of `[regs, scM)` outside the window `mA`; for a decodable log with an admissible output and columns at
`xsB` it writes `AmatK` on `S = xs[0, 1288)` to the whole window. -/
def MatOK (mat : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 34 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 →
      (Inv (semXIR I mat s).M ∧ (semXIR I mat s).o = s.o ∧
        ∀ x, regs ≤ x → x < scM →
          ¬ (Lvm6.Whir.PQ.Int.layD.mA ≤ x ∧
            x < Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr) →
          rd (semXIR I mat s).M x = rd s.M x) ∧
      ∀ xs : ℕ → Fin (2 ^ 22), LogRS l2 → Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) → XsAt s.M xs →
        ∀ i < Lvm6.Whir.PQ.Int.layD.nr, ∀ j ≤ Lvm6.Whir.PQ.Int.layD.dD,
          rdK (semXIR I mat s).M (Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * i + j) =
            AmatK bFmt (wordOf cs) ss vv (decBo (l2Val l2)) ((range 1288).image xs) i j

/-! ## The composition (item 5) -/

/-- The cells `BldIn` constrains. -/
def InCells (x : ℕ) : Prop := x < 2 ^ 26 ∨ (XGB.wB6 1 ≤ x ∧ x < XGB.wB6 1 + 2 * (2 ^ 22 * 2 ^ 5))

theorem bldIn_frame {V : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 5 303} {M M' : Mem}
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {ss : Fin (303 + 1) → E2} {vv : List E2}
    {l2 : List Ev} (hB : BldIn V M cs ss vv l2) (hf : ∀ x, regs ≤ x → InCells x → rd M' x = rd M x) :
    BldIn V M' cs ss vv l2 := by
  have hw : XGB.wB6 1 = 2080374784 := rfl
  have hr : regs = 256 := rfl
  have e : ∀ a, regs ≤ a → InCells a → InCells (a + 1) → rdE2 M' a = rdE2 M a := fun a h1 h2 h3 ↦
    rdE2_congr (hf a h1 h2) (hf (a + 1) (by omega) h3)
  refine ⟨fun p u ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ev hev ↦ ?_⟩
  · have hu := LeanVM.Protocol.Whir.bitsToNat_lt u
    have hp := p.isLt
    rw [e _ (by omega) (Or.inr ⟨by omega, by simp only [hw] at *; norm_num at hu hp ⊢; omega⟩)
      (Or.inr ⟨by omega, by simp only [hw] at *; norm_num at hu hp ⊢; omega⟩)]
    exact hB.word p u
  · have := k.isLt
    rw [e _ (by simp only [Rep.bS, hr]; omega) (Or.inl (by simp only [Rep.bS]; omega)) (Or.inl (by simp only [Rep.bS]; omega))]
    exact hB.smp k
  · rw [e _ (by simp only [Rep.bV, hr]; omega) (Or.inl (by simp only [Rep.bV]; omega)) (Or.inl (by simp only [Rep.bV]; omega))]
    exact hB.ans k hk
  · have h := hB.evs k hk ev hev
    have ee := e (bL2 + 2 * k) (by simp only [Rep.bL2, hr]; omega) (Or.inl (by simp only [Rep.bL2, Rep.nL2] at hk ⊢; omega))
      (Or.inl (by simp only [Rep.bL2, Rep.nL2] at hk ⊢; omega))
    cases ev <;> simp only [EvCell] at h ⊢ <;> first | trivial | rw [ee]; exact h

theorem rdK_congr {M M' : Mem} {a : ℕ} (h : rd M' a = rd M a) : rdK M' a = rdK M a := by
  unfold rdK; rw [h]

/-- **Item 5: the composition.** The three part specifications and `DecodeL2 bFmt` give the builder's
obligation. -/
theorem buildOK_bldOf (hdec : DecodeL2 bFmt) {scan wr mat : XIR} (h2 : ScanOK scan) (h3 : WriteOK wr)
    (h4 : MatOK mat) : BuildOK bFmt (bldOf scan wr mat) := by
  intro I s cs ss vv l2 hInv hsz hB
  have hw : XGB.wB6 1 = 2080374784 := rfl
  have hr : regs = 256 := rfl
  have hbD : XGB.bDep = 3800000000 := rfl
  have hmA : Lvm6.Whir.PQ.Int.layD.mA = 1000000000 := rfl
  have hmX : Lvm6.Whir.PQ.Int.layD.mX = 2000000000 := rfl
  have hmY : Lvm6.Whir.PQ.Int.layD.mY = 3000000000 := rfl
  have hnr : Lvm6.Whir.PQ.Int.layD.nr = 1024 := rfl
  have hdD : Lvm6.Whir.PQ.Int.layD.dD = 742 := rfl
  have hscB : scB = 8400000000 := rfl
  have hscM : scM = 8500000000 := rfl
  obtain ⟨⟨i1, o1, f1⟩, r1⟩ := h2 I s cs ss vv l2 hInv hsz hB
  set s1 := semXIR I scan s with hs1
  have hsz1 : 2 ^ 34 ≤ s1.M.size := by rw [hs1, size_sem]; exact hsz
  obtain ⟨⟨i2, o2, f2⟩, r2⟩ := h3 I s1 i1 hsz1
  set s2 := semXIR I wr s1 with hs2
  have hsz2 : 2 ^ 34 ≤ s2.M.size := by rw [hs2, size_sem]; exact hsz1
  have hB1 : BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s1.M cs ss vv l2 :=
    bldIn_frame hB fun x hx hc ↦ f1 x hx (by unfold InCells at hc; omega)
  have hB2 : BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s2.M cs ss vv l2 :=
    bldIn_frame hB1 fun x hx hc ↦ f2 x hx (by unfold InCells at hc; omega) (by unfold InCells at hc; omega)
  obtain ⟨⟨i3, o3, f3⟩, r3⟩ := h4 I s2 cs ss vv l2 i2 hsz2 hB2
  set s3 := semXIR I mat s2 with hs3
  have hfin : semXIR I (bldOf scan wr mat) s = s3 := rfl
  rw [hfin]
  refine ⟨?_, i3, by rw [o3, o2, o1], fun x hx hx' hA hX hY ↦ ?_⟩
  swap
  · rw [f3 x hx (by omega) hA, f2 x hx hX hY, f1 x hx (by omega)]
  intro w σ bo γv rv hrun hΘ
  obtain ⟨hRS, hbo, hadm, hγ, hrv⟩ := hdec w σ ss vv l2 bo γv rv hrun
  subst hbo hγ hrv
  have hΘ' : 1288 ≤ (agreeOf cs ss vv l2).card := hΘ
  obtain ⟨xs, hxA, hxs⟩ := r1 hRS hadm hΘ'
  have hxs2 : XsAt s2.M xs := ⟨fun k hk ↦ by
    rw [f2 _ (by simp only [xsB, hscB, hr]; omega) (by simp only [xsB, hscB, hmX]; omega)
      (by simp only [xsB, hscB, hmY]; omega)]
    exact hxs.1 k hk, hxs.2⟩
  have hinj : Set.InjOn xs ((range 1288 : Finset ℕ) : Set ℕ) := by
    intro a ha c hc e
    simp only [coe_range, Set.mem_Iio] at ha hc
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (ne_of_lt (hxs.2 a c h hc))
    · exact absurd e (ne_of_gt (hxs.2 c a h ha))
  have hcard : ((range 1288).image xs).card = 1288 := by
    rw [card_image_of_injOn hinj, card_range]
  obtain ⟨hX, hY⟩ := r2 (wordOf cs) xs hB1.word hxs
  refine ⟨(range 1288).image xs, fun x hx ↦ ?_, hcard, i3, by rw [hs3, size_sem]; exact hsz2,
    AmatK bFmt (wordOf cs) ss vv (decBo (l2Val l2)) ((range 1288).image xs), xs,
    r3 xs hRS hadm hxs2, rfl, fun k hk ↦ ?_, fun k hk u i ↦ ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    exact hxA k (mem_range.1 hk)
  · have hk' : k < 1288 := hk
    rw [rdK_congr (f3 _ (by simp only [hmX, hr]; omega) (by simp only [hmX, hscM]; omega)
      (by simp only [hmX, hmA, hdD, hnr]; omega))]
    exact hX k hk'
  · have hk' : k < 1288 := hk
    have hu := LeanVM.Protocol.Whir.bitsToNat_lt u
    have hi := i.isLt
    have hΘv : (Lvm6.Whir.PQ.TermP1.V2 bFmt).N.Θ = 1288 := rfl
    rw [hΘv]
    rw [rdK_congr (f3 _ (by simp only [hmY, hr]; omega) (by simp only [hmY, hscM]; norm_num at hu ⊢; omega)
      (by simp only [hmY, hmA, hdD, hnr]; omega))]
    exact hY k hk' u i
  · exact span_kerD_K bFmt (wordOf cs) ss vv (decBo (l2Val l2)) (gv (decGam (l2Val l2)))
      ((range 1288).image xs) hcard hadm (by rw [hnr]; norm_num)

end Lvm6.Whir.PQ.BLD


end
-- ===== module BLDMatIface =====
section

/-!
# CN-BLD item 4: the interfaces of `mat`'s phases

`mat = W ; SF ; C ; Z`, all scratch in `[scM, scEnd)`:
* **W** (CN-BLD): the points `X_k` at `mXK + k` and the weights `w_k` at `mW + k` (`WOut`), one `K` word each;
* **SF** (CN-MATSF, `SFOK`): the `E2` row values at `mStage + 2·(743 r + j)` (`StageOK`): rows `r < 152` the sample
  rows `RsA`, rows `152 + kk` the fold coefficients `(RfA j).coeff kk`; its own scratch `[mSF, scEnd)`;
* **C** (CN-BLD): `AmatK` rows `4r + t` from the staging (`AmatK_eq`, `Rs_alg`, `Rf_alg`);
* **Z** (CN-BLD): rows `528 ≤ i < 2^19` zero.
Registers: W, C, Z use `128..303`; SF uses `160..191` (and `24..63` for `E2` operands).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset Polynomial Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
/-- **The staging**: the sample rows and the fold coefficients. -/
def StageOK (M : Mem) (g : Wd E2 (2 ^ 22) (0 + 5)) (xs : ℕ → Fin (2 ^ 22)) (s : Fin (303 + 1) → E2)
    (v : List E2) (bo : OutD) : Prop :=
  (∀ r (hr : r < 152), ∀ j < 743, rdE2 M (mStage + 2 * (743 * r + j)) =
      RsA g xs (coinD bFmt s ⟨r, hr⟩).1.1 (s (ixa ⟨r, hr⟩)) (v.getD r 0) j) ∧
    ∀ kk < 16, ∀ j < 743, rdE2 M (mStage + 2 * (743 * (152 + kk) + j)) = (RfA g xs bFmt bo j).coeff kk

/-- **SF's specification**: from `Inv`, the size and the builder's inputs it keeps `Inv`, the output and every
cell of `[regs, mStage)` and `[mStage + 2·168·743, mSF)`; for a decodable log with an admissible output, columns at
`xsB` and W's output, it leaves the staging. -/
def SFOK (sf : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 34 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 →
      (Inv (semXIR I sf s).M ∧ (semXIR I sf s).o = s.o ∧
        ∀ x, regs ≤ x → (x < mStage ∨ (mStage + 2 * (168 * 743) ≤ x ∧ x < mSF)) →
          rd (semXIR I sf s).M x = rd s.M x) ∧
      ∀ xs : ℕ → Fin (2 ^ 22), LogRS l2 → admD (decBo (l2Val l2)) → XsAt s.M xs → WOut s.M xs →
        StageOK (semXIR I sf s).M (wordOf cs) xs ss vv (decBo (l2Val l2))


end Lvm6.Whir.PQ.BLD
end
section

/-!
# CN-BLD item 4: `mat = W ; SF ; C ; Z` and `MatOK`

`matOK_of`: for any `sf` with `SFOK sf` (CN-MATSF), `MatOK (matOf sf)`; `checked_matOf`: its fuel.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset Polynomial Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

/-- **The matrix builder**: the points and weights, the staging (`sf`), the conversion, the zero rows. -/
def matOf (sf : XIR) : XIR := .seq phW (.seq sf (.seq convC zeroZ))

theorem injOn_of_xsAt {M : Mem} {xs : ℕ → Fin (2 ^ 22)} (h : XsAt M xs) :
    Set.InjOn xs ((range 1288 : Finset ℕ) : Set ℕ) := by
  intro a ha b hb e
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact absurd e (ne_of_lt (h.2 a b h1 hb))
  · exact absurd e.symm (ne_of_lt (h.2 b a h1 ha))

theorem xsAt_frame {M M' : Mem} {xs : ℕ → Fin (2 ^ 22)} (h : XsAt M xs)
    (hf : ∀ k < 1288, rd M' (xsB + k) = rd M (xsB + k)) : XsAt M' xs :=
  ⟨fun k hk ↦ by rw [hf k hk]; exact h.1 k hk, h.2⟩

theorem o_phW (I : Array Word) (s : St) : (semXIR I phW s).o = s.o := sem_oF I _ s (by decide +kernel)
theorem o_convC (I : Array Word) (s : St) : (semXIR I convC s).o = s.o := sem_oF I _ s (by decide +kernel)
theorem o_zeroZ (I : Array Word) (s : St) : (semXIR I zeroZ s).o = s.o := sem_oF I _ s (by decide)

theorem matOK_of {sf : XIR} (hsf : SFOK sf) : MatOK (matOf sf) := by
  intro I s cs ss vv l2 hM hz hB
  have e1 : scM = 8500000000 := rfl
  have e2 : mStage = 8500004096 := rfl
  have e3 : regs = 256 := rfl
  have e4 : mSF = 8500300000 := rfl
  have e5 : xsB = 8400000000 := rfl
  have e6 : mA0 = 1000000000 := rfl
  have e7 : zS = 1000499296 := rfl
  have e8 : zCnt = 261536 := rfl
  have e9 : mXK = 8500000000 := rfl
  have eA : Lvm6.Whir.PQ.Int.layD.mA = 1000000000 := rfl
  have eD : Lvm6.Whir.PQ.Int.layD.dD = 742 := rfl
  have eN : Lvm6.Whir.PQ.Int.layD.nr = 1024 := rfl
  have hw : XGB.wB6 1 = 2080374784 := rfl
  rw [matOf, semXIR_seq, semXIR_seq, semXIR_seq]
  -- W
  obtain ⟨i1, z1, f1, w1⟩ := phW_sem I s hM hz
  have hB1 : BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) (semXIR I phW s).M cs ss vv l2 :=
    bldIn_frame hB fun x hx hc ↦ f1 x hx (by unfold InCells at hc; omega)
  have o1 := o_phW I s
  generalize semXIR I phW s = s1 at i1 z1 f1 w1 hB1 o1 ⊢
  -- SF
  obtain ⟨⟨i2, o2, f2⟩, h2⟩ := hsf I s1 cs ss vv l2 i1 z1 hB1
  have z2 : 2 ^ 34 ≤ (semXIR I sf s1).M.size := by rw [size_sem]; exact z1
  generalize semXIR I sf s1 = s2 at i2 o2 f2 h2 z2 ⊢
  -- C
  obtain ⟨i3, f3, v3⟩ := convC_sem I s2 i2 z2
  have z3 : 2 ^ 34 ≤ (semXIR I convC s2).M.size := by rw [size_sem]; exact z2
  have o3 := o_convC I s2
  generalize semXIR I convC s2 = s3 at i3 f3 v3 z3 o3 ⊢
  -- Z
  obtain ⟨i4, f4, v4⟩ := zeroZ_sem I s3 i3 z3
  have o4 := o_zeroZ I s3
  generalize semXIR I zeroZ s3 = s4 at i4 f4 v4 o4 ⊢
  refine ⟨⟨i4, by rw [o4, o3, o2, o1], fun x hx hx' hA ↦ ?_⟩, fun xs hL hadm hxs i hi j hj ↦ ?_⟩
  · rw [eA, eD, eN] at hA
    rw [f4 x hx (by omega), f3 x hx (by omega), f2 x hx (Or.inl (by omega)), f1 x hx (by omega)]
  · rw [eA, eD]
    rw [eN] at hi
    rw [eD] at hj
    have hxs1 : XsAt s1.M xs := xsAt_frame hxs fun k hk ↦ f1 _ (by omega) (by omega)
    have hst := h2 xs hL hadm hxs1 (w1 xs hxs)
    have hinj := injOn_of_xsAt hxs
    rw [AmatK_eq]
    by_cases hi5 : i < 672
    · have ad : 1000000000 + (742 + 1) * i + j = mA0 + 2972 * (i / 4) + j + 743 * ((⟨i % 4, Nat.mod_lt _
          (by norm_num)⟩ : Fin 4) : ℕ) := by
        simp only [Fin.val_mk]; omega
      rw [ad]
      unfold rdK
      rw [f4 _ (by omega) (by omega)]
      have v := v3 (i / 4) (by omega) j (by omega) ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
      unfold rdK at v
      rw [v]
      by_cases hi4 : i < 608
      · rw [dif_pos hi4, Rs_alg (hinj := hinj), hst.1 (i / 4) (by omega) j (by omega)]
        rfl
      · rw [dif_neg hi4, if_pos hi5, RfK, Rf_alg (hinj := hinj),
          show i / 4 = 152 + (i - 608) / 4 by omega, hst.2 _ (by omega) j (by omega)]
    · rw [dif_neg (by omega), if_neg hi5]
      unfold rdK
      rw [v4 _ (by omega) (by omega)]
      rfl

def cMat17 : ℕ := 1000000000000

theorem checked_matOf {sf : XIR} (h : Checked sf 100000000000 76000) : Checked (matOf sf) cMat17 zMat := by
  have hW : Checked phW 200000000 3014 := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have hC : Checked convC 3000000000 11347 := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have hZ : Checked zeroZ 10000000 24 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have := checked_seq hW (checked_seq h (checked_seq hC hZ))
  exact ⟨this.1, this.2.1, this.2.2.1, le_trans this.2.2.2.1 (by norm_num [cMat17]),
    le_trans this.2.2.2.2 (by norm_num [zMat])⟩

end Lvm6.Whir.PQ.BLD


end


open Lvm6.Whir.PQ.BLD Lvm.X
end

section
-- Link

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module ML1 =====
section

/-! # CN-MATSF links, part 1: constants, embeddings, lanes, the log cells -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir

theorem consts : Lvm6.Whir.PQ.Rep.bS = aS ∧ Lvm6.Whir.PQ.Rep.bV = aV ∧ Lvm6.Whir.PQ.Rep.bL2 = aL ∧
    XGB.wB6 1 = wB2 ∧ xsB = aXs ∧ mXK = aX ∧ mW = aW ∧ mStage = aSt := by decide +kernel

theorem am (x : K) : algebraMap K E2 x = ⟨x, 0⟩ := rfl

theorem ptM_eq (v : ℕ) : ptM v = algebraMap K E2 (Lvm6.Subfield32.point v) := rfl

theorem ptM_B {v : ℕ} (hv : v < 2 ^ 32) : ptM v = algebraMap B32 E2 (ptB v) := by
  rw [ptM_eq, ← ptB_coe hv]; rfl

theorem lanes_image : (univ : Finset (Fin (0 + 5) → Bool)).image Wide.idx = range 32 := by decide

theorem sum_lanes {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ u : Fin (0 + 5) → Bool, f (Wide.idx u) = ∑ ℓ ∈ range 32, f ℓ := by
  rw [← lanes_image, sum_image fun a _ b _ h ↦ Wide.idx_injective h]

theorem bits_lane (u : Fin (0 + 5) → Bool) : bitsToNat u = Wide.idx u := by
  rfl


/-! ## The split's constants -/

theorem WiM_eq {i : ℕ} (hi : i ≤ 4) : WiM i = (vanB i).map (algebraMap B32 E2) := by
  have : 2 ^ i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hi
  rw [WiM, vanB, Polynomial.map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [Polynomial.map_add, map_X, map_C, ptM_B (by simp at hv; omega)]

theorem cBM_eq {i : ℕ} (hi : i ≤ 4) : cBM i = algebraMap B32 E2 (cB i) := by
  have : 2 ^ i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hi
  rw [cBM, cB, vanB, eval_prod, map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [eval_add, eval_X, eval_C, map_add, ptM_B (by omega), ptM_B (by simp at hv; omega)]

theorem W4m_eq : W4m = W4B.map (algebraMap B32 E2) := WiM_eq (le_refl 4)

theorem cEm_eq : cEm = cE := by
  have : cEm = cBM 4 := by unfold cEm cBM; rw [show (2 : ℕ) ^ 4 = 16 from rfl]
  rw [this, cBM_eq (le_refl 4)]; rfl

theorem Nm_eq (inp : ℕ → Word) : Nm inp = Nz (cE * zM inp) := by
  rw [Nm, Nz, W4m_eq, cEm_eq, CharTwo.sub_eq_add]

theorem cBM_ne {i : ℕ} (hi : i ≤ 4) : cBM i ≠ 0 := by
  rw [cBM_eq hi]; exact (map_ne_zero (algebraMap B32 E2)).2 (cB_ne_zero hi)

theorem nov_eq {u : ℕ} : C (scM u) * NovM u = (novelB u).map (algebraMap B32 E2) := by
  rw [scM, NovM, novelB, Polynomial.map_prod, ← prod_inv_distrib, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi4 : i ≤ 4 := by simp at hi; omega
  split
  · rw [WhB, Polynomial.map_mul, Polynomial.map_C, map_inv₀ (algebraMap B32 E2), ← cBM_eq hi4, WiM_eq hi4]
  · rw [inv_one, map_one, mul_one, Polynomial.map_one]

theorem novelB_coe (u : Fin 16) : ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u := by
  rw [basisNovel, Module.Basis.coe_mk]


/-! ## `γ'`, the span points, `P_k`, `X'_c` -/

theorem vanK (a : ℕ) : algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point a)) =
    ∏ v ∈ range 16, (ptM a + ptM v) := by
  rw [vanishingAt, show (2 : ℕ) ^ 4 = 16 from rfl, map_prod]
  exact prod_congr rfl fun v _ ↦ by rw [map_add, ← ptM_eq, ← ptM_eq]

theorem cEm_K : cEm = algebraMap K E2 (vanishingAt 4 (basisVec 4)) := by
  rw [basisVec, vanK, show (2 : ℕ) ^ 4 = 16 from rfl]; rfl

theorem gM_eq (j : ℕ) : gM j = algebraMap K E2 (gam' j) := by
  rw [gM, gam', normVanishingAt, map_mul, map_inv₀, ← cEm_K, basisVec, vanK]

theorem spanM_eq (k v : ℕ) : spanM k v = algebraMap K E2 (spanPt k v) := by
  rw [spanM, spanPt, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split
  · rw [gM_eq]
  · rw [map_zero]

theorem PkM_eq (k : ℕ) (y : E2) : PkM k y = Pk k y := by
  rw [PkM, Pk, div_eq_mul_inv, map_prod]
  simp only [spanM_eq, gM_eq, map_add]

theorem XpM_eq (c : ℕ) (y : E2) : XpM (fun k ↦ PkM k y) c = TermP1.xp6 c y := by
  rw [XpM, TermP1.xp6]
  exact prod_congr rfl fun k _ ↦ by rw [PkM_eq]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module ML2 =====
section

/-! # CN-MATSF links, part 2: the builder's inputs in memory -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
open LeanVM.Protocol.Compile (Ev)

variable {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
  {ss : Fin (303 + 1) → E2} {vv : List E2} {l2 : List Ev}

theorem inE_rd (a : ℕ) : inE (rd M) a = rdE2 M a := rfl

theorem ev_cell (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2) {k : ℕ} (hk : k < 538) :
    inE (rd M) (aL + 2 * k) = l2Val l2 k := by
  rw [inE_rd, ← consts.2.2.1]
  rcases hL k hk with ⟨x, hx⟩ | ⟨x, hx⟩
  · have := hB.evs k hk _ hx
    rw [EvCell] at this; rw [this, l2Val, hx]
  · have := hB.evs k hk _ hx
    rw [EvCell] at this; rw [this, l2Val, hx]

theorem ofFn_getD {n : ℕ} (f : Fin n → E2) {i : ℕ} (hi : i < n) : (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [hi]

theorem take_getD (l : List E2) {i n : ℕ} (hi : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

theorem len_rs (e : ℕ → E2) : (decBo e).rs.length = 11 := by simp [decBo]

theorem rs_getD (e : ℕ → E2) {i : ℕ} (hi : i < 11) : (decBo e).rs.getD i 0 = e (4 * i + 3) := by
  simp only [decBo]; rw [ofFn_getD _ hi]

theorem eq7m_eq (e : ℕ → E2) (r : ℕ → E2) (hr : ∀ i < 7, r i = e (4 * i + 3)) (ℓ : ℕ) :
    eq7m r ℓ = eqAt ((decBo e).rs.take 7) ℓ := by
  rw [eq7m, eqAt, List.length_take, len_rs, show min 7 11 = 7 from rfl]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi : i < 7 := by simpa using hi
  rw [take_getD _ hi, rs_getD _ (by omega), hr i hi]

theorem eqm_eq' (e : ℕ → E2) (r : ℕ → E2) (hr : ∀ i < 4, r i = e (4 * (7 + i) + 3)) (ℓ : ℕ) :
    eqm r ℓ = eqAt (((decBo e).rs.drop 7).take 4) ℓ := by
  rw [eqm, eqAt, List.length_take, List.length_drop, len_rs, show min 4 (11 - 7) = 4 from rfl]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi : i < 4 := by simpa using hi
  rw [take_getD _ hi, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    rs_getD _ (by omega), hr i hi]

theorem r58_eq (e : ℕ → E2) (r : ℕ → E2) (hr : ∀ i < 4, r i = e (4 * (7 + i) + 3)) :
    ∏ i ∈ range 4, r i = TermP1.midProd (decBo e).rs := by
  exact prod_congr rfl fun i hi ↦ by
    have hi := mem_range.mp hi
    rw [hr i hi, rs_getD _ (by omega)]

/-! ## `V_15` and the novel `V` -/

theorem decBo_ζ (e : ℕ → E2) : (decBo e).ζ = e 80 := rfl

theorem h_getD (e : ℕ → E2) {c : ℕ} (hc : c < 35) : (decBo e).h.getD c 0 = e (44 + c) := by
  simp only [decBo]; rw [ofFn_getD _ hc]

theorem V_getD (e : ℕ → E2) {u : ℕ} (hu : u < 15) : (decBo e).V.getD u 0 = e (81 + u) := by
  simp only [decBo]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hu), ← List.getD_eq_getElem?_getD,
    ofFn_getD _ hu]

theorem V_getD15 (e : ℕ → E2) : (decBo e).V.getD 15 0 = TermP1.implied (decBo e).rs (decBo e).h
    (List.ofFn fun u : Fin 15 ↦ e (81 + u)) (e 80) := by
  simp only [decBo]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

variable (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2)
include hB hL

theorem zM_eq : zM (rd M) = (decBo (l2Val l2)).ζ := by
  rw [decBo_ζ, zM, show aL + 160 = aL + 2 * 80 from rfl, ev_cell hB hL (by omega)]

theorem rM_eq {i : ℕ} (hi : i < 4) : rM (rd M) i = l2Val l2 (4 * (7 + i) + 3) := by
  rw [rM, show aL + 62 + 8 * i = aL + 2 * (4 * (7 + i) + 3) by omega, ev_cell hB hL (by omega)]

theorem V15M_eq : V15M (rd M) (zM (rd M)) = (decBo (l2Val l2)).V.getD 15 0 := by
  rw [V_getD15, V15M, TermP1.implied, div_eq_mul_inv, r58_eq _ _ fun i hi ↦ rM_eq hB hL hi, zM_eq hB hL, decBo_ζ, TermP1.hAt17]
  refine congrArg (· * _) (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun c hc ↦ ?_
    have hc : c < 35 := by simpa using hc
    rw [XpM_eq, h_getD _ hc, hM, show aL + 88 + 2 * c = aL + 2 * (44 + c) by omega, ev_cell hB hL (by omega),
      mul_comm]
  · refine sum_congr rfl fun u hu ↦ ?_
    have hu : u < 15 := by simpa using hu
    rw [eqm_eq' _ _ (fun i hi ↦ rM_eq hB hL hi), VM, ofFn_getD _ hu,
      show aL + 162 + 2 * u = aL + 2 * (81 + u) by omega, ev_cell hB hL (by omega)]

theorem VuM_eq {u : ℕ} (hu : u < 16) :
    VuM (rd M) (V15M (rd M) (zM (rd M))) u = (decBo (l2Val l2)).V.getD u 0 := by
  rw [VuM]
  split
  · subst_vars; exact V15M_eq hB hL
  · rw [V_getD _ (by omega), VM, show aL + 162 + 2 * u = aL + 2 * (81 + u) by omega, ev_cell hB hL (by omega)]

theorem VcM_eq : VcM (rd M) (V15M (rd M) (zM (rd M))) = VpolB (decBo (l2Val l2)) := by
  rw [VcM, VpolB, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [novelB_coe, ← nov_eq, map_mul, mul_assoc, VuM_eq hB hL u.isLt]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module ML3 =====
section

/-! # CN-MATSF links, part 3: the points, weights, columns; the rows -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
open LeanVM.Protocol.Compile (Ev)

variable {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
  {ss : Fin (303 + 1) → E2} {vv : List E2} {l2 : List Ev} {xs : ℕ → Fin (2 ^ 22)}

theorem XK_eq (hW : WOut M xs) {k : ℕ} (hk : k < 1288) : XK (rd M) k = XA xs k := by
  rw [← (hW k hk).1, consts.2.2.2.2.2.1]; rfl

theorem WK_eq (hW : WOut M xs) {k : ℕ} (hk : k < 1288) : WK (rd M) k = wA xs k := by
  rw [← (hW k hk).2, consts.2.2.2.2.2.2.1]; rfl

theorem QK_eq (hX : XsAt M xs) {k : ℕ} (hk : k < 1288) : QK (rd M) k = xs k := by
  rw [QK, ← consts.2.2.2.2.1]; exact hX.1 k hk

theorem bits_lane' (u : Fin (0 + 5) → Bool) : LeanVM.Protocol.Whir.bitsToNat u = Wide.idx u := by
  rfl
theorem Gw_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) {k : ℕ} (hk : k < 1288) (u : Fin (0 + 5) → Bool) :
    Gw (rd M) (QK (rd M) k) (Wide.idx u) = wordOf cs u (xs k) := by
  have := hB.word (xs k) u
  rw [bits_lane', consts.2.2.2.1, show (2 : ℕ) ^ (0 + 5) = 32 from rfl] at this
  rw [Gw, QK_eq hX hk, inE_rd]
  exact this

theorem dot_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) {k : ℕ} (hk : k < 1288) (f : ℕ → E2) :
    ∑ ℓ ∈ range 32, Gw (rd M) (QK (rd M) k) ℓ * f ℓ = ∑ u, f (Wide.idx u) * wordOf cs u (xs k) := by
  rw [← sum_lanes]
  exact sum_congr rfl fun u _ ↦ by rw [Gw_eq hB hX hk, mul_comm]

theorem prod_eq (hW : WOut M xs) {k : ℕ} (ξ : E2) :
    ∏ k' ∈ (range 1288).erase k, (ξ + XK (rd M) k') = ∏ k' ∈ (range 1288).erase k, (ξ - XA xs k') :=
  prod_congr rfl fun k' hk' ↦ by
    rw [XK_eq hW (by simp at hk'; omega), CharTwo.sub_eq_add]

theorem cS_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) (hW : WOut M xs) {k : ℕ} (hk : k < 1288)
    (ξ α : E2) : cS (rd M) ξ α k = cA (wordOf cs) xs ξ α k := by
  rw [cS, cA, WK_eq hW hk, prod_eq hW, dot_eq hB hX hk, SE]

theorem coin_val (s : Fin (303 + 1) → E2) (l : Fin 152) :
    ((coinD bFmt s l).1 : E2) = if (s (ixi l)).im ≠ 0 then s (ixi l) else gen0 := by
  unfold coinD; dsimp only; by_cases h : (s (ixi l)).im ≠ 0 <;> simp [h]

theorem RSl_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) (hW : WOut M xs) {l : ℕ} (hl : l < 152)
    (j : ℕ) : RSl (rd M) l j =
      RsA (wordOf cs) xs (coinD bFmt ss ⟨l, hl⟩).1.1 (ss (ixa ⟨l, hl⟩)) (vv.getD l 0) j := by
  have hs : ∀ i (hi : i < 304), inE (rd M) (aS + 2 * i) = ss ⟨i, hi⟩ := fun i hi ↦ by
    rw [inE_rd, ← consts.1]; exact hB.smp ⟨i, hi⟩
  have hξ : xiM (rd M) l = (coinD bFmt ss ⟨l, hl⟩).1.1 := by
    rw [xiM, show aS + 4 * l = aS + 2 * (2 * l) by omega, hs _ (by omega), coin_val]
    rfl
  have hα : inE (rd M) (aS + 2 * (2 * l + 1)) = ss (ixa ⟨l, hl⟩) := hs _ _
  have hv : inE (rd M) (aV + 2 * l) = vv.getD l 0 := by rw [inE_rd, ← consts.2.1]; exact hB.ans l hl
  have hsum : ∀ ξ α : E2, ∑ k ∈ range 1288, XK (rd M) k ^ j * cS (rd M) ξ α k =
      ∑ k ∈ range 1288, XA xs k ^ j * cA (wordOf cs) xs ξ α k := fun ξ α ↦ sum_congr rfl fun k hk ↦ by
    rw [XK_eq hW (by simpa using hk), cS_eq hB hX hW (by simpa using hk)]
  rw [RSl, RS, RsA, hξ, hα, hv, CharTwo.sub_eq_add, hsum]


/-! ## The fold rows -/


open Lvm6.Whir.PQ.Unfolded Lvm6.Subfield32 Lvm6.Subfield32.Machine
theorem rawE_eq (inp : ℕ → Word) (q : ℕ) (i : Wide.Row128) :
    rawE inp q (rowIndex i) = ((bFmt.coord i.2 (Gw inp q (Wide.idx i.1)) : B32) : E2) := by
  rw [bFmt_coord_code]
  rcases i with ⟨u,a⟩
  have ea : rowIndex (u,a) = 4 * Wide.idx u + a.val := rfl
  rw [ea]
  unfold rawE rawAt Gw inE codeHalf
  have E : 64*q+wB2+(4*Wide.idx u + a.val)/2 = wB2 + 2*(q*32 + Wide.idx u) + a.val/2 := by omega
  have T : (4*Wide.idx u + a.val)%2 = a.val%2 := by omega
  rw [E,T]
  change algebraMap K E2 (point _) = algebraMap K E2 (point _)
  simp only [wK_toBitVec]
  by_cases h : a.val < 2
  · rw [if_pos h, show a.val / 2 = 0 by omega, Nat.add_zero]
  · rw [if_neg h, show a.val / 2 = 1 by omega]

theorem sum_rows {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ range 128, f j = ∑ i : Wide.Row128, f (rowIndex i) := by
  rw [Finset.sum_range]
  exact (Equiv.sum_comp (Equiv.ofBijective Wide17.ri Wide17.ri_bij) (fun k ↦ f k.val)).symm

theorem YM_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2) (hX : XsAt M xs) {k : ℕ} (hk : k < 1288) :
    YM (rd M) k = LrE bFmt (decBo (l2Val l2)) (fun u ↦ wordOf cs u (xs k)) := by
  have hr : ∀ i < 7, inE (rd M) (aL + 6 + 8 * i) = l2Val l2 (4 * i + 3) := fun i hi ↦ by
    rw [show aL + 6 + 8 * i = aL + 2 * (4 * i + 3) by omega, ev_cell hB hL (by omega)]
  rw [YM, sum_rows, LrE]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [rawE_eq, Gw_eq hB hX hk, eq7m_eq _ _ hr]
  rfl

theorem Rj_eq (hW : WOut M xs) (z : E2) {k : ℕ} (hk : k < 1288) : Rj (rd M) z k 1288 = LbA xs (Nz z) k := by
  have : ∏ k' ∈ (range 1288).erase k, (X - C (XK (rd M) k')) = ∏ k' ∈ (range 1288).erase k, (X - C (XA xs k')) :=
    prod_congr rfl fun k' hk' ↦ by rw [XK_eq hW (by simp at hk'; omega)]
  rw [Rj, LbA, WK_eq hW hk, this]

theorem Frow (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2) (hX : XsAt M xs) (hW : WOut M xs) (m j : ℕ) :
    ∑ k ∈ range 1288, XK (rd M) k ^ j * (YM (rd M) k * (Rj (rd M) (zeta' (decBo (l2Val l2))) k 1288).coeff m) +
      ((X ^ j * VcM (rd M) (V15M (rd M) (zM (rd M)))) %ₘ Nz (zeta' (decBo (l2Val l2)))).coeff m =
      (RfA (wordOf cs) xs bFmt (decBo (l2Val l2)) j).coeff m := by
  have hsum : ∑ k ∈ range 1288, XK (rd M) k ^ j * (YM (rd M) k *
      (Rj (rd M) (zeta' (decBo (l2Val l2))) k 1288).coeff m) = ∑ k ∈ range 1288,
      (C (XA xs k ^ j * LrE bFmt (decBo (l2Val l2)) (fun u ↦ wordOf cs u (xs k))) *
        LbA xs (Nz (zeta' (decBo (l2Val l2)))) k).coeff m := sum_congr rfl fun k hk ↦ by
    have hk : k < 1288 := by simpa using hk
    rw [coeff_C_mul, XK_eq hW hk, YM_eq hB hL hX hk, Rj_eq hW _ hk, mul_assoc]
  rw [RfA, coeff_sub, finsetSum_coeff, CharTwo.sub_eq_add, VcM_eq hB hL, hsum]

theorem natDeg_VpolB (bo : OutD) : (VpolB bo).natDegree < 16 := by
  have : (VpolB bo).natDegree ≤ 15 := by
    refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, novelB_coe, natDegree_novelB u.isLt]; omega
  omega

end Lvm6.Whir.PQ.BLD.MQ

end

end

section
-- Dual
namespace Lvm6.Whir.PQ.BLD
open LeanVM.Parameters Lvm6.PQFields Lvm6.Subfield32
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem tau_re_eq_zero {z : E2} (hr : z.re = 0) : bFmt.coord 0 z = 0 := by
  apply Subtype.ext
  have h : ((bFmt.coord 0 z : B32) : E2) = ((bFmt.coord 0 0 : B32) : E2) := by
    rw [tau_fmt,tau_fmt,hr]; rfl
  rw [map_zero] at h
  exact h

theorem tau_mul_x (z : E2) :
    bFmt.coord 0 (xE * z) = bFmt.coord 1 z * bFmt.coord 0 (xE*xE) := by
  let T : E2 →ₗ[B32] B32 := (bFmt.coord 0).comp (LinearMap.mulLeft B32 xE)
  have h : T = (bFmt.coord 0 (xE*xE)) • bFmt.coord 1 := by
    apply bFmt.ext
    intro i
    change bFmt.coord 0 (xE * bFmt i) = _ * bFmt.coord 1 (bFmt i)
    rw [Module.Basis.coord_apply bFmt 1, bFmt.repr_self, Finsupp.single_apply]
    fin_cases i
    · rw [if_neg (by decide),mul_zero]
      have e : bFmt 0 = 1 := by rw [bFmt_apply]; rfl
      have e' : xE = bFmt 1 := by rw [bFmt_apply]; rfl
      change bFmt.coord 0 (xE * bFmt 0) = 0
      rw [e,mul_one,e',Module.Basis.coord_apply,bFmt.repr_self,Finsupp.single_apply,if_neg (by decide)]
    · rw [if_pos (by decide),mul_one]
      change bFmt.coord 0 (xE * bFmt 1) = bFmt.coord 0 (xE*xE)
      rw [show bFmt 1 = xE by rw [bFmt_apply]; rfl]
    · rw [if_neg (by decide),mul_zero]
      apply tau_re_eq_zero
      change (xE * bFmt 2).re = 0
      rw [show bFmt 2 = omega by rw [bFmt_apply]; rfl]
      exact (re_im_alg_mul_omega xK).1
    · rw [if_neg (by decide),mul_zero]
      apply tau_re_eq_zero
      change (xE * bFmt 3).re = 0
      rw [show bFmt 3 = xE * omega by rw [bFmt_apply]; rfl]
      rw [← mul_assoc,xE,← map_mul]
      exact (re_im_alg_mul_omega (xK*xK)).1
  rw [mul_comm (bFmt.coord 1 z)]
  have hh := congrArg (fun f : E2 →ₗ[B32] B32 ↦ f z) h
  simpa only [T, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul] using hh

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem tau_mul_x_ne : bFmt.coord 0 (xE*xE) ≠ 0 := by
  intro h
  have hz : xE = 0 := TermP1.tau_nondeg bFmt (fun e ↦ by
    change bFmt.coord 0 (xE * e) = 0
    rw [tau_mul_x,h,mul_zero])
  apply bFmt.ne_zero (1 : Fin 4)
  rw [bFmt_apply]; exact hz

theorem highHalf (z : E2) :
    ((bFmt.coord 0 (xE*z) : B32) : E2) * ((bFmt.coord 0 (xE*xE) : B32) : E2)⁻¹ =
      ((bFmt.coord 1 z : B32) : E2) := by
  exact congrArg (fun x : B32 ↦ (x : E2)) (show bFmt.coord 0 (xE*z) * (bFmt.coord 0 (xE*xE))⁻¹ =
    bFmt.coord 1 z by rw [tau_mul_x,mul_inv_cancel_right₀ tau_mul_x_ne])

end
end Lvm6.Whir.PQ.BLD
end

section
-- ScanStart

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module ScanAlg =====
section

/-!
# CN-SCAN: the column values in computable closed form

The scan computes, at every column `x`, the response `Resp(x)` and `qw(x) = τ(G_E(x))`
(`qwClosed`). `G_E` contains `W = (γ_0·V) mod N`, a polynomial of degree `< 16` whose coefficients
FORMAT §3 gets from the novel-basis product of `γ_0` and `V`. The scan avoids the novel-basis
product: it evaluates `W` by **Lagrange interpolation at the 16 nodes `z_r = ω + point r`**, which lie
outside `K` (so outside every column), with node values from interpolation on `U_4 = point(0..15)`:

* `P = γ_0·V = A + W_4·B` (`A = P mod W_4`, `B = P div W_4`, `W_4 = Π_{v<16}(X + point v)` monic);
* `W = P mod (W_4 − ζ') = A + ζ'·B` (`modNz_split`);
* `A` agrees with `P` on `U_4`, so `A(z) = Σ_s P(u_s)·L_s(z)` (Lagrange on `U_4`);
* `B(z_r) = (P(z_r) − A(z_r)) / W_4(z_r)`, `W_4(z_r) ≠ 0` (`z_r ∉ K`);
* `W(x) = Σ_r W(z_r)·L'_r(x)` (Lagrange on the `z_r`): **`wpol_eval`**.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan

open Polynomial Finset LeanVM.Parameters Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
  Lvm6.Whir.PQ.BLD

/-! ## Lagrange interpolation, evaluated -/

/-- **Lagrange's formula at any point**: a polynomial of degree `< n` from its values at `n`
distinct nodes. -/
theorem lagrange_eval {n : ℕ} (y : Fin n → E2) (hy : Function.Injective y) (f : E2[X])
    (hf : f.degree < n) (z : E2) :
    f.eval z = ∑ r, f.eval (y r) * ∏ s ∈ univ.erase r, (z - y s) / (y r - y s) := by
  have hinj : Set.InjOn y (univ : Finset (Fin n)) := fun a _ b _ h => hy h
  have h := Lagrange.eq_interpolate hinj (f := f) (by rw [card_univ, Fintype.card_fin]; exact hf)
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun r _ => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_inv_mul]

/-! ## The nodes -/

/-- The nodes `u_s = point s` of `U_4` in `E2`. -/
noncomputable def uN (s : Fin 16) : E2 := algebraMap K E2 (Lvm6.Subfield32.point s)

/-- The nodes `z_r = ω + point r`, outside `K`. -/
noncomputable def zN (r : Fin 16) : E2 := omega + uN r

theorem uN_im (s : Fin 16) : (uN s).im = 0 := rfl

theorem uN_inj : Function.Injective uN := fun a b h => by
  have ha : (a : ℕ) < 2 ^ 64 := lt_trans a.isLt (by norm_num)
  have hb : (b : ℕ) < 2 ^ 64 := lt_trans b.isLt (by norm_num)
  exact Fin.ext (Lvm6.Subfield32.point_injOn ha hb ((algebraMap K E2).injective h))

theorem zN_inj : Function.Injective zN := fun a b h => uN_inj (add_left_cancel h)

/-- `W_4` over `E2`. -/
noncomputable def W4E : E2[X] := W4B.map (algebraMap B32 E2)

theorem W4E_monic : W4E.Monic := W4B_monic.map _

theorem natDegree_W4E : W4E.natDegree = 16 := by
  exact natDegree_W4map

theorem W4E_eval (z : E2) : W4E.eval z = ∏ v ∈ range 16, (z + algebraMap K E2 (Lvm6.Subfield32.point v)) := by
  rw [W4E, W4B, vanB, Polynomial.map_prod, eval_prod]
  refine prod_congr rfl fun v hv => ?_
  have hv' : v < 2 ^ 32 := lt_trans (mem_range.1 hv) (by norm_num)
  rw [Polynomial.map_add, map_X, map_C, eval_add, eval_X, eval_C]
  congr 1
  exact ptB_coe hv'

theorem W4E_eval_uN (s : Fin 16) : W4E.eval (uN s) = 0 := by
  rw [W4E_eval]
  refine prod_eq_zero (mem_range.2 s.isLt) ?_
  rw [uN, ← map_add, CharTwo.add_self_eq_zero, map_zero]

theorem W4E_eval_zN_ne (r : Fin 16) : W4E.eval (zN r) ≠ 0 := by
  rw [W4E_eval, prod_ne_zero_iff]
  intro v _ h
  have := congrArg QuadraticAlgebra.im h
  simp only [zN, uN, QuadraticAlgebra.im_add, omega_im, QuadraticAlgebra.im_zero] at this
  have e : ∀ k : K, (algebraMap K E2 k).im = 0 := fun _ => rfl
  rw [e, e] at this
  simp at this

/-! ## `W = P mod N` from `A` and `B` -/

theorem Nz_eq (z : E2) : Nz z = W4E - C z := rfl

theorem degree_W4E : W4E.degree = 16 := by
  rw [degree_eq_natDegree W4E_monic.ne_zero, natDegree_W4E]; rfl

/-- `P mod (W_4 − z) = A + z·B` for `deg P < 32`. -/
theorem modNz_split (P : E2[X]) (hP : P.natDegree < 32) (z : E2) :
    P %ₘ Nz z = P %ₘ W4E + C z * (P /ₘ W4E) := by
  have hAB := modByMonic_add_div P W4E
  refine ((div_modByMonic_unique (P /ₘ W4E) _ (Nz_monic z) ⟨?_, ?_⟩).2)
  · rw [Nz_eq]; linear_combination hAB
  · rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have := degree_modByMonic_lt P W4E_monic
      rwa [degree_W4E] at this
    · refine degree_le_natDegree.trans_lt ?_
      have h1 := natDegree_C_mul_le z (P /ₘ W4E)
      have h2 := natDegree_divByMonic P W4E_monic
      rw [natDegree_W4E] at h2
      exact_mod_cast (show (C z * (P /ₘ W4E)).natDegree < 16 by omega)

/-! ## `W` by Lagrange at the nodes `z_r` -/

/-- The Lagrange weight of node `r` among `y` at `x`. -/
noncomputable def lag {n : ℕ} (y : Fin n → E2) (r : Fin n) (x : E2) : E2 :=
  ∏ s ∈ univ.erase r, (x - y s) / (y r - y s)

/-- `A(y) = (P mod W_4)(y)` from `P` on `U_4`. -/
noncomputable def aN (P : E2[X]) (y : E2) : E2 := ∑ s, P.eval (uN s) * lag uN s y

/-- The node values `W(z_r) = A(z_r) + z·(P(z_r) − A(z_r))/W_4(z_r)`. -/
noncomputable def wN (P : E2[X]) (z : E2) (r : Fin 16) : E2 :=
  aN P (zN r) + z * ((P.eval (zN r) - aN P (zN r)) / W4E.eval (zN r))

theorem degree_lt16 {f : E2[X]} (h : f.natDegree < 16) : f.degree < ((16 : ℕ) : WithBot ℕ) :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem eval_modW4 (P : E2[X]) (y : E2) : (P %ₘ W4E).eval y = aN P y := by
  have hd := degree_modByMonic_lt P W4E_monic
  rw [degree_W4E] at hd
  rw [lagrange_eval uN uN_inj _ hd y, aN]
  refine sum_congr rfl fun s _ => ?_
  have hAB := congrArg (eval (uN s)) (modByMonic_add_div P W4E)
  rw [eval_add, eval_mul, W4E_eval_uN, zero_mul, add_zero] at hAB
  rw [hAB]; rfl

/-- **`W(x)` by Lagrange at `z_r`**: for `deg P < 32`,
`(P mod (W_4 − z))(x) = Σ_r W(z_r)·L_r(x)`. -/
theorem wpol_eval (P : E2[X]) (hP : P.natDegree < 32) (z x : E2) :
    (P %ₘ Nz z).eval x = ∑ r, wN P z r * lag zN r x := by
  have hd : (P %ₘ Nz z).degree < ((16 : Fin 16 → E2) |> fun _ => ((16 : ℕ) : WithBot ℕ)) := by
    have := degree_modByMonic_lt P (Nz_monic z)
    rwa [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz] at this
  rw [lagrange_eval zN zN_inj _ hd x]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  rw [modNz_split P hP, eval_add, eval_mul, eval_C, eval_modW4, wN]
  congr 2
  have hAB := congrArg (eval (zN r)) (modByMonic_add_div P W4E)
  rw [eval_add, eval_mul, eval_modW4] at hAB
  rw [eq_div_iff (W4E_eval_zN_ne r), ← hAB]
  ring

/-! ## The novel basis, evaluated by products -/

/-- `point v` in `E2`. -/
noncomputable def uK (v : ℕ) : E2 := algebraMap K E2 (Lvm6.Subfield32.point v)

/-- `W_i(y) = Π_{v < 2^i} (y + point v)`. -/
noncomputable def ph (i : ℕ) (y : E2) : E2 := ∏ v ∈ range (2 ^ i), (y + uK v)

/-- `Ŵ_i(y) = W_i(y)/W_i(point 2^i)`. -/
noncomputable def whE (i : ℕ) (y : E2) : E2 := ph i y / ph i (uK (2 ^ i))

/-- `X_u(y)` over the first `n` bits. -/
noncomputable def novE (n u : ℕ) (y : E2) : E2 := ∏ i ∈ range n, if u.testBit i then whE i y else 1

theorem vanB_eval {i : ℕ} (hi : i ≤ 31) (y : E2) : ((vanB i).map (algebraMap B32 E2)).eval y = ph i y := by
  rw [vanB, Polynomial.map_prod, eval_prod, ph]
  refine prod_congr rfl fun v hv => ?_
  have hv' : v < 2 ^ 32 := lt_trans (mem_range.1 hv) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [Polynomial.map_add, map_X, map_C, eval_add, eval_X, eval_C]
  exact congrArg _ (ptB_coe hv')

theorem cB_ph {i : ℕ} (hi : i ≤ 31) : ((cB i : B32) : E2) = ph i (uK (2 ^ i)) := by
  have h2 : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [← vanB_eval hi, cB, eval_map, uK, ← ptB_coe h2]
  exact (Polynomial.eval₂_at_apply (p := vanB i) (algebraMap B32 E2) (ptB (2 ^ i))).symm

theorem whB_eval {i : ℕ} (hi : i ≤ 31) (y : E2) : ((WhB i).map (algebraMap B32 E2)).eval y = whE i y := by
  rw [WhB, Polynomial.map_mul, map_C, eval_mul, eval_C, vanB_eval hi, whE, div_eq_inv_mul, ← cB_ph hi]
  rfl

theorem novelB_eval (u : ℕ) (y : E2) : ((novelB u).map (algebraMap B32 E2)).eval y = novE 4 u y := by
  rw [novelB, Polynomial.map_prod, eval_prod, novE]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i ≤ 31 := by have := mem_range.1 hi; omega
  split_ifs
  · exact whB_eval hi' y
  · simp

theorem novel8_eval (c : ℕ) (y : E2) : ((novel8 c).map (algebraMap B32 E2)).eval y = novE 10 c y := by
  rw [novel8, Polynomial.map_prod, eval_prod, novE]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i ≤ 31 := by have := mem_range.1 hi; omega
  split_ifs
  · exact whB_eval hi' y
  · simp

/-- **The response at `y`**: `Σ_{c<545} point(code_c)·X_c(y)`. -/
theorem resp_eval (rv : List E2) (y : E2) :
    (RespD rv).eval y = ∑ c ∈ range 545, uK (codeAt rv c) * novE 10 c y := by
  rw [RespD, respB, Polynomial.map_sum, eval_finsetSum]
  refine sum_congr rfl fun c _ => ?_
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C, novel8_eval]
  congr 1
  refine ptB_coe ?_
  unfold codeAt; split_ifs <;> exact Nat.mod_lt _ (by norm_num)

theorem gam0_eval (γ : Fin (167 + 1) → E2) (y : E2) :
    (gam0 γ).eval y = ∑ u : Fin 16, γ ⟨152 + u, by omega⟩ * novE 4 u y := by
  rw [gam0, eval_finsetSum]
  refine sum_congr rfl fun u _ => ?_
  rw [eval_mul, eval_C, novelB_eval]

theorem vpol_eval (bo : OutD) (y : E2) :
    (VpolE bo).eval y = ∑ u : Fin 16, bo.V.getD u 0 * novE 4 u y := by
  rw [VpolE, eval_finsetSum]
  refine sum_congr rfl fun u _ => ?_
  rw [eval_mul, eval_C, novelB_eval]

theorem nhat_eval (bo : OutD) (x : E2) : NhatE bo x = whE 4 x + bo.ζ := by
  rw [NhatE, whB_eval (by norm_num)]

theorem natDegree_P (γ : Fin (167 + 1) → E2) (bo : OutD) : (gam0 γ * VpolE bo).natDegree < 32 := by
  have h1 : (gam0 γ).natDegree ≤ 15 := natDegree_sum_le_of_forall_le _ _ fun u _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  have h2 : (VpolE bo).natDegree ≤ 15 := natDegree_sum_le_of_forall_le _ _ fun u _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  have := natDegree_mul_le (p := gam0 γ) (q := VpolE bo)
  omega

/-- `P(y) = γ_0(y)·V(y)`. -/
noncomputable def pE (γ : Fin (167 + 1) → E2) (bo : OutD) (y : E2) : E2 :=
  (∑ u : Fin 16, γ ⟨152 + u, by omega⟩ * novE 4 u y) * ∑ u : Fin 16, bo.V.getD u 0 * novE 4 u y

/-- The node values from `P` at `U_4` and at `z_r` only. -/
noncomputable def wNE (γ : Fin (167 + 1) → E2) (bo : OutD) (r : Fin 16) : E2 :=
  let a := ∑ s, pE γ bo (uN s) * lag uN s (zN r)
  a + zeta' bo * ((pE γ bo (zN r) - a) / ph 4 (zN r))

theorem eval_gamV (γ : Fin (167 + 1) → E2) (bo : OutD) (y : E2) : (gam0 γ * VpolE bo).eval y = pE γ bo y := by
  rw [eval_mul, gam0_eval, vpol_eval]; rfl

theorem wN_eq (γ : Fin (167 + 1) → E2) (bo : OutD) (r : Fin 16) :
    wN (gam0 γ * VpolE bo) (zeta' bo) r = wNE γ bo r := by
  have hw : W4E.eval (zN r) = ph 4 (zN r) := by rw [W4E, W4B]; exact vanB_eval (by norm_num) _
  rw [wN, wNE, hw]
  simp only [aN, eval_gamV]

/-- **`W(x)` from the node values**. -/
theorem wpolE_eval (bo : OutD) (γ : Fin (167 + 1) → E2) (x : E2) :
    (WpolE bo γ).eval x = ∑ r, wNE γ bo r * lag zN r x := by
  rw [WpolE, wpol_eval _ (natDegree_P γ bo)]
  refine sum_congr rfl fun r _ => ?_
  rw [wN_eq]

/-- **`G_E(x)` in closed form** from products, sums and quotients only. -/
theorem ge_closed (G : (Fin (0 + 5) → Bool) → E2) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2) (x : E2) :
    GE bFmt G s v bo γ x =
      (∑ t : Fin 152, γ ⟨t, by omega⟩ * (SE G (alC s t) + v.getD t 0) / (x + xiC s t)) +
        ((∑ u : Fin 16, γ ⟨152 + u, by omega⟩ * novE 4 u x) * LrE bFmt bo G + ∑ r, wNE γ bo r * lag zN r x) /
          (whE 4 x + bo.ζ) := by
  rw [GE, wpolE_eval, nhat_eval, gam0_eval]

end Lvm6.Whir.PQ.BLD.Scan


end

-- ===== module ScanTop =====
section

/-!
# CN-SCAN: the column scan's skeleton and its proof from the parts' specifications

`mkScan pre col = pre ; init ; loopK rC rN 2^22 (col ; rec)`:
* `pre` (the prelude) computes whatever the column body needs from the builder's inputs (`Pre`);
* `col` computes, at column `x = M[rX]`, two words `M[rR]`, `M[rQ]` that are equal iff `x` agrees
  (`x ∈ agreeOf cs ss vv l2`);
* `rec` records `x` at `xsB + k` when it agrees and fewer than `1288` columns are recorded, then
  moves to `x + 1`.

**`scanOK_of`**: the parts' specifications (`PartOK`, `PreSpec`, `ColSpec`, `PreStable`) give
`ScanOK (mkScan pre col)` (CN-BLD's `ScanOK`, verbatim). **`checked_mkScan`**: the parts' static
facts give `Checked (mkScan pre col)` with the composed cost and size.

Registers `64 … 71` are the scan's own (`rC rN rX rK rP rF rG r512`); `rR = 72`, `rQ = 73` carry the
column's two words.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace Lvm6.Whir.PQ.BLD.Scan

open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep Lvm6.Whir.PQ.BLD
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)

/-! ## Registers and the program -/

/-- The column loop's counter. -/ def rC : ℕ := 64
/-- The column count `2^22`. -/ def rN : ℕ := 65
/-- The column `x`. -/ def rX : ℕ := 66
/-- The number `k` of recorded columns. -/ def rK : ℕ := 67
/-- The record pointer `xsB + k`. -/ def rP : ℕ := 68
/-- A flag. -/ def rF : ℕ := 69
/-- A flag. -/ def rG : ℕ := 70
/-- The constant `1288`. -/ def r512 : ℕ := 71
/-- The column's response word. -/ def rR : ℕ := 72
/-- The column's projected-quotient word. -/ def rQ : ℕ := 73

/-- The number of columns. -/ @[irreducible] def nCol : ℕ := 2 ^ 22

theorem nCol_eq : nCol = 2 ^ 22 := by unfold nCol; rfl

/-- **Record** `x` when the two words agree and `k < 1288`; then `x := x + 1`. -/
def recIR : XIR :=
  .seq (.blk [.op .eq rF rR rQ, .op .ltu rG rK r512, .op .and rF rF rG])
    (.seq (.ite rF (.seq (.store rP rX) (.seq (.blk [.op .add rK rK cOne]) (.blk [.op .add rP rP cOne])))
      (.blk []))
      (.blk [.op .add rX rX cOne]))

/-- The scan's initialisation. -/
def initPs : List Prim :=
  [.const rX 0, .const rK 0, .const rP (toWord xsB), .const r512 1288, .const rN (toWord nCol)]

/-- **The scan** from a prelude and a column body. -/
def mkScan (pre col : XIR) : XIR :=
  .seq pre (.seq (.blk initPs) (.loopK rC rN (toWord nCol) (.seq col recIR)))

/-! ## The parts' specifications -/

/-- The registers the prelude may write: every non-constant register. -/
def PreW (i : ℕ) : Prop := 4 ≤ i

/-- The registers the column body may write: every non-constant register except the scan's own. -/
def ColW (i : ℕ) : Prop := 4 ≤ i ∧ (i < 64 ∨ 72 ≤ i)

/-- **A part's static frame**: well formed, it names (below `regs`) only registers of `R`; it keeps the
output and every heap cell outside the scan's scratch `[scS, scM)`. -/
structure PartOK (P : XIR) (R : ℕ → Prop) : Prop where
  wf : WF P
  wr : ∀ i, i < regs → Writes P i → R i
  heap : ∀ (I : Array Word) (s : St), Inv s.M → 2 ^ 34 ≤ s.M.size →
    (semXIR I P s).o = s.o ∧ ∀ i, regs ≤ i → ¬ (scS ≤ i ∧ i < scM) → rd (semXIR I P s).M i = rd s.M i

/-- The columns that agree, as a predicate on `ℕ`. -/
def AgN (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (ss : Fin (303 + 1) → E2) (vv : List E2)
    (l2 : List Ev) (x : ℕ) : Prop :=
  ∃ h : x < 2 ^ 22, (⟨x, h⟩ : Fin (2 ^ 22)) ∈ agreeOf cs ss vv l2

/-- The type of the prelude's postcondition. -/
abbrev PreT : Type :=
  List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → (Fin (303 + 1) → E2) → List E2 → List Ev →
    Mem → Prop

/-- **The prelude's specification**: for a decodable log with an admissible output it establishes
`Pre`. -/
def PreSpec (pre : XIR) (Pre : PreT) : Prop :=
  ∀ (I : Array Word) (s : St) cs ss vv l2, Inv s.M → 2 ^ 34 ≤ s.M.size →
    BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 → LogRS l2 → Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) →
      Pre cs ss vv l2 (semXIR I pre s).M

/-- **The column body's specification**: from `Pre` at column `x < 2^22` it keeps `Pre`, and its two
words are equal iff `x` agrees. -/
def ColSpec (col : XIR) (Pre : PreT) : Prop :=
  ∀ (I : Array Word) (s : St) cs ss vv l2 (x : ℕ), Inv s.M → 2 ^ 34 ≤ s.M.size → Pre cs ss vv l2 s.M →
    rd s.M rX = toWord x → x < 2 ^ 22 →
      Pre cs ss vv l2 (semXIR I col s).M ∧
        (rd (semXIR I col s).M rR = rd (semXIR I col s).M rQ ↔ AgN cs ss vv l2 x)

/-- The cells the scan itself writes: `cTmp`, its registers `64 … 71`, the record `[xsB, xsB + 1288)`. -/
def RecW (i : ℕ) : Prop := i = cTmp ∨ (64 ≤ i ∧ i < 72) ∨ (xsB ≤ i ∧ i < xsB + 1288)

/-- **`Pre` is stable** under the scan's own writes. -/
def PreStable (Pre : PreT) : Prop :=
  ∀ cs ss vv l2 (M M' : Mem), M'.size = M.size → (∀ i, ¬ RecW i → rd M' i = rd M i) → Pre cs ss vv l2 M →
    Pre cs ss vv l2 M'

/-! ## Word facts -/

theorem scB_eq : scB = 8400000000 := rfl
theorem xsB_eq : xsB = 8400000000 := rfl
theorem scS_eq : scS = 8400002048 := rfl
theorem scM_eq : scM = 8500000000 := rfl

theorem tw_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : toWord a = toWord b) : a = b := by
  rw [← toNat_toWord ha, ← toNat_toWord hb, h]

/-! ## The recording step -/

/-- The agreeing columns below `j`, in increasing order. -/
@[irreducible] noncomputable def agL (A : ℕ → Prop) (j : ℕ) : List ℕ :=
  by classical exact (List.range j).filter fun x ↦ decide (A x)

theorem agL_succ (A : ℕ → Prop) (j : ℕ) :
    agL A (j + 1) = agL A j ++ (by classical exact if A j then [j] else []) := by
  classical
  simp only [agL, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : A j <;> simp [h]

theorem agL_mem {A : ℕ → Prop} {j x : ℕ} (h : x ∈ agL A j) : x < j ∧ A x := by
  classical
  simp only [agL, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact h

theorem agL_pairwise (A : ℕ → Prop) (j : ℕ) : (agL A j).Pairwise (· < ·) := by
  classical
  unfold agL
  exact (List.pairwise_lt_range).filter _

/-- The number of recorded columns after columns `< j`. -/
noncomputable def kOf (A : ℕ → Prop) (j : ℕ) : ℕ := min 1288 (agL A j).length

theorem kOf_le (A : ℕ → Prop) (j : ℕ) : kOf A j ≤ (agL A j).length := min_le_right _ _
theorem kOf_le512 (A : ℕ → Prop) (j : ℕ) : kOf A j ≤ 1288 := min_le_left _ _

/-- What the record holds after columns `< j`: the first `kOf A j` agreeing columns at `xsB`. -/
def RecOK (A : ℕ → Prop) (j : ℕ) (M : Mem) : Prop :=
  ∀ i (h : i < kOf A j), (rd M (xsB + i)).toNat = (agL A j)[i]'(lt_of_lt_of_le h (kOf_le A j))


/-! ## The recording step on the machine -/

section Rec

attribute [local irreducible] entryK storeM

variable (I : Array Word) (s : St)

theorem regs_le_size {M : Mem} (hM : Inv M) : regs ≤ M.size := hM.1

/-- The flag block. -/
theorem flag_sem (hM : Inv s.M) {k : ℕ} (hK : rd s.M rK = toWord k) (h512 : rd s.M r512 = 1288)
    (hk : k ≤ 1288) :
    let M₁ := runPrims [.op .eq rF rR rQ, .op .ltu rG rK r512, .op .and rF rF rG] s.M
    (rd M₁ rF = 0 ↔ ¬ (rd s.M rR = rd s.M rQ ∧ k < 1288)) ∧
      ∀ i, i ≠ rF → i ≠ rG → rd M₁ i = rd s.M i := by
  have hs := hM.1
  simp only [regs] at hs
  intro M₁
  have hlt : (toWord k < BitVec.ofNat 64 1288) ↔ k < 1288 := by
    rw [BitVec.lt_def, toNat_toWord (by omega)]; rfl
  refine ⟨?_, fun i h1 h2 => ?_⟩
  · have h69 : rF < s.M.size := by simp only [rF]; omega
    have h70 : rG < s.M.size := by simp only [rG]; omega
    simp only [M₁, runPrims, List.foldl, Prim.run, rd_set, size_set, h69, h70, and_true,
      show rG ≠ rF by decide, show rF ≠ rK by decide, show rF ≠ r512 by decide,
      show rG ≠ rK by decide, show rG ≠ r512 by decide, show rF ≠ rR by decide,
      show rF ≠ rQ by decide, ite_true, ite_false, hK, h512, XOp.eval]
    by_cases e : rd s.M rR = rd s.M rQ <;> by_cases e2 : k < 1288 <;> simp [e, e2, hlt]
  · simp only [M₁, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h1), rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]

theorem wf_recIR : WF recIR := by
  simp +decide [recIR, WF, Prim.dst, rF, rG, rK, rP, rX, cTmp]

theorem hasOutF_recIR : Lvm6.FD.hasOutF recIR = false := rfl

/-- One operation into a register. -/
theorem op1 {M : Mem} (hM : Inv M) {o : XOp} {d a b : ℕ} (hd : d < regs) (i : ℕ) :
    rd (runPrims [.op o d a b] M) i = if i = d then o.eval (rd M a) (rd M b) else rd M i := by
  have hs := hM.1
  simp only [runPrims, List.foldl, Prim.run, rd_set, show d < M.size by omega, and_true]
  by_cases h : i = d
  · subst h; simp
  · simp [Ne.symm h, h]

theorem sem_blk1 (ps : List Prim) (t : St) : semXIR I (.blk ps) t = ⟨runPrims ps t.M, t.o⟩ := rfl

theorem add1 (x : ℕ) : XOp.add.eval (toWord x) (toWord 1) = toWord (x + 1) := add_toWord x 1

/-- **The recording step.** -/
theorem recIR_sem (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size) {j k : ℕ} (hX : rd s.M rX = toWord j)
    (hK : rd s.M rK = toWord k) (hP : rd s.M rP = toWord (xsB + k)) (h512 : rd s.M r512 = 1288)
    (hk : k ≤ 1288) (hj : j < 2 ^ 22) :
    let s' := semXIR I recIR s
    let b := rd s.M rR = rd s.M rQ ∧ k < 1288
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧ rd s'.M rX = toWord (j + 1) ∧
      rd s'.M rK = toWord (if b then k + 1 else k) ∧
      rd s'.M rP = toWord (xsB + if b then k + 1 else k) ∧ rd s'.M r512 = 1288 ∧
      (∀ i, ¬ RecW i → rd s'.M i = rd s.M i) ∧
      (∀ i, xsB ≤ i → i < xsB + k → rd s'.M i = rd s.M i) ∧
      (b → rd s'.M (xsB + k) = toWord j) := by
  intro s' b
  have hs := hM.1
  simp only [regs] at hs
  obtain ⟨hF, hfr⟩ := flag_sem s hM hK h512 hk
  set M₁ := runPrims [.op .eq rF rR rQ, .op .ltu rG rK r512, .op .and rF rF rG] s.M with hM₁
  have hI₁ : Inv M₁ := inv_runPrims (by simp +decide [Prim.dst, rF, rG]) hM
  have hsz₁ : M₁.size = s.M.size := size_runPrims ..
  have hxs : xsB + k < 2 ^ 64 := by simp only [xsB_eq]; omega
  have hxsz : xsB + k < M₁.size := by rw [hsz₁]; simp only [xsB_eq]; omega
  have hreg : regs ≤ xsB + k := by simp only [xsB_eq, regs]; omega
  have hP₁ : rd M₁ rP = toWord (xsB + k) := by rw [hfr rP (by decide) (by decide), hP]
  have hX₁ : rd M₁ rX = toWord j := by rw [hfr rX (by decide) (by decide), hX]
  have hK₁ : rd M₁ rK = toWord k := by rw [hfr rK (by decide) (by decide), hK]
  have h512₁ : rd M₁ r512 = 1288 := by rw [hfr r512 (by decide) (by decide), h512]
  have hfrR : ∀ i, ¬ RecW i → rd M₁ i = rd s.M i := fun i hi =>
    hfr i (fun h => hi (Or.inr (Or.inl (by subst h; decide))))
      (fun h => hi (Or.inr (Or.inl (by subst h; decide))))
  have hfrX : ∀ i, xsB ≤ i → rd M₁ i = rd s.M i := fun i hi =>
    hfr i (by simp only [xsB_eq, rF] at *; omega) (by simp only [xsB_eq, rG] at *; omega)
  have e0 : s' = semXIR I (.blk [.op .add rX rX cOne])
      (if rd M₁ rF = 0 then ⟨M₁, s.o⟩ else
        semXIR I (.seq (.blk [.op .add rK rK cOne]) (.blk [.op .add rP rP cOne]))
          (semXIR I (.store rP rX) ⟨M₁, s.o⟩)) := by
    show semXIR I _ (semXIR I _ (semXIR I (.blk _) s)) = _
    rw [sem_blk1 I _ s, ← hM₁]
    simp only [semXIR]
    split <;> rfl
  refine ⟨inv_sem I wf_recIR hM, Lvm6.FD.sem_oF I recIR s hasOutF_recIR, size_sem I recIR s, ?_⟩
  -- the branch, then the final increment
  obtain ⟨N, hN, hNI, hNsz, hNX, hNK, hNP, hN512, hNf, hNx, hNb⟩ : ∃ N : St,
      s' = semXIR I (.blk [.op .add rX rX cOne]) N ∧ Inv N.M ∧ N.M.size = s.M.size ∧
      rd N.M rX = toWord j ∧ rd N.M rK = toWord (if b then k + 1 else k) ∧
      rd N.M rP = toWord (xsB + if b then k + 1 else k) ∧ rd N.M r512 = 1288 ∧
      (∀ i, ¬ RecW i → rd N.M i = rd s.M i) ∧
      (∀ i, xsB ≤ i → i < xsB + k → rd N.M i = rd s.M i) ∧
      (b → rd N.M (xsB + k) = toWord j) := by
    by_cases hb : b
    · have hF0 : rd M₁ rF ≠ 0 := fun h => (hF.1 h) hb
      rw [if_neg hF0] at e0
      obtain ⟨st1, st2, st3⟩ := store_sem I ⟨M₁, s.o⟩ hI₁ (p := rP) (v := rX) (by decide) (by decide) hP₁ hreg hxs hxsz
      set N₂ := semXIR I (.store rP rX) ⟨M₁, s.o⟩ with hN₂
      have hsz₂ : N₂.M.size = s.M.size := by rw [hN₂, size_sem]; exact hsz₁
      have h2 : ∀ i, i ≠ xsB + k → i ≠ cTmp → rd N₂.M i = rd M₁ i := st2
      have hK₂ : rd N₂.M rK = toWord k := by
        rw [h2 rK (by simp only [xsB_eq, rK]; omega) (by decide), hK₁]
      have hP₂ : rd N₂.M rP = toWord (xsB + k) := by
        rw [h2 rP (by simp only [xsB_eq, rP]; omega) (by decide), hP₁]
      have h1₂ : rd N₂.M cOne = toWord 1 := st3.2 0 (by decide)
      set N₃ := semXIR I (.blk [.op .add rK rK cOne]) N₂ with hN₃
      have hI₃ : Inv N₃.M := inv_runPrims (by simp +decide [Prim.dst, rK]) st3
      have h3 : ∀ i, rd N₃.M i = if i = rK then toWord (k + 1) else rd N₂.M i := fun i => by
        rw [hN₃, sem_blk1, op1 st3 (by decide), hK₂, h1₂, add1]
      have hP₃ : rd N₃.M rP = toWord (xsB + k) := by rw [h3, if_neg (by decide), hP₂]
      have h1₃ : rd N₃.M cOne = toWord 1 := hI₃.2 0 (by decide)
      refine ⟨semXIR I (.blk [.op .add rP rP cOne]) N₃, e0, inv_runPrims (by simp +decide [Prim.dst, rP]) hI₃,
        by rw [sem_blk1, size_runPrims, hN₃, sem_blk1, size_runPrims]; exact hsz₂, ?_⟩
      have h4 : ∀ i, rd (semXIR I (.blk [.op .add rP rP cOne]) N₃).M i =
          if i = rP then toWord (xsB + k + 1) else rd N₃.M i := fun i => by
        rw [sem_blk1, op1 hI₃ (by decide), hP₃, h1₃, add1]
      have hX₂ : rd N₂.M rX = toWord j := by
        rw [h2 rX (by simp only [xsB_eq, rX]; omega) (by decide), hX₁]
      have h512₂ : rd N₂.M r512 = 1288 := by
        rw [h2 r512 (by simp only [xsB_eq, r512]; omega) (by decide), h512₁]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h4, h3, if_neg (by decide), if_neg (by decide), hX₂]
      · rw [h4, h3, if_neg (by decide), if_pos rfl, if_pos hb]
      · rw [h4, if_pos rfl, if_pos hb, Nat.add_assoc]
      · rw [h4, h3, if_neg (by decide), if_neg (by decide), h512₂]
      · intro i hi
        have a1 : i ≠ rP := fun h => hi (Or.inr (Or.inl (by subst h; decide)))
        have a2 : i ≠ rK := fun h => hi (Or.inr (Or.inl (by subst h; decide)))
        rw [h4, h3, if_neg a1, if_neg a2, h2 i (fun h => hi (Or.inr (Or.inr (by subst h; omega))))
          (fun h => hi (Or.inl h)), hfrR i hi]
      · intro i hi1 hi2
        rw [h4, h3, if_neg (by simp only [xsB_eq, rP] at *; omega), if_neg (by simp only [xsB_eq, rK] at *; omega),
          h2 i (by omega) (by simp only [xsB_eq, cTmp] at *; omega), hfrX i hi1]
      · intro _
        rw [h4, h3, if_neg (by simp only [xsB_eq, rP]; omega), if_neg (by simp only [xsB_eq, rK]; omega), st1]
        exact hX₁
    · have hF0 : rd M₁ rF = 0 := by
        by_contra h; exact hb (by by_contra h'; exact h (hF.2 h'))
      rw [if_pos hF0] at e0
      refine ⟨⟨M₁, s.o⟩, e0, hI₁, hsz₁, hX₁, by rw [if_neg hb]; exact hK₁, by rw [if_neg hb]; exact hP₁,
        h512₁, hfrR, fun i hi _ => hfrX i hi, fun h => absurd h hb⟩
  have h5 : ∀ i, rd s'.M i = if i = rX then toWord (j + 1) else rd N.M i := fun i => by
    rw [hN, sem_blk1, op1 hNI (by decide), hNX, show rd N.M cOne = toWord 1 from hNI.2 0 (by decide), add1]
  refine ⟨by rw [h5, if_pos rfl], by rw [h5, if_neg (by decide)]; exact hNK,
    by rw [h5, if_neg (by decide)]; exact hNP,
    by rw [h5, if_neg (by decide)]; exact hN512, fun i hi => ?_, fun i hi1 hi2 => ?_, fun h => ?_⟩ <;> rw [h5]
  · rw [if_neg (fun h => hi (Or.inr (Or.inl (by subst h; decide)))), hNf i hi]
  · rw [if_neg (by simp only [xsB_eq, rX] at *; omega), hNx i hi1 hi2]
  · rw [if_neg (by simp only [xsB_eq, rX]; omega), hNb h]

end Rec

/-! ## The agreement count -/

theorem agL_length_gen {N : ℕ} (S : Finset (Fin N)) (A : ℕ → Prop) (hA : ∀ x, A x ↔ ∃ h : x < N, ⟨x, h⟩ ∈ S) :
    (agL A N).length = S.card := by
  classical
  have e1 : (agL A N).length = ((Finset.range N).filter A).card := by
    simp only [agL, Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
      Multiset.coe_card]
  rw [e1, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply, hA]
  constructor
  · rintro ⟨h, h', hm⟩; exact ⟨⟨x, h⟩, hm, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.isLt, y.isLt, hy⟩

theorem agL_length (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev) :
    (agL (AgN cs ss vv l2) nCol).length = (agreeOf cs ss vv l2).card := by
  rw [nCol_eq]; exact agL_length_gen _ _ fun _ => Iff.rfl

theorem kOf_succ (A : ℕ → Prop) (j : ℕ) [Decidable (A j)] :
    kOf A (j + 1) = if A j ∧ kOf A j < 1288 then kOf A j + 1 else kOf A j := by
  classical
  unfold kOf
  rw [agL_succ]
  by_cases h : A j
  · simp only [h, if_true, List.length_append, List.length_singleton, true_and]
    by_cases h2 : min 1288 (agL A j).length < 1288
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega
  · simp [h]

theorem agL_get_succ_left (A : ℕ → Prop) (j i : ℕ) (h : i < (agL A j).length) :
    (agL A (j + 1))[i]'(by classical rw [agL_succ, List.length_append]; omega) = (agL A j)[i] := by
  classical
  simp only [agL_succ]
  exact List.getElem_append_left h

theorem agL_get_succ_new (A : ℕ → Prop) (j : ℕ) (hA : A j) :
    (agL A (j + 1))[(agL A j).length]'(by classical rw [agL_succ, if_pos hA]; simp) = j := by
  classical
  simp only [agL_succ, if_pos hA]
  simp

/-! ## The scan -/

section Main

attribute [local irreducible] entryK storeM

theorem not_writes_recIR_rC : ¬ Writes recIR rC := by
  simp +decide [recIR, Writes, Prim.dst, rC, rF, rG, rK, rP, rX, cTmp]

theorem wf_body {col : XIR} (hc : WF col) (hcw : ¬ Writes col rC) :
    WF (.loopK rC rN (toWord nCol) (.seq col recIR)) :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, fun h => h.elim hcw not_writes_recIR_rC, hc, wf_recIR⟩

theorem wf_initPs : WF (.blk initPs) := by simp +decide [WF, initPs, Prim.dst, rX, rK, rP, r512, rN]

theorem decS_o (c : ℕ) (t : St) : (decS c t).o = t.o := rfl

/-- The loop invariant after `j` columns. -/
def LoopQ (I : Array Word) (s0 : St) (Corr : Prop) (A : ℕ → Prop) (Pre : Mem → Prop) (j : ℕ) (t : St) : Prop :=
  Inv t.M ∧ t.M.size = s0.M.size ∧ t.o = s0.o ∧ rd t.M rX = toWord j ∧ rd t.M r512 = 1288 ∧
    (∀ i, regs ≤ i → i < scB → rd t.M i = rd s0.M i) ∧
    ∃ k ≤ 1288, rd t.M rK = toWord k ∧ rd t.M rP = toWord (xsB + k) ∧
      (Corr → k = kOf A j ∧ RecOK A j t.M ∧ Pre t.M)

theorem rd_init {M : Mem} (hM : Inv M) (i : ℕ) :
    rd (runPrims initPs M) i =
      if i = rN then toWord nCol else if i = r512 then 1288 else if i = rP then toWord xsB
      else if i = rK then 0 else if i = rX then 0 else rd M i := by
  have hs := hM.1
  simp only [regs] at hs
  have a1 : 65 < M.size := by omega
  have a2 : 66 < M.size := by omega
  have a3 : 67 < M.size := by omega
  have a4 : 68 < M.size := by omega
  have a5 : 71 < M.size := by omega
  simp only [initPs, runPrims, List.foldl, Prim.run, rd_set, size_set, rX, rK, rP, r512, rN, a1, a2, a3,
    a4, a5, and_true]
  by_cases h1 : i = 65
  · subst h1; simp
  by_cases h2 : i = 71
  · subst h2; simp
  by_cases h3 : i = 68
  · subst h3; simp
  by_cases h4 : i = 67
  · subst h4; simp
  by_cases h5 : i = 66
  · subst h5; simp
  simp [h1, h2, h3, h4, h5, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]

/-- The record, read as the columns `xs`. -/
theorem final_xs (A : ℕ → Prop) (S : Finset (Fin (2 ^ 22))) (hA : ∀ x, A x ↔ ∃ h : x < 2 ^ 22, ⟨x, h⟩ ∈ S)
    (M : Mem) (hrec : RecOK A nCol M) (h512 : kOf A nCol = 1288) :
    ∃ xs : ℕ → Fin (2 ^ 22), (∀ k < 1288, xs k ∈ S) ∧ XsAt M xs := by
  have hl : 1288 ≤ (agL A nCol).length := h512 ▸ kOf_le A nCol
  have hb : ∀ i (hi : i < (agL A nCol).length), (agL A nCol)[i] < 2 ^ 22 := fun i hi =>
    lt_of_lt_of_eq (agL_mem (List.getElem_mem hi)).1 nCol_eq
  refine ⟨fun i => if h : i < (agL A nCol).length then ⟨(agL A nCol)[i], hb i h⟩ else 0,
    fun i hi => ?_, fun i hi => ?_, fun i i' hii hi' => ?_⟩
  · have h : i < (agL A nCol).length := by omega
    obtain ⟨h1, h2⟩ := (hA _).1 (agL_mem (List.getElem_mem h)).2
    simp only [dif_pos h]
    exact h2
  · simp only [dif_pos (show i < (agL A nCol).length by omega)]
    exact hrec i (by omega)
  · simp only [dif_pos (show i < (agL A nCol).length by omega),
      dif_pos (show i' < (agL A nCol).length by omega), Fin.mk_lt_mk]
    exact List.pairwise_iff_getElem.1 (agL_pairwise A nCol) i i' (by omega) (by omega) hii

attribute [local irreducible] initPs runPrims

/-- **`ScanOK` from the parts' specifications.** -/
theorem scanOK_of {pre col : XIR} {Pre : PreT} (hp : PartOK pre PreW) (hc : PartOK col ColW)
    (hps : PreSpec pre Pre) (hcs : ColSpec col Pre) (hst : PreStable Pre) : ScanOK (mkScan pre col) := by
  intro I s cs ss vv l2 hInv hsz hB
  classical
  set A := AgN cs ss vv l2 with hA
  set Corr := LogRS l2 ∧ Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) with hCorr
  have hcw : ¬ Writes col rC := fun h => by
    have := hc.wr rC (by decide) h; simp only [ColW, rC] at this; omega
  -- the prelude
  set s1 := semXIR I pre s with hs1
  have hI1 : Inv s1.M := inv_sem I hp.wf hInv
  have hsz1 : s1.M.size = s.M.size := size_sem I pre s
  obtain ⟨ho1, hf1⟩ := hp.heap I s hInv hsz
  have hpre1 : Corr → Pre cs ss vv l2 s1.M := fun ⟨h1, h2⟩ => hps I s cs ss vv l2 hInv hsz hB h1 h2
  -- the initialisation
  let s2 := semXIR I (.blk initPs) s1
  have hI2 : Inv s2.M := inv_sem I wf_initPs hI1
  have hsz2 : s2.M.size = s.M.size := (size_sem I (.blk initPs) s1).trans hsz1
  have hr2 : ∀ i, rd s2.M i =
      if i = rN then toWord nCol else if i = r512 then 1288 else if i = rP then toWord xsB
      else if i = rK then 0 else if i = rX then 0 else rd s1.M i := by
    have hM : s2.M = runPrims initPs s1.M := congrArg St.M (Lvm6.FD.semBlk I initPs s1)
    exact fun i => (congrArg (fun M => rd M i) hM).trans (rd_init hI1 i)
  have hf2 : ∀ i, ¬ RecW i → rd s2.M i = rd s1.M i := fun i hi => by
    rw [hr2]
    have : ∀ r, 64 ≤ r → r < 72 → i ≠ r := fun r h1 h2 h => hi (Or.inr (Or.inl ⟨h ▸ h1, h ▸ h2⟩))
    simp only [rN, r512, rP, rK, rX]
    simp only [this 65 (by decide) (by decide), this 71 (by decide) (by decide),
      this 68 (by decide) (by decide), this 67 (by decide) (by decide), this 66 (by decide) (by decide), ite_false]
  have hN2 : rd s2.M rN = toWord nCol := (hr2 rN).trans (if_pos rfl)
  -- the loop
  have hloop := loopK_run I (c := rC) (n := rN) (.seq col recIR) (LoopQ I s Corr A (Pre cs ss vv l2)) s2 hI2 (by decide) (by decide)
    (by decide) hN2 (by rw [nCol_eq]; norm_num) ?h0 ?hstep
  case h0 =>
    have he : ∀ i, i ≠ rC → i ≠ cTmp → rd (entryK rC rN (toWord nCol) s2.M) i = rd s2.M i :=
      fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    refine ⟨inv_entryK hI2 (by decide), by rw [size_entryK]; exact hsz2, (congrArg St.o (Lvm6.FD.semBlk I initPs s1)).trans ho1, ?_, ?_, ?_, 0,
      by decide, ?_, ?_, ?_⟩
    · show rd (entryK _ _ _ _) rX = _
      exact (he rX (by decide) (by decide)).trans ((hr2 rX).trans rfl)
    · show rd (entryK _ _ _ _) r512 = _
      exact (he r512 (by decide) (by decide)).trans ((hr2 r512).trans rfl)
    · intro i h1 h2
      show rd (entryK _ _ _ _) i = _
      have hnr : ¬ RecW i := by
        clear * - h1 h2; simp only [RecW, cTmp, xsB_eq, scB_eq, regs] at h1 h2 ⊢; omega
      rw [he i (ne_of_gt (lt_of_lt_of_le (by decide : rC < regs) h1)) (ne_of_gt (lt_of_lt_of_le (by decide : cTmp < regs) h1)),
        hf2 i hnr, hf1 i h1 (fun h => (not_le_of_gt (lt_of_lt_of_le h2 (by decide : scB ≤ scS))) h.1)]
    · show rd (entryK _ _ _ _) rK = _
      exact (he rK (by decide) (by decide)).trans ((hr2 rK).trans rfl)
    · show rd (entryK _ _ _ _) rP = _
      exact (he rP (by decide) (by decide)).trans ((hr2 rP).trans rfl)
    · intro hC
      refine ⟨by simp [kOf, agL], fun i h => absurd h (by simp [kOf, agL]), ?_⟩
      refine hst cs ss vv l2 s1.M _ (by show (entryK _ _ _ _).size = _; rw [size_entryK, hsz2, hsz1])
        (fun i hi => ?_) (hpre1 hC)
      show rd (entryK _ _ _ _) i = _
      rw [he i (fun h => hi (Or.inr (Or.inl (by subst h; decide)))) (fun h => hi (Or.inl h)), hf2 i hi]
  case hstep =>
    intro j t hj ⟨hI, hsz', ho, hX, h512, hfr, k, hk, hK, hP, hcorr⟩
    have hj' : j < 2 ^ 22 := nCol_eq ▸ hj
    set t1 := semXIR I col t with ht1
    have hI1 : Inv t1.M := inv_sem I hc.wf hI
    have hsz1 : t1.M.size = s.M.size := by rw [ht1, size_sem]; exact hsz'
    obtain ⟨ho1, hh1⟩ := hc.heap I t hI (by rw [hsz']; exact hsz)
    have hreg1 : ∀ i, i < regs → ¬ ColW i → rd t1.M i = rd t.M i := fun i hi hw =>
      frame I col t hc.wf hI i hi (fun h => hw (hc.wr i hi h))
    have nc : ∀ i, 64 ≤ i → i < 72 → ¬ ColW i := fun i h1 h2 h => by simp only [ColW] at h; omega
    have hX1 : rd t1.M rX = toWord j := by rw [hreg1 rX (by decide) (nc _ (by decide) (by decide)), hX]
    have hK1 : rd t1.M rK = toWord k := by rw [hreg1 rK (by decide) (nc _ (by decide) (by decide)), hK]
    have hP1 : rd t1.M rP = toWord (xsB + k) := by
      rw [hreg1 rP (by decide) (nc _ (by decide) (by decide)), hP]
    have h5121 : rd t1.M r512 = 1288 := by rw [hreg1 r512 (by decide) (nc _ (by decide) (by decide)), h512]
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ :=
      recIR_sem I t1 hI1 (by rw [hsz1]; exact hsz) hX1 hK1 hP1 h5121 hk hj'
    set t2 := semXIR I recIR t1 with ht2
    have e12 : semXIR I (.seq col recIR) t = t2 := rfl
    rw [e12]
    set b := rd t1.M rR = rd t1.M rQ ∧ k < 1288 with hb
    have hd : ∀ i, i ≠ rC → rd (decS rC t2).M i = rd t2.M i := fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS r1 (by decide), by rw [size_decS, r3, hsz1], by rw [decS_o, r2, ho1, ho],
      by rw [hd rX (by decide), r4], by rw [hd r512 (by decide), r7], ?_, if b then k + 1 else k,
      by clear * - hb hk; split <;> omega, by rw [hd rK (by decide), r5], by rw [hd rP (by decide), r6], ?_⟩
    · intro i h1 h2
      have hnr : ¬ RecW i := by clear * - h1 h2; simp only [RecW, cTmp, xsB_eq, scB_eq, regs] at h1 h2 ⊢; omega
      rw [hd i (ne_of_gt (lt_of_lt_of_le (by decide : rC < regs) h1)), r8 i hnr,
        hh1 i h1 (fun h => (not_le_of_gt (lt_of_lt_of_le h2 (by decide : scB ≤ scS))) h.1), hfr i h1 h2]
    · intro hC
      obtain ⟨hkk, hrec, hpre⟩ := hcorr hC
      obtain ⟨hpre1, hag⟩ := hcs I t cs ss vv l2 j hI (by rw [hsz']; exact hsz) hpre hX hj'
      have hbA : b ↔ (A j ∧ kOf A j < 1288) := by rw [hb, hag, hkk]
      have hkn : (if b then k + 1 else k) = kOf A (j + 1) := by
        rw [kOf_succ]
        by_cases h : b
        · rw [if_pos h, if_pos (hbA.1 h), hkk]
        · rw [if_neg h, if_neg (fun h' => h (hbA.2 h')), hkk]
      refine ⟨hkn, fun i hi => ?_, ?_⟩
      · rw [hd (xsB + i) (ne_of_gt (lt_of_lt_of_le (by decide : rC < xsB) (Nat.le_add_right _ _)))]
        have hl := kOf_le A j
        by_cases hik : i < k
        · rw [r9 (xsB + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hik _),
            hh1 (xsB + i) (le_trans (by decide : regs ≤ xsB) (Nat.le_add_right _ _)) (by clear * - hik hk; simp only [xsB_eq, scS_eq]; omega),
            hrec i (by omega), agL_get_succ_left A j i (by omega)]
        · have hbt : b := by
            by_contra h; rw [← hkn, if_neg h] at hi; omega
          have hik' : i = k := by rw [← hkn, if_pos hbt] at hi; clear * - hi hik; omega
          subst hik'
          have hlen : i = (agL A j).length := by
            have := (hbA.1 hbt).2; unfold kOf at this hkk; clear * - this hkk; omega
          rw [r10 hbt, toNat_toWord (by omega)]
          have := agL_get_succ_new A j (hbA.1 hbt).1
          simp only [hlen]; exact this.symm
      · have h2 : Pre cs ss vv l2 t2.M := hst cs ss vv l2 t1.M t2.M r3 r8 hpre1
        exact hst cs ss vv l2 t2.M (decS rC t2).M (size_decS ..)
          (fun i hi => hd i (fun h => hi (Or.inr (Or.inl (by subst h; decide))))) h2
  have e : semXIR I (mkScan pre col) s = semXIR I (.loopK rC rN (toWord nCol) (.seq col recIR)) s2 := rfl
  rw [e]
  obtain ⟨hI, -, ho, -, -, hfr, k, -, -, -, hcorr⟩ := hloop
  refine ⟨⟨hI, ho, fun x h1 h2 => hfr x h1 h2⟩, fun hR hadm hcard => ?_⟩
  obtain ⟨hkk, hrec, -⟩ := hcorr ⟨hR, hadm⟩
  have hlen := agL_length cs ss vv l2
  have h512 : kOf A nCol = 1288 := by unfold kOf; rw [hlen]; exact min_eq_left hcard
  exact final_xs A (agreeOf cs ss vv l2) (fun _ => Iff.rfl) _ hrec h512

end Main

/-! ## The static facts -/

theorem recIR_cost : cost recIR 0 = 17 ∧ sizeIR recIR = 19 := by decide

theorem initPs_cost : blkSteps initPs.length = 9 := rfl

theorem toNat_nCol : (toWord nCol).toNat = 2 ^ 22 := by rw [nCol_eq]; rfl

/-- **The static facts of the scan** from those of its parts. -/
theorem checked_mkScan {pre col : XIR} {Cp Zp Cc Zc : ℕ} (hp : Checked pre Cp Zp) (hc : Checked col Cc Zc)
    (hcw : ¬ Writes col rC) :
    Checked (mkScan pre col) (Cp + 2 ^ 22 * (Cc + 25) + 19) (Zp + Zc + 45) := by
  obtain ⟨w, f, o, c, z⟩ := hp
  obtain ⟨w', f', o', c', z'⟩ := hc
  have hW : WF (mkScan pre col) :=
    ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).1 w, wf_initPs,
      wf_body ((Lvm6.Subfield32.Static.wellFormed_iff _).1 w') hcw⟩
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).2 hW, ?_, ?_, ?_, ?_⟩
  · simp only [mkScan, Lvm6.Subfield32.Static.fixed, f, f', Bool.true_and, Bool.and_true]; rfl
  · simp only [mkScan, Lvm6.FD.hasOutF, o, o', Bool.false_or, Bool.or_false]; rfl
  · simp only [mkScan, cost, recIR_cost.1, initPs_cost, toNat_nCol]
    generalize (2 : ℕ) ^ 22 = T
    have := Nat.mul_le_mul_left T (show cost col 0 + 17 + 1 + 3 ≤ Cc + 25 by omega)
    linarith
  · simp only [mkScan, sizeIR, recIR_cost.2, initPs_cost]
    omega

/-- **The caps**: a prelude within `Cp ≤ 10^13`, `Zp` and a column body within `Cc ≤ 2·10^7`, `Zc` with
`Zp + Zc ≤ 59955` give `Checked (mkScan pre col) cScan zScan`. -/
theorem checked_mkScan_caps {pre col : XIR} {Cp Zp Cc Zc : ℕ} (hp : Checked pre Cp Zp)
    (hc : Checked col Cc Zc) (hcw : ¬ Writes col rC) (hCp : Cp ≤ 10 ^ 12) (hCc : Cc ≤ 2 * 10 ^ 7)
    (hZ : Zp + Zc + 45 ≤ zScan) : Checked (mkScan pre col) cScan zScan := by
  obtain ⟨w, f, o, c, z⟩ := checked_mkScan hp hc hcw
  refine ⟨w, f, o, ?_, z.trans hZ⟩
  have := Nat.mul_le_mul_left (2 ^ 22) (show Cc + 25 ≤ 2 * 10 ^ 7 + 25 by omega)
  have e : cScan = 85000000000000 := rfl
  rw [e]
  have e2 : (2 : ℕ) ^ 22 * (2 * 10 ^ 7 + 25) = 83886184857600 := by norm_num
  linarith

end Lvm6.Whir.PQ.BLD.Scan


end

-- ===== module ScanCol =====
section

/-!
# CN-SCAN: agreement at a column, from the cells

`agN_iff`: under the builder's inputs, a decodable log and an admissible output, column `x` agrees
(`AgN`) iff `respV M x = qV M x`, two explicit values computed from the cells only: the response at
`point x` as `Σ_{c<545} point(code_c)·X_c(point x)`, and `τ(G_E(point x))` with `G_E` in the closed
form of `ge_closed` (products, sums and quotients), all of its inputs read from the cells.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan

open Polynomial Finset LeanVM.Parameters Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
  Lvm6.Whir.PQ.BLD RecursionFast Lvm.X Lvm6.X Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)

/-- The event values held at `bL2`. -/
noncomputable def eM (M : Mem) (k : ℕ) : E2 := rdE2 M (Rep.bL2 + 2 * k)

/-- The column's lanes held at `wB6 1`. -/
noncomputable def gM (M : Mem) (x : ℕ) (u : Fin (0 + 5) → Bool) : E2 :=
  rdE2 M (XGB.wB6 1 + 2 * (x * 2 ^ (0 + 5) + LeanVM.Protocol.Whir.bitsToNat u))

/-- The sample held at `bS`. -/
noncomputable def sM (M : Mem) (k : Fin (303 + 1)) : E2 := rdE2 M (Rep.bS + 2 * (k : ℕ))

/-- The answers held at `bV`. -/
noncomputable def vM (M : Mem) : List E2 := List.ofFn fun t : Fin 152 => rdE2 M (Rep.bV + 2 * (t : ℕ))

/-- **The response at `point x`**, from the cells. -/
noncomputable def respV (M : Mem) (x : ℕ) : E2 :=
  ∑ c ∈ range 545, uK (codeAt (decRv (eM M)) c) * novE 10 c (uK x)

/-- **`G_E(point x)`**, from the cells (`ge_closed`'s right side). -/
noncomputable def gV (M : Mem) (x : ℕ) : E2 :=
  let bo := decBo (eM M)
  let γ : Fin (167 + 1) → E2 := gv (decGam (eM M))
  let s := sM M
  let G := gM M x
  let y := uK x
  (∑ t : Fin 152, γ ⟨t, by omega⟩ * (SE G (alC s t) + (vM M).getD t 0) / (y + xiC s t)) +
    ((∑ u : Fin 16, γ ⟨152 + u, by omega⟩ * novE 4 u y) * LrE bFmt bo G + ∑ r, wNE γ bo r * lag zN r y) /
      (whE 4 y + bo.ζ)

/-- **`τ(G_E(point x))`**, from the cells: `point(contract(re) mod 2^32)`. -/
noncomputable def qV (M : Mem) (x : ℕ) : E2 :=
  uK (Lvm6.Subfield32.decode (gV M x).re.toBitVec.toNat % 2 ^ 32)

theorem decBo_congr {e e' : ℕ → E2} (h : ∀ k < 538, e k = e' k) : decBo e = decBo e' := by
  simp only [decBo]
  have h1 : (List.ofFn fun r : Fin 11 ↦ e (4 * r + 3)) = List.ofFn fun r : Fin 11 ↦ e' (4 * r + 3) :=
    List.ofFn_inj.2 (funext fun r => h _ (by omega))
  have h2 : (List.ofFn fun c : Fin 35 ↦ e (44 + c)) = List.ofFn fun c : Fin 35 ↦ e' (44 + c) :=
    List.ofFn_inj.2 (funext fun c => h _ (by omega))
  have h3 : (List.ofFn fun u : Fin 15 ↦ e (81 + u)) = List.ofFn fun u : Fin 15 ↦ e' (81 + u) :=
    List.ofFn_inj.2 (funext fun u => h _ (by omega))
  rw [h1, h2, h3, h 80 (by omega)]

theorem decGam_congr {e e' : ℕ → E2} (h : ∀ k < 538, e k = e' k) : decGam e = decGam e' :=
  List.ofFn_inj.2 (funext fun k => h _ (by omega))

theorem decRv_congr {e e' : ℕ → E2} (h : ∀ k < 538, e k = e' k) : decRv e = decRv e' :=
  List.ofFn_inj.2 (funext fun k => h _ (by omega))

/-- The log's values are the cells' (under `LogRS`). -/
theorem l2Val_eM {M : Mem} {cs ss vv l2} (hB : BldIn (V2 bFmt) M cs ss vv l2) (hR : LogRS l2) :
    ∀ k < 538, l2Val l2 k = eM M k := fun k hk => by
  rcases hR k hk with ⟨x, hx⟩ | ⟨x, hx⟩
  · have := hB.evs k hk _ hx
    simp only [l2Val, hx, eM]; exact this.symm
  · have := hB.evs k hk _ hx
    simp only [l2Val, hx, eM]; exact this.symm

theorem vM_getD (M : Mem) {cs ss vv l2} (hB : BldIn (V2 bFmt) M cs ss vv l2) (t : ℕ) (ht : t < 152) :
    (vM M).getD t 0 = vv.getD t 0 := by
  rw [vM, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht), List.getElem_ofFn]
  exact hB.ans t ht

theorem GE_congr_v (G : (Fin (0 + 5) → Bool) → E2) (s : Fin (303 + 1) → E2) {v v' : List E2}
    (h : ∀ t < 152, v.getD t 0 = v'.getD t 0) (bo : OutD) (γ : Fin (167 + 1) → E2) (y : E2) :
    GE bFmt G s v bo γ y = GE bFmt G s v' bo γ y := by
  unfold GE
  rw [sum_congr rfl fun t _ => by rw [h t t.isLt]]

set_option maxRecDepth 20000 in
theorem mem_agreeOf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (303 + 1) → E2) (vv : List E2) (l2 : List Ev) (j : Fin (2 ^ 22)) :
    j ∈ agreeOf cs ss vv l2 ↔ (RespD (decRv (l2Val l2))).eval (uK j) =
      qwD bFmt (wordOf cs) ss vv (decBo (l2Val l2)) (gv (decGam (l2Val l2))) j :=
  Finset.mem_filter.trans (and_iff_right (mem_univ _))

set_option maxRecDepth 20000 in
/-- **Agreement at a column, from the cells.** -/
theorem agN_iff {M : Mem} {cs ss vv l2} (hB : BldIn (V2 bFmt) M cs ss vv l2) (hR : LogRS l2)
    (hadm : admD (decBo (l2Val l2))) {x : ℕ} (hx : x < 2 ^ 22) :
    AgN cs ss vv l2 x ↔ respV M x = qV M x := by
  have he := l2Val_eM hB hR
  rw [decBo_congr he] at hadm
  have hmem : ∀ h : x < 2 ^ 22, (⟨x, h⟩ : Fin (2 ^ 22)) ∈ agreeOf cs ss vv l2 ↔ respV M x = qV M x := by
    intro h
    have hGf : (fun u => wordOf cs u ⟨x, h⟩) = gM M x := funext fun u => (hB.word ⟨x, h⟩ u).symm
    have hs : ss = sM M := funext fun k => (hB.smp k).symm
    have hG : GE bFmt (gM M x) (sM M) (vM M) (decBo (eM M)) (gv (decGam (eM M))) (uK x) = gV M x := by
      rw [ge_closed]; rfl
    have hq : qwD bFmt (wordOf cs) ss vv (decBo (eM M)) (gv (decGam (eM M))) ⟨x, h⟩ = qV M x := by
      rw [qwClosed _ _ _ _ _ _ hadm, tau_fmt]
      change uK _ = uK _
      rw [show (algebraMap K E2 (Lvm6.Subfield32.point x)) = uK x from rfl, hGf, hs,
        GE_congr_v _ _ (fun t ht => (vM_getD M hB t ht).symm), hG]
    rw [mem_agreeOf, decRv_congr he, decBo_congr he, decGam_congr he, resp_eval, hq]
    rfl
  exact ⟨fun ⟨h, hm⟩ => (hmem h).1 hm, fun hv => ⟨hx, (hmem hx).2 hv⟩⟩


end Lvm6.Whir.PQ.BLD.Scan

end

-- ===== module ScanGlue =====
section

/-!
# CN-SCAN: `ScanOK` from a column program that computes two values

With an empty prelude and `Pre := BldIn ∧ LogRS ∧ admD`, `scanOK_of` (ScanTop) needs only a column body
`colC` (`PartOK colC ColW`) whose registers `RA`, `RB` agree iff `respV M x = qV M x` (`ColVal`); the compare
block `cmpIR` and `agN_iff` (ScanCol) give `ColSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan

open Polynomial Finset LeanVM.Parameters Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
  Lvm6.Whir.PQ.BLD RecursionFast Lvm.X Lvm6.X Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)

/-- **The scan's `Pre`**: the builder's inputs, a decodable log, an admissible output. -/
def InP : PreT := fun cs ss vv l2 M =>
  BldIn (V2 bFmt) M cs ss vv l2 ∧ LogRS l2 ∧ admD (decBo (l2Val l2))

theorem rdE2_congr {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold Lvm6.X.rdE2 rdK
  rw [h0, h1]

theorem bitsToNat_lt (u : Fin (0 + 5) → Bool) : LeanVM.Protocol.Whir.bitsToNat u < 2 ^ (0 + 5) :=
  LeanVM.Protocol.Whir.bitsToNat_lt u

/-- **`BldIn` is kept** when the cells `[regs, scB)` are. -/
theorem bldIn_frame {M M' : Mem} {cs ss vv l2} (hB : BldIn (V2 bFmt) M cs ss vv l2)
    (h : ∀ i, regs ≤ i → i < scB → rd M' i = rd M i) : BldIn (V2 bFmt) M' cs ss vv l2 := by
  have hb : ∀ a, regs ≤ a → a + 1 < scB → rdE2 M' a = rdE2 M a := fun a h1 h2 =>
    rdE2_congr (h a h1 (by omega)) (h (a + 1) (by omega) h2)
  have e1 : XGB.wB6 1 = 2080374784 := rfl
  refine ⟨fun p u => ?_, fun k => ?_, fun k hk => ?_, fun k hk e he => ?_⟩
  · have := bitsToNat_lt u
    have hp := p.isLt
    rw [hb _ (by simp only [regs, e1]; omega) (by simp only [scB_eq, e1] at *; omega)]
    exact hB.word p u
  · have := k.isLt
    rw [hb _ (by simp only [regs, Rep.bS]; omega) (by simp only [scB_eq, Rep.bS]; omega)]
    exact hB.smp k
  · rw [hb _ (by simp only [regs, Rep.bV]; omega) (by simp only [scB_eq, Rep.bV]; omega)]
    exact hB.ans k hk
  · have := hB.evs k hk e he
    have hk' : k < 538 := hk
    cases e with
    | read x =>
      show rdE2 M' _ = _
      rw [hb _ (by simp only [regs, Rep.bL2]; omega) (by simp only [scB_eq, Rep.bL2]; omega)]; exact this
    | sample x =>
      show rdE2 M' _ = _
      rw [hb _ (by simp only [regs, Rep.bL2]; omega) (by simp only [scB_eq, Rep.bL2]; omega)]; exact this
    | _ => trivial

theorem inP_stable : PreStable InP := fun cs ss vv l2 M M' _ h ⟨hB, hR, ha⟩ =>
  ⟨bldIn_frame hB fun i h1 h2 => h i (by simp only [RecW, cTmp, xsB_eq, scB_eq, regs] at *; omega), hR, ha⟩

theorem preSpec_nil : PreSpec (.blk []) InP := fun _ _ _ _ _ _ _ _ hB hR ha => ⟨hB, hR, ha⟩

theorem partOK_nil : PartOK (.blk []) PreW :=
  ⟨by simp [WF], fun i _ h => by simp [Writes] at h, fun _ _ _ _ => ⟨rfl, fun _ _ _ => rfl⟩⟩

/-! ## The compare block -/

/-- `rR := [re_A = re_B] ∧ [im_A = im_B]`, `rQ := 1`. -/
def cmpIR (RA RB : ℕ) : XIR :=
  .blk [.op .eq rR RA RB, .op .eq rQ (RA + 1) (RB + 1), .op .and rR rR rQ, .const rQ 1]

/-- **A column body computing the two values.** -/
def ColVal (colC : XIR) (RA RB : ℕ) : Prop :=
  ∀ (I : Array Word) (s : St) cs ss vv l2 (x : ℕ), Inv s.M → 2 ^ 34 ≤ s.M.size → InP cs ss vv l2 s.M →
    rd s.M rX = toWord x → x < 2 ^ 22 →
      (rdE2 (semXIR I colC s).M RA = rdE2 (semXIR I colC s).M RB ↔ respV s.M x = qV s.M x)

theorem wK_inj {a b : Word} (h : wK a = wK b) : a = b := by
  have := congrArg BF64.toBitVec h
  simpa [wK] using this

theorem rdE2_eq_iff (M : Mem) (a b : ℕ) :
    rdE2 M a = rdE2 M b ↔ rd M a = rd M b ∧ rd M (a + 1) = rd M (b + 1) := by
  constructor
  · intro h
    have h0 := congrArg QuadraticAlgebra.re h
    have h1 := congrArg QuadraticAlgebra.im h
    exact ⟨wK_inj h0, wK_inj h1⟩
  · rintro ⟨h0, h1⟩
    simp only [Lvm6.X.rdE2, rdK, h0, h1]

theorem eq_and_one (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : Word) else 0) &&& (if q then 1 else 0)) = 1 ↔ p ∧ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem cmp_sem (I : Array Word) (t : St) (hM : Inv t.M) {RA RB : ℕ} (hA : RA + 1 < regs)
    (hB : RB + 1 < regs) (hA' : RA + 1 < rR ∨ rQ < RA) (hB' : RB + 1 < rR ∨ rQ < RB) :
    (rd (semXIR I (cmpIR RA RB) t).M rR = rd (semXIR I (cmpIR RA RB) t).M rQ ↔
      rdE2 t.M RA = rdE2 t.M RB) ∧
    ∀ i, i ≠ rR → i ≠ rQ → rd (semXIR I (cmpIR RA RB) t).M i = rd t.M i := by
  have hs := hM.1
  simp only [regs] at hs hA hB
  have a1 : rR < t.M.size := by simp only [rR]; omega
  have a2 : rQ < t.M.size := by simp only [rQ]; omega
  refine ⟨?_, fun i h1 h2 => ?_⟩
  · rw [rdE2_eq_iff]
    simp only [cmpIR, sem_blk1, runPrims, List.foldl, Prim.run, rd_set, size_set, a1, a2, and_true,
      if_true, show rQ ≠ rR by decide, if_false]
    have n1 : rR ≠ RA + 1 := by simp only [rR, rQ] at *; omega
    have n2 : rR ≠ RB + 1 := by simp only [rR, rQ] at *; omega
    rw [if_neg n1, if_neg n2]
    exact eq_and_one _ _
  · simp only [cmpIR, sem_blk1, runPrims, List.foldl, Prim.run, rd_set, size_set, a1, a2, and_true,
      Ne.symm h1, Ne.symm h2, if_false]

/-! ## The column from its value part -/

/-- The full column body. -/
def colOf (colC : XIR) (RA RB : ℕ) : XIR := .seq colC (cmpIR RA RB)

theorem partOK_col {colC : XIR} (hc : PartOK colC ColW) (RA RB : ℕ) : PartOK (colOf colC RA RB) ColW := by
  refine ⟨⟨hc.wf, ?_⟩, fun i hi h => ?_, fun I s hM hsz => ?_⟩
  · simp only [cmpIR, WF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Prim.dst, rR, rQ]; decide
  · rcases h with h | h
    · exact hc.wr i hi h
    · simp only [cmpIR, Writes, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Prim.dst, rR, rQ, exists_false] at h
      simp only [ColW]; omega
  · obtain ⟨ho, hh⟩ := hc.heap I s hM hsz
    have hIt : Inv (semXIR I colC s).M := inv_sem I hc.wf hM
    refine ⟨ho, fun i h1 h2 => ?_⟩
    have hs := hIt.1
    show rd (runPrims _ (semXIR I colC s).M) i = rd s.M i
    rw [← hh i h1 h2]
    refine rd_runPrims_of_not_writes (fun p hp => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [regs] at h1
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [Prim.dst, rR, rQ] <;> omega

theorem colSpec_col {colC : XIR} {RA RB : ℕ} (hc : PartOK colC ColW) (hv : ColVal colC RA RB)
    (hA : RA + 1 < regs) (hB : RB + 1 < regs) (hA' : RA + 1 < rR ∨ rQ < RA) (hB' : RB + 1 < rR ∨ rQ < RB) :
    ColSpec (colOf colC RA RB) InP := by
  intro I s cs ss vv l2 x hI hsz hP hX hx
  obtain ⟨ho, hh⟩ := hc.heap I s hI hsz
  have hIt : Inv (semXIR I colC s).M := inv_sem I hc.wf hI
  obtain ⟨hcmp, hfr⟩ := cmp_sem I (semXIR I colC s) hIt hA hB hA' hB'
  have e : semXIR I (colOf colC RA RB) s = semXIR I (cmpIR RA RB) (semXIR I colC s) := rfl
  rw [e]
  obtain ⟨hB0, hR, ha⟩ := hP
  refine ⟨⟨bldIn_frame hB0 fun i i1 i2 => ?_, hR, ha⟩, ?_⟩
  · rw [hfr i (by simp only [rR, regs] at *; omega) (by simp only [rQ, regs] at *; omega),
      hh i i1 (by simp only [scS_eq, scB_eq] at *; omega)]
  · rw [hcmp, hv I s cs ss vv l2 x hI hsz ⟨hB0, hR, ha⟩ hX hx]
    exact (agN_iff hB0 hR ha hx).symm

theorem not_writes_col {colC : XIR} (hc : PartOK colC ColW) (RA RB : ℕ) : ¬ Writes (colOf colC RA RB) rC :=
  fun h => by have := (partOK_col hc RA RB).wr rC (by decide) h; simp only [ColW, rC] at this; omega

/-- **`ScanOK` from a column value program.** -/
theorem scanOK_col {colC : XIR} {RA RB : ℕ} (hc : PartOK colC ColW) (hv : ColVal colC RA RB)
    (hA : RA + 1 < regs) (hB : RB + 1 < regs) (hA' : RA + 1 < rR ∨ rQ < RA) (hB' : RB + 1 < rR ∨ rQ < RB) :
    ScanOK (mkScan (.blk []) (colOf colC RA RB)) :=
  scanOK_of partOK_nil (partOK_col hc RA RB) preSpec_nil (colSpec_col hc hv hA hB hA' hB') inP_stable

theorem checked_nil : Checked (.blk []) 1 1 := by
  refine ⟨?_, rfl, rfl, by decide, by decide⟩
  exact (Lvm6.Subfield32.Static.wellFormed_iff _).2 (by simp [WF])

theorem checked_col {colC : XIR} {Cc Zc : ℕ} (hc : Checked colC Cc Zc) (RA RB : ℕ)
    (hw : WF (colOf colC RA RB)) : Checked (colOf colC RA RB) (Cc + 8) (Zc + 8) := by
  obtain ⟨w, f, o, c, z⟩ := hc
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).2 hw, ?_, ?_, ?_, ?_⟩
  · simp only [colOf, Lvm6.Subfield32.Static.fixed, f, Bool.true_and]; rfl
  · simp only [colOf, Lvm6.FD.hasOutF, o, Bool.false_or]; rfl
  · show cost colC 0 + cost (cmpIR RA RB) 0 + 1 ≤ _
    have : cost (cmpIR RA RB) 0 = 7 := rfl
    omega
  · show sizeIR colC + sizeIR (cmpIR RA RB) + 1 ≤ _
    have : sizeIR (cmpIR RA RB) = 7 := rfl
    omega

/-- **`ScanOK` and the caps** from a column value program within `2·10^7 − 8` steps and size `59938`. -/
theorem scan_col {colC : XIR} {RA RB Cc Zc : ℕ} (hc : PartOK colC ColW) (hv : ColVal colC RA RB)
    (hk : Checked colC Cc Zc) (hCc : Cc + 8 ≤ 2 * 10 ^ 7) (hZc : 1 + (Zc + 8) + 45 ≤ zScan)
    (hA : RA + 1 < regs) (hB : RB + 1 < regs) (hA' : RA + 1 < rR ∨ rQ < RA) (hB' : RB + 1 < rR ∨ rQ < RB) :
    ScanOK (mkScan (.blk []) (colOf colC RA RB)) ∧ Checked (mkScan (.blk []) (colOf colC RA RB)) cScan zScan :=
  ⟨scanOK_col hc hv hA hB hA' hB',
    checked_mkScan_caps checked_nil (checked_col hk RA RB (partOK_col hc RA RB).wf) (not_writes_col hc RA RB)
      (by norm_num) hCc hZc⟩

end Lvm6.Whir.PQ.BLD.Scan


end

end

section
-- Expr

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module ScanExpr =====
section

/-!
# CN-SCAN: the column's value as one compiled `E2` expression

Builders of `EE` terms (points from bits, cells, subspace products, novel-basis values) with their
values, and the column expression `eCol` whose value is `respV M x + qV M x`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD

/-! ## Words -/

theorem toNat_tw {n : ℕ} (h : n < 2 ^ 64) : (toWord n).toNat = n := toNat_toWord h

theorem tw_add (a b : ℕ) : XOp.add.eval (toWord a) (toWord b) = toWord (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [XOp.eval, toWord, BitVec.toNat_add, Nat.add_mod]

theorem tw_mul (a b : ℕ) : XOp.mul.eval (toWord a) (toWord b) = toWord (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [XOp.eval, toWord, BitVec.toNat_mul, Nat.mul_mod]

/-- `bit k` of a word expression. -/
def bitW (A : WE) (k : ℕ) : WE := .op .and (.op .shr A (.lit (toWord k))) (.lit 1)

theorem bitW_val (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) (A : WE) {k : ℕ} (hk : k < 64) :
    wden venv xw hp (bitW A k) = 0 ↔ ¬ (wden venv xw hp A).toNat.testBit k := by
  have ha := (wden venv xw hp A).isLt
  have e : wden venv xw hp A = toWord (wden venv xw hp A).toNat := (BitVec.eq_of_toNat_eq (by rw [toNat_tw (wden venv xw hp A).isLt])).symm
  simp only [bitW, wden]
  rw [e, shr_toWord ((toNat_tw ha).symm ▸ ha) hk, and_one_toWord (lt_of_le_of_lt (Nat.div_le_self _ _)
    ((toNat_tw ha).symm ▸ ha)), bit_eq, toNat_tw ha]
  split_ifs with h <;> simp [h, toWord]

/-! ## Points from bits -/

theorem uK_eq (n : ℕ) : uK n = ⟨wK (toWord (encode n)), wK 0⟩ := rfl

theorem uK_two_pow {j : ℕ} (hj : j < 64) : uK (2 ^ j) = ⟨wK (toWord coordinates[j]!), wK 0⟩ := by
  rw [uK_eq, coordinates_exact ⟨j, hj⟩]

theorem uK_xor (a b : ℕ) : uK (a ^^^ b) = uK a + uK b := by
  rw [uK, uK, uK, point_xor, map_add]

theorem uK_zero : uK 0 = 0 := by rw [uK, point_zero, map_zero]

theorem mod_two_pow_succ' (n k : ℕ) :
    n % 2 ^ (k + 1) = (n % 2 ^ k) ^^^ (if n.testBit k then 2 ^ k else 0) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  split_ifs with h
  · rw [Nat.testBit_two_pow]
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp [hi, show i < k + 1 by omega, Nat.ne_of_gt hi]
    · simp [h]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega, show k ≠ i by omega]
  · rw [Nat.zero_testBit]
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp [hi, show i < k + 1 by omega]
    · simp [h]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega]

/-- `point n` from its first `k` bits, as a left-nested sum of constants. -/
def ukE (A : WE) : ℕ → EE
  | 0 => .cst 0 0
  | k + 1 => .add (ukE A k) (.ite (bitW A k) (.cst (toWord coordinates[k]!) 0) (.cst 0 0))

theorem ukE_dep (A : WE) : ∀ k, (ukE A k).dep ≤ 1
  | 0 => by simp [ukE, EE.dep]
  | k + 1 => by simp only [ukE, EE.dep]; have := ukE_dep A k; omega

theorem ukE_wd (A : WE) : ∀ k, (ukE A k).wd ≤ A.dep + 1
  | 0 => by simp [ukE, EE.wd]
  | k + 1 => by simp only [ukE, EE.wd, bitW, WE.dep]; have := ukE_wd A k; omega

theorem ukE_rf (A : WE) {L Vs : ℕ → Prop} (hA : WRf Vs A) : ∀ k d, Rf (ukE A k) d L Vs
  | 0, _ => trivial
  | k + 1, d => ⟨ukE_rf A hA k d, by simp only [Rf, bitW, WRf]; exact ⟨⟨⟨hA, trivial⟩, trivial⟩, trivial, trivial⟩⟩

theorem ukE_val (A : WE) (env : ℕ → E2) (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word)
    (hA : wok venv xw hp A) : ∀ k, k ≤ 64 → ∀ d, eok (ukE A k) d env venv xw hp ∧
      eden (ukE A k) d env venv xw hp = uK ((wden venv xw hp A).toNat % 2 ^ k)
  | 0, _, d => ⟨trivial, by simp only [ukE, eden, Nat.pow_zero, Nat.mod_one, uK_zero]; rfl⟩
  | k + 1, hk, d => by
    obtain ⟨h1, h2⟩ := ukE_val A env venv xw hp hA k (by omega) d
    refine ⟨⟨h1, ⟨⟨hA, trivial⟩, trivial⟩, by split_ifs <;> trivial⟩, ?_⟩
    simp only [ukE, eden]
    rw [h2, mod_two_pow_succ', uK_xor]
    congr 1
    by_cases hb : (wden venv xw hp A).toNat.testBit k
    · rw [if_neg ((not_congr (bitW_val venv xw hp A (by omega))).2 (not_not.2 hb)), if_pos hb,
        uK_two_pow (by omega)]
    · rw [if_pos ((bitW_val venv xw hp A (by omega)).2 hb), if_neg hb, uK_zero]; rfl

/-! ## One-step unfoldings -/

section unfold
variable (d : ℕ) (env : ℕ → E2) (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word)
theorem eden_add (a b : EE) : eden (.add a b) d env venv xw hp = eden a d env venv xw hp + eden b (d + 1) env venv xw hp := rfl
theorem eden_mul (a b : EE) : eden (.mul a b) d env venv xw hp = eden a d env venv xw hp * eden b (d + 1) env venv xw hp := rfl
theorem eden_inv (a : EE) : eden (.inv a) d env venv xw hp = (eden a d env venv xw hp)⁻¹ := rfl
theorem eden_sum (n : ℕ) (e : EE) : eden (.sum n e) d env venv xw hp =
    ∑ v ∈ range n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp := rfl
theorem eden_prod (n : ℕ) (e : EE) : eden (.prod n e) d env venv xw hp =
    ∏ v ∈ range n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp := rfl
theorem eden_letE (a b : EE) : eden (.letE a b) d env venv xw hp =
    eden b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp := rfl
theorem eden_tau (a : EE) : eden (.tau a) d env venv xw hp =
    ⟨wK (toWord (encode (decode (eden a d env venv xw hp).re.toBitVec.toNat % 2 ^ 32))), wK 0⟩ := rfl
theorem eok_add (a b : EE) : eok (.add a b) d env venv xw hp = (eok a d env venv xw hp ∧ eok b (d + 1) env venv xw hp) := rfl
theorem eok_mul (a b : EE) : eok (.mul a b) d env venv xw hp = (eok a d env venv xw hp ∧ eok b (d + 1) env venv xw hp) := rfl
theorem eok_inv (a : EE) : eok (.inv a) d env venv xw hp = eok a d env venv xw hp := rfl
theorem eok_sum (n : ℕ) (e : EE) : eok (.sum n e) d env venv xw hp =
    (n < 2 ^ 64 ∧ ∀ v < n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp) := rfl
theorem eok_prod (n : ℕ) (e : EE) : eok (.prod n e) d env venv xw hp =
    (n < 2 ^ 64 ∧ ∀ v < n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp) := rfl
theorem eok_letE (a b : EE) : eok (.letE a b) d env venv xw hp = (eok a d env venv xw hp ∧
    eok b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp) := rfl
end unfold

/-! ## Depth-free values, chains -/

/-- `e` is valid with value `v` at every depth. -/
def EV (e : EE) (env : ℕ → E2) (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) (v : E2) : Prop :=
  ∀ d, eok e d env venv xw hp ∧ eden e d env venv xw hp = v

theorem ukE_ev (A : WE) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    (hA : wok venv xw hp A) {k : ℕ} (hk : k ≤ 64) :
    EV (ukE A k) env venv xw hp (uK ((wden venv xw hp A).toNat % 2 ^ k)) :=
  fun d => ukE_val A env venv xw hp hA k hk d

/-- A left-nested product `f 0 * … * f (n−1)` (depth `1`). -/
def pchain (f : ℕ → EE) : ℕ → EE
  | 0 => .cst 1 0
  | n + 1 => .mul (pchain f n) (f n)

/-- A left-nested sum. -/
def schain (f : ℕ → EE) : ℕ → EE
  | 0 => .cst 0 0
  | n + 1 => .add (schain f n) (f n)

theorem pchain_ev {f : ℕ → EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    {g : ℕ → E2} : ∀ n, (∀ i < n, EV (f i) env venv xw hp (g i)) →
      EV (pchain f n) env venv xw hp (∏ i ∈ range n, g i)
  | 0, _ => fun d => ⟨trivial, by simp only [pchain, eden, prod_range_zero]; rfl⟩
  | n + 1, h => fun d => by
    obtain ⟨a1, a2⟩ := pchain_ev n (fun i hi => h i (by omega)) d
    obtain ⟨b1, b2⟩ := h n (by omega) (d + 1)
    exact ⟨⟨a1, b1⟩, by simp only [pchain, eden]; rw [a2, b2, prod_range_succ]⟩

theorem schain_ev {f : ℕ → EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    {g : ℕ → E2} : ∀ n, (∀ i < n, EV (f i) env venv xw hp (g i)) →
      EV (schain f n) env venv xw hp (∑ i ∈ range n, g i)
  | 0, _ => fun d => ⟨trivial, by simp only [schain, eden, sum_range_zero]; rfl⟩
  | n + 1, h => fun d => by
    obtain ⟨a1, a2⟩ := schain_ev n (fun i hi => h i (by omega)) d
    obtain ⟨b1, b2⟩ := h n (by omega) (d + 1)
    exact ⟨⟨a1, b1⟩, by simp only [schain, eden]; rw [a2, b2, sum_range_succ]⟩

theorem pchain_dep {f : ℕ → EE} : ∀ n, (∀ i < n, (f i).dep = 0) → (pchain f n).dep ≤ 1
  | 0, _ => by simp [pchain, EE.dep]
  | n + 1, h => by simp only [pchain, EE.dep, h n (by omega)]; have := pchain_dep n (fun i hi => h i (by omega)); omega

theorem schain_dep {f : ℕ → EE} : ∀ n, (∀ i < n, (f i).dep = 0) → (schain f n).dep ≤ 1
  | 0, _ => by simp [schain, EE.dep]
  | n + 1, h => by simp only [schain, EE.dep, h n (by omega)]; have := schain_dep n (fun i hi => h i (by omega)); omega

theorem pchain_wd {f : ℕ → EE} {w : ℕ} : ∀ n, (∀ i < n, (f i).wd ≤ w) → (pchain f n).wd ≤ w
  | 0, _ => by simp [pchain, EE.wd]
  | n + 1, h => by simp only [pchain, EE.wd]; have := pchain_wd n (fun i hi => h i (by omega)); have := h n (by omega); omega

theorem schain_wd {f : ℕ → EE} {w : ℕ} : ∀ n, (∀ i < n, (f i).wd ≤ w) → (schain f n).wd ≤ w
  | 0, _ => by simp [schain, EE.wd]
  | n + 1, h => by simp only [schain, EE.wd]; have := schain_wd n (fun i hi => h i (by omega)); have := h n (by omega); omega

theorem pchain_rf {f : ℕ → EE} {L Vs : ℕ → Prop} : ∀ n, (∀ i < n, ∀ d, Rf (f i) d L Vs) → ∀ d, Rf (pchain f n) d L Vs
  | 0, _, _ => trivial
  | n + 1, h, d => ⟨pchain_rf n (fun i hi => h i (by omega)) d, h n (by omega) _⟩

theorem schain_rf {f : ℕ → EE} {L Vs : ℕ → Prop} : ∀ n, (∀ i < n, ∀ d, Rf (f i) d L Vs) → ∀ d, Rf (schain f n) d L Vs
  | 0, _, _ => trivial
  | n + 1, h, d => ⟨schain_rf n (fun i hi => h i (by omega)) d, h n (by omega) _⟩

/-- `Π_{i<n} (bit i of A ? env (b+i) : 1)`. -/
def novB (A : WE) (b n : ℕ) : EE := pchain (fun i => .ite (bitW A i) (.lv (b + i)) (.cst 1 0)) n

theorem ite_ev {c : WE} {a b : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {va vb : E2}
    (hc : wok venv xw hp c) (ha : EV a env venv xw hp va) (hb : EV b env venv xw hp vb) :
    EV (.ite c a b) env venv xw hp (if wden venv xw hp c = 0 then vb else va) := fun d => by
  refine ⟨⟨hc, ?_⟩, ?_⟩
  · split_ifs
    exacts [(hb d).1, (ha d).1]
  · simp only [eden]; split_ifs
    exacts [(hb d).2, (ha d).2]

theorem bit_ite_ev (A : WE) {k : ℕ} (hk : k < 64) {a b : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    {hp : ℕ → Word} {va vb : E2} (hA : wok venv xw hp A) (ha : EV a env venv xw hp va) (hb : EV b env venv xw hp vb) :
    EV (.ite (bitW A k) a b) env venv xw hp (if (wden venv xw hp A).toNat.testBit k then va else vb) := by
  have := ite_ev (c := bitW A k) ⟨⟨hA, trivial⟩, trivial⟩ ha hb
  by_cases h : (wden venv xw hp A).toNat.testBit k
  · rw [if_pos h]; rwa [if_neg ((not_congr (bitW_val venv xw hp A hk)).2 (not_not.2 h))] at this
  · rw [if_neg h]; rwa [if_pos ((bitW_val venv xw hp A hk).2 h)] at this

theorem lv_ev (j : ℕ) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} :
    EV (.lv j) env venv xw hp (env j) := fun _ => ⟨trivial, rfl⟩

theorem cst_ev (a b : Word) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} :
    EV (.cst a b) env venv xw hp ⟨wK a, wK b⟩ := fun _ => ⟨trivial, rfl⟩

theorem one_ev {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} :
    EV (.cst 1 0) env venv xw hp 1 := cst_ev 1 0

theorem zero_ev {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} :
    EV (.cst 0 0) env venv xw hp 0 := cst_ev 0 0

theorem novB_ev (A : WE) (b : ℕ) {n : ℕ} (hn : n ≤ 64) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    {hp : ℕ → Word} (hA : wok venv xw hp A) :
    EV (novB A b n) env venv xw hp
      (∏ i ∈ range n, if (wden venv xw hp A).toNat.testBit i then env (b + i) else 1) :=
  pchain_ev n fun i hi => bit_ite_ev A (by omega) hA (lv_ev _) one_ev

theorem add_ev {a b : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {va vb : E2}
    (ha : EV a env venv xw hp va) (hb : EV b env venv xw hp vb) : EV (.add a b) env venv xw hp (va + vb) :=
  fun d => ⟨⟨(ha d).1, (hb (d + 1)).1⟩, by simp only [eden]; rw [(ha d).2, (hb (d + 1)).2]⟩

theorem mul_ev {a b : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {va vb : E2}
    (ha : EV a env venv xw hp va) (hb : EV b env venv xw hp vb) : EV (.mul a b) env venv xw hp (va * vb) :=
  fun d => ⟨⟨(ha d).1, (hb (d + 1)).1⟩, by simp only [eden]; rw [(ha d).2, (hb (d + 1)).2]⟩

theorem inv_ev {a : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {va : E2}
    (ha : EV a env venv xw hp va) : EV (.inv a) env venv xw hp va⁻¹ :=
  fun d => ⟨(ha d).1, by simp only [eden]; rw [(ha d).2]⟩

/-! ## Cells and addresses -/

/-- `b + k·v_j`. -/
def adr (b k j : ℕ) : WE := .op .add (.lit (toWord b)) (.op .mul (.lit (toWord k)) (.var j))

theorem adr_val {b k j v : ℕ} {venv : ℕ → Word} (xw : Word) (hp : ℕ → Word) (hj : venv j = toWord v) :
    wden venv xw hp (adr b k j) = toWord (b + k * v) := by
  simp only [adr, wden, hj, tw_mul, tw_add]

/-- The pair at `M[n], M[n+1]`. -/
noncomputable def hpE (hp : ℕ → Word) (n : ℕ) : E2 := ⟨wK (hp n), wK (hp (n + 1))⟩

theorem cell_ev {A : WE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {n : ℕ}
    (hA : wok venv xw hp A) (hv : wden venv xw hp A = toWord n) (h1 : regs ≤ n) (h2 : n + 1 < 2 ^ 64) :
    EV (.cell A) env venv xw hp (hpE hp n) := fun _ => by
  have : (wden venv xw hp A).toNat = n := by rw [hv, toNat_tw (by omega)]
  exact ⟨⟨hA, by omega, by omega⟩, by simp only [eden, this]; rfl⟩

theorem cellL_ev {n : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    (h1 : regs ≤ n) (h2 : n + 1 < 2 ^ 64) : EV (.cell (.lit (toWord n))) env venv xw hp (hpE hp n) :=
  cell_ev trivial rfl h1 h2

theorem cellA_ev {b k j v : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    (hj : venv j = toWord v) (h1 : regs ≤ b) (h2 : b + k * v + 1 < 2 ^ 64) :
    EV (.cell (adr b k j)) env venv xw hp (hpE hp (b + k * v)) :=
  cell_ev ⟨trivial, trivial, trivial⟩ (adr_val xw hp hj) (by omega) h2

/-! ## Subspace products -/

/-- `Π_{v < 2^i} (Z + point v)`, the loop variable at depth `d`. -/
def PH (i : ℕ) (Z : EE) (d : ℕ) : EE := .prod (2 ^ i) (.add Z (ukE (.var d) 9))

theorem upd_self (venv : ℕ → Word) (d : ℕ) (w : Word) : Function.update venv d w d = w :=
  Function.update_self ..

theorem PH_val {i : ℕ} (hi : i ≤ 9) {Z : EE} {d : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    {hp : ℕ → Word} {z : E2} (hZ : ∀ v < 2 ^ i, EV Z env (Function.update venv d (toWord v)) xw hp z) :
    eok (PH i Z d) d env venv xw hp ∧ eden (PH i Z d) d env venv xw hp = Scan.ph i z := by
  have h2 : 2 ^ i ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have hk : ∀ v < 2 ^ i, EV (ukE (.var d) 9) env (Function.update venv d (toWord v)) xw hp (uK v) := by
    intro v hv
    have := ukE_ev (.var d) (env := env) (venv := Function.update venv d (toWord v)) (xw := xw) (hp := hp)
      trivial (k := 9) (by norm_num)
    simp only [wden, upd_self, toNat_tw (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 9 by omega)]
      at this
    exact this
  refine ⟨⟨by omega, fun v hv => (add_ev (hZ v hv) (hk v hv) (d + 1)).1⟩, ?_⟩
  simp only [PH, eden, Scan.ph]
  exact prod_congr rfl fun v hv => (add_ev (hZ v (mem_range.1 hv)) (hk v (mem_range.1 hv)) (d + 1)).2

/-! ## The response -/

/-- The response code word `c`: bits `32(c mod 2) ..` of the word at `bL2 + 2(289 + ⌊c/2⌋)`. -/
def CODE (j : ℕ) : WE :=
  .op .and (.op .shr (.ld (.op .add (.lit (toWord (Rep.bL2 + 530)))
    (.op .mul (.lit (toWord 2)) (.op .shr (.var j) (.lit (toWord 1))))))
    (.op .mul (.op .and (.var j) (.lit 1)) (.lit (toWord 32)))) (.lit mask32)

theorem CODE_val {j c : ℕ} (hc : c < 546) {venv : ℕ → Word} (xw : Word) (hp : ℕ → Word)
    (hj : venv j = toWord c) :
    (wden venv xw hp (CODE j)).toNat = (hp (Rep.bL2 + 530 + 2 * (c / 2))).toNat / 2 ^ (c % 2 * 32) % 2 ^ 32 := by
  have hw : ∀ w : Word, w = toWord w.toNat := fun w =>
    (BitVec.eq_of_toNat_eq (by rw [toNat_tw w.isLt])).symm
  simp only [CODE, wden, hj]
  rw [shr_toWord (by omega) (by norm_num), tw_mul, tw_add, and_one_toWord (by omega), tw_mul, pow_one]
  rw [hw (hp _), shr_toWord (hp _).isLt (by omega),
    and_mask_toNat (lt_of_le_of_lt (Nat.div_le_self _ _) (hp _).isLt), toNat_tw (by unfold Rep.bL2; omega)]

theorem CODE_ok {j c : ℕ} (hc : c < 546) {venv : ℕ → Word} (xw : Word) (hp : ℕ → Word)
    (hj : venv j = toWord c) : wok venv xw hp (CODE j) := by
  simp only [CODE, wok, wden, hj, and_true, true_and]
  rw [shr_toWord (by omega) (by norm_num), tw_mul, tw_add, toNat_tw (by unfold Rep.bL2; omega)]
  unfold Rep.bL2 regs; omega

theorem getD_ofFn {n : ℕ} (f : Fin n → E2) {k : ℕ} (hk : k < n) : (List.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

theorem codeAt_eM (M : Mem) {c : ℕ} (hc : c < 546) :
    codeAt (decRv (eM M)) c = (rd M (Rep.bL2 + 530 + 2 * (c / 2))).toNat / 2 ^ (c % 2 * 32) % 2 ^ 32 := by
  rw [codeAt, decRv, getD_ofFn _ (by omega)]
  have e : (eM M (265 + c / 2)).re.toBitVec.toNat = (rd M (Rep.bL2 + 530 + 2 * (c / 2))).toNat := by
    show (rdK M _).toBitVec.toNat = _
    rw [rdK_word]; congr 2; omega
  simp only [e]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

/-- **The response** at the column, as `Σ_{c<545} point(code_c)·X_c(y)` with `X_c` from `W_0..W_7`
(lets `7..14`); its binder sits at depth `17`. -/
def novR (A : WE) (b n : ℕ) : EE := pchain (fun i => .ite (bitW A i) (.lv (if i < 8 then b + i else b + 2 + i)) (.cst 1 0)) n
theorem novR_ev (A : WE) (b : ℕ) {n : ℕ} (hn : n ≤ 64) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    {hp : ℕ → Word} (hA : wok venv xw hp A) :
    EV (novR A b n) env venv xw hp
      (∏ i ∈ range n, if (wden venv xw hp A).toNat.testBit i then env (if i < 8 then b + i else b + 2 + i) else 1) :=
  pchain_ev n fun i hi => bit_ite_ev A (by omega) hA (lv_ev _) one_ev

def eR : EE := .sum 545 (.mul (ukE (CODE 19) 32) (novR (.var 19) 7 10))

theorem eR_val (M : Mem) (x : ℕ) (env : ℕ → E2) (venv : ℕ → Word)
    (hW : ∀ i < 10, env (if i < 8 then 7 + i else 7 + 2 + i) = whE i (uK x)) :
    eok eR 19 env venv (toWord x) (rd M) ∧ eden eR 19 env venv (toWord x) (rd M) = respV M x := by
  have key : ∀ c < 545, EV (.mul (ukE (CODE 19) 32) (novR (.var 19) 7 10)) env
      (Function.update venv 19 (toWord c)) (toWord x) (rd M)
      (uK (codeAt (decRv (eM M)) c) * novE 10 c (uK x)) := by
    intro c hc
    have h1 := ukE_ev (CODE 19) (env := env) (venv := Function.update venv 19 (toWord c)) (xw := toWord x)
      (hp := rd M) (CODE_ok (c := c) (by omega) _ _ (upd_self _ _ _)) (k := 32) (by norm_num)
    have h2 := novR_ev (.var 19) 7 (n := 10) (by norm_num) (env := env)
      (venv := Function.update venv 19 (toWord c)) (xw := toWord x) (hp := rd M) trivial
    rw [CODE_val (c := c) (by omega) _ _ (upd_self _ _ _), Nat.mod_mod, ← codeAt_eM M (by omega)] at h1
    simp only [wden, upd_self, toNat_tw (show c < 2 ^ 64 by omega)] at h2
    convert mul_ev h1 h2 using 2
    simp only [novE]
    exact prod_congr rfl fun i hi => by rw [hW i (mem_range.1 hi)]
  refine ⟨⟨by norm_num, fun c hc => (key c hc 20).1⟩, ?_⟩
  simp only [eR, eden, respV]
  exact sum_congr rfl fun c hc => (key c (mem_range.1 hc) 20).2

end Lvm6.Whir.PQ.BLD.Scan.Dsl

end

end

section
-- V15

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module ScanV15 =====
section

/-!
# CN-SCAN: `V_15` as a compiled expression
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD

/-- `point 2^i`. -/ def KK (i : ℕ) : EE := .cst (toWord coordinates[i]!) 0
/-- The event value `e_k` at `bL2 + 2k`. -/ def eMc (k : ℕ) : EE := .cell (.lit (toWord (Rep.bL2 + 2 * k)))

theorem KK_ev {i : ℕ} (hi : i < 64) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} :
    EV (KK i) env venv xw hp (uK (2 ^ i)) := by
  rw [uK_two_pow hi]; exact cst_ev _ _

theorem eMc_ev (M : Mem) {k : ℕ} (hk : k < 2 ^ 40) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} :
    EV (eMc k) env venv xw (rd M) (eM M k) :=
  cellL_ev (by unfold Rep.bL2 regs; omega) (by unfold Rep.bL2; omega)

theorem eM_hp (M : Mem) {n k : ℕ} (h : n = Rep.bL2 + 2 * k) : hpE (rd M) n = eM M k := by subst h; rfl

theorem cellE_ev (M : Mem) {b j v k : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    (hj : venv j = toWord v) (hb : b = Rep.bL2 + 2 * k) (hk : k + v < 2 ^ 40) :
    EV (.cell (adr b 2 j)) env venv xw (rd M) (eM M (k + v)) := by
  have := cellA_ev (b := b) (k := 2) (env := env) (xw := xw) (hp := rd M) hj (by subst hb; unfold Rep.bL2 regs; omega)
    (by subst hb; unfold Rep.bL2; omega)
  rwa [eM_hp M (k := k + v) (by omega)] at this

/-! ## The span constants -/

theorem uK_map (n : ℕ) : algebraMap K E2 (point n) = uK n := rfl

theorem van_map (i : ℕ) (a : K) :
    algebraMap K E2 (Lvm6.Subfield32.Whir.vanishingAt i a) = Scan.ph i (algebraMap K E2 a) := by
  rw [Lvm6.Subfield32.Whir.vanishingAt, map_prod, Scan.ph]
  exact prod_congr rfl fun v _ => by rw [map_add]; rfl

theorem gam_map (j : ℕ) :
    algebraMap K E2 (gam' j) = Scan.ph 4 (uK (2 ^ (4 + j))) * (Scan.ph 4 (uK (2 ^ 4)))⁻¹ := by
  rw [gam', Lvm6.Subfield32.Whir.normVanishingAt, map_mul, map_inv₀, van_map, van_map]; rfl

/-- `γ'_j`, at depth `d` (`C_4` in let `5`). -/
def eGp (j d : ℕ) : EE := .mul (PH 4 (KK (4 + j)) d) (.lv 5)

theorem eGp_val {j d : ℕ} (hj : j < 6) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    (hC : env 5 = (Scan.ph 4 (uK (2 ^ 4)))⁻¹) :
    eok (eGp j d) d env venv xw hp ∧ eden (eGp j d) d env venv xw hp = algebraMap K E2 (gam' j) := by
  have h := PH_val (i := 4) (by norm_num) (Z := KK (4 + j)) (d := d) (env := env) (venv := venv) (xw := xw)
    (hp := hp) (fun v _ => KK_ev (by omega))
  refine ⟨⟨h.1, trivial⟩, ?_⟩
  simp only [eGp, eden]; rw [h.2, gam_map, ← hC]

/-- `spanPt k v` (`γ'_j` in lets `15 + j`). -/
def eSP (k j : ℕ) : EE := schain (fun i => .ite (bitW (.var j) i) (.lv (15 + i)) (.cst 0 0)) k

theorem eSP_ev {k j v : ℕ} (hk : k ≤ 6) (hv : v < 2 ^ 64) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    {hp : ℕ → Word} (hj : venv j = toWord v) (hG : ∀ i < 6, env (15 + i) = algebraMap K E2 (gam' i)) :
    EV (eSP k j) env venv xw hp (algebraMap K E2 (spanPt k v)) := by
  have := schain_ev (f := fun i => .ite (bitW (.var j) i) (.lv (15 + i)) (.cst 0 0)) (env := env) (venv := venv)
    (xw := xw) (hp := hp) (g := fun i => if v.testBit i then env (15 + i) else 0) k fun i hi => by
      have := bit_ite_ev (.var j) (k := i) (by omega) (env := env) (venv := venv) (xw := xw) (hp := hp) trivial
        (lv_ev (15 + i)) zero_ev
      simpa only [wden, hj, toNat_tw hv] using this
  rw [spanPt, map_sum]
  show EV (schain _ k) _ _ _ _ _
  convert this using 2 with i hi
  rw [apply_ite (algebraMap K E2), map_zero, hG i (by have := mem_range.1 hi; omega)]

/-- `P_k(ζ)` at depth `d` (`ζ = e_65`). -/
def ePk (k d : ℕ) : EE :=
  .mul (.prod (2 ^ k) (.add (eMc 80) (eSP k d))) (.inv (.prod (2 ^ k) (.add (.lv (15 + k)) (eSP k (d + 1)))))

theorem ePk_val (M : Mem) {k d : ℕ} (hk : k < 6) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    (hG : ∀ i < 6, env (15 + i) = algebraMap K E2 (gam' i)) :
    eok (ePk k d) d env venv xw (rd M) ∧ eden (ePk k d) d env venv xw (rd M) = Pk k (eM M 80) := by
  have h2 : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : ∀ v < 2 ^ k, EV (.add (eMc 80) (eSP k d)) env (Function.update venv d (toWord v)) xw (rd M)
      (eM M 80 + algebraMap K E2 (spanPt k v)) := fun v hv =>
    add_ev (eMc_ev M (by norm_num)) (eSP_ev (by omega) (by omega) (upd_self _ _ _) hG)
  have hB : ∀ v < 2 ^ k, EV (.add (.lv (15 + k)) (eSP k (d + 1))) env (Function.update venv (d + 1) (toWord v))
      xw (rd M) (algebraMap K E2 (gam' k) + algebraMap K E2 (spanPt k v)) := fun v hv => by
    have := add_ev (lv_ev (15 + k)) (eSP_ev (k := k) (j := d + 1) (v := v) (by omega) (by omega) (upd_self venv _ _) hG)
      (env := env) (xw := xw) (hp := rd M)
    rwa [hG k hk] at this
  refine ⟨⟨⟨by omega, fun v hv => (hA v hv _).1⟩, by omega, fun v hv => (hB v hv _).1⟩, ?_⟩
  simp only [ePk, eden_mul, eden_prod, eden_inv, Pk, div_eq_mul_inv, map_prod, map_add]
  rw [prod_congr rfl fun v hv => (hA v (mem_range.1 hv) _).2,
    prod_congr rfl fun v hv => (hB v (mem_range.1 hv) _).2]

theorem letE_val {a b : EE} {d : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {va vb : E2}
    (ha : eok a d env venv xw hp ∧ eden a d env venv xw hp = va)
    (hb : eok b (d + 1) (Function.update env d va) venv xw hp ∧ eden b (d + 1) (Function.update env d va) venv xw hp = vb) :
    eok (.letE a b) d env venv xw hp ∧ eden (.letE a b) d env venv xw hp = vb := by
  rw [eok_letE, eden_letE, ha.2]; exact ⟨⟨ha.1, hb.1⟩, hb.2⟩

theorem upd_ne {env : ℕ → E2} {a b : ℕ} (v : E2) (h : b ≠ a) : Function.update env a v b = env b :=
  Function.update_of_ne h ..

/-! ## The decoded output -/

section dec
variable (e : ℕ → E2)

theorem rs_len : (decBo e).rs.length = 11 := by simp [decBo]
theorem rs_getD {i : ℕ} (hi : i < 11) : (decBo e).rs.getD i 0 = e (4 * i + 3) := by
  simp only [decBo]; rw [getD_ofFn _ hi]
theorem h_getD {c : ℕ} (hc : c < 35) : (decBo e).h.getD c 0 = e (44 + c) := by
  simp only [decBo]; rw [getD_ofFn _ hc]
theorem zeta_eq : (decBo e).ζ = e 80 := rfl
theorem V_getD {u : ℕ} (hu : u < 15) : (decBo e).V.getD u 0 = e (81 + u) := by
  simp only [decBo]
  rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hu), getD_ofFn _ hu]
theorem V_getD15 : (decBo e).V.getD 15 0 =
    TermP1.implied (decBo e).rs (decBo e).h (List.ofFn fun u : Fin 15 ↦ e (81 + u)) (e 80) := by
  simp only [decBo]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn])]
  simp

theorem eqAt4 {l : List E2} (hl : l.length = 4) {f : ℕ → E2} (hf : ∀ i < 4, l.getD i 0 = f i) (b : ℕ) :
    eqAt l b = ∏ i ∈ range 4, if b.testBit i then f i else 1 + f i := by
  rw [eqAt, hl]
  exact prod_congr rfl fun i hi => by rw [hf i (mem_range.1 hi)]

theorem eqAt7 {l : List E2} (hl : l.length = 7) {f : ℕ → E2} (hf : ∀ i < 7, l.getD i 0 = f i) (b : ℕ) :
    eqAt l b = ∏ i ∈ range 7, if b.testBit i then f i else 1 + f i := by
  rw [eqAt, hl]
  exact prod_congr rfl fun i hi => by rw [hf i (mem_range.1 hi)]

theorem eqAt_lo (b : ℕ) : eqAt ((decBo e).rs.take 7) b = ∏ i ∈ range 7, if b.testBit i then e (3 + 4 * i) else 1 + e (3 + 4 * i) :=
  eqAt7 (by rw [List.length_take, rs_len]; rfl) (fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD, rs_getD e (by omega)]
    congr 1; omega) b

theorem eqAt_hi (b : ℕ) : eqAt (((decBo e).rs.drop 7).take 4) b =
    ∏ i ∈ range 4, if b.testBit i then e (31 + 4 * i) else 1 + e (31 + 4 * i) :=
  eqAt4 (by rw [List.length_take, List.length_drop, rs_len]; rfl) (fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      rs_getD e (by omega)]
    congr 1; omega) b

theorem r58_eq : TermP1.midProd (decBo e).rs = ∏ i ∈ range 4, e (31 + 4 * i) := by
  unfold TermP1.midProd
  exact prod_congr rfl fun i h ↦ by
    have := mem_range.mp h
    rw [rs_getD e (by omega)]
    congr 1; omega
end dec

/-! ## `V_15` -/

/-- `eq(r_{b..}; v_j)` over four bits, `r_i = e_{b+4i}`. -/
def eEQ (b j : ℕ) : EE := pchain (fun i => .ite (bitW (.var j) i) (eMc (b + 4 * i)) (.add (.cst 1 0) (eMc (b + 4 * i)))) 4

theorem eEQ_ev (M : Mem) {b j v : ℕ} (hb : b < 2 ^ 30) (hv : v < 2 ^ 64) {env : ℕ → E2} {venv : ℕ → Word}
    {xw : Word} (hj : venv j = toWord v) :
    EV (eEQ b j) env venv xw (rd M) (∏ i ∈ range 4, if v.testBit i then eM M (b + 4 * i) else 1 + eM M (b + 4 * i)) :=
  pchain_ev 4 fun i hi => by
    have := bit_ite_ev (.var j) (k := i) (by omega) (env := env) (venv := venv) (xw := xw) (hp := rd M) trivial
      (eMc_ev M (k := b + 4 * i) (by omega)) (add_ev one_ev (eMc_ev M (k := b + 4 * i) (by omega)))
    simpa only [wden, hj, toNat_tw hv] using this

def eEQ7 (b j : ℕ) : EE := pchain (fun i => .ite (bitW (.var j) i) (eMc (b + 4 * i)) (.add (.cst 1 0) (eMc (b + 4 * i)))) 7

theorem eEQ7_ev (M : Mem) {b j v : ℕ} (hb : b < 2 ^ 30) (hv : v < 2 ^ 64) {env : ℕ → E2} {venv : ℕ → Word}
    {xw : Word} (hj : venv j = toWord v) :
    EV (eEQ7 b j) env venv xw (rd M) (∏ i ∈ range 7, if v.testBit i then eM M (b + 4 * i) else 1 + eM M (b + 4 * i)) :=
  pchain_ev 7 fun i hi => by
    have := bit_ite_ev (.var j) (k := i) (by omega) (env := env) (venv := venv) (xw := xw) (hp := rd M) trivial
      (eMc_ev M (k := b + 4 * i) (by omega)) (add_ev one_ev (eMc_ev M (k := b + 4 * i) (by omega)))
    simpa only [wden, hj, toNat_tw hv] using this

def eHAT : EE := .sum 35 (.mul (.cell (adr (Rep.bL2 + 88) 2 27)) (novB (.var 27) 21 6))
def eS15 : EE := .sum 15 (.mul (eEQ 31 28) (.cell (adr (Rep.bL2 + 162) 2 28)))
def eR58 : EE := pchain (fun i => eMc (31 + 4 * i)) 4
def eV15b : EE := .mul (.add eHAT eS15) (.inv eR58)

theorem eV15b_val (M : Mem) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    (hP : ∀ k < 6, env (21 + k) = Pk k (eM M 80)) :
    eok eV15b 27 env venv xw (rd M) ∧ eden eV15b 27 env venv xw (rd M) = (decBo (eM M)).V.getD 15 0 := by
  have hH : ∀ c < 35, EV (.mul (.cell (adr (Rep.bL2 + 88) 2 27)) (novB (.var 27) 21 6)) env
      (Function.update venv 27 (toWord c)) xw (rd M) (eM M (44 + c) * TermP1.xp6 c (eM M 80)) := fun c hc => by
    have h1 := cellE_ev M (b := Rep.bL2 + 88) (j := 27) (k := 44) (v := c) (env := env) (xw := xw) (upd_self venv _ _) (by omega) (by omega)
    have h2 := novB_ev (.var 27) 21 (n := 6) (by norm_num) (env := env) (venv := Function.update venv 27 (toWord c))
      (xw := xw) (hp := rd M) trivial
    simp only [wden, upd_self, toNat_tw (show c < 2 ^ 64 by omega)] at h2
    convert mul_ev h1 h2 using 2
    rw [TermP1.xp6]; exact prod_congr rfl fun k hk => by rw [hP k (mem_range.1 hk)]
  have hS : ∀ u < 15, EV (.mul (eEQ 31 28) (.cell (adr (Rep.bL2 + 162) 2 28))) env
      (Function.update venv 28 (toWord u)) xw (rd M)
      (eqAt (((decBo (eM M)).rs.drop 7).take 4) u * (List.ofFn fun u : Fin 15 ↦ eM M (81 + u)).getD u 0) := fun u hu => by
    have h1 := eEQ_ev M (b := 31) (j := 28) (v := u) (by norm_num) (by omega) (env := env) (xw := xw) (upd_self venv _ _)
    have h2 := cellE_ev M (b := Rep.bL2 + 162) (j := 28) (k := 81) (v := u) (env := env) (xw := xw) (upd_self venv _ _) (by omega) (by omega)
    rw [eqAt_hi, getD_ofFn _ hu]
    exact mul_ev h1 h2
  have hR := pchain_ev (f := fun i => eMc (31 + 4 * i)) (env := env) (venv := venv) (xw := xw) (hp := rd M)
    (g := fun i => eM M (31 + 4 * i)) 4 fun i hi => eMc_ev M (by omega)
  refine ⟨⟨⟨⟨by norm_num, fun c hc => (hH c hc _).1⟩, by norm_num, fun u hu => (hS u hu _).1⟩, (hR _).1⟩, ?_⟩
  rw [eV15b, eden_mul, eden_add, eden_inv, eHAT, eden_sum, eS15, eden_sum]
  rw [sum_congr rfl fun c hc => (hH c (mem_range.1 hc) _).2, sum_congr rfl fun u hu => (hS u (mem_range.1 hu) _).2,
    eR58, (hR _).2, V_getD15, TermP1.implied, TermP1.hAt17, r58_eq, div_eq_mul_inv]
  have e1 : ∑ c ∈ range 35, (decBo (eM M)).h.getD c 0 * TermP1.xp6 c (eM M 80) =
      ∑ c ∈ range 35, eM M (44 + c) * TermP1.xp6 c (eM M 80) :=
    sum_congr rfl fun c hc => by rw [h_getD (eM M) (mem_range.1 hc)]
  rw [e1]

/-- **`V_15`** at depth `15`: lets `γ'_0..γ'_3` (`15..18`), `P_0..P_3` (`19..22`), then the quotient. -/
def eV15 : EE := .letE (eGp 0 15) (.letE (eGp 1 16) (.letE (eGp 2 17) (.letE (eGp 3 18) (.letE (eGp 4 19) (.letE (eGp 5 20) (.letE (ePk 0 21) (.letE (ePk 1 22) (.letE (ePk 2 23) (.letE (ePk 3 24) (.letE (ePk 4 25) (.letE (ePk 5 26) eV15b)))))))))))
theorem eV15_val (M : Mem) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    (hC : env 5 = (Scan.ph 4 (uK (2 ^ 4)))⁻¹) :
    eok eV15 15 env venv xw (rd M) ∧ eden eV15 15 env venv xw (rd M) = (decBo (eM M)).V.getD 15 0 := by
  have g : ∀ j < 6, ∀ (e : ℕ → E2) (d : ℕ), e 5 = env 5 →
      eok (eGp j d) d e venv xw (rd M) ∧ eden (eGp j d) d e venv xw (rd M) = algebraMap K E2 (gam' j) :=
    fun j hj e d h5 => eGp_val hj (h5.trans hC)
  refine letE_val (g 0 (by norm_num) _ _ (by simp [Function.update_apply])) (letE_val (g 1 (by norm_num) _ _ (by simp [Function.update_apply])) (letE_val (g 2 (by norm_num) _ _ (by simp [Function.update_apply])) (letE_val (g 3 (by norm_num) _ _ (by simp [Function.update_apply])) (letE_val (g 4 (by norm_num) _ _ (by simp [Function.update_apply])) (letE_val (g 5 (by norm_num) _ _ (by simp [Function.update_apply])) (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_) (eV15b_val M ?_))))))))))))
  all_goals intro i hi; interval_cases i <;> simp [Function.update_apply]

end Lvm6.Whir.PQ.BLD.Scan.Dsl

end

end

section
-- GV

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module ScanGV =====
section

/-!
# CN-SCAN: `G_E(point x)` as a compiled expression
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD

/-! ## Lanes as numbers -/

/-- The lane of number `m`. -/ def bitsOf (m : ℕ) : Fin 5 → Bool := fun i => m.testBit i

theorem bitsOf_nat : ∀ m : Fin 32, LeanVM.Protocol.Whir.bitsToNat (bitsOf m) = m := by decide
theorem bitsOf_lane : ∀ m : Fin 32, Wide.idx (bitsOf m) = m := by decide
theorem nat_bitsOf : ∀ u : Fin 5 → Bool, bitsOf (LeanVM.Protocol.Whir.bitsToNat u) = u := by decide

/-- Lanes ≃ numbers below `32`. -/
def laneEquiv : (Fin 5 → Bool) ≃ Fin 32 where
  toFun u := ⟨LeanVM.Protocol.Whir.bitsToNat u, LeanVM.Protocol.Whir.bitsToNat_lt u⟩
  invFun m := bitsOf m
  left_inv u := nat_bitsOf u
  right_inv m := Fin.ext (bitsOf_nat m)

theorem sum_lanes (f : (Fin (0 + 5) → Bool) → E2) : ∑ u, f u = ∑ m ∈ range 32, f (bitsOf m) := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => f (bitsOf m))]
  exact Fintype.sum_equiv laneEquiv _ _ fun u => by
    show f u = f (bitsOf (LeanVM.Protocol.Whir.bitsToNat u)); rw [nat_bitsOf]

theorem pow_bits (α : E2) : ∀ m < 32, α ^ m = ∏ i ∈ range 5, if m.testBit i then α ^ (2 ^ i) else 1 := by
  intro m hm
  interval_cases m <;> simp +decide [prod_range_succ] <;> ring

theorem upd_eq {env : ℕ → E2} {a b : ℕ} (v : E2) (h : b = a) : Function.update env a v b = v := by
  subst h; exact Function.update_self ..

/-! ## Points that read only lower lets and loop variables -/

/-- `P` has value `p` in every environment agreeing with `env, venv` below `n`. -/
def Below (P : EE) (n : ℕ) (env : ℕ → E2) (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) (p : E2) : Prop :=
  ∀ env' venv', (∀ k < n, env' k = env k) → (∀ k < n, venv' k = venv k) → EV P env' venv' xw hp p

theorem below_lv {j n : ℕ} (hj : j < n) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} :
    Below (.lv j) n env venv xw hp (env j) := fun env' _ he _ => by rw [← he j hj]; exact lv_ev j

/-- `point s` from the loop variable `j`. -/ def eUN (j : ℕ) : EE := ukE (.var j) 4
/-- `ω + point s` from the loop variable `j`. -/ def eZN (j : ℕ) : EE := .add (.cst 0 1) (ukE (.var j) 4)

theorem omega_eq : (Lvm6.PQFields.omega : E2) = ⟨wK 0, wK 1⟩ := rfl

theorem eUN_ev {j s : ℕ} (hs : s < 16) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    (hj : venv j = toWord s) : EV (eUN j) env venv xw hp (uK s) := by
  have := ukE_ev (.var j) (env := env) (venv := venv) (xw := xw) (hp := hp) trivial (k := 4) (by norm_num)
  show EV (ukE (.var j) 4) _ _ _ _ _
  simpa only [wden, hj, toNat_tw (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s < 2 ^ 4 by omega)] using this

theorem eZN_ev {j s : ℕ} (hs : s < 16) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    (hj : venv j = toWord s) : EV (eZN j) env venv xw hp (Scan.zN ⟨s, hs⟩) := by
  have := add_ev (cst_ev 0 1) (eUN_ev hs hj) (env := env) (xw := xw) (hp := hp)
  rwa [← omega_eq] at this

theorem below_UN {j n s : ℕ} (hj : j < n) (hs : s < 16) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    {hp : ℕ → Word} (h : venv j = toWord s) : Below (eUN j) n env venv xw hp (uK s) :=
  fun _ _ _ hv => eUN_ev hs ((hv j hj).trans h)

/-! ## `Ŵ_i` at a point, `pE` -/

/-- `Ŵ_i(P) = W_i(P)·C_i` (`C_i` in let `1 + i`). -/
def ePW (i : ℕ) (P : EE) (d : ℕ) : EE := .mul (PH i P d) (.lv (1 + i))

theorem ePW_val {i d : ℕ} (hi : i ≤ 7) {P : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}
    {p : E2} (hC : env (1 + i) = (Scan.ph i (uK (2 ^ i)))⁻¹)
    (hP : ∀ v < 2 ^ i, EV P env (Function.update venv d (toWord v)) xw hp p) :
    eok (ePW i P d) d env venv xw hp ∧ eden (ePW i P d) d env venv xw hp = whE i p := by
  have h := PH_val (le_trans hi (by decide)) hP
  exact ⟨⟨h.1, trivial⟩, by rw [ePW, eden_mul, h.2]; show _ * env (1 + i) = _; rw [hC, whE, div_eq_mul_inv]⟩

/-- The projection draw `γ_{152+u}` at `bL2 + 2(273 + u)`. -/
def eS1 (e b : ℕ) : EE := .sum 16 (.mul (.cell (adr (Rep.bL2 + 498) 2 b)) (novB (.var b) e 4))
/-- `V_u` (`V_15` in let `15`). -/
def eVu (b : ℕ) : EE := .ite (.op .eq (.var b) (.lit (toWord 15))) (.lv 15) (.cell (adr (Rep.bL2 + 162) 2 b))
def eS2 (e b : ℕ) : EE := .sum 16 (.mul (eVu b) (novB (.var b) e 4))

/-- **`pE(P)`** at depth `e`: lets `Ŵ_0..Ŵ_3(P)` at `e..e+3`, then the two sums. -/
def ePE (P : EE) (e : ℕ) : EE := .letE (ePW 0 P e) (.letE (ePW 1 P (e + 1)) (.letE (ePW 2 P (e + 2))
  (.letE (ePW 3 P (e + 3)) (.mul (eS1 e (e + 4)) (eS2 e (e + 5))))))

theorem gam_eq (e : ℕ → E2) {k : ℕ} (hk : k < 168) : gv (decGam e) (⟨k, hk⟩ : Fin (167 + 1)) = e (97 + k) := by
  simp only [gv, decGam]; rw [getD_ofFn _ hk]

theorem eq_word {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    XOp.eq.eval (toWord a) (toWord b) = 0 ↔ a ≠ b := by
  simp only [XOp.eval]
  constructor
  · intro h e; subst e; simp at h
  · intro h; rw [if_neg]; intro e; exact h (by rw [← toNat_tw ha, ← toNat_tw hb, e])

/-- `novE 4 u p` from lets `e..e+3`. -/
theorem novB4_ev {e b u : ℕ} (hu : u < 16) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {p : E2}
    (hb : venv b = toWord u) (hW : ∀ i < 4, env (e + i) = whE i p) :
    EV (novB (.var b) e 4) env venv xw hp (Scan.novE 4 u p) := by
  have := novB_ev (.var b) e (n := 4) (by norm_num) (env := env) (venv := venv) (xw := xw) (hp := hp) trivial
  simp only [wden, hb, toNat_tw (show u < 2 ^ 64 by omega)] at this
  convert this using 1
  exact prod_congr rfl fun i hi => by rw [hW i (mem_range.1 hi)]

theorem sumFin16 (f : ℕ → E2) : ∑ u : Fin 16, f u = ∑ u ∈ range 16, f u := Fin.sum_univ_eq_sum_range f 16

theorem eVu_ev (M : Mem) {b u : ℕ} (hu : u < 16) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word}
    (hb : venv b = toWord u) (hV : env 15 = (decBo (eM M)).V.getD 15 0) :
    EV (eVu b) env venv xw (rd M) ((decBo (eM M)).V.getD u 0) := by
  have h1 := cellE_ev M (b := Rep.bL2 + 162) (j := b) (k := 81) (v := u) (env := env) (xw := xw) hb (by omega) (by omega)
  have := ite_ev (c := .op .eq (.var b) (.lit (toWord 15))) (env := env) (venv := venv) (xw := xw) (hp := rd M)
    ⟨trivial, trivial⟩ (lv_ev 15) h1
  simp only [wden, hb] at this
  by_cases h : u = 15
  · subst h; rw [if_neg (by simp [XOp.eval])] at this; rwa [← hV]
  · rw [if_pos ((eq_word (by omega) (by norm_num)).2 h)] at this; rwa [V_getD _ (by omega)]

theorem eS12_val (M : Mem) {e : ℕ} (he : 16 ≤ e) (he' : e ≤ 30) {env : ℕ → E2} {venv : ℕ → Word}
    {xw : Word} {p : E2} (hW : ∀ i < 4, env (e + i) = whE i p) (hV : env 15 = (decBo (eM M)).V.getD 15 0) :
    eok (.mul (eS1 e (e + 4)) (eS2 e (e + 5))) (e + 4) env venv xw (rd M) ∧
      eden (.mul (eS1 e (e + 4)) (eS2 e (e + 5))) (e + 4) env venv xw (rd M) =
        pE (gv (decGam (eM M))) (decBo (eM M)) p := by
  have h1 : ∀ u < 16, EV (.mul (.cell (adr (Rep.bL2 + 498) 2 (e + 4))) (novB (.var (e + 4)) e 4)) env
      (Function.update venv (e + 4) (toWord u)) xw (rd M) (eM M (249 + u) * Scan.novE 4 u p) := fun u hu =>
    mul_ev (cellE_ev M (b := Rep.bL2 + 498) (k := 249) (upd_self venv _ _) (by omega) (by omega))
      (novB4_ev hu (upd_self venv _ _) hW)
  have h2 : ∀ u < 16, EV (.mul (eVu (e + 5)) (novB (.var (e + 5)) e 4)) env
      (Function.update venv (e + 5) (toWord u)) xw (rd M) ((decBo (eM M)).V.getD u 0 * Scan.novE 4 u p) :=
    fun u hu => mul_ev (eVu_ev M hu (upd_self venv _ _) hV) (novB4_ev hu (upd_self venv _ _) hW)
  refine ⟨⟨⟨by norm_num, fun u hu => (h1 u hu _).1⟩, by norm_num, fun u hu => (h2 u hu _).1⟩, ?_⟩
  rw [eden_mul, eS1, eden_sum, eS2, eden_sum, sum_congr rfl fun u hu => (h1 u (mem_range.1 hu) _).2,
    sum_congr rfl fun u hu => (h2 u (mem_range.1 hu) _).2, pE]
  have a1 : ∑ u : Fin 16, gv (decGam (eM M)) (⟨152 + ↑u, by omega⟩ : Fin (167 + 1)) * Scan.novE 4 (↑u) p =
      ∑ u ∈ range 16, eM M (249 + u) * Scan.novE 4 u p := by
    rw [← sumFin16 (fun u => eM M (249 + u) * Scan.novE 4 u p)]
    exact sum_congr rfl fun u _ => by rw [gam_eq (eM M) (k := 152 + (u : ℕ)) (by omega), show 97 + (152 + (u : ℕ)) = 249 + u by omega]
  rw [a1, sumFin16 (fun u => (decBo (eM M)).V.getD u 0 * Scan.novE 4 u p)]

theorem ePE_val (M : Mem) {P : EE} {e : ℕ} (he : 16 ≤ e) (he' : e ≤ 30) {env : ℕ → E2} {venv : ℕ → Word}
    {xw : Word} {p : E2} (hC : ∀ i < 4, env (1 + i) = (Scan.ph i (uK (2 ^ i)))⁻¹)
    (hV : env 15 = (decBo (eM M)).V.getD 15 0) (hP : Below P e env venv xw (rd M) p) :
    eok (ePE P e) e env venv xw (rd M) ∧
      eden (ePE P e) e env venv xw (rd M) = pE (gv (decGam (eM M))) (decBo (eM M)) p := by
  have hp' : ∀ (env' : ℕ → E2) (d : ℕ), e ≤ d → (∀ k < e, env' k = env k) → ∀ v,
      EV P env' (Function.update venv d (toWord v)) xw (rd M) p :=
    fun env' d hd h v => hP env' _ h (fun k hk => Function.update_of_ne (by omega) ..)
  refine letE_val (ePW_val (by norm_num) (hC 0 (by norm_num)) fun v _ => hp' _ _ le_rfl (fun _ _ => rfl) v) ?_
  refine letE_val (ePW_val (by norm_num) (by rw [upd_ne _ (by omega)]; exact hC 1 (by norm_num))
    fun v _ => hp' _ _ (by omega) (fun k hk => upd_ne _ (by omega)) v) ?_
  refine letE_val (ePW_val (by norm_num) (by rw [upd_ne _ (by omega), upd_ne _ (by omega)]; exact hC 2 (by norm_num))
    fun v _ => hp' _ _ (by omega) (fun k hk => by rw [upd_ne _ (by omega), upd_ne _ (by omega)]) v) ?_
  refine letE_val (ePW_val (by norm_num)
    (by rw [upd_ne _ (by omega), upd_ne _ (by omega), upd_ne _ (by omega)]; exact hC 3 (by norm_num))
    fun v _ => hp' _ _ (by omega) (fun k hk => by rw [upd_ne _ (by omega), upd_ne _ (by omega), upd_ne _ (by omega)]) v) ?_
  refine eS12_val M he he' (fun i hi => ?_) ?_
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rw [upd_ne _ (by omega), upd_ne _ (by omega), upd_ne _ (by omega), upd_eq _ (by omega)]
    · rw [upd_ne _ (by omega), upd_ne _ (by omega), upd_eq _ (by omega)]
    · rw [upd_ne _ (by omega), upd_eq _ (by omega)]
    · rw [upd_eq _ (by omega)]
  · rw [upd_ne _ (by omega), upd_ne _ (by omega), upd_ne _ (by omega), upd_ne _ (by omega)]; exact hV

/-! ## Lagrange basis values -/

theorem prod_erase_ite (g : ℕ → E2) {r : ℕ} (hr : r < 16) :
    ∏ s ∈ univ.erase (⟨r, hr⟩ : Fin 16), g s = ∏ s ∈ range 16, if s = r then 1 else g s := by
  rw [← Fin.prod_univ_eq_prod_range (fun s => if s = r then 1 else g s) 16,
    ← Finset.mul_prod_erase univ (fun s : Fin 16 => if (s : ℕ) = r then 1 else g s) (mem_univ ⟨r, hr⟩),
    if_pos rfl, one_mul]
  exact prod_congr rfl fun s hs => (if_neg fun h => (mem_erase.1 hs).1 (Fin.ext h)).symm

theorem lag_range (f : ℕ → E2) {r : ℕ} (hr : r < 16) (x : E2) :
    Scan.lag (fun s : Fin 16 => f s) ⟨r, hr⟩ x =
      (∏ s ∈ range 16, if s = r then 1 else (x + f s)) * (∏ s ∈ range 16, if s = r then 1 else (f r + f s))⁻¹ := by
  rw [Scan.lag]
  simp only [CharTwo.sub_eq_add, div_eq_mul_inv]
  rw [prod_mul_distrib, prod_inv_distrib, prod_erase_ite (fun s => x + f s) hr,
    prod_erase_ite (fun s => f r + f s) hr]

/-- `lag(N; r)(X)` with nodes `N j` (from loop variable `j`), `r` the loop variable `jr`. -/
def eLAG (X : EE) (N : ℕ → EE) (jr d : ℕ) : EE :=
  .mul (.prod 16 (.ite (.op .eq (.var d) (.var jr)) (.cst 1 0) (.add X (N d))))
    (.inv (.prod 16 (.ite (.op .eq (.var (d + 1)) (.var jr)) (.cst 1 0) (.add (N jr) (N (d + 1))))))

theorem eq_ite_ev {a b : ℕ} (ha : a < 16) (hb : b < 16) {A B : WE} {e1 e2 : EE} {env : ℕ → E2} {venv : ℕ → Word}
    {xw : Word} {hp : ℕ → Word} {v1 v2 : E2} (hA : wden venv xw hp A = toWord a) (hB : wden venv xw hp B = toWord b)
    (oA : wok venv xw hp A) (oB : wok venv xw hp B) (h1 : EV e1 env venv xw hp v1) (h2 : EV e2 env venv xw hp v2) :
    EV (.ite (.op .eq A B) e1 e2) env venv xw hp (if a = b then v1 else v2) := by
  have := ite_ev (c := .op .eq A B) ⟨oA, oB⟩ h1 h2
  simp only [wden, hA, hB] at this
  by_cases h : a = b
  · rw [if_pos h]; rwa [if_neg (by rw [eq_word (by omega) (by omega)]; exact not_not.2 h)] at this
  · rw [if_neg h]; rwa [if_pos ((eq_word (by omega) (by omega)).2 h)] at this

theorem eLAG_val {X : EE} {N : ℕ → EE} {jr d r : ℕ} (hr : r < 16) (hjr : jr < d) {env : ℕ → E2}
    {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {x : E2} {f : ℕ → E2}
    (hX : ∀ venv', EV X env venv' xw hp x)
    (hN : ∀ j s venv', s < 16 → venv' j = toWord s → EV (N j) env venv' xw hp (f s))
    (hv : venv jr = toWord r) :
    eok (eLAG X N jr d) d env venv xw hp ∧
      eden (eLAG X N jr d) d env venv xw hp = Scan.lag (fun s : Fin 16 => f s) ⟨r, hr⟩ x := by
  have k1 : ∀ s < 16, EV (.ite (.op .eq (.var d) (.var jr)) (.cst 1 0) (.add X (N d))) env
      (Function.update venv d (toWord s)) xw hp (if s = r then 1 else x + f s) := fun s hs =>
    eq_ite_ev hs hr (upd_self venv _ _) (by simp only [wden]; rw [Function.update_of_ne (by omega), hv]) trivial
      trivial one_ev (add_ev (hX _) (hN d s _ hs (upd_self venv _ _)))
  have k2 : ∀ s < 16, EV (.ite (.op .eq (.var (d + 1)) (.var jr)) (.cst 1 0) (.add (N jr) (N (d + 1)))) env
      (Function.update venv (d + 1) (toWord s)) xw hp (if s = r then 1 else f r + f s) := fun s hs =>
    eq_ite_ev hs hr (upd_self venv _ _) (by simp only [wden]; rw [Function.update_of_ne (by omega), hv]) trivial
      trivial one_ev (add_ev (hN jr r _ hr (by rw [Function.update_of_ne (by omega), hv]))
        (hN (d + 1) s _ hs (upd_self venv _ _)))
  refine ⟨⟨⟨by norm_num, fun s hs => (k1 s hs _).1⟩, by norm_num, fun s hs => (k2 s hs _).1⟩, ?_⟩
  rw [eLAG, eden_mul, eden_prod, eden_inv, eden_prod, prod_congr rfl fun s hs => (k1 s (mem_range.1 hs) _).2,
    prod_congr rfl fun s hs => (k2 s (mem_range.1 hs) _).2, lag_range f hr x]

end Lvm6.Whir.PQ.BLD.Scan.Dsl

end

-- ===== module ScanGV2 =====
section

/-!
# CN-SCAN: the node values, the sums and `G_E(point x)`
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD

section vals
variable {d : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}

theorem ev_val {e : EE} {v : E2} (h : EV e env venv xw hp v) : eok e d env venv xw hp ∧ eden e d env venv xw hp = v := h d

theorem mul_val {a b : EE} {va vb : E2} (ha : eok a d env venv xw hp ∧ eden a d env venv xw hp = va)
    (hb : eok b (d + 1) env venv xw hp ∧ eden b (d + 1) env venv xw hp = vb) :
    eok (.mul a b) d env venv xw hp ∧ eden (.mul a b) d env venv xw hp = va * vb :=
  ⟨⟨ha.1, hb.1⟩, by rw [eden_mul, ha.2, hb.2]⟩

theorem add_val {a b : EE} {va vb : E2} (ha : eok a d env venv xw hp ∧ eden a d env venv xw hp = va)
    (hb : eok b (d + 1) env venv xw hp ∧ eden b (d + 1) env venv xw hp = vb) :
    eok (.add a b) d env venv xw hp ∧ eden (.add a b) d env venv xw hp = va + vb :=
  ⟨⟨ha.1, hb.1⟩, by rw [eden_add, ha.2, hb.2]⟩

theorem inv_val {a : EE} {va : E2} (ha : eok a d env venv xw hp ∧ eden a d env venv xw hp = va) :
    eok (.inv a) d env venv xw hp ∧ eden (.inv a) d env venv xw hp = va⁻¹ := ⟨ha.1, by rw [eden_inv, ha.2]⟩

theorem sumF_val {n : ℕ} (hn : n < 2 ^ 64) {e : EE} {g : Fin n → E2}
    (h : ∀ v : Fin n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp ∧
      eden e (d + 1) env (Function.update venv d (toWord v)) xw hp = g v) :
    eok (.sum n e) d env venv xw hp ∧ eden (.sum n e) d env venv xw hp = ∑ v, g v :=
  ⟨⟨hn, fun v hv => (h ⟨v, hv⟩).1⟩, by rw [eden_sum, Finset.sum_range]; exact sum_congr rfl fun v _ => (h v).2⟩
end vals

/-- The inputs held in the top lets. -/
structure TopEnv (M : Mem) (x : ℕ) (env : ℕ → E2) : Prop where
  C : ∀ i < 5, env (1 + i) = (Scan.ph i (uK (2 ^ i)))⁻¹
  Y : env 6 = uK x
  W : ∀ i < 8, env (7 + i) = whE i (uK x)
  V : env 15 = (decBo (eM M)).V.getD 15 0

theorem TopEnv.upd {M : Mem} {x : ℕ} {env : ℕ → E2} (h : TopEnv M x env) {d : ℕ} (hd : 16 ≤ d) (v : E2) :
    TopEnv M x (Function.update env d v) :=
  ⟨fun i hi => by rw [upd_ne _ (by omega)]; exact h.C i hi, by rw [upd_ne _ (by omega)]; exact h.Y,
    fun i hi => by rw [upd_ne _ (by omega)]; exact h.W i hi, by rw [upd_ne _ (by omega)]; exact h.V⟩

/-! ## The node values `W(z_r)` -/

/-- `ζ' = c·ζ`. -/ def eZP (d : ℕ) : EE := .mul (PH 4 (KK 4) d) (eMc 80)

theorem cE_eq : cE = Scan.ph 4 (uK (2 ^ 4)) := by rw [cE]; exact Scan.cB_ph (by norm_num)

theorem eZP_val (M : Mem) {d : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} :
    eok (eZP d) d env venv xw (rd M) ∧ eden (eZP d) d env venv xw (rd M) = zeta' (decBo (eM M)) := by
  have h := mul_val (PH_val (i := 4) (d := d) (env := env) (venv := venv) (xw := xw) (hp := rd M) (by norm_num)
    fun v _ => KK_ev (i := 4) (by norm_num)) (ev_val (eMc_ev M (k := 80) (by norm_num)))
  exact ⟨h.1, h.2.trans (by rw [zeta', cE_eq]; rfl)⟩

def eAr : EE := .sum 16 (.mul (ePE (eUN 20) 21) (eLAG (.lv 19) eUN 20 22))

/-- **`W(z_r)`** at depth `19` (`r` the loop variable `18`): lets `z_r` (`19`), `a_r` (`20`). -/
def eWNE : EE := .letE (eZN 18) (.letE eAr (.add (.lv 20)
  (.mul (.mul (eZP 22) (.add (ePE (.lv 19) 23) (.lv 20))) (.inv (PH 4 (.lv 19) 23)))))

theorem eWNE_val (M : Mem) {x : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} (hT : TopEnv M x env)
    (r : Fin 16) (hr : venv 18 = toWord r) :
    eok eWNE 19 env venv xw (rd M) ∧ eden eWNE 19 env venv xw (rd M) =
      wNE (gv (decGam (eM M))) (decBo (eM M)) r := by
  set γ := gv (decGam (eM M))
  set bo := decBo (eM M)
  set z := Scan.zN r
  set a := ∑ s, pE γ bo (Scan.uN s) * Scan.lag Scan.uN s z
  have hz : EV (eZN 18) env venv xw (rd M) z := eZN_ev r.isLt hr
  have T1 := hT.upd (d := 19) (by norm_num) z
  have hA : eok eAr 20 (Function.update env 19 z) venv xw (rd M) ∧
      eden eAr 20 (Function.update env 19 z) venv xw (rd M) = a := by
    refine sumF_val (by norm_num) fun s => mul_val ?_ ?_
    · exact ePE_val M (by norm_num) (by norm_num) (fun i hi => T1.C i (by omega)) T1.V
        (below_UN (s := s) (by norm_num) s.isLt (upd_self venv _ _))
    · have hX : ∀ venv', EV (.lv 19) (Function.update env 19 z) venv' xw (rd M) z := fun venv' => by
        have := lv_ev 19 (env := Function.update env 19 z) (venv := venv') (xw := xw) (hp := rd M)
        rwa [Function.update_self] at this
      have := eLAG_val (X := .lv 19) (N := eUN) (jr := 20) (d := 22) (r := s) s.isLt (by norm_num)
        (env := Function.update env 19 z) (venv := Function.update venv 20 (toWord s)) (xw := xw) (hp := rd M)
        (x := z) (f := uK) hX (fun j s' venv' hs' hj => eUN_ev hs' hj) (upd_self venv _ _)
      exact this
  have T2 := T1.upd (d := 20) (by norm_num) a
  set env2 := Function.update (Function.update env 19 z) 20 a
  have e19 : env2 19 = z := by
    show Function.update (Function.update env 19 z) 20 a 19 = z
    rw [upd_ne _ (by norm_num), Function.update_self]
  have e20 : env2 20 = a := Function.update_self ..
  refine letE_val (ev_val hz) (letE_val hA ?_)
  have hB : Below (.lv 19) 23 env2 venv xw (rd M) z := by
    have := below_lv (j := 19) (n := 23) (by norm_num) (env := env2) (venv := venv) (xw := xw) (hp := rd M)
    rwa [e19] at this
  have hPE := ePE_val M (P := .lv 19) (e := 23) (by norm_num) (by norm_num) (env := env2) (venv := venv) (xw := xw)
    (fun i hi => T2.C i (by omega)) T2.V hB
  have hPH := PH_val (i := 4) (by norm_num) (Z := .lv 19) (d := 23) (env := env2) (venv := venv) (xw := xw)
    (hp := rd M) (z := z) fun v _ => by rw [← e19]; exact lv_ev 19
  have := add_val (ev_val (d := 21) (lv_ev 20 (env := env2) (venv := venv) (xw := xw) (hp := rd M)))
    (mul_val (mul_val (eZP_val M) (add_val hPE (ev_val (lv_ev 20)))) (inv_val hPH))
  refine ⟨this.1, this.2.trans ?_⟩
  rw [e20, wNE, CharTwo.sub_eq_add, div_eq_mul_inv, mul_assoc]

/-! ## The sums of `B` -/

/-- The lane value `g_m(x)` at `wB6 1 + 2(16x + m)`. -/
def eG (j : ℕ) : EE := .cell (.op .add (.op .add (.lit (toWord (XGB.wB6 1))) (.op .mul (.lit (toWord 64)) .col))
  (.op .mul (.lit (toWord 2)) (.var j)))

theorem wB_eq : XGB.wB6 1 = 2080374784 := by decide

theorem eG_ev (M : Mem) {j m x : ℕ} (hm : m < 32) (hx : x < 2 ^ 22) {env : ℕ → E2} {venv : ℕ → Word}
    (hj : venv j = toWord m) : EV (eG j) env venv (toWord x) (rd M) (gM M x (bitsOf m)) := by
  have := cell_ev (A := .op .add (.op .add (.lit (toWord (XGB.wB6 1))) (.op .mul (.lit (toWord 64)) .col))
    (.op .mul (.lit (toWord 2)) (.var j))) (env := env) (venv := venv) (xw := toWord x) (hp := rd M)
    (n := XGB.wB6 1 + 64 * x + 2 * m) ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩
    (by simp only [wden, hj, tw_mul, tw_add]) (by rw [wB_eq]; unfold regs; omega) (by rw [wB_eq]; omega)
  have e : gM M x (bitsOf m) = hpE (rd M) (XGB.wB6 1 + 64 * x + 2 * m) := by
    show rdE2 M _ = rdE2 M _
    rw [bitsOf_nat ⟨m, hm⟩]; congr 1; ring
  rw [e]; exact this

def eQS : EE := .sum 16 (.mul (.cell (adr (Rep.bL2 + 498) 2 17)) (novB (.var 17) 7 4))

theorem eQS_val (M : Mem) {x : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} (hT : TopEnv M x env) :
    eok eQS 17 env venv xw (rd M) ∧ eden eQS 17 env venv xw (rd M) =
      ∑ u : Fin 16, gv (decGam (eM M)) (⟨152 + ↑u, by omega⟩ : Fin (167 + 1)) * Scan.novE 4 u (uK x) := by
  refine sumF_val (by norm_num) fun u => ?_
  have := mul_val (d := 18) (ev_val (cellE_ev M (b := Rep.bL2 + 498) (j := 17) (k := 249) (v := u) (env := env)
    (xw := xw) (upd_self venv _ _) (by omega) (by omega)))
    (ev_val (novB4_ev (e := 7) (b := 17) u.isLt (upd_self venv _ _) (env := env) (xw := xw) (hp := rd M)
      fun i hi => hT.W i (by omega)))
  refine ⟨this.1, this.2.trans ?_⟩
  rw [gam_eq (eM M) (k := 152 + (u : ℕ)) (by omega), show 97 + (152 + (u : ℕ)) = 249 + u by omega]

open Lvm6.Whir.PQ.Unfolded Lvm6.PQFields
def eRaw (j : ℕ) : EE :=
  let hi := bitW (.var j) 0
  let x : EE := .cst 2 0
  let n : EE := .cst (toWord (encode (decode 4 % 2^32))) 0
  let a : WE := .op .add (.op .add (.lit (toWord (XGB.wB6 1))) (.op .mul (.lit (toWord 64)) .col))
    (.op .shr (.var j) (.lit (toWord 1)))
  .mul (.tau (.mul (.ite hi x (.cst 1 0)) (.cell a))) (.ite hi (.inv n) (.cst 1 0))

theorem tau_ev {a : EE} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {z : E2}
    (ha : EV a env venv xw hp z) : EV (.tau a) env venv xw hp ((bFmt.coord 0 z : B32) : E2) := by
  intro d
  refine ⟨(ha d).1, ?_⟩
  rw [eden_tau, (ha d).2, tau_fmt, uK_map, uK_eq]

theorem norm_code : ((bFmt.coord 0 (xE*xE) : B32) : E2) = uK (decode 4 % 2^32) := by
  rw [tau_fmt,uK_map]
  have hx : (xE*xE).re.toBitVec.toNat = 4 := by decide +kernel
  rw [hx]

theorem eRaw_ev (M : Mem) {j m x : ℕ} (hm : m < 128) (hx : x < 2 ^ 22) {env : ℕ → E2} {venv : ℕ → Word}
    (hj : venv j = toWord m) : EV (eRaw j) env venv (toWord x) (rd M) (MQ.rawE (rd M) x m) := by
  let a := 64*x+MQ.wB2+m/2
  have hc := cell_ev (A := .op .add (.op .add (.lit (toWord (XGB.wB6 1))) (.op .mul (.lit (toWord 64)) .col))
    (.op .shr (.var j) (.lit (toWord 1)))) (env:=env) (venv:=venv) (xw:=toWord x) (hp:=rd M)
    (n:=a) ⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩
    (by
      simp only [wden,hj,tw_mul]
      rw [shr_toWord (by omega : m < 2^64) (by decide : 1 < 64),tw_add,tw_add]
      unfold a MQ.wB2; rw [wB_eq]; congr 1; omega)
    (by unfold a MQ.wB2 regs; omega) (by unfold a MQ.wB2; omega)
  have hcX : EV (.cst 2 0) env venv (toWord x) (rd M) xE := cst_ev 2 0
  have hcN : EV (.cst (toWord (encode (decode 4 % 2^32))) 0) env venv (toWord x) (rd M)
      ((bFmt.coord 0 (xE*xE) : B32) : E2) := by rw [norm_code,uK_eq]; exact cst_ev _ _
  have hh := mul_ev (tau_ev (mul_ev (bit_ite_ev (.var j) (k:=0) (by decide) trivial hcX one_ev) hc))
    (bit_ite_ev (.var j) (k:=0) (by decide) trivial (inv_ev hcN) one_ev)
  simp only [wden,hj,toNat_tw (show m < 2^64 by omega), Nat.testBit_zero] at hh
  rcases (by omega : m%2 = 0 ∨ m%2 = 1) with he|he
  · simp only [decide_eq_true_eq, he, Nat.zero_ne_one, ↓reduceIte, one_mul,mul_one,tau_fmt,hpE,MQ.wK_toBitVec] at hh
    unfold MQ.rawE MQ.rawAt
    rw [he, show 2 ^ (32 * 0) = (1 : ℕ) by decide, Nat.div_one]; exact hh
  · simp only [decide_eq_true_eq, he, ↓reduceIte, highHalf] at hh
    rw [bFmt_coord_code, codeHalf, if_pos (by decide)] at hh
    simp only [hpE,MQ.wK_toBitVec] at hh
    unfold MQ.rawE MQ.rawAt
    rw [he]; exact hh

def eLR : EE := .sum 128 (.mul (eEQ7 3 18) (eRaw 18))
theorem eLR_val (M : Mem) {x : ℕ} (hx : x < 2 ^ 22) {env : ℕ → E2} {venv : ℕ → Word} :
    eok eLR 18 env venv (toWord x) (rd M) ∧ eden eLR 18 env venv (toWord x) (rd M) =
      LrE bFmt (decBo (eM M)) (gM M x) := by
  have h := sumF_val (d := 18) (env := env) (venv := venv) (xw := toWord x) (hp := rd M) (n := 128) (by norm_num)
    (e := .mul (eEQ7 3 18) (eRaw 18)) (g := fun m => eqAt ((decBo (eM M)).rs.take 7) m * MQ.rawE (rd M) x m)
    fun m => by
      have := mul_val (d := 19) (ev_val (eEQ7_ev M (b := 3) (j := 18) (v := m) (by norm_num) (by omega)
        (env := env) (xw := toWord x) (upd_self venv _ _))) (ev_val (eRaw_ev M m.isLt hx (upd_self venv _ _)))
      refine ⟨this.1, this.2.trans ?_⟩
      rw [eqAt_lo]
  refine ⟨h.1,h.2.trans ?_⟩
  refine (Finset.sum_range (fun m => eqAt ((decBo (eM M)).rs.take 7) m * MQ.rawE (rd M) x m)).symm.trans ?_
  rw [MQ.sum_rows, LrE]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [MQ.rawE_eq, mul_comm]
  rfl
def eWS : EE := .sum 16 (.mul eWNE (eLAG (.lv 6) eZN 18 20))

theorem eWS_val (M : Mem) {x : ℕ} {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} (hT : TopEnv M x env) :
    eok eWS 18 env venv xw (rd M) ∧ eden eWS 18 env venv xw (rd M) =
      ∑ r, wNE (gv (decGam (eM M))) (decBo (eM M)) r * Scan.lag Scan.zN r (uK x) := by
  refine sumF_val (by norm_num) fun r => mul_val (eWNE_val M hT r (upd_self venv _ _)) ?_
  have hX : ∀ venv', EV (.lv 6) env venv' xw (rd M) (uK x) := fun venv' => by rw [← hT.Y]; exact lv_ev 6
  exact eLAG_val (X := .lv 6) (N := eZN) (jr := 18) (d := 20) (r := r) r.isLt (by norm_num)
    (f := fun s => Lvm6.PQFields.omega + uK s) hX (fun j s venv' hs hj => eZN_ev hs hj) (upd_self venv _ _)

/-! ## The `A` sum -/

/-- `S_t(x) = Σ_m α^m g_m(x)`, `α = d_{2t+1}` (`t` the loop variable `16`): lets `α, α², α⁴, α⁸` (`17..20`). -/
def eSEt : EE := .letE (.cell (adr (Rep.bS + 2) 4 16)) (.letE (.mul (.lv 17) (.lv 17)) (.letE (.mul (.lv 18) (.lv 18)) (.letE (.mul (.lv 19) (.lv 19)) (.letE (.mul (.lv 20) (.lv 20)) (.sum 32 (.mul (novB (.var 22) 17 5) (eG 22)))))))
theorem eSEt_val (M : Mem) {x : ℕ} (hx : x < 2 ^ 22) {env : ℕ → E2} {venv : ℕ → Word} (t : Fin 152)
    (ht : venv 16 = toWord t) :
    eok eSEt 17 env venv (toWord x) (rd M) ∧ eden eSEt 17 env venv (toWord x) (rd M) =
      SE (gM M x) (alC (sM M) t) := by
  set α := alC (sM M) t
  have hα : EV (.cell (adr (Rep.bS + 2) 4 16)) env venv (toWord x) (rd M) α := by
    have := cellA_ev (b := Rep.bS + 2) (k := 4) (j := 16) (v := t) (env := env) (xw := toWord x) (hp := rd M) ht
      (by unfold Rep.bS regs; omega) (by unfold Rep.bS; omega)
    convert this using 1
    show rdE2 M _ = rdE2 M _
    congr 1; simp only [ixa]; ring
  have hP : ∀ i < 5, (Function.update (Function.update (Function.update (Function.update (Function.update env 17 α) 18 (α * α)) 19 ((α * α) * (α * α))) 20 (((α * α) * (α * α)) * ((α * α) * (α * α)))) 21 ((((α * α) * (α * α)) * ((α * α) * (α * α))) * (((α * α) * (α * α)) * ((α * α) * (α * α))))) (17+i) = α ^ (2^i) := by
    intro i hi; interval_cases i <;> simp [Function.update_apply] <;> ring
  have hS := sumF_val (d:=22) (env:=(Function.update (Function.update (Function.update (Function.update (Function.update env 17 α) 18 (α * α)) 19 ((α * α) * (α * α))) 20 (((α * α) * (α * α)) * ((α * α) * (α * α)))) 21 ((((α * α) * (α * α)) * ((α * α) * (α * α))) * (((α * α) * (α * α)) * ((α * α) * (α * α)))))) (venv:=venv)
    (xw:=toWord x) (hp:=rd M) (n:=32) (by norm_num)
    (e:=.mul (novB (.var 22) 17 5) (eG 22)) (g:=fun m => α ^ (m : ℕ) * gM M x (bitsOf m)) fun m => by
    have h1 := novB_ev (.var 22) 17 (n:=5) (by norm_num) (env:=(Function.update (Function.update (Function.update (Function.update (Function.update env 17 α) 18 (α * α)) 19 ((α * α) * (α * α))) 20 (((α * α) * (α * α)) * ((α * α) * (α * α)))) 21 ((((α * α) * (α * α)) * ((α * α) * (α * α))) * (((α * α) * (α * α)) * ((α * α) * (α * α))))))
      (venv := Function.update venv 22 (toWord m)) (xw := toWord x) (hp := rd M) trivial
    simp only [wden, upd_self, toNat_tw (show (m : ℕ) < 2 ^ 64 by omega)] at h1
    have := mul_val (d := 23) (ev_val h1) (ev_val (eG_ev M m.isLt hx (upd_self venv _ _)))
    refine ⟨this.1, this.2.trans ?_⟩
    rw [pow_bits α m m.isLt]
    exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hP i (mem_range.1 hi)])
  have hS' : ∑ m : Fin 32, α ^ (m : ℕ) * gM M x (bitsOf m) = SE (gM M x) α := by
    rw [SE, sum_lanes, Finset.sum_range]
    exact sum_congr rfl fun m _ => by rw [bitsOf_lane m]
  exact letE_val (ev_val hα) (letE_val (mul_val (ev_val (lv_ev _)) (ev_val (lv_ev _))) (letE_val (mul_val (ev_val (lv_ev _)) (ev_val (lv_ev _))) (letE_val (mul_val (ev_val (lv_ev _)) (ev_val (lv_ev _))) (letE_val (mul_val (ev_val (lv_ev _)) (ev_val (lv_ev _))) ⟨hS.1, hS.2.trans hS'⟩))))

theorem wK_ne_zero {w : Word} : wK w ≠ 0 ↔ w ≠ 0 :=
  ⟨fun h e => h (by rw [e]; rfl), fun h e => h (Scan.wK_inj (e.trans rfl))⟩

/-- `ξ_t` (or `ω`). -/
def eXI : EE := .ite (.ld (adr (Rep.bS + 1) 4 16)) (.cell (adr Rep.bS 4 16)) (.cst 0 1)

theorem eXI_ev (M : Mem) {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} (t : Fin 152)
    (ht : venv 16 = toWord t) : EV eXI env venv xw (rd M) (xiC (sM M) t) := by
  have hc := cellA_ev (b := Rep.bS) (k := 4) (j := 16) (v := t) (env := env) (xw := xw) (hp := rd M) ht
    (by unfold Rep.bS regs; omega) (by unfold Rep.bS; omega)
  have hA : (wden venv xw (rd M) (adr (Rep.bS + 1) 4 16)).toNat = Rep.bS + 1 + 4 * t := by
    rw [adr_val xw _ ht, toNat_tw (by unfold Rep.bS; omega)]
  have := ite_ev (c := .ld (adr (Rep.bS + 1) 4 16)) (env := env) (venv := venv) (xw := xw) (hp := rd M)
    ⟨⟨trivial, trivial, trivial⟩, by rw [hA]; unfold Rep.bS regs; omega⟩ hc (cst_ev 0 1)
  simp only [wden, hA] at this
  have e : sM M (ixi t) = hpE (rd M) (Rep.bS + 4 * t) := by
    show rdE2 M _ = rdE2 M _; congr 1; simp only [ixi]; ring
  have e2 : (sM M (ixi t)).im = wK (rd M (Rep.bS + 1 + 4 * t)) := by rw [e]; show wK _ = _; congr 2; omega
  rw [xiC, e2, e]
  by_cases h : rd M (Rep.bS + 1 + 4 * t) = 0
  · rw [if_pos h] at this; rw [if_neg (by rw [h]; exact not_not.2 rfl)]; exact this
  · rw [if_neg h] at this; rw [if_pos (wK_ne_zero.2 h)]; exact this

def eA : EE := .sum 152 (.mul (.mul (.add eSEt (.cell (adr Rep.bV 2 16))) (.inv (.add (.lv 6) eXI)))
  (.cell (adr (Rep.bL2 + 194) 2 16)))

theorem eA_val (M : Mem) {x : ℕ} (hx : x < 2 ^ 22) {env : ℕ → E2} {venv : ℕ → Word} (hT : TopEnv M x env) :
    eok eA 16 env venv (toWord x) (rd M) ∧ eden eA 16 env venv (toWord x) (rd M) =
      ∑ t : Fin 152, gv (decGam (eM M)) (⟨t, by omega⟩ : Fin (167 + 1)) *
        (SE (gM M x) (alC (sM M) t) + (vM M).getD t 0) / (uK x + xiC (sM M) t) := by
  refine sumF_val (by norm_num) fun t => ?_
  have hv : EV (.cell (adr Rep.bV 2 16)) env (Function.update venv 16 (toWord t)) (toWord x) (rd M)
      ((vM M).getD t 0) := by
    have := cellA_ev (b := Rep.bV) (k := 2) (j := 16) (v := t) (env := env) (xw := toWord x) (hp := rd M)
      (upd_self venv _ _) (by unfold Rep.bV regs; omega) (by unfold Rep.bV; omega)
    rwa [show (vM M).getD t 0 = hpE (rd M) (Rep.bV + 2 * t) from by rw [vM, getD_ofFn _ t.isLt]; rfl]
  have hy : EV (.lv 6) env (Function.update venv 16 (toWord t)) (toWord x) (rd M) (uK x) := by
    rw [← hT.Y]; exact lv_ev 6
  have := mul_val (d := 17) (mul_val (add_val (eSEt_val M hx t (upd_self venv _ _)) (ev_val hv))
    (inv_val (ev_val (add_ev hy (eXI_ev M t (upd_self venv _ _))))))
    (ev_val (cellE_ev M (b := Rep.bL2 + 194) (j := 16) (k := 97) (v := t) (env := env) (xw := toWord x)
      (upd_self venv _ _) (by omega) (by omega)))
  refine ⟨this.1, this.2.trans ?_⟩
  rw [gam_eq (eM M) (k := t) (by omega), div_eq_mul_inv]; ring

end Lvm6.Whir.PQ.BLD.Scan.Dsl

end

-- ===== module ScanTerm =====
section

/-!
# CN-SCAN: the column expression `eCol` and its value `qV M x + respV M x`
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD

def eB : EE := .add (.mul eQS eLR) eWS
/-- **`G_E(point x)`** at depth `16`. -/
def eGV : EE := .add eA (.mul eB (.inv (.add (.lv 11) (eMc 80))))
/-- **`τ(G_E(point x))`**. -/
def eQ : EE := .tau eGV

theorem eQ_val (M : Mem) {x : ℕ} (hx : x < 2 ^ 22) {env : ℕ → E2} {venv : ℕ → Word} (hT : TopEnv M x env) :
    eok eQ 16 env venv (toWord x) (rd M) ∧ eden eQ 16 env venv (toWord x) (rd M) = qV M x := by
  have h11 : EV (.lv 11) env venv (toWord x) (rd M) (whE 4 (uK x)) := by rw [← hT.W 4 (by norm_num)]; exact lv_ev 11
  have h := add_val (eA_val M hx hT) (mul_val (add_val (mul_val (eQS_val M hT) (eLR_val M hx)) (eWS_val M hT))
    (inv_val (ev_val (add_ev h11 (eMc_ev M (k := 80) (by norm_num))))))
  refine ⟨h.1, ?_⟩
  rw [eQ, eden_tau]; show _ = qV M x
  have hg : eden eGV 16 env venv (toWord x) (rd M) = gV M x := by
    rw [eGV, eB, h.2]; simp only [gV]; rw [div_eq_mul_inv, zeta_eq]
  rw [hg, qV, uK_eq]

/-! ## The top lets -/

/-- `C_i = W_i(point 2^i)⁻¹` at depth `1 + i`. -/ def eCi (i : ℕ) : EE := .inv (PH i (KK i) (1 + i))
/-- `y = point x`. -/ def eY : EE := ukE .col 22
/-- `Ŵ_i(y)` at depth `7 + i`, from `C_i`. -/ def eWi (i : ℕ) : EE := .mul (PH i (.lv 6) (7 + i)) (.lv (1 + i))
/-- `Ŵ_i(y)` at depth `7 + i`, inverting `W_i(point 2^i)`. -/
def eWextra (i : ℕ) : EE := .mul (PH i (.lv 6) (9 + i)) (.inv (PH i (KK i) (9 + i + 1)))
def eWj (i : ℕ) : EE := .mul (PH i (.lv 6) (7 + i)) (.inv (PH i (KK i) (7 + i + 1)))

/-- **The column expression** at depth `1`: lets `C_0..C_4` (`1..5`), `y` (`6`), `Ŵ_0..Ŵ_7(y)` (`7..14`),
`V_15` (`15`), then `τ(G_E(y)) + g(y)`. -/
def eCol : EE := .letE (eCi 0) (.letE (eCi 1) (.letE (eCi 2) (.letE (eCi 3) (.letE (eCi 4) (.letE eY
  (.letE (eWi 0) (.letE (eWi 1) (.letE (eWi 2) (.letE (eWi 3) (.letE (eWi 4) (.letE (eWj 5) (.letE (eWj 6)
  (.letE (eWj 7) (.letE eV15 (.add eQ (.letE (eWextra 8) (.letE (eWextra 9) eR)))))))))))))))))

section top
variable {env : ℕ → E2} {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word}

theorem eCi_val {i : ℕ} (hi : i ≤ 9) :
    eok (eCi i) (1 + i) env venv xw hp ∧ eden (eCi i) (1 + i) env venv xw hp = (Scan.ph i (uK (2 ^ i)))⁻¹ :=
  inv_val (PH_val hi fun _ _ => KK_ev (i := i) (by omega))

theorem eY_val {x : ℕ} (hx : x < 2 ^ 22) {d : ℕ} :
    eok eY d env venv (toWord x) hp ∧ eden eY d env venv (toWord x) hp = uK x := by
  have := ukE_val .col env venv (toWord x) hp trivial 22 (by norm_num) d
  simp only [wden, toNat_tw (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx] at this
  exact this

theorem eWi_val {i x : ℕ} (hi : i ≤ 9) (h6 : env 6 = uK x) (hC : env (1 + i) = (Scan.ph i (uK (2 ^ i)))⁻¹) :
    eok (eWi i) (7 + i) env venv xw hp ∧ eden (eWi i) (7 + i) env venv xw hp = whE i (uK x) := by
  have h := mul_val (PH_val (i := i) (Z := .lv 6) (d := 7 + i) (env := env) (venv := venv) (xw := xw) (hp := hp)
    (z := uK x) hi fun _ _ => by rw [← h6]; exact lv_ev 6) (ev_val (lv_ev (1 + i)))
  exact ⟨h.1, h.2.trans (by rw [hC, whE, div_eq_mul_inv])⟩

theorem eWextra_val {i x : ℕ} (hi : i ≤ 9) (h6 : env 6 = uK x) :
    eok (eWextra i) (9 + i) env venv xw hp ∧ eden (eWextra i) (9 + i) env venv xw hp = whE i (uK x) := by
  have h := mul_val (PH_val (i := i) (Z := .lv 6) (d := 9 + i) (env := env) (venv := venv) (xw := xw) (hp := hp)
    (z := uK x) hi fun _ _ => by rw [← h6]; exact lv_ev 6)
    (inv_val (PH_val (i := i) (d := 9 + i + 1) hi fun _ _ => KK_ev (i := i) (by omega)))
  exact ⟨h.1, h.2.trans (by rw [whE, div_eq_mul_inv])⟩
theorem eWj_val {i x : ℕ} (hi : i ≤ 9) (h6 : env 6 = uK x) :
    eok (eWj i) (7 + i) env venv xw hp ∧ eden (eWj i) (7 + i) env venv xw hp = whE i (uK x) := by
  have h := mul_val (PH_val (i := i) (Z := .lv 6) (d := 7 + i) (env := env) (venv := venv) (xw := xw) (hp := hp)
    (z := uK x) hi fun _ _ => by rw [← h6]; exact lv_ev 6)
    (inv_val (PH_val (i := i) (d := 7 + i + 1) hi fun _ _ => KK_ev (i := i) (by omega)))
  exact ⟨h.1, h.2.trans (by rw [whE, div_eq_mul_inv])⟩
end top

set_option maxRecDepth 4000 in
/-- **The column's value**: `τ(G_E(point x)) + g(point x)`. -/
theorem eCol_val (M : Mem) {x : ℕ} (hx : x < 2 ^ 22) (env : ℕ → E2) (venv : ℕ → Word) :
    eok eCol 1 env venv (toWord x) (rd M) ∧ eden eCol 1 env venv (toWord x) (rd M) = qV M x + respV M x := by
  refine letE_val (eCi_val (i := 0) (by norm_num)) (letE_val (eCi_val (i := 1) (by norm_num))
    (letE_val (eCi_val (i := 2) (by norm_num)) (letE_val (eCi_val (i := 3) (by norm_num))
    (letE_val (eCi_val (i := 4) (by norm_num)) (letE_val (eY_val hx)
    (letE_val (eWi_val (i := 0) (x := x) (by norm_num) ?_ ?_) (letE_val (eWi_val (i := 1) (x := x) (by norm_num) ?_ ?_)
    (letE_val (eWi_val (i := 2) (x := x) (by norm_num) ?_ ?_) (letE_val (eWi_val (i := 3) (x := x) (by norm_num) ?_ ?_)
    (letE_val (eWi_val (i := 4) (x := x) (by norm_num) ?_ ?_) (letE_val (eWj_val (i := 5) (x := x) (by norm_num) ?_)
    (letE_val (eWj_val (i := 6) (x := x) (by norm_num) ?_) (letE_val (eWj_val (i := 7) (x := x) (by norm_num) ?_)
    (letE_val (eV15_val M ?_) (add_val (eQ_val M hx ⟨?_, ?_, ?_, ?_⟩) (letE_val (eWextra_val (i:=8) (x:=x) (by norm_num) ?_) (letE_val (eWextra_val (i:=9) (x:=x) (by norm_num) ?_) (eR_val M x _ venv ?_))))))))))))))))))
  all_goals first
    | (intro i hi; interval_cases i <;> simp only [Function.update_apply] <;> norm_num)
    | (simp only [Function.update_apply]; norm_num)

end Lvm6.Whir.PQ.BLD.Scan.Dsl

end

end

section
-- ReadyBuilder

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module BLDFinal =====
section

/-!
# CN-BLD item 5: the builder `bld` and `BuildOK bFmt bld`, given `scan` (item 2) and `sf` (item 4's SF)

`buildOK_final`: `ScanOK scan → SFOK sf → BuildOK bFmt (bldOf scan wr (matOf sf))`;
`checked_final` combines the builder caps. The complete descent also includes the solver, fill and level 0.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep

/-- **`SysOKPQ` for the builder** with the write phase (CN-WR) and `mat`, from any scan and staging proved. -/
theorem buildOK_final {scan sf : XIR} (hscan : ScanOK scan) (hsf : SFOK sf) :
    BuildOK bFmt (bldOf scan wr (matOf sf)) :=
  buildOK_bldOf (decodeL2 bFmt) hscan wr_writeOK (matOK_of hsf)

theorem checked_final {scan sf : XIR} (hs : Checked scan cScan zScan) (hf : Checked sf 100000000000 76000) :
    Checked (bldOf scan wr (matOf sf)) (cScan + (cWr + cMat17 + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_seq hs (checked_seq wr_checked (checked_matOf hf))

end Lvm6.Whir.PQ.BLD


end

-- ===== module MatSF =====
section

/-!
# CN-MATSF: phases S and F of the builder's `mat`

`sf = comp 0 (sPh ; sF)`: phase S writes the sample rows `RsA` (rows `r < 152`), phase F the fold coefficients
`(RfA j).coeff kk` (rows `152 + kk`) at the staging. **`sfOK : SFOK sf`**, **`sf_checked`**: its static facts.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields
open LeanVM.Protocol.Compile (Ev)

/-- The two phases. -/
def sfQ : Q := .seq sPh sF

/-- **SF**: the compiled phases. -/
def sf : XIR := comp 0 sfQ

instance (a : ℕ) : Decidable (ER a) := by unfold ER; infer_instance
instance (a : ℕ) : Decidable (IR a) := by unfold IR; infer_instance

/-- The register discipline, as a Boolean. -/
def wfB : ℕ → Q → Bool
  | _, .mulE d a b => decide (ER d ∧ ER a ∧ ER b)
  | _, .addE d a b => decide (ER d ∧ ER a ∧ ER b)
  | _, .invE d a => decide (ER d ∧ ER a)
  | _, .movE d a => decide (ER d ∧ ER a)
  | _, .cstE d _ _ => decide (ER d)
  | _, .ptE d r => decide (ER d ∧ IR r)
  | _, .ldE d r => decide (ER d ∧ IR r)
  | _, .ldK d r => decide (ER d ∧ IR r)
  | _, .ldI d r => decide (IR d ∧ IR r)
  | _, .stE r d => decide (IR r ∧ ER d)
  | _, .setI d _ => decide (IR d)
  | _, .opI _ d a b => decide (IR d ∧ (IR a ∨ a < 4) ∧ (IR b ∨ b < 4))
  | _, .imI r d => decide (IR r ∧ ER d)
  | k, .seq p q => wfB k p && wfB k q
  | k, .ite r p q => decide (IR r) && wfB k p && wfB k q
  | k, .loop n b => decide (k < 5 ∧ n < 2 ^ 64) && wfB (k + 1) b


theorem wfB_sound : ∀ (c : Q) (k : ℕ), wfB k c = true → WFQ k c
  | .mulE .., _, h | .addE .., _, h | .invE .., _, h | .movE .., _, h | .cstE .., _, h | .ptE .., _, h
  | .ldE .., _, h | .ldK .., _, h | .ldI .., _, h | .stE .., _, h | .setI .., _, h | .opI .., _, h
  | .imI .., _, h => by simpa [wfB, WFQ] using h
  | .seq p q, k, h => by
    simp only [wfB, Bool.and_eq_true] at h
    exact ⟨wfB_sound p k h.1, wfB_sound q k h.2⟩
  | .ite r p q, k, h => by
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, wfB_sound p k h.1.2, wfB_sound q k h.2⟩
  | .loop n b, k, h => by
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wfB_sound b (k + 1) h.2⟩

theorem wf_sf : WFQ 0 sfQ := wfB_sound _ _ (by decide +kernel)

/-- **The static facts**: well formed, fixed, no output, cost `≤ 100000000000`, size `≤ 76000`. -/
theorem sf_checked : Checked sf 100000000000 76000 := by
  unfold Checked; decide +kernel

theorem regs_eq : regs = 256 := rfl

/-- **SF's specification.** -/
theorem sfOK : SFOK sf := by
  intro I s cs ss vv l2 hInv hsz hB
  have hR0 : Rel (rd s.M) s.M ⟨rdE2 s.M, rd s.M⟩ :=
    ⟨hInv, hsz, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hR : Rel (rd s.M) (semXIR I sf s).M (evalQ (rd s.M) sfQ ⟨rdE2 s.M, rd s.M⟩) := sim I sfQ 0 s _ wf_sf hR0
  refine ⟨⟨hR.inv, Lvm6.FD.sem_oF I sf s sf_checked.2.2.1, fun x hx1 hx2 ↦ ?_⟩, fun xs hL hadm hX hW ↦ ?_⟩
  · rw [regs_eq] at hx1
    refine hR.hp x hx1 ?_
    have := Lvm6.Whir.PQ.BLD.map_ok
    rw [zw_eq]; dsimp only; omega
  have hq : ∀ k < 1288, QK (rd s.M) k < 2 ^ 22 := fun k hk ↦ by rw [QK_eq hX hk]; exact (xs k).isLt
  have e1 : evalQ (rd s.M) sfQ ⟨rdE2 s.M, rd s.M⟩ = evalQ (rd s.M) sF (evalQ (rd s.M) sPh ⟨rdE2 s.M, rd s.M⟩) :=
    ev_seq sPh sF _
  obtain ⟨hS, -⟩ := sPh_spec (inp := rd s.M) ⟨rdE2 s.M, rd s.M⟩ hq
  have hF := sF_spec (inp := rd s.M) (evalQ (rd s.M) sPh ⟨rdE2 s.M, rd s.M⟩) (z := zeta' (decBo (l2Val l2))) hq
    (by rw [Nm_eq, zM_eq hB hL]; rfl) (by rw [VcM_eq hB hL]; exact natDeg_VpolB _)
  unfold At at hF
  obtain ⟨hF1, hF2⟩ := hF
  have hz : ∀ a, Zw a → a % 2 = 0 → rdE2 (semXIR I sf s).M a =
      (evalQ (rd s.M) sF (evalQ (rd s.M) sPh ⟨rdE2 s.M, rd s.M⟩)).e a := fun a h1 h2 ↦ by
    rw [hR.ez a h1 h2, e1]
  refine ⟨fun r hr j hj ↦ ?_, fun kk hkk j hj ↦ ?_⟩
  · rw [consts.2.2.2.2.2.2.2, hz _ (by unfold Zw aSt; omega) (by unfold aSt; omega),
      hF2 _ (by unfold aSt; omega) (by unfold aSt aR; omega), hS r hr j hj, RSl_eq hB hX hW hr]
  · rw [consts.2.2.2.2.2.2.2, show aSt + 2 * (743 * (152 + kk) + j) = stc kk j by unfold stc aR aSt; omega,
      hz _ (by unfold stc aR Zw at *; omega) (by unfold stc aR; omega), hF1 kk hkk j hj, Frow hB hL hX hW]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module BLDFinalSF =====
section

/-! # CN-BLD: `mat` with CN-MATSF's staging; `BuildOK` from `ScanOK` alone -/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep

/-- **The matrix builder**. -/ def matB : XIR := matOf MQ.sf

theorem matB_ok : MatOK matB := matOK_of MQ.sfOK

theorem matB_checked : Checked matB cMat17 zMat := checked_matOf MQ.sf_checked

/-- **`BuildOK` of the builder from the scan's specification**. -/
theorem buildOK_scan {scan : XIR} (hscan : ScanOK scan) : BuildOK bFmt (bldOf scan wr matB) :=
  buildOK_final hscan MQ.sfOK

theorem checked_scan {scan : XIR} (hs : Checked scan cScan zScan) :
    Checked (bldOf scan wr matB) (cScan + (cWr + cMat17 + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_final hs MQ.sf_checked

end Lvm6.Whir.PQ.BLD


end

-- ===== module ScanFin =====
section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset

/-! ## Cost and size -/

/-- The cost (= size) of `wc a k`. -/
def wcost : WE → ℕ
  | .ld a => wcost a + 2
  | .op _ a b => wcost a + wcost b + 3
  | _ => 1

/-- A cost bound of `comp e d`. -/
def ecost : EE → ℕ
  | .cst _ _ => 3
  | .cell A => wcost A + 6
  | .pt A => wcost A + 1878
  | .lv _ => 3
  | .add a b => ecost a + ecost b + 5
  | .mul a b => ecost a + ecost b + 71
  | .inv a => ecost a + 1110
  | .sum n e => 14 + n * (ecost e + 9)
  | .prod n e => 14 + n * (ecost e + 75)
  | .ite c a b => wcost c + max (ecost a) (ecost b) + 2
  | .letE a b => ecost a + ecost b + 5
  | .tau a => ecost a + 3758

/-- The size of `comp e d`. -/
def esize : EE → ℕ
  | .cst _ _ => 3
  | .cell A => wcost A + 6
  | .pt A => wcost A + 1878
  | .lv _ => 3
  | .add a b => esize a + esize b + 5
  | .mul a b => esize a + esize b + 71
  | .inv a => esize a + 1110
  | .sum _ e => esize e + 23
  | .prod _ e => esize e + 89
  | .ite c a b => wcost c + esize a + esize b + 2
  | .letE a b => esize a + esize b + 5
  | .tau a => esize a + 3758


theorem blkS (n : ℕ) : blkSteps (n + 1) = 2 * n + 1 := by rw [blkSteps, if_neg (Nat.succ_ne_zero n)]; omega
theorem blk1 : blkSteps 1 = 1 := rfl
theorem blk2 : blkSteps 2 = 3 := rfl
theorem blk3 : blkSteps 3 = 5 := rfl
theorem blk6 : blkSteps 6 = 11 := rfl
theorem blk35 : blkSteps 35 = 69 := rfl
theorem blk555 : blkSteps 555 = 1109 := rfl

theorem wc_cost (t : ℕ) : ∀ (a : WE) (k : ℕ), cost (wc a k) t = wcost a ∧ sizeIR (wc a k) = wcost a
  | .lit _, _ => ⟨rfl, rfl⟩
  | .col, _ => ⟨rfl, rfl⟩
  | .var _, _ => ⟨rfl, rfl⟩
  | .ld a, k => by
    obtain ⟨h1, h2⟩ := wc_cost t a k
    simp only [wc, cost, sizeIR, wcost]; omega
  | .op _ a b, k => by
    obtain ⟨h1, h2⟩ := wc_cost t a k; obtain ⟨h3, h4⟩ := wc_cost t b (k + 1)
    simp only [wc, cost, sizeIR, wcost, List.length, blkS]; omega

theorem basis_cost (r t : ℕ) : ∀ gs : List Shear,
    cost (basisCode r gs) t = 12 * gs.length + 1 ∧ sizeIR (basisCode r gs) = 12 * gs.length + 1
  | [] => ⟨rfl, rfl⟩
  | g :: gs => by
    obtain ⟨h1, h2⟩ := basis_cost r t gs
    simp only [basisCode, cost, sizeIR, shearCode, List.length, blkS]; omega

set_option maxRecDepth 10000 in
theorem gates_len : gates.length = 156 := rfl

theorem copy_cost (d b t : ℕ) : cost (copyPoint d b) t = 1875 ∧ sizeIR (copyPoint d b) = 1875 := by
  obtain ⟨h1, h2⟩ := basis_cost d t gates
  rw [gates_len] at h1 h2
  simp only [copyPoint, cost, sizeIR, List.length, blkS]; omega

theorem comp_cost (t : ℕ) : ∀ (e : EE) (d : ℕ), cost (comp e d) t ≤ ecost e ∧ sizeIR (comp e d) = esize e
  | .cst _ _, _ => ⟨le_rfl, rfl⟩
  | .cell A, _ => by
    obtain ⟨h1, h2⟩ := wc_cost t A 0
    simp only [comp, cost, sizeIR, ecost, esize, List.length, blkS]; omega
  | .pt A, d => by
    obtain ⟨h1, h2⟩ := wc_cost t A 0; obtain ⟨h3, h4⟩ := copy_cost (D d) (T 0) t
    simp only [comp, cost, sizeIR, ecost, esize, List.length, blkS]; omega
  | .lv _, _ => ⟨le_rfl, rfl⟩
  | .add a b, d => by
    obtain ⟨h1, h2⟩ := comp_cost t a d; obtain ⟨h3, h4⟩ := comp_cost t b (d + 1)
    simp only [comp, cost, sizeIR, ecost, esize, len_addE2C, blk2]; omega
  | .mul a b, d => by
    obtain ⟨h1, h2⟩ := comp_cost t a d; obtain ⟨h3, h4⟩ := comp_cost t b (d + 1)
    simp only [comp, cost, sizeIR, ecost, esize, len_mulE2C, blk35]; omega
  | .inv a, d => by
    obtain ⟨h1, h2⟩ := comp_cost t a d
    simp only [comp, cost, sizeIR, ecost, esize, len_invE2C, blk555]; omega
  | .sum n e, d => by
    obtain ⟨h1, h2⟩ := comp_cost t e (d + 1)
    simp only [comp, cost, sizeIR, ecost, esize, len_addE2C, List.length, blkS, blk2]
    refine ⟨?_, by omega⟩
    have h5 : (toWord n).toNat ≤ n := by simp only [toWord, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    have h6 := Nat.mul_le_mul h5 (show 2 * 0 + 1 + (cost (comp e (d + 1)) t + (2 * 1 + 1) + 1) + 1 + 3 ≤ ecost e + 9 by omega)
    omega
  | .prod n e, d => by
    obtain ⟨h1, h2⟩ := comp_cost t e (d + 1)
    simp only [comp, cost, sizeIR, ecost, esize, len_mulE2C, List.length, blkS, blk35]
    refine ⟨?_, by omega⟩
    have h5 : (toWord n).toNat ≤ n := by simp only [toWord, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    have h6 := Nat.mul_le_mul h5 (show 2 * 0 + 1 + (cost (comp e (d + 1)) t + (2 * 34 + 1) + 1) + 1 + 3 ≤ ecost e + 75 by omega)
    omega
  | .ite c a b, d => by
    obtain ⟨h1, h2⟩ := wc_cost t c 0; obtain ⟨h3, h4⟩ := comp_cost t a d; obtain ⟨h5, h6⟩ := comp_cost t b d
    simp only [comp, cost, sizeIR, ecost, esize]; omega
  | .letE a b, d => by
    obtain ⟨h1, h2⟩ := comp_cost t a d; obtain ⟨h3, h4⟩ := comp_cost t b (d + 1)
    simp only [comp, cost, sizeIR, ecost, esize, movD, List.length, blkS]; omega
  | .tau a, d => by
    obtain ⟨h1, h2⟩ := comp_cost t a d; obtain ⟨h3, h4⟩ := copy_cost (D d) (T 0) t
    obtain ⟨h5, h6⟩ := basis_cost (T 0) t gates.reverse
    rw [List.length_reverse, gates_len] at h5 h6
    simp only [comp, cost, sizeIR, ecost, esize, List.length, blkS, blk2]; omega

/-! ## No output, no `loopT` -/

theorem wc_static : ∀ (a : WE) (k : ℕ), Lvm6.FD.hasOutF (wc a k) = false ∧ NoLoopT (wc a k)
  | .lit _, _ => ⟨rfl, trivial⟩
  | .col, _ => ⟨rfl, trivial⟩
  | .var _, _ => ⟨rfl, trivial⟩
  | .ld a, k => by
    obtain ⟨h1, h2⟩ := wc_static a k
    exact ⟨by simp only [wc, Lvm6.FD.hasOutF, h1, Bool.false_or], h2, trivial⟩
  | .op _ a b, k => by
    obtain ⟨h1, h2⟩ := wc_static a k; obtain ⟨h3, h4⟩ := wc_static b (k + 1)
    exact ⟨by simp only [wc, Lvm6.FD.hasOutF, h1, h3, Bool.false_or], h2, h4, trivial⟩

theorem basis_static (r : ℕ) : ∀ gs : List Shear,
    Lvm6.FD.hasOutF (basisCode r gs) = false ∧ NoLoopT (basisCode r gs)
  | [] => ⟨rfl, trivial⟩
  | g :: gs => by
    obtain ⟨h1, h2⟩ := basis_static r gs
    exact ⟨by simp only [basisCode, Lvm6.FD.hasOutF, h1, Bool.false_or], trivial, h2⟩

theorem copy_static (d b : ℕ) : Lvm6.FD.hasOutF (copyPoint d b) = false ∧ NoLoopT (copyPoint d b) := by
  obtain ⟨h1, h2⟩ := basis_static d gates
  exact ⟨by simp only [copyPoint, Lvm6.FD.hasOutF, h1, Bool.false_or], trivial, h2⟩

theorem comp_static : ∀ (e : EE) (d : ℕ), Lvm6.FD.hasOutF (comp e d) = false ∧ NoLoopT (comp e d)
  | .cst _ _, _ => ⟨rfl, trivial⟩
  | .cell A, _ => by
    obtain ⟨h1, h2⟩ := wc_static A 0
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, Bool.false_or], h2, trivial, trivial, trivial⟩
  | .pt A, d => by
    obtain ⟨h1, h2⟩ := wc_static A 0; obtain ⟨h3, h4⟩ := copy_static (D d) (T 0)
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, h3, Bool.false_or], h2, h4, trivial⟩
  | .lv _, _ => ⟨rfl, trivial⟩
  | .add a b, d => by
    obtain ⟨h1, h2⟩ := comp_static a d; obtain ⟨h3, h4⟩ := comp_static b (d + 1)
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, h3, Bool.false_or], h2, h4, trivial⟩
  | .mul a b, d => by
    obtain ⟨h1, h2⟩ := comp_static a d; obtain ⟨h3, h4⟩ := comp_static b (d + 1)
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, h3, Bool.false_or], h2, h4, trivial⟩
  | .inv a, d => by
    obtain ⟨h1, h2⟩ := comp_static a d
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, Bool.false_or], h2, trivial⟩
  | .sum n e, d => by
    obtain ⟨h1, h2⟩ := comp_static e (d + 1)
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, Bool.false_or], trivial, trivial, h2, trivial⟩
  | .prod n e, d => by
    obtain ⟨h1, h2⟩ := comp_static e (d + 1)
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, Bool.false_or], trivial, trivial, h2, trivial⟩
  | .ite c a b, d => by
    obtain ⟨h1, h2⟩ := wc_static c 0; obtain ⟨h3, h4⟩ := comp_static a d; obtain ⟨h5, h6⟩ := comp_static b d
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, h3, h5, Bool.false_or], h2, h4, h6⟩
  | .letE a b, d => by
    obtain ⟨h1, h2⟩ := comp_static a d; obtain ⟨h3, h4⟩ := comp_static b (d + 1)
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, h3, Bool.false_or], h2, h4, trivial⟩
  | .tau a, d => by
    obtain ⟨h1, h2⟩ := comp_static a d; obtain ⟨h3, h4⟩ := copy_static (D d) (T 0)
    obtain ⟨h5, h6⟩ := basis_static (T 0) gates.reverse
    exact ⟨by simp only [comp, Lvm6.FD.hasOutF, h1, h3, h5, Bool.false_or], h2, trivial, h6, trivial, h4, trivial⟩

/-! ## Scoping, decided -/

/-- `WRf` as a `Bool`. -/
def WRfB (Vs : ℕ → Bool) : WE → Bool
  | .var j => Vs j
  | .ld a => WRfB Vs a
  | .op _ a b => WRfB Vs a && WRfB Vs b
  | _ => true

/-- `Rf` as a `Bool`. -/
def RfB : EE → ℕ → (ℕ → Bool) → (ℕ → Bool) → Bool
  | .cst _ _, _, _, _ => true
  | .cell A, _, _, Vs => WRfB Vs A
  | .pt A, _, _, Vs => WRfB Vs A
  | .lv j, _, L, _ => L j
  | .add a b, d, L, Vs => RfB a d L Vs && RfB b (d + 1) L Vs
  | .mul a b, d, L, Vs => RfB a d L Vs && RfB b (d + 1) L Vs
  | .inv a, d, L, Vs => RfB a d L Vs
  | .tau a, d, L, Vs => RfB a d L Vs
  | .sum _ e, d, L, Vs => RfB e (d + 1) L (fun j => Vs j || j == d)
  | .prod _ e, d, L, Vs => RfB e (d + 1) L (fun j => Vs j || j == d)
  | .ite c a b, d, L, Vs => WRfB Vs c && RfB a d L Vs && RfB b d L Vs
  | .letE a b, d, L, Vs => RfB a d L Vs && RfB b (d + 1) (fun j => L j || j == d) Vs

theorem wrfB_sound {Vs : ℕ → Bool} {Vs' : ℕ → Prop} (hV : ∀ j, Vs j = true → Vs' j) :
    ∀ a : WE, WRfB Vs a = true → WRf Vs' a
  | .lit _, _ => trivial
  | .col, _ => trivial
  | .var j, h => hV j h
  | .ld a, h => wrfB_sound hV a h
  | .op _ a b, h => by
    simp only [WRfB, Bool.and_eq_true] at h
    exact ⟨wrfB_sound hV a h.1, wrfB_sound hV b h.2⟩

theorem rfB_sound : ∀ (e : EE) (d : ℕ) (L Vs : ℕ → Bool) (L' Vs' : ℕ → Prop), RfB e d L Vs = true →
    (∀ j, L j = true → L' j) → (∀ j, Vs j = true → Vs' j) → Rf e d L' Vs'
  | .cst _ _, _, _, _, _, _, _, _, _ => trivial
  | .cell A, _, _, _, _, _, h, _, hV => wrfB_sound hV A h
  | .pt A, _, _, _, _, _, h, _, hV => wrfB_sound hV A h
  | .lv j, _, _, _, _, _, h, hL, _ => hL j h
  | .add a b, d, L, Vs, L', Vs', h, hL, hV => by
    simp only [RfB, Bool.and_eq_true] at h
    exact ⟨rfB_sound a d L Vs L' Vs' h.1 hL hV, rfB_sound b (d + 1) L Vs L' Vs' h.2 hL hV⟩
  | .mul a b, d, L, Vs, L', Vs', h, hL, hV => by
    simp only [RfB, Bool.and_eq_true] at h
    exact ⟨rfB_sound a d L Vs L' Vs' h.1 hL hV, rfB_sound b (d + 1) L Vs L' Vs' h.2 hL hV⟩
  | .inv a, d, L, Vs, L', Vs', h, hL, hV => rfB_sound a d L Vs L' Vs' h hL hV
  | .tau a, d, L, Vs, L', Vs', h, hL, hV => rfB_sound a d L Vs L' Vs' h hL hV
  | .sum _ e, d, L, Vs, L', Vs', h, hL, hV => rfB_sound e (d + 1) L _ L' _ h hL fun j hj => by
    simp only [Bool.or_eq_true, beq_iff_eq] at hj
    exact hj.imp (hV j) id
  | .prod _ e, d, L, Vs, L', Vs', h, hL, hV => rfB_sound e (d + 1) L _ L' _ h hL fun j hj => by
    simp only [Bool.or_eq_true, beq_iff_eq] at hj
    exact hj.imp (hV j) id
  | .ite c a b, d, L, Vs, L', Vs', h, hL, hV => by
    simp only [RfB, Bool.and_eq_true] at h
    exact ⟨wrfB_sound hV c h.1.1, rfB_sound a d L Vs L' Vs' h.1.2 hL hV, rfB_sound b d L Vs L' Vs' h.2 hL hV⟩
  | .letE a b, d, L, Vs, L', Vs', h, hL, hV => by
    simp only [RfB, Bool.and_eq_true] at h
    exact ⟨rfB_sound a d L Vs L' Vs' h.1 hL hV, rfB_sound b (d + 1) _ Vs _ Vs' h.2 (fun j hj => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hj
      exact hj.imp (hL j) id) hV⟩

/-! ## The facts about `eCol`, decided on the closed term -/

theorem eCol_facts : EE.dep eCol ≤ 37 ∧ EE.wd eCol ≤ 20 ∧ RfB eCol 1 (fun _ => false) (fun _ => false) = true ∧
    ecost eCol ≤ 19999988 ∧ esize eCol ≤ 59938 := by decide +kernel

end Lvm6.Whir.PQ.BLD.Scan.Dsl

end

-- ===== module ScanMain =====
section

/-!
# CN-SCAN: the program `scan`, `ScanOK scan` and `Checked scan cScan zScan`

The column body computes `qV M x + respV M x` (one compiled expression, `eCol`) into `D 1` and `0` into
`D 2`; in characteristic `2` they agree iff `respV M x = qV M x`, and `scan_col` (ScanGlue) gives both
obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)

/-- **The column's value part**: `eCol` into `D 1`, then `0` into `D 2`. -/
def colC : XIR := .seq (comp eCol 1) (.blk [.const (D 2) 0, .const (D 2 + 1) 0])

theorem colC_wf : WF colC :=
  ⟨comp_wf eCol 1 (by have := eCol_facts.1; omega) (by have := eCol_facts.2.1; omega),
    by simp [WF, Prim.dst, D]⟩

theorem colC_lok : LoK colC :=
  ⟨comp_lok eCol 1 (by have := eCol_facts.1; omega) (by have := eCol_facts.2.1; omega),
    by simp [LoK, Prim.dst, D, regs]⟩

theorem colC_out : Lvm6.FD.hasOutF colC = false := by
  simp only [colC, Lvm6.FD.hasOutF, (comp_static eCol 1).1, Bool.false_or]

theorem colC_partOK : PartOK colC ColW := by
  refine ⟨colC_wf, fun i hi h => ?_, fun I s hM _ => ⟨Lvm6.FD.sem_oF I colC s colC_out,
    fun i hi _ => hframeK I colC s colC_lok i hi⟩⟩
  rcases h with h | h
  · have := comp_writes eCol 1 (by have := eCol_facts.1; omega) (by have := eCol_facts.2.1; omega) i h
    simp only [InW, D, V, C, NR] at this; simp only [ColW]; omega
  · obtain ⟨p, hp, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [Prim.dst, D, ColW] <;> omega

/-- Two zero writes away from the pair at `r` keep it (generic in the cells). -/
theorem kfix_rdE2_two_ne (M : Mem) (a b r : ℕ) (h1 : a ≠ r) (h2 : a ≠ r + 1) (h3 : b ≠ r) (h4 : b ≠ r + 1) :
    rdE2 (runPrims [.const a 0, .const b 0] M) r = rdE2 M r := by
  rw [rdE2_mk, rdE2_mk]
  simp only [runPrims, List.foldl, Prim.run]
  rw [rd_set_ne h3, rd_set_ne h1, rd_set_ne h4, rd_set_ne h2]

/-- Zero writes to both words of the pair at `r` clear it (generic in the cell). -/
theorem kfix_rdE2_two_self (M : Mem) (r : ℕ) (h : r + 1 < M.size) :
    rdE2 (runPrims [.const r 0, .const (r + 1) 0] M) r = 0 := by
  rw [rdE2_mk]
  simp only [runPrims, List.foldl, Prim.run]
  rw [rd_set_ne (by omega), rd_set_self (by omega), rd_set_self (by simp only [size_set]; omega)]
  rfl

set_option maxRecDepth 100000 in
theorem colC_val : ColVal colC (D 1) (D 2) := by
  intro I s cs ss vv l2 x hI _ _ hX hx
  have hs := hI.1
  have hctx : Ctx 1 (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => 0) (toWord x) (rd s.M) s.M :=
    ⟨hI, fun _ h => h.elim, fun _ h => h.elim, hX, fun _ _ => rfl⟩
  obtain ⟨hok, hval⟩ := eCol_val s.M hx (fun _ => 0) (fun _ => 0)
  have h1 := comp_spec I eCol 1 _ _ _ _ _ _ s hctx
    (rfB_sound eCol 1 _ _ _ _ eCol_facts.2.2.1 (fun _ h => Bool.false_ne_true h) (fun _ h => Bool.false_ne_true h))
    hok (by have := eCol_facts.1; omega) (by have := eCol_facts.2.1; omega)
  have hI2 := inv_sem I (comp_wf eCol 1 (by have := eCol_facts.1; omega) (by have := eCol_facts.2.1; omega)) hI
  have hs2 := hI2.1
  have e0 : colC = .seq (comp eCol 1) (.blk [.const (D 2) 0, .const (D 2 + 1) 0]) := rfl
  rw [e0, sem_seq, sem_blk]
  have h1' := h1.trans hval
  generalize semXIR I (comp eCol 1) s = t at hs2 h1' ⊢
  have a1 : rdE2 (runPrims [.const (D 2) 0, .const (D 2 + 1) 0] t.M) (D 1) = rdE2 t.M (D 1) :=
    kfix_rdE2_two_ne _ _ _ _ (by simp only [D]; omega) (by simp only [D]; omega) (by simp only [D]; omega)
      (by simp only [D]; omega)
  have a2 : rdE2 (runPrims [.const (D 2) 0, .const (D 2 + 1) 0] t.M) (D 2) = 0 :=
    kfix_rdE2_two_self _ _ (by simp only [D, regs] at *; omega)
  simp only at a1 a2 ⊢
  rw [a1, a2, h1', add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_comm]

/-- A program followed by a two-write block costs at most `4` more (generic in the program). -/
theorem kfix_cost_seq_blk2 (p : XIR) (a b : Prim) (t c : ℕ) (h : cost p t ≤ c) :
    cost (.seq p (.blk [a, b])) t ≤ c + 4 := by
  simp only [cost, List.length, blkS]; omega

/-- A program followed by a two-write block is at most `4` larger (generic in the program). -/
theorem kfix_sizeIR_seq_blk2 (p : XIR) (a b : Prim) (c : ℕ) (h : sizeIR p = c) :
    sizeIR (.seq p (.blk [a, b])) ≤ c + 4 := by
  simp only [sizeIR, List.length, blkS]; omega

theorem colC_checked : Checked colC (ecost eCol + 4) (esize eCol + 4) := by
  obtain ⟨c1, c2⟩ := comp_cost 0 eCol 1
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).2 colC_wf, (Lvm6.Subfield32.Static.fixed_iff _).2
    ⟨(comp_static eCol 1).2, trivial⟩, colC_out, ?_, ?_⟩
  · exact kfix_cost_seq_blk2 _ _ _ _ _ c1
  · exact kfix_sizeIR_seq_blk2 _ _ _ _ c2

/-- **The scan program**: an empty prelude, then over `x < 2^22` the column body (`eCol`, the compare
of `D 1` with `D 2`, the record). -/
def scan : XIR := mkScan (.blk []) (colOf colC (D 1) (D 2))

/-- **CN-BLD item 2**: `ScanOK scan` and `Checked scan cScan zScan`. -/
theorem scan_ok : ScanOK scan ∧ Checked scan cScan zScan :=
  scan_col colC_partOK colC_val colC_checked (by have := eCol_facts.2.2.2.1; omega)
    (by have := eCol_facts.2.2.2.2; simp only [zScan]; omega) (by simp only [D, regs]; omega)
    (by simp only [D, regs]; omega) (by right; simp only [D, rQ]; omega) (by right; simp only [D, rQ]; omega)

end Lvm6.Whir.PQ.BLD.Scan.Dsl


end


namespace Lvm6.Whir.PQ.BLD
open Lvm.X Lvm6.Whir.PQ.Rep

def bld : XIR := bldOf Scan.Dsl.scan wr matB

theorem bld_sem : BuildOK bFmt bld := buildOK_scan Scan.Dsl.scan_ok.1

theorem bld_checked : Checked bld 86010000000002 176002 :=
  checked_scan Scan.Dsl.scan_ok.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem bldPrice : cost bld 0 = 55470067291769 ∧ sizeIR bld = 151509 := by
  decide +kernel

theorem terminalPrice :
    cost (.seq bld Lvm6.Whir.PQ.Int.x2PD) 0 = 55737324232741 ∧
    sizeIR (.seq bld Lvm6.Whir.PQ.Int.x2PD) = 203900 := by
  rw [cost, sizeIR, bldPrice.1, bldPrice.2, Lvm6.Whir.PQ.Int.x2Price.1, Lvm6.Whir.PQ.Int.x2Price.2]
  exact ⟨rfl, rfl⟩
end Lvm6.Whir.PQ.BLD
open Lvm6.Whir.PQ.BLD Lvm.X
end
