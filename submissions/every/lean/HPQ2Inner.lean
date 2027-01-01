/-
  EV-HPQ2 Submodule 2E: `HPQ2Inner` — complete inner-protocol soundness proof (`InnerSpec` &
  `InnerSpecU` for `V2 bFmt`) and full hypothesis-free 3-level WHIR ladder certificate
  (`finOK_V2_final`, `ladPQ2_17_ok_final`, `whirSpecPQ2`, `whirSpecUPQ2`, `openBackPQ2`) for
  `every` (`M = 22`) Level 2 `H-PQ2` (`m = 9`, `16` lanes = `Row64`, `13` sumcheck rounds
  `4 + 4 + 5`, `h` len `32`, `g_sc = 2`, `g_zeta = 6`, `V` `15 + 1`, `εW = 25·2^-133`).
-/
import HPQ2Rep

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.Inner17
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields
  Lvm6.Whir Lvm6.Whir.PQ Lvm6.Whir.PQ.TermP1 ProjQuotientTest Lvm6.Whir.PQ.P18
  LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram
open Lvm6.Whir.PQ.BLD (bFmt)
open scoped ENNReal

/-! ## Part I. 13-variable (`4` lane + `9` coeff) sumcheck folding & round escape -/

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

theorem ftab_append_list (rs1 rs2 : List E2) : ∀ t, ftab (rs1 ++ rs2) t = ftab rs2 (ftab rs1 t) := by
  induction rs1 with
  | nil => intro t; rfl
  | cons r rs1 ih => intro t; exact ih _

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
  ∑ b ∈ range (2 ^ (13 - rs.length)), ftab rs f b * ftab rs w b

noncomputable def qpoly (rs : List E2) (f w : ℕ → E2) : E2[X] :=
  ∑ b ∈ range (2 ^ (12 - rs.length)),
    (C (ftab rs f (2 * b)) + C (ftab rs f (2 * b) + ftab rs f (2 * b + 1)) * X) *
      (C (ftab rs w (2 * b)) + C (ftab rs w (2 * b) + ftab rs w (2 * b + 1)) * X)

theorem qpoly_eval (rs : List E2) (f w : ℕ → E2) (r : E2) (hl : rs.length < 13) :
    (qpoly rs f w).eval r = tsum (rs ++ [r]) f w := by
  rw [tsum, qpoly, eval_finsetSum, List.length_append, List.length_singleton,
    show 13 - (rs.length + 1) = 12 - rs.length by omega]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [ftab_append, ftab_append, fold1, fold1]
  simp only [eval_mul, eval_add, eval_C, eval_X]
  ring

theorem qpoly_sum (rs : List E2) (f w : ℕ → E2) (hl : rs.length < 13) :
    (qpoly rs f w).eval 0 + (qpoly rs f w).eval 1 = tsum rs f w := by
  rw [tsum, show 13 - rs.length = 12 - rs.length + 1 by omega, pow_succ, mul_comm,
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

theorem card_round_bad (σ c0 c2 : E2) (q : E2[X]) (hq : q.natDegree ≤ 2)
    (hσ : σ ≠ q.eval 0 + q.eval 1) :
    (univ.filter fun r : E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2 = q.eval r).card ≤ 2 := by
  let p : E2[X] := C c0 + C (σ + c2) * X + C c2 * X ^ 2
  have hp_eval : ∀ r : E2, p.eval r = c0 + r * (σ + c2) + r ^ 2 * c2 := fun r ↦ by
    simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
  have hp_sum : p.eval 0 + p.eval 1 = σ := by
    rw [hp_eval, hp_eval]
    have h1 : (0 : E2) ^ 2 = 0 := by ring
    have h2 : (1 : E2) ^ 2 = 1 := by ring
    rw [h1, h2]
    calc c0 + 0 * (σ + c2) + 0 * c2 + (c0 + 1 * (σ + c2) + 1 * c2)
        = (c0 + c0) + (c2 + c2) + σ := by ring
      _ = σ := by rw [add_self_E2, add_self_E2, zero_add, zero_add]
  have hne : p - q ≠ 0 := by
    intro h0
    have he : p = q := sub_eq_zero.1 h0
    apply hσ
    rw [← he, hp_sum]
  have hp_deg : p.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hdeg : (p - q).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le hp_deg hq)
  calc (univ.filter fun r : E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2 = q.eval r).card
      ≤ (p - q).roots.toFinset.card := by
        refine card_le_card fun r hr ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hr
        exact Multiset.mem_toFinset.2 ((mem_roots hne).2 (by rw [Polynomial.IsRoot, eval_sub, hp_eval, hr, sub_self]))
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ 2 := hdeg

/-! ## Part II. `SK 5`, `XK c` (`c < 32`), `XE`, `ZE`, `hP`, `Psi`, `kap`, `low_mapQ` -/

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
theorem natDegree_SK (k : ℕ) : (SK k).natDegree = 2 ^ k := by
  rw [SK, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]; simp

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
  intro h; have := natDegree_PK hk; rw [h, natDegree_zero] at this; exact (Nat.two_pow_pos k).ne this

/-- `XK c` for `c < 32` (`5` hi bits for `m = 9`). -/
noncomputable def XK (c : ℕ) : K[X] := ∏ k ∈ range 5, if c.testBit k then PK k else 1

theorem testBit_16mul_lo (c : ℕ) {j : ℕ} (hj : j < 4) : (16 * c).testBit j = false := by
  rw [testBit_16mul, if_pos hj]
theorem testBit_16mul_hi (c j : ℕ) : (16 * c).testBit (4 + j) = c.testBit j := by
  rw [testBit_16mul, if_neg (by omega), show 4 + j - 4 = j by omega]
theorem testBit_lt16 {c : ℕ} (hc : c < 16) {j : ℕ} (hj : 4 ≤ j) : c.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))
theorem testBit_lt32 {c : ℕ} (hc : c < 32) {j : ℕ} (hj : 5 ≤ j) : c.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))

theorem XK_comp {c : ℕ} (hc : c < 32) : (XK c).comp (vanishing 4) = novel (16 * c) := by
  rw [XK, Polynomial.prod_comp, novel, show 64 = 4 + 60 from rfl, prod_range_add]
  have h1 : ∏ x ∈ range 4, (if (16 * c).testBit x then normVanishing x else 1) = 1 :=
    prod_eq_one fun i hi ↦ by rw [testBit_16mul_lo c (mem_range.1 hi)]; rfl
  rw [h1, one_mul, show 60 = 5 + 55 from rfl, prod_range_add]
  have h2 : ∏ x ∈ range 55, (if (16 * c).testBit (4 + (5 + x)) then normVanishing (4 + (5 + x)) else 1) = 1 :=
    prod_eq_one fun i _ ↦ by rw [testBit_16mul_hi, testBit_lt32 hc (by omega)]; rfl
  rw [h2, mul_one]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [testBit_16mul_hi]
  split_ifs
  · exact PK_comp k
  · simp

theorem novel_16add (c u : ℕ) (hu : u < 16) : novel (16 * c + u) = novel u * novel (16 * c) := by
  rw [novel, novel, novel, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j < 4
  · rw [testBit_16mul_add c u j hu, testBit_16mul, if_pos hj, if_pos hj]; simp
  · rw [testBit_16mul_add c u j hu, testBit_16mul, if_neg hj, if_neg hj, testBit_lt16 hu (by omega)]; simp

theorem XK_ne_zero (c : ℕ) : XK c ≠ 0 :=
  prod_ne_zero_iff.2 fun k hk ↦ by split_ifs; exact PK_ne_zero (by simp at hk; omega); exact one_ne_zero

theorem natDegree_XK {c : ℕ} (hc : c < 32) : (XK c).natDegree = c := by
  rw [XK, natDegree_prod _ _ fun k hk ↦ by split_ifs; exact PK_ne_zero (by simp at hk; omega); exact one_ne_zero]
  have e : ∀ k ∈ range 5, (if c.testBit k then PK k else 1).natDegree =
      if c.testBit k then 2 ^ k else 0 := fun k hk ↦ by
    split_ifs
    · exact natDegree_PK (by simp at hk; omega)
    · simp
  rw [sum_congr rfl e]
  exact TermP1.sum_testBit 5 c hc

noncomputable def XE (c : ℕ) : E2[X] := (XK c).map (algebraMap K E2)
noncomputable def ZE : E2[X] := (SK 5).map (algebraMap K E2)

theorem XE_comp {c : ℕ} (hc : c < 32) :
    (XE c).comp (Lvm6.Subfield32.Deployed.vanF 4) = (Lvm6.Subfield32.Deployed.novelF (16 * c) : E2[X]) := by
  rw [XE, Lvm6.Subfield32.Deployed.vanF, ← Polynomial.map_comp, XK_comp hc, Lvm6.Subfield32.Deployed.novelF]

theorem ZE_comp : ZE.comp (Lvm6.Subfield32.Deployed.vanF 4) = (Lvm6.Subfield32.Deployed.vanF 9 : E2[X]) := by
  rw [ZE, Lvm6.Subfield32.Deployed.vanF, Lvm6.Subfield32.Deployed.vanF, ← Polynomial.map_comp, SK_comp]

theorem natDegree_XE {c : ℕ} (hc : c < 32) : (XE c).natDegree = c := by
  rw [XE, natDegree_map_eq_of_injective (algebraMap K E2).injective, natDegree_XK hc]

theorem natDegree_ZE : ZE.natDegree = 32 := by rw [ZE, natDegree_map, natDegree_SK]; norm_num
theorem XE_ne_zero (c : ℕ) : XE c ≠ 0 := by
  rw [XE]; exact (Polynomial.map_ne_zero_iff (algebraMap K E2).injective).2 (XK_ne_zero c)
theorem ZE_ne_zero : ZE ≠ 0 := by
  intro h; have := natDegree_ZE; rw [h, natDegree_zero] at this; norm_num at this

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

theorem Pk_eq {k : ℕ} (hk : k < 5) (ζ : E2) : Pk k ζ = ((PK k).map (algebraMap K E2)).eval (cE * ζ) := by
  have ha : algebraMap K E2 c4 ≠ 0 := (_root_.map_ne_zero _).2 c4_ne_zero
  have hnum : ∏ v ∈ range (2 ^ k), (ζ + algebraMap K E2 (spanPt k v)) =
      (algebraMap K E2 c4⁻¹) ^ (2 ^ k) * ∏ v ∈ range (2 ^ k),
        (cE * ζ + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))) := by
    rw [← card_range (2 ^ k), ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv), map_mul, cE_eq, map_inv₀]
    field_simp
  have hden : ∏ v ∈ range (2 ^ k), (gam' k + spanPt k v) = c4⁻¹ ^ (2 ^ k) * PKc k := by
    rw [← SK_eval_beta, SK, eval_prod, ← card_range (2 ^ k), ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv), gam', normVanishingAt]
    simp only [eval_add, eval_X, eval_C]; rw [c4]; ring
  rw [PK_map_eval, Pk, hnum, hden, map_mul, map_pow]
  have hP : algebraMap K E2 (PKc k) ≠ 0 := (_root_.map_ne_zero _).2 (PKc_ne_zero (by omega))
  have hb : algebraMap K E2 c4⁻¹ ≠ 0 := (_root_.map_ne_zero _).2 (inv_ne_zero c4_ne_zero)
  field_simp

theorem XE_eval {c : ℕ} (ζ : E2) : (XE c).eval (cE * ζ) = CNPD.Xp c ζ := by
  rw [XE, XK, Polynomial.map_prod, eval_prod, CNPD.Xp]
  refine prod_congr rfl fun k hk ↦ ?_
  split_ifs
  · rw [Pk_eq (mem_range.1 hk)]
  · simp

/-- `hP hv = Σ_{c < 32} h_c · XE c` (`deg ≤ 31`). -/
noncomputable def hP (hv : List E2) : E2[X] := ∑ c ∈ range 32, C (hv.getD c 0) * XE c

theorem hP_eval (hv : List E2) (ζ : E2) : (hP hv).eval (cE * ζ) = CNPD.hAt hv ζ := by
  rw [hP, eval_finsetSum, CNPD.hAt]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [eval_mul, eval_C, XE_eval]

theorem natDegree_hP (hv : List E2) : (hP hv).natDegree ≤ 31 :=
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
    Lvm6.Subfield32.Deployed.vanF, map_inv₀ (algebraMap B32 E2), map_inv₀ (algebraMap K E2),
    show algebraMap B32 E2 (cB i) = ((cB i : B32) : E2) from rfl, cB_coe (by omega)]

theorem map_novelB {u : ℕ} (hu : u < 16) :
    (novelB u).map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.novelF u : E2[X]) := by
  rw [novelB, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Whir.novel, Polynomial.map_prod, Polynomial.map_prod,
    show 64 = 4 + 60 from rfl, prod_range_add]
  have h1 : ∏ x ∈ range 60, ((if u.testBit (4 + x) then normVanishing (4 + x) else 1).map
      (algebraMap K E2)) = 1 :=
    prod_eq_one fun i _ ↦ by rw [testBit_lt16 hu (by omega)]; simp
  rw [h1, mul_one]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs
  · exact map_WhB (by simp at hi; omega)
  · simp

theorem splitD_b_val (u : Fin 16) : ((splitD.b u : degreeLT B32 16) : B32[X]) = novelB u := by
  simp [splitD, basisNovel, Module.Basis.mk_apply]

theorem map_asm (Q : B32[X]) :
    Q.map (algebraMap B32 E2) = ∑ u : Fin 16, (Lvm6.Subfield32.Deployed.novelF u : E2[X]) *
      ((splitD.cmp Q u).map (algebraMap B32 E2)).comp (Lvm6.Subfield32.Deployed.vanF 4) := by
  conv_lhs => rw [← splitD.asm_cmp Q]
  simp only [PolyMultLevels.Split.asm, Polynomial.map_sum, Polynomial.map_mul, ← comp_eq_aeval,
    Polynomial.map_comp, show splitD.sg = W4B from rfl, map_W4B]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [splitD_b_val u, map_novelB u.isLt]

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


theorem XE_mem (c : Fin 32) : XE c ∈ degreeLT E2 32 := by
  rw [mem_degreeLT, degree_eq_natDegree (XE_ne_zero c), natDegree_XE c.isLt]; exact_mod_cast c.isLt

theorem linIndep_XE : LinearIndependent E2 fun c : Fin 32 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 32) :=
  LinearIndependent.of_comp (degreeLT E2 32).subtype
    (CNPD.linIndep_of_natDegree (fun c : Fin 32 ↦ XE c) (fun c ↦ XE_ne_zero c) (fun c ↦ natDegree_XE c.isLt))

theorem finrank_degreeLT32E : Module.finrank E2 (degreeLT E2 32) = 32 := by
  rw [(degreeLTEquiv E2 32).finrank_eq, Module.finrank_fin_fun]

theorem span_XE_eq : Submodule.span E2
    (Set.range fun c : Fin 32 ↦ (⟨XE c, XE_mem c⟩ : degreeLT E2 32)) = ⊤ :=
  LinearIndependent.span_eq_top_of_card_eq_finrank (K := E2) (V := degreeLT E2 32) linIndep_XE
    (by rw [Fintype.card_fin, finrank_degreeLT32E])

noncomputable def basisXE : Module.Basis (Fin 32) E2 (degreeLT E2 32) :=
  Module.Basis.mk linIndep_XE span_XE_eq.ge

theorem basisXE_apply (c : Fin 32) : (basisXE c : E2[X]) = XE c := by
  rw [basisXE, Module.Basis.mk_apply]

theorem ZE_monic : ZE.Monic := (SK_monic 5).map _
theorem degree_ZE : ZE.degree = 32 := by rw [degree_eq_natDegree ZE_ne_zero, natDegree_ZE]; rfl

theorem rem_mem (p : E2[X]) : p %ₘ ZE ∈ degreeLT E2 32 := by
  rw [mem_degreeLT]; have := degree_modByMonic_lt p ZE_monic; rwa [degree_ZE] at this

noncomputable def rem32 : E2[X] →ₗ[E2] degreeLT E2 32 :=
  (modByMonicHom ZE).codRestrict (degreeLT E2 32) rem_mem

noncomputable def kap (c : Fin 32) : E2[X] →ₗ[E2] E2 := basisXE.coord c ∘ₗ rem32

theorem rem_eq (p : E2[X]) : p %ₘ ZE = ∑ c : Fin 32, C (kap c p) * XE c := by
  have := congrArg Subtype.val (basisXE.sum_repr (rem32 p))
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, basisXE_apply, smul_eq_C_mul] at this
  exact this.symm

theorem kap_sum (a : Fin 32 → E2) (c : Fin 32) : kap c (∑ c' : Fin 32, C (a c') * XE c') = a c := by
  have hm : ∑ c' : Fin 32, C (a c') * XE c' ∈ degreeLT E2 32 :=
    Submodule.sum_mem _ fun c' _ ↦ by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (XE_mem c')
  have h : rem32 (∑ c' : Fin 32, C (a c') * XE c') = ∑ c', a c' • basisXE c' := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, basisXE_apply, smul_eq_C_mul]
    show _ %ₘ ZE = _
    rw [(modByMonic_eq_self_iff ZE_monic).2 (by rw [degree_ZE]; exact mem_degreeLT.1 hm)]
  simp only [kap, LinearMap.comp_apply, h, Module.Basis.coord_apply, Module.Basis.repr_sum_self]

theorem kap_hP (hv : List E2) (c : Fin 32) : kap c (hP hv) = hv.getD c 0 := by
  have hh : hP hv = ∑ c' : Fin 32, C (hv.getD c' 0) * XE c' := by
    rw [hP, Fin.sum_univ_eq_sum_range (fun i ↦ C (hv.getD i 0) * XE i) 32]
  rw [hh, kap_sum]

theorem comp_vanF4 (g : E2[X]) : g.comp (Lvm6.Subfield32.Deployed.vanF 4) =
    ∑ c : Fin 32, C (kap c g) * (Lvm6.Subfield32.Deployed.novelF (16 * c) : E2[X]) +
      Lvm6.Subfield32.Deployed.vanF 9 * (g /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4) := by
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

def bv9 (n : ℕ) : Fin 9 → Bool := fun i ↦ n.testBit i
theorem bitsToNat_bv9 {n : ℕ} (hn : n < 512) : bitsToNat (bv9 n) = n := bitsToNat_testBit (κ := 9) hn
theorem bv9_inj {n m : ℕ} (hn : n < 512) (hm : m < 512) (h : bv9 n = bv9 m) : n = m := by
  rw [← bitsToNat_bv9 hn, ← bitsToNat_bv9 hm, h]

theorem lowMsgF_novelF {n : ℕ} (hn : n < 512) :
    Lvm6.Subfield32.Deployed.lowMsgF 9 (Lvm6.Subfield32.Deployed.novelF n : E2[X]) = Pi.single (bv9 n) 1 := by
  have := Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add (F := E2) (κ := 9) (by norm_num)
    (Pi.single (bv9 n) 1) 0
  rwa [mul_zero, add_zero, Lvm6.Subfield32.Deployed.msgPolyF_single, bitsToNat_bv9 hn] at this

theorem low_mapQ (Q : B32[X]) (u : Fin 16) (c : Fin 32) :
    Lvm6.Subfield32.Deployed.lowMsgF 9 (Q.map (algebraMap B32 E2)) (bv9 (16 * c + u)) =
      kap c ((splitD.cmp Q u).map (algebraMap B32 E2)) := by
  rw [map_asm, Finset.sum_congr rfl (fun u' _ ↦ by rw [comp_vanF4])]
  simp only [mul_add, mul_sum, sum_add_distrib, map_add, map_sum]
  have h2 : ∀ u' : Fin 16, Lvm6.Subfield32.Deployed.lowMsgF 9
      ((Lvm6.Subfield32.Deployed.novelF u' : E2[X]) * (Lvm6.Subfield32.Deployed.vanF 9 *
        (((splitD.cmp Q u').map (algebraMap B32 E2)) /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4))) = 0 :=
    fun u' ↦ by rw [mul_left_comm]; exact Lvm6.Subfield32.Deployed.lowMsgF_vanF_mul (by norm_num) _
  simp only [h2, sum_const_zero, add_zero]
  have h1 : ∀ (u' : Fin 16) (c' : Fin 32), Lvm6.Subfield32.Deployed.lowMsgF 9
      ((Lvm6.Subfield32.Deployed.novelF u' : E2[X]) * (C (kap c' ((splitD.cmp Q u').map (algebraMap B32 E2))) *
        Lvm6.Subfield32.Deployed.novelF (16 * c'))) =
      kap c' ((splitD.cmp Q u').map (algebraMap B32 E2)) • Pi.single (bv9 (16 * c' + u')) 1 := fun u' c' ↦ by
    rw [mul_left_comm, novelF_mul16 _ _ u'.isLt, ← smul_eq_C_mul, map_smul, lowMsgF_novelF (by omega)]
  simp only [h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single c]
  · rw [if_pos rfl, mul_one]
  · intro c' _ hc'
    rw [if_neg, mul_zero]
    intro h; exact hc' (Fin.ext (by have := bv9_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ c) h
  · intro u' _ hu'
    refine sum_eq_zero fun c' _ ↦ ?_
    rw [if_neg, mul_zero]
    intro h; exact hu' (Fin.ext (by have := bv9_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ u) h

/-! ## Part III. 13-variable table bridge (`WtEB32.den` = `tsum []`) & `core_psi_13` -/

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

def laneOf (b : ℕ) : Fin (0 + 4) → Bool := fun i ↦ (b % 16).testBit i

theorem laneN_eq_bitsToNat (u : Fin 4 → Bool) : laneN u = LeanVM.Protocol.Whir.bitsToNat u := by
  revert u; decide

theorem laneOf_laneN (u : Fin 4 → Bool) (c : ℕ) : laneOf (16 * c + laneN u) = u := by
  have hu : laneN u < 16 := laneN_lt u
  funext i
  rw [laneOf, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hu, laneN_eq_bitsToNat]
  exact LeanVM.Protocol.Whir.testBit_bitsToNat u i

theorem laneN_laneOf {l : ℕ} (hl : l < 16) : laneN (laneOf l) = l := by
  rw [laneN_eq_bitsToNat]
  unfold laneOf
  simp only [Nat.mod_eq_of_lt hl]
  exact LeanVM.Protocol.Whir.bitsToNat_testBit (κ := 4) hl

noncomputable def tabU (U : Tup E2 (0 + 4)) (b : ℕ) : E2 :=
  Lvm6.Subfield32.Deployed.lowMsgF 9 (U (laneOf b)) (bv9 (b / 16))

def wtE (Φ : List E2 → E2) (b : ℕ) : E2 := Φ (bitsE b)

theorem bitsE_append (u : Fin (0 + 4) → Bool) (c : Fin 9 → Bool) :
    bitsE (16 * bitsToNat c + laneN u) = Lvm6.Whir.bl u ++ Lvm6.Whir.bl c := by
  have hu : laneN u < 2 ^ 4 := laneN_lt u
  apply List.ext_getElem
  · simp [bitsE, Lvm6.Whir.bl]
  intro j h1 h2
  have hj : j < 13 := by simpa [bitsE] using h1
  simp only [bitsE, List.getElem_map, List.getElem_range]
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_two_pow_mul_add _ hu]
  by_cases h : j < 4
  · rw [List.getElem_append_left (by simp [Lvm6.Whir.bl]; omega), if_pos h]
    simp only [Lvm6.Whir.bl, List.getElem_ofFn, laneN_eq_bitsToNat]
    rw [LeanVM.Protocol.Whir.testBit_bitsToNat u ⟨j, h⟩]
  · rw [List.getElem_append_right (by simp [Lvm6.Whir.bl]; omega), if_neg h]
    simp only [Lvm6.Whir.bl, List.getElem_ofFn, List.length_ofFn]
    rw [testBit_bitsToNat c ⟨j - 4, by omega⟩]

theorem denEB32_tab (Φ : List E2 → E2) (U : Tup E2 (0 + 4)) :
    Lvm6.Subfield32.Deployed.denEB32 (m := 0 + 4) 9 Φ U =
      ∑ b ∈ range (2 ^ 13), tabU U b * wtE Φ b := by
  rw [show 2 ^ 13 = 512 * 16 by norm_num, sum_range_mul' _ 16 512,
    Lvm6.Subfield32.Deployed.denEB32, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_comm]
  refine Finset.sum_nbij' bitsToNat bv9 (fun c _ ↦ mem_range.2 (bitsToNat_lt c))
    (fun _ _ ↦ mem_univ _) (fun c _ ↦ by funext i; exact testBit_bitsToNat c i)
    (fun b hb ↦ bitsToNat_bv9 (mem_range.1 hb)) fun c _ ↦ ?_
  have h16 : ∑ a ∈ range 16, tabU U (16 * bitsToNat c + a) * wtE Φ (16 * bitsToNat c + a) =
      ∑ u : Fin (0 + 4) → Bool, tabU U (16 * bitsToNat c + laneN u) * wtE Φ (16 * bitsToNat c + laneN u) := by
    refine (Finset.sum_nbij' laneN (fun a ↦ laneOf a)
      (fun u _ ↦ mem_range.2 (laneN_lt u)) (fun _ _ ↦ mem_univ _)
      (fun u _ ↦ by simpa using laneOf_laneN u 0)
      (fun a ha ↦ laneN_laneOf (mem_range.1 ha)) fun u _ ↦ rfl).symm
  rw [h16]
  refine sum_congr rfl fun u _ ↦ ?_
  have hu := laneN_lt u
  rw [tabU, wtE, laneOf_laneN, bitsE_append, show (16 * bitsToNat c + laneN u) / 16 = bitsToNat c by omega,
    show bv9 (bitsToNat c) = c by funext i; exact testBit_bitsToNat c i, mul_comm]

noncomputable def yv (rs : List E2) (j : Row64 × Fin 16) : E2 :=
  eqAt (rs.take 4) (laneN j.1.1) * bFmt j.1.2 * eqAt ((rs.drop 4).take 4) j.2

theorem eqAt_split_8 (rs : List E2) (hl : 8 ≤ rs.length) {l u : ℕ} (hl' : l < 16) (_hu : u < 16) :
    eqAt (rs.take 8) (16 * u + l) = eqAt (rs.take 4) l * eqAt ((rs.drop 4).take 4) u := by
  have h4 : (rs.take 4).length = 4 := by rw [List.length_take]; omega
  have hsplit : rs.take 8 = rs.take 4 ++ (rs.drop 4).take 4 := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < 4
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp [min_eq_left (show 4 ≤ rs.length by omega), show 4 + (i - 4) = i by omega]
  rw [hsplit, show (16 : ℕ) = 2 ^ (rs.take 4).length by rw [h4]; norm_num,
    eqAt_append _ _ _ (by rw [h4]; omega)]

theorem lowMsgF_liftT (Q : Row64 → B32[X]) (ℓ : Fin (0 + 4) → Bool) (c : Fin 9 → Bool) :
    Lvm6.Subfield32.Deployed.lowMsgF 9 (liftT bFmt Q ℓ) c =
      ∑ t : Fin 4, bFmt t * Lvm6.Subfield32.Deployed.lowMsgF 9 ((Q (ℓ, t)).map (algebraMap B32 E2)) c := by
  simp only [liftT, map_sum, ← smul_eq_C_mul, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem ftab_tabU_8 (Q : Row64 → B32[X]) (rs : List E2) (hl : 8 ≤ rs.length) (c : ℕ) :
    ftab (rs.take 8) (tabU (liftT bFmt Q)) c =
      ∑ j : Row64 × Fin 16, yv rs j *
        Lvm6.Subfield32.Deployed.lowMsgF 9 ((Q j.1).map (algebraMap B32 E2)) (bv9 (16 * c + j.2)) := by
  have hlen : (rs.take 8).length = 8 := by rw [List.length_take]; omega
  rw [ftab_eq, hlen, show 2 ^ 8 = 16 * 16 by norm_num, sum_range_mul' _ 16 16,
    Fintype.sum_prod_type, Finset.sum_comm (s := univ) (t := univ), ← Fin.sum_univ_eq_sum_range _ 16]
  refine sum_congr rfl fun u _ ↦ ?_
  have h16 : ∑ l ∈ range 16, eqAt (rs.take 8) (16 * (u : ℕ) + l) *
        tabU (liftT bFmt Q) (16 * (u : ℕ) + l + 16 * 16 * c) =
      ∑ ℓ : Fin (0 + 4) → Bool, eqAt (rs.take 8) (16 * (u : ℕ) + laneN ℓ) *
        tabU (liftT bFmt Q) (16 * (u : ℕ) + laneN ℓ + 16 * 16 * c) :=
    (Finset.sum_nbij' laneN (fun a ↦ laneOf a)
      (fun ℓ _ ↦ mem_range.2 (laneN_lt ℓ)) (fun _ _ ↦ mem_univ _)
      (fun ℓ _ ↦ by simpa using laneOf_laneN ℓ 0)
      (fun a ha ↦ laneN_laneOf (mem_range.1 ha)) fun _ _ ↦ rfl).symm
  rw [h16, Fintype.sum_prod_type]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  have hℓ := laneN_lt ℓ
  rw [eqAt_split_8 rs hl hℓ u.isLt,
    show 16 * (u : ℕ) + laneN ℓ + 16 * 16 * c = 16 * (16 * c + u) + laneN ℓ by ring,
    tabU, laneOf_laneN, show (16 * (16 * c + (u : ℕ)) + laneN ℓ) / 16 = 16 * c + u by omega,
    lowMsgF_liftT, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [yv]; ring

theorem core_psi_8 (φ : Vec B32 Row64) (hD : φ.1.Monic) (hv : List E2)
    (rs : List E2) (hl : 8 ≤ rs.length)
    (hΨ : Psi splitD hD (hP hv) (fun j ↦ C (yv rs j)) = 0)
    {c : ℕ} (hc : c < 32) :
    ftab (rs.take 8) (tabU (liftT bFmt fun i ↦ φ.2 i /ₘ φ.1)) c = hv.getD c 0 := by
  rw [ftab_tabU_8 _ rs hl c]
  have hh := psi_zero splitD hD (hP hv) (yv rs) hΨ
  have key := kap_hP hv ⟨c, hc⟩
  rw [hh, map_sum] at key
  refine (key.symm.trans ?_).symm
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, ← low_mapQ (φ.2 j.1 /ₘ φ.1) j.2 ⟨c, hc⟩]

theorem ftab_13_eq (rs : List E2) (hl : rs.length = 13) (t : ℕ → E2) :
    ftab rs t 0 = ∑ c ∈ range 32, eqAt (rs.drop 8) c * ftab (rs.take 8) t c := by
  conv_lhs => rw [← List.take_append_drop 8 rs]
  rw [ftab_append_list, ftab_eq, show (rs.drop 8).length = 5 by rw [List.length_drop]; omega]
  simp

theorem tsum_13 (rs : List E2) (hl : rs.length = 13) (f w : ℕ → E2) :
    tsum rs f w = ftab rs f 0 * ftab rs w 0 := by
  rw [tsum, hl]; simp

theorem ftab_wtE_13 (Φ : List E2 → E2) (rs : List E2) (hl : rs.length = 13) :
    ftab rs (wtE Φ) 0 = wTil Φ rs := by
  rw [ftab_eq, hl, wTil]
  simp [wtE]

/-! ## Part IV. `not_ClFD` and `InnerSpec` / `InnerSpecU` for `V2 bFmt` -/

noncomputable def phi17 (o : OutD) (p : B32[X]) : E2 :=
  ∑ u : Fin 16, CNPD.y2 o u * aeval (zeta' o) (splitD.cmp p u)

theorem polyOf_spec {z t : E2} (hz : z.im ≠ 0) : aeval z (polyOf z t) = t := by
  have h := mem_range_aeval (e := t) hz
  unfold polyOf; rw [dif_pos h]; exact h.choose_spec

theorem eqAt_15 (rs : List E2) (hl : rs.length = 13) : eqAt ((rs.drop 4).take 4) 15 = r58 rs := by
  have h4 : ((rs.drop 4).take 4).length = 4 := by rw [List.length_take, List.length_drop]; omega
  have hb : ∀ i ∈ range 4, Nat.testBit 15 i = true := by decide
  rw [eqAt, h4, prod_congr rfl (fun i hi ↦ by rw [if_pos (hb i hi)])]
  simp only [prod_range_succ, prod_range_zero, one_mul, r58]
  have hget : ∀ k < 4, ((rs.drop 4).take 4).getD k 0 = rs.getD (4 + k) 0 := fun k hk ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hk, List.getElem?_drop]
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

theorem sum_V' (rs h V : List E2) (ζ : E2) (hl : rs.length = 13) (hV : V.length = 15) (hr : r58 rs ≠ 0) :
    ∑ u : Fin 16, eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0 = hAt h ζ := by
  rw [Fin.sum_univ_eq_sum_range (fun u ↦ eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0) 16,
    sum_range_succ, eqAt_15 rs hl, List.getD_append_right _ _ _ _ (by omega), hV]
  have e : ∀ u ∈ range 15, eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0 =
      eqAt ((rs.drop 4).take 4) u * V.getD u 0 := fun u hu ↦ by
    rw [List.getD_append _ _ _ _ (by rw [hV]; exact mem_range.1 hu)]
  rw [sum_congr rfl e, Nat.sub_self, v15]
  simp only [List.getD_cons_zero]
  rw [mul_div_cancel₀ _ hr, ← add_assoc, add_right_comm, add_self_E2, zero_add]

theorem not_ClFD (φ : Vec B32 Row64) (hD : φ.1.Monic)
    (rs h V : List E2) (ζ : E2) (hl : rs.length = 13) (hV : V.length = 15) (hr : r58 rs ≠ 0) (hζ : ζ.im ≠ 0)
    (hΨ : (Psi splitD hD (hP h) (fun j ↦ C (yv rs j))).eval (cE * ζ) ≠ 0) :
    ¬ ClFD bFmt ⟨rs, h, ζ, V ++ [v15 rs h V ζ]⟩ (liftV bFmt φ).1 (liftV bFmt φ).2 := by
  rintro ⟨χ, hχ, hd⟩
  have hχφ : χ = φ := liftV_injective bFmt hχ
  subst hχφ
  set o : OutD := ⟨rs, h, ζ, V ++ [v15 rs h V ζ]⟩ with ho
  have hz : (zeta' o).im ≠ 0 := zeta'_im (o := o) hζ
  have hF : Folding splitD (zeta' o) (fun j ↦ C (yv rs j)) (phi17 o) (MuD bFmt o) :=
    folding_product (σ := splitD) (f := fun i ↦ polyOf (zeta' o) (y1 bFmt o i)) (y'' := CNPD.y2 o) fun i u ↦ by
      rw [eval_C, polyOf_spec hz]; rfl
  refine bf_defect_ne (σ := splitD) hF hD (h := hP h) hΨ
    (g := ∑ u : Fin 16, aeval W4B (polyOf (zeta' o) (o.V.getD u 0)) * novelB u) ?_ hd
  have hasm : (∑ u : Fin 16, aeval W4B (polyOf (zeta' o) (o.V.getD u 0)) * novelB u) =
      splitD.asm fun u ↦ polyOf (zeta' o) (o.V.getD u 0) := by
    simp only [PolyMultLevels.Split.asm, splitD_b_val]
    refine sum_congr rfl fun u _ ↦ mul_comm _ _
  rw [hasm, phi17]
  simp only [splitD.cmp_asm, polyOf_spec hz]
  rw [show zeta' o = cE * ζ from rfl, hP_eval]
  exact sum_V' rs h V ζ hl hV hr

private theorem sum_divByMonic_map' {B E : Type} [Field B] [Field E] (φ : B →+* E) {ι : Type} (s : Finset ι)
    (c : ι → E) (p : ι → B[X]) {D : B[X]} (hD : D.Monic) :
    (∑ t ∈ s, C (c t) * (p t).map φ) /ₘ D.map φ = ∑ t ∈ s, C (c t) * ((p t /ₘ D).map φ) := by
  refine (div_modByMonic_unique _ (∑ t ∈ s, C (c t) * ((p t %ₘ D).map φ)) (hD.map φ) ⟨?_, ?_⟩).1
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    conv_rhs => rw [← modByMonic_add_div (p t) D]
    rw [Polynomial.map_add, Polynomial.map_mul]; ring
  · rw [degree_map]
    have hbot : (⊥ : WithBot ℕ) < D.degree := WithBot.bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hD.ne_zero)
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hbot).2 fun t _ ↦ ?_)
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
    rw [zero_add, degree_map]
    exact degree_modByMonic_lt _ hD

theorem rd_liftV (φ : Vec B32 Row64) (hm : φ.1.Monic) :
    (N2 bFmt).rd (liftV bFmt φ).1 (liftV bFmt φ).2 = liftT bFmt (fun i ↦ φ.2 i /ₘ φ.1) := by
  funext u
  exact sum_divByMonic_map' (algebraMap B32 E2) univ bFmt (fun t ↦ φ.2 (u, t)) hm

/-! ## Part V. `Spec`-level `innerCore`, `innerSpec_V2`, `innerSpecU_V2`, and `ladPQ2_17_ok_final` -/

structure Ctx where
  w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)
  σ : E2
  s : Fin (159 + 1) → E2
  v : List E2

section Run
variable (X : Ctx)

def Ctx.Bad (cs : List (ℕ × ℕ × Word)) (φ : Vec B32 Row64) : Prop :=
  φ.1.Monic ∧ nrm 511 φ ≤ 3 ∧
    nmD bFmt ((V2 bFmt).word cs) X.s X.v = some (liftV bFmt φ) ∧
    (V2 bFmt).WOK X.w ∧
    Lvm6.Subfield32.Deployed.WtEB32.den X.w (liftT bFmt fun i ↦ φ.2 i /ₘ φ.1) ≠ X.σ

open Classical in
noncomputable def Ctx.nphi (cs : List (ℕ × ℕ × Word)) : Option (Vec B32 Row64) :=
  if h : ∃ φ, X.Bad cs φ then some h.choose else none

theorem Ctx.nphi_bad {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 Row64} (h : X.nphi cs = some φ) : X.Bad cs φ := by
  unfold Ctx.nphi at h
  split_ifs at h with hb
  · cases h; exact hb.choose_spec

theorem Ctx.nphi_of_bad {cs : List (ℕ × ℕ × Word)} {φ : Vec B32 Row64} (h : X.Bad cs φ) : X.nphi cs = some φ := by
  have hb : ∃ φ, X.Bad cs φ := ⟨φ, h⟩
  unfold Ctx.nphi; rw [dif_pos hb]; congr 1
  have h1 := hb.choose_spec.2.2.1
  rw [h.2.2.1, Option.some.injEq] at h1
  exact liftV_injective bFmt h1.symm

noncomputable def tabPhi (φ : Vec B32 Row64) : ℕ → E2 := tabU (liftT bFmt fun i ↦ φ.2 i /ₘ φ.1)
noncomputable def Ctx.wt : ℕ → E2 := wtE X.w.2

def RInv (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ ∀ φ, X.nphi cs = some φ → st.1 ≠ tsum st.2 (tabPhi φ) X.wt

def newS (m : List E2) (st : E2 × List E2) (r : E2) : E2 :=
  m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0

def GoodR (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (m : List E2) (u : Fin (0 + 1) → E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ ∀ φ, X.nphi cs = some φ → newS m st (u 0) ≠ tsum (st.2 ++ [u 0]) (tabPhi φ) X.wt

theorem fin1_ext {u u' : Fin (0 + 1) → E2} (h : u 0 = u' 0) : u = u' := by
  funext i; rw [show i = 0 from Fin.ext (by omega)]; exact h

open Classical in
theorem round_esc (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (m : List E2) (hl : st.2.length < 13)
    (cs : List (ℕ × ℕ × Word)) (hI : RInv X J st cs) :
    grpE E2 2 0 (fun u ↦ ¬ GoodR X J st m u cs) ≤ (2 : ℝ≥0∞)⁻¹ ^ 2 * ((2 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpE, pow_one, mul_div_assoc]
  gcongr
  obtain ⟨hJ, hR⟩ := hI
  rcases hφ : X.nphi cs with _ | φ
  · have hc0 : ∀ inst, (@Finset.filter _ (fun u : Fin (0 + 1) → E2 ↦ ¬ GoodR X J st m u cs) inst univ).card = 0 :=
      fun _ ↦ Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ ↦
        not_not.2 ⟨hJ, fun φ h ↦ by rw [hφ] at h; cases h⟩)
    rw [hc0 _]; exact Nat.zero_le _
  · set q := qpoly st.2 (tabPhi φ) X.wt
    have hσ : st.1 ≠ q.eval 0 + q.eval 1 := by rw [qpoly_sum _ _ _ hl]; exact hR φ hφ
    have hb := card_round_bad st.1 (m.getD 0 0) (m.getD 1 0) q (natDegree_qpoly _ _ _) hσ
    have hle : ∀ inst, (@Finset.filter _ (fun u : Fin (0 + 1) → E2 ↦ ¬ GoodR X J st m u cs) inst univ).card ≤
        (univ.filter fun r : E2 ↦ m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0 = q.eval r).card := fun inst ↦ by
      refine card_le_card_of_injOn (fun u ↦ u 0) (fun u hu ↦ ?_) (fun u _ u' _ h ↦ fin1_ext h)
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, GoodR, not_and, not_forall, not_not] at hu ⊢
      obtain ⟨φ', hφ', he⟩ := hu hJ
      rw [hφ, Option.some.injEq] at hφ'
      subst hφ'
      rw [qpoly_eval _ _ _ _ hl]
      exact he
    exact (hle _).trans hb

noncomputable def readsL (Inv : List (ℕ × ℕ × Word) → Prop) : (k : ℕ) →
    Spec (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun xs h ↦ Inv (commits h) ∧ xs.length = k) εW 0 0
  | 0 => (Spec.ret (Post := fun (xs : List E2) h ↦ Inv (commits h) ∧ xs.length = 0) []).mono
      (fun _ hp ↦ ⟨hp, rfl⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | k + 1 => (readFSpec chalE2 (Inv := Inv) (T := 0) bot_le).bind' fun x ↦
      (readsL Inv k).bind' fun xs ↦
        (Spec.ret (Post := fun (ys : List E2) h ↦ Inv (commits h) ∧ ys.length = k + 1) (x :: xs)).mono
          (fun _ hp ↦ ⟨hp.1, by simp [hp.2]⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def roundSpec (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hl : st.2.length < 13) :
    Spec (roundD st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = st.2.length + 1) εW 0 0 := by
  unfold roundD
  refine ((readFsSpec chalE2 (Inv := RInv X J st) (T := 0) bot_le bot_le 2).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun m ↦ ?_
  refine ((chalE2.grpSpec 2 0 (by decide) (RInv X J st) (GoodR X J st m) _
    (lt_of_le_of_lt CNPD.round_esc_le εW_lt_one) (round_esc X J st m hl)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) CNPD.round_esc_le le_rfl le_rfl).bind' fun rv ↦ ?_
  exact (Spec.ret (Post := fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = st.2.length + 1) _).mono
    (fun _ hp ↦ ⟨hp, by simp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def roundsSpec (J : List (ℕ × ℕ × Word) → Prop) : (k : ℕ) → (st : E2 × List E2) →
    st.2.length + k = 13 →
    Spec (roundsD k st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = 13) εW 0 0
  | 0, st, hl => (Spec.ret (Post := fun st' h ↦ RInv X J st' (commits h) ∧ st'.2.length = 13) st).mono
      (fun _ hp ↦ ⟨hp, by omega⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | k + 1, st, hl => (roundSpec X J st (by omega)).bind' fun st' ↦
      if hlen : st'.2.length = st.2.length + 1 then
        (roundsSpec J k st' (by omega)).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ (hlen hp.2).elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

def Inv2 (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 13 ∧
    ∀ φ, (hφ : X.nphi cs = some φ) → Psi splitD (X.nphi_bad hφ).1 (hP hv) (fun j ↦ C (yv st.2 j)) ≠ 0

def GoodZ (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (u : Fin (0 + 1) → E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 13 ∧
    ∀ φ, (hφ : X.nphi cs = some φ) → (u 0).im ≠ 0 →
      (Psi splitD (X.nphi_bad hφ).1 (hP hv) (fun j ↦ C (yv st.2 j))).eval (cE * u 0) ≠ 0

def Inv3 (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (ζ : E2)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  J cs ∧ st.2.length = 13 ∧ ζ.im ≠ 0 ∧
    ∀ φ, (hφ : X.nphi cs = some φ) →
      (Psi splitD (X.nphi_bad hφ).1 (hP hv) (fun j ↦ C (yv st.2 j))).eval (cE * ζ) ≠ 0

def CorePost (J : List (ℕ × ℕ × Word) → Prop) (o : OutD) (h₀ : List Ev) : Prop :=
  J (commits h₀) ∧ admD o ∧
    ∀ D P, nmD bFmt ((V2 bFmt).word (commits h₀)) X.s X.v = some (D, P) →
      (V2 bFmt).WOK X.w → Lvm6.Subfield32.Deployed.WtEB32.den X.w ((N2 bFmt).rd D P) ≠ X.σ →
      ¬ ClFD bFmt o D P

theorem check_step (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2)
    (cs : List (ℕ × ℕ × Word)) (hR : RInv X J st cs ∧ st.2.length = 13)
    (hc : st.1 = wTil X.w.2 st.2 * ∑ c ∈ range 32, eqAt (st.2.drop 8) c * hv.getD c 0) :
    Inv2 X J st hv cs := by
  obtain ⟨⟨hJ, hne⟩, hl⟩ := hR
  refine ⟨hJ, hl, fun φ hφ hΨ ↦ hne φ hφ ?_⟩
  have htab : ftab st.2 (tabPhi φ) 0 = ∑ c ∈ range 32, eqAt (st.2.drop 8) c * hv.getD c 0 := by
    rw [ftab_13_eq st.2 hl]
    refine sum_congr rfl fun c hcm ↦ congrArg (eqAt (st.2.drop 8) c * ·) ?_
    exact core_psi_8 φ (X.nphi_bad hφ).1 hv st.2 (by omega) hΨ (mem_range.1 hcm)
  have hwt : ftab st.2 X.wt 0 = wTil X.w.2 st.2 := ftab_wtE_13 X.w.2 st.2 hl
  rw [hc, tsum_13 st.2 hl, htab, hwt, mul_comm]

open Classical in
theorem zeta_esc (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2)
    (cs : List (ℕ × ℕ × Word)) (hI : Inv2 X J st hv cs) :
    grpE E2 6 0 (fun u ↦ ¬ GoodZ X J st hv u cs) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 6 * ((34 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) := by
  rw [grpE, pow_one, mul_div_assoc]
  gcongr
  obtain ⟨hJ, hl, hΨ⟩ := hI
  rcases hφ : X.nphi cs with _ | φ
  · have hc0 : ∀ inst, (@Finset.filter _ (fun u : Fin (0 + 1) → E2 ↦ ¬ GoodZ X J st hv u cs) inst univ).card = 0 :=
      fun _ ↦ Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ ↦
        not_not.2 ⟨hJ, hl, fun φ h ↦ by rw [hφ] at h; cases h⟩)
    rw [hc0 _]; exact Nat.zero_le _
  · have hm := (X.nphi_bad hφ).1
    have hn := (X.nphi_bad hφ).2.1
    have hle : ∀ inst, (@Finset.filter _ (fun u : Fin (0 + 1) → E2 ↦ ¬ GoodZ X J st hv u cs) inst univ).card ≤
        (bfBad splitD hm (hP hv) (fun j ↦ C (yv st.2 j))).card := fun inst ↦ by
      refine card_le_card_of_injOn (fun u ↦ cE * u 0) (fun u hu ↦ ?_)
        (fun u _ u' _ h ↦ fin1_ext (mul_left_cancel₀ TermP1.cE_ne_zero h))
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, GoodZ, not_and, not_forall, not_not] at hu
      obtain ⟨φ', hφ', hζ, he⟩ := hu hJ hl
      rw [hφ, Option.some.injEq] at hφ'
      subst hφ'
      simp only [bfBad, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨zeta'_im (o := ⟨[], [], u 0, []⟩) hζ, he⟩
    have hb := card_bfBad_le (d := 511) (r₀ := 3) (e := 0) splitD hm hn (h := hP hv)
      (y := fun j ↦ C (yv st.2 j)) (fun j ↦ by simp) (hΨ φ hφ)
    have h31 := natDegree_hP hv
    have : 3 + max (hP hv).natDegree (0 + 511 / 16) ≤ 34 := by
      rw [show 0 + 511 / 16 = 31 by norm_num, max_eq_right h31]
    exact (hle _).trans (hb.trans this)

theorem final_step (J : List (ℕ × ℕ × Word) → Prop) (st : E2 × List E2) (hv : List E2) (ζ : E2) (V : List E2)
    (h₀ : List Ev) (h3 : Inv3 X J st hv ζ (commits h₀)) (hV : V.length = 15) (hr : r58 st.2 ≠ 0) :
    CorePost X J ⟨st.2, hv, ζ, V ++ [v15 st.2 hv V ζ]⟩ h₀ := by
  obtain ⟨hJ, hl, hζ, hΨ⟩ := h3
  refine ⟨hJ, hζ, fun D P hnm hw hden ↦ ?_⟩
  obtain ⟨φs, φ, hG, rfl, hn, hlift⟩ := nmD_some bFmt hnm
  have hm : φ.1.Monic := (hG.1 φ rfl).1.1
  have hD' : D = (liftV bFmt φ).1 := by rw [hlift]
  have hP' : P = (liftV bFmt φ).2 := by rw [hlift]
  subst hD' hP'
  have hbad : X.Bad (commits h₀) φ := by
    refine ⟨hm, hn, hnm, hw, ?_⟩
    rwa [rd_liftV φ hm] at hden
  have hφ := Ctx.nphi_of_bad X hbad
  exact not_ClFD φ hm st.2 hv V ζ hl hV hr hζ (hΨ φ hφ)

noncomputable def innerCore (J : List (ℕ × ℕ × Word) → Prop) :
    Spec (CNPD.innerD X.w X.σ X.s X.v) (fun h ↦ RInv X J (X.σ, []) (commits h)) (CorePost X J) εW 0 0 := by
  unfold CNPD.innerD
  refine (roundsSpec X J 13 (X.σ, []) rfl).bind' fun st ↦ ?_
  refine ((readFsSpec chalE2 (Inv := fun cs ↦ RInv X J st cs ∧ st.2.length = 13) (T := 0) bot_le bot_le 32).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hv ↦ ?_
  refine ((requireSpec εW (Inv := fun cs ↦ RInv X J st cs ∧ st.2.length = 13)
    (st.1 = wTil X.w.2 st.2 * ∑ c ∈ range 32, eqAt (st.2.drop 8) c * hv.getD c 0)).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ check_step X J st hv _ hp.1 hp.2) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  have hζle : (2 : ℝ≥0∞)⁻¹ ^ 6 * ((34 : ℕ) / (Fintype.card E2 : ℝ≥0∞)) ≤ εW := CNPD.zeta_esc_le (by norm_num)
  refine ((chalE2.grpSpec 6 0 (by decide) (Inv2 X J st hv) (GoodZ X J st hv) _
    (lt_of_le_of_lt hζle εW_lt_one) (zeta_esc X J st hv)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) hζle le_rfl le_rfl).bind' fun zv ↦ ?_
  refine ((requireSpec εW (Inv := GoodZ X J st hv (gv (k := 1) zv)) ((gv (k := 1) zv 0).im ≠ 0)).mono
    (Post' := fun _ h ↦ Inv3 X J st hv (gv (k := 1) zv 0) (commits h))
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, fun φ hφ ↦ hp.1.2.2 φ hφ hp.2⟩)
    le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  refine (readsL (Inv3 X J st hv (gv (k := 1) zv 0)) 15).bind' fun V ↦ ?_
  refine (requireSpec εW (Inv := fun cs ↦ Inv3 X J st hv (gv (k := 1) zv 0) cs ∧ V.length = 15)
    (r58 st.2 ≠ 0)).bind' fun _ ↦ ?_
  exact (Spec.ret (Post := CorePost X J) _).mono
    (fun h₀ hp ↦ final_step X J st hv _ V h₀ hp.1.1 hp.1.2 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem start_inv (J : List (ℕ × ℕ × Word) → Prop) (cs : List (ℕ × ℕ × Word)) (hJ : J cs) :
    RInv X J (X.σ, []) cs := by
  refine ⟨hJ, fun φ hφ ↦ ?_⟩
  have hbad := X.nphi_bad hφ
  have hw := hbad.2.2.2.1
  have hden : Lvm6.Subfield32.Deployed.denEB32 X.w.1 X.w.2 (liftT bFmt fun i ↦ φ.2 i /ₘ φ.1) ≠ X.σ :=
    hbad.2.2.2.2
  rw [hw.1, denEB32_tab] at hden
  exact hden.symm

end Run

/-- **PROVED**: `InnerSpec εW (V2 bFmt)` (doom spec for `CNPD.innerD`). -/
theorem innerSpec_V2 : InnerSpec εW (V2 bFmt) := fun w σ s v hw ↦ by
  let X : Ctx := ⟨w, σ, s, v⟩
  let J : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = (V2 bFmt).i + 1 ∧ SmpGood (N2 bFmt) ((V2 bFmt).word cs) s ∧
      PinViol (N2 bFmt) ((V2 bFmt).word cs) s v (Lvm6.Subfield32.Deployed.WtEB32.den w) σ
  refine ⟨(innerCore X J).mono (fun h hJ ↦ start_inv X J _ hJ) (fun o h hp ↦ ?_) le_rfl le_rfl le_rfl⟩
  exact ⟨hp.1.1, hp.1.2.1, hp.2.1, fun D P hnm ↦ hp.2.2 D P hnm hw (hp.1.2.2 D P hnm)⟩

/-- **PROVED**: `InnerSpecU εW (V2 bFmt)` (unconditional spec for `CNPD.innerD`). -/
theorem innerSpecU_V2 : InnerSpecU εW (V2 bFmt) := fun w σ s v ↦ by
  let X : Ctx := ⟨w, σ, s, v⟩
  let J : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = (V2 bFmt).i + 1
  refine ⟨(innerCore X J).mono (fun h hJ ↦ start_inv X J _ hJ) (fun o h hp ↦ ?_) le_rfl le_rfl le_rfl⟩
  refine ⟨hp.1, hp.2.1, fun hw D P hnm hcl ↦ ?_⟩
  by_contra hne
  exact hp.2.2 D P hnm hw hne hcl

/-! ## Part VI. Hypothesis-free `every` L2 WHIR soundness certificates (`Stage 2D` drop-in!) -/

/-- **CERTIFIED TERMINAL (ZERO hypotheses!)**: `FinOKPQ εW (V2 bFmt)`. -/
theorem finOK_V2_final : FinOKPQ εW (V2 bFmt) :=
  finOK_V2 bFmt innerSpec_V2 innerSpecU_V2

/-- **CERTIFIED 3-LEVEL LADDER (ZERO hypotheses!)**: `LadOKPQ εW (ladPQ2_17 bFmt) (374305 - 5)`. -/
theorem ladPQ2_17_ok_final : LadOKPQ εW (ladPQ2_17 bFmt) (374305 - 5) :=
  ladPQ2_17_ok bFmt innerSpec_V2 innerSpecU_V2

/-- **Drop-in WHIR doom spec** for `Stage 2D` (`whirPPQ2 cl` rejects violating claims at `εW`). -/
noncomputable def whirSpecPQ2 (cl : (List E2 → E2) × E2) (hw : (ladPQ2_17 bFmt).WOK (w₀ cl)) :
    Spec (whirPPQ2 cl)
      (fun h ↦ (commits h).length = 1 ∧
        TViol (domE 20 (by norm_num)) (wordE true 0 (0 + 5) 20 (commits h))
          (WtE.den (w₀ cl)) cl.2 (374305 - 5) (2 ^ 17 - 1 + 5) (fun _ ↦ True))
      (fun b _ ↦ b = false) εW 0 0 :=
  ladSpecPQ εW (ladPQ2_17 bFmt) (374305 - 5) ladPQ2_17_ok_final (w₀ cl) hw cl.2

/-- **Drop-in WHIR unconditional spec** for `Stage 2D` (`whirPPQ2 cl` acceptance yields `OpenSemPQ`). -/
noncomputable def whirSpecUPQ2 (cl : (List E2 → E2) × E2) (N : ℕ) :
    Spec (whirPPQ2 cl)
      (fun h ↦ (commits h).length = 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemPQ (ladPQ2_17 bFmt) (w₀ cl) cl.2 (374305 - 5) (commits h) (h.drop N))
      εW 0 0 :=
  ladSpecUPQ εW (ladPQ2_17 bFmt) (374305 - 5) ladPQ2_17_ok_final (w₀ cl) cl.2 N

/-- **Drop-in backward extraction** for `Stage 2D` (`OpenSemPQ` yields `Lvm6.Whir.Back cl h U`). -/
theorem openBackPQ2 (cl : StackClaim6) (hma : cl.Multiaffine 22) (h : List Ev) (l : List Ev)
    (hs : OpenSemPQ (ladPQ2_17 bFmt) (w₀ cl) cl.2 (374305 - 5) (commits h) l) :
    ∃ U, Lvm6.Whir.Back cl h U := by
  obtain ⟨U, hU, hA, hW⟩ := openBackPQ εW (ladPQ2_17 bFmt) (374305 - 5) ladPQ2_17_ok_final
    (w₀ cl) cl.2 (commits h) l ⟨rfl, MA_w₀ cl hma⟩ hs
  refine ⟨U, hU, ?_, hW⟩
  have hw : wordE true 0 (0 + 5) 20 ((commits h).take 1) = wordE true 0 (0 + 5) 20 (commits h) := by
    funext u p
    cases hc : commits h with
    | nil => simp [wordE]
    | cons c cs => simp [wordE]
  rwa [ladPQ2_17_word, ladPQ2_17_i, hw] at hA

end Lvm6.Whir.PQ.Inner17
end
