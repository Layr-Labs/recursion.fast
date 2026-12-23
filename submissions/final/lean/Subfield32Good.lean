import Lvm6WhirNumT
import Subfield32Code
import Lvm6WhirNum
import Subfield32Lanes
import Subfield32Wok
import Lvm6WhirOpen
import Lvm6StmtPhase
import Lvm6FormatP17B
import Lvm6WhirSL
import Lvm6VBOod
import Lvm6WhirFollow
import Lvm6WhirGW

section
-- Subfield32Opening
section
-- Subfield32Ladder
section
-- Subfield32NumT
section
-- Subfield32Num2
-- New for lvm6 (WP W1). The OOD, query and final-query escapes of the deployed levels are at most
-- `εI = 7·2^-131` when PARAM admits their rows (`Lvm6Params.listOK`'s `C(ℓ, 2)·(κ + k)` at the OOD
-- grind, `queryMsgOK`'s `8(A−1)^w 2^128 + 8(w+1)ℓ' n^w ≤ 7·2^g n^w` at the query grind), for the
-- `TailIface`/`FinIface` instances of `Lvm6WhirCode` at `|E2| = 2^128`.

/-!
# The deployed groups' escapes (W1)

* `adm_le`: an admitted row `8c ≤ 7·2^g` has `2^-g · c / 2^128 ≤ εI` (from `Params.group_le_εI`).
* `qry_le`: the query message's form `2^-g ((w+1)ℓ'/2^128 + ((A−1)/n)^w) ≤ εI` from `queryMsgOK`.
* **`eOod_tailE2_le`**, **`eQry_tailE2_le`**, **`eFin_finE2_le`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters
open scoped ENNReal NNReal

/-- An admitted row's escape is at most `εI = 25·2^-133`. -/
theorem adm_le {c g : ℕ} (h : Lvm6.Params.admits c g = true) :
    (2 : ℝ≥0∞)⁻¹ ^ g * (c : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  have hn := Lvm6.Params.group_le_εI h
  have hc : ((((c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) : ℝ≥0)) : ℝ≥0∞) ≤
      (((25 * (2 : ℝ≥0)⁻¹ ^ 133 : ℝ≥0)) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc
  refine le_of_eq_of_le ?_ hc
  rw [div_eq_mul_inv, show ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 by norm_num, ENNReal.inv_pow, pow_add]
  ring

set_option maxRecDepth 4000 in
/-- **The query message's escape** from PARAM's integer form (`B = A − 1`). -/
theorem qry_le {n w ℓ' B g : ℕ} (hn : 0 < n)
    (h : 32 * B ^ w * 2 ^ 128 + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((((w + 1) * ℓ' : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  set a : ℕ := (w + 1) * ℓ'
  have hcast : (32 : ℝ) * (B : ℝ) ^ w * (2 : ℝ) ^ 128 + 32 * (a : ℝ) * (n : ℝ) ^ w ≤
      25 * (2 : ℝ) ^ g * (n : ℝ) ^ w := by
    have : ((32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w : ℕ) : ℝ) ≤ ((25 * 2 ^ g * n ^ w : ℕ) : ℝ) := by
      exact_mod_cast (show 32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w ≤ 25 * 2 ^ g * n ^ w by
        simpa [a, mul_assoc] using h)
    push_cast at this
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) ^ w := pow_pos hnR w
  have hQ : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hP : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have key : (2 : ℝ)⁻¹ ^ g * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤ 25 * (2 : ℝ)⁻¹ ^ 133 := by
    rw [div_pow, div_add_div _ _ hQ.ne' hN.ne', inv_pow, inv_pow, ← div_eq_inv_mul,
      div_div, div_le_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ 133 = 32 * 2 ^ 128 := by norm_num
    rw [e]
    have hmul := mul_le_mul_of_nonneg_right hcast hQ.le
    calc (a : ℝ) * (n : ℝ) ^ w + 2 ^ 128 * (B : ℝ) ^ w
        = ((32 * (B : ℝ) ^ w * 2 ^ 128 + 32 * (a : ℝ) * (n : ℝ) ^ w) * 2 ^ 128) /
            (32 * 2 ^ 128) := by field_simp; ring
      _ ≤ (25 * (2 : ℝ) ^ g * (n : ℝ) ^ w * 2 ^ 128) / (32 * 2 ^ 128) := by gcongr
      _ = 25 * (32 * 2 ^ 128)⁻¹ * (2 ^ 128 * (n : ℝ) ^ w * 2 ^ g) := by field_simp
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : (2 : ℝ≥0∞)⁻¹ ^ g * (((a : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

/-- **The OOD group's escape** at a deployed level, from PARAM's admitted row `C(L', 2)·(ko + 1)`. -/
theorem eOod_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst : ℕ)
    (hadm : Lvm6.Params.admits (Lst.choose 2 * (ko + 1)) g = true) :
    eOod (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst ≤
      25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eOod
  rw [card_E2]
  exact adm_le hadm

/-- **The query message's escape** at a deployed level, from PARAM's `queryMsgOK` form. -/
theorem eQry_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst A : ℕ)
    (hq : 32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * Lst * (2 ^ h) ^ t ≤ 25 * 2 ^ g * (2 ^ h) ^ t) :
    eQry (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst A ≤
      25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eQry
  rw [card_E2]
  exact qry_le (by positivity) hq

/-- **The final position group's escape**, from PARAM's `queryMsgOK` form with no next list. -/
theorem eFin_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g A : ℕ)
    (hq : 32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * 0 * (2 ^ h) ^ t ≤ 25 * 2 ^ g * (2 ^ h) ^ t) :
    eFin (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) g A ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  have := qry_le (n := 2 ^ h) (by positivity) hq
  simp only [mul_zero, Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

end Lvm6.Subfield32.Deployed

end

section
-- Subfield32Open
-- New for lvm6 (WP W1). The deployed opening against WP S's candidate seam (CAND decision): the
-- level-0 ball of stacks (`ballD`, the decoded Johnson list of the first commitment's word), the
-- decoding of a level-0 tuple to a stack (`decD`: the low parts of its 64 lanes, read in `K`), and
-- the opening in S's `stackedSpec` form (`openSpecD`): from one commitment and doom over the ball,
-- rejection at `εI`. The decoding is exact on the ball: a tuple agreeing with the `K`-valued word on
-- more columns than its degree has `K` coefficients (`coeff_mem_range_of_agree`), so its low parts
-- are `K` values (`lowMsgF_map`).

/-!
# The opening at S's seam (W1)

* `coeff_mem_range_of_agree`: a polynomial over `E2` of degree `≤ d` with `K` values at `> d`
  points of `K` has `K` coefficients.
* `lowMsgF_map`: the low part commutes with `K → E2`.
* `decD U x`: stack word `x = r + 2^18·slot` is `lowMsg_18(U_slot)(r)` in `K`.
* `ballD h`: the decoded tuples of degree `≤ 2^18 + 5` agreeing with the first commitment's word on
  `≥ 526,650` columns. **`hholdD`**: on the ball, `den (w₀ cl) U = cl.2 → cl.Holds 24 (decD U)`.
* **`openSpecD`**: S's `stackedSpec` body at `P17` with `I.ball := ballD`, for a claim whose weight
  is affine in each of its 24 variables.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal

/-! ## `K` coefficients from `K` values -/

/-- The imaginary part of a polynomial's coefficients, as a polynomial over `K`. -/
noncomputable def imPoly (P : E2[X]) : K[X] := ∑ j ∈ range (P.natDegree + 1), C (P.coeff j).im * X ^ j

theorem im_eval_algebraMap (P : E2[X]) (x : K) :
    (P.eval (algebraMap K E2 x)).im = (imPoly P).eval x := by
  rw [eval_eq_sum_range, imPoly, eval_finsetSum]
  rw [show (∑ i ∈ range (P.natDegree + 1), P.coeff i * (algebraMap K E2 x) ^ i).im =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i * (algebraMap K E2 x) ^ i).im from
    map_sum (QuadraticAlgebra.imₗ _ _ : E2 →ₗ[K] K) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  simp

theorem natDegree_imPoly_le (P : E2[X]) : (imPoly P).natDegree ≤ P.natDegree := by
  unfold imPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- **`K` values at more points than the degree force `K` coefficients.** -/
theorem coeff_mem_range_of_agree {n d : ℕ} (P : E2[X]) (hP : P.natDegree ≤ d) (pts : Fin n → K)
    (hinj : Function.Injective pts) (S : Finset (Fin n)) (hS : d < S.card)
    (hval : ∀ x ∈ S, (P.eval (algebraMap K E2 (pts x))).im = 0) (j : ℕ) :
    P.coeff j ∈ Set.range (algebraMap K E2) := by
  have h0 : imPoly P = 0 := by
    by_contra hne
    have hroots : S.card ≤ (imPoly P).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn pts (fun x hx ↦ ?_) hinj.injOn
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, ← im_eval_algebraMap]
      exact hval x hx
    have := (hroots.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    have := this.trans ((natDegree_imPoly_le P).trans hP)
    omega
  refine ⟨(P.coeff j).re, QuadraticAlgebra.ext rfl ?_⟩
  rw [QuadraticAlgebra.algebraMap_im]
  by_cases hj : j ≤ P.natDegree
  · have := congrArg (fun Q ↦ Q.coeff j) h0
    simp only [imPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)] at this
    simpa using this.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-! ## The low part commutes with `K → E2` -/

theorem msgPolyF_map {κ : ℕ} (g : (Fin κ → Bool) → K) :
    msgPolyF (F := E2) κ (fun u ↦ algebraMap K E2 (g u)) = (msgPolyF (F := K) κ g).map (algebraMap K E2) := by
  simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
    Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, novelF, Polynomial.map_map,
    Algebra.algebraMap_self, RingHom.comp_id]

theorem lowMsgF_map {κ : ℕ} (hκ : κ ≤ 64) (P : K[X]) :
    lowMsgF (F := E2) κ (P.map (algebraMap K E2)) = fun u ↦ algebraMap K E2 (lowMsgF (F := K) κ P u) := by
  apply msgPolyF_injective (F := E2) hκ
  rw [msgPolyF_lowMsgF hκ, msgPolyF_map, msgPolyF_lowMsgF hκ, vanF, vanF, Algebra.algebraMap_self,
    Polynomial.map_id]
  exact (map_modByMonic (algebraMap K E2)
    (show (vanishing κ).Monic from monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)).symm

/-! ## The level-0 decoding and the ball -/


end Lvm6.Subfield32.Deployed

end

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal
theorem eOod2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.oodPairOK Lst (ko + 1) T = true) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have hn := Params17BS.oodPair_le_εI hadm
  have hc' : ((((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 : ℝ≥0) : ℝ≥0∞) ≤
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc'
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ 2 = _
  simp only [card_E2, thrP_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  ring


theorem eQry2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128 + (t + 2) * Lst * (2 ^ h) ^ t) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst A ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := (t + 2) * Lst) (by positivity) hq
  unfold eQry2T
  rw [card_E2]
  exact this


theorem eFinT_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T A ≤ Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem eQry2TMchg_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128 + 2 * (t + 2) * Lst * (2 ^ h) ^ t) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2TMchg (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 2 * (t + 2) * Lst) (by positivity) hq
  unfold eQry2TMchg
  rw [card_E2]
  exact this

end Lvm6.Subfield32.Deployed

end

-- Shape B (`M = 22`, `43L-ZeroQ-MCHG-262523-By`, `εIB = 2023·2^-139 (`εIBU`)`): the deployed slack ladder of `P17B`
-- over the generic two-OOD threshold ladder (`Lvm6WhirSL`): `wGlueE2`, `den_wGlueE2`, `hglue_E2`,
-- `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS`, and `ladB` (`fold = [6, 4, 4]`,
-- `ht = [23, 22, 21]`, `R = [10, 13, 15]`, `queries = [30, 22, 17]`, `Aends = [745553, 133114, 24534]`).

/-!
# The slack ladder of shape B (`25x24x24-TIGHT-b228`, `M = 22`)

* `wGlueE2`, `den_wGlueE2`, `hglue_E2`: the two-OOD glue (`λ eq(z, ·) + λ² eq(z', ·) + Σ_k λ^(k+3) col_k`).
* `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS` (at `εIB = 1663·2^-139`).
* **`ladB`** (`midB0L`, `midB1`, `finB`), **`ladB_params`**, **`ladB_ok`** (from `1,490,966 − 6`).
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal

/-! ## The verifier's glue with two OOD points -/

/-- **The verifier's glue with two OOD points** at a deployed level: the running weight, the two OOD weights (`λ`,
`λ²`), the queries' (`λ^(k+3)`). -/
noncomputable def wGlueE2 (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * eqL o.z y + o.lam ^ 2 * eqL o.z' y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * colL (ko + 1) (o.ps k) y)

/-- **The glue means `glued2`** for a weight of the level's `κ = ko + 1`. -/
theorem den_wGlueE2 (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.den (wGlueE2 κ' ℓ' ko t h w o) =
      glued2 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z o.z'
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) + o.lam * mleEval o.z (keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * mleEval o.z' (keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le, mleEval_eq_sum, mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE2, add_mul, Finset.sum_mul]
  ring_nf

/-- **`MidOKS.hglue`** at a deployed level. -/
theorem hglue_E2 {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut2 E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE2 κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL o.z))) (MA_mul_const _ (MA_eqL o.z')))
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))

/-! ## The deployed levels at thresholds -/

/-- **A deployed level with a next one at thresholds** (fold threshold `TF`, pair-OOD threshold `TO`,
query threshold `TQ`, fold budget `b`, the two-point glue `wGlueE2`). -/
noncomputable def midEOfWS (TF TO TQ b wd' : ℕ) (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF
  TO := TO
  TQ := TQ
  ht := h'
  wd := wd'
  i := i
  t₀ := 1
  par := parOfB b pl i
  A' := A'
  vals := valsE z h ℓ (ko + 1) hh
  wGlue := wGlueE2 κ' ℓ' ko t h
  word := wordE z i (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- **A deployed level's hypotheses at thresholds** (`εIB = 2023·2^-139 (`εIBU`)`). -/
theorem midOKS_EOfWS {TF TO TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) (wd' : ℕ)
    {pl : PLv} (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hpl : levelCheckB pl i b = true)
    (hadm : Params17BS.admitsT b TF = true)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO = true)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      (t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    MidOKS Params17BS.εIB_enn (midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heQ := eQry2T_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    (lvOf pl i).2.2.2.1 hq
  have heO := eOod2T_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TO (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hood
  exact {
    hTf := hTF
    hTO := hTO
    hTQ := hTQ
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hstab := fun cs c hl ↦ wordE_append z i (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi ↦ hread_valsE z i h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := hgap
    heO := heO.trans_lt Params17BS.εIB_lt_one
    heOT := heO
    heQ := by dsimp only [midEOfWS]; rw [hA]; exact heQ.trans_lt Params17BS.εIB_lt_one
    heQT := by dsimp only [midEOfWS]; rw [hA]; exact heQ
    hi' := rfl
    hdom' := rfl
    hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E2 hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- **The final level at thresholds** (fold threshold `TF`, query threshold `TQ`, fold budget `b`). -/
noncomputable def finEOfIS (TF TQ b : ℕ) (pl : PLv) (i κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf := TF
  Tq := TQ
  i := i
  t₀ := 1
  par := parOfB b pl i
  fv := fvE false h ℓ hh
  chk := chkDirect κ
  word := wordE false i (0 + ℓ) h
  WOK := wokE κ ℓ

/-- **The final level's hypotheses at thresholds** (`εIB = 2023·2^-139 (`εIBU`)`). -/
theorem finOKS_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKS Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) ((lvOf pl i).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heF := eFinT_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) TQ (lvOf pl i).2.2.2.1 hq
  exact {
    hTf := hTF
    hTq := hTQ
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false i h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_direct (le_of_lt hκ) w hw σ rs s
    heF := by dsimp only [finEOfIS]; rw [hA]; exact heF.trans_lt Params17BS.εIB_lt_one
    heFT := by dsimp only [finEOfIS]; rw [hA]; exact heF }

/-- Pointwise canonical agreement of `valsE`. -/
theorem hcom_valsE (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (cs : List (ℕ × ℕ × Word)) (wd0 : ℕ) (Wc : Word) (hc0 : cs[i]? = some (h, wd0, Wc))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (r : Fin t)
    (heq : rows.getD r.val [] = Wc (ps r).val) :
    valsE z h ℓ κ hh rs hi ps rows r =
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h cs) lane0 (ps r) - (highF κ ℓ hi).eval (domE h hh (ps r)) := by
  rw [valsE, foldsQ_eq_foldRowE]
  congr 2
  funext v
  simp only [wordE, hc0, rowAt, heq, Nat.mod_eq_of_lt (ps r).isLt]

/-- Pointwise canonical agreement of `fvE`. -/
theorem hcom_fvE (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (cs : List (ℕ × ℕ × Word)) (wd0 : ℕ) (Wc : Word) (hc0 : cs[i]? = some (h, wd0, Wc))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (r : Fin t)
    (heq : rows.getD r.val [] = Wc (ps r).val) :
    fvE z h ℓ hh rs ps rows r = foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h cs) lane0 (ps r) := by
  rw [fvE, foldsQ_eq_foldRowE]
  congr 1
  funext v
  simp only [wordE, hc0, rowAt, heq, Nat.mod_eq_of_lt (ps r).isLt]

/-- **MCHG-Merkle adaptive hypotheses for a deployed mid level** (`εIB = 2023·2^-139 (`εIBU`)`). -/
theorem midOKSMchg_EOfWS {TF TO TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) (wd' : ℕ)
    {pl : PLv} (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO = true)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      (t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t)
    (hA1 : 1 ≤ (lvOf pl i).2.2.2.1)
    (hpow2 : (2 ^ h + Params17BS.deltaA i) ^ t ≤ 2 * (2 ^ h) ^ t)
    (hq_mchg : 2048 * TQ * (((lvOf pl i).2.2.2.1 + Params17BS.deltaA i - 1) ^ t * 2 ^ 128 +
      2 * (t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    MidOKSMchg Params17BS.εIB_enn (midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := midOKS_EOfWS hTF hTO hTQ wd' i ko ℓ h κ' ℓ' h' kq t (Params17BS.mchgDrawC i) A' z
    hκ hko hℓ hℓ' hh hh' hc hch ht hpl hadm hN hD hk hgap hood hq
  have heQM := eQry2TMchg_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    ((lvOf pl i).2.2.2.1 + Params17BS.deltaA i) hq_mchg
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [midEOfWS]; rw [h6]; exact hA1
    hpow2 := hpow2
    heQT_mchg := by dsimp only [midEOfWS]; rw [h6]; exact heQM
    hcom := fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE z i h ℓ (ko + 1) hh rs cs wd0 Wc hc0 hi ps rows r heq }

/-- **MCHG-Merkle adaptive hypotheses for the deployed final level** (`εIB = 2023·2^-139 (`εIBU`)`). -/
theorem finOKSMchg_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t)
    (hA1 : 1 ≤ (lvOf pl i).2.2.2.1)
    (hq_mchg : 2048 * TQ * (((lvOf pl i).2.2.2.1 + Params17BS.deltaA i - 1) ^ t * 2 ^ 128) ≤
      Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKSMchg Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := finOKS_EOfIS hTF hTQ hpl hadm κ ℓ h kq t (Params17BS.mchgDrawC i) hκ hℓ hℓ' hh hc hch ht hN hD hk hq
  have heFM := eFinT_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) TQ ((lvOf pl i).2.2.2.1 + Params17BS.deltaA i) hq_mchg
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [finEOfIS]; rw [h6]; exact hA1
    heFT_mchg := by dsimp only [finEOfIS]; rw [h6]; exact heFM
    hcom := fun rs cs wd0 Wc _ hc0 ps rows r _ heq ↦
      hcom_fvE false i h ℓ hh rs cs wd0 Wc hc0 ps rows r heq
    hchk_ret := fun w σ rs s ↦ ⟨_, rfl⟩
    hchk_ok := fun w σ hw rs s hret ↦ by
      simp only [finEOfIS, chkDirect, VerifierProgram.ret.injEq, decide_eq_true_eq] at hret
      dsimp only [finEOfIS, finE2]
      rwa [den_fpolyE hκ.le (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) s] }

end Lvm6.Subfield32.Deployed

namespace Lvm6.Subfield32.Deployed
open Lvm6 Lvm6.Whir
open Lvm6.Params17BS

/-- **Level 2 (final) of the slack ladder (`43L-ZeroQ-MCHG-262523-By`)**: index 2, `κ = 8`, `ℓ = 4`, `2^23` positions,
`kq = 2`, 14 openings of 5 positions a draw, fold threshold `foldT[2]` at need `3067`, query threshold `queryT[2]`. -/
noncomputable def finB : Lvm6.Whir.FinLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 21) 4 :=
  Lvm6.Subfield32.Deployed.finEOfIS 5941168598741775 19875219637532 3067 Lvm6.Params17BS.levels 2 8 4 21 2 17 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 1 of the slack ladder (`43L-ZeroQ-MCHG-262523-By`)**: index 1, `ko = 11`, 4 fold rounds, `2^25` positions,
next `κ' = 8` (4 rounds, row width 32) on `2^23`, `kq = 3`, 16 openings of 5 positions a draw, start agreement of
level 2 `A' = 49,075 − 4`, fold threshold `foldT[1]` at need `3196`, pair-OOD at `2^64`, query threshold `queryT[1]`. -/
noncomputable def midB1 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 (2 ^ 21) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 5701365485713713 (2 ^ 64) 14071287030906 3196 32 Lvm6.Params17BS.levels
    1 11 4 22 8 4 21 4 22 5 (24534 - 4) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 0 of the slack ladder (`43L-ZeroQ-MCHG-262523-By`)**: index 0 (the stack, `z = true`), `ko = 15`, 6 fold rounds,
`2^26` positions (`R = 10`), next `κ' = 12` (4 rounds, row width 32) on `2^25`, `kq = 5`, 21 openings of 4
positions a draw, start agreement of level 1 `A' = 376,494 − 4`, fold threshold `foldT[0]` at need `3193`,
pair-OOD at `2^64`, query threshold `queryT[0]`. -/
noncomputable def midB0L : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 (2 ^ 22) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 5706722233742883 (2 ^ 64) 1511680092510 3193 32 Lvm6.Params17BS.levels
    0 15 6 23 12 4 22 5 30 5 (133114 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The slack ladder at `P17B` (`43L-ZeroQ-MCHG-262523-By`)**. -/
noncomputable def ladB : Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 :=
  .mid midB0L (.mid midB1 (.fin finB))

/-- The ladder's literals are the slack ledger's: thresholds, needs, ends, queries, and `P17B`'s heights and folds. -/
theorem ladB_params : foldT = [5706722233742883, 5701365485713713, 5941168598741775] ∧
    queryT = [1511680092510, 14071287030906, 19875219637532] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    foldNeed = [3193, 3196, 3067] ∧ queries = [30, 22, 17] ∧
    (List.range 3).map (fun i ↦ (Lvm6.Whir.lvOf levels i).2.2.2.1) = [745553, 133114, 24534] ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) = [(23, 6), (22, 4), (21, 4)] := by
  decide +kernel

/-- **The slack ladder's hypotheses** at `εIB = 2023·2^-139 (`εIBU`)`, from level 0's start agreement `2,111,257 − 6`. -/
theorem ladB_ok : Lvm6.Whir.LadOKS Lvm6.Params17BS.εIB_enn ladB (745553 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 0 15 6 23 12 4 22 5 30 5 (133114 - 4) true
      _ _ _ _ _ _ _ _ _ hc0 ha0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 1 11 4 22 8 4 21 4 22 5 (24534 - 4) false
      _ _ _ _ _ _ _ _ _ hc1 ha1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKS_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2 8 4 21 2 17 6 _ _ _ _ _ _ _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **MCHG-Merkle adaptive hypotheses for `ladB`** (`εIB = 2023·2^-139 (`εIBU`)`, `OPT-A`, `A_eff = A_end + ΔA`). -/
theorem ladB_ok_mchg : Lvm6.Whir.LadOKSMchg Lvm6.Params17BS.εIB_enn ladB 23 (745553 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩⟩
  · exact Lvm6.Subfield32.Deployed.midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) 32
      0 15 6 23 12 4 22 5 30 5 (133114 - 4) true _ _ _ _ _ _ _ _ _ rfl hc0 ha0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) 32
      1 11 4 22 8 4 21 4 22 5 (24534 - 4) false _ _ _ _ _ _ _ _ _ rfl hc1 ha1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKSMchg_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2
      8 4 21 2 17 6 _ _ _ _ _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lvm6.Subfield32.Deployed

end

-- Shape B (`M = 22`, `EV544-C5-232221`, zero SpongeTranspose): the WHIR opening seam over the slack ladder
-- `ladB` (`Subfield32Ladder`; level 0 folds 6 lane bits at height 23, `κ = 16`): decoding a level-0 tuple
-- to a stack of `2^22` words (`decDB = plainDecDB`), batched claim weight (`w₀B = plainW₀B`), opening program
-- `whirPB`, `openSpecDB`, level-0 ball `ballDB` (degree `≤ 2^16 + 5`, agreement `≥ 745,547`, `L₀ = 944`),
-- and candidate seam **`IDB : OpeningIface`**.

/-!
# The opening seam at shape B (`M = 22`, zero transpose)

* `padDB`, **`w₀B`** (`(16, fun y ↦ cl(y[6..22) ++ y[..6)))`), `MA_w₀B`, **`whirPB cl = ladPS chalE2T ladB (w₀B cl) cl.2`**.
* `decDB` (`= plainDecDB`: word `x = r + 2^16·lane`, `lane < 64`), `idxDB`, `plainDecDB_idxDB`, `den_plainW₀B`,
  `hholdDB`, **`openSpecDB`**.
* `ballDB`, `ballDB_append`, `candsDB`, `pinnedDB`, `ballDB_card` (`≤ 995`), **`IDB`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal

/-- The level-0 point padded to the 22 stack variables. -/
def padDB (y : List E2) : List E2 := List.ofFn fun i : Fin 22 ↦ y.getD i 0

/-- **The batched claim's weight at shape B's level 0**: `Φ(y) = cl(y[6..22) ++ y[..6))` (the lane bits are the stack
index's top six bits). -/
noncomputable def plainW₀B (cl : (List E2 → E2) × E2) : WtE.Wt (0 + 6) :=
  (16, fun y ↦ cl.1 ((padDB y).drop 6 ++ (padDB y).take 6))

noncomputable def w₀B (cl : StackClaim6) : WtE.Wt (0 + 6) :=
  plainW₀B cl

/-- **The shape-B opening program** of a batched claim: the slack ladder (threshold groups, two OOD points per
level, final-level bind `.B` after `readFs`). -/
noncomputable def whirPB (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladPS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2

theorem ladB_word : Lvm6.Subfield32.Deployed.ladB.word = wordE true 0 (0 + 6) 23 := rfl

theorem ladB_ok' : LadOKS Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.Deployed.ladB (745553 - 6) := Lvm6.Subfield32.Deployed.ladB_ok

/-- **The stack a shape-B level-0 tuple decodes to**: word `x = r + 2^16·lane` is the `K` part of
`lowMsg_16(U_lane)(r)` (bits `0..15` of `x` are `r`, bits `16..21` the lane). -/
noncomputable def plainDecDB (U : Tup E2 (0 + 6)) : Stack := fun x ↦
  (lowMsgF 16 (U fun i ↦ x.testBit (16 + i)) fun i ↦ x.testBit i).re

noncomputable def decDB (U : Tup E2 (0 + 6)) : Stack :=
  plainDecDB U

/-- **The level-0 ball at shape B** of a history. -/
def ballDB (h : List Ev) : Set Stack :=
  {q | q ∈ ballS Lvm6.Subfield32.Deployed.ladB decDB (745553 - 6) h}

theorem eqPt_rotB (b p : List E2) (hb : b.length = 22) (hp : p.length = 22) :
    eqPt b (p.drop 6 ++ p.take 6) = eqPt (b.drop 16 ++ b.take 16) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 16 b]
  conv_rhs => rw [← List.take_append_drop 6 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem padDB_eq_padN (y : List E2) : padDB y = padN 22 y := rfl

/-- **A multiaffine claim on 22 variables gives a multiaffine level-0 table** (`wokE 16 6`'s `MA`). -/
theorem MA_plainW₀B (cl : StackClaim6) (hcl : cl.Multiaffine 22) : MA 22 (plainW₀B cl).2 := by
  have hfun : (plainW₀B cl).2 = fun y ↦ ∑ x : Fin (2 ^ 22), cl.1 (boolPt 22 x) *
      eqPt ((boolPt 22 x).drop 16 ++ (boolPt 22 x).take 16) (padN 22 y) := by
    funext y
    show cl.1 ((padDB y).drop 6 ++ (padDB y).take 6) = _
    have hl : ((padDB y).drop 6 ++ (padDB y).take 6).length = 22 := by simp [padDB]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rotB _ _ (by simp [boolPt]) (by simp [padDB]), padDB_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen : ((boolPt 22 x).drop 16 ++ (boolPt 22 x).take 16).length = 22 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 22 x).drop 16 ++ (boolPt 22 x).take 16)
  rwa [hlen] at this

theorem MA_w₀B (cl : StackClaim6) (hcl : cl.Multiaffine 22) : MA 22 (w₀B cl).2 :=
  MA_plainW₀B cl hcl

noncomputable def idxDB : (Fin (0 + 6) → Bool) × (Fin 16 → Bool) ≃ Fin (2 ^ 22) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 22)

theorem testBit_idxDB (p : (Fin (0 + 6) → Bool) × (Fin 16 → Bool)) (i : Fin 22) :
    (idxDB p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idxDB, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 16) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_idxDB (p : (Fin (0 + 6) → Bool) × (Fin 16 → Bool)) :
    boolPt 22 (idxDB p) = bl p.2 ++ bl p.1 := by
  rw [Lvm6.Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxDB]
  refine Fin.addCases (m := 16) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem plainDecDB_idxDB (U : Tup E2 (0 + 6)) (p : (Fin (0 + 6) → Bool) × (Fin 16 → Bool)) :
    plainDecDB U (idxDB p) = (lowMsgF 16 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 6) ↦ (idxDB p : ℕ).testBit (16 + i)) = p.1 := by
    funext i
    have := testBit_idxDB p (Fin.natAdd 16 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 16 ↦ (idxDB p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idxDB p (Fin.castAdd 6 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 16 (U fun i ↦ (idxDB p : ℕ).testBit (16 + i)) fun i ↦ (idxDB p : ℕ).testBit i).re = _
  rw [e1, e2]

theorem den_plainW₀B (cl : StackClaim6) (U : Tup E2 (0 + 6)) :
    WtE.den (plainW₀B cl) U = ∑ u : Fin (0 + 6) → Bool, ∑ c : Fin 16 → Bool,
      cl.1 ((bl u ++ bl c).drop 6 ++ (bl u ++ bl c).take 6) * lowMsgF 16 (U u) c := by
  show denE (m := 0 + 6) 16 (plainW₀B cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp : padDB (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padDB, bl]) fun i h1 h2 ↦ by
      simp only [padDB, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [plainW₀B, hp]

/-- The word of commitment `0` at height 23 reads `K` values. -/
theorem wordE_im22B (cs : List (ℕ × ℕ × Word)) (u : Fin (0 + 6) → Bool) (p : Fin (2 ^ 23)) :
    (wordE true 0 (0 + 6) 23 cs u p).im = 0 := by
  unfold wordE
  split
  · simp [laneVal, QuadraticAlgebra.algebraMap_im]
  · rfl

/-- A shape B ball tuple's lanes have `K` coefficients. -/
theorem lane_lifts22B (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 16 - 1 + 6) U)
    (hag : 745553 - 6 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (u : Fin (0 + 6) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 23) ↦ Lvm6.Subfield32.point p) (fun p q hpq ↦ ?_)
    (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 23 (by norm_num) x = algebraMap K E2 (Lvm6.Subfield32.point x) from rfl] at this
    rw [this, wordE_im22B]

/-- On the shape B ball, the decoding is exact. -/
theorem algebraMap_re_lowMsgF22B (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 16 - 1 + 6) U)
    (hag : 745553 - 6 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (u : Fin (0 + 6) → Bool) (c : Fin 16 → Bool) :
    algebraMap K E2 (lowMsgF 16 (U u) c).re = lowMsgF 16 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts22B cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- **On the shape B ball the weight `plainW₀B cl` is the claim.** -/
theorem plainHoldDB (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 16 - 1 + 6) U)
    (hag : 745553 - 6 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (hW : WtE.den (plainW₀B cl) U = cl.2) : cl.Holds 22 (plainDecDB U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_plainW₀B, ← idxDB.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 6 := by simp [bl]
  rw [boolPt_idxDB, plainDecDB_idxDB, algebraMap_re_lowMsgF22B cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

theorem hholdDB (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 16 - 1 + 6) U)
    (hag : 745553 - 6 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (hW : WtE.den (w₀B cl) U = cl.2) : cl.Holds 22 (decDB U) :=
  plainHoldDB cl cs U hU hag hW

/-- **The final shape's opening in S's `stackedSpec` form** (`I.ball := ballDB`, `εIB = 2047·2^-139`). -/
theorem openSpecDB (cl : StackClaim6) (hma : MA 22 (w₀B cl).2) :
    Nonempty (Spec (whirPB cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
      (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn 0 0) :=
  openSpecLS (I := chalE2T) Lvm6.Subfield32.Deployed.ladB (745553 - 6) ladB_ok' decDB (fun q ↦ cl.Holds 22 q) (w₀B cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW

/-- **Adaptive MCHG-Merkle opening spec** for `whirPB cl` (`εIB = 2023·2^-139`, `A_eff = A_end + ΔA`). -/
theorem openASpecDB (cl : StackClaim6) (hma : MA 22 (w₀B cl).2) :
    Nonempty (ASpec (whirPB cl)
      (fun h ↦ (commits h).length = 1 ∧ (∃ wd0 Wc, (commits h)[0]? = some (23, wd0, Wc)) ∧
        Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
      (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn) :=
  openASpecLS Lvm6.Subfield32.Deployed.ladB 23 (745553 - 6) ladB_ok_mchg decDB (fun q ↦ cl.Holds 22 q) (w₀B cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW

/-! ## The seam -/

/-- The shape B ball depends only on the first commitment. -/
theorem ballDB_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballDB (h ++ l) = ballDB h := by
  have hw : wordE true 0 (0 + 6) 23 (commits (h ++ l)) = wordE true 0 (0 + 6) 23 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ballS Lvm6.Subfield32.Deployed.ladB decDB _ (h ++ l) = ballS Lvm6.Subfield32.Deployed.ladB decDB _ h
  unfold ballS
  simp only [ladB_word, hw]

/-- **The candidates at shape B**: ball members satisfying both OOD claims of the history (two points, `M = 22`). -/
def candsDB (h : List Ev) : Set Stack :=
  {q | q ∈ ballDB h ∧ (claim0B h).Holds 22 q ∧ (claim1B h).Holds 22 q}

/-- **The pin at shape B**: the OOD answer is in the history and at most one candidate. -/
def pinnedDB (h : List Ev) : Prop := HasOodB h ∧ (candsDB h).Subsingleton

/-- The shape B candidates are fixed once the OOD answer is in. -/
theorem candsDB_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : candsDB (h ++ l) = candsDB h := by
  unfold candsDB
  rw [ballDB_append hp.1, claim0B_append hp, claim1B_append hp]

/-- The shape B ball as the decoded Johnson list. -/
theorem ballDB_eq (h : List Ev) : ballDB h = decDB '' ↑(tupleList (domE 23 (by norm_num))
    (wordE true 0 (0 + 6) 23 (commits h)) (745553 - 6) (2 ^ 16 - 1 + 6)) := by
  show decDB '' {U : Tup E2 (0 + 6) | DegLE (2 ^ 16 - 1 + 6) U ∧
    745553 - 6 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 (commits h))).card} = _
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]

/-- **The list bound** `L₀ = 944`. -/
theorem ballDB_card (h : List Ev) : (ballDB h).Finite ∧ (ballDB h).ncard ≤ 944 := by
  rw [ballDB_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- **The candidate seam at shape B (`L₀ = 944`).** -/
noncomputable def IDB : OpeningIface where
  cands := candsDB
  pinned := pinnedDB
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsDB_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballDB
  L₀ := 944
  ball_card h _ := ballDB_card h
  ball_append h l hp := ballDB_append hp.1.1 l
  cands_append h l hp := candsDB_append hp.1 l
  cands_sub _ _ hq := hq.1

end Lvm6.Subfield32.Deployed

end

-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`): the extractor's facts of shape B's opening (`GWB cl h`, `openGood_B`)
-- and its operations (`opsDB`, `whirPB_follows_opsDB`, `opsDB_eq`, `whirPB_follows`) over `ladPS` and `openPartB P17B`.

/-!
# The opening's facts at shape B (`CONV-CROWN-24`)

* **`GWB cl h`**, **`openGood_B`** (via `ladSpecUS`, at `1,056,552 − 6`).
* `follows_grpT`, `follows_roundPT`, `follows_roundsPT`, `tailOps2`, `follows_tailP2`.
* `opsDB` (3 levels: L0/L1 folds 6/4 with next row widths 32/32 and `ko = 15/11`, `kq = 5/3`; L2 final
  fold 4 with 260 scalars + `.smp` bind + 3 draws + `opn 2`, `tail = 0`), **`whirPB_follows_opsDB`**,
  **`opsDB_eq`**, **`whirPB_follows`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Lvm6.Subfield32.Whir
open scoped ENNReal

/-- **The extractor's facts at shape B, at a given claim.** -/
def GWB (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧ (whirPB cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSemS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2 (745553 - 6) (commits h) (h.drop N₀)

/-- **Shape B's opening carries its facts**: from one commitment, `whirPB cl` accepts only on histories with
`GWB cl`, each group's escape at most `εIB = 2047·2^-139`. -/
theorem openGood_B (cl : StackClaim6) : Nonempty (Spec (whirPB cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWB cl h) Lvm6.Params17BS.εIB_enn 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b, ((commits h₀).length = Lvm6.Subfield32.Deployed.ladB.i + 1 ∧ h₀.length = N) →
      (whirPB cl).Reach h₀ l → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecUS (I := chalE2T) Lvm6.Subfield32.Deployed.ladB (745553 - 6) ladB_ok' (w₀B cl) cl.2 N).mono (fun _ hp ↦ hp)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧
      (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-- **Adaptive MCHG-Merkle unconditional opening spec**: from one height-26 commitment, `whirPB cl` accepts
only on histories with `GWB cl`, at `εIB = 2023·2^-139`. -/
theorem openGoodA_B (cl : StackClaim6) : Nonempty (ASpec (whirPB cl)
    (fun h ↦ (commits h).length = 1 ∧ ∃ wd0 Wc, (commits h)[0]? = some (23, wd0, Wc))
    (fun b h ↦ b = true → GWB cl h) Lvm6.Params17BS.εIB_enn) := by
  refine ⟨ASpec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ σs₀ l σs b,
      ((commits h₀).length = Lvm6.Subfield32.Deployed.ladB.i + 1 ∧
        (∃ wd0 Wc, (commits h₀)[Lvm6.Subfield32.Deployed.ladB.i]? = some (23, wd0, Wc)) ∧ h₀.length = N) →
      AReach (whirPB cl) h₀ σs₀ l σs → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ _ l _ b hp _ ha ↦ by
      refine ⟨by rw [← hp.2.2]; simpa using ha, ?_⟩
      have hi : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
      rw [← hp.2.2]; simpa [hi] using hp.1
  exact (((ladASpecUS Lvm6.Subfield32.Deployed.ladB 23 (745553 - 6) ladB_ok_mchg (w₀B cl) cl.2 N).mono
    (fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl).traceAnd
    (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1)
    (fun h₀ σs₀ l σs b hp hr ha ↦ hR h₀ σs₀ l σs b ⟨hp.1.1, hp.1.2, hp.2⟩ hr ha)).mono
    (fun _ hp ↦ hp) (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl

/-! ## The threshold pieces follow their operations -/

theorem follows_grpT (T k : ℕ) : Follows (chalE2T.grpT T k) (.rd :: List.replicate (k + 1) .smp) := by
  refine ⟨rfl, fun _ ↦ ⟨rfl, fun c ↦ ?_⟩⟩
  show Follows (if powOKT T c then _ else _) _
  split
  · simpa using follows_drawN (f := fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o := []) (fun _ ↦ rfl) k
  · trivial

theorem follows_roundPT (T : ℕ) : Follows (roundPT chalE2T T) roundOps := by
  unfold roundPT roundOps
  rw [show List.replicate 4 Op.rd ++ (Op.rd :: List.replicate 2 Op.smp) =
    [Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ((Op.rd :: List.replicate (1 + 1) Op.smp) ++
      [])))) by rfl]
  exact Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
    Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
      Follows.bind' (follows_grpT T 1) fun _ ↦ rfl

theorem follows_roundsPT (T : ℕ) : ∀ j, Follows (roundsPT chalE2T T j) ((List.replicate j roundOps).flatten)
  | 0 => rfl
  | j + 1 => by
    rw [List.replicate_succ, List.flatten_cons, ← List.append_nil (List.flatten _)]
    exact Follows.bind' (follows_roundPT T) fun _ ↦ Follows.bind' (follows_roundsPT T j) fun _ ↦ rfl

/-- The operations of a level's interface with two OOD points: the high part, the commitment, the bind, the pair
group (`2(ko + 1)` draws), both values, the query group, the openings. -/
def tailOps2 (nh ht wd ko kq i : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp) ++
    ([.rd] ++ ([.rd] ++ (((.rd :: List.replicate (kq + 1 + 1) .smp) ++ ([.opn i] ++ [])) ++ ([.rd] ++ ([] ++ []))))))))

theorem follows_tailP2 {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i TO TQ : ℕ) (vals) :
    Follows (tailP2 L chalE2T ht wd i TO TQ vals) (tailOps2 L.nh ht wd L.ko L.kq i) := by
  unfold tailP2 tailOps2
  exact Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
        Follows.bind' (Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl) fun _ ↦
          Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_ite (fun _ ↦ rfl) (fun _ ↦ trivial)) fun _ ↦ rfl

/-- **A mid level in `ladPS`** follows its rounds, its two-point interface and the rest. -/
theorem follows_ladPS_mid {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') (rest : LadS E2 WtE n' ℓ')
    (os : List Op) (hrest : ∀ w σ, Follows (ladPS WtE chalE2T rest w σ) os) (w : WtE.Wt (0 + ℓ))
    (σ : E2) : Follows (ladPS WtE chalE2T (.mid M rest) w σ) ((List.replicate ℓ roundOps).flatten ++
      (tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i ++ os)) :=
  Follows.bind' (follows_roundsPT M.Tf ℓ) fun _ ↦ Follows.bind' (follows_tailP2 _ _ _ _ _ _ _)
    fun _ ↦ hrest _ _

/-- **A final level `finEOfIS` in `ladPS`** follows its rounds, `2^κ + ℓ` scalars, bind `.smp`, position group,
openings, and direct terminal check (`tail = 0`, 0 rounds). -/
theorem follows_ladPS_finEIS (TF TQ b : ℕ) (pl : PLv) (i κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (w : WtE.Wt (0 + ℓ)) (σ : E2) :
    Follows (ladPS WtE chalE2T (.fin (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ([.smp] ++ ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ []))))) :=
  Follows.bind' (follows_roundsPT TF ℓ) fun _ ↦ Follows.bind' (follows_readFs (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' (o₁ := [Op.smp]) (show Follows chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩) fun _ ↦
    Follows.bind' (follows_grpT TQ kq) fun _ ↦ Follows.bind' (o₁ := [Op.opn i])
      (show Follows (VerifierProgram.queryOpenings i _) [Op.opn i] from ⟨rfl, fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ (rfl : Follows (chkDirect _ _ _ _) []))
        (fun _ ↦ (trivial : Follows (VerifierProgram.fail : VerifierProgram Bool) _))

theorem follows_ladPS_finB (w : WtE.Wt (0 + 4)) (σ : E2) :
    Follows (ladPS WtE chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) ((List.replicate 4 roundOps).flatten ++
      (List.replicate (2 ^ 8 + 4) .rd ++ ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ []))))) :=
  follows_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- **The opening's operations at shape B (`081-43L-23`)** (3 levels, folds 6/4/4, next heights 25/23, next widths
32/32, the pair OOD groups, bind `.smp` after 260 final scalars, direct terminal check `tail = 0`). -/
def opsDB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps2 6 22 32 15 5 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps2 4 21 32 11 4 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 8 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ []))))))))

/-- `whirPB cl` follows `opsDB`. -/
theorem whirPB_follows_opsDB (cl : (List E2 → E2) × E2) : Follows (whirPB cl) opsDB :=
  follows_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ _ (fun _ _ ↦ follows_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ _ (fun _ _ ↦
    follows_ladPS_finB _ _) _ _) _ _

/-- The schedule's opening part at shape B is `opsDB`. -/
theorem opsDB_eq : opsOf (levsB P17B) (openPartB P17B) = opsDB := by decide +kernel

/-- **Shape B's opening follows §6.6 of the schedule.** -/
theorem whirPB_follows (cl : (List E2 → E2) × E2) :
    Follows (whirPB cl) (opsOf (levsB P17B) (openPartB P17B)) := by
  rw [opsDB_eq]
  exact whirPB_follows_opsDB cl

end Lvm6.Subfield32.Deployed
