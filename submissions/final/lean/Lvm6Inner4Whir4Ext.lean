-- Milestone B3-4b (Module 5): 2-level 4-ary `lv = 6` WHIR opening (`openSpec4Leaf`, `openSpec4Pure`),
-- 2-OOD commit (`commitSpec4`), 1-slice ring (`ringSpec4`), 3-mode `progInner4` doom-calculus
-- specification (`specInner4`), 4-ary FS transcript forest & interactive potential (`μI_inner4` at
-- `ε4 = 1895 * 2^-139`, simultaneously valid for `logCap = 2^96` & `2^120`), and concrete fast executable
-- verifier twins (`fLeaf4Concrete`, `fPure4Concrete`) with `Twin4 Eq` refinement proofs!
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import PackedBundle0259
import PackedBundle0200
import PackedBundle0183

import PackedBundle0202
import PackedBundle0197
import PackedBundle0183Part1
import PackedBundle0214Part1

import PackedBundle0204
import PackedBundle0124

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Whir4Ext

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

/-! ## 1. Unified Error Budget (`ε4_nn`, `ε4`) & Level-0 `M = 21` 4-ary Opening (`openSpec4`) -/

/-- Unified interactive per-query error cap (`1895 * 2^-139`), simultaneously valid at `2^96` & `2^120`. -/
noncomputable def ε4_nn : ℝ≥0 := (epsIBNum4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139

/-- `ε4_nn` in `ℝ≥0∞`, matching `profile4_120.εIB_enn`. -/
noncomputable abbrev ε4 : ℝ≥0∞ := profile4_120.εIB_enn

theorem ε4_coe : (ε4_nn : ℝ≥0∞) = ε4 := by
  simp [ε4_nn, ε4, LogCapProfile.εIB_enn, profile4_120, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_inv, ENNReal.inv_pow]

theorem ε4_lt_one : ε4 < 1 := profile4_120.εIB_lt_one_of_ledger profile4_120_ledger_ok

theorem ε4_nn_lt_one : ε4_nn < 1 := by
  unfold ε4_nn epsIBNum4_120
  rw [← NNReal.coe_lt_coe]; push_cast; norm_num

theorem ε4_le_120 : ε4_nn ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold ε4_nn; gcongr; exact_mod_cast Nat.le_succ _

theorem ε4_le_96 : ε4_nn ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold ε4_nn; gcongr; exact_mod_cast (by decide : epsIBNum4_120 ≤ epsIBNum4_96 + 1)

theorem εS_le_ε4 : Lvm.ASM.εS ≤ ε4 := by
  unfold Lvm.ASM.εS ε4 LogCapProfile.εIB_enn profile4_120 epsIBNum4_120
  have h1 : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 = (25 * 64 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139 := by
    have h6 : (64 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 6 = 1 := by
      rw [show (64 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 6 by norm_num, two_pow_mul_inv_pow]
    calc (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133
        = 25 * ((64 * (2 : ℝ≥0∞)⁻¹ ^ 6) * (2 : ℝ≥0∞)⁻¹ ^ 133) := by rw [h6, one_mul]
      _ = (25 * 64) * (2 : ℝ≥0∞)⁻¹ ^ 139 := by ring
  rw [h1]
  have hle : (25 * 64 : ℝ≥0∞) ≤ (1895 : ℕ) := by norm_num
  gcongr

/-- Johnson list ceiling `L0_4` for `M = 21` (`N = 2^22`, `A = 264080 - 7`, `d = 2^14 - 1 + 7`). -/
def L0_4 : ℕ := Lvm6.Params17B.jl (2 ^ 22) (264080 - 7) (2 ^ 14 - 1 + 7)

/-- Decode a level-0 `M = 21` 4-ary tuple (`κ = 14`, `ℓ = 7`, `128` lanes) to a `Stack`:
word `x = r + 2^14 * slot` is `(lowMsgF 14 (U slot) r).re`. -/
noncomputable def dec4 (U : Tup E2 (0 + 7)) : Stack := fun x =>
  (lowMsgF 14 (U fun i => x.testBit (14 + i)) fun i => x.testBit i).re

/-- Level-0 decoded ball for a commitment list `cs` and full 64-bit `K` lane reader `laneFn`. -/
noncomputable def ballC4 (laneFn : List K → ℕ → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Set Stack :=
  dec4 '' ↑(tupleList (domE 22 (by norm_num))
    (word4K laneFn 0 7 22 cs) (264080 - 7) (2 ^ 14 - 1 + 7))

/-- Level-0 decoded ball of a history `h`. -/
noncomputable def ball4 (laneFn : List K → ℕ → E2) (h : List Ev) : Set Stack :=
  ballC4 laneFn (commits h)

theorem ballC4_finite (laneFn : List K → ℕ → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballC4 laneFn cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballC4_card (laneFn : List K → ℕ → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballC4_finite laneFn cs).toFinset.card ≤ L0_4 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballC4_finite laneFn cs)]
  unfold ballC4 L0_4
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_tupleList_le_jl _ _ _ _ (by decide)

theorem ball4_card (laneFn : List K → ℕ → E2) (h : List Ev) :
    (ball4 laneFn h).Finite ∧ (ball4 laneFn h).ncard ≤ L0_4 := by
  refine ⟨ballC4_finite laneFn (commits h), ?_⟩
  rw [ball4, Set.ncard_eq_toFinset_card _ (ballC4_finite laneFn (commits h))]
  exact ballC4_card laneFn (commits h)

theorem ball4_append (laneFn : List K → ℕ → E2) {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ball4 laneFn (h ++ l) = ball4 laneFn h := by
  have hw : word4K laneFn 0 7 22 (commits (h ++ l)) = word4K laneFn 0 7 22 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [word4K]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  unfold ball4 ballC4
  rw [hw]

theorem lane_lifts4 {laneFn : List K → ℕ → E2}
    (him : ∀ cs u p, (word4K laneFn 0 7 22 cs u p).im = 0)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 14 - 1 + 7) U)
    (hag : 264080 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K laneFn 0 7 22 cs)).card)
    (u : Fin (0 + 7) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 22) => K.ofBits p) (fun p q hpq => ?_)
    (agree (domE 22 (by norm_num)) U (word4K laneFn 0 7 22 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx => ?_) j
  · exact (domE 22 (by norm_num)).injective (congrArg (algebraMap K E2) hpq)
  · rw [mem_agree] at hx
    have hux := hx u
    rw [show domE 22 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at hux
    rw [hux, him]

theorem algebraMap_re_lowMsgF4 {laneFn : List K → ℕ → E2}
    (him : ∀ cs u p, (word4K laneFn 0 7 22 cs u p).im = 0)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 14 - 1 + 7) U)
    (hag : 264080 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K laneFn 0 7 22 cs)).card)
    (u : Fin (0 + 7) → Bool) (c : Fin 14 → Bool) :
    algebraMap K E2 (lowMsgF 14 (U u) c).re = lowMsgF 14 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts4 him cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- Stack index equivalence for `M = 21 = 14 + 7`. -/
noncomputable def idx4 : (Fin (0 + 7) → Bool) × (Fin 14 → Bool) ≃ Fin (2 ^ 21) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 21)

theorem testBit_idx4 (p : (Fin (0 + 7) → Bool) × (Fin 14 → Bool)) (i : Fin 21) :
    (idx4 p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idx4, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 14) (n := 7) (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_idx4 (p : (Fin (0 + 7) → Bool) × (Fin 14 → Bool)) :
    boolPt 21 (idx4 p) = bl p.2 ++ bl p.1 := by
  rw [Lvm6.Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1; funext i
  rw [testBit_idx4]
  refine Fin.addCases (m := 14) (n := 7) (fun a => ?_) (fun b => ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem dec4_idx4 (U : Tup E2 (0 + 7)) (p : (Fin (0 + 7) → Bool) × (Fin 14 → Bool)) :
    dec4 U (idx4 p) = (lowMsgF 14 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 7) => (idx4 p : ℕ).testBit (14 + i)) = p.1 := by
    funext i
    have := testBit_idx4 p (Fin.natAdd 14 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 14 => (idx4 p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idx4 p (Fin.castAdd 7 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 14 (U fun i => (idx4 p : ℕ).testBit (14 + i)) fun i => (idx4 p : ℕ).testBit i).re = _
  rw [e1, e2]

/-- Level-0 WHIR weight for a `M = 21` `StackClaim6` (first `7` vars = L0 fold lanes, next `14` = message). -/
def w₀4 (cl : StackClaim6) : WtE.Wt (0 + 7) :=
  ⟨14, fun y => cl.1 ((padN 21 y).drop 7 ++ (padN 21 y).take 7)⟩

theorem eqPt_rot21 (b p : List E2) (hb : b.length = 21) (hp : p.length = 21) :
    eqPt b (p.drop 7 ++ p.take 7) = eqPt (b.drop 14 ++ b.take 14) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 14 b]
  conv_rhs => rw [← List.take_append_drop 7 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem MA_w₀4 (cl : StackClaim6) (hcl : cl.Multiaffine 21) : MA 21 (w₀4 cl).2 := by
  have hfun : (w₀4 cl).2 = fun y => ∑ x : Fin (2 ^ 21), cl.1 (boolPt 21 x) *
      eqPt ((boolPt 21 x).drop 14 ++ (boolPt 21 x).take 14) (padN 21 y) := by
    funext y
    show cl.1 ((padN 21 y).drop 7 ++ (padN 21 y).take 7) = _
    have hl : ((padN 21 y).drop 7 ++ (padN 21 y).take 7).length = 21 := by simp [padN]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eqPt_rot21 _ _ (by simp [boolPt]) (by simp [padN])]
  rw [hfun]
  refine MA_sum _ _ fun x _ => MA_mul_const _ ?_
  have hlen : ((boolPt 21 x).drop 14 ++ (boolPt 21 x).take 14).length = 21 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 21 x).drop 14 ++ (boolPt 21 x).take 14)
  rwa [hlen] at this

theorem den_w₀4 (cl : StackClaim6) (U : Tup E2 (0 + 7)) :
    WtE.den (w₀4 cl) U = ∑ u : Fin (0 + 7) → Bool, ∑ c : Fin 14 → Bool,
      cl.1 ((bl u ++ bl c).drop 7 ++ (bl u ++ bl c).take 7) * lowMsgF 14 (U u) c := by
  show denE (m := 0 + 7) 14 (w₀4 cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  have hp : padN 21 (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padN, bl]) fun i h1 h2 => by
      simp only [padN, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [w₀4, hp]

theorem hhold4 {laneFn : List K → ℕ → E2}
    (him : ∀ cs u p, (word4K laneFn 0 7 22 cs u p).im = 0)
    (cl : StackClaim6) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 14 - 1 + 7) U)
    (hag : 264080 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K laneFn 0 7 22 cs)).card)
    (hW : WtE.den (w₀4 cl) U = cl.2) : cl.Holds 21 (dec4 U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_w₀4, ← idx4.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  have hlen : (bl u).length = 7 := by simp [bl]
  rw [boolPt_idx4, dec4_idx4, algebraMap_re_lowMsgF4 him cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

/-- Standard Cantor-basis (`Lvm6.Whir.domE`) mid-level folded opening values for full 64-bit `K` 4-ary leaves. -/
noncomputable def vals4KStd (laneFn : List K → ℕ → E2) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ}
    (rs : List (Rnd E2)) (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  Lvm6.Whir.foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool =>
    laneFn (Lvm6.Whir.rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- Standard Cantor-basis (`Lvm6.Whir.domE`) final-level folded opening values for `E2`-pair 4-ary leaves. -/
noncomputable def fv4KStd (laneFn : List K → ℕ → E2) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ}
    (rs : List (Rnd E2)) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  Lvm6.Whir.foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool =>
    laneFn (Lvm6.Whir.rowAt rows k) (bitsToNat v)) lane0

private theorem hread_vals4KStd (laneFn : List K → ℕ → E2) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k => (ps k : ℕ)) = some rows) (hi : List E2) :
    vals4KStd laneFn h ℓ κ hh rs hi ps rows = fun k =>
      foldsQ (domE h hh) ℓ rs (word4K laneFn i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := Lvm6.Whir.rowAt_of_answer hans k
  rw [vals4KStd, Lvm6.Whir.foldsQ_eq_foldRowE, hrow]
  congr 2; funext v; simp only [word4K, hc]; rfl

private theorem hread_fv4KStd (laneFn : List K → ℕ → E2) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k => (ps k : ℕ)) = some rows) :
    fv4KStd laneFn h ℓ hh rs ps rows = fun k =>
      foldsQ (domE h hh) ℓ rs (word4K laneFn i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := Lvm6.Whir.rowAt_of_answer hans k
  rw [fv4KStd, Lvm6.Whir.foldsQ_eq_foldRowE, hrow]
  congr 1; funext v; simp only [word4K, hc]; rfl

/-- Standard Cantor-basis (`Lvm6.Whir`) 2-OOD weight glue matching `ccGoLeaf4` & `ccGoPure4`'s `glueGW2`. -/
noncomputable def wGlueE2Std_2L (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y => w.2 y + o.lam * eqL o.z y + o.lam ^ 2 * eqL o.z' y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * colL (ko + 1) (o.ps k) y)

theorem den_wGlueE2Std_2L (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.den (wGlueE2Std_2L κ' ℓ' ko t h w o) =
      glued2 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z o.z'
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw; subst hw
  refine LinearMap.ext fun U => ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) +
    o.lam * mleEval o.z (keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * mleEval o.z' (keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le, mleEval_eq_sum, mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [wGlueE2Std_2L, add_mul, Finset.sum_mul]; ring_nf

theorem hglue_E2Std_2L {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut2 E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE2Std_2L κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 := MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL o.z))) (MA_mul_const _ (MA_eqL o.z')))
    (MA_sum _ _ fun k _ => MA_mul_const _ (MA_colL _ _))

/-- Standard Cantor-basis (`Lvm6.Whir`) level-0 `MidLvS` over full 64-bit `K` 4-ary leaves. -/
noncomputable def mid4KStd (laneFn : List K → ℕ → E2) (TF TO TQ TLam b wd' : ℕ) (pl : PLv)
    (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF; TO := TO; TQ := TQ; TLam := TLam
  nBind := 0; rowBind := fun _ => []; ht := h'; wd := wd'; i := 0; t₀ := 1
  par := parOfB b pl 0; A' := A'
  vals := vals4KStd laneFn h ℓ (ko + 1) hh
  wGlue := wGlueE2Std_2L κ' ℓ' ko t h
  word := word4K laneFn 0 (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- Standard Cantor-basis (`Lvm6.Whir`) level-1 `FinLvS` over `E2` pairs (`lane4E2`) with `chkE 2 9`. -/
noncomputable def fin4KStd (TF TQ b : ℕ) (pl : PLv) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf := TF; Tq := TQ; i := 1; t₀ := 1
  par := parOfB b pl 1
  fv := fv4KStd lane4E2 h ℓ hh
  chk := chkE 2 κ
  word := word4K lane4E2 1 (0 + ℓ) h
  WOK := wokE κ ℓ

/-- Standard Cantor-basis `Leaf4` level-0 ladder (`L0 = 768 B Tree96`). -/
noncomputable def midLeaf4Std : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5 :=
  mid4KStd lane4KTree96 (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    whir4_leaf_static449.levels 13 7 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Standard Cantor-basis `Pure4` level-0 ladder (`L0 = 784 B 98-lane`). -/
noncomputable def midPure4Std : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5 :=
  mid4KStd (lane4KContig 98) (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    whir4_pure_static449.levels 13 7 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Standard Cantor-basis level-1 final ladder (`L1 = 512 B`, `chkE 2 9`). -/
noncomputable def finLeaf4Std : FinLvS E2 WtE (2 ^ 20) 5 :=
  fin4KStd (2 ^ 48) (2 ^ 44) foldNeedInner4
    whir4_leaf_static449.levels 9 5 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem eOod2T_congr {n n' m' : ℕ} {L₁ L₂ : TailIface E2 n n' m'} {T Lst : ℕ}
    (hδ : L₁.δ = L₂.δ) : eOod2T L₁ T Lst = eOod2T L₂ T Lst := by
  simp only [eOod2T, hδ]

private theorem ePosT_congr {n n' m' : ℕ} {L₁ L₂ : TailIface E2 n n' m'} {T A : ℕ}
    (ht : L₁.t = L₂.t) : ePosT L₁ T A = ePosT L₂ T A := by
  simp only [ePosT, ht]

private theorem eLamT_congr {n n' m' : ℕ} {L₁ L₂ : TailIface E2 n n' m'} {T Lst : ℕ}
    (ht : L₁.t = L₂.t) : eLamT L₁ T Lst = eLamT L₂ T Lst := by
  simp only [eLamT, ht]

private theorem eFinT_congr {n : ℕ} {F₁ F₂ : FinIface E2 n} {T A : ℕ}
    (ht : F₁.t = F₂.t) : eFinT F₁ T A = eFinT F₂ T A := by
  simp only [eFinT, ht]

private theorem midOKS_transfer {WI₁ WI₂ : WtIface E2} {n ℓ n' ℓ' a i' d' : ℕ}
    {dom₁' dom₂' : Fin n' ↪ E2} {WOK₁' : WI₁.Wt (0 + ℓ') → Prop} {WOK₂' : WI₂.Wt (0 + ℓ') → Prop}
    {M₁ : MidLvS E2 WI₁ n ℓ n' ℓ'} {M₂ : MidLvS E2 WI₂ n ℓ n' ℓ'}
    (base : MidOKS ε4 M₁ a i' dom₁' d' WOK₁')
    (hTf : M₂.Tf = M₁.Tf) (hTO : M₂.TO = M₁.TO) (hTQ : M₂.TQ = M₁.TQ) (hTLam : M₂.TLam = M₁.TLam)
    (ht₀ : M₂.t₀ = M₁.t₀) (hpar : M₂.par = M₁.par) (hA' : M₂.A' = M₁.A')
    (hd : M₂.L.d = M₁.L.d) (hd' : M₂.L.d' = M₁.L.d') (hδ : M₂.L.δ = M₁.L.δ) (ht : M₂.L.t = M₁.L.t)
    (hi' : i' = M₂.i + 1) (hdom' : dom₂' = M₂.L.dom') (hd'2 : d' = M₂.L.d')
    (hstab : ∀ cs c, cs.length = M₂.i + 1 → M₂.word (cs ++ [c]) = M₂.word cs)
    (hread : ∀ rs h, (commits h).length = M₂.i + 2 → ∀ ps rows,
      answer h M₂.i (List.ofFn fun k => (ps k : ℕ)) = some rows → ∀ hi,
        M₂.vals rs hi ps rows = fun k => foldsQ M₂.L.dom ℓ rs (M₂.word (commits h)) lane0 (ps k) -
          (M₂.L.hp hi lane0).eval (M₂.L.dom (ps k)))
    (hWH : ∀ w, M₂.WOK w → ∀ rs hi, WI₂.den (wFolds WI₂ ℓ rs w) (M₂.L.hp hi) = 0)
    (hglue : ∀ w, M₂.WOK w → ∀ rs (o : TailOut2 E2 M₂.L.ko M₂.L.t n), WOK₂' (M₂.wGlue (wFolds WI₂ ℓ rs w) o))
    (den_wGlue : ∀ w, M₂.WOK w → ∀ rs (o : TailOut2 E2 M₂.L.ko M₂.L.t n),
      WI₂.den (M₂.wGlue (wFolds WI₂ ℓ rs w) o) = glued2 M₂.L (WI₂.den (wFolds WI₂ ℓ rs w)) o.z o.z' o.lam o.ps) :
    MidOKS ε4 M₂ a i' dom₂' d' WOK₂' :=
  { hTf := hTf ▸ base.hTf, hTO := hTO ▸ base.hTO, hTQ := hTQ ▸ base.hTQ, hTLam := hTLam ▸ base.hTLam
    hpar := by rw [ht₀, hpar, hd]; exact base.hpar
    he := by rw [ht₀, hTf, hpar]; exact base.he
    heT := by rw [ht₀, hTf, hpar]; exact base.heT
    hchain := by rw [ht₀, hpar]; exact base.hchain
    ha := by rw [ht₀, hpar]; exact base.ha
    hstab := hstab, hread := hread
    hgap := by rw [hd', hA']; exact base.hgap
    heO := by rw [hTO, hA', hd', eOod2T_congr hδ]; exact base.heO
    heOT := by rw [hTO, hA', hd', eOod2T_congr hδ]; exact base.heOT
    heP := by rw [hTQ, ht₀, hpar, ePosT_congr ht]; exact base.heP
    hePT := by rw [hTQ, ht₀, hpar, ePosT_congr ht]; exact base.hePT
    heL := by rw [hTLam, hA', hd', eLamT_congr ht]; exact base.heL
    heLT := by rw [hTLam, hA', hd', eLamT_congr ht]; exact base.heLT
    hi' := hi', hdom' := hdom', hd' := hd'2
    hWH := hWH, hglue := hglue, den_wGlue := den_wGlue }

private theorem finOKS_transfer {WI₁ WI₂ : WtIface E2} {n ℓ a : ℕ}
    {V₁ : FinLvS E2 WI₁ n ℓ} {V₂ : FinLvS E2 WI₂ n ℓ}
    (base : FinOKS ε4 V₁ a)
    (hTf : V₂.Tf = V₁.Tf) (hTq : V₂.Tq = V₁.Tq) (ht₀ : V₂.t₀ = V₁.t₀) (hpar : V₂.par = V₁.par)
    (hd : V₂.Fv.d = V₁.Fv.d) (ht : V₂.Fv.t = V₁.Fv.t)
    (hread : ∀ h, (commits h).length = V₂.i + 1 → ∀ rs ps rows,
      answer h V₂.i (List.ofFn fun k => (ps k : ℕ)) = some rows →
        V₂.fv rs ps rows = fun k => foldsQ V₂.Fv.dom ℓ rs (V₂.word (commits h)) lane0 (ps k))
    (hchk : ∀ w σ, V₂.WOK w → ∀ rs s, Nonempty (Spec (V₂.chk (wFolds WI₂ ℓ rs w)
      (foldsC ℓ rs σ) s) (fun _ => WI₂.den (wFolds WI₂ ℓ rs w) (V₂.Fv.fpoly s) ≠ foldsC ℓ rs σ)
      (fun b _ => b = false) ε4 0 0)) :
    FinOKS ε4 V₂ a :=
  { hTf := hTf ▸ base.hTf, hTq := hTq ▸ base.hTq
    hpar := by rw [ht₀, hpar, hd]; exact base.hpar
    he := by rw [ht₀, hTf, hpar]; exact base.he
    heT := by rw [ht₀, hTf, hpar]; exact base.heT
    hchain := by rw [ht₀, hpar]; exact base.hchain
    ha := by rw [ht₀, hpar]; exact base.ha
    hread := hread, hchk := hchk
    heF := by rw [hTq, ht₀, hpar, eFinT_congr ht]; exact base.heF
    heFT := by rw [hTq, ht₀, hpar, eFinT_congr ht]; exact base.heFT }

private theorem midLeaf4Std_ok_120 :
    MidOKS ε4 midLeaf4Std (264080 - 7) 1 (domE 20 (by norm_num)) (2 ^ 9 - 1 + 5) (wokE 9 5) :=
  midOKS_transfer ladLeaf4_t8_ok_120.1 rfl rfl rfl rfl rfl rfl rfl
    (Eq.refl 16390) (Eq.refl 516) (Eq.refl 14) (Eq.refl 27) rfl rfl rfl
    (fun cs c hl => word4K_append lane4KTree96 0 (0 + 7) 22 cs c hl)
    (fun rs h₀ _ ps rows hans hi => hread_vals4KStd lane4KTree96 0 22 7 14 (by norm_num) rs h₀ ps rows hans hi)
    (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
    (fun w hw rs o => hglue_E2Std_2L (by norm_num) w hw rs o)
    (fun w hw rs o =>
      den_wGlueE2Std_2L 13 7 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 7 rs w) (by rw [wFolds_fst]; exact hw.1) o)

private theorem midPure4Std_ok_120 :
    MidOKS ε4 midPure4Std (264080 - 7) 1 (domE 20 (by norm_num)) (2 ^ 9 - 1 + 5) (wokE 9 5) :=
  midOKS_transfer ladPure4_t7_ok_120.1 rfl rfl rfl rfl rfl rfl rfl
    (Eq.refl 16390) (Eq.refl 516) (Eq.refl 14) (Eq.refl 27) rfl rfl rfl
    (fun cs c hl => word4K_append (lane4KContig 98) 0 (0 + 7) 22 cs c hl)
    (fun rs h₀ _ ps rows hans hi => hread_vals4KStd (lane4KContig 98) 0 22 7 14 (by norm_num) rs h₀ ps rows hans hi)
    (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
    (fun w hw rs o => hglue_E2Std_2L (by norm_num) w hw rs o)
    (fun w hw rs o =>
      den_wGlueE2Std_2L 13 7 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 7 rs w) (by rw [wFolds_fst]; exact hw.1) o)

private theorem finLeaf4Std_ok_120 :
    FinOKS ε4 finLeaf4Std (24137 - 5) :=
  have heSum : eSum E2 2 ≤ ε4 := eSum2_le_profile (p := profile4_120) (by decide)
  have heSumLt : eSum E2 2 < 1 := heSum.trans_lt ε4_lt_one
  finOKS_transfer ladLeaf4_t8_ok_120.2 rfl rfl rfl rfl (Eq.refl 516) (Eq.refl 20)
    (fun h₀ _ rs ps rows hans => hread_fv4KStd lane4E2 1 20 5 (by norm_num) rs h₀ ps rows hans)
    (fun w σ hw rs s => hchk_E (by norm_num) (by decide) heSumLt heSum w hw σ rs s)

/-- Standard Cantor-basis 2-level 4-ary WHIR opening verifier program (`Lvm6.Whir.WtE`). -/
noncomputable def lad4PStd {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ')
    (w : WtE.Wt (0 + ℓ)) (σ : E2) : VerifierProgram Bool :=
  roundsPT chalE2T M.Tf ℓ >>= fun rs =>
  tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs) >>= fun o =>
  finPS WtE chalE2T V.Fv V.Tf V.Tq V.i ℓ' V.fv V.chk
    (M.wGlue (wFolds WtE ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)

/-- Doom-calculus soundness of standard Cantor-basis 2-level 4-ary `lad4PStd`. -/
noncomputable def lad4SpecStd {n ℓ n' ℓ' : ℕ} {εmax : ℝ≥0∞}
    (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ') (a : ℕ)
    (hM : MidOKS εmax M a V.i V.Fv.dom V.Fv.d V.WOK) (hV : FinOKS εmax V M.A')
    (hTO : M.TO = 2 ^ 64)
    (w : WtE.Wt (0 + ℓ)) (hw : M.WOK w) (σ : E2) :
    Spec (lad4PStd M V w σ)
      (fun h => (commits h).length = M.i + 1 ∧
        TViol M.L.dom (M.word (commits h)) (WtE.den w) σ a M.L.d (fun _ => True))
      (fun b _ => b = false) εmax 0 0 := by
  unfold lad4PStd
  refine ((roundsSpecJT (I := chalE2T) (dom := M.L.dom) (fun cs => cs.length = M.i + 1) M.Tf hM.hTf
    M.par ℓ M.t₀
    (fun s h1 h2 => hM.hpar s h1 h2) (fun s h1 h2 => hM.he s h1 h2) (fun s h1 h2 => hM.heT s h1 h2)
    (fun s h1 h2 => hM.hchain s h1 h2)
    M.word (WtE.den w) σ a hM.ha (fun _ _ => True)).mono (fun _ hp => hp) (fun _ _ hp => hp)
    le_rfl le_rfl le_rfl).bind' fun rs => ?_
  have heO : eOod2T M.L (2 ^ 64) (jl n' M.A' M.L.d') < 1 := hTO ▸ hM.heO
  have heOT : eOod2T M.L (2 ^ 64) (jl n' M.A' M.L.d') ≤ εmax := hTO ▸ hM.heOT
  refine ((tailSpecJ2_4ary M.L M.ht M.wd M.i M.TQ M.TLam hM.hTQ hM.hTLam (M.vals rs)
    (fun _ => True)
    (fun cs => foldsQ M.L.dom ℓ rs (M.word cs)) V.word
    (WtE.den (wFolds WtE ℓ rs w)) (fun hi => hM.hWH w hw rs hi)
    (foldsC ℓ rs σ) (aOut (fun s => (M.par s).A) a M.t₀ ℓ) M.A'
    (fun _ _ => True)
    (fun cs c hl _ => ⟨by rw [hM.hstab cs c hl], rfl, trivial⟩)
    (fun h hl _ ps rows hans hi => hM.hread rs h hl ps rows hans hi)
    hM.hgap heO heOT hM.heP hM.hePT hM.heL hM.heLT).mono
    (fun _ hp => ⟨hp.1, trivial, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ => pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ => trivial) U⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun o => ?_
  have hw' := hM.hglue w hw rs o
  refine (finSpecS (I := chalE2T) (WI := WtE) V.Fv V.Tf V.Tq V.i ℓ' V.t₀ hV.hTf hV.hTq
    V.par hV.hpar hV.he hV.heT hV.hchain V.fv V.chk V.word hV.hread
    (M.wGlue (wFolds WtE ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' hV.ha
    (fun rs' s => hV.hchk _ _ hw' rs' s) hV.heF hV.heFT).mono
    (fun _ hp => by
      obtain ⟨⟨hl, -⟩, hT⟩ := hp
      refine ⟨by rw [hl, hM.hi'], ?_⟩
      rw [hM.den_wGlue w hw rs o, hM.hdom', hM.hd']
      exact hT.mono le_rfl le_rfl fun _ _ _ => trivial)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- Level-0 WHIR opening program for `Leaf4` (`lane4KTree96`, `L0 = 768 B`, `L1 = 512 B`, standard Cantor basis). -/
noncomputable def open4Leaf (cl : StackClaim6) : VerifierProgram Bool :=
  lad4PStd midLeaf4Std finLeaf4Std (w₀4 cl) cl.2

/-- Level-0 WHIR opening program for `Pure4` (`lane4KContig 98`, `L0 = 784 B`, `L1 = 512 B`, standard Cantor basis). -/
noncomputable def open4Pure (cl : StackClaim6) : VerifierProgram Bool :=
  lad4PStd midPure4Std finLeaf4Std (w₀4 cl) cl.2

noncomputable def openSpec4Leaf (cl : StackClaim6) (hcl : cl.Multiaffine 21) :
    Spec (open4Leaf cl)
      (fun h => (commits h).length = 1 ∧ Doomed (ball4 lane4KTree96) (fun q => cl.Holds 21 q) h)
      (fun b _ => b = false) ε4 0 0 := by
  have hw : midLeaf4Std.WOK (w₀4 cl) := ⟨rfl, MA_w₀4 cl hcl⟩
  have hTO : midLeaf4Std.TO = 2 ^ 64 := rfl
  refine (lad4SpecStd midLeaf4Std finLeaf4Std (264080 - 7) midLeaf4Std_ok_120 finLeaf4Std_ok_120 hTO
    (w₀4 cl) hw cl.2).mono (fun h ⟨hl, hd⟩ => ⟨hl, ?_⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro U hU hag _ hden
  have hmem : dec4 U ∈ ball4 lane4KTree96 h :=
    ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, rfl⟩
  exact hd (dec4 U) hmem (hhold4 (fun cs u p => word4KTree96_im_zero 0 7 22 cs u p) cl (commits h) U hU hag hden)

noncomputable def openSpec4Pure (cl : StackClaim6) (hcl : cl.Multiaffine 21) :
    Spec (open4Pure cl)
      (fun h => (commits h).length = 1 ∧ Doomed (ball4 (lane4KContig 98)) (fun q => cl.Holds 21 q) h)
      (fun b _ => b = false) ε4 0 0 := by
  have hw : midPure4Std.WOK (w₀4 cl) := ⟨rfl, MA_w₀4 cl hcl⟩
  have hTO : midPure4Std.TO = 2 ^ 64 := rfl
  refine (lad4SpecStd midPure4Std finLeaf4Std (264080 - 7) midPure4Std_ok_120 finLeaf4Std_ok_120 hTO
    (w₀4 cl) hw cl.2).mono (fun h ⟨hl, hd⟩ => ⟨hl, ?_⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro U hU hag _ hden
  have hmem : dec4 U ∈ ball4 (lane4KContig 98) h :=
    ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, rfl⟩
  exact hd (dec4 U) hmem (hhold4 (fun cs u p => word4KContig_im_zero 98 0 7 22 cs u p) cl (commits h) U hU hag hden)

/-- Unconditional 2-level 4-ary WHIR opening semantics (`OpenSem4`) matching `lad4PStd` (`tailP2_4ary` + `finPS`). -/
def OpenSem4 {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ')
    (w : WtE.Wt (0 + ℓ)) (σ : E2) (a : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∃ (rs : List (Rnd E2)) (l₁ l₂ : List Ev), l = l₁ ++ l₂ ∧
    (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
    GoodRs M.L.dom (fun t => (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WtE.den w) σ ∧
    ∃ (o : TailOut2 E2 M.L.ko M.L.t n) (l₃ l₄ : List Ev), l₂ = l₃ ++ l₄ ∧
      (tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs)).after l₃ = some (.ret o) ∧
      TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1))))
        (V.word (cs.take (M.i + 2))) (WtE.den (wFolds WtE ℓ rs w)) (foldsC ℓ rs σ)
        (aOut (fun t => (M.par t).A) a M.t₀ ℓ) M.A' o ∧
      OpenSemS WtE chalE2T (.fin V) (M.wGlue (wFolds WtE ℓ rs w) o)
        (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' cs l₄

/-- Unconditional 2-level 4-ary WHIR opening spec (`lad4SpecUStd`) for `lad4PStd` (`tailSpecU2_4ary` + `ladSpecUS (.fin V)`). -/
noncomputable def lad4SpecUStd {n ℓ n' ℓ' : ℕ} {εmax : ℝ≥0∞}
    (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ') (a : ℕ)
    (hM : MidOKS εmax M a V.i V.Fv.dom V.Fv.d V.WOK) (hV : FinOKS εmax V M.A')
    (hTO : M.TO = 2 ^ 64)
    (w : WtE.Wt (0 + ℓ)) (σ : E2) (N : ℕ) :
    Spec (lad4PStd M V w σ) (fun h => (commits h).length = M.i + 1 ∧ h.length = N)
      (fun b h => b = true → OpenSem4 M V w σ a (commits h) (h.drop N)) εmax 0 0 := by
  unfold lad4PStd
  let Qf := fun cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) => M.word (cs.take (M.i + 1))
  let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) =>
    GoodRs M.L.dom (fun t => (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WtE.den w) σ
  refine (((roundsSpecUT chalE2T M.L.dom (fun cs => cs.length = M.i + 1) false M.Tf hM.hTf M.par ℓ M.t₀ hM.hpar
    hM.he hM.heT hM.hchain Qf (WtE.den w) σ a hM.ha (fun _ _ => True)).runRec N).mono
    (fun _ hp => ⟨⟨hp.1, fun hb => absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp => hp) le_rfl le_rfl
    le_rfl).bind' fun rs => Spec.atLen fun N₁ => ?_
  let J1 : List Ev → Prop := fun h => M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
    RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h
  have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj => ⟨le_commits_append hj.1 l, by
    simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
  let cur := fun cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) => foldsQ M.L.dom ℓ rs (Qf cs)
  let nxt := fun cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) => V.word (cs.take (M.i + 2))
  let A := aOut (fun t => (M.par t).A) a M.t₀ ℓ
  have hword : ∀ cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl => by
    have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
    have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
    have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
    rw [e, hM.hstab _ x hl1]
    simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
  have heO : eOod2T M.L (2 ^ 64) (jl n' M.A' M.L.d') < 1 := hTO ▸ hM.heO
  have heOT : eOod2T M.L (2 ^ 64) (jl n' M.A' M.L.d') ≤ εmax := hTO ▸ hM.heOT
  refine ((((tailSpecU2_4ary M.L M.ht M.wd M.i M.TQ M.TLam hM.hTQ hM.hTLam (M.vals rs) cur nxt
    (WtE.den (wFolds WtE ℓ rs w)) (foldsC ℓ rs σ) A M.A'
    (fun h' hl ps rows hans hi => by
      rw [hM.hread rs h' hl ps rows hans hi, hword _ hl]) hM.hgap heO heOT hM.heP hM.hePT hM.heL hM.heLT).runRec N₁).frameAll
    J1 hJ1).mono (fun hh hp => ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
      rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun o =>
    Spec.atLen fun N₂ => ?_
  let J2 : List Ev → Prop := fun hh => J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
    TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WtE.den (wFolds WtE ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
    RunAt (tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs)) N₁ N₂ o hh
  have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj => ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
    simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
      take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
  refine ((ladSpecUS (I := chalE2T) (.fin V) M.A' hV (M.wGlue (wFolds WtE ℓ rs w) o)
    (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
    (fun hh hp => ⟨⟨by show (commits hh).length = V.i + 1; rw [hp.1.1.1.1, hM.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
      rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb => ?_) le_rfl le_rfl le_rfl
  obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
  obtain ⟨e1, a1⟩ := split_runs hr1
  obtain ⟨e2, a2⟩ := split_runs hr2
  exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩

/-- Extractor descent facts for `open4Leaf` (`isPure = false`) and `open4Pure` (`isPure = true`). -/
def GW4 (isPure : Bool) (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (if isPure then open4Pure cl else open4Leaf cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem4 (if isPure then midPure4Std else midLeaf4Std) finLeaf4Std (w₀4 cl) cl.2
      (264080 - 7) (commits h) (h.drop N₀)

noncomputable def openGood4Leaf (cl : StackClaim6) :
    Spec (open4Leaf cl) (fun h => (commits h).length = 1)
      (fun b h => b = true → GW4 false cl h) ε4 0 0 := by
  refine Spec.atLen fun N => ?_
  have hR : ∀ h₀ l b, ((commits h₀).length = midLeaf4Std.i + 1 ∧ h₀.length = N) →
      (open4Leaf cl).Reach h₀ l → (open4Leaf cl).after l = some (.ret b) →
      (open4Leaf cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha => by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : midLeaf4Std.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact ((lad4SpecUStd midLeaf4Std finLeaf4Std (264080 - 7) midLeaf4Std_ok_120 finLeaf4Std_ok_120 rfl
      (w₀4 cl) cl.2 N).traceAnd
    (fun b h => (open4Leaf cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1) hR).mono
    (fun _ hp => hp) (fun b h hp hb => ⟨N, hp.2.2, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

noncomputable def openGood4Pure (cl : StackClaim6) :
    Spec (open4Pure cl) (fun h => (commits h).length = 1)
      (fun b h => b = true → GW4 true cl h) ε4 0 0 := by
  refine Spec.atLen fun N => ?_
  have hR : ∀ h₀ l b, ((commits h₀).length = midPure4Std.i + 1 ∧ h₀.length = N) →
      (open4Pure cl).Reach h₀ l → (open4Pure cl).after l = some (.ret b) →
      (open4Pure cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha => by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : midPure4Std.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact ((lad4SpecUStd midPure4Std finLeaf4Std (264080 - 7) midPure4Std_ok_120 finLeaf4Std_ok_120 rfl
      (w₀4 cl) cl.2 N).traceAnd
    (fun b h => (open4Pure cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1) hR).mono
    (fun _ hp => hp) (fun b h hp hb => ⟨N, hp.2.2, by simp only [↓reduceIte]; exact hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-! ## 2. Sound 2-OOD Commit Phase (`commit4`, `cands4`, `pinned4`, `commitSpec4`) -/

/-- Exact 4-ary 2-OOD commit program (`[.cap4 0, .D 42, .E 2]`), returning `[claim0_1, claim0_2]`. -/
def commit4 (wd : ℕ) : VerifierProgram (List StackClaim6) :=
  VerifierProgram.readCommitment 22 wd >>= fun _ =>
  draws4E2 41 >>= fun zv =>
  e2Read >>= fun y1 =>
  e2Read >>= fun y2 =>
  pure [(fun pt => eqPt (zv.take 21) pt, y1), (fun pt => eqPt (zv.drop 21) pt, y2)]

def oodZ1 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 1)).take 21).map evVal
def oodZ2 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 22)).take 21).map evVal
def oodY1 (h : List Ev) : E2 := (h[firstCommit h + 43]?.map evVal).getD 0
def oodY2 (h : List Ev) : E2 := (h[firstCommit h + 44]?.map evVal).getD 0

def claim0_1 (h : List Ev) : StackClaim6 := (fun pt => eqPt (oodZ1 h) pt, oodY1 h)
def claim0_2 (h : List Ev) : StackClaim6 := (fun pt => eqPt (oodZ2 h) pt, oodY2 h)

def HasOod4 (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 45 ≤ h.length

theorem HasOod4.append {h : List Ev} (hp : HasOod4 h) (l : List Ev) : HasOod4 (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he => hp.1 (List.append_eq_nil_iff.mp he).1,
   by rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0_1_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    claim0_1 (h ++ l) = claim0_1 h := by
  have hf := firstCommit_append l hp.1; have hl := hp.2
  unfold claim0_1 oodZ1 oodY1
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem claim0_2_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    claim0_2 (h ++ l) = claim0_2 h := by
  have hf := firstCommit_append l hp.1; have hl := hp.2
  unfold claim0_2 oodZ2 oodY2
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- Candidates of a history: ball members satisfying BOTH OOD claims (`claim0_1` and `claim0_2`). -/
noncomputable def cands4 (laneFn : List K → ℕ → E2) (h : List Ev) : Set Stack :=
  {q | q ∈ ball4 laneFn h ∧ (claim0_1 h).Holds 21 q ∧ (claim0_2 h).Holds 21 q}

/-- Pin predicate: both OOD answers are present and at most one candidate survives. -/
def pinned4 (laneFn : List K → ℕ → E2) (h : List Ev) : Prop :=
  HasOod4 h ∧ (cands4 laneFn h).Subsingleton

theorem cands4_append (laneFn : List K → ℕ → E2) {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    cands4 laneFn (h ++ l) = cands4 laneFn h := by
  unfold cands4
  rw [ball4_append laneFn hp.1 l, claim0_1_append hp l, claim0_2_append hp l]

theorem pinned4_append (laneFn : List K → ℕ → E2) {h : List Ev} (hp : pinned4 laneFn h) (l : List Ev) :
    pinned4 laneFn (h ++ l) :=
  ⟨hp.1.append l, by rw [cands4_append laneFn hp.1 l]; exact hp.2⟩

/-- Weight evaluation on a 21-variable stack. -/
noncomputable def evalS21 (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 21), w (boolPt 21 x) * algebraMap K E2 (q x)

noncomputable def tabQ21 (q : Stack) : (Fin 21 → Bool) → E2 :=
  fun b => algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bits21 (b : Fin 21 → Bool) :
    boolPt 21 (bitsToNat b) = List.ofFn fun i : Fin 21 => if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i => by rw [testBit_bitsToNat])

theorem evalS21_eq_mle (u : Fin 21 → E2) (q : Stack) :
    evalS21 (fun pt => eqPt (List.ofFn u) pt) q = Lvm6.Whir.mleEval u (tabQ21 q) := by
  unfold evalS21
  rw [← (bitsEquiv 21).sum_comp]
  simp only [Lvm6.Whir.mleEval, Lvm6.Whir.mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bitsEquiv_val, boolPt_bits21, Lvm6.Whir.eqPt_ofFn, mul_comm]
  unfold tabQ21
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero, MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem dec4_periodic (U : Tup E2 (0 + 7)) (x : ℕ) :
    dec4 U x = dec4 U (bitsToNat fun i : Fin 21 => x.testBit i) := by
  have e1 : (fun i : Fin (0 + 7) => (bitsToNat fun i : Fin 21 => x.testBit i).testBit (14 + i)) =
      fun i : Fin (0 + 7) => x.testBit (14 + i) := funext fun i =>
    testBit_bitsToNat (fun i : Fin 21 => x.testBit i) (Fin.natAdd 14 i)
  have e2 : (fun i : Fin 14 => (bitsToNat fun i : Fin 21 => x.testBit i).testBit i) =
      fun i : Fin 14 => x.testBit i := funext fun i =>
    testBit_bitsToNat (fun i : Fin 21 => x.testBit i) (Fin.castAdd 7 i)
  show _ = (lowMsgF 14 (U fun i => (bitsToNat fun i : Fin 21 => x.testBit i).testBit (14 + i))
    fun i => (bitsToNat fun i : Fin 21 => x.testBit i).testBit i).re
  rw [e1, e2]; rfl

theorem tabQ21_ne {laneFn : List K → ℕ → E2} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {q q' : Stack}
    (hq : q ∈ ballC4 laneFn cs) (hq' : q' ∈ ballC4 laneFn cs) (hne : q ≠ q') :
    tabQ21 q ≠ tabQ21 q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht; apply hne; funext x
  rw [dec4_periodic U x, dec4_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht (fun i : Fin 21 => x.testBit i))

/-- 2-OOD separation: no two distinct ball members agree on BOTH `u1` and `u2`. -/
def GoodW2 (laneFn : List K → ℕ → E2) (u : Fin 42 → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Prop :=
  let u1 : Fin 21 → E2 := fun i => u ⟨i.val, by omega⟩
  let u2 : Fin 21 → E2 := fun i => u ⟨21 + i.val, by omega⟩
  ∀ q ∈ ballC4 laneFn cs, ∀ q' ∈ ballC4 laneFn cs, q ≠ q' →
    evalS21 (fun pt => eqPt (List.ofFn u1) pt) q ≠ evalS21 (fun pt => eqPt (List.ofFn u1) pt) q' ∨
    evalS21 (fun pt => eqPt (List.ofFn u2) pt) q ≠ evalS21 (fun pt => eqPt (List.ofFn u2) pt) q'

open Classical in
theorem card_collide2_le (laneFn : List K → ℕ → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (univ.filter fun u : Fin 42 → E2 => ¬ GoodW2 laneFn u cs).card ≤
      Nat.choose L0_4 2 * (21 * 21) * Fintype.card E2 ^ 40 := by
  set B := (ballC4_finite laneFn cs).toFinset
  let split42 : (Fin 42 → E2) ≃ (Fin 21 → E2) × (Fin 21 → E2) :=
    { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun i => u ⟨21 + i.val, by omega⟩)
      invFun := fun p i => if h : i.val < 21 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 21, by omega⟩
      left_inv := fun u => by
        funext i; dsimp only
        by_cases h : i.val < 21
        · rw [dif_pos h]
        · rw [dif_neg h]; congr 1; apply Fin.ext; simp; omega
      right_inv := fun ⟨u1, u2⟩ => by ext i <;> simp }
  let bad : Finset Stack → Finset (Fin 42 → E2) := fun s =>
    univ.filter fun u => ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧
      Lvm6.Whir.mleEval (split42 u).1 (tabQ21 q) = Lvm6.Whir.mleEval (split42 u).1 (tabQ21 q') ∧
      Lvm6.Whir.mleEval (split42 u).2 (tabQ21 q) = Lvm6.Whir.mleEval (split42 u).2 (tabQ21 q')
  have hsub : (univ.filter fun u : Fin 42 → E2 => ¬ GoodW2 laneFn u cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodW2, not_forall, not_or, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he1, he2⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballC4_finite laneFn cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballC4_finite laneFn cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_, ?_⟩
      · rwa [evalS21_eq_mle, evalS21_eq_mle] at he1
      · rwa [evalS21_eq_mle, evalS21_eq_mle] at he2
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 21 * 21 * Fintype.card E2 ^ 40 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballC4_finite laneFn cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballC4_finite laneFn cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    have h1 := Lvm6.Whir.card_mle_eq_le (tabQ21_ne hq hq' hne)
    set S1 := univ.filter fun v : Fin 21 → E2 => Lvm6.Whir.mleEval v (tabQ21 q) = Lvm6.Whir.mleEval v (tabQ21 q')
    have hinj : (bad {q, q'}).card ≤ (S1 ×ˢ S1).card := by
      refine Finset.card_le_card_of_injOn split42 (fun u hu => ?_) split42.injective.injOn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, bad] at hu
      obtain ⟨a, ha, b, hb, hab, he1, he2⟩ := hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, S1]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨he1, he2⟩
      · exact ⟨he1.symm, he2.symm⟩
      · exact absurd rfl hab
    rw [Finset.card_product] at hinj
    calc (bad {q, q'}).card ≤ S1.card * S1.card := hinj
      _ ≤ (21 * Fintype.card E2 ^ 20) * (21 * Fintype.card E2 ^ 20) := Nat.mul_le_mul h1 h1
      _ = 21 * 21 * Fintype.card E2 ^ 40 := by ring
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 21 * 21 * Fintype.card E2 ^ 40 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (21 * 21 * Fintype.card E2 ^ 40) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose L0_4 2 * (21 * 21 * Fintype.card E2 ^ 40) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballC4_card laneFn cs))
    _ = _ := by ring

noncomputable def eOod4_0 : ℝ≥0∞ :=
  ((Nat.choose L0_4 2 * (21 * 21) : ℕ) : ℝ≥0∞) / ((Fintype.card E2 : ℝ≥0∞) ^ 2)

theorem eOod4_0_le : eOod4_0 ≤ ε4 := by
  unfold eOod4_0 ε4 LogCapProfile.εIB_enn profile4_120 epsIBNum4_120
  rw [card_E2, show ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ 2 = (2 : ℝ≥0∞) ^ 256 by norm_num,
    div_eq_mul_inv, ENNReal.inv_pow]
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ 256 = (2 : ℝ≥0∞)⁻¹ ^ 117 * (2 : ℝ≥0∞)⁻¹ ^ 139 := by ring
  rw [h1, ← mul_assoc]
  gcongr
  have hnum : Nat.choose L0_4 2 * (21 * 21) ≤ 1895 * 2 ^ 117 := by
    unfold L0_4; decide +kernel
  have hcast : ((Nat.choose L0_4 2 * (21 * 21) : ℕ) : ℝ≥0∞) ≤ ((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117 := by
    have h0 : ((Nat.choose L0_4 2 * (21 * 21) : ℕ) : ℝ≥0∞) ≤ ((1895 * 2 ^ 117 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hnum
    rw [show ((1895 * 2 ^ 117 : ℕ) : ℝ≥0∞) = ((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117 by
      rw [Nat.cast_mul, Nat.cast_pow]; simp only [Nat.cast_ofNat]] at h0
    exact h0
  calc ((Nat.choose L0_4 2 * (21 * 21) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 117
      ≤ (((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117) * (2 : ℝ≥0∞)⁻¹ ^ 117 := by gcongr
    _ = ((1895 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 117 * (2 : ℝ≥0∞)⁻¹ ^ 117) := by ring
    _ = ((1895 : ℕ) : ℝ≥0∞) := by rw [two_pow_mul_inv_pow, mul_one]

theorem eOod4_0_lt_one : eOod4_0 < 1 := eOod4_0_le.trans_lt ε4_lt_one

open Classical in
theorem grpTE_goodW2_le (laneFn : List K → ℕ → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    grpTE E2 (2 ^ 64) 41 (fun u => ¬ GoodW2 laneFn u cs) ≤ eOod4_0 := by
  rw [grpTE_eq]
  have hthr : thrP (2 ^ 64) = 1 := by
    unfold thrP
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_self (pow_ne_zero 64 two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hne : (Fintype.card E2 : ℝ≥0∞) ≠ 0 := by rw [card_E2]; positivity
  have hnt : (Fintype.card E2 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc thrP (2 ^ 64) * (((univ.filter fun u : Fin (41 + 1) → E2 => ¬ GoodW2 laneFn u cs).card : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ (41 + 1))
      = ((univ.filter fun u : Fin 42 → E2 => ¬ GoodW2 laneFn u cs).card : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ 42 := by rw [hthr, one_mul]
    _ ≤ ((Nat.choose L0_4 2 * (21 * 21) * Fintype.card E2 ^ 40 : ℕ) : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ 42 := by
        gcongr; exact_mod_cast card_collide2_le laneFn cs
    _ = ((Nat.choose L0_4 2 * (21 * 21) : ℕ) : ℝ≥0∞) * (Fintype.card E2 : ℝ≥0∞) ^ 40 /
          ((Fintype.card E2 : ℝ≥0∞) ^ 2 * (Fintype.card E2 : ℝ≥0∞) ^ 40) := by
        push_cast; congr 1; ring
    _ = eOod4_0 := by
        unfold eOod4_0
        rw [ENNReal.mul_div_mul_right _ _ (pow_ne_zero 40 hne) (ENNReal.pow_ne_top hnt)]

theorem commit4_run {wd : ℕ} {l : List Ev} {c0 : List StackClaim6}
    (h : (commit4 wd).after l = some (.ret c0)) :
    ∃ (W : LeanVM.Protocol.Compile.Word) (cs : List E) (y1 y2 : E),
      l = [Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2] ∧
      cs.length = 42 ∧
      c0 = [(fun pt => eqPt ((cs.map e2OfE).take 21) pt, e2OfE y1),
            (fun pt => eqPt ((cs.map e2OfE).drop 21) pt, e2OfE y2)] := by
  unfold commit4 at h
  rw [draws4E2_eq_drawN] at h
  obtain ⟨_, l1, r1, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨zv, l2, r2, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨cs, l2', hcs, rfl, h2'⟩ := drawN_run 42 l2 h2
  obtain ⟨rfl, hzv⟩ := after_ret_eq h2'
  injection hzv with hzv
  subst hzv
  obtain ⟨y1, l3, r3, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨y1', rfl, rfl⟩ := e2Read_run h3
  obtain ⟨y2, l4, r4, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y2', rfl, rfl⟩ := e2Read_run h4
  obtain ⟨rfl, hc0⟩ := after_ret_eq hD
  injection hc0 with hc0
  refine ⟨W, cs, y1', y2', by simp, hcs, hc0⟩

theorem claim0_4_run {wd : ℕ} (W : LeanVM.Protocol.Compile.Word) (cs : List E) (y1 y2 : E) (hcs : cs.length = 42) :
    let h := [Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]
    HasOod4 h ∧
    claim0_1 h = (fun pt => eqPt ((cs.map e2OfE).take 21) pt, e2OfE y1) ∧
    claim0_2 h = (fun pt => eqPt ((cs.map e2OfE).drop 21) pt, e2OfE y2) ∧
    oodZ1 h = (cs.map e2OfE).take 21 ∧
    oodZ2 h = (cs.map e2OfE).drop 21 := by
  dsimp only
  have hf : firstCommit ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]) = 0 := rfl
  have hz1 : ((([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]).drop 1).take 21).map evVal =
      (cs.map e2OfE).take 21 := by
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by simp [hcs]), List.map_take, List.map_map]; rfl
  have hz2 : ((([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]).drop 22).take 21).map evVal =
      (cs.map e2OfE).drop 21 := by
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons]
    rw [List.drop_append_of_le_length (by simp [hcs]), List.take_append_of_le_length (by simp [hcs]),
      List.take_of_length_le (by simp [hcs]), List.map_drop, List.map_map]; rfl
  have hy1 : (([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2])[0 + 43]?.map evVal).getD 0 = e2OfE y1 := by
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  have hy2 : (([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2])[0 + 44]?.map evVal).getD 0 = e2OfE y2 := by
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  refine ⟨⟨by simp [commits], by rw [hf]; simp [hcs]⟩, ?_, ?_, ?_, ?_⟩
  · unfold claim0_1 oodZ1 oodY1; rw [hf, hz1, hy1]
  · unfold claim0_2 oodZ2 oodY2; rw [hf, hz2, hy2]
  · unfold oodZ1; rw [hf, hz1]
  · unfold oodZ2; rw [hf, hz2]

theorem multiaffine_eqPt21 (a : List E2) (ha : a.length = 21) (v : E2) :
    StackClaim6.Multiaffine 21 (fun pt => eqPt a pt, v) := by
  intro pt hpt
  rw [← (bitsEquiv 21).sum_comp]
  have heq : ∀ b : Fin 21 → Bool,
      eqPt a (boolPt 21 (bitsEquiv 21 b)) * eqPt (boolPt 21 (bitsEquiv 21 b)) pt =
        eqPt a (List.ofFn fun i : Fin 21 => if b i then (1 : E2) else 0) *
          eqPt (List.ofFn fun i : Fin 21 => if b i then (1 : E2) else 0) pt := fun b => by
    rw [bitsEquiv_val, boolPt_bits21]
  have h1 : ∀ (x y : Fin 21 → E2), eqPt (List.ofFn x) (List.ofFn y) =
      ∑ b : Fin 21 → Bool, eqPt (List.ofFn x) (List.ofFn fun i => if b i then (1 : E2) else 0) *
        eqPt (List.ofFn fun i => if b i then (1 : E2) else 0) (List.ofFn y) := fun x y => by
    simp only [Lvm6.eqPt_ofFn]
    have hbit : ∀ b : Fin 21 → Bool, (fun i : Fin 21 => if b i then (1 : E2) else 0) = Lvm6.Ring.bitV b :=
      fun _ => rfl
    simp only [hbit]
    have hm := Lvm6.Ring.sum_eqP_mul_eqP x y
    exact hm.symm
  obtain ⟨xa, rfl⟩ : ∃ xa : Fin 21 → E2, a = List.ofFn xa :=
    ⟨fun i => a[i.val]'(by omega), List.ext_getElem (by simp [ha]) fun i h1 h2 => by simp only [List.getElem_ofFn]⟩
  obtain ⟨xp, rfl⟩ : ∃ xp : Fin 21 → E2, pt = List.ofFn xp :=
    ⟨fun i => pt[i.val]'(by omega), List.ext_getElem (by simp [hpt]) fun i h1 h2 => by simp only [List.getElem_ofFn]⟩
  dsimp only
  rw [h1 xa xp]
  exact Finset.sum_congr rfl fun b _ => (heq b).symm

theorem multiaffine_sum21 {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = 21) (v : E2) :
    StackClaim6.Multiaffine 21 (fun pt => ∑ i ∈ s, a i * eqPt (p i) pt, v) := by
  intro pt hpt
  have hterm : ∀ i ∈ s, a i * eqPt (p i) pt =
      ∑ x : Fin (2 ^ 21), (a i * eqPt (p i) (boolPt 21 x)) * eqPt (boolPt 21 x) pt := fun i hi => by
    have hm : eqPt (p i) pt = ∑ x : Fin (2 ^ 21), eqPt (p i) (boolPt 21 x) * eqPt (boolPt 21 x) pt :=
      multiaffine_eqPt21 (p i) (hp i hi) 0 pt hpt
    rw [hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  dsimp only
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]

/-- Helper: `e2Read` preserves any `Inv (commits h)` at `εmax = ε4`. -/
noncomputable def e2ReadInvSpec (Inv : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → Prop) :
    Spec e2Read (fun h => Inv (commits h)) (fun _ h => Inv (commits h)) ε4 0 0 :=
  (readFSpec chalE2T.toChalIface (Inv := Inv) (εmax := ε4) zero_le).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- **Soundness of 4-ary 2-OOD commit (`commitSpec4`)**: reaches `pinned4` (`|cands4| ≤ 1`) with
`c0 = [claim0_1 h, claim0_2 h]`, `(commits h).length = 1`, and multiaffine OOD claims, at `ε4, L = 0, T = 0`! -/
noncomputable def commitSpec4 (laneFn : List K → ℕ → E2) (wd : ℕ) :
    Spec (commit4 wd) (fun h => h = [])
      (fun c0 h => (commits h).length = 1 ∧ pinned4 laneFn h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
        ∀ c ∈ c0, c.Multiaffine 21) ε4 0 0 := by
  have hInner : Spec (commit4 wd) (fun h => h = [])
      (fun c0 h => (commits h).length = 1 ∧
        ∃ zv : List E2, zv.length = 42 ∧ GoodW2 laneFn (gv zv) (commits h) ∧
          ∃ y1 y2 : E2, c0 = [(fun pt => eqPt (zv.take 21) pt, y1), (fun pt => eqPt (zv.drop 21) pt, y2)])
      ε4 0 0 := by
    unfold commit4
    refine (Spec.commitP (Post := fun _ h => (commits h).length = 1) (T := eOod4_0) 22 wd
      (fun h₀ W hP _ => by subst hP; simp [commits]) eOod4_0_le).bind' fun _ => ?_
    refine (((draws4E2Spec 41 (fun cs => cs.length = 1)
      (fun u cs => cs.length = 1 ∧ GoodW2 laneFn u cs) eOod4_0 eOod4_0_lt_one fun cs hI =>
        (grpTE_mono E2 fun u hu h => hu ⟨hI, h⟩).trans (grpTE_goodW2_le laneFn cs)).traceAnd
      (fun zv _ => zv.length = 42)
      (fun _ l zv _ _ ha => by
        rw [draws4E2_eq_drawN] at ha
        obtain ⟨cs, _, hcs, _, hr⟩ := drawN_run 42 l ha
        obtain ⟨_, hzv⟩ := after_ret_eq hr
        have hEq : zv = cs.map e2OfE := by simpa using hzv
        simp [hEq, hcs])).mono
      (fun _ h => h) (fun _ _ h => h) eOod4_0_le le_rfl le_rfl).bind' fun zv => ?_
    refine (e2ReadInvSpec (fun cs => (cs.length = 1 ∧ GoodW2 laneFn (gv zv) cs) ∧ zv.length = 42)).bind' fun y1 => ?_
    refine (e2ReadInvSpec (fun cs => (cs.length = 1 ∧ GoodW2 laneFn (gv zv) cs) ∧ zv.length = 42)).bind' fun y2 => ?_
    exact (Spec.ret _).mono (fun _ ⟨⟨hl, hg⟩, hzl⟩ => ⟨hl, zv, hzl, hg, y1, y2, rfl⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine (hInner.traceAnd
    (fun c0 h => HasOod4 h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
      (oodZ1 h).length = 21 ∧ (oodZ2 h).length = 21 ∧
      ∀ zv y1 y2, zv.length = 42 →
        c0 = [(fun pt => eqPt (zv.take 21) pt, y1), (fun pt => eqPt (zv.drop 21) pt, y2)] →
        GoodW2 laneFn (gv zv) (commits h) → (cands4 laneFn h).Subsingleton)
    (fun h₀ l c0 hpre _ ha => by
      subst hpre; simp only [List.nil_append]
      obtain ⟨W, cs, y1, y2, rfl, hcs, hc0⟩ := commit4_run ha
      obtain ⟨hood, h1, h2, hz1, hz2⟩ := claim0_4_run W cs y1 y2 hcs
      refine ⟨hood, by rw [hc0, h1, h2], by rw [hz1]; simp [hcs], by rw [hz2]; simp [hcs], fun zv y1' y2' hzl heq hgw => ?_⟩
      intro q hq q' hq'
      by_contra hne
      have hEq12 : ([(fun pt : List E2 => eqPt ((cs.map e2OfE).take 21) pt, e2OfE y1),
          (fun pt : List E2 => eqPt ((cs.map e2OfE).drop 21) pt, e2OfE y2)] : List StackClaim6) =
          [(fun pt : List E2 => eqPt (zv.take 21) pt, y1'),
           (fun pt : List E2 => eqPt (zv.drop 21) pt, y2')] :=
        hc0.symm.trans heq
      have hpair := List.cons.inj hEq12
      have hfst : (fun pt => eqPt (zv.take 21) pt) = (fun pt => eqPt ((cs.map e2OfE).take 21) pt) :=
        (congrArg Prod.fst hpair.1).symm
      have hsnd : (fun pt => eqPt (zv.drop 21) pt) = (fun pt => eqPt ((cs.map e2OfE).drop 21) pt) :=
        (congrArg Prod.fst (List.cons.inj hpair.2).1).symm
      have hof1 : List.ofFn (fun i : Fin 21 => gv (k := 42) zv ⟨i.val, by omega⟩) = zv.take 21 := by
        apply List.ext_getElem (by simp [hzl])
        intro i h1' h2'
        simp only [List.length_ofFn] at h1'
        simp only [List.getElem_ofFn, gv, List.getElem_take]
        exact List.getD_eq_getElem zv 0 (by omega)
      have hof2 : List.ofFn (fun i : Fin 21 => gv (k := 42) zv ⟨21 + i.val, by omega⟩) = zv.drop 21 := by
        apply List.ext_getElem (by simp [hzl])
        intro i h1' h2'
        simp only [List.length_ofFn] at h1'
        simp only [List.getElem_ofFn, gv, List.getElem_drop]
        exact List.getD_eq_getElem zv 0 (by omega)
      have hev1 : ∀ r ∈ cands4 laneFn ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]),
          evalS21 (fun pt => eqPt (List.ofFn fun i : Fin 21 => gv (k := 42) zv ⟨i.val, by omega⟩) pt) r = e2OfE y1 := by
        intro r hr
        rw [hof1]
        have hEq1 := congrFun hfst
        have hr1 : evalS21 (fun pt => eqPt (zv.take 21) pt) r =
            evalS21 (fun pt => eqPt ((cs.map e2OfE).take 21) pt) r := by
          unfold evalS21; refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hEq1 (boolPt 21 x)]
        rw [hr1]
        have hhr := hr.2.1
        rw [h1] at hhr
        exact hhr
      have hev2 : ∀ r ∈ cands4 laneFn ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]),
          evalS21 (fun pt => eqPt (List.ofFn fun i : Fin 21 => gv (k := 42) zv ⟨21 + i.val, by omega⟩) pt) r = e2OfE y2 := by
        intro r hr
        rw [hof2]
        have hEq2 := congrFun hsnd
        have hr2 : evalS21 (fun pt => eqPt (zv.drop 21) pt) r =
            evalS21 (fun pt => eqPt ((cs.map e2OfE).drop 21) pt) r := by
          unfold evalS21; refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hEq2 (boolPt 21 x)]
        rw [hr2]
        have hhr := hr.2.2
        rw [h2] at hhr
        exact hhr
      rcases hgw q hq.1 q' hq'.1 hne with hne1 | hne2
      · exact hne1 ((hev1 q hq).trans (hev1 q' hq').symm)
      · exact hne2 ((hev2 q hq).trans (hev2 q' hq').symm))).mono
      (fun _ h => h) (fun c0 h ⟨⟨hl, zv, hzl, hgw, y1, y2, heq⟩, hood, hc0, hl1, hl2, hsub⟩ => ?_)
      le_rfl le_rfl le_rfl
  refine ⟨hl, ⟨hood, hsub zv y1 y2 hzl heq hgw⟩, hc0, fun c hc => ?_⟩
  rw [hc0] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact multiaffine_eqPt21 (oodZ1 h) hl1 (oodY1 h)
  · exact multiaffine_eqPt21 (oodZ2 h) hl2 (oodY2 h)

/-! ## 3. Single-Slice Ring Phase (`placeLeafC`, `ring4`, `ringSpec4`) -/

/-- Place the single ring claim at index 1 (`c0[0], ring, c0[1], ...`), matching `ringPhaseLeafGen`! -/
def placeLeafC (rt : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 1 ++ rt :: st.drop 1

theorem mem_placeLeafC {rt : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ placeLeafC rt st) : x = rt ∨ x ∈ st := by
  simp only [placeLeafC, List.mem_append, List.mem_cons] at hx
  rcases hx with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_drop h)

theorem placeLeafC_mem {rt : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ st) : x ∈ placeLeafC rt st := by
  have e : st = st.take 1 ++ st.drop 1 := (List.take_append_drop 1 st).symm
  rw [e] at hx
  simp only [placeLeafC, List.mem_append, List.mem_cons] at hx ⊢
  tauto

theorem rt_mem_placeLeafC (rt : StackClaim6) (st : List StackClaim6) : rt ∈ placeLeafC rt st := by
  simp [placeLeafC]

theorem length_placeLeafC (rt : StackClaim6) (st : List StackClaim6) :
    (placeLeafC rt st).length = st.length + 1 := by
  simp only [placeLeafC, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

/-- Parse 17 ring draws as `((f[0..7], g[8..15]), λ₀[16])`. -/
def ringOut4 (cs : List E) : (List E2 × List E2) × E2 :=
  (((cs.take 8).map e2OfE, ((cs.drop 8).take 8).map e2OfE), e2OfE (cs.getD 16 0))

/-- Batched claim produced by 1-slice `ring4`. -/
def claimOf4 (sl : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2) : StackClaim6 :=
  Lvm6.Ring.batch o.2 (placeLeafC (Lvm6.ringOf sl o.1.1 o.1.2) st)

/-- Single-slice ring-switching & batching phase (`[.B, .G gBatch, .D 16]`). -/
def ringBody4 (gBatch : ℕ) (sl : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 17 >>= fun cs =>
  VerifierProgram.require (powOK gBatch (cs.headD 0)) >>= fun _ =>
  pure (claimOf4 sl st (ringOut4 cs))

def ring4 (gBatch : ℕ) (sl : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  e2Sep >>= fun _ =>
  VerifierProgram.readScalar >>= fun _ =>
  ringBody4 gBatch sl st

abbrev X4 : Type := (Fin 8 → E2) × (Fin 8 → E2)

def outL4 (y : X4 × E2) : (List E2 × List E2) × E2 :=
  ((List.ofFn y.1.1, List.ofFn y.1.2), y.2)

def outOf17 (c : Fin 17 → E) : X4 × E2 :=
  ((fun i => e2OfE (c ⟨i, by omega⟩), fun j => e2OfE (c ⟨8 + j, by omega⟩)), e2OfE (c 16))

theorem ringOut4_ofFn (c : Fin 17 → E) : ringOut4 (List.ofFn c) = outL4 (outOf17 c) := by
  simp only [ringOut4, outL4, outOf17, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals first
    | (apply List.ext_getElem (by simp); intro i h1 h2; simp)
    | simp

theorem claimOf4_mle (sl : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2)
    (hsl : sl.pt.length = 21) (hst : ∀ c ∈ st, Lvm6.Ring.Claim.Mle 21 c) :
    Lvm6.Ring.Claim.Mle 21 (claimOf4 sl st o) := by
  refine Lvm6.Ring.mle_batch 21 _ _ fun c hc => ?_
  rcases mem_placeLeafC hc with rfl | hc'
  · exact Lvm6.ringOf_mle 21 sl hsl _ _
  · exact hst c hc'

theorem card_bad4_le (sl : SliceClaim) (st : List StackClaim6) (hsl : sl.pt.length = 21) (q : Stack)
    (h : ¬ (sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q)) :
    (univ.filter fun y : X4 × E2 => (claimOf4 sl st (outL4 y)).Holds 21 q).card ≤
      (st.length + 2) * (2 ^ 128) ^ 16 := by
  classical
  let D : X4 → List E2 := fun x =>
    (placeLeafC (Lvm6.ringOf sl (List.ofFn x.1) (List.ofFn x.2)) st).map fun c => Lvm6.sdef 21 c q
  have hDlen : ∀ x, (D x).length = st.length + 1 := fun x => by simp [D, length_placeLeafC]
  have hcard : (univ.filter fun y : X4 × E2 => (claimOf4 sl st (outL4 y)).Holds 21 q) =
      univ.filter fun y : X4 × E2 => polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lvm6.holds_iff_sdef, claimOf4, outL4,
      Lvm6.sdef_batch, D]
  rw [hcard, Lvm6.card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam => polyEvalF (D x) lam = 0).card ≤
      st.length + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by by_contra hall; push_neg at hall; exact h0 hall
      have := Lvm6.Ring.card_polyEvalF_zero_le _ hex
      rw [hDlen] at this; omega
  have hZ : (univ.filter fun x : X4 => ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 15 := by
    by_cases hst : ∀ c ∈ st, c.Holds 21 q
    · have hsl' : ¬ sl.Holds 21 q := fun hs => h ⟨hs, hst⟩
      have hsub : (univ.filter fun x : X4 => ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X4 =>
          Lvm6.sdef 21 (Lvm6.ringOf sl (List.ofFn x.1) (List.ofFn x.2)) q = 0 := by
        intro x hx0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
        exact hx0 _ (List.mem_map_of_mem (rt_mem_placeLeafC _ _))
      exact (Finset.card_le_card hsub).trans (Lvm6.card_ringOfBad_le 21 sl hsl q hsl')
    · have : (univ.filter fun x : X4 => ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc => (Lvm6.holds_iff_sdef 21 c q).mpr
          (hall _ (List.mem_map_of_mem (placeLeafC_mem hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card X4 = (2 ^ 128) ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  calc ∑ x, (univ.filter fun lam => polyEvalF (D x) lam = 0).card
      ≤ ∑ x : X4, (st.length + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ => hx x
    _ = (2 ^ 128) ^ 16 * st.length +
          (univ.filter fun x : X4 => ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 16 * st.length + 2 * (2 ^ 128) ^ 15 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 2) * (2 ^ 128) ^ 16 := by ring

theorem card_powOK_outOf17_le {g : ℕ} (hg : g ≤ 64) (B : X4 × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 17 → E => powOK g (c 0) ∧ B (outOf17 c)).card ≤
      2 ^ (64 - g) * (2 ^ 64) ^ 16 * (univ.filter B).card := by
  classical
  let Ψ : (Fin 17 → E2) → X4 × E2 := fun y =>
    ((fun i => y ⟨i, by omega⟩, fun j => y ⟨8 + j, by omega⟩), y 16)
  let Y := univ.filter fun y : Fin 17 → E2 => B (Ψ y)
  let Ks := univ.filter fun k : Fin 17 → K => kToNat (k 0) < 2 ^ (64 - g)
  have h1 : (univ.filter fun c : Fin 17 → E => powOK g (c 0) ∧ B (outOf17 c)).card ≤ (Y ×ˢ Ks).card := by
    refine Finset.card_le_card_of_injOn (fun c => (fun i => e2OfE (c i), fun i => (c i).limb 2))
      (fun c hc => ?_) (fun c _ c' _ he => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Y, Ks]
      exact ⟨hc.2, (powOK_iff_lane2 hg _).mp hc.1⟩
    · funext i
      exact eSplit.injective (Prod.ext (congrFun (congrArg Prod.fst he) i) (congrFun (congrArg Prod.snd he) i))
  have hY : Y.card ≤ (univ.filter B).card := by
    refine Finset.card_le_card_of_injOn Ψ (fun y hy => ?_) (fun y _ y' _ he => ?_)
    · simpa [Y] using hy
    · have e1 := congrArg (fun p => p.1.1) he
      have e2 := congrArg (fun p => p.1.2) he
      have e3 := congrArg Prod.snd he
      simp only [Ψ] at e1 e2 e3
      funext ⟨k, hk⟩
      rcases (show k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ k = 16 by omega) with h | h | h
      · exact congrFun e1 ⟨k, h⟩
      · have := congrFun e2 ⟨k - 8, by omega⟩
        simp only at this
        rwa [show (⟨8 + (k - 8), by omega⟩ : Fin 17) = ⟨k, hk⟩ from Fin.ext (by simp; omega)] at this
      · subst h; exact e3
  have hK : Ks.card ≤ 2 ^ (64 - g) * (2 ^ 64) ^ 16 := by
    refine (Finset.card_le_card_of_injOn (fun k => (k 0, fun i : Fin 16 => k i.succ))
      (t := (univ.filter fun x : K => kToNat x < 2 ^ (64 - g)) ×ˢ univ)
      (fun k hk => ?_) (fun k _ k' _ he => ?_)).trans ?_
    · simpa [Ks] using hk
    · funext t; refine Fin.cases (congrArg Prod.fst he) (fun i => congrFun (congrArg Prod.snd he) i) t
    · rw [Finset.card_product, card_kToNat_lt (by omega), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      simp only [BF64.card_bf64, le_refl]
  rw [Finset.card_product] at h1
  calc _ ≤ Y.card * Ks.card := h1
    _ ≤ (univ.filter B).card * (2 ^ (64 - g) * (2 ^ 64) ^ 16) := Nat.mul_le_mul hY hK
    _ = _ := by ring

theorem escape_arith17 (L n g : ℕ) (hg : g ≤ 64) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 *
        ((L : ℝ≥0∞) * ((2 ^ (64 - g) * (2 ^ 64) ^ 16 * (n * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) =
      grpEpsE L n g := by
  rw [LeanVM.Protocol.card_E, grpEpsE]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 17 * (2 ^ (64 - g) * (2 ^ 64) ^ 16 * (2 ^ 128) ^ 16) =
      2⁻¹ ^ g * (2 ^ 128)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 192 * 17 = (64 - g + 64 * 16 + 128 * 16) + (g + 128) by omega,
      Lvm6.two_inv_pow_mul_two_pow', pow_add]
  calc _ = (L : ℝ≥0∞) * (n * (((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 17 *
          (2 ^ (64 - g) * (2 ^ 64) ^ 16 * (2 ^ 128) ^ 16))) := by ring
    _ = _ := by rw [key]; ring

theorem grpEpsE_le_ε4 {L n g : ℕ} (h : L * n * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ g) :
    grpEpsE L n g ≤ ε4 := by
  unfold grpEpsE ε4 LogCapProfile.εIB_enn profile4_120
  have h1 : ((2 : ℝ≥0∞) ^ 128)⁻¹ = (2 : ℝ≥0∞) ^ 11 * (2 : ℝ≥0∞)⁻¹ ^ 139 := by
    rw [ENNReal.inv_pow, show (139 : ℕ) = 11 + 128 by rfl, pow_add, ← mul_assoc,
      two_pow_mul_inv_pow, one_mul]
  rw [h1]
  have hcast : (L : ℝ≥0∞) * (n : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 11 ≤ (epsIBNum4_120 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ g := by
    have h0 : ((L * n * 2 ^ 11 : ℕ) : ℝ≥0∞) ≤ ((epsIBNum4_120 * 2 ^ g : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at h0
    simpa only [Nat.cast_ofNat] using h0
  calc (L : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ g * ((n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 11 * (2 : ℝ≥0∞)⁻¹ ^ 139)))
      = ((L : ℝ≥0∞) * (n : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 11) * ((2 : ℝ≥0∞)⁻¹ ^ g * (2 : ℝ≥0∞)⁻¹ ^ 139) := by ring
    _ ≤ ((epsIBNum4_120 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ g) * ((2 : ℝ≥0∞)⁻¹ ^ g * (2 : ℝ≥0∞)⁻¹ ^ 139) := by gcongr
    _ = (epsIBNum4_120 : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ g * (2 : ℝ≥0∞)⁻¹ ^ g) * (2 : ℝ≥0∞)⁻¹ ^ 139) := by ring
    _ = (epsIBNum4_120 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139 := by rw [two_pow_mul_inv_pow, one_mul]

/-- Helper: `e2Sep` preserves any history invariant `Inv` depending only on `commits h`. -/
noncomputable def sepInvSpec (Inv : List Ev → Prop) (hInv : ∀ h c, Inv h → Inv (h ++ [Ev.sample c])) :
    Spec e2Sep Inv (fun _ h => Inv h) ε4 0 0 := by
  classical
  have hnm : NoMoves e2Sep := by
    unfold e2Sep
    exact NoMoves.sample fun _ => NoMoves.ret ()
  refine (Spec.ofNoMove (T := 0) hnm.noMove (e := 0) (by norm_num) fun h₀ hP => ?_).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl
  unfold VerifierProgram.escRet e2Sep
  simp only [VerifierProgram.retExp, VerifierProgram.sampleChallenge, VerifierProgram.bind,
    Bind.bind, Pure.pure]
  have h0 : ∀ c : E, (if Inv (h₀ ++ ([] ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) = 0 := fun c => by
    rw [List.nil_append]; exact if_pos (hInv h₀ c hP)
  have hsum : (∑ c : E, if Inv (h₀ ++ ([] ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) = 0 :=
    Finset.sum_eq_zero fun c _ => h0 c
  rw [hsum, mul_zero]

/-- Helper: `readScalar` preserves any invariant `Inv` closed under `.read`. -/
noncomputable def readScalarInvSpec (Inv : List Ev → Prop) (hInv : ∀ h x, Inv h → Inv (h ++ [Ev.read x]))
    {T : ℝ≥0∞} (hT : T ≤ ε4) :
    Spec VerifierProgram.readScalar Inv (fun _ h => Inv h) ε4 0 T :=
  Spec.readE (fun h x hD => hInv h x hD) hT

/-- **Soundness of 1-slice `ring4` over `ball4 laneFn`**:
from `commits.length = 1 ∧ Doomed (ball4 laneFn) (sl ∧ st)` to `commits.length = 1 ∧ Multiaffine ∧ Doomed (ball4 laneFn) out`
at `ε4, L = 0, T = 0`! -/
noncomputable def ringSpec4 (laneFn : List K → ℕ → E2) (gBatch : ℕ) (hg : gBatch ≤ 64)
    (sl : SliceClaim) (st : List StackClaim6)
    (hsl : sl.pt.length = 21) (hma : ∀ c ∈ st, c.Multiaffine 21)
    (hadm : L0_4 * (st.length + 2) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ gBatch) :
    Spec (ring4 gBatch sl st)
      (fun h => (commits h).length = 1 ∧
        Doomed (ball4 laneFn) (fun q => sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q) h)
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 21 ∧
        Doomed (ball4 laneFn) (fun q => out.Holds 21 q) h) ε4 0 0 := by
  classical
  let e : ℝ≥0∞ := grpEpsE L0_4 (st.length + 2) gBatch
  have he4 : e ≤ ε4 := grpEpsE_le_ε4 hadm
  have he1 : e < 1 := he4.trans_lt ε4_lt_one
  have hmle : ∀ o, (claimOf4 sl st o).Multiaffine 21 := fun o =>
    (Lvm6.multiaffine_iff_mle 21 _).mpr
      (claimOf4_mle sl st o hsl fun c hc => (Lvm6.multiaffine_iff_mle 21 c).mp (hma c hc))
  let Inv : List Ev → Prop := fun h =>
    (commits h).length = 1 ∧ Doomed (ball4 laneFn) (fun q => sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q) h
  have hInv_sample : ∀ h c, Inv h → Inv (h ++ [Ev.sample c]) := fun h c ⟨hl, hd⟩ => by
    have hne : commits h ≠ [] := by intro h0; rw [h0] at hl; simp at hl
    refine ⟨by rw [commits_append_sample]; exact hl, ?_⟩
    intro q hq
    rw [ball4_append laneFn hne] at hq
    exact hd q hq
  have hInv_read : ∀ h x, Inv h → Inv (h ++ [Ev.read x]) := fun h x ⟨hl, hd⟩ => by
    have hne : commits h ≠ [] := by intro h0; rw [h0] at hl; simp at hl
    refine ⟨by rw [commits_append_read]; exact hl, ?_⟩
    intro q hq
    rw [ball4_append laneFn hne] at hq
    exact hd q hq
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _; unfold VerifierProgram.require; split; exact NoMoves.ret (); exact NoMoves.fail
  have hnm : NoMoves (ringBody4 gBatch sl st) :=
    (noMoves_sampleN 17).bind fun _ => (hreq _).bind fun _ => NoMoves.ret _
  have hesc : ∀ h₀, Inv h₀ → VerifierProgram.escRet
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 21 ∧
        Doomed (ball4 laneFn) (fun q => out.Holds 21 q) h) h₀ [] (ringBody4 gBatch sl st) ≤ e := by
    intro h₀ ⟨hl, hpre⟩
    have hne : commits h₀ ≠ [] := by intro h0; rw [h0] at hl; simp at hl
    obtain ⟨hfin, hcard⟩ := ball4_card laneFn h₀
    have hstab : ∀ (p : VerifierProgram StackClaim6) (l : List Ev), commits l = [] →
        VerifierProgram.escRet (fun out h => (commits h).length = 1 ∧ out.Multiaffine 21 ∧
            Doomed (ball4 laneFn) (fun q => out.Holds 21 q) h) h₀ l p =
          VerifierProgram.escRet (fun out _ => out.Multiaffine 21 ∧
            Doomed (ball4 laneFn) (fun q => out.Holds 21 q) h₀) h₀ l p := by
      intro p
      induction p with
      | ret out =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        have hcm : (commits (h₀ ++ l)).length = 1 := by rw [commits_app, hcl, List.append_nil]; exact hl
        have hba : ball4 laneFn (h₀ ++ l) = ball4 laneFn h₀ := ball4_append laneFn hne l
        have hiff : ((commits (h₀ ++ l)).length = 1 ∧ out.Multiaffine 21 ∧
            Doomed (ball4 laneFn) (fun q => out.Holds 21 q) (h₀ ++ l)) ↔
            (out.Multiaffine 21 ∧ Doomed (ball4 laneFn) (fun q => out.Holds 21 q) h₀) := by
          simp [hcm, Doomed, hba]
        by_cases h1 : out.Multiaffine 21 ∧ Doomed (ball4 laneFn) (fun q => out.Holds 21 q) h₀
        · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
        · rw [ite_eq_right (fun hx => h1 (hiff.mp hx)), ite_eq_right h1]
      | fail => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | read _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | grind _ _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | commit _ _ _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | sample k ih =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        congr 1; refine Finset.sum_congr rfl fun c _ => ih c _ (by rw [commits_append_sample, hcl])
      | query i ps k ih =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        split
        · exact ih _ _ (by rw [commits_append_query, hcl])
        · rfl
    rw [hstab _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ringBody4 gBatch sl st = (VerifierProgram.sampleChallenges 17).bind
        (fun cs => (VerifierProgram.require (powOK gBatch (cs.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf4 sl st (ringOut4 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l => if powOK gBatch (l.headD 0) then
      (if Doomed (ball4 laneFn) (fun q => (claimOf4 sl st (ringOut4 l)).Holds 21 q) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) => VerifierProgram.retExp (fun o (_ : List Ev) =>
        @ite _ (o.Multiaffine 21 ∧ Doomed (ball4 laneFn) (fun q => o.Holds 21 q) h₀)
          (Classical.propDecidable _) (0 : ℝ≥0∞) 1) h []
        ((VerifierProgram.require (powOK gBatch (l.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf4 sl st (ringOut4 l)))) = fun l _ => G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp, hmle]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 17 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOK gBatch (f 0) ∧ (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q then 1 else 0 : ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut4_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => (if powOK gBatch (f 0) ∧
          (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q then 1 else 0 : ℝ≥0∞))
          (fun _ _ => zero_le) (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ ball4 laneFn h₀, (univ.filter fun f : Fin 17 → E => powOK gBatch (f 0) ∧
        (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q).card ≤
          2 ^ (64 - gBatch) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) := fun q hq =>
      (card_powOK_outOf17_le hg (fun y => (claimOf4 sl st (outL4 y)).Holds 21 q)).trans
        (Nat.mul_le_mul_left _ (card_bad4_le sl st hsl q (hpre q hq)))
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, ∑ q ∈ hfin.toFinset,
            (if powOK gBatch (f 0) ∧ (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 17 → E => powOK gBatch (f 0) ∧
              (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ _q ∈ hfin.toFinset,
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞) := by
          gcongr with q hq; exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ((L0_4 : ℝ≥0∞) *
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]; exact_mod_cast hcard
      _ = e := escape_arith17 L0_4 (st.length + 2) gBatch hg
  unfold ring4
  exact (sepInvSpec Inv hInv_sample).bind' fun _ =>
    (readScalarInvSpec Inv hInv_read he4).bind' fun _ =>
      (Spec.ofNoMove (T := 0) hnm.noMove he1 hesc).mono (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl

/-- **Unconditional tie-preserving soundness of 1-slice `ring4` over `ball4 laneFn`**:
every `q ∈ ball4 laneFn h` satisfying the batched output claim `out` also satisfies `sl` and every `c ∈ st`! -/
noncomputable def ringSpec4U (laneFn : List K → ℕ → E2) (gBatch : ℕ) (hg : gBatch ≤ 64)
    (sl : SliceClaim) (st : List StackClaim6)
    (hsl : sl.pt.length = 21) (hma : ∀ c ∈ st, c.Multiaffine 21)
    (hadm : L0_4 * (st.length + 2) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ gBatch) :
    Spec (ring4 gBatch sl st)
      (fun h => (commits h).length = 1)
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 21 ∧
        ∀ q ∈ ball4 laneFn h, out.Holds 21 q → sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q) ε4 0 0 := by
  classical
  let e : ℝ≥0∞ := grpEpsE L0_4 (st.length + 2) gBatch
  have he4 : e ≤ ε4 := grpEpsE_le_ε4 hadm
  have he1 : e < 1 := he4.trans_lt ε4_lt_one
  have hmle : ∀ o, (claimOf4 sl st o).Multiaffine 21 := fun o =>
    (Lvm6.multiaffine_iff_mle 21 _).mpr
      (claimOf4_mle sl st o hsl fun c hc => (Lvm6.multiaffine_iff_mle 21 c).mp (hma c hc))
  let Inv : List Ev → Prop := fun h => (commits h).length = 1
  have hInv_sample : ∀ h c, Inv h → Inv (h ++ [Ev.sample c]) := fun h c hl => by
    change (commits (h ++ [Ev.sample c])).length = 1; rw [commits_append_sample]; exact hl
  have hInv_read : ∀ h x, Inv h → Inv (h ++ [Ev.read x]) := fun h x hl => by
    change (commits (h ++ [Ev.read x])).length = 1; rw [commits_append_read]; exact hl
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _; unfold VerifierProgram.require; split; exact NoMoves.ret (); exact NoMoves.fail
  have hnm : NoMoves (ringBody4 gBatch sl st) :=
    (noMoves_sampleN 17).bind fun _ => (hreq _).bind fun _ => NoMoves.ret _
  let Tie : List Ev → StackClaim6 → Prop := fun h out =>
    ∀ q ∈ ball4 laneFn h, out.Holds 21 q → sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q
  have hesc : ∀ h₀, Inv h₀ → VerifierProgram.escRet
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 21 ∧ Tie h out) h₀ [] (ringBody4 gBatch sl st) ≤ e := by
    intro h₀ hl
    have hl' : (commits h₀).length = 1 := hl
    have hne : commits h₀ ≠ [] := by intro h0; rw [h0] at hl'; simp at hl'
    obtain ⟨hfin, hcard⟩ := ball4_card laneFn h₀
    have hstab : ∀ (p : VerifierProgram StackClaim6) (l : List Ev), commits l = [] →
        VerifierProgram.escRet (fun out h => (commits h).length = 1 ∧ out.Multiaffine 21 ∧ Tie h out) h₀ l p =
          VerifierProgram.escRet (fun out _ => out.Multiaffine 21 ∧ Tie h₀ out) h₀ l p := by
      intro p
      induction p with
      | ret out =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        have hcm : (commits (h₀ ++ l)).length = 1 := by rw [commits_app, hcl, List.append_nil]; exact hl
        have hba : ball4 laneFn (h₀ ++ l) = ball4 laneFn h₀ := ball4_append laneFn hne l
        have hiff : ((commits (h₀ ++ l)).length = 1 ∧ out.Multiaffine 21 ∧ Tie (h₀ ++ l) out) ↔
            (out.Multiaffine 21 ∧ Tie h₀ out) := by simp [hcm, Tie, hba]
        by_cases h1 : out.Multiaffine 21 ∧ Tie h₀ out
        · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
        · rw [ite_eq_right (fun hx => h1 (hiff.mp hx)), ite_eq_right h1]
      | fail => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | read _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | grind _ _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | commit _ _ _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | sample k ih =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        congr 1; refine Finset.sum_congr rfl fun c _ => ih c _ (by rw [commits_append_sample, hcl])
      | query i ps k ih =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        split
        · exact ih _ _ (by rw [commits_append_query, hcl])
        · rfl
    rw [hstab _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ringBody4 gBatch sl st = (VerifierProgram.sampleChallenges 17).bind
        (fun cs => (VerifierProgram.require (powOK gBatch (cs.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf4 sl st (ringOut4 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l => if powOK gBatch (l.headD 0) then
      (if Tie h₀ (claimOf4 sl st (ringOut4 l)) then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) => VerifierProgram.retExp (fun o (_ : List Ev) =>
        @ite _ (o.Multiaffine 21 ∧ Tie h₀ o) (Classical.propDecidable _) (0 : ℝ≥0∞) 1) h []
        ((VerifierProgram.require (powOK gBatch (l.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf4 sl st (ringOut4 l)))) = fun l _ => G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp, hmle]
    beta_reduce
    rw [hin, retExp_sampleN]
    let badBall := hfin.toFinset.filter fun q => ¬ (sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q)
    have hcover : ∀ f : Fin 17 → E, G (List.ofFn f) ≤ ∑ q ∈ badBall,
        (if powOK gBatch (f 0) ∧ (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q then 1 else 0 : ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut4_ofFn]
      split_ifs with hp ht
      · exact zero_le
      · simp only [Tie, not_forall] at ht
        obtain ⟨q, hq, hA, hnot⟩ := ht
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => (if powOK gBatch (f 0) ∧
          (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q then 1 else 0 : ℝ≥0∞))
          (fun _ _ => zero_le) (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.2 hq, hnot⟩))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ badBall, (univ.filter fun f : Fin 17 → E => powOK gBatch (f 0) ∧
        (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q).card ≤
          2 ^ (64 - gBatch) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) := fun q hq =>
      (card_powOK_outOf17_le hg (fun y => (claimOf4 sl st (outL4 y)).Holds 21 q)).trans
        (Nat.mul_le_mul_left _ (card_bad4_le sl st hsl q (Finset.mem_filter.mp hq).2))
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, ∑ q ∈ badBall,
            (if powOK gBatch (f 0) ∧ (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ q ∈ badBall,
            ((univ.filter fun f : Fin 17 → E => powOK gBatch (f 0) ∧
              (claimOf4 sl st (outL4 (outOf17 f))).Holds 21 q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ _q ∈ badBall,
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞) := by
          gcongr with q hq; exact_mod_cast hone q hq
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ((L0_4 : ℝ≥0∞) *
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          have hsub : badBall.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
          rw [← Set.ncard_eq_toFinset_card _ hfin] at hsub
          exact_mod_cast hsub.trans hcard
      _ = e := escape_arith17 L0_4 (st.length + 2) gBatch hg
  unfold ring4
  exact (sepInvSpec Inv hInv_sample).bind' fun _ =>
    (readScalarInvSpec Inv hInv_read he4).bind' fun _ =>
      (Spec.ofNoMove (T := 0) hnm.noMove he1 hesc).mono (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl

/-! ## 4. The 3 Concrete Inner4 Phases (`tree4Leaf`, `sponge4Pure`, `typed4Pure`) & `specInner4` -/

/-! ### 4a. `tree4Leaf` (`b = 0` `Leaf4` tree phase) -/

/-- The 12 21-variable column claims emitted by `Leaf4`'s tree phase (exact match to `ccGoLeaf4`). -/
def treeCols4 (h : Digest) (out : Lvm6.K.TreeOut) : List StackClaim6 :=
  (List.range 4).map (fun m => (fun pt => eqPt (out.ρ ++ [0] ++ bitsF m 3) pt,
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))) ++
  (List.range 4).map (fun m => (fun pt => eqPt (out.ρ ++ [0] ++ bitsF (4 + m) 3) pt,
      out.dd.getD (4 + m) 0)) ++
  (List.range 4).map (fun m => (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt,
      kF (K.ofLane (dLane h m))))

/-- Concrete `Leaf4` tree phase (`treeProg 18` projecting to 21-variable slice + 12 stack claims). -/
def tree4Leaf (x : Hdr4) : VerifierProgram (SliceClaim × List StackClaim6) :=
  Lvm6.K.treeProg 18 >>= fun out =>
  pure (⟨out.en.pt.take 21, fun z => out.en.s.getD z 0⟩, treeCols4 x.h out)

theorem stepMleK_append_zero (p : List E2) (hp : p.length = 21) (q : Stack) :
    stepMleK 22 (p ++ [0]) q = stepMleK 21 p q := by
  unfold stepMleK
  rw [show 2 ^ 22 = 2 ^ 21 + 2 ^ 21 by decide, Finset.sum_range_add]
  have hhi : ∑ x ∈ range (2 ^ 21), eqAtF (p ++ [0]) (2 ^ 21 + x) * kF (q (2 ^ 21 + x)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    rw [eqAtF_append, hp, show (2 ^ 21 + x) / 2 ^ 21 = 1 by omega]
    simp [eqAtF]
  rw [hhi, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [eqAtF_append, hp, Nat.div_eq_of_lt hx', eqAtF_mod p, hp, Nat.mod_eq_of_lt hx']
  simp [eqAtF]

theorem slices_append_zero (p : List E2) (hp : p.length = 21) (q : Stack) (i : ℕ) :
    ∑ x ∈ range (2 ^ 22), eqAtF (p ++ [0]) x * bitF ((q x).toBitVec.getLsbD i) =
      ∑ x ∈ range (2 ^ 21), eqAtF p x * bitF ((q x).toBitVec.getLsbD i) := by
  rw [show 2 ^ 22 = 2 ^ 21 + 2 ^ 21 by decide, Finset.sum_range_add]
  have hhi : ∑ x ∈ range (2 ^ 21), eqAtF (p ++ [0]) (2 ^ 21 + x) *
      bitF ((q (2 ^ 21 + x)).toBitVec.getLsbD i) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    rw [eqAtF_append, hp, show (2 ^ 21 + x) / 2 ^ 21 = 1 by omega]; simp [eqAtF]
  rw [hhi, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [eqAtF_append, hp, Nat.div_eq_of_lt hx', eqAtF_mod p, hp, Nat.mod_eq_of_lt hx']; simp [eqAtF]

theorem treeProg18_pt_last {l : List Ev} {out : Lvm6.K.TreeOut}
    (h : (Lvm6.K.treeProg 18).after l = some (.ret out)) :
    out.en.pt = out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4 ++ [0] := by
  unfold Lvm6.K.treeProg at h
  obtain ⟨δ, _, _, _, _, h⟩ := after_bind_ret h
  obtain ⟨ρ, _, _, _, _, h⟩ := after_bind_ret h
  obtain ⟨dd, _, _, _, _, h⟩ := after_bind_ret h
  obtain ⟨u, _, _, _, _, h⟩ := after_bind_ret h
  obtain ⟨o, _, _, _, _, h⟩ := after_bind_ret h
  obtain ⟨hd, _, _, _, _, h⟩ := after_bind_ret h
  obtain ⟨en, l1, l2, _, h1, h2⟩ := after_bind_ret h
  obtain ⟨_, hr⟩ := after_ret_eq h2
  injection hr with hr
  have hout : out.hd = hd ∧ out.en = en := by
    rw [hr]; exact ⟨rfl, rfl⟩
  rw [hout.1, hout.2]
  unfold Lvm6.K.treeEnd6 at h1
  obtain ⟨lv, _, _, _, _, h1⟩ := after_bind_ret h1
  obtain ⟨s, _, _, _, _, h1⟩ := after_bind_ret h1
  obtain ⟨_, _, _, _, _, h1⟩ := after_bind_ret h1
  obtain ⟨_, hen⟩ := after_ret_eq h1
  injection hen with hen
  rw [hen]

theorem treeClaims_of_holds4 {h : Digest} {out : Lvm6.K.TreeOut} (hs : Lvm6.K.TreeShape 18 out)
    (hpt0 : out.en.pt = out.en.pt.take 21 ++ [0]) {q : Stack}
    (hSl : (⟨out.en.pt.take 21, fun z => out.en.s.getD z 0⟩ : SliceClaim).Holds 21 q)
    (hC : ∀ c ∈ treeCols4 h out, c.Holds 21 q) : Lvm6.K.TreeClaims 18 q h out := by
  have hρ : out.ρ.length = 17 := hs.2.1
  have hptLen : out.en.pt.length = 22 := hs.2.2.2.2.2.2.2.1
  have hpt21 : (out.en.pt.take 21).length = 21 := by simp [hptLen]
  refine ⟨fun c hc => ?_, hptLen, hs.2.2.2.2.2.2.2.2, fun i hi => ?_⟩
  · simp only [Lvm6.K.treeCols, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · have hl : (out.ρ ++ [0] ++ bitsF m 3).length = 21 := by simp [hρ]
      have h1 := hC _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)))
      have hp := Lvm6.SP.pt_holds hl h1
      refine ⟨by simp [hρ], ?_⟩
      rw [stepMleK_append_zero _ hl q, hp]
    · have hl : (out.ρ ++ [0] ++ bitsF (4 + m) 3).length = 21 := by simp [hρ]
      have h1 := hC _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)))
      have hp := Lvm6.SP.pt_holds hl h1
      refine ⟨by simp [hρ], ?_⟩
      rw [stepMleK_append_zero _ hl q, hp]
    · have hl : (bitsF 0 18 ++ bitsF (4 + m) 3 : List E2).length = 21 := by simp
      have h1 := hC _ (List.mem_append_right _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))
      have hp := Lvm6.SP.pt_holds hl h1
      refine ⟨by simp, ?_⟩
      rw [stepMleK_append_zero _ hl q, hp]
  · have h1 := hSl ⟨i, hi⟩
    dsimp only at h1
    rw [hpt0, slices_append_zero _ hpt21 q i, ← h1,
      Fin.sum_univ_eq_sum_range (fun x => eqPt (out.en.pt.take 21) (boolPt 21 x) * bitE (q x) i)]
    refine Finset.sum_congr rfl fun x _ => by rw [Lvm6.SP.eqPtN hpt21, Lvm6.K.bitE_eq]

/-- **Soundness of `tree4Leaf` over `cands4 lane4KTree96`**:
from `pinned4` + `Doomed (cands4) (TreeOkG 18 · x.h)` to `pinned4` + shape + `Multiaffine 21` +
`Doomed (ball4) (sl ∧ c0 ++ cols)` at `ε4, L = 0, T = 0`! -/
noncomputable def tree4Leaf_spec (x : Hdr4) :
    Spec (tree4Leaf x)
      (fun h => (commits h).length = 1 ∧ pinned4 lane4KTree96 h ∧
        Doomed (cands4 lane4KTree96) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 lane4KTree96 h ∧
        out.1.pt.length = 21 ∧ out.2.length = 12 ∧ (∀ c ∈ out.2, c.Multiaffine 21) ∧
        Doomed (cands4 lane4KTree96) (fun q => out.1.Holds 21 q ∧ ∀ c ∈ out.2, c.Holds 21 q) h)
      ε4 0 0 := by
  have hS : Lvm6.DoomSpec (Lvm6.K.treeProg 18) (fun q => Lvm6.K.TreeOkG 18 q x.h)
      (fun out q => Lvm6.K.TreeShape 18 out ∧ Lvm6.K.TreeClaims 18 q x.h out) := by
    refine Lvm6.K.doomSpec_of fun C hst hcard stk R => ?_
    obtain ⟨S⟩ := Lvm6.K.treeSpec 18 (by decide) (by decide) C hst hcard stk x.h R 0 zero_le
    exact ⟨S.mono (fun _ h => h) (fun out _ ⟨hs, hd⟩ => Doomed.mono hd fun q ⟨⟨_, hc⟩, hR⟩ => ⟨hc, hR⟩)
      le_rfl le_rfl le_rfl⟩
  -- Better: keep `TreeShape` as a history-level postcondition directly via `doomSpec_of` + `traceAnd`!
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 lane4KTree96 h
  have hG : ∀ h₀ l, G h₀ → cands4 lane4KTree96 (h₀ ++ l) = cands4 lane4KTree96 h₀ :=
    fun h₀ l ⟨_, hp⟩ => cands4_append lane4KTree96 hp.1 l
  have hsub : ∀ h, G h → (cands4 lane4KTree96 h).Subsingleton := fun _ ⟨_, hp⟩ => hp.2
  have hnc : Lvm6.Stmt.noCommit (Lvm6.K.treeProg 18) := Lvm6.K.treeProg_noCommit 18
  -- Build directly from `treeSpec 18` via `listSpec_of` keeping `TreeShape 18 out`:
  have hraw : Spec (Lvm6.K.treeProg 18)
      (fun h => G h ∧ Doomed (cands4 lane4KTree96) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
      (fun out h => G h ∧ Lvm6.K.TreeShape 18 out ∧
        out.en.pt = out.en.pt.take 21 ++ [0] ∧
        Doomed (cands4 lane4KTree96) (fun q => Lvm6.K.TreeClaims 18 q x.h out) h) ε4 0 0 := by
    have hD : Spec (Lvm6.K.treeProg 18)
        (fun h => G h ∧ Doomed (cands4 lane4KTree96) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
        (fun out h => Lvm6.K.TreeShape 18 out ∧
          Doomed (cands4 lane4KTree96) (fun q => Lvm6.K.TreeClaims 18 q x.h out) h) ε4 0 0 := by
      have h1 := (Lvm6.listSpec_of (L₀ := 1) (Q := Lvm6.K.TreeShape 18)
        (Pre' := fun q => Lvm6.K.TreeOkG 18 q x.h)
        (Post' := fun out q => Lvm6.K.TreeClaims 18 q x.h out)
        (fun {β} _ C hst hcard stk => by
          obtain ⟨S⟩ := Lvm6.K.treeSpec 18 (by decide) (by decide) C hst hcard stk x.h (fun _ => True) 0 zero_le
          exact ⟨S⟩)
        (cands4 lane4KTree96) G hG
        (fun h hg => ⟨(hsub h hg).finite, by
          rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
          · rw [he]; simp
          · rw [hq]; simp⟩)).some
      exact h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl
    refine (hD.traceAnd (fun out h => G h ∧ out.en.pt = out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4 ++ [0])
      (fun h₀ l out ⟨hG0, _⟩ hr ha => ⟨⟨by rw [commits_app, hnc h₀ l hr, List.append_nil]; exact hG0.1, pinned4_append lane4KTree96 hG0.2 l⟩,
        treeProg18_pt_last ha⟩)).mono (fun _ h => h) (fun out h ⟨⟨hs, hd⟩, hG', hpt⟩ => ?_) le_rfl le_rfl le_rfl
    have hlen21 : (out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4).length = 21 := by
      have hϱ : out.en.ϱ.length = 8 := hs.2.2.2.2.2.2.1
      have hcl : out.hd.claim.point.length = 14 := hs.2.2.2.2.2.1.2.1
      simp only [List.length_append, List.length_take, List.length_drop, hϱ, hcl]
      omega
    have hpt0 : out.en.pt = out.en.pt.take 21 ++ [0] := by
      conv_lhs => rw [hpt]
      rw [hpt, List.take_left' hlen21]
    exact ⟨hG', hs, hpt0, hd⟩
  unfold tree4Leaf
  refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
  refine (Spec.ret _).mono (fun h ⟨hG', hs, hpt0, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hs.2.2.2.2.2.2.2.1], by simp [treeCols4], fun c hc => ?_, ?_⟩
  · simp only [treeCols4, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
    · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
    · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
    · exact multiaffine_eqPt21 _ (by simp) _
  · exact Doomed.mono hd fun q ⟨hSl, hC⟩ => treeClaims_of_holds4 hs hpt0 hSl hC

/-- Unconditional shape + `Multiaffine 21` + `noCommit` spec for `tree4Leaf` (no `Doomed` precondition!). -/
noncomputable def tree4Leaf_shape_spec (x : Hdr4) :
    Spec (tree4Leaf x)
      (fun h => (commits h).length = 1 ∧ pinned4 lane4KTree96 h)
      (fun out h => (commits h).length = 1 ∧ pinned4 lane4KTree96 h ∧
        out.1.pt.length = 21 ∧ out.2.length = 12 ∧ (∀ c ∈ out.2, c.Multiaffine 21)) ε4 0 0 := by
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 lane4KTree96 h
  have hnc : Lvm6.Stmt.noCommit (Lvm6.K.treeProg 18) := Lvm6.K.treeProg_noCommit 18
  have hraw : Spec (Lvm6.K.treeProg 18) G (fun out h => G h ∧ Lvm6.K.TreeShape 18 out) ε4 0 0 := by
    have h1 := (Lvm6.listSpec_of (L₀ := 1) (Q := Lvm6.K.TreeShape 18)
      (Pre' := fun q => Lvm6.K.TreeOkG 18 q x.h)
      (Post' := fun out q => Lvm6.K.TreeClaims 18 q x.h out)
      (fun {β} _ C hst hcard stk => by
        obtain ⟨S⟩ := Lvm6.K.treeSpec 18 (by decide) (by decide) C hst hcard stk x.h (fun _ => True) 0 zero_le
        exact ⟨S⟩)
      (fun _ => (∅ : Set Stack)) G (fun _ _ _ => rfl) (fun _ _ => ⟨Set.finite_empty, by simp⟩)).some
    refine ((h1.mono (fun _ hg => ⟨hg, fun _ hq => absurd hq (Set.notMem_empty _)⟩)
      (fun _ _ h => h.1) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
      (fun _ h => G h)
      (fun h₀ l _ hG0 hr _ => ⟨by rw [commits_app, hnc h₀ l hr, List.append_nil]; exact hG0.1,
        pinned4_append lane4KTree96 hG0.2 l⟩)).mono (fun _ h => h) (fun _ _ ⟨hs, hG'⟩ => ⟨hG', hs⟩)
      le_rfl le_rfl le_rfl
  unfold tree4Leaf
  refine hraw.bind' fun out => (Spec.ret _).mono (fun h ⟨hG', hs⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hs.2.2.2.2.2.2.2.1], by simp [treeCols4], fun c hc => ?_⟩
  simp only [treeCols4, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
  · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
  · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
  · exact multiaffine_eqPt21 _ (by simp) _

/-! ### 4b. `sponge4Pure` (`b ∈ {1, 2}` `Pure4` `S = 3, D = 8` sponge + 2-half link phase) -/

/-- The 32 21-variable stack claims emitted by `Pure4`'s sponge + 2-half link phase (exact match to `ccGoPure4`). -/
def spClaims4 (sp : Lvm6.K.SpOut) (lk : Link2Out) : List StackClaim6 :=
  let rS := sp.1
  let lam := lk.kchal.drop 12
  let rho' := lk.shift
  [(fun pt => eqPt (rS ++ sp.2.2.1.ϱm ++ [0, 0]) pt, sp.2.2.1.cout)] ++
  ((List.range 25).map fun l => (fun pt => eqPt (rS ++ bitsF (96 + l) 9) pt, sp.2.1.getD l 0)) ++
  [(fun pt => ∑ l ∈ range 25, eqAtF lam l * eqPt (rho' ++ bitsF (96 + l) 9) pt, lk.vals.getD 0 0),
   (fun pt => ∑ l ∈ range 25, eqAtF lam l * eqPt (rho' ++ bitsF l 9) pt, lk.vals.getD 1 0),
   (fun pt => ∑ p ∈ (range 17 ×ˢ range 2) ×ˢ range 1590,
      (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
        eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, lk.vals.getD 2 0),
   (fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPt ((rho'.take 9 ++ [rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 3 0),
   (fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPt ((rho'.take 6 ++ [0, 0, 0, rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 4 0),
   (fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPt ((rho'.take 2 ++ [1, 1, 1, 1, 0, 0, 0, rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 5 0)]

/-- Concrete `Pure4` sponge phase (`spongePhaseInner4 isB2` projecting to 21-variable slice + 32 stack claims). -/
def sponge4Pure (isB2 : Bool) (_x : Hdr4) : VerifierProgram (SliceClaim × List StackClaim6) :=
  spongePhaseInner4 isB2 >>= fun out =>
  pure (⟨out.1.2.2.2.pt ++ [0, 0], fun z => out.1.2.2.2.s.getD z 0⟩, spClaims4 out.1 out.2)

theorem stepMleK_append_zero2 (p : List E2) (hp : p.length = 19) (q : Stack) :
    stepMleK 21 (p ++ [0, 0]) q = stepMleK 19 p q := by
  have h1 := Lvm6.SP.blockN (m := 21) (h := 19) (k := 2) (o := 0) hp rfl (by decide) q
  have hb : (bitsF 0 2 : List E2) = [0, 0] := by simp [bitsF]
  rw [hb] at h1
  simpa using h1

theorem spPhaseClaims_of_holds4 {out : Lvm6.K.SpOut × Link2Out}
    (hSp : SpongeShapeD8 12 out.1)
    (hkc : out.2.kchal.length = 17) (hsh : out.2.shift.length = 12) (hvs : out.2.vals.length = 6)
    {q : Stack}
    (hSl : (⟨out.1.2.2.2.pt ++ [0, 0], fun z => out.1.2.2.2.s.getD z 0⟩ : SliceClaim).Holds 21 q)
    (hC : ∀ c ∈ spClaims4 out.1 out.2, c.Holds 21 q) :
    SpPhaseClaimsInner4 out q := by
  obtain ⟨hr, hv, hSp3, hSp4, hϱm, hSp6, hpt, hsl⟩ := hSp
  have hmemLk : ∀ c ∈ [
      (fun pt => ∑ l ∈ range 25, eqAtF (out.2.kchal.drop 12) l * eqPt (out.2.shift ++ bitsF (96 + l) 9) pt, out.2.vals.getD 0 0),
      (fun pt => ∑ l ∈ range 25, eqAtF (out.2.kchal.drop 12) l * eqPt (out.2.shift ++ bitsF l 9) pt, out.2.vals.getD 1 0),
      (fun pt => ∑ p ∈ (range 17 ×ˢ range 2) ×ˢ range 1590,
        (eqAtF (out.2.kchal.drop 12) p.1.1 * eqAtF [out.2.shift.getD 11 0] p.1.2 * eqAtF (out.2.shift.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, out.2.vals.getD 2 0),
      (fun pt => ∑ l ∈ range 17, eqAtF (out.2.kchal.drop 12) l * eqPt ((out.2.shift.take 9 ++ [out.2.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, out.2.vals.getD 3 0),
      (fun pt => ∑ l ∈ range 17, eqAtF (out.2.kchal.drop 12) l * eqPt ((out.2.shift.take 6 ++ [0, 0, 0, out.2.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, out.2.vals.getD 4 0),
      (fun pt => ∑ l ∈ range 17, eqAtF (out.2.kchal.drop 12) l * eqPt ((out.2.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, out.2.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, out.2.vals.getD 5 0)],
      c ∈ spClaims4 out.1 out.2 := fun c hc => List.mem_append_right _ hc
  refine ⟨⟨hr, hv, hSp3, hSp4, hϱm, hSp6, hpt, hsl⟩, hkc, hsh, hvs,
    ⟨⟨by simp [hr, hϱm], ?_⟩, ⟨hpt, hsl, fun i hi => ?_⟩, fun l hl => ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hc0 := Lvm6.SP.pt_holds (p := out.1.1 ++ out.1.2.2.1.ϱm ++ [0, 0]) (by simp [hr, hϱm])
      (hC _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
    rwa [stepMleK_append_zero2 (out.1.1 ++ out.1.2.2.1.ϱm) (by simp [hr, hϱm]) q] at hc0
  · have h1 := hSl ⟨i, hi⟩
    dsimp only at h1
    have hlen : (out.1.2.2.2.pt ++ [0, 0] : List E2).length = 21 := by simp [hpt]
    rw [← h1, Fin.sum_univ_eq_sum_range (fun x => eqPt (out.1.2.2.2.pt ++ [0, 0]) (boolPt 21 x) * bitE (q x) i)]
    have h2 : ∑ x ∈ range (2 ^ 21), eqPt (out.1.2.2.2.pt ++ [0, 0]) (boolPt 21 x) * bitE (q x) i =
        ∑ x ∈ range (2 ^ 21), eqAtF (out.1.2.2.2.pt ++ bitsF 0 2) x * bitF ((q x).toBitVec.getLsbD i) := by
      refine Finset.sum_congr rfl fun x _ => by rw [Lvm6.SP.eqPtN hlen, Lvm6.K.bitE_eq]; simp [bitsF]
    rw [h2, Lvm6.SP.sum_block hpt (by decide : 0 < 2 ^ 2)]
    simp [spOf4]
  · have h1 := Lvm6.SP.pt_holds (p := out.1.1 ++ bitsF (96 + l) 9) (by simp [hr])
      (hC _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [Lvm6.SP.blockN (m := 21) hr rfl (by omega)] at h1
    exact h1
  · have h1 := Lvm6.SP.sum_holds (range 25) (fun l => eqAtF (out.2.kchal.drop 12) l)
      (fun l => out.2.shift ++ bitsF (96 + l) 9) (fun l _ => by simp [hsh])
      (hC _ (hmemLk _ List.mem_cons_self))
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Lvm6.SP.blockN (m := 21) hsh rfl (by omega), Lvm6.SP.stepMleF_eq]; rfl
  · have h1 := Lvm6.SP.sum_holds (range 25) (fun l => eqAtF (out.2.kchal.drop 12) l)
      (fun l => out.2.shift ++ bitsF l 9) (fun l _ => by simp [hsh])
      (hC _ (hmemLk _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Lvm6.SP.blockN (m := 21) hsh rfl (by omega), Lvm6.SP.stepMleF_eq]; rfl
  · have h1 := Lvm6.SP.sum_holds ((range 17 ×ˢ range 2) ×ˢ range 1590)
      (fun p => eqAtF (out.2.kchal.drop 12) p.1.1 * eqAtF [out.2.shift.getD 11 0] p.1.2 * eqAtF (out.2.shift.take 11) p.2)
      (fun p => bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) (fun _ _ => by simp)
      (hC _ (hmemLk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [← h1, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have hlt21 : 17 * x + l + 2 ^ 15 * (10 + t) < 2 ^ 21 := by omega
    rw [Lvm6.SP.stepMleK_bits hlt21]
    unfold mOf4
    ring
  · have h1 := Lvm6.SP.sum_holds (range 17) (fun l => eqAtF (out.2.kchal.drop 12) l)
      (fun l => (out.2.shift.take 9 ++ [out.2.shift.getD 11 0]) ++ bitsF (1536 + l) 11) (fun l _ => by simp [hsh])
      (hC _ (hmemLk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Lvm6.SP.blockN (m := 21) (by simp [hsh]) rfl (by omega), Lvm6.SP.stepMleF_eq]; rfl
  · have h1 := Lvm6.SP.sum_holds (range 17) (fun l => eqAtF (out.2.kchal.drop 12) l)
      (fun l => (out.2.shift.take 6 ++ [0, 0, 0, out.2.shift.getD 11 0]) ++ bitsF (1536 + l) 11) (fun l _ => by simp [hsh])
      (hC _ (hmemLk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Lvm6.SP.blockN (m := 21) (by simp [hsh]) rfl (by omega), Lvm6.SP.stepMleF_eq]; rfl
  · have h1 := Lvm6.SP.sum_holds (range 17) (fun l => eqAtF (out.2.kchal.drop 12) l)
      (fun l => (out.2.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, out.2.shift.getD 11 0]) ++ bitsF (1536 + l) 11) (fun l _ => by simp [hsh])
      (hC _ (hmemLk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Lvm6.SP.blockN (m := 21) (by simp [hsh]) rfl (by omega), Lvm6.SP.stepMleF_eq]; rfl

theorem spClaims4_multiaffine {sp : Lvm6.K.SpOut} {lk : Link2Out}
    (hSp : SpongeShapeD8 12 sp) (hsh : lk.shift.length = 12) :
    ∀ c ∈ spClaims4 sp lk, c.Multiaffine 21 := by
  intro c hc
  simp only [spClaims4, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | ⟨l, _, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact multiaffine_eqPt21 _ (by simp [hSp.1, hSp.2.2.2.2.1]) _
  · exact multiaffine_eqPt21 _ (by simp [hSp.1]) _
  · exact multiaffine_sum21 (range 25) _ _ (fun l _ => by simp [hsh]) _
  · exact multiaffine_sum21 (range 25) _ _ (fun l _ => by simp [hsh]) _
  · exact multiaffine_sum21 ((range 17 ×ˢ range 2) ×ˢ range 1590) _ _ (fun _ _ => by simp) _
  · exact multiaffine_sum21 (range 17) _ _ (fun l _ => by simp [hsh]) _
  · exact multiaffine_sum21 (range 17) _ _ (fun l _ => by simp [hsh]) _
  · exact multiaffine_sum21 (range 17) _ _ (fun l _ => by simp [hsh]) _

/-- **Soundness of `sponge4Pure` over `cands4 (lane4KContig 98)`** (carrying any extra predicate `R`!). -/
noncomputable def sponge4Pure_spec (isB2 : Bool) (x : Hdr4) (R : Stack → Prop) :
    Spec (sponge4Pure isB2 x)
      (fun h => (commits h).length = 1 ∧ pinned4 (lane4KContig 98) h ∧
        Doomed (cands4 (lane4KContig 98)) (fun q => SGoodInner4 isB2 q ∧ R q) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 (lane4KContig 98) h ∧
        out.1.pt.length = 21 ∧ out.2.length = 32 ∧ (∀ c ∈ out.2, c.Multiaffine 21) ∧
        Doomed (cands4 (lane4KContig 98)) (fun q => (out.1.Holds 21 q ∧ ∀ c ∈ out.2, c.Holds 21 q) ∧ R q) h)
      ε4 0 0 := by
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 (lane4KContig 98) h
  have hG : ∀ h₀ l, G h₀ → cands4 (lane4KContig 98) (h₀ ++ l) = cands4 (lane4KContig 98) h₀ :=
    fun h₀ l ⟨_, hp⟩ => cands4_append (lane4KContig 98) hp.1 l
  have hsub : ∀ h, G h → (cands4 (lane4KContig 98) h).Subsingleton := fun _ ⟨_, hp⟩ => hp.2
  have hraw : Spec (spongePhaseInner4 isB2)
      (fun h => G h ∧ Doomed (cands4 (lane4KContig 98)) (fun q => SGoodInner4 isB2 q ∧ R q) h)
      (fun out h => G h ∧ SpongeShapeD8 12 out.1 ∧ out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6 ∧
        Doomed (cands4 (lane4KContig 98)) (fun q => SpPhaseClaimsInner4 out q ∧ R q) h) ε4 0 0 := by
    have h1 := (Lvm6.listSpec_of (p := spongePhaseInner4 isB2) (L₀ := 1) (Q := fun out : Lvm6.K.SpOut × Link2Out =>
        SpongeShapeD8 12 out.1 ∧ out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6)
      (Pre' := fun q => SGoodInner4 isB2 q ∧ R q)
      (Post' := fun out q => SpPhaseClaimsInner4 out q ∧ R q)
      (fun {β} _ C hst hcard stk => by
        unfold spongePhaseInner4
        obtain ⟨Ssp⟩ := spongeSpecD8 12 25 (by norm_num) (by norm_num) C hst hcard
          (fun q => spOf4 (stk q)) (fun q => yOf4 (stk q))
          (fun q => LinkRelInner4 isB2 (stk q) ∧ R (stk q) ∧ True) 0 zero_le
        refine ⟨(Ssp.mono (fun _ hd => Doomed.mono hd fun q ⟨h1, h2, hlk, hR, _⟩ => ⟨⟨⟨h1, h2, hlk⟩, hR⟩, trivial⟩)
          (fun _ _ h' => h') le_rfl le_rfl le_rfl).bind' fun sp => ?_⟩
        by_cases hsh : SpongeShapeD8 12 sp
        · let Slk := (ksLinkSpec2 hst hcard isB2
            (fun q => spOf4 (stk q)) (fun q i l => yOf4 (stk q) l i)
            (fun q => mOf4 (stk q)) (fun q => xOf4 (stk q))
            (fun q => SpongeClaimsD8 12 25 (spOf4 (stk q)) (yOf4 (stk q)) sp ∧ R (stk q) ∧ True)).some
          refine (Slk.mono (fun _ hd => Doomed.mono hd.2 fun q ⟨hlk, hsp, hR, _⟩ => ⟨hsp, hlk, hR, trivial⟩)
            (fun _ _ h' => h') le_rfl le_rfl le_rfl).bind' fun lk => ?_
          exact (Spec.ret (sp, lk)).mono
            (fun _ hd => ⟨⟨hsh, hd.1, hd.2.1, hd.2.2.1⟩,
              Doomed.mono hd.2.2.2 fun q ⟨⟨⟨_, _, _, _, hsp, hlk⟩, hR⟩, _⟩ => ⟨hlk, hsp, hR, trivial⟩⟩)
            (fun _ _ h' => h') le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ hd => hsh hd.1) (fun _ _ h' => h') le_rfl le_rfl le_rfl)
      (cands4 (lane4KContig 98)) G hG
      (fun h hg => ⟨(hsub h hg).finite, by
        rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
        · rw [he]; simp
        · rw [hq]; simp⟩)).some
    refine ((h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
      (fun _ h => G h) (fun h₀ l _ ⟨hG0, _⟩ hr _ =>
        ⟨by rw [commits_app, spongePhaseInner4_noCommit isB2 h₀ l hr, List.append_nil]; exact hG0.1,
         pinned4_append (lane4KContig 98) hG0.2 l⟩)).mono
      (fun _ h => h) (fun out h ⟨⟨⟨hS, hkc, hsh, hvs⟩, hd⟩, hG'⟩ => ⟨hG', hS, hkc, hsh, hvs, hd⟩)
      le_rfl le_rfl le_rfl
  unfold sponge4Pure
  refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
  refine (Spec.ret _).mono (fun h ⟨hG', hS, hkc, hsh, hvs, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hS.2.2.2.2.2.2.1], by simp [spClaims4],
    spClaims4_multiaffine hS hsh, Doomed.mono hd fun q ⟨⟨hSl, hC⟩, hR⟩ =>
      ⟨spPhaseClaims_of_holds4 hS hkc hsh hvs hSl hC, hR⟩⟩

/-! ### 4c. `zeroProgQ2_3` (`e2Reads 3` matching `typedPart2` / `zero6_2`) & `typed4Pure` -/

/-- Exact 2-child zerocheck reading all 3 values `[A, B, C]` (`rnd4 3 2` in `typedPart2`, matching `zero6_2`). -/
def zeroProgQ2_3 : VerifierProgram (List E2 × List E2) :=
  e2Samples Lvm6.Ty.gTau Lvm6.PhB.xVars2 >>= fun τ =>
  sumcheckE2 Lvm6.Ty.gZero 0 3 (τ.map some) >>= fun rf =>
  e2Reads 3 >>= fun v =>
  VerifierProgram.require (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0) >>= fun _ =>
  pure (rf.1, v)

noncomputable def zeroSpecQ2_3 {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
    (Q0 : Lvm.Loop.Program) (lay0 : Lvm.Typed.Lay) (Q1 : Lvm.Loop.Program) (lay1 : Lvm.Typed.Lay)
    (zq : β → ℕ → ℕ → Lvm.FK) (R : β → Prop)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hτ : (L₀ : ℝ≥0∞) * errG Lvm6.Ty.gTau 1 + 0 ≤ εmax)
    (hz : (L₀ : ℝ≥0∞) * errG Lvm6.Ty.gZero 2 + 0 ≤ εmax) (hT : T ≤ εmax) :
    Spec zeroProgQ2_3 (Doomed C (fun q => ZeroOnF (Lvm6.PhB.deltaQ2 Q0 lay0 Q1 lay1 (zq q)) [] Lvm6.PhB.xVars2 ∧ R q))
      (fun r h => r.1.length = Lvm6.PhB.xVars2 ∧ r.2.length = 3 ∧
        Doomed C (fun q => r.2 = Lvm6.PhB.vals3Q2 Q0 lay0 Q1 lay1 (zq q) r.1 ∧ R q) h) εmax 0 T := by
  unfold zeroProgQ2_3
  refine (zeroSpecE2 (T := 0) hst hcard (g := Lvm6.Ty.gTau) (by norm_num)
    (fun q => Lvm6.PhB.deltaQ2 Q0 lay0 Q1 lay1 (zq q)) R (n := Lvm6.PhB.xVars2) (m := Lvm6.PhB.xVars2 - 1)
    (by norm_num) hτ).bind' fun τ => ?_
  exact if hτl : τ.length = Lvm6.PhB.xVars2 then
    ((Lvm.E2T.eqSumcheckGSpec (T := 0) hst hcard R
        (Fm := fun q acc => Lvm.E2T.eqCubeSumF τ Lvm6.PhB.xVars2 (Lvm6.PhB.zeroGQ2 Q0 lay0 Q1 lay1 (zq q)) acc)
        (Lvm.E2T.eqCubeSumF_eqFamily τ Lvm6.PhB.xVars2 2 hτl _ fun q pre post =>
          Lvm6.PhB.polyLEF_zeroGQ2 Q0 lay0 Q1 lay1 (zq q) pre post)
        (count := 3) (by norm_num) (by norm_num) (g := Lvm6.Ty.gZero) (by norm_num) hz τ [] 0 (by simp)).mono
      (fun _ hp => Doomed.mono hp.2 fun q hq => ⟨fun v hv => by
          rw [hτl, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hv
          rw [hv, ← Lvm6.PhB.zeroGQ2_cube Q0 lay0 Q1 lay1 (zq q) hτl]
          exact hq.1.symm, hq.2⟩)
      (fun _ _ h => h) le_rfl le_rfl zero_le).bind' fun rf =>
    if hrf : rf.1.length = Lvm6.PhB.xVars2 then
      ((e2ReadsSpec hst (fun q => rf.2 = Lvm.E2T.eqCubeSumF τ Lvm6.PhB.xVars2
          (Lvm6.PhB.zeroGQ2 Q0 lay0 Q1 lay1 (zq q)) ([] ++ rf.1) ∧ R q) hT 2).mono
        (fun _ hp => hp.2) (fun _ _ h => h) le_rfl zero_le le_rfl).bind' fun v =>
        (Spec.require (Pre := fun h => v.length = 3 ∧ Doomed C (fun q =>
            rf.2 = Lvm.E2T.eqCubeSumF τ Lvm6.PhB.xVars2 (Lvm6.PhB.zeroGQ2 Q0 lay0 Q1 lay1 (zq q)) ([] ++ rf.1) ∧ R q) h)
          (Post := fun _ h => v.length = 3 ∧
            Doomed C (fun q => v = Lvm6.PhB.vals3Q2 Q0 lay0 Q1 lay1 (zq q) rf.1 ∧ R q) h)
          fun _ hp hc => ⟨hp.1, Doomed.mono hp.2 fun q hq => ⟨by
            rw [List.nil_append, Lvm.E2T.eqCubeSumF_full _ _ _ hrf hτl, hc, Lvm6.PhB.zeroGQ2, hq.1]; rfl, hq.2⟩⟩).bind' fun _ =>
          (Spec.ret (Post := fun r h => r.1.length = Lvm6.PhB.xVars2 ∧ r.2.length = 3 ∧
              Doomed C (fun q => r.2 = Lvm6.PhB.vals3Q2 Q0 lay0 Q1 lay1 (zq q) r.1 ∧ R q) h) (rf.1, v)).mono
            (fun _ hp => ⟨hrf, hp⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp => hrf (hp.1.trans (by simp [hτl]))) (fun _ _ h => h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp => hτl (hp.1.trans (by norm_num))) (fun _ _ h => h) le_rfl zero_le le_rfl

/-- Exact 2-child `Pure4` typed verifier program matching `typedPart2` / `ty6_2` (`e2Reads 3` in zerocheck!). -/
def ty2Inner4Prog3 (QP : Lvm.Loop.Program) (layP : Lvm.Typed.Lay)
    (QL : Lvm.Loop.Program) (layL : Lvm.Typed.Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) : VerifierProgram Ty2Out :=
  zeroProgQ2_3 >>= fun z =>
  wire2Inner4Prog isB2 virtFn z.1 z.2 >>= fun w =>
  qaccBothProg QP layP QL layL yIn aIn (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1 >>= fun _ =>
  pure ⟨z.1, w.2.1.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩

theorem ty2Inner4Prog3_noCommit (QP : Lvm.Loop.Program) (layP : Lvm.Typed.Lay)
    (QL : Lvm.Loop.Program) (layL : Lvm.Typed.Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) :
    Lvm6.Stmt.noCommit (ty2Inner4Prog3 QP layP QL layL isB2 virtFn aIn yIn) := by
  have nc_zero : zeroProgQ2_3.NoCommit := by
    unfold zeroProgQ2_3
    generalize Lvm6.PhB.xVars2 = nx
    generalize (3 : ℕ) = n3
    exact Lvm6.K.nc_bind' (Lvm6.K.nc_e2Samples _ _) fun _ =>
      Lvm6.K.nc_bind' (Lvm6.K.nc_sumcheckE2 _ _ _ _) fun _ =>
        Lvm6.K.nc_bind' (Lvm6.K.nc_e2Reads _) fun _ =>
          Lvm6.K.nc_bind' (Lvm6.K.nc_require _) fun _ => Lvm6.K.nc_ret _
  have nc_wire : ∀ rx v, (wire2Inner4Prog isB2 virtFn rx v).NoCommit := fun _ _ => by
    unfold wire2Inner4Prog
    generalize Lvm.Typed.yVars + 1 = ny
    generalize (4 : ℕ) = n4
    exact Lvm6.K.nc_bind' (Lvm6.K.nc_e2Sample _) fun _ =>
      Lvm6.K.nc_bind' (Lvm6.K.nc_sumcheckE2 _ _ _ _) fun _ =>
        Lvm6.K.nc_bind' (Lvm6.K.nc_e2Reads _) fun _ =>
          Lvm6.K.nc_bind' (Lvm6.K.nc_e2Reads _) fun _ =>
            Lvm6.K.nc_bind' (Lvm6.K.nc_e2Reads _) fun _ =>
              Lvm6.K.nc_bind' (Lvm6.K.nc_require _) fun _ => Lvm6.K.nc_ret _
  have nc_qacc : ∀ rxy vP vL, (qaccBothProg QP layP QL layL yIn aIn rxy vP vL).NoCommit := fun _ _ _ => by
    unfold qaccBothProg
    generalize (3 : ℕ) = n3
    generalize phiVarsBoth + 1 = np
    exact Lvm6.K.nc_bind' (Lvm6.K.nc_e2Samples _ _) fun _ =>
      Lvm6.K.nc_bind' (Lvm6.K.nc_e2Reads _) fun _ =>
        Lvm6.K.nc_bind' (Lvm6.K.nc_e2Sample _) fun _ => Lvm6.K.nc_require _
  have nc_full : (ty2Inner4Prog3 QP layP QL layL isB2 virtFn aIn yIn).NoCommit := by
    unfold ty2Inner4Prog3
    exact Lvm6.K.nc_bind' nc_zero fun _ =>
      Lvm6.K.nc_bind' (nc_wire _ _) fun _ =>
        Lvm6.K.nc_bind' (nc_qacc _ _ _) fun _ => Lvm6.K.nc_ret _
  exact fun _ _ hr => VerifierProgram.NoCommit.reach_commits nc_full hr

/-- Full doom-calculus soundness of `ty2Inner4Prog3` (reuses `wire2Inner4Spec` + `qaccBothSpec` verbatim!). -/
noncomputable def ty2Inner4Spec3 {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax : ℝ≥0∞}
    (QP : Lvm.Loop.Program) (layP : Lvm.Typed.Lay) (QL : Lvm.Loop.Program) (layL : Lvm.Typed.Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2)
    (zq : β → ℕ → ℕ → Lvm.FK) (R : β → Prop)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hP : layP.Ok QP) (hL : layL.Ok QL) (ha : aIn.length = phiVarsBoth)
    (hτ : (L₀ : ℝ≥0∞) * errG Lvm6.Ty.gTau 1 + 0 ≤ εmax)
    (hz : (L₀ : ℝ≥0∞) * errG Lvm6.Ty.gZero 2 + 0 ≤ εmax)
    (hγ : (L₀ : ℝ≥0∞) * errG Lvm6.Ty.gGamma 2 + 0 ≤ εmax)
    (hw : (L₀ : ℝ≥0∞) * errG Lvm6.Ty.gWire 2 + 0 ≤ εmax)
    (hκ : errG Lvm6.Ty.gKappa 1 ≤ εmax)
    (ht : errG Lvm6.Ty.gT phiVarsBoth ≤ εmax) :
    Spec (ty2Inner4Prog3 QP layP QL layL isB2 virtFn aIn yIn)
      (Doomed C (fun q => TGood2At QP layP QL layL isB2 aIn yIn (zq q) ∧ R q))
      (fun out h => out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
        out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4 ∧
        Doomed C (fun q => Ty2ClaimsAt virtFn out (zq q) ∧ R q) h)
      εmax 0 0 := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  let Q0 := qCopy0 QP QL isB2
  let lay0 := layCopy0 layP layL isB2
  unfold ty2Inner4Prog3
  refine ((zeroSpecQ2_3 (C := C) (T := 0) Q0 lay0 QL layL zq
      (fun q => phiBothE QP layP QL layL aIn = yIn ∧ R q) hst hcard hτ hz zero_le).mono
    (fun _ hd => Doomed.mono hd fun q ⟨h0, hΦ, hR⟩ => by
      obtain ⟨hW0, hW1⟩ := Lvm6.PhB.wiringRel_of_zeroOnQ2 Q0 lay0 QL layL hOk0 hL (zq q) h0
      exact ⟨⟨hW0, hW1, hΦ⟩, hR⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun z => ?_
  by_cases hz' : z.1.length = Lvm6.PhB.xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp => hz' ⟨hp.1, hp.2.1⟩) (fun _ _ h => h) le_rfl zero_le le_rfl
  refine (wire2Inner4Spec QP layP QL layL isB2 virtFn zq
      (fun q => phiBothE QP layP QL layL aIn = yIn ∧ R q) hst hcard hP hL hγ hw z.1 z.2).bind' fun w => ?_
  by_cases hw' : w.2.1.1.length = Lvm.Typed.yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp => hw' ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩) (fun _ _ h => h) le_rfl zero_le le_rfl
  have hrxy : (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars).length = Lvm.Typed.xVars + Lvm.Typed.yVars := by
    rw [List.length_append, List.length_take, List.length_take, hz'.1, hw'.1]; simp [Lvm6.PhB.xVars2]
  refine ((qaccBothSpec QP layP QL layL yIn aIn (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1
      ha hrxy hw'.2.1 hw'.2.2.1
      (Doomed C (fun q => w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (Lvm6.PhB.z2 (zq q))) ∧ R q))
      (fun h₀ l hreach hd q hq => by
        have hnc := qaccBothProg_noCommit QP layP QL layL yIn aIn
          (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1 h₀ l hreach
        rw [hst h₀ l hnc] at hq
        exact hd q hq) hκ ht).mono
    (fun _ hp => by
      by_cases hg : AccGoodBoth QP layP QL layL yIn aIn (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1
      · exact .inr (Doomed.mono hp.2.2.2.2 fun q ⟨hreg, hR⟩ => ⟨⟨hg.2.1, hg.2.2, hreg⟩, hg.1, hR⟩)
      · exact .inl hg)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun _ => ?_
  exact (Spec.ret (⟨z.1, w.2.1.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩ : Ty2Out)).mono
    (fun _ hd => ⟨hz'.1, hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2,
      Doomed.mono hd fun q ⟨⟨_, _, _, _, _, hreg⟩, hR⟩ => ⟨hreg, hR⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- Encode an `E2` scalar as its 2 `FK` words `[re, im]`. -/
def e2WordsFK (z : E2) : List Lvm.FK := [Lvm.FK.ofBF64 z.re, Lvm.FK.ofBF64 z.im]

/-- Extract the 90 `FK` words of `x.accIn` (`44` `E2` coords + `1` `E2` value) for `pwCopy0`. -/
def accWordsOf4 (x : Hdr4) : List Lvm.FK :=
  ((List.range 44).flatMap fun i => e2WordsFK (x.accIn.1.getD i 0)) ++ e2WordsFK x.accIn.2

/-- Closed-form single-copy virtual term (`PUB` + `one` regions, matching `Lvm6.QD.virt_eq` & `Lvm6.V.virtF`). -/
def virtClosedE (ti : Lvm6.Ty.TInst6) (pw : ℕ → Lvm.FK) (ry : List E2) : E2 :=
  let pb := Lvm6.QD.pubBase ti
  eqAtF (ry.drop 10) (pb / 2 ^ 10) *
      (∑ j ∈ range (2 ^ 10), eqAtF (ry.take 10) j * Lvm6.Mb.kG (pw (pb + j))) +
    ((Lvm6.QD.onesOf ti).map fun R => eqAtF (ry.drop R.log) (R.base / 2 ^ R.log)).sum

/-- Combined 2-copy virtual term `(1 + ty) * virt(Copy 0, ry) + ty * virt(Copy 1, ry)` over abstract `(lyL, lyP)`. -/
def virtFn4At (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (x : Hdr4) (ry22 : List E2) : E2 :=
  let ry := ry22.take 21
  let ty := ry22.getD 21 0
  let ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
  let ti1 := tiLeaf4At 1 lyL
  (1 + ty) * virtClosedE ti0 (pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase ti0)) ry +
  ty * virtClosedE ti1 (pwCopy1 x.h x.vk (Lvm6.QD.pubBase ti1)) ry

/-- Single-copy region stack-claim weight on `M = 21` (handling `.sflat`'s `low 2^15` mask cleanly!). -/
def regWeight4 (ti : Lvm6.Ty.TInst6) (s : Lvm.Typed.YSrc) (ry X : List E2) : E2 :=
  match s with
  | .com => Lvm6.Ty.regSumW ti (· == .com) fun y => eqAtF ry y * eqPt (bitsF (ti.comW y) 21) X
  | .ks => Lvm6.Ty.regSumW ti (· == .ks) fun y => eqAtF ry y * eqPt (bitsF (ti.ksW y) 21) X
  | .sigma => Lvm6.Ty.regSumW ti (· == .sigma) fun y => eqAtF ry y * eqPt (bitsF (ti.sigmaW y) 21) X
  | .sflat => Lvm6.Ty.regSumW ti (· == .sflat) fun y =>
      if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y * eqPt (bitsF (ti.sflatW y) 21) X else 0
  | _ => 0

/-- Combined 2-copy region stack claim `(1 + ty) * w(Copy 0) + ty * w(Copy 1)` at value `v`. -/
def reg2Claim4 (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (s : Lvm.Typed.YSrc)
    (ry22 : List E2) (v : E2) : StackClaim6 :=
  let ry := ry22.take 21
  let ty := ry22.getD 21 0
  let ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
  let ti1 := tiLeaf4At 1 lyL
  (fun X => (1 + ty) * regWeight4 ti0 s ry X + ty * regWeight4 ti1 s ry X, v)

/-- The 4 `Pure4` typed region stack claims in `ccGoPure4`'s order (`[sflat, sigma, com, ks]`). -/
def ty2Claims4At (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (out : Ty2Out) : List StackClaim6 :=
  [reg2Claim4 lyL lyP isB2 .sflat out.ry (out.rv.getD 1 0),
   reg2Claim4 lyL lyP isB2 .sigma out.ry (out.rv.getD 2 0),
   reg2Claim4 lyL lyP isB2 .com   out.ry (out.rv.getD 0 0),
   reg2Claim4 lyL lyP isB2 .ks    out.ry (out.rv.getD 3 0)]

/-- Concrete `Pure4` typed phase over abstract `(lyL, lyP)` (`require |aIn| = 44` + `ty2Inner4Prog3`). -/
def typed4PureAt (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (x : Hdr4) : VerifierProgram (List StackClaim6) :=
  VerifierProgram.require (x.accIn.1.length = phiVarsBoth) >>= fun _ =>
  ty2Inner4Prog3 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay
    (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay isB2 (virtFn4At lyL lyP isB2 x) x.accIn.1 x.accIn.2 >>= fun out =>
  pure (ty2Claims4At lyL lyP isB2 out)

abbrev typed4Pure (isB2 : Bool) (x : Hdr4) : VerifierProgram (List StackClaim6) :=
  typed4PureAt layLeaf4 layPure4 isB2 x

private theorem multiaffine_regSumW (ti : Lvm6.Ty.TInst6) (S : Lvm.Typed.YSrc → Bool)
    (a : ℕ → E2) (w : ℕ → ℕ) :
    StackClaim6.Multiaffine 21 (fun X => Lvm6.Ty.regSumW ti S fun y => a y * eqPt (bitsF (w y) 21) X, 0) := by
  intro pt hpt
  dsimp only
  unfold Lvm6.Ty.regSumW
  induction ti.lay.yregs with
  | nil => simp
  | cons reg regs ih =>
    simp only [List.map_cons, List.sum_cons]
    split_ifs with hS
    · have hreg : ((List.range (2 ^ reg.log)).map fun i => a (reg.base + i) * eqPt (bitsF (w (reg.base + i)) 21) pt).sum =
          ∑ x : Fin (2 ^ 21), ((List.range (2 ^ reg.log)).map fun i => a (reg.base + i) *
            eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x)).sum * eqPt (boolPt 21 x) pt := by
        simp_rw [Lvm6.V.lsumR]
        exact multiaffine_sum21 (range (2 ^ reg.log)) (fun i => a (reg.base + i))
          (fun i => bitsF (w (reg.base + i)) 21) (fun _ _ => by simp) 0 pt hpt
      rw [hreg, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    · simpa using ih

private theorem multiaffine_regWeight4 (ti : Lvm6.Ty.TInst6) (s : Lvm.Typed.YSrc) (ry : List E2) :
    StackClaim6.Multiaffine 21 (fun X => regWeight4 ti s ry X, 0) := by
  cases s with
  | com => exact multiaffine_regSumW ti (· == .com) (fun y => eqAtF ry y) ti.comW
  | ks => exact multiaffine_regSumW ti (· == .ks) (fun y => eqAtF ry y) ti.ksW
  | sigma => exact multiaffine_regSumW ti (· == .sigma) (fun y => eqAtF ry y) ti.sigmaW
  | sflat =>
    have h1 := multiaffine_regSumW ti (· == .sflat)
      (fun y => if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y else 0) ti.sflatW
    intro pt hpt
    have hEq : ∀ X, regWeight4 ti .sflat ry X =
        Lvm6.Ty.regSumW ti (· == .sflat) (fun y => (if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y else 0) * eqPt (bitsF (ti.sflatW y) 21) X) := by
      intro X; unfold regWeight4 Lvm6.Ty.regSumW
      refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
      split_ifs
      · refine congrArg List.sum (List.map_congr_left fun i _ => by dsimp only; split_ifs <;> simp)
      · rfl
    dsimp only
    rw [hEq pt]
    have h1' : Lvm6.Ty.regSumW ti (· == .sflat)
          (fun y => (if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y else 0) * eqPt (bitsF (ti.sflatW y) 21) pt) =
        ∑ x : Fin (2 ^ 21), Lvm6.Ty.regSumW ti (· == .sflat)
          (fun y => (if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y else 0) * eqPt (bitsF (ti.sflatW y) 21) (boolPt 21 x)) *
          eqPt (boolPt 21 x) pt := h1 pt hpt
    rw [h1']
    exact Finset.sum_congr rfl fun x _ => by rw [hEq (boolPt 21 x)]
  | pub | qlt | one => intro pt _; simp [regWeight4]

theorem reg2Claim4_multiaffine (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (s : Lvm.Typed.YSrc)
    (ry22 : List E2) (v : E2) : (reg2Claim4 lyL lyP isB2 s ry22 v).Multiaffine 21 := by
  intro pt hpt
  unfold reg2Claim4
  dsimp only
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
  set ti1 := tiLeaf4At 1 lyL
  have hm0 : regWeight4 ti0 s ry pt = ∑ x : Fin (2 ^ 21), regWeight4 ti0 s ry (boolPt 21 x) * eqPt (boolPt 21 x) pt :=
    multiaffine_regWeight4 ti0 s ry pt hpt
  have hm1 : regWeight4 ti1 s ry pt = ∑ x : Fin (2 ^ 21), regWeight4 ti1 s ry (boolPt 21 x) * eqPt (boolPt 21 x) pt :=
    multiaffine_regWeight4 ti1 s ry pt hpt
  rw [hm0, hm1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem regSumW_eval21 (ti : Lvm6.Ty.TInst6) (S : Lvm.Typed.YSrc → Bool)
    (a : ℕ → E2) (w : ℕ → ℕ) (hw : ∀ reg ∈ ti.lay.yregs, S reg.src = true → ∀ i < 2 ^ reg.log, w (reg.base + i) < 2 ^ 21)
    (q : Stack) :
    ∑ x : Fin (2 ^ 21), (Lvm6.Ty.regSumW ti S fun y => a y * eqPt (bitsF (w y) 21) (boolPt 21 x)) *
      algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti S fun y => a y * kF (q (w y)) := by
  unfold Lvm6.Ty.regSumW
  revert hw
  induction ti.lay.yregs with
  | nil => intro _; simp
  | cons reg regs ih =>
    intro hw
    simp only [List.map_cons, List.sum_cons]
    split_ifs with hS
    · have ih' := ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
      have hreg : ∑ x : Fin (2 ^ 21),
          ((List.range (2 ^ reg.log)).map fun i => a (reg.base + i) * eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x)).sum *
            algebraMap K E2 (q x) =
          ((List.range (2 ^ reg.log)).map fun i => a (reg.base + i) * kF (q (w (reg.base + i)))).sum := by
        rw [Lvm6.V.lsumR]
        simp_rw [Lvm6.V.lsumR, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have hlt := hw reg (List.mem_cons_self ..) hS i hi'
        have hsm := Lvm6.SP.stepMleN (m := 21) (p := bitsF (w (reg.base + i)) 21) (by simp) q
        rw [Lvm6.SP.stepMleK_bits hlt] at hsm
        calc ∑ x : Fin (2 ^ 21), a (reg.base + i) * eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x) * algebraMap K E2 (q x)
            = a (reg.base + i) * ∑ x : Fin (2 ^ 21), eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x) * algebraMap K E2 (q x) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = a (reg.base + i) * kF (q (w (reg.base + i))) := by rw [hsm]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hreg, ih']
    · simpa using ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))

private theorem regW6_lt_21_com (copy : ℕ) (isB2 : Bool) (hcp : copy < 2) (lay : Lvm.Typed.Lay)
    (hcom : lay.yregs.filter (fun r => r.src == .com) = [⟨0, 19, .com⟩]) :
    ∀ reg ∈ lay.yregs, (reg.src == .com) = true → ∀ i < 2 ^ reg.log,
      Lvm6.Node.Dep.regW6 (regTgt4 copy isB2 lay) lay .com (reg.base + i) < 2 ^ 21 := by
  intro reg hr hS i hi
  have hmem : reg ∈ lay.yregs.filter (fun r => r.src == .com) := List.mem_filter.mpr ⟨hr, hS⟩
  rw [hcom, List.mem_singleton] at hmem
  subst hmem
  dsimp only at hi
  unfold Lvm6.Node.Dep.regW6
  have hfind : ∀ l : List Lvm.Typed.YReg, l.filter (fun r => r.src == .com) = [⟨0, 19, .com⟩] →
      l.find? (fun r => (r.src == .com) && decide (r.base ≤ 0 + i ∧ 0 + i < r.base + 2 ^ r.log)) = some ⟨0, 19, .com⟩ := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons a tl ih =>
      intro hc
      by_cases ha : (a.src == .com) = true
      · simp only [List.filter_cons, ha, if_true, List.cons.injEq] at hc
        rcases hc with ⟨rfl, -⟩
        simp only [List.find?_cons, ha, Bool.true_and, Nat.zero_add, Nat.zero_le, true_and, hi, decide_true]
      · simp only [List.filter_cons, ha, Bool.false_eq_true, if_false] at hc
        simp only [List.find?_cons, ha, Bool.false_and]
        exact ih hc
  rw [hfind lay.yregs hcom]
  simp only [regTgt4, Nat.zero_add, Nat.sub_zero]
  split_ifs <;> omega

private theorem regW6_lt_21_sflat (copy : ℕ) (isB2 : Bool) (hcp : copy < 2) (lay : Lvm.Typed.Lay)
    (hsf : lay.yregs.filter (fun r => r.src == .sflat) = [⟨regBase6 lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩]) :
    ∀ reg ∈ lay.yregs, (reg.src == .sflat) = true → ∀ i < 2 ^ 15,
      Lvm6.Node.Dep.regW6 (regTgt4 copy isB2 lay) lay .sflat (reg.base + i) < 2 ^ 21 := by
  intro reg hr hS i hi
  have hmem : reg ∈ lay.yregs.filter (fun r => r.src == .sflat) := List.mem_filter.mpr ⟨hr, hS⟩
  rw [hsf, List.mem_singleton] at hmem
  subst hmem
  unfold Lvm6.Node.Dep.regW6
  set bs := regBase6 lay .sflat
  have hi16 : i < 2 ^ Lvm6.Ty.relayRounds := lt_of_lt_of_le hi (by unfold Lvm6.Ty.relayRounds; decide)
  have hfind : ∀ l : List Lvm.Typed.YReg, l.filter (fun r => r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩] →
      l.find? (fun r => (r.src == .sflat) && decide (r.base ≤ bs + i ∧ bs + i < r.base + 2 ^ r.log)) =
        some ⟨bs, Lvm6.Ty.relayRounds, .sflat⟩ := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons a tl ih =>
      intro hc
      by_cases ha : (a.src == .sflat) = true
      · simp only [List.filter_cons, ha, if_true, List.cons.injEq] at hc
        rcases hc with ⟨rfl, -⟩
        simp [List.find?_cons, hi16]
      · simp only [List.filter_cons, ha, Bool.false_eq_true, if_false] at hc
        simp only [List.find?_cons, ha, Bool.false_and]
        exact ih hc
  rw [hfind lay.yregs hsf]
  simp only [regTgt4, Nat.add_sub_cancel_left]
  split_ifs <;> omega

private theorem regW6_lt_21_sigma (copy : ℕ) (isB2 : Bool) (hcp : copy < 2) (lay : Lvm.Typed.Lay)
    (hsg : lay.yregs.filter (fun r => r.src == .sigma) = [⟨regBase6 lay .sigma, Lvm6.QD.sigLog, .sigma⟩]) :
    ∀ reg ∈ lay.yregs, (reg.src == .sigma) = true → ∀ i < 2 ^ reg.log,
      Lvm6.Node.Dep.regW6 (regTgt4 copy isB2 lay) lay .sigma (reg.base + i) < 2 ^ 21 := by
  intro reg hr hS i hi
  have hmem : reg ∈ lay.yregs.filter (fun r => r.src == .sigma) := List.mem_filter.mpr ⟨hr, hS⟩
  rw [hsg, List.mem_singleton] at hmem
  subst hmem
  dsimp only at hi
  unfold Lvm6.Node.Dep.regW6
  set bg := regBase6 lay .sigma
  have hfind : ∀ l : List Lvm.Typed.YReg, l.filter (fun r => r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩] →
      l.find? (fun r => (r.src == .sigma) && decide (r.base ≤ bg + i ∧ bg + i < r.base + 2 ^ r.log)) =
        some ⟨bg, Lvm6.QD.sigLog, .sigma⟩ := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons a tl ih =>
      intro hc
      by_cases ha : (a.src == .sigma) = true
      · simp only [List.filter_cons, ha, if_true, List.cons.injEq] at hc
        rcases hc with ⟨rfl, -⟩
        simp only [List.find?_cons, ha, Bool.true_and, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hi, decide_true]
      · simp only [List.filter_cons, ha, Bool.false_eq_true, if_false] at hc
        simp only [List.find?_cons, ha, Bool.false_and]
        exact ih hc
  rw [hfind lay.yregs hsg]
  simp only [regTgt4, Nat.add_sub_cancel_left]
  have hi11 : i < 2 ^ 11 := hi
  split_ifs <;> omega

private theorem ksWOf4_lt_21 (copy : ℕ) (isB2 : Bool) (hcp : copy < 2) (lay : Lvm.Typed.Lay) :
    ∀ reg ∈ lay.yregs, (reg.src == .ks) = true → ∀ i < 2 ^ reg.log,
      ksWOf4 copy isB2 lay (reg.base + i) < 2 ^ 21 := by
  intro reg _ _ i _
  unfold ksWOf4 Lvm6.KSP.ksWOf Lvm6.KSP.KSParams.cellTgt
  set n := Lvm6.KSP.cellOfWord lay (reg.base + i)
  cases hf : (ksPInner4 copy isB2).fams.find? (·.holds n) with
  | none => dsimp only; decide
  | some f =>
    have hmem := List.mem_of_find?_eq_some hf
    have hholds : f.c0 ≤ n ∧ n < f.c0 + f.w * 2 ^ f.cap := by
      have h1 := List.find?_some hf
      simp only [Lvm6.KSP.KSFam.holds, Lvm6.KSP.KSFam.cellHi] at h1
      exact of_decide_eq_true h1
    have hlt : ∀ f : Lvm6.KSP.KSFam, 0 < f.w → f.c0 ≤ n → n < f.c0 + f.w * 2 ^ f.cap →
        f.tb + (f.w - 1) * f.ts + (2 ^ f.cap - 1) < 2 ^ 21 → f.tgtOf n < 2 ^ 21 := by
      intro f hw hlo hhi hbd
      unfold Lvm6.KSP.KSFam.tgtOf Lvm6.KSP.KSFam.tgt
      have hdiv : (n - f.c0) / f.w < 2 ^ f.cap := Nat.div_lt_of_lt_mul (by omega)
      have hmod : (n - f.c0) % f.w ≤ f.w - 1 := by have := Nat.mod_lt (n - f.c0) hw; omega
      have hmul : (n - f.c0) % f.w * f.ts ≤ (f.w - 1) * f.ts := Nat.mul_le_mul_right f.ts hmod
      omega
    have hcopy : copy = 0 ∨ copy = 1 := by omega
    rcases hcopy with rfl | rfl <;> cases isB2 <;> (
      simp only [ksPInner4, ksTInner4, ksCDInner4, Lvm6.KSP.KSTgt.params, Lvm6.KSP.KSTgt.xFam,
        Lvm6.KSP.KSTgt.yFam, Lvm6.KSP.KSTgt.ylFam, Lvm6.KSP.KSTgt.mdFam, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        exact hlt _ (by decide) hholds.1 hholds.2 (by decide))

/-- Closed-form `virtE = virtClosedE` requiring ONLY `pubReg` & `noQlt` (no `StreamRegs6`!). -/
private theorem virtClosedE_eq (ti : Lvm6.Ty.TInst6) (pw : ℕ → Lvm.FK)
    (hok : ti.Ok)
    (hpub : ti.lay.yregs.filter (fun r => r.src == .pub) = [⟨Lvm6.QD.pubBase ti, 10, .pub⟩])
    (hnq : ∀ r ∈ ti.lay.yregs, r.src ≠ .qlt)
    (ry : List E2) (hry : ry.length = Lvm.Typed.yVars) :
    virtClosedE ti pw ry = Lvm6.Ty.virtE ti pw ry := by
  have hqlt : ti.lay.yregs.filter (fun r => r.src == .qlt) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; simpa using hnq r hr
  have hmem : (⟨Lvm6.QD.pubBase ti, 10, .pub⟩ : Lvm.Typed.YReg) ∈ ti.lay.yregs := by
    have : (⟨Lvm6.QD.pubBase ti, 10, .pub⟩ : Lvm.Typed.YReg) ∈ ti.lay.yregs.filter (fun r => r.src == .pub) := by
      rw [hpub]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  unfold virtClosedE Lvm6.Ty.virtE Lvm6.Ty.regSumT
  rw [Lvm6.QD.regSumW_filter, Lvm6.QD.regSumW_filter, Lvm6.QD.regSumW_filter, hpub, hqlt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hp := Lvm6.QD.region_sum ry hry (Lvm6.QD.pubBase ti) 10
    (Lvm6.QD.ok_aligned hok _ hmem) (Lvm6.QD.ok_log hok _ hmem) (fun y => Lvm6.Mb.kG (pw y))
  refine congrArg₂ (· + ·) hp.symm ?_
  rw [Lvm6.QD.onesOf]
  refine congrArg List.sum (List.map_congr_left fun R hR => ?_)
  have hR' := (List.mem_filter.mp hR).1
  have hs := Lvm6.QD.region_sum ry hry R.base R.log (Lvm6.QD.ok_aligned hok _ hR') (Lvm6.QD.ok_log hok _ hR') (fun _ => 1)
  simp only [mul_one] at hs ⊢
  have hl : (ry.take R.log).length = R.log := by simp [hry, Lvm6.QD.ok_log hok _ hR']
  have h1 : ∑ j ∈ range (2 ^ R.log), eqAtF (ry.take R.log) j = 1 := by
    have := sum_eqAtF (ry.take R.log); rwa [hl] at this
  rw [hs, h1, mul_one]

/-- Single-copy `mleYE` partition over `zViewOf4`:
`regWeight4(.sflat) + regWeight4(.sigma) + regWeight4(.com) + regWeight4(.ks) + virtClosedE = mleYE ry (zwE (zViewOf4 ti pw q))`! -/
private theorem singleCopy_mleYE_eq (ti : Lvm6.Ty.TInst6) (pw : ℕ → Lvm.FK)
    (hok : ti.Ok)
    (hsfReg : ti.lay.yregs.filter (fun r => r.src == .sflat) = [⟨regBase6 ti.lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩])
    (hpubReg : ti.lay.yregs.filter (fun r => r.src == .pub) = [⟨Lvm6.QD.pubBase ti, 10, .pub⟩])
    (hnq : ∀ r ∈ ti.lay.yregs, r.src ≠ .qlt)
    (hwCom : ∀ reg ∈ ti.lay.yregs, (reg.src == .com) = true → ∀ i < 2 ^ reg.log, ti.comW (reg.base + i) < 2 ^ 21)
    (hwKs : ∀ reg ∈ ti.lay.yregs, (reg.src == .ks) = true → ∀ i < 2 ^ reg.log, ti.ksW (reg.base + i) < 2 ^ 21)
    (hwSf : ∀ reg ∈ ti.lay.yregs, (reg.src == .sflat) = true → ∀ i < 2 ^ 15, ti.sflatW (reg.base + i) < 2 ^ 21)
    (hwSg : ∀ reg ∈ ti.lay.yregs, (reg.src == .sigma) = true → ∀ i < 2 ^ reg.log, ti.sigmaW (reg.base + i) < 2 ^ 21)
    (q : Stack) (ry : List E2) (hry : ry.length = Lvm.Typed.yVars) :
    (∑ x : Fin (2 ^ 21), regWeight4 ti .sflat ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    (∑ x : Fin (2 ^ 21), regWeight4 ti .sigma ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    (∑ x : Fin (2 ^ 21), regWeight4 ti .com   ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    (∑ x : Fin (2 ^ 21), regWeight4 ti .ks    ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    virtClosedE ti pw ry = Lvm6.Ty.mleYE ry (Lvm6.Ty.zwE (zViewOf4 ti pw q)) := by
  have hsfSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .sflat ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .sflat) fun y =>
        if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y * kF (q (ti.sflatW y)) else 0 := by
    have hEq : ∀ x : Fin (2 ^ 21), regWeight4 ti .sflat ry (boolPt 21 x) =
        Lvm6.Ty.regSumW ti (· == .sflat) fun y =>
          (if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y else 0) *
            eqPt (bitsF (if y - regBase6 ti.lay .sflat < 2 ^ 15 then ti.sflatW y else 0) 21) (boolPt 21 x) := by
      intro x; unfold regWeight4 Lvm6.Ty.regSumW
      refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
      split_ifs
      · refine congrArg List.sum (List.map_congr_left fun i _ => by dsimp only; split_ifs <;> simp)
      · rfl
    simp_rw [hEq]
    rw [regSumW_eval21 ti (· == .sflat) _ _ (fun reg hr hS i hi => by
      split_ifs with hlt
      · have hmem : reg ∈ ti.lay.yregs.filter (fun r => r.src == .sflat) := List.mem_filter.mpr ⟨hr, hS⟩
        have hb : reg.base = regBase6 ti.lay .sflat := by
          unfold regBase6
          have h1 := Lvm6.QD.find?_of_filter (fun r : Lvm.Typed.YReg => r.src == .sflat) ti.lay.yregs _ [] hsfReg
          rw [h1]; simp only [Option.map_some, Option.getD_some]
          rw [hsfReg, List.mem_singleton] at hmem; rw [hmem]
        rw [hb, Nat.add_sub_cancel_left] at hlt
        exact hwSf reg hr hS i hlt
      · exact Nat.two_pow_pos 21) q]
    unfold Lvm6.Ty.regSumW
    refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
    split_ifs
    · refine congrArg List.sum (List.map_congr_left fun i _ => by dsimp only; split_ifs <;> simp)
    · rfl
  have hsgSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .sigma ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .sigma) fun y => eqAtF ry y * kF (q (ti.sigmaW y)) :=
    regSumW_eval21 ti (· == .sigma) _ _ hwSg q
  have hcomSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .com ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .com) fun y => eqAtF ry y * kF (q (ti.comW y)) :=
    regSumW_eval21 ti (· == .com) _ _ hwCom q
  have hksSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .ks ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .ks) fun y => eqAtF ry y * kF (q (ti.ksW y)) :=
    regSumW_eval21 ti (· == .ks) _ _ hwKs q
  rw [hsfSum, hsgSum, hcomSum, hksSum, virtClosedE_eq ti pw hok hpubReg hnq ry hry]
  obtain ⟨hP, hfit⟩ := Lvm6.Ty.yregs_pairwise ti hok
  rw [Lvm6.Ty.mleYE, hry,
    Lvm6.Ty.sum_regionsW (2 ^ Lvm.Typed.yVars) _ hP hfit
      (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y)
      (fun y hy => by
        simp only [Lvm6.Ty.zwE, zViewOf4, Lvm6.Ty.src?_eq, Lvm.Typed.ysrcL_none hy, Lvm6.Ty.kG_zero, mul_zero]),
    ← Lvm6.Ty.regSumW_sources ti (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y)]
  have hc : ∀ (s : Lvm.Typed.YSrc) (f : ℕ → E2),
      (∀ y, ti.src? y = some s → f y = eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) →
      Lvm6.Ty.regSumW ti (· == s) f =
        Lvm6.Ty.regSumW ti (· == s) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    fun s f hf => Lvm6.Ty.regSumW_congr ti (· == s) fun reg hreg hS i hi => by
      rw [hf _ (by rw [Lvm6.Ty.src?_mem ti hok hreg hi]; simpa using hS)]
  have h1 : Lvm6.Ty.regSumW ti (· == .com) (fun y => eqAtF ry y * kF (q (ti.comW y))) =
      Lvm6.Ty.regSumW ti (· == .com) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .com _ fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy, Lvm6.Ty.kG_ofBF64, kF]
  have h2 : Lvm6.Ty.regSumW ti (· == .sflat)
        (fun y => if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y * kF (q (ti.sflatW y)) else 0) =
      Lvm6.Ty.regSumW ti (· == .sflat) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .sflat _ fun y hy => by
      simp only [Lvm6.Ty.zwE, zViewOf4, hy]
      split_ifs <;> simp [Lvm6.Ty.kG_ofBF64, Lvm6.Ty.kG_zero, kF]
  have h3 : Lvm6.Ty.regSumW ti (· == .sigma) (fun y => eqAtF ry y * kF (q (ti.sigmaW y))) =
      Lvm6.Ty.regSumW ti (· == .sigma) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .sigma _ fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy, Lvm6.Ty.kG_ofBF64, kF]
  have h4 : Lvm6.Ty.regSumW ti (· == .ks) (fun y => eqAtF ry y * kF (q (ti.ksW y))) =
      Lvm6.Ty.regSumW ti (· == .ks) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .ks _ fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy, Lvm6.Ty.kG_ofBF64, kF]
  have h5 : Lvm6.Ty.virtE ti pw ry =
      Lvm6.Ty.regSumW ti (· == .pub) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) +
      Lvm6.Ty.regSumW ti (· == .qlt) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) +
      Lvm6.Ty.regSumW ti (· == .one) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) := by
    unfold Lvm6.Ty.virtE Lvm6.Ty.regSumT
    have hp := hc .pub (fun y => eqAtF ry y * Lvm6.Mb.kG (pw y)) fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy]
    have hqlt := hc .qlt (fun y => eqAtF ry y * Lvm6.Mb.kG (ti.qltV y)) fun y hy => by
      simp [Lvm6.Ty.zwE, zViewOf4, hy]
    have ho := hc .one (fun y => eqAtF ry y * 1) fun y hy => by
      have hz1 : Lvm6.Ty.zwE (zViewOf4 ti pw q) y = 1 := by
        unfold Lvm6.Ty.zwE zViewOf4; rw [hy]; exact Lvm6.Ty.kG_one
      rw [hz1]
    rw [hp, hqlt, ho]
  rw [h1, h2, h3, h4, h5]
  simp only [add_assoc, add_left_comm, add_comm]

/-! ### 4d. `typed4Pure_spec`, `inner4Phases`, `ExtInner4`, `specInner4`, `progInner4_noGrind` -/

/-- 2-copy witness word view on the `M = 21` `Pure4` stack:
Copy 0 (`isB2 = false` -> `tiLeaf4At 0`, `isB2 = true` -> `tiPure4Of`), Copy 1 (`tiLeaf4At 1`). -/
def z2Of4 (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (x : Hdr4) (q : Stack) : ℕ → ℕ → Lvm.FK :=
  let ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
  let ti1 := tiLeaf4At 1 lyL
  fun c => match c with
    | 0 => zViewOf4 ti0 (pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase ti0)) q
    | _ => zViewOf4 ti1 (pwCopy1 x.h x.vk (Lvm6.QD.pubBase ti1)) q

private theorem pubBase_tiLeaf4At (copy : ℕ) (lyL : Lvm.Typed.Lay) :
    Lvm6.QD.pubBase (tiLeaf4At copy lyL) = Lvm6.QD.pubBase (tiLeaf4Of lyL) := by
  unfold Lvm6.QD.pubBase; rfl

private theorem tiLeaf4At_ok (copy : ℕ) {lyL : Lvm.Typed.Lay} (hSL : StaticOkLeaf4At lyL) :
    (tiLeaf4At copy lyL).Ok :=
  ⟨hSL.lay, by rw [Lvm6.Ty.src?_eq]; exact (Lvm6.Ty.src?_eq (tiLeaf4Of lyL) _).symm.trans hSL.one⟩

private theorem errG_gT_44_le_ε4 : errG Lvm6.Ty.gT phiVarsBoth ≤ ε4 :=
  Lvm6.Inner4Ary.Ty2.errG_gT_44_le_εS.trans εS_le_ε4

private theorem ty2Claims4At_of_holds {lyL lyP : Lvm.Typed.Lay}
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (x : Hdr4) (out : Ty2Out)
    (hsh : out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
      out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4)
    {q : Stack} (hC : ∀ c ∈ ty2Claims4At lyL lyP isB2 out, c.Holds 21 q) :
    Ty2ClaimsAt (virtFn4At lyL lyP isB2 x) out (z2Of4 lyL lyP isB2 x q) := by
  obtain ⟨hrx, hry, hvP, hvL, hrv⟩ := hsh
  refine ⟨hrx, hry, hvP, hvL, hrv, ?_⟩
  have hrySplit : out.ry = out.ry.take 21 ++ [out.ry.getD 21 0] := by
    have hlt : 21 < out.ry.length := by simp [hry, Lvm.Typed.yVars]
    have hdrop : out.ry.drop 21 = [out.ry.getD 21 0] := by
      apply List.ext_getElem (by simp [hry, Lvm.Typed.yVars])
      intro i hi _
      have hi0 : i = 0 := by simp [hry, Lvm.Typed.yVars] at hi; omega
      subst hi0
      simp only [List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
      exact (List.getD_eq_getElem out.ry 0 hlt).symm
    rw [← hdrop, List.take_append_drop]
  have hry21 : (out.ry.take 21).length = Lvm.Typed.yVars := by simp [hry, Lvm.Typed.yVars]
  have hrvSum : out.rv.sum = out.rv.getD 0 0 + out.rv.getD 1 0 + out.rv.getD 2 0 + out.rv.getD 3 0 := by
    match h : out.rv, hrv with
    | [a, b, c, d], _ => simp [add_assoc]
  have hsf := hC _ List.mem_cons_self
  have hsg := hC _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcm := hC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hks := hC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [StackClaim6.Holds, reg2Claim4] at hsf hsg hcm hks
  set ry := out.ry.take 21
  set ty := out.ry.getD 21 0
  set ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
  set ti1 := tiLeaf4At 1 lyL
  set pw0 := pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase ti0)
  set pw1 := pwCopy1 x.h x.vk (Lvm6.QD.pubBase ti1)
  have hsplitSum : ∀ s : Lvm.Typed.YSrc,
      ∑ x' : Fin (2 ^ 21), ((1 + ty) * regWeight4 ti0 s ry (boolPt 21 x') +
        ty * regWeight4 ti1 s ry (boolPt 21 x')) * algebraMap K E2 (q x') =
      (1 + ty) * (∑ x' : Fin (2 ^ 21), regWeight4 ti0 s ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      ty * (∑ x' : Fin (2 ^ 21), regWeight4 ti1 s ry (boolPt 21 x') * algebraMap K E2 (q x')) := fun s => by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplitSum] at hsf hsg hcm hks
  have hm0 : (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .sflat ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .sigma ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .com   ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .ks    ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      virtClosedE ti0 pw0 ry = Lvm6.Ty.mleYE ry (Lvm6.Ty.zwE (zViewOf4 ti0 pw0 q)) := by
    cases isB2
    · simp only [ti0, pw0, Bool.false_eq_true, ↓reduceIte]
      exact singleCopy_mleYE_eq (tiLeaf4At 0 lyL) _ (tiLeaf4At_ok 0 hSL)
        hSL.sflatReg (by rw [pubBase_tiLeaf4At 0 lyL]; exact hSL.pubReg) hSL.noQlt
        (regW6_lt_21_com 0 false (by decide) lyL hSL.comReg)
        (ksWOf4_lt_21 0 false (by decide) lyL)
        (regW6_lt_21_sflat 0 false (by decide) lyL hSL.sflatReg)
        (regW6_lt_21_sigma 0 false (by decide) lyL hSL.sigmaReg) q ry hry21
    · simp only [ti0, pw0, ↓reduceIte]
      exact singleCopy_mleYE_eq (tiPure4Of lyL lyP) _ (tiPure4Of_ok hSP)
        hSP.sflatReg hSP.pubReg hSP.noQlt
        (regW6_lt_21_com 0 true (by decide) lyP hSP.comReg)
        (ksWOf4_lt_21 0 true (by decide) lyP)
        (regW6_lt_21_sflat 0 true (by decide) lyP hSP.sflatReg)
        (regW6_lt_21_sigma 0 true (by decide) lyP hSP.sigmaReg) q ry hry21
  have hm1 : (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .sflat ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .sigma ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .com   ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .ks    ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      virtClosedE ti1 pw1 ry = Lvm6.Ty.mleYE ry (Lvm6.Ty.zwE (zViewOf4 ti1 pw1 q)) := by
    dsimp only [ti1, pw1]
    exact singleCopy_mleYE_eq (tiLeaf4At 1 lyL) _ (tiLeaf4At_ok 1 hSL)
      hSL.sflatReg (by rw [pubBase_tiLeaf4At 1 lyL]; exact hSL.pubReg) hSL.noQlt
      (regW6_lt_21_com 1 false (by decide) lyL hSL.comReg)
      (ksWOf4_lt_21 1 false (by decide) lyL)
      (regW6_lt_21_sflat 1 false (by decide) lyL hSL.sflatReg)
      (regW6_lt_21_sigma 1 false (by decide) lyL hSL.sigmaReg) q ry hry21
  have hvf : virtFn4At lyL lyP isB2 x out.ry =
      (1 + ty) * virtClosedE ti0 pw0 ry + ty * virtClosedE ti1 pw1 ry := rfl
  have hz0 : z2Of4 lyL lyP isB2 x q 0 = zViewOf4 ti0 pw0 q := rfl
  have hz1 : z2Of4 lyL lyP isB2 x q 1 = zViewOf4 ti1 pw1 q := rfl
  rw [hvf, hrySplit, Lvm6.PhB.mleYE_Q2 (z2Of4 lyL lyP isB2 x q) ry ty hry21]
  rw [hrvSum, ← hcm, ← hsf, ← hsg, ← hks]
  have he0 : eqAtF [ty] 0 = 1 + ty := by simp [eqAtF]
  have he1 : eqAtF [ty] 1 = ty := by simp [eqAtF]
  rw [he0, he1, hz0, hz1, ← hm0, ← hm1]
  ring

/-- **Soundness of `typed4Pure` over `cands4 (lane4KContig 98)`** (at `ε4, L = 0, T = 0`!). -/
noncomputable def typed4Pure_spec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (isB2 : Bool) (x : Hdr4) (R : Stack → Prop) :
    Spec (typed4Pure isB2 x)
      (fun h => (commits h).length = 1 ∧ pinned4 (lane4KContig 98) h ∧
        Doomed (cands4 (lane4KContig 98))
          (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 (lane4KContig 98) h ∧
        out.length = 4 ∧ (∀ c ∈ out, c.Multiaffine 21) ∧
        Doomed (cands4 (lane4KContig 98)) (fun q => (∀ c ∈ out, c.Holds 21 q) ∧ R q) h)
      ε4 0 0 := by
  unfold typed4Pure typed4PureAt
  by_cases ha : x.accIn.1.length = phiVarsBoth
  · simp only [VerifierProgram.require, ha, ↓reduceIte, pure_bind]
    let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 (lane4KContig 98) h
    have hG : ∀ h₀ l, G h₀ → cands4 (lane4KContig 98) (h₀ ++ l) = cands4 (lane4KContig 98) h₀ :=
      fun h₀ l ⟨_, hp⟩ => cands4_append (lane4KContig 98) hp.1 l
    have hsub : ∀ h, G h → (cands4 (lane4KContig 98) h).Subsingleton := fun _ ⟨_, hp⟩ => hp.2
    have hτ : (1 : ℝ≥0∞) * errG Lvm6.Ty.gTau 1 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gTau; norm_num)
    have hz : (1 : ℝ≥0∞) * errG Lvm6.Ty.gZero 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gZero; norm_num)
    have hγ : (1 : ℝ≥0∞) * errG Lvm6.Ty.gGamma 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gGamma; norm_num)
    have hw : (1 : ℝ≥0∞) * errG Lvm6.Ty.gWire 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gWire; norm_num)
    have hκ : errG Lvm6.Ty.gKappa 1 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gKappa; norm_num)
    have hgt : errG Lvm6.Ty.gT phiVarsBoth ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]; exact Lvm6.Inner4Ary.Ty2.errG_gT_44_le_εS
    have hraw : Spec (ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
          (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
          x.accIn.1 x.accIn.2)
        (fun h => G h ∧ Doomed (cands4 (lane4KContig 98))
          (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
        (fun out h => G h ∧
          (out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
            out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4) ∧
          Doomed (cands4 (lane4KContig 98))
            (fun q => Ty2ClaimsAt (virtFn4At layLeaf4 layPure4 isB2 x) out (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
        ε4 0 0 := by
      have h1 := (Lvm6.listSpec_of (L₀ := 1)
        (Q := fun out : Ty2Out => out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
          out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4)
        (Pre' := fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
          (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q)
        (Post' := fun out q => Ty2ClaimsAt (virtFn4At layLeaf4 layPure4 isB2 x) out (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q)
        (fun {β} _ C hst hcard stk =>
          ⟨(ty2Inner4Spec3 (C := C) (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
              (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
              x.accIn.1 x.accIn.2 (fun q => z2Of4 layLeaf4 layPure4 isB2 x (stk q)) (fun q => R (stk q) ∧ True)
              hst hcard hSP.lay hSL.lay ha hτ hz hγ hw hκ hgt).mono
            (fun _ hd => Doomed.mono hd fun q ⟨hT, hR, _⟩ => ⟨⟨hT, hR⟩, trivial⟩)
            (fun out _ ⟨h1, h2, h3, h4, h5, hd⟩ => ⟨⟨h1, h2, h3, h4, h5⟩,
              Doomed.mono hd fun q ⟨⟨hC, hR⟩, _⟩ => ⟨hC, hR, trivial⟩⟩)
            le_rfl le_rfl le_rfl⟩)
        (cands4 (lane4KContig 98)) G hG
        (fun h hg => ⟨(hsub h hg).finite, by
          rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
          · rw [he]; simp
          · rw [hq]; simp⟩)).some
      refine ((h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
        (fun _ h => G h) (fun h₀ l _ ⟨hG0, _⟩ hr _ =>
          ⟨by rw [commits_app, ty2Inner4Prog3_noCommit _ _ _ _ _ _ _ _ h₀ l hr, List.append_nil]; exact hG0.1,
           pinned4_append (lane4KContig 98) hG0.2 l⟩)).mono
        (fun _ h => h) (fun out h ⟨⟨hsh, hd⟩, hG'⟩ => ⟨hG', hsh, hd⟩) le_rfl le_rfl le_rfl
    refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
    refine (Spec.ret _).mono (fun h ⟨hG', hsh, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
    refine ⟨hG'.1, hG'.2, by simp [ty2Claims4At], fun c hc => ?_,
      Doomed.mono hd fun q ⟨hC, hR⟩ => ⟨ty2Claims4At_of_holds hSL hSP isB2 x out hsh hC, hR⟩⟩
    simp only [ty2Claims4At, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact reg2Claim4_multiaffine _ _ _ _ _ _
  · simp only [VerifierProgram.require, ha, ↓reduceIte]
    have hf : (VerifierProgram.fail >>= fun (_ : Unit) =>
        ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
          (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
          x.accIn.1 x.accIn.2 >>= fun out => pure (ty2Claims4At layLeaf4 layPure4 isB2 out)) =
        VerifierProgram.fail := rfl
    rw [hf]
    exact Spec.fail.mono (fun _ _ => trivial) (fun _ _ h => h) zero_le le_rfl le_rfl

/-- **Concrete 3-mode `Inner4Phases` bundle** matching `schedLeaf4_t8` (`b = 0`) and `schedPure4_t7` (`b ∈ {1, 2}`)
100% event-for-event! -/
noncomputable def inner4Phases : Inner4Phases where
  commitLeaf := commit4 96
  treeLeaf   := tree4Leaf
  ringLeaf   := ring4 16
  openLeaf   := open4Leaf
  commitPure := commit4 98
  spongePure := sponge4Pure
  typedPure  := typed4Pure
  ringPure   := ring4 17
  openPure   := open4Pure

/-- **Extracted stack witness predicate** for `progInner4 inner4Phases b x`:
* `b = 0` (`Leaf4`): a unique committed `TreeOkG 18` stack `q ∈ cands4 lane4KTree96 h`;
* `b ∈ {1, 2}` (`Pure4`): a unique committed stack `q ∈ cands4 (lane4KContig 98) h` satisfying BOTH
  `SGoodInner4 (b == 2) q` (4,096 sponge rows + 2-half `ksLink`) AND `TGood2At ... (z2Of4 ... q)`
  (both child `WiringRelE`s + incoming 44-var `Φ_both` accumulator)! -/
def ExtInner4 (b : ℕ) (x : Hdr4) (h : List Ev) : Prop :=
  match b with
  | 0 => ∃ q ∈ cands4 lane4KTree96 h, Lvm6.K.TreeOkG 18 q x.h
  | 1 => ∃ q ∈ cands4 (lane4KContig 98) h,
      SGoodInner4 false q ∧
      TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay false x.accIn.1 x.accIn.2
        (z2Of4 layLeaf4 layPure4 false x q)
  | 2 => ∃ q ∈ cands4 (lane4KContig 98) h,
      SGoodInner4 true q ∧
      TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay true x.accIn.1 x.accIn.2
        (z2Of4 layLeaf4 layPure4 true x q)
  | _ => False

/-- WHIR descent facts needed by the concrete 2-level 4-ary XRAM extractor (`Lvm6Inner4X`):
`pinned4`, a multiaffine 21-var batched claim `cl`, tie from `ball4` into `cands4`, and `GW4`. -/
def RGInner4 (b : ℕ) (h : List Ev) : Prop :=
  let isPure := b != 0
  let laneFn := if isPure then lane4KContig 98 else lane4KTree96
  pinned4 laneFn h ∧
    ∃ cl : StackClaim6, cl.Multiaffine 21 ∧
      (∀ q ∈ ball4 laneFn h, cl.Holds 21 q → q ∈ cands4 laneFn h) ∧
      GW4 isPure cl h

/-- Canonical chosen candidate stack from `cands4 laneFn h`. -/
noncomputable def pick4 (laneFn : List K → ℕ → E2) (h : List Ev) : Stack :=
  letI := Classical.dec
  if hc : (cands4 laneFn h).Nonempty then Classical.choose hc else fun _ => 0

theorem pick4_eq_of_mem {laneFn : List K → ℕ → E2} {h : List Ev} {q : Stack}
    (hp : pinned4 laneFn h) (hq : q ∈ cands4 laneFn h) : pick4 laneFn h = q := by
  classical
  unfold pick4
  rw [dif_pos ⟨q, hq⟩]
  exact hp.2 (Classical.choose_spec (⟨q, hq⟩ : (cands4 laneFn h).Nonempty)) hq

theorem pick4_eq_dec4 {laneFn : List K → ℕ → E2} {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 7)}
    (hp : pinned4 laneFn h) (ht : ∀ q ∈ ball4 laneFn h, cl.Holds 21 q → q ∈ cands4 laneFn h)
    (hIm : ∀ cs u p, (word4K laneFn 0 (0 + 7) 22 cs u p).im = 0)
    (hU : DegLE (2 ^ 14 - 1 + 7) U)
    (hA : 264080 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K laneFn 0 (0 + 7) 22 (commits h))).card)
    (hW : WtE.den (w₀4 cl) U = cl.2) :
    pick4 laneFn h = dec4 U := by
  have hb : dec4 U ∈ ball4 laneFn h := ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hA⟩, rfl⟩
  have hc : dec4 U ∈ cands4 laneFn h := ht _ hb (hhold4 hIm cl (commits h) U hU hA hW)
  exact pick4_eq_of_mem hp hc

private inductive IsNG : {α : Type} → VerifierProgram α → Prop where
  | ret {α : Type} (a : α) : IsNG (.ret a)
  | fail {α : Type} : IsNG (.fail : VerifierProgram α)
  | read {α : Type} {k : E → VerifierProgram α} : (∀ x, IsNG (k x)) → IsNG (.read k)
  | sample {α : Type} {k : E → VerifierProgram α} : (∀ c, IsNG (k c)) → IsNG (.sample k)
  | commit {α : Type} {ht w : ℕ} {k : VerifierProgram α} : IsNG k → IsNG (.commit ht w k)
  | query {α : Type} {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} : (∀ r, IsNG (k r)) → IsNG (.query i ps k)
  | bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} :
      IsNG p → (∀ a, IsNG (f a)) → IsNG (p >>= f)

private theorem IsNG.toNoGrind {α : Type} {p : VerifierProgram α} (h : IsNG p) : p.NoGrind := by
  induction h with
  | ret _ => trivial
  | fail => trivial
  | read _ ih => exact ih
  | sample _ ih => exact ih
  | commit _ ih => exact ih
  | query _ ih => exact ih
  | bind _ _ ihp ihf => exact Lvm6.Whir.noGrind_bind ihp ihf

private theorem isNG_of_noGrind {α : Type} : ∀ {p : VerifierProgram α}, p.NoGrind → IsNG p
  | .ret a, _ => .ret a
  | .fail, _ => .fail
  | .read _, h => .read fun x => isNG_of_noGrind (h x)
  | .sample _, h => .sample fun c => isNG_of_noGrind (h c)
  | .grind _ _, h => False.elim h
  | .commit _ _ _, h => .commit (isNG_of_noGrind h)
  | .query _ _ _, h => .query fun r => isNG_of_noGrind (h r)

private theorem isNG_pure {α : Type} (a : α) : IsNG (pure a : VerifierProgram α) := .ret a

private theorem isNG_require (P : Prop) [Decidable P] : IsNG (VerifierProgram.require P) := by
  unfold VerifierProgram.require; split; exact .ret (); exact .fail

private theorem isNG_readScalar : IsNG VerifierProgram.readScalar := .read fun _ => .ret _

private theorem isNG_sampleChallenge : IsNG VerifierProgram.sampleChallenge := .sample fun _ => .ret _

private theorem isNG_e2Read : IsNG e2Read := .bind isNG_readScalar fun _ => .ret _

private theorem isNG_e2Reads : ∀ n, IsNG (e2Reads n)
  | 0 => .ret _
  | n + 1 => .bind isNG_e2Read fun _ => .bind (isNG_e2Reads n) fun _ => .ret _

private theorem isNG_e2Sample (g : ℕ) : IsNG (e2Sample g) :=
  .bind isNG_readScalar fun _ => .bind isNG_sampleChallenge fun _ => .bind (isNG_require _) fun _ => .ret _

private theorem isNG_e2Samples (g : ℕ) : ∀ n, IsNG (e2Samples g n)
  | 0 => .ret _
  | n + 1 => .bind (isNG_e2Sample g) fun _ => .bind (isNG_e2Samples g n) fun _ => .ret _

private theorem isNG_kReads : ∀ n, IsNG (Lvm6.K.kReads n)
  | 0 => .ret _
  | n + 1 => .bind (.bind isNG_readScalar fun _ => .ret _) fun _ => .bind (isNG_kReads n) fun _ => .ret _

private theorem isNG_dDraws : ∀ n, IsNG (Lvm6.K.dDraws n)
  | 0 => .ret _
  | n + 1 => .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ => .bind (isNG_dDraws n) fun _ => .ret _

private theorem isNG_gPoint (g n : ℕ) : IsNG (Lvm6.K.gPoint g n) :=
  .bind (isNG_e2Sample g) fun _ => .bind (isNG_dDraws n) fun _ => .ret _

private theorem isNG_roundPolyE2 (count : ℕ) (claim : E2) : ∀ r, IsNG (roundPolyE2 count claim r)
  | none => .bind isNG_e2Read fun _ => .bind (isNG_e2Reads _) fun _ => .ret _
  | some _ => .bind (isNG_e2Reads _) fun _ => .ret _

private theorem isNG_sumcheckE2 (g : ℕ) (count : ℕ) :
    ∀ (rs : List (Option E2)) (claim : E2), IsNG (sumcheckE2 g claim count rs)
  | [], _ => .ret _
  | r :: rs, claim => .bind (isNG_roundPolyE2 count claim r) fun _ =>
      .bind (isNG_e2Sample g) fun _ => .bind (isNG_sumcheckE2 g count rs _) fun _ => .ret _

private theorem isNG_packRoundsN (g : ℕ) : ∀ (rs : List E2) (v : E2), IsNG (Lvm6.KPack.packRoundsN g rs v)
  | [], _ => .ret _
  | r :: rs, v => .bind (isNG_roundPolyE2 3 v (some r)) fun _ =>
      .bind (isNG_e2Sample g) fun _ => .bind (isNG_packRoundsN g rs _) fun _ => .ret _

private theorem isNG_drawN {α : Type} : ∀ (n : ℕ) (f : List E → VerifierProgram α),
    (∀ cs, IsNG (f cs)) → IsNG (Lvm6.drawN n f)
  | 0, _, hf => hf []
  | n + 1, f, hf => .sample fun c => isNG_drawN n (fun cs => f (c :: cs)) fun cs => hf (c :: cs)

private theorem isNG_draws6P (pw : E → Prop) [DecidablePred pw] (k : ℕ) : IsNG (Lvm6.draws6P pw k) := by
  unfold Lvm6.draws6P
  exact .sample fun c => by split; exact isNG_drawN k _ fun _ => .ret _; exact .fail

private theorem isNG_grp6T (T k : ℕ) : IsNG (Lvm6.grp6T T k) :=
  .bind isNG_readScalar fun _ => isNG_draws6P _ k

private theorem isNG_sampleChallenges : ∀ n, IsNG (VerifierProgram.sampleChallenges n)
  | 0 => .ret _
  | n + 1 => .bind isNG_sampleChallenge fun _ => .bind (isNG_sampleChallenges n) fun _ => .ret _

private theorem isNG_readFs (I : ChalIface E2) (hR : IsNG (readF I)) : ∀ n, IsNG (readFs I n)
  | 0 => .ret _
  | n + 1 => .bind hR fun _ => .bind (isNG_readFs I hR n) fun _ => .ret _

private theorem isNG_roundsPT (T : ℕ) : ∀ n, IsNG (roundsPT chalE2T T n)
  | 0 => .ret _
  | n + 1 => .bind
      (.bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ =>
        .bind isNG_e2Read fun _ => .bind (isNG_grp6T T 1) fun _ => .ret _) fun _ =>
      .bind (isNG_roundsPT T n) fun _ => .ret _

private theorem isNG_sumP (g : ℕ) (Φ M : List E2 → E2) :
    ∀ n τ c, IsNG (Lvm6.Whir.sumP Lvm6.Whir.chalE2 g Φ M n τ c)
  | 0, _, _ => .ret _
  | n + 1, _, _ => .bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ =>
      .bind (.bind isNG_readScalar fun _ => isNG_draws6P _ 0) fun _ => isNG_sumP g Φ M n _ _

private theorem isNG_lad4PStd {n ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ')
    (hchk : ∀ a b c, IsNG (V.chk a b c))
    (w : WtE.Wt (0 + ℓ)) (σ : E2) : IsNG (lad4PStd M V w σ) := by
  unfold lad4PStd tailP2_4ary finPS
  refine .bind (isNG_roundsPT _ _) fun rs => ?_
  refine .bind
    (.bind (isNG_readFs chalE2T.toChalIface (.bind isNG_readScalar fun _ => .ret _) _) fun _ =>
      .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ =>
        .bind (.commit (.ret ())) fun _ =>
          .bind (isNG_draws6P _ _) fun _ =>
            .bind isNG_e2Read fun _ =>
              .bind isNG_e2Read fun _ =>
                .bind (isNG_grp6T _ _) fun _ =>
                  .bind (isNG_grp6T _ _) fun _ =>
                    .bind (.query fun _ => .ret _) fun _ => .ret _) fun o => ?_
  refine .bind (isNG_roundsPT _ _) fun rs' => ?_
  refine .bind (isNG_readFs chalE2T.toChalIface (.bind isNG_readScalar fun _ => .ret _) _) fun s => ?_
  refine .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ => ?_
  refine .bind (isNG_grp6T _ _) fun qv => ?_
  refine .bind (.query fun _ => .ret _) fun rows => ?_
  split
  · exact hchk _ _ _
  · exact .fail

private theorem isNG_open4Leaf (cl : StackClaim6) : IsNG (open4Leaf cl) :=
  isNG_lad4PStd midLeaf4Std finLeaf4Std (fun _ _ _ => isNG_sumP 2 _ _ 9 [] _) _ _

private theorem isNG_open4Pure (cl : StackClaim6) : IsNG (open4Pure cl) :=
  isNG_lad4PStd midPure4Std finLeaf4Std (fun _ _ _ => isNG_sumP 2 _ _ 9 [] _) _ _

private theorem isNG_layer6 (κ step : ℕ) (claim : KClaim E2) : IsNG (Lvm6.K.layer6 κ step claim) := by
  unfold Lvm6.K.layer6 Lvm6.KPack.layerTailE2N
  exact .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ =>
    .bind (isNG_e2Sample _) fun _ => .bind (isNG_packRoundsN _ _ _) fun _ =>
      .bind (isNG_sumcheckE2 _ _ _ _) fun _ => .bind (isNG_e2Reads _) fun _ =>
        .bind (isNG_require _) fun _ => .bind (isNG_e2Sample _) fun _ => .ret _

private theorem isNG_layers6 (κ : ℕ) (steps : List ℕ) :
    ∀ c : KClaim E2, IsNG (Lvm6.K.layers6 κ steps c) := by
  induction steps with
  | nil => intro _; exact .ret _
  | cons st tl ih => intro c; exact .bind (isNG_layer6 κ st c) ih

private theorem isNG_tree4Leaf (x : Hdr4) : IsNG (tree4Leaf x) := by
  have hHead : ∀ inst o, IsNG (Lvm6.K.kHead6 18 inst o) := fun _ _ =>
    .bind (isNG_gPoint _ _) fun _ => .bind (isNG_layers6 18 _ _) fun _ => .ret _
  have hEnd : ∀ cl, IsNG (Lvm6.K.treeEnd6 18 cl) := fun _ =>
    .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hTree : IsNG (Lvm6.K.treeProg 18) :=
    .bind (isNG_kReads _) fun _ => .bind (isNG_gPoint _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_e2Sample _) fun _ =>
        .bind (isNG_e2Reads _) fun _ => .bind (hHead _ _) fun _ =>
          .bind (hEnd _) fun _ => .ret _
  exact .bind hTree fun _ => .ret _

private theorem isNG_layer6D8 (step : ℕ) (c : KClaim E2) : IsNG (layer6D8 12 step c) := by
  unfold layer6D8 Lvm6.KB.layerTailB
  exact .bind (isNG_packRoundsN _ _ _) fun _ =>
    .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ =>
        .bind (isNG_require _) fun _ => .bind (isNG_e2Sample _) fun _ => .ret _

private theorem isNG_layers6D8 (steps : List ℕ) : ∀ c : KClaim E2, IsNG (layers6D8 12 steps c) := by
  induction steps with
  | nil => intro _; exact .ret _
  | cons st tl ih => intro c; exact .bind (isNG_layer6D8 st c) ih

private theorem isNG_sponge4Pure (isB2 : Bool) (x : Hdr4) : IsNG (sponge4Pure isB2 x) := by
  have hHead : ∀ inst o, IsNG (kHead6D8 12 inst o) := fun _ _ =>
    .bind (isNG_gPoint _ _) fun _ => .bind isNG_e2Read fun _ =>
      .bind (isNG_layers6D8 _ _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
        .bind isNG_e2Read fun _ => .bind (isNG_require _) fun _ => .ret _
  have hEnd : ∀ cl, IsNG (spongeEnd6D8 12 cl) := fun _ =>
    .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hCore : ∀ inst o, IsNG (spongeCore6D8 12 inst o) := fun _ _ =>
    .bind (hHead _ _) fun _ => .bind (hEnd _) fun _ => .ret _
  have hSp : IsNG (spCaller6D8 12) :=
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_e2Reads _) fun _ => .bind (hCore _ _) fun _ => .ret _
  have hLk : IsNG (ksLinkProg2 isB2) :=
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  exact .bind (.bind hSp fun _ => .bind hLk fun _ => .ret _) fun _ => .ret _

private theorem isNG_typed4Pure (isB2 : Bool) (x : Hdr4) : IsNG (typed4Pure isB2 x) := by
  have hZ : IsNG zeroProgQ2_3 :=
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hW : ∀ rx v, IsNG (wire2Inner4Prog isB2 (virtFn4At layLeaf4 layPure4 isB2 x) rx v) := fun _ _ =>
    .bind (isNG_e2Sample _) fun _ => .bind (isNG_sumcheckE2 _ _ _ _) fun _ =>
      .bind (isNG_e2Reads _) fun _ => .bind (isNG_e2Reads _) fun _ =>
        .bind (isNG_e2Reads _) fun _ => .bind (isNG_require _) fun _ => .ret _
  have hQ : ∀ rxy vP vL, IsNG (qaccBothProg (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
      (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay x.accIn.2 x.accIn.1 rxy vP vL) := fun _ _ _ =>
    .bind (isNG_e2Samples _ _) fun _ => .bind (isNG_e2Reads _) fun _ =>
      .bind (isNG_e2Sample _) fun _ => isNG_require _
  exact .bind (isNG_require _) fun _ =>
    .bind (.bind hZ fun _ => .bind (hW _ _) fun _ => .bind (hQ _ _ _) fun _ => .ret _) fun _ => .ret _

private theorem isNG_commit4 (wd : ℕ) : IsNG (commit4 wd) :=
  .bind (.commit (.ret ())) fun _ =>
    .bind (isNG_draws6P _ _) fun _ => .bind isNG_e2Read fun _ => .bind isNG_e2Read fun _ => .ret _

private theorem isNG_ring4 (gBatch : ℕ) (sl : SliceClaim) (st : List StackClaim6) : IsNG (ring4 gBatch sl st) :=
  .bind (.bind isNG_sampleChallenge fun _ => .ret _) fun _ =>
    .bind isNG_readScalar fun _ =>
      .bind (isNG_sampleChallenges _) fun _ => .bind (isNG_require _) fun _ => .ret _

/-- Every mode `b` of `progInner4 inner4Phases b x` contains zero `.grind` constructors (`NoGrind`). -/
theorem progInner4_noGrind (b : ℕ) (x : Hdr4) : (progInner4 inner4Phases b x).NoGrind := by
  refine IsNG.toNoGrind ?_
  match b with
  | 0 =>
    exact .bind (isNG_commit4 96) fun c0 =>
      .bind (isNG_tree4Leaf x) fun t =>
        .bind (isNG_ring4 16 t.1 (c0 ++ t.2)) fun cl => isNG_open4Leaf cl
  | 1 =>
    exact .bind (isNG_commit4 98) fun c0 =>
      .bind (isNG_sponge4Pure false x) fun s =>
        .bind (isNG_typed4Pure false x) fun ty =>
          .bind (isNG_ring4 17 s.1 (c0 ++ s.2 ++ ty)) fun cl => isNG_open4Pure cl
  | 2 =>
    exact .bind (isNG_commit4 98) fun c0 =>
      .bind (isNG_sponge4Pure true x) fun s =>
        .bind (isNG_typed4Pure true x) fun ty =>
          .bind (isNG_ring4 17 s.1 (c0 ++ s.2 ++ ty)) fun cl => isNG_open4Pure cl
  | _ + 3 => exact .fail

theorem progInner4_grindBits (b : ℕ) (x : Hdr4) {h : List Ev}
    (hr : (progInner4 inner4Phases b x).Reachable h) : grindBits h = 0 :=
  Lvm6.Whir.reach_noGrind_zero (progInner4_noGrind b x) [] h (VerifierProgram.reach_nil_iff.2 hr)

/-- Any `NoGrind` program trivially preserves a history-append-closed invariant `Inv` with `V = 0`. -/
private noncomputable def trivSpec4 {α : Type} {p : VerifierProgram α} (hng : p.NoGrind)
    (Inv : List Ev → Prop) (hApp : ∀ h l, Inv h → Inv (h ++ l)) :
    Spec p Inv (fun _ h => Inv h) ε4 0 0 where
  D h₀ l := Inv (h₀ ++ l)
  V h₀ l := by classical exact if Inv (h₀ ++ l) then 0 else 1
  le_one h₀ l := by classical split_ifs <;> simp
  start_D _ hp := by simpa using hp
  start_V h₀ hp := by classical simp [hp]
  read _ _ _ hD := by rw [← List.append_assoc]; exact hApp _ _ hD
  grind _ ha _ := absurd (Lvm6.Whir.noGrind_after hng ha) id
  commit _ _ _ _ hD := by rw [← List.append_assoc]; exact hApp _ _ hD
  sample {h₀ l _} _ _ := by
    classical
    split_ifs with hI
    · have h0 : ∀ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) = 0 := fun c =>
        if_pos (by rw [← List.append_assoc]; exact hApp _ _ hI)
      have hsum : (∑ c : E, if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) = 0 :=
        Finset.sum_eq_zero fun c _ => h0 c
      rw [hsum, mul_zero]
    · have hle : ∑ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1) ≤ Fintype.card E := by
        calc ∑ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1)
            ≤ ∑ _c : E, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
          _ = Fintype.card E := by simp
      calc (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, (if Inv (h₀ ++ (l ++ [Ev.sample c])) then (0 : ℝ≥0∞) else 1)
          ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * Fintype.card E := mul_le_mul_of_nonneg_left hle zero_le
        _ = 1 := by rw [LeanVM.Protocol.card_E, ENNReal.inv_mul_cancel (by positivity) (by finiteness)]
  query {h₀ l _ _ _ _} _ _ _ := by
    classical
    by_cases hI : Inv (h₀ ++ l)
    · rw [ite_eq_left hI, ite_eq_left (by rw [← List.append_assoc]; exact hApp _ _ hI)]
    · rw [ite_eq_right hI]; split_ifs <;> simp
  moveEnd _ _ _ hnD := by classical simp [hnD]
  retEnd _ _ hnD := by classical simp [hnD]
  retDoom _ _ hD := by classical simp [hD]
  post _ _ hD := hD
  bound _ _ _ hD := by classical simp [hD]

/-- Classical case split on a precondition predicate `P` inside `Spec`. -/
private noncomputable def specCase4 {α : Type} {p : VerifierProgram α}
    {Pre : List Ev → Prop} {Q : α → List Ev → Prop} (P : List Ev → Prop)
    (S₁ : Spec p (fun h => Pre h ∧ P h) Q ε4 0 0)
    (S₂ : Spec p (fun h => Pre h ∧ ¬ P h) Q ε4 0 0) :
    Spec p Pre Q ε4 0 0 :=
  (Spec.exPre (Pre := fun b h => if b then Pre h ∧ P h else Pre h ∧ ¬ P h) (fun b =>
    match b with
    | true => S₁
    | false => S₂)).mono
    (fun h hp => by classical by_cases hP : P h; exact ⟨true, hp, hP⟩; exact ⟨false, hp, hP⟩)
    (fun _ _ h => h) le_rfl (by simp) le_rfl

/-- Shared interactive soundness spec for `Pure4` modes `b = 1` (`isB2 = false`) and `b = 2` (`isB2 = true`),
returning BOTH `ExtInner4` AND the WHIR descent facts `RGInner4` needed by `Lvm6Inner4X`! -/
private noncomputable def specInner4Pure (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (isB2 : Bool) (x : Hdr4) :
    Spec (commit4 98 >>= fun c0 => sponge4Pure isB2 x >>= fun s => typed4Pure isB2 x >>= fun ty =>
          ring4 17 s.1 (c0 ++ s.2 ++ ty) >>= fun cl => open4Pure cl)
      (fun h => h = [])
      (fun ok h => ok = true →
        (∃ q ∈ cands4 (lane4KContig 98) h,
          SGoodInner4 isB2 q ∧
          TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q)) ∧
        RGInner4 (if isB2 then 2 else 1) h) ε4 0 0 := by
  refine (commitSpec4 (lane4KContig 98) 98).bind' fun c0 => ?_
  let Good : Stack → Prop := fun q =>
    SGoodInner4 isB2 q ∧
    TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
      (z2Of4 layLeaf4 layPure4 isB2 x q)
  refine specCase4 (fun h => ∃ q ∈ cands4 (lane4KContig 98) h, Good q) ?_ ?_
  · refine (((sponge4Pure_spec isB2 x (fun _ => False)).mono
      (fun _ ⟨⟨hl, hp, _, _⟩, _⟩ => ⟨hl, hp, fun _ _ h => h.2.elim⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => c0 = [claim0_1 h, claim0_2 h] ∧ (∀ c ∈ c0, c.Multiaffine 21) ∧
        ∃ q ∈ cands4 (lane4KContig 98) h, Good q)
      (fun h₀ l _ ⟨⟨_, hp, hc0, hma⟩, hEx⟩ _ _ => by
        rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l, cands4_append (lane4KContig 98) hp.1 l]
        exact ⟨hc0, hma, hEx⟩)).bind' fun s => ?_
    refine (((typed4Pure_spec hSL hSP isB2 x (fun _ => False)).mono
      (fun _ ⟨⟨hl, hp, _, _, _, _⟩, _, _, _⟩ => ⟨hl, hp, fun _ _ h => h.2.elim⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => c0 = [claim0_1 h, claim0_2 h] ∧ (∀ c ∈ c0, c.Multiaffine 21) ∧
        (∃ q ∈ cands4 (lane4KContig 98) h, Good q) ∧
        s.1.pt.length = 21 ∧ s.2.length = 32 ∧ ∀ c ∈ s.2, c.Multiaffine 21)
      (fun h₀ l _ ⟨⟨_, hp, hsl, hs2, hsma, _⟩, hc0, hma, hEx⟩ _ _ => by
        rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l, cands4_append (lane4KContig 98) hp.1 l]
        exact ⟨hc0, hma, hEx, hsl, hs2, hsma⟩)).bind' fun ty => ?_
    by_cases hsh : c0.length = 2 ∧ s.1.pt.length = 21 ∧ s.2.length = 32 ∧ ty.length = 4 ∧
        (∀ c ∈ c0, c.Multiaffine 21) ∧ (∀ c ∈ s.2, c.Multiaffine 21) ∧ (∀ c ∈ ty, c.Multiaffine 21)
    swap
    · exact Spec.dead.mono
        (fun _ ⟨⟨_, _, htylen, htyma, _⟩, hc0, hc0ma, _, hsl, hs2, hsma⟩ =>
          hsh ⟨by rw [hc0]; rfl, hsl, hs2, htylen, hc0ma, hsma, htyma⟩)
        (fun _ _ h => h) le_rfl zero_le le_rfl
    have hmaAll : ∀ c ∈ c0 ++ s.2 ++ ty, c.Multiaffine 21 := fun c hc => by
      rcases List.mem_append.mp hc with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hsh.2.2.2.2.1 c h1
        · exact hsh.2.2.2.2.2.1 c h2
      · exact hsh.2.2.2.2.2.2 c h3
    have hlen38 : (c0 ++ s.2 ++ ty).length = 38 := by simp [hsh.1, hsh.2.2.1, hsh.2.2.2.1]
    have hadm : L0_4 * ((c0 ++ s.2 ++ ty).length + 2) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ 17 := by
      rw [hlen38]; unfold L0_4 epsIBNum4_120; decide +kernel
    refine (((ringSpec4U (lane4KContig 98) 17 (by decide) s.1 (c0 ++ s.2 ++ ty) hsh.2.1 hmaAll hadm).mono
      (fun _ ⟨⟨hl, _, _, _, _⟩, _⟩ => hl) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => pinned4 (lane4KContig 98) h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
        ∃ q ∈ cands4 (lane4KContig 98) h, Good q)
      (fun h₀ l _ ⟨⟨_, hp, _, _, _⟩, hc0, _, hEx, _, _, _⟩ _ _ => by
        rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l, cands4_append (lane4KContig 98) hp.1 l]
        exact ⟨pinned4_append (lane4KContig 98) hp l, hc0, hEx⟩)).bind' fun cl => ?_
    refine ((openGood4Pure cl).mono (fun _ ⟨⟨hl, _, _⟩, _⟩ => hl) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => pinned4 (lane4KContig 98) h ∧ cl.Multiaffine 21 ∧
        (∀ q ∈ ball4 (lane4KContig 98) h, cl.Holds 21 q → q ∈ cands4 (lane4KContig 98) h) ∧
        ∃ q ∈ cands4 (lane4KContig 98) h, Good q)
      (fun h₀ l _ ⟨⟨hl, hmaC, htie⟩, hp, hc0, hEx⟩ _ _ => by
        have hne : commits h₀ ≠ [] := by intro h0; rw [h0] at hl; simp at hl
        refine ⟨pinned4_append (lane4KContig 98) hp l, hmaC, fun q hq hcl => ?_, ?_⟩
        · rw [cands4_append (lane4KContig 98) hp.1 l]
          rw [ball4_append (lane4KContig 98) hne l] at hq
          have hAll := (htie q hq hcl).2
          exact ⟨hq, hAll (claim0_1 h₀) (List.mem_append_left _ (List.mem_append_left _ (by rw [hc0]; simp))),
            hAll (claim0_2 h₀) (List.mem_append_left _ (List.mem_append_left _ (by rw [hc0]; simp)))⟩
        · rwa [cands4_append (lane4KContig 98) hp.1 l]) |>.mono
      (fun _ h => h) (fun ok h ⟨hGW, hp, hmaC, htie, hEx⟩ hok => by
        refine ⟨hEx, ?_⟩
        cases isB2
        · exact ⟨hp, cl, hmaC, htie, hGW hok⟩
        · exact ⟨hp, cl, hmaC, htie, hGW hok⟩) le_rfl le_rfl le_rfl
  · refine (((sponge4Pure_spec isB2 x
        (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
          (z2Of4 layLeaf4 layPure4 isB2 x q))).mono
      (fun _ ⟨⟨hl, hp, _, _⟩, hno⟩ => ⟨hl, hp, fun q hq hG => hno ⟨q, hq, hG⟩⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => c0 = [claim0_1 h, claim0_2 h] ∧ ∀ c ∈ c0, c.Multiaffine 21)
      (fun h₀ l _ ⟨⟨_, hp, hc0, hma⟩, _⟩ _ _ => by
        rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l]; exact ⟨hc0, hma⟩)).bind' fun s => ?_
    refine (((typed4Pure_spec hSL hSP isB2 x (fun q => s.1.Holds 21 q ∧ ∀ c ∈ s.2, c.Holds 21 q)).mono
      (fun _ ⟨⟨hl, hp, _, _, _, hd⟩, _, _⟩ => ⟨hl, hp, Doomed.mono hd fun q ⟨hT, hS⟩ => ⟨hS, hT⟩⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => c0 = [claim0_1 h, claim0_2 h] ∧ (∀ c ∈ c0, c.Multiaffine 21) ∧
        s.1.pt.length = 21 ∧ s.2.length = 32 ∧ ∀ c ∈ s.2, c.Multiaffine 21)
      (fun h₀ l _ ⟨⟨_, hp, hsl, hs2, hsma, _⟩, hc0, hma⟩ _ _ => by
        rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l]; exact ⟨hc0, hma, hsl, hs2, hsma⟩)).bind' fun ty => ?_
    by_cases hsh : c0.length = 2 ∧ s.1.pt.length = 21 ∧ s.2.length = 32 ∧ ty.length = 4 ∧
        (∀ c ∈ c0, c.Multiaffine 21) ∧ (∀ c ∈ s.2, c.Multiaffine 21) ∧ (∀ c ∈ ty, c.Multiaffine 21)
    swap
    · exact Spec.dead.mono
        (fun _ ⟨⟨_, _, htylen, htyma, _⟩, hc0, hc0ma, hsl, hs2, hsma⟩ =>
          hsh ⟨by rw [hc0]; rfl, hsl, hs2, htylen, hc0ma, hsma, htyma⟩)
        (fun _ _ h => h) le_rfl zero_le le_rfl
    have hmaAll : ∀ c ∈ c0 ++ s.2 ++ ty, c.Multiaffine 21 := fun c hc => by
      rcases List.mem_append.mp hc with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hsh.2.2.2.2.1 c h1
        · exact hsh.2.2.2.2.2.1 c h2
      · exact hsh.2.2.2.2.2.2 c h3
    have hlen38 : (c0 ++ s.2 ++ ty).length = 38 := by
      simp [hsh.1, hsh.2.2.1, hsh.2.2.2.1]
    have hadm : L0_4 * ((c0 ++ s.2 ++ ty).length + 2) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ 17 := by
      rw [hlen38]; unfold L0_4 epsIBNum4_120; decide +kernel
    exact ((ringSpec4 (lane4KContig 98) 17 (by decide) s.1 (c0 ++ s.2 ++ ty) hsh.2.1 hmaAll hadm).mono
      (fun h ⟨⟨hl, _, _, _, hd⟩, hc0, _, _, _, _⟩ => ⟨hl, fun q hq ⟨hSl, hAll⟩ => by
        have hmem : q ∈ cands4 (lane4KContig 98) h := by
          refine ⟨hq, ?_, ?_⟩
          · exact hAll (claim0_1 h) (List.mem_append_left _ (List.mem_append_left _ (by rw [hc0]; simp)))
          · exact hAll (claim0_2 h) (List.mem_append_left _ (List.mem_append_left _ (by rw [hc0]; simp)))
        exact hd q hmem ⟨fun c hc => hAll c (List.mem_append_right _ hc),
          hSl, fun c hc => hAll c (List.mem_append_left _ (List.mem_append_right _ hc))⟩⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun cl =>
      by
        classical
        exact if hcl : cl.Multiaffine 21 then
          (openSpec4Pure cl hcl).mono (fun _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
            (fun ok _ hfalse htrue => absurd htrue (by simp [hfalse])) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ h => hcl h.2.1) (fun _ _ h => h) le_rfl zero_le le_rfl

/-- **Full 3-mode interactive soundness specification `specInner4`**:
from the empty history, every mode `b ∈ {0, 1, 2}` of `progInner4 inner4Phases b x` satisfies
`Spec ... (fun h => h = []) (fun ok h => ok = true → ExtInner4 b x h ∧ RGInner4 b h) ε4 0 0`! -/
noncomputable def specInner4 (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (b : ℕ) (x : Hdr4) :
    Spec (progInner4 inner4Phases b x) (fun h => h = [])
      (fun ok h => ok = true → ExtInner4 b x h ∧ RGInner4 b h) ε4 0 0 := by
  match b with
  | 0 =>
    unfold progInner4 inner4Phases
    dsimp only
    refine (commitSpec4 lane4KTree96 96).bind' fun c0 => ?_
    refine specCase4 (fun h => ∃ q ∈ cands4 lane4KTree96 h, Lvm6.K.TreeOkG 18 q x.h) ?_ ?_
    · refine (((tree4Leaf_shape_spec x).mono
        (fun _ ⟨⟨hl, hp, _, _⟩, _⟩ => ⟨hl, hp⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
        (fun _ h => c0 = [claim0_1 h, claim0_2 h] ∧ (∀ c ∈ c0, c.Multiaffine 21) ∧
          ∃ q ∈ cands4 lane4KTree96 h, Lvm6.K.TreeOkG 18 q x.h)
        (fun h₀ l _ ⟨⟨_, hp, hc0, hma⟩, hEx⟩ _ _ => by
          rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l, cands4_append lane4KTree96 hp.1 l]
          exact ⟨hc0, hma, hEx⟩)).bind' fun t => ?_
      by_cases hsh : c0.length = 2 ∧ t.1.pt.length = 21 ∧ t.2.length = 12 ∧ (∀ c ∈ t.2, c.Multiaffine 21) ∧
          (∀ c ∈ c0, c.Multiaffine 21)
      swap
      · exact Spec.dead.mono (fun _ ⟨⟨_, _, h1, h2, h3⟩, hc0, h4, _⟩ => hsh ⟨by rw [hc0]; rfl, h1, h2, h3, h4⟩)
          (fun _ _ h => h) le_rfl zero_le le_rfl
      have hmaAll : ∀ c ∈ c0 ++ t.2, c.Multiaffine 21 := fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2; exact hsh.2.2.2.2 c h1; exact hsh.2.2.2.1 c h2
      have hlen14 : (c0 ++ t.2).length = 14 := by simp [hsh.1, hsh.2.2.1]
      have hadm : L0_4 * ((c0 ++ t.2).length + 2) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ 16 := by
        rw [hlen14]; unfold L0_4 epsIBNum4_120; decide +kernel
      refine (((ringSpec4U lane4KTree96 16 (by decide) t.1 (c0 ++ t.2) hsh.2.1 hmaAll hadm).mono
        (fun _ ⟨⟨hl, _, _, _, _⟩, _⟩ => hl) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
        (fun _ h => pinned4 lane4KTree96 h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
          ∃ q ∈ cands4 lane4KTree96 h, Lvm6.K.TreeOkG 18 q x.h)
        (fun h₀ l _ ⟨⟨_, hp, _, _, _⟩, hc0, _, hEx⟩ _ _ => by
          rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l, cands4_append lane4KTree96 hp.1 l]
          exact ⟨pinned4_append lane4KTree96 hp l, hc0, hEx⟩)).bind' fun cl => ?_
      refine ((openGood4Leaf cl).mono (fun _ ⟨⟨hl, _, _⟩, _⟩ => hl) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
        (fun _ h => pinned4 lane4KTree96 h ∧ cl.Multiaffine 21 ∧
          (∀ q ∈ ball4 lane4KTree96 h, cl.Holds 21 q → q ∈ cands4 lane4KTree96 h) ∧
          ∃ q ∈ cands4 lane4KTree96 h, Lvm6.K.TreeOkG 18 q x.h)
        (fun h₀ l _ ⟨⟨hl, hmaC, htie⟩, hp, hc0, hEx⟩ _ _ => by
          have hne : commits h₀ ≠ [] := by intro h0; rw [h0] at hl; simp at hl
          refine ⟨pinned4_append lane4KTree96 hp l, hmaC, fun q hq hcl => ?_, ?_⟩
          · rw [cands4_append lane4KTree96 hp.1 l]
            rw [ball4_append lane4KTree96 hne l] at hq
            have hAll := (htie q hq hcl).2
            exact ⟨hq, hAll (claim0_1 h₀) (List.mem_append_left _ (by rw [hc0]; simp)),
              hAll (claim0_2 h₀) (List.mem_append_left _ (by rw [hc0]; simp))⟩
          · rwa [cands4_append lane4KTree96 hp.1 l]) |>.mono
        (fun _ h => h) (fun ok h ⟨hGW, hp, hmaC, htie, hEx⟩ hok =>
          ⟨hEx, hp, cl, hmaC, htie, hGW hok⟩) le_rfl le_rfl le_rfl
    · refine ((tree4Leaf_spec x).mono
        (fun _ ⟨⟨hl, hp, _, _⟩, hno⟩ => ⟨hl, hp, fun q hq hT => hno ⟨q, hq, hT⟩⟩)
        (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
        (fun _ h => c0 = [claim0_1 h, claim0_2 h] ∧ ∀ c ∈ c0, c.Multiaffine 21)
        (fun h₀ l _ ⟨⟨_, hp, hc0, hma⟩, _⟩ _ _ => by
          rw [claim0_1_append hp.1 l, claim0_2_append hp.1 l]; exact ⟨hc0, hma⟩) |>.bind' fun t => ?_
      by_cases hsh : c0.length = 2 ∧ t.1.pt.length = 21 ∧ t.2.length = 12 ∧ (∀ c ∈ t.2, c.Multiaffine 21) ∧
          (∀ c ∈ c0, c.Multiaffine 21)
      swap
      · exact Spec.dead.mono (fun _ ⟨⟨_, _, h1, h2, h3, _⟩, hc0, h4⟩ => hsh ⟨by rw [hc0]; rfl, h1, h2, h3, h4⟩)
          (fun _ _ h => h) le_rfl zero_le le_rfl
      have hmaAll : ∀ c ∈ c0 ++ t.2, c.Multiaffine 21 := fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2; exact hsh.2.2.2.2 c h1; exact hsh.2.2.2.1 c h2
      have hlen14 : (c0 ++ t.2).length = 14 := by simp [hsh.1, hsh.2.2.1]
      have hadm : L0_4 * ((c0 ++ t.2).length + 2) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ 16 := by
        rw [hlen14]; unfold L0_4 epsIBNum4_120; decide +kernel
      exact (ringSpec4 lane4KTree96 16 (by decide) t.1 (c0 ++ t.2) hsh.2.1 hmaAll hadm).mono
        (fun h ⟨⟨hl, _, _, _, _, hd⟩, hc0, _⟩ => ⟨hl, fun q hq ⟨hSl, hAll⟩ => by
          have hmem : q ∈ cands4 lane4KTree96 h := by
            refine ⟨hq, ?_, ?_⟩
            · exact hAll (claim0_1 h) (List.mem_append_left _ (by rw [hc0]; simp))
            · exact hAll (claim0_2 h) (List.mem_append_left _ (by rw [hc0]; simp))
          exact hd q hmem ⟨hSl, fun c hc => hAll c (List.mem_append_right _ hc)⟩⟩)
        (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind' fun cl =>
      by
        classical
        exact if hcl : cl.Multiaffine 21 then
          (openSpec4Leaf cl hcl).mono (fun _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
            (fun ok _ hfalse htrue => absurd htrue (by simp [hfalse])) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ h => hcl h.2.1) (fun _ _ h => h) le_rfl zero_le le_rfl
  | 1 => exact specInner4Pure hSL hSP false x
  | 2 => exact specInner4Pure hSL hSP true x
  | _ + 3 =>
    exact Spec.fail.mono (fun _ _ => trivial) (fun _ _ h => h) zero_le le_rfl le_rfl

/-! ## 5. 4-ary `lv = 6` FS Transcript Forest & Interactive Potential (`μI_inner4`) -/

/-- Size-checked 4-ary top-down first-preimage walk in log `L`: at every internal step requires
`q.size = nodePayloadBytes4W = 128` so every extracted child lies in `InWins4 _ q`. -/
def walkDown4S (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, d, _ => some d
  | rem + 1, d, pos =>
    match findA4 L d with
    | none => none
    | some q =>
      if q.size = nodePayloadBytes4W then
        let slot := (pos / 4 ^ rem) % 4
        walkDown4S L rem (win q (32 * slot)) (pos % 4 ^ rem)
      else none

/-- Every accepting `climbN4W` run under `¬ FullBad4 L` uniquely binds `d` to `walkDown4S`. -/
theorem climbN4W_runLog_bindsS {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4W π rem d q off k).runLog L = some true →
      ∃ top off', walkDown4S L rem top (q % 4 ^ rem) = some d ∧ (k top off').runLog L = some true
  | 0, d, _, off, k, hrun => ⟨d, off, rfl, hrun⟩
  | rem + 1, d, q, off, k, hrun => by
    unfold climbN4W at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        obtain ⟨top, off', hwalk, hk⟩ := climbN4W_runLog_bindsS hb π rem e.2 (q / 4) (off + 96) k hrun
        refine ⟨top, off', ?_, hk⟩
        have hfind := findA4_of_find_query hb hf
        have hsz := nodeQuery4W_size (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))
        have hwin := nodeQuery4W_win_cur (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))
        have hstep : ∀ (n : ℕ) (r : Digest) (p : ℕ),
            p % 4 = q % 4 → walkDown4S L n r (p / 4) = some e.2 → walkDown4S L (n + 1) r p = some d := by
          intro n
          induction n with
          | zero =>
            intro r p hp hw
            simp only [walkDown4S, Option.some.injEq] at hw
            subst hw
            simp only [walkDown4S, pow_zero, Nat.div_one, hfind, hsz, ↓reduceIte, hp]
            simpa [Nat.mod_mod] using congrArg some hwin
          | succ m ih =>
            intro r p hp hw
            unfold walkDown4S at hw ⊢
            cases hfr : findA4 L r with
            | none => simp [hfr] at hw
            | some qr =>
              rw [hfr] at hw
              dsimp only at hw ⊢
              split_ifs at hw ⊢ with hsz
              · have hdiv : p / 4 / 4 ^ m = p / 4 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
                have hmod : p / 4 % 4 ^ m = (p % 4 ^ (m + 1)) / 4 := by rw [pow_succ', Nat.mod_mul_right_div_self]
                have hmod4 : (p % 4 ^ (m + 1)) % 4 = p % 4 :=
                  Nat.mod_mod_of_dvd p (dvd_pow_self 4 (Nat.succ_ne_zero m))
                rw [hdiv, hmod] at hw
                exact ih (win qr (32 * (p / 4 ^ (m + 1) % 4))) (p % 4 ^ (m + 1)) (hmod4.trans hp) hw
        have hqmod : (q % 4 ^ (rem + 1)) / 4 = (q / 4) % 4 ^ rem := by rw [pow_succ', Nat.mod_mul_right_div_self]
        have hqmod4 : (q % 4 ^ (rem + 1)) % 4 = q % 4 :=
          Nat.mod_mod_of_dvd q (dvd_pow_self 4 (Nat.succ_ne_zero rem))
        exact hstep rem top (q % 4 ^ (rem + 1)) hqmod4 (by rw [hqmod]; exact hwalk)

private theorem bl_len (b : ByteArray) : (Lvm.Replay.bl b).length = b.size := rfl

/-- Reconstruct the `lv = 6` 4-ary committed oracle word from log `L` and `2,048 B` cap bytes. -/
def word4Of (L : Log) (capBytes : ByteArray) (ht lb : ℕ) : LeanVM.Protocol.Compile.Word := fun p =>
  let rem := (ht - capLog4) / 2
  let pos := p % 2 ^ ht
  let capIdx := pos / 4 ^ rem
  let root := win capBytes (32 * capIdx)
  match walkDown4S L rem root (pos % 4 ^ rem) with
  | none => List.replicate (lb / 8) 0
  | some d₀ =>
    match findA4 L d₀ with
    | none => List.replicate (lb / 8) 0
    | some leafQ =>
      if leafQ.size = lb then padRowOf kOfBytes (lb / 8) (lb / 8) (Lvm.Replay.bl leafQ)
      else List.replicate (lb / 8) 0

theorem wellShaped_word4Of (L : Log) (capBytes : ByteArray) (ht lb : ℕ) :
    WellShaped (lb / 8) (word4Of L capBytes ht lb) := by
  intro p
  unfold word4Of
  dsimp only
  cases walkDown4S L ((ht - capLog4) / 2) (win capBytes (32 * (p % 2 ^ ht / 4 ^ ((ht - capLog4) / 2))))
      (p % 2 ^ ht % 4 ^ ((ht - capLog4) / 2)) with
  | none => simp
  | some d₀ =>
    dsimp only
    cases findA4 L d₀ with
    | none => simp
    | some leafQ =>
      dsimp only
      split_ifs
      · simp [padRowOf, rowOf]
      · simp

private theorem findA4_take_of_not_later {L : Log} {j : ℕ} {d : Digest}
    (hno : ∀ k (hk : k < L.length), j ≤ k → L[k].2 ≠ d) :
    findA4 L d = findA4 (L.take j) d := by
  unfold findA4
  have h1 : L.find? (fun e => decide (e.2 = d)) = (L.take j).find? (fun e => decide (e.2 = d)) := by
    have hsplit : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
    conv_lhs => rw [hsplit]
    rw [List.find?_append]
    cases hf : (L.take j).find? (fun e => decide (e.2 = d)) with
    | some e => rfl
    | none =>
      simp only [Option.none_or]
      rw [List.find?_eq_none]
      intro e he
      obtain ⟨t, ht, het⟩ := List.getElem_of_mem he
      have hjlt : j + t < L.length := by simp at ht; omega
      have heq : e = L[j + t] := by rw [← het, List.getElem_drop]
      subst heq
      simpa using hno (j + t) hjlt (by omega)
  rw [h1]

private theorem findA4_some_index {L : Log} {d : Digest} {q : ByteArray} (h : findA4 L d = some q) :
    ∃ i, ∃ hi : i < L.length, L[i].1 = q ∧ L[i].2 = d := by
  unfold findA4 at h
  cases hf : L.find? (fun e => decide (e.2 = d)) with
  | none => simp [hf] at h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hdeq : e.2 = d := by simpa using List.find?_some hf
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
    exact ⟨i, hi, by rw [hei, h], by rw [hei, hdeq]⟩

private theorem inWins4_node128 {q : ByteArray} (hsz : q.size = nodePayloadBytes4W) {slot : ℕ} (hs : slot < 4) :
    InWins4 (win q (32 * slot)) q := by
  refine ⟨by rw [hsz]; decide, 32 * slot, ?_, ?_, rfl⟩
  · match slot, hs with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [refOffsets4Ary]
  · rw [hsz]; unfold nodePayloadBytes4W; omega

private theorem walkDown4S_take {L : Log} (hb : ¬ FullBad4 L) {j : ℕ} (hj : j ≤ L.length) :
    ∀ (rem : ℕ) (root : Digest) (pos : ℕ),
      (∀ k (hk : k < L.length), j ≤ k → L[k].2 ≠ root) →
      walkDown4S L rem root pos = walkDown4S (L.take j) rem root pos ∧
      (∀ d₀, walkDown4S L rem root pos = some d₀ → ∀ k (hk : k < L.length), j ≤ k → L[k].2 ≠ d₀)
  | 0, root, _, hno => ⟨rfl, fun d₀ hd => by simp [walkDown4S] at hd; subst hd; exact hno⟩
  | rem + 1, root, pos, hno => by
    have hfEq := findA4_take_of_not_later hno
    unfold walkDown4S
    rw [← hfEq]
    cases hf : findA4 L root with
    | none => exact ⟨rfl, fun _ h => by cases h⟩
    | some q =>
      dsimp only
      split_ifs with hsz
      · obtain ⟨i, hi, hqi, hdi⟩ := findA4_some_index hf
        have hij : i < j := by
          by_contra hge
          exact hno i hi (Nat.le_of_not_lt hge) hdi
        have hnoChild : ∀ k (hk : k < L.length), j ≤ k → L[k].2 ≠ win q (32 * (pos / 4 ^ rem % 4)) := by
          intro k hk hjk heq
          have hin : InWins4 L[k].2 L[i].1 := by
            rw [hqi, heq]
            exact inWins4_node128 hsz (Nat.mod_lt _ (by decide))
          exact hb (Or.inr (Or.inr ⟨i, k, by omega, hk, hin⟩))
        exact walkDown4S_take hb hj rem (win q (32 * (pos / 4 ^ rem % 4))) (pos % 4 ^ rem) hnoChild
      · exact ⟨rfl, fun _ h => by cases h⟩

/-- Under `¬ FullBad4 L`, once all 64 cap roots appear in `InWins4` of queries at indices `≤ j`,
`word4Of L capBytes ht lb` is frozen to `word4Of (L.take j) capBytes ht lb`! -/
theorem word4Of_take {L : Log} (hb : ¬ FullBad4 L) {j : ℕ} (hj : j < L.length)
    {capBytes : ByteArray} {ht lb : ℕ} (hht : 2 ^ ht = 64 * 4 ^ ((ht - capLog4) / 2))
    (hcap : ∀ m < 64, ∃ i, ∃ hi : i < L.length, i ≤ j ∧ InWins4 (win capBytes (32 * m)) L[i].1) :
    word4Of L capBytes ht lb = word4Of (L.take j) capBytes ht lb := by
  funext p
  unfold word4Of
  dsimp only
  set rem := (ht - capLog4) / 2
  set pos := p % 2 ^ ht
  have hposLt : pos < 2 ^ ht := Nat.mod_lt p (Nat.two_pow_pos ht)
  have hmLt : pos / 4 ^ rem < 64 := Nat.div_lt_of_lt_mul (by omega)
  obtain ⟨i, hi, hij, hin⟩ := hcap (pos / 4 ^ rem) hmLt
  have hnoRoot : ∀ k (hk : k < L.length), j ≤ k → L[k].2 ≠ win capBytes (32 * (pos / 4 ^ rem)) := by
    intro k hk hjk heq
    exact hb (Or.inr (Or.inr ⟨i, k, by omega, hk, by rwa [heq]⟩))
  obtain ⟨hwEq, hnoLeaf⟩ := walkDown4S_take hb (Nat.le_of_lt hj) rem (win capBytes (32 * (pos / 4 ^ rem))) (pos % 4 ^ rem) hnoRoot
  rw [← hwEq]
  cases hwd : walkDown4S L rem (win capBytes (32 * (pos / 4 ^ rem))) (pos % 4 ^ rem) with
  | none => rfl
  | some d₀ =>
    dsimp only
    rw [findA4_take_of_not_later (hnoLeaf d₀ hwd)]

/-- Per-item byte widths of `.read` events emitted by `walk4`. -/
def rdWidths4Item : Item4 → List ℕ
  | .E m => List.replicate m 16
  | .K m => List.replicate m 8
  | .G _ => [8]
  | .pos _ _ => [8]
  | _ => []

/-- Exact sequence of byte widths of `.read` events for mode `b` (`0` -> `Leaf4`, `1/2` -> `Pure4`). -/
def rdWidths4 (b : ℕ) : List ℕ :=
  (if b = 0 then schedLeaf4_t8 else schedPure4_t7).flatMap rdWidths4Item

theorem rdWidths4Item_pos (it : Item4) : ∀ w ∈ rdWidths4Item it, 0 < w := by
  cases it <;> simp [rdWidths4Item]

theorem rdWidths4_pos (b n : ℕ) : 0 < (rdWidths4 b).getD n 16 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (rdWidths4 b)[n]? with
  | none => decide
  | some w =>
    have hmem : w ∈ rdWidths4 b := List.mem_of_getElem? h
    simp only [rdWidths4, List.mem_flatMap] at hmem
    obtain ⟨it, _, hw⟩ := hmem
    exact rdWidths4Item_pos it w hw

/-- Number of `.read` events in a verifier history `h`. -/
def nReads4 : List Ev → ℕ
  | [] => 0
  | .read _ :: t => nReads4 t + 1
  | _ :: t => nReads4 t

theorem nReads4_append (h₁ h₂ : List Ev) : nReads4 (h₁ ++ h₂) = nReads4 h₁ + nReads4 h₂ := by
  induction h₁ with
  | nil => simp [nReads4]
  | cons e t ih => cases e <;> simp [nReads4, ih] <;> omega

/-- Program state of a `.prog` node in the 4-ary FS transcript forest. -/
structure PS4 where
  p  : VerifierProgram Bool
  h  : List Ev
  hb : List Ev

/-- Single `.query` opening step using the committed word already stored in `h`. -/
inductive OpenStep4 : (VerifierProgram Bool × List Ev) → (VerifierProgram Bool × List Ev) → Prop where
  | mk {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool} {h : List Ev} {rows : List (List K)} :
      answer h i ps = some rows →
      OpenStep4 (.query i ps k, h) (k rows, h ++ [Ev.query rows])

/-- Reflexive-transitive closure of `.query` opening steps. -/
abbrev Opens4 := Relation.ReflTransGen OpenStep4

/-- Maximal sequence of `.query` opening steps reaching a non-`.query` program `p₀`. -/
def OpensTo4 (s : PS4) (h₀ : List Ev) (p₀ : VerifierProgram Bool) : Prop :=
  Opens4 (s.p, s.h) (p₀, h₀) ∧ ∀ i ps k, p₀ ≠ .query i ps k

theorem openStep4_det {a b c : VerifierProgram Bool × List Ev}
    (h1 : OpenStep4 a b) (h2 : OpenStep4 a c) : b = c := by
  cases h1 with
  | mk ha1 =>
    cases h2 with
    | mk ha2 =>
      rw [ha1] at ha2; cases ha2; rfl

theorem opensTo4_det {s : PS4} {h₁ h₂ : List Ev} {p₁ p₂ : VerifierProgram Bool}
    (ho1 : OpensTo4 s h₁ p₁) (ho2 : OpensTo4 s h₂ p₂) : h₁ = h₂ ∧ p₁ = p₂ := by
  have hgen : ∀ {x y z : VerifierProgram Bool × List Ev},
      Opens4 x y → Opens4 x z →
      (∀ i ps k, y.1 ≠ .query i ps k) → (∀ i ps k, z.1 ≠ .query i ps k) → y = z := by
    intro x y z hxy hxz hy hz
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases hxz using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hst _ => cases hst; exact absurd rfl (hy _ _ _)
    | head hst1 _ ih =>
      cases hxz using Relation.ReflTransGen.head_induction_on with
      | refl => cases hst1; exact absurd rfl (hz _ _ _)
      | head hst2 htail =>
        rw [openStep4_det hst1 hst2] at ih
        exact ih htail
  have hEq := hgen ho1.1 ho2.1 ho1.2 ho2.2
  exact ⟨congrArg Prod.snd hEq, congrArg Prod.fst hEq⟩

theorem opens4_inv {P : VerifierProgram Bool} {p₁ p₂ : VerifierProgram Bool} {h₁ h₂ : List Ev}
    (hinv : P.Reachable h₁ ∧ P.after h₁ = some p₁) (ho : Opens4 (p₁, h₁) (p₂, h₂)) :
    P.Reachable h₂ ∧ P.after h₂ = some p₂ := by
  generalize hx : (p₁, h₁) = x at ho
  generalize hy : (p₂, h₂) = y at ho
  induction ho generalizing p₁ h₁ p₂ h₂ with
  | refl => cases hx; cases hy; exact hinv
  | tail _ hst ih =>
    rename_i mid _
    rcases mid with ⟨pm, hm⟩
    obtain ⟨hrm, ham⟩ := ih hinv hx rfl
    cases hy
    cases hst with
    | @mk _ _ _ _ rows hans =>
      have ha' := Lvm.FS.Scheme.after_snoc ham (Ev.query rows)
      simp only [VerifierProgram.after] at ha'
      exact ⟨VerifierProgram.Reachable.query hrm ham hans, ha'⟩

theorem opens4_escR (D : List Ev → Prop) {p₁ p₂ : VerifierProgram Bool} {h₁ h₂ : List Ev}
    (ho : Opens4 (p₁, h₁) (p₂, h₂)) : escR D h₁ p₁ = escR D h₂ p₂ := by
  generalize hx : (p₁, h₁) = x at ho
  generalize hy : (p₂, h₂) = y at ho
  induction ho generalizing p₁ h₁ p₂ h₂ with
  | refl => cases hx; cases hy; rfl
  | tail _ hst ih =>
    rename_i mid _
    rcases mid with ⟨pm, hm⟩
    have h1 := ih hx rfl
    cases hy
    cases hst with
    | mk hans =>
      rw [h1]
      simp [escR, hans]

theorem opens4_nReads {p₁ p₂ : VerifierProgram Bool} {h₁ h₂ : List Ev}
    (ho : Opens4 (p₁, h₁) (p₂, h₂)) : nReads4 h₂ = nReads4 h₁ := by
  generalize hx : (p₁, h₁) = x at ho
  generalize hy : (p₂, h₂) = y at ho
  induction ho generalizing p₁ h₁ p₂ h₂ with
  | refl => cases hx; cases hy; rfl
  | tail _ hst ih =>
    rename_i mid _
    rcases mid with ⟨pm, hm⟩
    have h1 := ih hx rfl
    cases hy
    cases hst
    simp [nReads4_append, nReads4, h1]

/-- Deterministic sequence of `.read` steps consuming all bytes of `msg` using widths `rdWidths4 b`. -/
inductive Reads4 (b : ℕ) : VerifierProgram Bool → List Ev → Bytes → VerifierProgram Bool → List Ev → Prop where
  | nil {p : VerifierProgram Bool} {h : List Ev} : Reads4 b p h [] p h
  | step {k : E → VerifierProgram Bool} {h : List Ev} {msg : Bytes} {p' : VerifierProgram Bool} {h' : List Ev} :
      (rdWidths4 b).getD (nReads4 h) 16 ≤ msg.length →
      Reads4 b (k (eOfBytes (msg.take ((rdWidths4 b).getD (nReads4 h) 16))))
        (h ++ [Ev.read (eOfBytes (msg.take ((rdWidths4 b).getD (nReads4 h) 16)))])
        (msg.drop ((rdWidths4 b).getD (nReads4 h) 16)) p' h' →
      Reads4 b (.read k) h msg p' h'

private theorem reads4_nil_inv {b : ℕ} {p p' : VerifierProgram Bool} {h h' : List Ev}
    (hr : Reads4 b p h [] p' h') : p' = p ∧ h' = h := by
  cases hr with
  | nil => exact ⟨rfl, rfl⟩
  | step hle _ => have hpos := rdWidths4_pos b (nReads4 h); simp only [List.length_nil] at hle; omega

private theorem reads4_not_commit {b ht wd : ℕ} {k : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    {ks : E → VerifierProgram Bool} (hr : Reads4 b (.commit ht wd k) h msg (.sample ks) h') : False := by
  generalize hp : VerifierProgram.commit ht wd k = p at hr
  generalize hq : VerifierProgram.sample ks = q at hr
  cases hr with
  | nil => rw [← hp] at hq; cases hq
  | step => cases hp

theorem reads4_det {b : ℕ} {p : VerifierProgram Bool} {h : List Ev} {msg : Bytes}
    {p₁ p₂ : VerifierProgram Bool} {h₁ h₂ : List Ev}
    (r1 : Reads4 b p h msg p₁ h₁) (r2 : Reads4 b p h msg p₂ h₂) : p₁ = p₂ ∧ h₁ = h₂ := by
  induction r1 with
  | nil => exact (reads4_nil_inv r2).imp Eq.symm Eq.symm
  | @step k h0 msg0 p' h' hle _ ih =>
    have hpos := rdWidths4_pos b (nReads4 h0)
    cases r2 with
    | nil => simp only [List.length_nil] at hle; omega
    | step _ r2' => exact ih r2'

theorem reads4_inv {b : ℕ} {P : VerifierProgram Bool} {p p' : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    (hinv : P.Reachable h ∧ P.after h = some p) (hr : Reads4 b p h msg p' h') :
    (P.Reachable h' ∧ P.after h' = some p') ∧ (msg ≠ [] → Boundary h' ∧ ∃ k, p = .read k) := by
  induction hr with
  | nil => exact ⟨hinv, fun hne => absurd rfl hne⟩
  | @step k h0 msg0 p1 h1 hle hr' ih =>
    have ha' := Lvm.FS.Scheme.after_snoc hinv.2 (Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16))))
    simp only [VerifierProgram.after] at ha'
    have hinv' : P.Reachable (h0 ++ [Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))]) ∧
        P.after (h0 ++ [Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))]) =
          some (k (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))) :=
      ⟨VerifierProgram.Reachable.read _ hinv.1 hinv.2, ha'⟩
    obtain ⟨hinv1, hbd1⟩ := ih hinv'
    refine ⟨hinv1, fun _ => ⟨?_, ⟨k, rfl⟩⟩⟩
    by_cases hd : msg0.drop ((rdWidths4 b).getD (nReads4 h0) 16) = []
    · rw [hd] at hr'
      obtain ⟨_, rfl⟩ := reads4_nil_inv hr'
      exact Lvm.FS.Scheme.boundary_snoc_read _ _
    · exact (hbd1 hd).1

theorem reads4_preserves_D {b : ℕ} {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop}
    {εmax L T : ℝ≥0∞} (S : Spec P (fun h => h = []) Post εmax L T)
    {p p' : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    (hinv : P.Reachable h ∧ P.after h = some p) (hr : Reads4 b p h msg p' h') (hD : S.D [] h) :
    S.D [] h' := by
  induction hr with
  | nil => exact hD
  | @step k h0 msg0 p1 h1 _ _ ih =>
    have hD1 := S.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))
      (VerifierProgram.reach_nil_iff.2 hinv.1) hinv.2 hD
    have ha' := Lvm.FS.Scheme.after_snoc hinv.2 (Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16))))
    simp only [VerifierProgram.after] at ha'
    exact ih ⟨VerifierProgram.Reachable.read _ hinv.1 hinv.2, ha'⟩ hD1

/-- Nodes in the 4-ary `lv = 6` FS transcript forest: either an active program state `.prog`
or an in-progress 4-chunk cap absorption `.cap` (`c ∈ {1, 2, 3}`). -/
inductive NI4 where
  | prog (b : ℕ) (x : Hdr4) (s : PS4)
  | cap (b : ℕ) (x : Hdr4) (h₀ : List Ev) (ht wd : ℕ) (k : VerifierProgram Bool) (c : ℕ) (accBytes : ByteArray)

/-- Well-formed seed header extracted from a seed query suffix `hdr` (`magic[7] = 0x02`, strictly disjoint from `0x03` Step-16!). -/
def ValidSeedHdr4 (hdr : ByteArray) (b : ℕ) (x : Hdr4) : Prop :=
  hdr.data.getD 7 0 = 0x02 ∧
  ((Lvm.u64At hdr 8 = 0 ∧ hdr.size = hdrLen4 43 ∧ b = 0 ∧ x = hdrView4 43 (Lvm.Replay.bl hdr)) ∨
   ((Lvm.u64At hdr 8 = 1 ∨ Lvm.u64At hdr 8 = 2) ∧ hdr.size = hdrLen4 44 ∧
     b = Lvm.u64At hdr 8 ∧ x = hdrView4 44 (Lvm.Replay.bl hdr)))

/-- **4-ary `lv = 6` FS transcript forest predicate (`IsNode4 L j I`)**:
assigns a unique deterministic node `I : NI4` to log entry `j` under `¬ FullBad4 L`! -/
inductive IsNode4 (L : Log) : ℕ → NI4 → Prop where
  | seed {j i0 : ℕ} {a₀ st₀ : Digest} {hdr : ByteArray} {b : ℕ} {x : Hdr4} :
      i0 < j →
      L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) →
      L[j]? = some (Lvm.digestBytes a₀ ++ hdr, st₀) →
      (Lvm.digestBytes a₀ ++ hdr).size ≤ queryCap →
      ValidSeedHdr4 hdr b x →
      IsNode4 L j (.prog b x ⟨progInner4 inner4Phases b x, [], []⟩)
  | capStart {i j : ℕ} {b : ℕ} {x : Hdr4} {s₀ : PS4} {h₀ : List Ev} {ht wd : ℕ} {k : VerifierProgram Bool}
      {qi chunk : ByteArray} {ai a : Digest} :
      IsNode4 L i (.prog b x s₀) → i < j →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ chunk, a) →
      chunk.size = 32 * capChunkRoots4 →
      OpensTo4 s₀ h₀ (.commit ht wd k) →
      IsNode4 L j (.cap b x h₀ ht wd k 1 chunk)
  | capStep {i j : ℕ} {b : ℕ} {x : Hdr4} {h₀ : List Ev} {ht wd : ℕ} {k : VerifierProgram Bool}
      {c : ℕ} {accBytes qi chunk : ByteArray} {ai a : Digest} :
      IsNode4 L i (.cap b x h₀ ht wd k c accBytes) → i < j → c < 3 →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ chunk, a) →
      chunk.size = 32 * capChunkRoots4 →
      IsNode4 L j (.cap b x h₀ ht wd k (c + 1) (accBytes ++ chunk))
  | capFin {i j : ℕ} {b : ℕ} {x : Hdr4} {h₀ : List Ev} {ht wd : ℕ} {k : VerifierProgram Bool}
      {accBytes qi chunk : ByteArray} {ai a : Digest} :
      IsNode4 L i (.cap b x h₀ ht wd k 3 accBytes) → i < j →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ chunk, a) →
      chunk.size = 32 * capChunkRoots4 →
      IsNode4 L j (.prog b x ⟨k,
        h₀ ++ [Ev.commit ht wd (word4Of (L.take j) (accBytes ++ chunk) ht (8 * wd))],
        h₀ ++ [Ev.commit ht wd (word4Of (L.take j) (accBytes ++ chunk) ht (8 * wd))]⟩)
  | child {i j : ℕ} {b : ℕ} {x : Hdr4} {s₀ : PS4} {h₀ h₁ : List Ev} {p₀ : VerifierProgram Bool}
      {k : E → VerifierProgram Bool} {qi msg : ByteArray} {ai a : Digest} :
      IsNode4 L i (.prog b x s₀) → i < j →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ msg, a) →
      (Lvm.digestBytes ai ++ msg).size ≤ queryCap →
      OpensTo4 s₀ h₀ p₀ →
      Reads4 b p₀ h₀ (Lvm.Replay.bl msg) (.sample k) h₁ →
      IsNode4 L j (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], if msg.size = 0 then s₀.hb else h₁⟩)

private theorem digestBytes_append_inj {d₁ d₂ : Digest} {m₁ m₂ : ByteArray}
    (h : Lvm.digestBytes d₁ ++ m₁ = Lvm.digestBytes d₂ ++ m₂) : d₁ = d₂ ∧ m₁ = m₂ := by
  have hdata := congrArg ByteArray.data h
  simp only [ByteArray.data_append] at hdata
  have h1 : (Lvm.digestBytes d₁).data = (Lvm.digestBytes d₂).data := by
    have hs1 : (Lvm.digestBytes d₁).data.size = 32 := d₁.size_toArray
    have hs2 : (Lvm.digestBytes d₂).data.size = 32 := d₂.size_toArray
    apply Array.ext (by omega)
    intro k hk1 hk2
    have hget := congrArg (fun a : Array UInt8 => a[k]?) hdata
    rw [Array.getElem?_append_left hk1, Array.getElem?_append_left hk2] at hget
    simpa [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2] using hget
  have hd : d₁ = d₂ := by
    apply Vector.ext; intro k hk
    have := congrArg (fun a : Array UInt8 => a[k]?) h1
    simpa [Lvm.digestBytes, Array.getElem?_eq_getElem, hk] using this
  subst hd
  have hm : m₁.data = m₂.data := by
    have hsz : m₁.data.size = m₂.data.size := by
      have := congrArg Array.size hdata
      simp only [Array.size_append] at this; omega
    apply Array.ext hsz
    intro k hk1 hk2
    have hget := congrArg (fun a : Array UInt8 => a[(Lvm.digestBytes d₁).data.size + k]?) hdata
    rw [Array.getElem?_append_right (Nat.le_add_right _ _),
        Array.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hget
    simpa [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2] using hget
  exact ⟨rfl, ByteArray.ext hm⟩

theorem isNode4_query_ge32 {L : Log} {j : ℕ} {I : NI4} (h : IsNode4 L j I) :
    ∃ q a, L[j]? = some (q, a) ∧ 32 ≤ q.size := by
  have hsz32 : ∀ d : Digest, (Lvm.digestBytes d).size = 32 := fun d => d.size_toArray
  cases h with
  | seed _ _ hj _ _ | capStart _ _ _ hj _ _ | capStep _ _ _ _ hj _ | capFin _ _ _ hj _ | child _ _ _ hj _ _ _ =>
    refine ⟨_, _, hj, ?_⟩
    rw [ByteArray.size_append, hsz32]
    omega

private theorem rdWidths4_even (b k : ℕ) : (rdWidths4 b).getD k 16 % 2 = 0 := by
  have hItem : ∀ it : Item4, ∀ w ∈ rdWidths4Item it, w % 2 = 0 := fun it w hw => by
    cases it <;> simp [rdWidths4Item] at hw
    · exact hw.2 ▸ rfl
    · exact hw.2 ▸ rfl
    · exact hw ▸ rfl
    · exact hw ▸ rfl
  have hAll : ∀ l : List Item4, ∀ w ∈ l.flatMap rdWidths4Item, w % 2 = 0 := fun l w hw => by
    obtain ⟨it, _, hw'⟩ := List.mem_flatMap.mp hw
    exact hItem it w hw'
  unfold rdWidths4
  split_ifs with h0
  · cases hget : (schedLeaf4_t8.flatMap rdWidths4Item)[k]? with
    | none => simp [List.getD_eq_getElem?_getD, hget]
    | some w =>
      simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      exact hAll schedLeaf4_t8 w (List.mem_of_getElem? hget)
  · cases hget : (schedPure4_t7.flatMap rdWidths4Item)[k]? with
    | none => simp [List.getD_eq_getElem?_getD, hget]
    | some w =>
      simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      exact hAll schedPure4_t7 w (List.mem_of_getElem? hget)

private theorem reads4_length_even {b : ℕ} {p p' : VerifierProgram Bool} {h h' : List Ev} {bs : Bytes}
    (hr : Reads4 b p h bs p' h') : bs.length % 2 = 0 := by
  induction hr with
  | nil => rfl
  | @step p0 h0 bs0 p1 h1 hle _ ih =>
    have hw := rdWidths4_even b (nReads4 h0)
    rw [List.length_drop] at ih
    omega

/-- Every `IsNode4` query has even byte length (`≥ 32`), hence is strictly disjoint from all odd-length MCHG Merkle queries (`qTag = 1`)! -/
theorem isNode4_query_even {L : Log} {j : ℕ} {I : NI4} (h : IsNode4 L j I) :
    ∃ q a, L[j]? = some (q, a) ∧ 32 ≤ q.size ∧ q.size % 2 = 0 := by
  have hsz32 : ∀ d : Digest, (Lvm.digestBytes d).size = 32 := fun d => d.size_toArray
  cases h with
  | seed _ _ hj _ hv =>
    refine ⟨_, _, hj, by rw [ByteArray.size_append, hsz32]; omega, ?_⟩
    rw [ByteArray.size_append, hsz32]
    rcases hv.2 with ⟨_, hs, _, _⟩ | ⟨_, hs, _, _⟩ <;> rw [hs] <;> decide
  | capStart _ _ _ hj hch _ | capStep _ _ _ _ hj hch | capFin _ _ _ hj hch =>
    refine ⟨_, _, hj, by rw [ByteArray.size_append, hsz32]; omega, ?_⟩
    rw [ByteArray.size_append, hsz32, hch]; decide
  | child _ _ _ hj _ _ hr =>
    refine ⟨_, _, hj, by rw [ByteArray.size_append, hsz32]; omega, ?_⟩
    rw [ByteArray.size_append, hsz32]
    have hev := reads4_length_even hr
    rw [bl_len] at hev
    omega

private theorem getElem?_eq_of_snd_eq {L : Log} (hb : ¬ FullBad4 L) {i₁ i₂ : ℕ} {q₁ q₂ : ByteArray} {a : Digest}
    (h1 : L[i₁]? = some (q₁, a)) (h2 : L[i₂]? = some (q₂, a)) : i₁ = i₂ ∧ q₁ = q₂ := by
  have hnd : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hi1 : i₁ < L.length := by cases lt_or_ge i₁ L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at h1
  have hi2 : i₂ < L.length := by cases lt_or_ge i₂ L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at h2
  rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at h1
  rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at h2
  have hij : i₁ = i₂ := by
    have hp := List.pairwise_iff_getElem.mp hnd
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hp i₁ i₂ (by simp [hi1]) (by simp [hi2]) hlt (by simp [h1, h2])
    · exact hp i₂ i₁ (by simp [hi2]) (by simp [hi1]) hgt (by simp [h1, h2])
  subst hij
  rw [h1] at h2
  exact ⟨rfl, congrArg Prod.fst h2⟩

private theorem isNode4_cap_c_pos {L : Log} {j b ht wd c : ℕ} {x : Hdr4} {h₀ : List Ev} {k : VerifierProgram Bool}
    {accBytes : ByteArray} (h : IsNode4 L j (.cap b x h₀ ht wd k c accBytes)) : 1 ≤ c ∧ c ≤ 3 := by
  cases h with
  | capStart => exact ⟨le_rfl, by decide⟩
  | capStep _ _ hc _ _ _ => omega

/-- **Uniqueness of nodes in the 4-ary FS forest** under `¬ FullBad4 L`! -/
theorem isNode4_unique {L : Log} (hb : ¬ FullBad4 L) : ∀ {j : ℕ} {I₁ I₂ : NI4},
    IsNode4 L j I₁ → IsNode4 L j I₂ → I₁ = I₂ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro I₁ I₂ h1 h2
    have hnotSeed : ∀ {i i0 : ℕ} {I : NI4} {q₀ : ByteArray} {a₀ : Digest},
        IsNode4 L i I → L[i]? = some (q₀, a₀) → L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) → False := by
      intro i i0 I q₀ a₀ hI hi hi0
      obtain ⟨_, hqEq⟩ := getElem?_eq_of_snd_eq hb hi hi0
      obtain ⟨q', a', hq', hge⟩ := isNode4_query_ge32 hI
      rw [hi, Option.some.injEq] at hq'
      have hq1 : q' = ⟨q0Inner4.toArray⟩ := (congrArg Prod.fst hq').symm.trans hqEq
      subst hq1
      exact absurd hge (by decide)
    cases h1 with
    | seed hi0_1 hq0_1 hj1 _ hv1 =>
      cases h2 with
      | seed hi0_2 hq0_2 hj2 _ hv2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨hqa, _⟩ := Prod.mk.inj hj2
        obtain ⟨_, hhdr⟩ := digestBytes_append_inj hqa
        subst hhdr
        rcases hv1.2 with ⟨h0, _, rfl, rfl⟩ | ⟨h12, _, rfl, rfl⟩ <;>
        rcases hv2.2 with ⟨h0', _, rfl, rfl⟩ | ⟨h12', _, rfl, rfl⟩
        · rfl
        · omega
        · omega
        · rfl
      | capStart hI2 _ hi2 hj2 _ _ | capStep hI2 _ _ hi2 hj2 _ | capFin hI2 _ hi2 hj2 _ | child hI2 _ hi2 hj2 _ _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI2 hi2 hq0_1)
    | capStart hI1 hij1 hi1 hj1 _ ho1 =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ ho2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hchEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq; subst hchEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, hpeq⟩ := opensTo4_det ho1 ho2
        cases hpeq; rfl
      | capStep hI2 _ _ hi2 hj2 _ | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | child hI2 _ hi2 hj2 _ ho2 hr2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, hpeq⟩ := opensTo4_det ho1 ho2
        rw [← hpeq] at hr2
        exact False.elim (reads4_not_commit hr2)
    | capStep hI1 hij1 hc1 hi1 hj1 _ =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ _ | child hI2 _ hi2 hj2 _ _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | capStep hI2 _ _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hchEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq; subst hchEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; rfl
      | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; omega
    | capFin hI1 hij1 hi1 hj1 _ =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ _ | child hI2 _ hi2 hj2 _ _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | capStep hI2 _ hc2 hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; omega
      | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hchEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq; subst hchEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; rfl
    | child hI1 hij1 hi1 hj1 _ ho1 hr1 =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ ho2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, hpeq⟩ := opensTo4_det ho1 ho2
        rw [hpeq] at hr1
        exact False.elim (reads4_not_commit hr1)
      | capStep hI2 _ _ hi2 hj2 _ | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | child hI2 _ hi2 hj2 _ ho2 hr2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hmsgEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        have ha2 : _ = _ := (Prod.mk.inj hj2).2
        subst haEq; subst hmsgEq; subst ha2
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, rfl⟩ := opensTo4_det ho1 ho2
        obtain ⟨hkp, rfl⟩ := reads4_det hr1 hr2
        cases hkp; rfl

/-- Appending entries to `L` preserves `IsNode4` on every existing index `j < L.length`! -/
theorem isNode4_append {L L₂ : Log} {j : ℕ} (hj : j < L.length) (I : NI4) :
    IsNode4 (L ++ L₂) j I ↔ IsNode4 L j I := by
  constructor
  · intro h
    induction h with
    | seed hi0 hq0 hgj hsz hv =>
      rw [List.getElem?_append_left (by omega)] at hq0
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.seed hi0 hq0 hgj hsz hv
    | capStart hI hij hi hgj hch ho ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.capStart (ih (by omega)) hij hi hgj hch ho
    | capStep hI hij hc hi hgj hch ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.capStep (ih (by omega)) hij hc hi hgj hch
    | capFin hI hij hi hgj hch ih =>
      rename_i i' j' b' x' h0' ht' wd' k' acc' qi' ch' ai' a'
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      have htk : (L ++ L₂).take j' = L.take j' := List.take_append_of_le_length (Nat.le_of_lt hj)
      rw [htk]
      exact IsNode4.capFin (ih (by omega)) hij hi hgj hch
    | child hI hij hi hgj hsz ho hr ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.child (ih (by omega)) hij hi hgj hsz ho hr
  · intro h
    induction h with
    | seed hi0 hq0 hgj hsz hv =>
      exact IsNode4.seed hi0 (by rw [List.getElem?_append_left (by omega)]; exact hq0)
        (by rw [List.getElem?_append_left hj]; exact hgj) hsz hv
    | capStart hI hij hi hgj hch ho ih =>
      exact IsNode4.capStart (ih (by omega)) hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hch ho
    | capStep hI hij hc hi hgj hch ih =>
      exact IsNode4.capStep (ih (by omega)) hij hc (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hch
    | capFin hI hij hi hgj hch ih =>
      rename_i i' j' b' x' h0' ht' wd' k' acc' qi' ch' ai' a'
      have htk : (L ++ L₂).take j' = L.take j' := List.take_append_of_le_length (Nat.le_of_lt hj)
      rw [← htk]
      exact IsNode4.capFin (ih (by omega)) hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hch
    | child hI hij hi hgj hsz ho hr ih =>
      exact IsNode4.child (ih (by omega)) hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hsz ho hr

/-- Every `.prog` node is reachable, and every `.cap` node's underlying `.commit` history is reachable! -/
theorem isNode4_inv {L : Log} {j : ℕ} {I : NI4} (h : IsNode4 L j I) :
    match I with
    | .prog b x s => (progInner4 inner4Phases b x).Reachable s.h ∧ (progInner4 inner4Phases b x).after s.h = some s.p
    | .cap b x h₀ ht wd k _ _ => (progInner4 inner4Phases b x).Reachable h₀ ∧
        (progInner4 inner4Phases b x).after h₀ = some (.commit ht wd k) := by
  induction h with
  | seed => exact ⟨VerifierProgram.Reachable.nil, Lvm.FS.Scheme.after_nil _⟩
  | capStart _ _ _ _ _ ho ih => exact opens4_inv ih ho.1
  | capStep _ _ _ _ _ _ ih => exact ih
  | @capFin i' j' b' x' h0' ht' wd' k' acc' qi' ch' ai' a' _ _ _ _ _ ih =>
    have hws : WellShaped wd' (word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')) := by
      have h := wellShaped_word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')
      rwa [Nat.mul_div_cancel_left wd' (by decide)] at h
    have ha' := Lvm.FS.Scheme.after_snoc ih.2 (Ev.commit ht' wd' (word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')))
    simp only [VerifierProgram.after] at ha'
    exact ⟨VerifierProgram.Reachable.commit (word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')) ih.1 ih.2 hws, ha'⟩
  | @child i' j' b' x' s0' h0' h1' p0' k' qi' msg' ai' a' _ _ _ _ _ ho hr ih =>
    have hinv0 := opens4_inv ih ho.1
    obtain ⟨hinv1, _⟩ := reads4_inv hinv0 hr
    have ha' := Lvm.FS.Scheme.after_snoc hinv1.2 (Ev.sample (chalOf a'))
    simp only [VerifierProgram.after] at ha'
    exact ⟨VerifierProgram.Reachable.sample _ hinv1.1 hinv1.2, ha'⟩

/-- Every `.cap` node's accumulated `512 * c` bytes have all `16 * c` cap roots tracked in `InWins4` of
earlier log queries at indices `≤ j`! -/
theorem isNode4_cap_inWins4 {L : Log} {j b ht wd c : ℕ} {x : Hdr4} {h₀ : List Ev} {k : VerifierProgram Bool}
    {accBytes : ByteArray} (h : IsNode4 L j (.cap b x h₀ ht wd k c accBytes)) :
    accBytes.size = 512 * c ∧
    ∀ m < 16 * c, ∃ i ≤ j, ∃ _ : i < L.length, InWins4 (win accBytes (32 * m)) L[i].1 := by
  generalize hI : NI4.cap b x h₀ ht wd k c accBytes = I at h
  induction h generalizing c accBytes with
  | seed | capFin | child => cases hI
  | @capStart i' j' b' x' s0' h0' ht' wd' k' qi' ch' ai' a' _ _ _ hj hch _ =>
    cases hI
    have hsz : ch'.size = 512 := hch
    have hjlt : j' < L.length := by
      cases lt_or_ge j' L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
    refine ⟨by omega, fun m hm => ⟨j', le_rfl, hjlt, ?_⟩⟩
    have hq : L[j'].1 = Lvm.digestBytes ai' ++ ch' := by
      rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj; exact congrArg Prod.fst hj
    rw [hq]
    have hdb : (Lvm.digestBytes ai').size = 32 := ai'.size_toArray
    have hqsz : (Lvm.digestBytes ai' ++ ch').size = 544 := by
      rw [ByteArray.size_append, hdb, hsz]
    refine ⟨by rw [hqsz]; decide, 32 * (m + 1), by rw [hqsz]; exact refOffsets4Ary_covers_capChunk 544 m hm,
      by rw [hqsz]; omega, ?_⟩
    unfold win
    have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
    simp_rw [hqb]
    conv_rhs =>
      rw [Lvm.Replay.bl_append, List.drop_append,
        List.drop_of_length_le (by rw [bl_len, hdb]; omega), List.nil_append,
        bl_len, hdb, show 32 * (m + 1) - 32 = 32 * m by omega]
  | @capStep i' j' b' x' h0' ht' wd' k' c' prev qi' ch' ai' a' _ hij hc _ hj hch ih =>
    cases hI
    obtain ⟨hpsz, hpin⟩ := ih rfl
    have hcsz : ch'.size = 512 := hch
    have hjlt : j' < L.length := by
      cases lt_or_ge j' L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
    have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
    refine ⟨by rw [ByteArray.size_append, hpsz, hcsz]; omega, fun m hm => ?_⟩
    by_cases hmPrev : m < 16 * c'
    · obtain ⟨t, hti, htlt, htin⟩ := hpin m hmPrev
      refine ⟨t, by omega, htlt, ?_⟩
      have hwinEq : win (prev ++ ch') (32 * m) = win prev (32 * m) := by
        unfold win
        simp_rw [hqb]
        apply Vector.ext; intro k hk
        simp only [dg, Vector.getElem_ofFn]
        rw [Lvm.Replay.bl_append, List.drop_append_of_le_length (by rw [bl_len, hpsz]; omega),
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [bl_len, hpsz]; omega)]
      rwa [hwinEq]
    · have hm' : m - 16 * c' < 16 := by omega
      refine ⟨j', le_rfl, hjlt, ?_⟩
      have hq : L[j'].1 = Lvm.digestBytes ai' ++ ch' := by
        rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj; exact congrArg Prod.fst hj
      rw [hq]
      have hdb : (Lvm.digestBytes ai').size = 32 := ai'.size_toArray
      have hqsz : (Lvm.digestBytes ai' ++ ch').size = 544 := by
        rw [ByteArray.size_append, hdb, hcsz]
      refine ⟨by rw [hqsz]; decide, 32 * (m - 16 * c' + 1), by rw [hqsz]; exact refOffsets4Ary_covers_capChunk 544 _ hm',
        by rw [hqsz]; omega, ?_⟩
      have hwinL' : win (prev ++ ch') (32 * m) = win ch' (32 * (m - 16 * c')) := by
        unfold win
        simp_rw [hqb]
        rw [Lvm.Replay.bl_append, List.drop_append,
          List.drop_of_length_le (by rw [bl_len, hpsz]; omega), List.nil_append,
          bl_len, hpsz, show 32 * m - 512 * c' = 32 * (m - 16 * c') by omega]
      rw [hwinL']
      unfold win
      simp_rw [hqb]
      conv_rhs =>
        rw [Lvm.Replay.bl_append, List.drop_append,
          List.drop_of_length_le (by rw [bl_len, hdb]; omega), List.nil_append,
          bl_len, hdb, show 32 * (m - 16 * c' + 1) - 32 = 32 * (m - 16 * c') by omega]

/-! ### 5b. Interactive Potential `μI_inner4` & Martingale Step Law (`ε4_nn = 1895 * 2^-139`) -/

section Potential4

variable (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)

/-- Active invariant `D` of `specInner4 hSL hSP b x` from the empty history. -/
def D4 (b : ℕ) (x : Hdr4) : List Ev → Prop :=
  (specInner4 hSL hSP b x).D []

open Classical in
/-- Group charge of a node `I : NI4`: `0` on `.cap`, `[D4 hb] * escR D4 h p` on `.prog`. -/
noncomputable def gterm4 : NI4 → ℝ≥0
  | .cap .. => 0
  | .prog b x s => if D4 hSL hSP b x s.hb then escR (D4 hSL hSP b x) s.h s.p else 0

/-- A `.prog` node continues its open group iff `OpensTo4` reaches `.sample k`. -/
def Cont4 : NI4 → Prop
  | .cap .. => False
  | .prog _ _ s => ∃ h₀ k, OpensTo4 s h₀ (.sample k)

open Classical in
/-- Frontier contribution of node `j` with state `I`: `0` once its empty-message continuation is asked. -/
noncomputable def contrib4 (L : Log) (j : ℕ) (I : NI4) : ℝ≥0 :=
  if Cont4 I ∧ ∃ e, L[j]? = some e ∧ Lvm.digestBytes e.2 ∈ L.map Prod.fst then 0 else gterm4 hSL hSP I

open Classical in
/-- Charge of log entry `j`: its node's frontier contribution, or `0` if not a node. -/
noncomputable def term4 (L : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, IsNode4 L j I then contrib4 hSL hSP L j h.choose else 0

/-- Sum of frontier charges across the entire log `L`. -/
noncomputable def sumT4 (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, term4 hSL hSP L j

theorem contrib4_le_gterm4 (L : Log) (j : ℕ) (I : NI4) :
    contrib4 hSL hSP L j I ≤ gterm4 hSL hSP I := by
  unfold contrib4; split_ifs <;> simp

theorem term4_of_node {L : Log} {j : ℕ} {I : NI4} (hb : ¬ FullBad4 L) (h : IsNode4 L j I) :
    term4 hSL hSP L j = contrib4 hSL hSP L j I := by
  unfold term4
  rw [dite_eq_left ⟨I, h⟩, isNode4_unique hb (Exists.choose_spec ⟨I, h⟩) h]

theorem term4_of_not_node {L : Log} {j : ℕ} (h : ¬ ∃ I, IsNode4 L j I) :
    term4 hSL hSP L j = 0 := by
  unfold term4; rw [dite_eq_right h]

open Classical in
/-- Charge given up by old entry `j` when fresh query `q` is its empty-message continuation. -/
noncomputable def tdrop4 (L : Log) (q : ByteArray) (j : ℕ) : ℝ≥0 :=
  if ∃ I, IsNode4 L j I ∧ Cont4 I ∧ ∃ e, L[j]? = some e ∧ Lvm.digestBytes e.2 = q then term4 hSL hSP L j else 0

theorem tdrop4_le (L : Log) (q : ByteArray) (j : ℕ) : tdrop4 hSL hSP L q j ≤ term4 hSL hSP L j := by
  unfold tdrop4; split_ifs <;> simp

theorem term4_old {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ FullBad4 (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    term4 hSL hSP (L ++ [(q, a)]) j + tdrop4 hSL hSP L q j = term4 hSL hSP L j := by
  classical
  have hbL := not_fullBad4_of_append hb
  by_cases hn : ∃ I, IsNode4 L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (isNode4_append (L₂ := [(q, a)]) hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : Lvm.digestBytes e.2 ∈ (L ++ [(q, a)]).map Prod.fst ↔
        Lvm.digestBytes e.2 ∈ L.map Prod.fst ∨ Lvm.digestBytes e.2 = q := by simp
    rw [term4_of_node hSL hSP hb hI', term4_of_node hSL hSP hbL hI]
    unfold tdrop4 contrib4
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : Cont4 I
    · by_cases heq : Lvm.digestBytes e.2 = q
      · have hnm : Lvm.digestBytes e.2 ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', IsNode4 L j I' ∧ Cont4 I' ∧ Lvm.digestBytes e.2 = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, term4_of_node hSL hSP hbL hI]
        unfold contrib4
        simp only [he, Option.some.injEq, exists_eq_left']
        simp [hc, heq, hnm]
      · have hex : ¬ ∃ I', IsNode4 L j I' ∧ Cont4 I' ∧ Lvm.digestBytes e.2 = q := fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]
        simp [hc, heq]
    · have hex : ¬ ∃ I', IsNode4 L j I' ∧ Cont4 I' ∧ Lvm.digestBytes e.2 = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNode4_unique hbL hI'' hI] at hc'
        exact hc hc'
      rw [ite_eq_right hex]
      simp [hc]
  · have hn' : ¬ ∃ I, IsNode4 (L ++ [(q, a)]) j I := fun ⟨I, hI⟩ => hn ⟨I, (isNode4_append hj I).mp hI⟩
    rw [term4_of_not_node hSL hSP hn', term4_of_not_node hSL hSP hn]
    unfold tdrop4
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]
    simp

theorem sumT4_good {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ FullBad4 (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) :
    sumT4 hSL hSP (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdrop4 hSL hSP L q j =
      sumT4 hSL hSP L + term4 hSL hSP (L ++ [(q, a)]) L.length := by
  unfold sumT4
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => term4_old hSL hSP hb hq (Finset.mem_range.mp hj)

open Classical in
private theorem inv_group_le_ε4 {b : ℕ} {x : Hdr4} {hb : List Ev} {pb : VerifierProgram Bool}
    (hr : (progInner4 inner4Phases b x).Reachable hb) (hbd : Boundary hb)
    (ha : (progInner4 inner4Phases b x).after hb = some pb) :
    (if D4 hSL hSP b x hb then escR (D4 hSL hSP b x) hb pb else 0) ≤ ε4_nn := by
  split_ifs with hD
  · have h1 := (specInner4 hSL hSP b x).inv_group zero_le (fun _ hr' => progInner4_grindBits b x hr') hr hbd ha hD
    rw [← Lvm.FS.coe_escR] at h1
    exact ENNReal.coe_le_coe.mp (h1.trans_eq ε4_coe.symm)
  · exact zero_le

open Classical in
private theorem sum_child4 (b : ℕ) (x : Hdr4) (k : E → VerifierProgram Bool) (h₁ hb : List Ev) :
    ∑ a : Digest, gterm4 hSL hSP (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb⟩) =
      2 ^ 256 * (if D4 hSL hSP b x hb then escR (D4 hSL hSP b x) h₁ (.sample k) else 0) := by
  classical
  set F : E → ℝ≥0 := fun c => if D4 hSL hSP b x hb then escR (D4 hSL hSP b x) (h₁ ++ [Ev.sample c]) (k c) else 0
  have h1 : ∑ a : Digest, gterm4 hSL hSP (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb⟩) =
      ∑ a : Digest, F (chalOf a) := Finset.sum_congr rfl fun _ _ => rfl
  rw [h1, Lvm.FS.chalOf_sum F, Lvm.FS.escR_sample, Lvm.FS.Scheme.card_E_nnreal]
  have h256 : (2 : ℝ≥0) ^ 256 = 2 ^ 64 * 2 ^ 192 := by norm_num
  have hinv : (2 : ℝ≥0) ^ 192 * ((2 : ℝ≥0) ^ 192)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [h256]
  by_cases hD : D4 hSL hSP b x hb
  · simp only [F, hD, ↓reduceIte, mul_assoc]
    rw [← mul_assoc ((2 : ℝ≥0) ^ 192), hinv, one_mul]
  · simp [F, hD]

open Classical in
/-- **Per-query expected drift of `sumT4` on collision-free logs**: `≤ (sumT4 L + ε4_nn) * 2^256`! -/
theorem sumT4_step (L : Log) (q : ByteArray) (hbL : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hSL hSP (L ++ [(q, a)])) ≤
      (sumT4 hSL hSP L + ε4_nn) * 2 ^ 256 := by
  classical
  set D := ∑ j ∈ Finset.range L.length, tdrop4 hSL hSP L q j
  have hD : D ≤ sumT4 hSL hSP L := Finset.sum_le_sum fun j _ => tdrop4_le hSL hSP L q j
  set X := sumT4 hSL hSP L - D
  have hXD : X + D = sumT4 hSL hSP L := tsub_add_cancel_of_le hD
  have hgood : ∀ a, ¬ FullBad4 (L ++ [(q, a)]) →
      sumT4 hSL hSP (L ++ [(q, a)]) = X + term4 hSL hSP (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumT4_good hSL hSP ha hq
    rw [← hXD, add_right_comm] at h1
    exact add_right_cancel h1
  suffices hsuff : ∀ newF : Digest → ℝ≥0,
      (∀ a, ¬ FullBad4 (L ++ [(q, a)]) → term4 hSL hSP (L ++ [(q, a)]) L.length ≤ newF a) →
      ∑ a : Digest, newF a ≤ 2 ^ 256 * (D + ε4_nn) →
      ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hSL hSP (L ++ [(q, a)])) ≤
        (sumT4 hSL hSP L + ε4_nn) * 2 ^ 256 by
    have hnewCase : ∀ a, ¬ FullBad4 (L ++ [(q, a)]) → ∀ I, IsNode4 (L ++ [(q, a)]) L.length I →
        (∃ i0 < L.length, ∃ a₀ hdr b x, L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) ∧
          q = Lvm.digestBytes a₀ ++ hdr ∧ q.size ≤ queryCap ∧ ValidSeedHdr4 hdr b x ∧
          I = .prog b x ⟨progInner4 inner4Phases b x, [], []⟩) ∨
        (∃ i < L.length, ∃ b x s₀ h₀ ht wd k qi ai chunk, IsNode4 L i (.prog b x s₀) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          OpensTo4 s₀ h₀ (.commit ht wd k) ∧ I = .cap b x h₀ ht wd k 1 chunk) ∨
        (∃ i < L.length, ∃ b x h₀ ht wd k c acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k c acc) ∧
          c < 3 ∧ L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          I = .cap b x h₀ ht wd k (c + 1) (acc ++ chunk)) ∨
        (∃ i < L.length, ∃ b x h₀ ht wd k acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k 3 acc) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          I = .prog b x ⟨k, h₀ ++ [Ev.commit ht wd (word4Of L (acc ++ chunk) ht (8 * wd))],
                            h₀ ++ [Ev.commit ht wd (word4Of L (acc ++ chunk) ht (8 * wd))]⟩) ∨
        (∃ i < L.length, ∃ b x s₀ h₀ h₁ p₀ k qi msg ai, IsNode4 L i (.prog b x s₀) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ msg ∧ q.size ≤ queryCap ∧
          OpensTo4 s₀ h₀ p₀ ∧ Reads4 b p₀ h₀ (Lvm.Replay.bl msg) (.sample k) h₁ ∧
          I = .prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], if msg.size = 0 then s₀.hb else h₁⟩) := by
      intro a ha I hN
      cases hN with
      | seed hi0 hq0 hj hsz hv =>
        rw [List.getElem?_append_left hi0] at hq0
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inl ⟨_, hi0, _, _, _, _, hq0, hq_eq, hq_eq.symm ▸ hsz, hv, rfl⟩
      | capStart hI hij hi hj hch ho =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inr (Or.inl ⟨_, hij, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hi, hq_eq, hch, ho, rfl⟩)
      | capStep hI hij hc hi hj hch =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨_, hij, _, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hc, hi, hq_eq, hch, rfl⟩))
      | capFin hI hij hi hj hch =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        have htk : (L ++ [(q, a)]).take L.length = L := List.take_left
        rw [htk]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hij, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hi, hq_eq, hch, rfl⟩)))
      | child hI hij hi hj hsz ho hr =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hij, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hi, hq_eq, hq_eq.symm ▸ hsz, ho, hr, rfl⟩)))
    by_cases hseed : ∃ i0 < L.length, ∃ a₀ hdr b x, L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) ∧
        q = Lvm.digestBytes a₀ ++ hdr ∧ q.size ≤ queryCap ∧ ValidSeedHdr4 hdr b x
    · obtain ⟨i0, hi0, a₀, hdr, b, x, hq0, hqEq, hqSz, hv⟩ := hseed
      refine hsuff (fun _ => gterm4 hSL hSP (.prog b x ⟨progInner4 inner4Phases b x, [], []⟩)) (fun a ha => ?_) ?_
      · have hN : IsNode4 (L ++ [(q, a)]) L.length (.prog b x ⟨progInner4 inner4Phases b x, [], []⟩) :=
          IsNode4.seed hi0 (by rw [List.getElem?_append_left hi0]; exact hq0)
            (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) (hqEq ▸ hqSz) hv
        rw [term4_of_node hSL hSP ha hN]
        exact contrib4_le_gterm4 hSL hSP _ _ _
      · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (inv_group_le_ε4 hSL hSP VerifierProgram.Reachable.nil trivial (Lvm.FS.Scheme.after_nil _)).trans le_add_self
    · by_cases hcap0 : ∃ i < L.length, ∃ b x s₀ h₀ ht wd k qi ai chunk, IsNode4 L i (.prog b x s₀) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          OpensTo4 s₀ h₀ (.commit ht wd k)
      · obtain ⟨i, hij, b, x, s₀, h₀, ht, wd, k, qi, ai, chunk, hI, hi, hqEq, hch, ho⟩ := hcap0
        refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
        have hN : IsNode4 (L ++ [(q, a)]) L.length (.cap b x h₀ ht wd k 1 chunk) :=
          IsNode4.capStart ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij
            (by rw [List.getElem?_append_left hij]; exact hi)
            (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) hch ho
        rw [term4_of_node hSL hSP ha hN]
        exact (contrib4_le_gterm4 hSL hSP _ _ _).trans le_rfl
      · by_cases hcapS : ∃ i < L.length, ∃ b x h₀ ht wd k c acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k c acc) ∧
            c < 3 ∧ L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4
        · obtain ⟨i, hij, b, x, h₀, ht, wd, k, c, acc, qi, ai, chunk, hI, hc, hi, hqEq, hch⟩ := hcapS
          refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
          have hN : IsNode4 (L ++ [(q, a)]) L.length (.cap b x h₀ ht wd k (c + 1) (acc ++ chunk)) :=
            IsNode4.capStep ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij hc
              (by rw [List.getElem?_append_left hij]; exact hi)
              (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) hch
          rw [term4_of_node hSL hSP ha hN]
          exact (contrib4_le_gterm4 hSL hSP _ _ _).trans le_rfl
        · by_cases hcapF : ∃ i < L.length, ∃ b x h₀ ht wd k acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k 3 acc) ∧
              L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4
          · obtain ⟨i, hij, b, x, h₀, ht, wd, k, acc, qi, ai, chunk, hI, hi, hqEq, hch⟩ := hcapF
            set w := word4Of L (acc ++ chunk) ht (8 * wd)
            set sNew : PS4 := ⟨k, h₀ ++ [Ev.commit ht wd w], h₀ ++ [Ev.commit ht wd w]⟩
            refine hsuff (fun _ => gterm4 hSL hSP (.prog b x sNew)) (fun a ha => ?_) ?_
            · have htk : (L ++ [(q, a)]).take L.length = L := List.take_left
              have hN : IsNode4 (L ++ [(q, a)]) L.length (.prog b x sNew) := by
                have h0 := IsNode4.capFin ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij
                  (by rw [List.getElem?_append_left hij]; exact hi)
                  (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) hch
                rwa [htk] at h0
              rw [term4_of_node hSL hSP ha hN]
              exact contrib4_le_gterm4 hSL hSP _ _ _
            · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hinvCap := isNode4_inv hI
              have hws : WellShaped wd w := by
                have h := wellShaped_word4Of L (acc ++ chunk) ht (8 * wd)
                rwa [Nat.mul_div_cancel_left wd (by decide)] at h
              have ha' := Lvm.FS.Scheme.after_snoc hinvCap.2 (Ev.commit ht wd w)
              simp only [VerifierProgram.after] at ha'
              exact (inv_group_le_ε4 hSL hSP (VerifierProgram.Reachable.commit _ hinvCap.1 hinvCap.2 hws)
                (Lvm.FS.Scheme.boundary_snoc_commit _ _ _ _) ha').trans le_add_self
          · by_cases hchild : ∃ i < L.length, ∃ b x s₀ h₀ h₁ p₀ k qi msg ai, IsNode4 L i (.prog b x s₀) ∧
                L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ msg ∧ q.size ≤ queryCap ∧
                OpensTo4 s₀ h₀ p₀ ∧ Reads4 b p₀ h₀ (Lvm.Replay.bl msg) (.sample k) h₁
            · obtain ⟨i, hij, b, x, s₀, h₀, h₁, p₀, k, qi, msg, ai, hI, hi, hqEq, hqSz, ho, hr⟩ := hchild
              set hb' := if msg.size = 0 then s₀.hb else h₁
              refine hsuff (fun a => gterm4 hSL hSP (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb'⟩))
                (fun a ha => ?_) ?_
              · have hN : IsNode4 (L ++ [(q, a)]) L.length
                    (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb'⟩) :=
                  IsNode4.child ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij
                    (by rw [List.getElem?_append_left hij]; exact hi)
                    (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) (hqEq ▸ hqSz) ho hr
                rw [term4_of_node hSL hSP ha hN]
                exact contrib4_le_gterm4 hSL hSP _ _ _
              · rw [sum_child4]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                by_cases hmsg : msg.size = 0
                · have hbl0 : Lvm.Replay.bl msg = [] := by
                    cases hbl : Lvm.Replay.bl msg with
                    | nil => rfl
                    | cons _ _ =>
                      have : (Lvm.Replay.bl msg).length = msg.size := bl_len msg
                      rw [hbl] at this; simp at this; omega
                  rw [hbl0] at hr
                  cases hr with
                  | nil =>
                    have hqD : Lvm.digestBytes ai = q := by
                      rw [hqEq]
                      have hm0 : msg = ByteArray.empty := by
                        rw [ByteArray.size] at hmsg
                        apply ByteArray.ext; apply Array.ext (by simp [hmsg])
                        intro t ht; omega
                      rw [hm0]; exact ByteArray.append_empty.symm
                    have hcont : Cont4 (.prog b x s₀) := ⟨h₀, k, ho⟩
                    have hdrop_i : tdrop4 hSL hSP L q i = gterm4 hSL hSP (.prog b x s₀) := by
                      unfold tdrop4
                      rw [ite_eq_left ⟨.prog b x s₀, hI, hcont, (qi, ai), hi, hqD⟩, term4_of_node hSL hSP hbL hI]
                      unfold contrib4
                      have hnm : ¬ (Cont4 (.prog b x s₀) ∧ ∃ e, L[i]? = some e ∧ Lvm.digestBytes e.2 ∈ L.map Prod.fst) := by
                        rintro ⟨_, e, he, hmem⟩
                        rw [hi, Option.some.injEq] at he; subst he; rw [hqD] at hmem; exact hq hmem
                      rw [ite_eq_right hnm]
                    have hleD : gterm4 hSL hSP (.prog b x s₀) ≤ D := by
                      rw [← hdrop_i]
                      exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hij)
                    have hescEq : (if D4 hSL hSP b x hb' then escR (D4 hSL hSP b x) h₀ (.sample k) else 0) =
                        gterm4 hSL hSP (.prog b x s₀) := by
                      simp only [hb', hmsg, ↓reduceIte, gterm4, opens4_escR (D4 hSL hSP b x) ho.1]
                    rw [hescEq]
                    exact hleD.trans le_self_add
                  | step hle _ => have := rdWidths4_pos b (nReads4 h₀); simp only [List.length_nil] at hle; omega
                · have hblNe : Lvm.Replay.bl msg ≠ [] := by
                    intro h0; have := bl_len msg; rw [h0] at this; simp at this; omega
                  have hinv0 := opens4_inv (isNode4_inv hI) ho.1
                  obtain ⟨hinv1, hbd1⟩ := reads4_inv hinv0 hr
                  have hhbEq : hb' = h₁ := ite_eq_right hmsg
                  rw [hhbEq]
                  exact (inv_group_le_ε4 hSL hSP hinv1.1 (hbd1 hblNe).1 hinv1.2).trans le_add_self
            · refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
              rw [term4_of_not_node hSL hSP]
              rintro ⟨I, hN⟩
              rcases hnewCase a ha I hN with
                ⟨i0, hi0, a₀, hdr, b, x, hq0, hqEq, hqSz, hv, -⟩ |
                ⟨i, hij, b, x, s₀, h₀, ht, wd, k, qi, ai, chunk, hI, hi, hqEq, hch, ho, -⟩ |
                ⟨i, hij, b, x, h₀, ht, wd, k, c, acc, qi, ai, chunk, hI, hc, hi, hqEq, hch, -⟩ |
                ⟨i, hij, b, x, h₀, ht, wd, k, acc, qi, ai, chunk, hI, hi, hqEq, hch, -⟩ |
                ⟨i, hij, b, x, s₀, h₀, h₁, p₀, k, qi, msg, ai, hI, hi, hqEq, hqSz, ho, hr, -⟩
              · exact hseed ⟨i0, hi0, a₀, hdr, b, x, hq0, hqEq, hqSz, hv⟩
              · exact hcap0 ⟨i, hij, b, x, s₀, h₀, ht, wd, k, qi, ai, chunk, hI, hi, hqEq, hch, ho⟩
              · exact hcapS ⟨i, hij, b, x, h₀, ht, wd, k, c, acc, qi, ai, chunk, hI, hc, hi, hqEq, hch⟩
              · exact hcapF ⟨i, hij, b, x, h₀, ht, wd, k, acc, qi, ai, chunk, hI, hi, hqEq, hch⟩
              · exact hchild ⟨i, hij, b, x, s₀, h₀, h₁, p₀, k, qi, msg, ai, hI, hi, hqEq, hqSz, ho, hr⟩
  intro newF hle hsum
  calc ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hSL hSP (L ++ [(q, a)]))
      ≤ ∑ a : Digest, (X + newF a) := Finset.sum_le_sum fun a _ => by
          split_ifs with hba
          · exact zero_le
          · rw [hgood a hba]; exact add_le_add le_rfl (hle a hba)
    _ = 2 ^ 256 * X + ∑ a : Digest, newF a := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, fintype_card_digest,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ 256 * X + 2 ^ 256 * (D + ε4_nn) := add_le_add le_rfl hsum
    _ = (X + D + ε4_nn) * 2 ^ 256 := by ring
    _ = (sumT4 hSL hSP L + ε4_nn) * 2 ^ 256 := by rw [hXD]

/-- **Key extraction invariant on sub-1 logs**: if `¬ FullBad4 L` and `sumT4 L < 1`, then EVERY
`.prog` node `I` in the 4-ary FS forest has `D4 b x s.hb` TRUE, and every `.cap` node has `D4 b x h₀` TRUE! -/
theorem isNode4_D_of_lt_one {L : Log} (hb : ¬ FullBad4 L) (hμ : sumT4 hSL hSP L < 1) :
    ∀ {j : ℕ} {I : NI4}, IsNode4 L j I →
      match I with
      | .prog b x s => D4 hSL hSP b x s.hb
      | .cap b x h₀ _ _ _ _ _ => D4 hSL hSP b x h₀ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro I hN
    have hterm_lt : ∀ i < L.length, term4 hSL hSP L i < 1 := fun i hi =>
      lt_of_le_of_lt (Finset.single_le_sum (f := term4 hSL hSP L) (fun _ _ => zero_le) (Finset.mem_range.mpr hi)) hμ
    have hlt_len : ∀ {k : ℕ} {I' : NI4}, IsNode4 L k I' → k < L.length := fun {k _} hI' => by
      obtain ⟨_, _, hk, _⟩ := isNode4_query_ge32 hI'
      cases lt_or_ge k L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hk
    cases hN with
    | seed => exact (specInner4 hSL hSP _ _).start_D [] rfl
    | @capStart i' _ b' x' s0' h0' ht' wd' k' _ _ _ _ hI hij _ _ _ ho =>
      have hDb : D4 hSL hSP b' x' s0'.hb := ih i' hij hI
      have hnc : ¬ Cont4 (.prog b' x' s0') := by
        rintro ⟨_, _, ho'⟩; obtain ⟨_, hp⟩ := opensTo4_det ho ho'; cases hp
      have hti : term4 hSL hSP L i' = escR (D4 hSL hSP b' x') h0' (.commit ht' wd' k') := by
        rw [term4_of_node hSL hSP hb hI]
        unfold contrib4; rw [ite_eq_right (fun h => hnc h.1)]
        simp [gterm4, hDb, opens4_escR (D4 hSL hSP b' x') ho.1]
      have hlt := hterm_lt i' (hlt_len hI)
      rw [hti] at hlt
      by_contra hnD
      simp [escR, hnD] at hlt
    | capStep hI hij _ _ _ _ => exact ih _ hij hI
    | @capFin i' _ b' x' h0' ht' wd' k' acc' _ ch' _ _ hI hij _ _ _ =>
      have hD0 : D4 hSL hSP b' x' h0' := ih i' hij hI
      have hinv := isNode4_inv hI
      have hws : WellShaped wd' (word4Of (L.take j) (acc' ++ ch') ht' (8 * wd')) := by
        have h := wellShaped_word4Of (L.take j) (acc' ++ ch') ht' (8 * wd')
        rwa [Nat.mul_div_cancel_left wd' (by decide)] at h
      exact (specInner4 hSL hSP b' x').commit (h₀ := []) _ (VerifierProgram.reach_nil_iff.2 hinv.1) hinv.2 hws hD0
    | @child i' _ b' x' s0' h0' h1' p0' k' _ msg' _ _ hI hij _ _ _ ho hr =>
      have hDb : D4 hSL hSP b' x' s0'.hb := ih i' hij hI
      by_cases hmsg : msg'.size = 0
      · simp [hmsg, hDb]
      · simp only [hmsg, ↓reduceIte]
        have hblNe : Lvm.Replay.bl msg' ≠ [] := by
          intro h0; have := bl_len msg'; rw [h0] at this; simp at this; omega
        have hinv0 := opens4_inv (isNode4_inv hI) ho.1
        obtain ⟨_, hread⟩ := reads4_inv hinv0 hr
        obtain ⟨kr, rfl⟩ := (hread hblNe).2
        have hnc : ¬ Cont4 (.prog b' x' s0') := by
          rintro ⟨_, _, ho'⟩; obtain ⟨_, hp⟩ := opensTo4_det ho ho'; cases hp
        have hti : term4 hSL hSP L i' = escR (D4 hSL hSP b' x') h0' (.read kr) := by
          rw [term4_of_node hSL hSP hb hI]
          unfold contrib4; rw [ite_eq_right (fun h => hnc h.1)]
          simp [gterm4, hDb, opens4_escR (D4 hSL hSP b' x') ho.1]
        have hlt := hterm_lt i' (hlt_len hI)
        rw [hti] at hlt
        have hD0 : D4 hSL hSP b' x' h0' := by
          by_contra hnD; simp [escR, hnD] at hlt
        exact reads4_preserves_D (specInner4 hSL hSP b' x') hinv0 hr hD0

/-- If a `.prog` node `j` on a sub-1 collision-free log reaches `.ret true` via `OpensTo4`,
then BOTH **`ExtInner4 b x h`** AND **`RGInner4 b h`** hold! -/
theorem extInner4Rich_of_node_ret {L : Log} (hb : ¬ FullBad4 L) (hμ : sumT4 hSL hSP L < 1)
    {j b : ℕ} {x : Hdr4} {s : PS4} {h : List Ev}
    (hN : IsNode4 L j (.prog b x s)) (ho : OpensTo4 s h (.ret true)) :
    ExtInner4 b x h ∧ RGInner4 b h := by
  have hDb : D4 hSL hSP b x s.hb := isNode4_D_of_lt_one hSL hSP hb hμ hN
  have hnc : ¬ Cont4 (.prog b x s) := by
    rintro ⟨_, _, ho'⟩; obtain ⟨_, hp⟩ := opensTo4_det ho ho'; cases hp
  obtain ⟨_, _, hj, _⟩ := isNode4_query_ge32 hN
  have hjlt : j < L.length := by
    cases lt_or_ge j L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
  have hti : term4 hSL hSP L j = escR (D4 hSL hSP b x) h (.ret true) := by
    rw [term4_of_node hSL hSP hb hN]
    unfold contrib4; rw [ite_eq_right (fun h => hnc h.1)]
    simp [gterm4, hDb, opens4_escR (D4 hSL hSP b x) ho.1]
  have hlt : term4 hSL hSP L j < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := term4 hSL hSP L) (fun _ _ => zero_le) (Finset.mem_range.mpr hjlt)) hμ
  rw [hti] at hlt
  have hD : D4 hSL hSP b x h := by by_contra hnD; simp [escR, hnD] at hlt
  have hinv := opens4_inv (isNode4_inv hN) ho.1
  exact (specInner4 hSL hSP b x).post (h₀ := []) (VerifierProgram.reach_nil_iff.2 hinv.1) hinv.2 hD rfl

/-- If a `.prog` node `j` on a sub-1 collision-free log reaches `.ret true` via `OpensTo4`,
then **`ExtInner4 b x h`** holds! -/
theorem extInner4_of_node_ret {L : Log} (hb : ¬ FullBad4 L) (hμ : sumT4 hSL hSP L < 1)
    {j b : ℕ} {x : Hdr4} {s : PS4} {h : List Ev}
    (hN : IsNode4 L j (.prog b x s)) (ho : OpensTo4 s h (.ret true)) :
    ExtInner4 b x h :=
  (extInner4Rich_of_node_ret hSL hSP hb hμ hN ho).1

end Potential4

open Classical in
/-- **Concrete 4-ary `lv = 6` interactive potential `μI_inner4 : Log → ℝ≥0`**
(drift `ε4_nn = 1895 * 2^-139`, simultaneously valid for `logCap = 2^96` and `logCap = 2^120`!). -/
noncomputable def μI_inner4 (L : Log) : ℝ≥0 :=
  if FullBad4 L then 0
  else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 L else 0

theorem μI_inner4_empty : μI_inner4 [] = 0 := by
  unfold μI_inner4
  split_ifs <;> simp [sumT4]

theorem μI_inner4_step (L : Log) (q : ByteArray) (_hl : L.length < logCap) (hb : ¬ FullBad4 L)
    (_hμ : μI_inner4 L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μI_inner4 (L ++ [(q, a)]) ≤ (μI_inner4 L + ε4_nn) * 2 ^ 256 := by
  classical
  unfold μI_inner4
  rw [ite_eq_right hb]
  by_cases hS : StaticOkLeaf4 ∧ StaticOkPure4
  · rw [dif_pos hS]
    have hEq : ∀ a : Digest,
        (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
         else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0) =
        (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hS.1 hS.2 (L ++ [(q, a)])) := fun a => by
      split_ifs <;> simp [hS]
    simp_rw [hEq]
    exact sumT4_step hS.1 hS.2 L q hb hq
  · rw [dif_neg hS]
    have h0 : ∀ a : Digest,
        (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
         else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0) = 0 := fun a => by
      split_ifs <;> simp [hS]
    simp_rw [h0]
    simp

/-! ### 5c. `walk4` Simulation into `IsNode4` (`μI_inner4_final`) -/

open Lvm6.V (Val replay replayP tt keepPs addPs)

private theorem digestBytes_size (d : Digest) : (Lvm.digestBytes d).size = 32 := d.size_toArray

private theorem win_digestBytes_append (d : Digest) (rest : ByteArray) :
    win (Lvm.digestBytes d ++ rest) 0 = d := by
  have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
  unfold win; simp only [hqb, Lvm.Replay.bl_append, List.drop_zero]
  apply Vector.ext; intro t ht
  have hdl : (Lvm.Replay.bl (Lvm.digestBytes d)).length = 32 := by rw [bl_len, digestBytes_size]
  simp only [dg, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : t < (Lvm.Replay.bl (Lvm.digestBytes d)).length)]
  simp [Lvm.Replay.bl, Lvm.digestBytes, Vector.getElem?_eq_getElem ht]

private theorem find_index_of_find?_some {α : Type} {l : List α} {p : α → Bool} {e : α}
    (h : l.find? p = some e) : ∃ i < l.length, l[i]? = some e ∧ p e = true := by
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h)
  exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hei], List.find?_some h⟩

private theorem idx_lt_of_inWins4 {L : Log} (hb : ¬ FullBad4 L) {i j : ℕ} {qi qj : ByteArray} {ai aj : Digest}
    (hi : L[i]? = some (qi, ai)) (hj : L[j]? = some (qj, aj)) (hin : InWins4 ai qj) : i < j := by
  have hilt : i < L.length := by cases lt_or_ge i L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hi
  have hjlt : j < L.length := by cases lt_or_ge j L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
  rw [List.getElem?_eq_getElem hilt, Option.some.injEq] at hi
  rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj
  by_contra hge
  have hji : j ≤ i := Nat.le_of_not_lt hge
  exact hb (Or.inr (Or.inr ⟨j, i, hji, hilt, by rw [hi, hj]; exact hin⟩))

private theorem reads4_of_list {b : ℕ} : ∀ (rds : List (ℕ × Bytes)) (p : VerifierProgram Bool) (h : List Ev)
    (tr : List Val),
    (∀ pr ∈ rds, pr.2.length = pr.1) →
    (∀ k < rds.length, (rdWidths4 b).getD (nReads4 h + k) 16 = (rds.map Prod.fst).getD k 0) →
    replayP p (rds.map (fun pr => Val.e (eOfBytes pr.2)) ++ tr) = some (true, []) →
    ∃ p' h', Reads4 b p h (rds.flatMap Prod.snd) p' h' ∧
      h' = h ++ rds.map (fun pr => Ev.read (eOfBytes pr.2)) ∧
      replayP p' tr = some (true, [])
  | [], p, h, tr, _, _, hrep => ⟨p, h, Reads4.nil, by simp, hrep⟩
  | (w, bs) :: rest, p, h, tr, hlen, hwd, hrep => by
    have hbs : bs.length = w := hlen (w, bs) List.mem_cons_self
    have hw0 : (rdWidths4 b).getD (nReads4 h) 16 = w := by
      have := hwd 0 (by simp); simpa using this
    cases p with
    | read k =>
      simp only [List.map_cons, List.cons_append, Lvm6.V.replayP] at hrep
      have hwd' : ∀ j < rest.length,
          (rdWidths4 b).getD (nReads4 (h ++ [Ev.read (eOfBytes bs)]) + j) 16 = (rest.map Prod.fst).getD j 0 := by
        intro j hj
        have h1 := hwd (j + 1) (by simp; omega)
        rw [nReads4_append, show nReads4 [Ev.read (eOfBytes bs)] = 1 from rfl,
          show nReads4 h + 1 + j = nReads4 h + (j + 1) by omega]
        simpa using h1
      obtain ⟨p', h', hr', hh', hrep'⟩ := reads4_of_list rest (k (eOfBytes bs)) (h ++ [Ev.read (eOfBytes bs)]) tr
        (fun pr hp => hlen pr (List.mem_cons_of_mem _ hp)) hwd' hrep
      refine ⟨p', h', ?_, by simpa [List.append_assoc] using hh', hrep'⟩
      have htake : (bs ++ rest.flatMap Prod.snd).take ((rdWidths4 b).getD (nReads4 h) 16) = bs := by
        rw [hw0, List.take_left' hbs]
      have hdrop : (bs ++ rest.flatMap Prod.snd).drop ((rdWidths4 b).getD (nReads4 h) 16) = rest.flatMap Prod.snd := by
        rw [hw0, List.drop_left' hbs]
      have hle : (rdWidths4 b).getD (nReads4 h) 16 ≤ (bs ++ rest.flatMap Prod.snd).length := by
        rw [hw0, List.length_append, hbs]; omega
      exact Reads4.step hle (by simp only [List.flatMap_cons]; rwa [htake, hdrop])
    | ret _ | fail | sample _ | grind _ _ | commit _ _ _ | query _ _ _ =>
      simp [Lvm6.V.replayP] at hrep

private theorem replayP_no_query_of_non_rows {p : VerifierProgram Bool} {v : Val} {tr : List Val}
    (hrep : replayP p (v :: tr) = some (true, [])) (hnr : ∀ i ps rows, v ≠ Val.rows i ps rows) :
    ∀ i ps k, p ≠ .query i ps k := by
  intro i ps k heq; subst heq
  cases v with
  | rows i' ps' rows' => exact hnr i' ps' rows' rfl
  | e _ | c _ | cap _ _ => simp [Lvm6.V.replayP] at hrep

private theorem bl_extract_eq (π : ByteArray) (o w : ℕ) (h : o + w ≤ π.size) :
    Lvm.Replay.bl (π.extract o (o + w)) = ((Lvm.Replay.bl π).drop o).take w := by
  apply List.ext_getElem
  · simp [bl_len, ByteArray.size_extract]; omega
  · intro i h1 h2
    simp only [Lvm.Replay.bl, ByteArray.data_extract, Array.toList_extract,
      List.getElem_take, List.getElem_drop]

private theorem win_extract_2048 (π : ByteArray) (co idx : ℕ) (hco : co + 2048 ≤ π.size) (hidx : idx < 64) :
    win (π.extract co (co + 2048)) (32 * idx) = Lvm.digestAt π (co + 32 * idx) := by
  apply Vector.ext; intro k hk
  unfold win Lvm.digestAt
  have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
  simp only [dg, hqb, Vector.getElem_ofFn, bl_extract_eq π co 2048 hco,
    List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  have h1 : 32 * idx + k < 2048 := by omega
  have h2 : co + 32 * idx + k < π.size := by omega
  have h2' : co + (32 * idx + k) < (Lvm.Replay.bl π).length := by rw [bl_len]; omega
  simp only [↓reduceIte, h1, List.getElem?_eq_getElem h2', Option.getD_some]
  have h3 : co + (32 * idx + k) = co + 32 * idx + k := by omega
  show π.data[co + (32 * idx + k)] = π.get! (co + 32 * idx + k)
  have h4 : π.data[co + (32 * idx + k)] = π.data[co + 32 * idx + k] := by congr 1
  rw [h4]
  symm; exact getElem!_pos π.data (co + 32 * idx + k) h2

/-- Elementwise correspondence between a `VerifierProgram` event `Ev` and a `walk4` accumulator entry `NV4`. -/
def EvMatchesNV4 (π : ByteArray) : Ev → NV4 → Prop
  | .read e, .rd o w => e = eOfBytes (((Lvm.Replay.bl π).drop o).take w)
  | .sample c, .draw a => c = Lvm.FS.chalOf a
  | .commit ht wd _, .cap4 _ _ ht' lb => ht = ht' ∧ wd = lb / 8
  | .query rows, .rows4 _ _ lb os =>
      rows = os.map fun o => padRowOf kOfBytes (lb / 8) (lb / 8) (((Lvm.Replay.bl π).drop o).take lb)
  | _, _ => False

private theorem forall₂_snoc4 {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hab : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons h1 ih

-- Helper: simulate one `rdStep4`, `drawStep4`, `absorbCapChunks4`, `openN4W`, `stepItem4`, `walk4`!
-- To keep proofs modular and fast-elaborating, we pass `remWidths` explicitly instead of `remSched`!
private structure WalkSim4WData (L : Log) (π : ByteArray) (b : ℕ) (x : Hdr4) (ns : NS4)
    (remW : List ℕ) (trRem : List Val) : Type where
  j        : ℕ
  s        : PS4
  h_cur    : List Ev
  p_cur    : VerifierProgram Bool
  rds      : List (ℕ × Bytes)
  capBytes : List (ℕ × ByteArray)
  hNode    : IsNode4 L j (.prog b x s)
  hj       : ∃ q, L[j]? = some (q, ns.st)
  hOpens   : Opens4 (s.p, s.h) (p_cur, h_cur)
  hRds     : Lvm.Replay.bl ns.buf = rds.flatMap Prod.snd
  hRdsLen  : ∀ p ∈ rds, p.2.length = p.1
  hWidths  : (rdWidths4 b).drop (nReads4 h_cur) = rds.map Prod.fst ++ remW
  hCapsLen : ns.caps.length = capBytes.length
  hCommits : (commits h_cur).length = ns.caps.length
  hCapEq   : ∀ idx < ns.caps.length,
    ∃ co ht lv lb cb,
      ns.caps[idx]? = some (co, ht, lv, lb) ∧
      capBytes[idx]? = some (ht, cb) ∧
      co + 2048 ≤ π.size ∧
      cb = π.extract co (co + 2048) ∧
      lv = capLog4 ∧
      (ht = 22 ∨ ht = 20) ∧
      (commits h_cur)[idx]? = some (ht, lb / 8, word4Of L cb ht lb)
  hEvAcc   : List.Forall₂ (EvMatchesNV4 π) (h_cur ++ rds.map (fun pr => Ev.read (eOfBytes pr.2))) ns.acc.reverse
  hReplay  : replayP p_cur (rds.map (fun pr => Val.e (eOfBytes pr.2)) ++ trRem) = some (true, [])

private abbrev WalkSim4W (L : Log) (π : ByteArray) (b : ℕ) (x : Hdr4) (ns : NS4)
    (remW : List ℕ) (trRem : List Val) : Prop :=
  Nonempty (WalkSim4WData L π b x ns remW trRem)

private theorem rdStep4_walkSim {L : Log} {π : ByteArray} {b : ℕ} {x : Hdr4} {w : ℕ} (hw : 0 < w)
    {ns : NS4} {remW : List ℕ} {trRem : List Val} {k : NS4 → OProg Bool}
    (hsim : WalkSim4W L π b x ns (w :: remW) (Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take w)) :: trRem))
    (hrun : (rdStep4 π w ns k).runLog L = some true) :
    let ns' := { ns with off := ns.off + w, buf := ns.buf ++ π.extract ns.off (ns.off + w), acc := .rd ns.off w :: ns.acc }
    WalkSim4W L π b x ns' remW trRem ∧ (k ns').runLog L = some true := by
  obtain ⟨hsim⟩ := hsim
  unfold rdStep4 at hrun
  split at hrun
  · simp [OProg.runLog] at hrun
  · rename_i hge
    have hle : ns.off + w ≤ π.size := by omega
    set bs := ((Lvm.Replay.bl π).drop ns.off).take w
    have hbs : Lvm.Replay.bl (π.extract ns.off (ns.off + w)) = bs := bl_extract_eq π ns.off w hle
    have hbsLen : bs.length = w := by simp [bs, bl_len]; omega
    refine ⟨⟨{
      j := hsim.j, s := hsim.s, h_cur := hsim.h_cur, p_cur := hsim.p_cur,
      rds := hsim.rds ++ [(w, bs)], capBytes := hsim.capBytes,
      hNode := hsim.hNode, hj := hsim.hj, hOpens := hsim.hOpens,
      hRds := by rw [Lvm.Replay.bl_append, hsim.hRds, hbs, List.flatMap_append]; simp,
      hRdsLen := fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact hsim.hRdsLen p hp
        · simp at hp; subst hp; exact hbsLen
      hWidths := by rw [hsim.hWidths, List.map_append]; simp
      hCapsLen := hsim.hCapsLen, hCommits := hsim.hCommits, hCapEq := hsim.hCapEq,
      hEvAcc := by
        simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.reverse_cons]
        exact forall₂_snoc4 hsim.hEvAcc rfl,
      hReplay := by
        rw [List.map_append, List.append_assoc]
        simpa using hsim.hReplay }⟩, hrun⟩

private theorem drawStep4_walkSim {L : Log} (hb : ¬ FullBad4 L) {π : ByteArray} {b : ℕ} {x : Hdr4}
    {chk : ℕ → Bool} {upd : List ℕ → ℕ → List ℕ}
    {ns : NS4} {remW : List ℕ} {trRem : List Val} {k : NS4 → OProg Bool}
    (hrun : (drawStep4 chk upd ns k).runLog L = some true) :
    ∃ a, L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) = some (Lvm.digestBytes ns.st ++ ns.buf, a) ∧
      32 + ns.buf.size ≤ queryCap ∧
      chk (Lvm.answerBits a) = true ∧
      let ns' := { ns with st := a, buf := ByteArray.empty, ps := upd ns.ps (Lvm.answerBits a), acc := .draw a :: ns.acc }
      (k ns').runLog L = some true ∧
      (WalkSim4W L π b x ns remW (Val.c (chalOf a) :: trRem) → WalkSim4W L π b x ns' remW trRem) := by
  unfold drawStep4 at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog] at hrun
    cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) with
    | none => simp [hf] at hrun
    | some e =>
      rw [hf] at hrun; simp only [Option.bind_some] at hrun
      split at hrun
      · rename_i hchk
        have hqeq : e.1 = Lvm.digestBytes ns.st ++ ns.buf := by simpa using List.find?_some hf
        rcases e with ⟨qe, a⟩; simp only at hqeq; subst hqeq
        refine ⟨a, rfl, hcap, hchk, hrun, fun hsim => ?_⟩
        obtain ⟨hsim⟩ := hsim
        obtain ⟨j', hj'lt, hj'get, _⟩ := find_index_of_find?_some hf
        obtain ⟨qi, hi⟩ := hsim.hj
        have hqsz : (Lvm.digestBytes ns.st ++ ns.buf).size ≤ queryCap := by
          rw [ByteArray.size_append, digestBytes_size]; exact hcap
        have hqlo : 32 ≤ (Lvm.digestBytes ns.st ++ ns.buf).size := by
          rw [ByteArray.size_append, digestBytes_size]; omega
        have hin : InWins4 ns.st (Lvm.digestBytes ns.st ++ ns.buf) := by
          have h0 := inWins4_fs_state hqlo hqsz
          rwa [win_digestBytes_append] at h0
        have hij : hsim.j < j' := idx_lt_of_inWins4 hb hi hj'get hin
        have hwdMatch : ∀ idx < hsim.rds.length,
            (rdWidths4 b).getD (nReads4 hsim.h_cur + idx) 16 = (hsim.rds.map Prod.fst).getD idx 0 := by
          intro idx hidx
          have hdrop := hsim.hWidths
          have h1 : (rdWidths4 b).getD (nReads4 hsim.h_cur + idx) 16 =
              ((rdWidths4 b).drop (nReads4 hsim.h_cur)).getD idx 16 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [h1, hdrop, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hidx])]
          simp [List.getD_eq_getElem?_getD, hidx]
        obtain ⟨p1, h1, hr1, hh1, hrep1⟩ := reads4_of_list hsim.rds hsim.p_cur hsim.h_cur
          (Val.c (chalOf a) :: trRem) hsim.hRdsLen hwdMatch hsim.hReplay
        have hcm1 : commits h1 = commits hsim.h_cur := by
          have hgen : ∀ {p0 p' : VerifierProgram Bool} {h0 h' : List Ev} {bs : Bytes},
              Reads4 b p0 h0 bs p' h' → commits h' = commits h0 := by
            intro p0 p' h0 h' bs hr0
            induction hr0 with
            | nil => rfl
            | step _ _ ih => rw [ih, commits_append_read]
          exact hgen hr1
        have hnr1 : nReads4 h1 = nReads4 hsim.h_cur + hsim.rds.length := by
          have hgen : ∀ (rds : List (ℕ × Bytes)) (p p' : VerifierProgram Bool) (h h' : List Ev),
              (∀ pr ∈ rds, pr.2.length = pr.1) →
              (∀ idx < rds.length, (rdWidths4 b).getD (nReads4 h + idx) 16 = (rds.map Prod.fst).getD idx 0) →
              Reads4 b p h (rds.flatMap Prod.snd) p' h' → nReads4 h' = nReads4 h + rds.length := by
            intro rds
            induction rds with
            | nil =>
              intro p p' h h' _ _ hr0
              cases hr0 with
              | nil => simp
              | step hle _ => have := rdWidths4_pos b (nReads4 h); simp only [List.flatMap_nil, List.length_nil] at hle; omega
            | cons pr rest ih =>
              intro p p' h h' hl hw hr0
              rcases pr with ⟨w, bs⟩
              have hbs := hl (w, bs) List.mem_cons_self
              have hw0 : (rdWidths4 b).getD (nReads4 h) 16 = w := by simpa using hw 0 (by simp)
              simp only [List.flatMap_cons] at hr0
              generalize hbyt : bs ++ rest.flatMap Prod.snd = byt at hr0
              cases hr0 with
              | nil =>
                have := rdWidths4_pos b (nReads4 h)
                have hlen0 : (bs ++ rest.flatMap Prod.snd).length = 0 := by rw [hbyt]; rfl
                rw [List.length_append, hbs] at hlen0; omega
              | step hle hrTail =>
                subst hbyt
                have htake : (bs ++ rest.flatMap Prod.snd).take ((rdWidths4 b).getD (nReads4 h) 16) = bs := by
                  rw [hw0, List.take_left' hbs]
                have hdrop : (bs ++ rest.flatMap Prod.snd).drop ((rdWidths4 b).getD (nReads4 h) 16) = rest.flatMap Prod.snd := by
                  rw [hw0, List.drop_left' hbs]
                rw [htake, hdrop] at hrTail
                have ih' := ih _ p' _ h' (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun idx hidx => by
                  have h1' := hw (idx + 1) (by simp; omega)
                  rw [nReads4_append, show nReads4 [Ev.read (eOfBytes bs)] = 1 from rfl,
                    show nReads4 h + 1 + idx = nReads4 h + (idx + 1) by omega]
                  simpa using h1') hrTail
                rw [ih', nReads4_append]; simp [nReads4]; omega
          exact hgen hsim.rds hsim.p_cur p1 hsim.h_cur h1 hsim.hRdsLen hwdMatch hr1
        cases p1 with
        | sample k' =>
          simp only [Lvm6.V.replayP] at hrep1
          have hnoQ : ∀ i ps k0, hsim.p_cur ≠ .query i ps k0 := by
            cases hre : hsim.rds with
            | nil =>
              have hrep0 := hsim.hReplay; rw [hre] at hrep0
              exact replayP_no_query_of_non_rows hrep0 (fun _ _ _ h => by cases h)
            | cons pr _ =>
              have hrep0 := hsim.hReplay; rw [hre] at hrep0
              exact replayP_no_query_of_non_rows hrep0 (fun _ _ _ h => by cases h)
          have hN' : IsNode4 L j' (.prog b x ⟨k' (chalOf a), h1 ++ [Ev.sample (chalOf a)],
              if ns.buf.size = 0 then hsim.s.hb else h1⟩) :=
            IsNode4.child hsim.hNode hij hi hj'get hqsz ⟨hsim.hOpens, hnoQ⟩ (by rwa [hsim.hRds])
          exact ⟨{
            j := j', s := ⟨k' (chalOf a), h1 ++ [Ev.sample (chalOf a)], if ns.buf.size = 0 then hsim.s.hb else h1⟩,
            h_cur := h1 ++ [Ev.sample (chalOf a)], p_cur := k' (chalOf a),
            rds := [], capBytes := hsim.capBytes,
            hNode := hN', hj := ⟨_, hj'get⟩, hOpens := Relation.ReflTransGen.refl,
            hRds := rfl, hRdsLen := fun _ hp => (by cases hp),
            hWidths := by
              rw [nReads4_append, show nReads4 [Ev.sample (chalOf a)] = 0 from rfl, add_zero, hnr1,
                ← List.drop_drop, hsim.hWidths, List.drop_left' (by simp)]; rfl
            hCapsLen := hsim.hCapsLen,
            hCommits := by rw [commits_append_sample, hcm1]; exact hsim.hCommits,
            hCapEq := fun idx hidx => by
              rw [commits_append_sample, hcm1]; exact hsim.hCapEq idx hidx,
            hEvAcc := by
              simp only [List.map_nil, List.append_nil, List.reverse_cons, hh1]
              exact forall₂_snoc4 hsim.hEvAcc rfl,
            hReplay := hrep1 }⟩
        | ret _ | fail | read _ | grind _ _ | commit _ _ _ | query _ _ _ =>
          simp [Lvm6.V.replayP] at hrep1
      · simp [OProg.runLog] at hrun
  · simp [OProg.runLog] at hrun

-- Clean direct 4-chunk cap unroll (`capStart` -> `capStep 2` -> `capStep 3` -> `capFin`):
private theorem absorbCap4_walkSim {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray)
    {b : ℕ} {x : Hdr4} {s₀ : PS4} {h₀ : List Ev} {ht wd : ℕ} {kProg : VerifierProgram Bool}
    (hht : ht = 22 ∨ ht = 20)
    {j₀ : ℕ} {st₀ : Digest} {co : ℕ} {k : Digest → ℕ → OProg Bool}
    (hj₀ : ∃ q, L[j₀]? = some (q, st₀))
    (hN₀ : IsNode4 L j₀ (.prog b x s₀))
    (ho : OpensTo4 s₀ h₀ (.commit ht wd kProg))
    (hrun : (absorbCapChunks4 π 4 st₀ co k).runLog L = some true) :
    ∃ st' jFin, co + 2048 ≤ π.size ∧ (∃ q, L[jFin]? = some (q, st')) ∧
      (k st' (co + 2048)).runLog L = some true ∧
      let w := word4Of L (π.extract co (co + 2048)) ht (8 * wd)
      IsNode4 L jFin (.prog b x ⟨kProg, h₀ ++ [Ev.commit ht wd w], h₀ ++ [Ev.commit ht wd w]⟩) := by
  have hstep : ∀ {st : Digest} {off : ℕ} {r : ℕ} {k1 : Digest → ℕ → OProg Bool},
      (absorbCapChunks4 π (r + 1) st off k1).runLog L = some true →
      off + 512 ≤ π.size ∧ ∃ a j', j' < L.length ∧
        L[j']? = some (Lvm.digestBytes st ++ π.extract off (off + 512), a) ∧
        (absorbCapChunks4 π r a (off + 512) k1).runLog L = some true := by
    intro st off r k1 hr
    unfold absorbCapChunks4 at hr; dsimp only at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      have hle : off + 512 ≤ π.size := by unfold capChunkRoots4 at hge; omega
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = capChunkQuery4 st (π.extract off (off + 32 * capChunkRoots4)))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr; simp only [Option.bind_some] at hr
        obtain ⟨j', hj'lt, hj'get, hpred⟩ := find_index_of_find?_some hf
        have hqeq : e.1 = Lvm.digestBytes st ++ π.extract off (off + 512) :=
          of_decide_eq_true hpred
        rcases e with ⟨qe, a⟩; simp only at hqeq; subst hqeq
        exact ⟨hle, a, j', hj'lt, hj'get, hr⟩
  have hlt_step : ∀ {i j : ℕ} {qi ch : ByteArray} {ai a : Digest},
      L[i]? = some (qi, ai) → L[j]? = some (Lvm.digestBytes ai ++ ch, a) → ch.size = 512 → i < j := by
    intro i j qi ch ai a hi hj hch
    have hqsz : (Lvm.digestBytes ai ++ ch).size = 544 := by rw [ByteArray.size_append, digestBytes_size, hch]
    have hin : InWins4 ai (Lvm.digestBytes ai ++ ch) := by
      have h0 := inWins4_fs_state (by rw [hqsz]; decide) (by rw [hqsz]; decide)
      rwa [win_digestBytes_append] at h0
    exact idx_lt_of_inWins4 hb hi hj hin
  have hex_sz : ∀ {o : ℕ}, o + 512 ≤ π.size → (π.extract o (o + 512)).size = 512 := fun {o} h => by
    rw [ByteArray.size_extract]; omega
  have hex_cat : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → c ≤ π.size →
      π.extract a b ++ π.extract b c = π.extract a c := fun {a b c} h1 h2 h3 => by
    rw [ByteArray.size] at h3
    apply ByteArray.ext; simp only [ByteArray.data_append, ByteArray.data_extract]
    apply Array.ext (by simp [Array.size_extract]; omega)
    intro i hi1 hi2
    simp only [Array.getElem_append, Array.size_extract, Array.getElem_extract]
    split_ifs with hlt
    · rfl
    · congr 1; omega
  obtain ⟨q0, hq0⟩ := hj₀
  obtain ⟨hle1, a1, j1, _, hj1, hr1⟩ := hstep hrun
  obtain ⟨hle2, a2, j2, _, hj2, hr2⟩ := hstep hr1
  obtain ⟨hle3, a3, j3, _, hj3, hr3⟩ := hstep hr2
  obtain ⟨hle4, a4, j4, hj4lt, hj4, hr4⟩ := hstep hr3
  have hco2048 : co + 2048 ≤ π.size := by omega
  have h01 : j₀ < j1 := hlt_step hq0 hj1 (hex_sz hle1)
  have h12 : j1 < j2 := hlt_step hj1 hj2 (hex_sz hle2)
  have h23 : j2 < j3 := hlt_step hj2 hj3 (hex_sz hle3)
  have h34 : j3 < j4 := hlt_step hj3 hj4 (hex_sz hle4)
  have hN1 := IsNode4.capStart hN₀ h01 hq0 hj1 (hex_sz hle1) ho
  have hN2 := IsNode4.capStep hN1 h12 (by decide) hj1 hj2 (hex_sz hle2)
  have hN3 := IsNode4.capStep hN2 h23 (by decide) hj2 hj3 (hex_sz hle3)
  have hN4 := IsNode4.capFin hN3 h34 hj3 hj4 (hex_sz hle4)
  have hcat12 : π.extract co (co + 512) ++ π.extract (co + 512) (co + 512 + 512) = π.extract co (co + 1024) :=
    hex_cat (by omega) (by omega) (by omega)
  have hcat123 : π.extract co (co + 1024) ++ π.extract (co + 512 + 512) (co + 512 + 512 + 512) = π.extract co (co + 1536) :=
    hex_cat (by omega) (by omega) (by omega)
  have hcat1234 : π.extract co (co + 1536) ++ π.extract (co + 512 + 512 + 512) (co + 512 + 512 + 512 + 512) =
      π.extract co (co + 2048) := hex_cat (by omega) (by omega) (by omega)
  have hfullCat : π.extract co (co + 512) ++ π.extract (co + 512) (co + 512 + 512) ++
      π.extract (co + 512 + 512) (co + 512 + 512 + 512) ++
      π.extract (co + 512 + 512 + 512) (co + 512 + 512 + 512 + 512) = π.extract co (co + 2048) := by
    rw [hcat12, hcat123, hcat1234]
  have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
  have hcapRoots : ∀ m < 64, ∃ i, ∃ _ : i < L.length, i ≤ j4 ∧
      InWins4 (win (π.extract co (co + 2048)) (32 * m)) L[i].1 := by
    obtain ⟨h3sz, h3in⟩ := isNode4_cap_inWins4 hN3
    rw [hcat12, hcat123] at h3in
    intro m hm
    by_cases hm48 : m < 48
    · obtain ⟨t, hti, htlt, htin⟩ := h3in m hm48
      have hwinEq : win (π.extract co (co + 2048)) (32 * m) = win (π.extract co (co + 1536)) (32 * m) := by
        rw [← hcat1234]; unfold win; simp only [hqb]
        rw [Lvm.Replay.bl_append, List.drop_append_of_le_length (by rw [bl_len, ByteArray.size_extract]; omega)]
        apply Vector.ext; intro k hk
        have hlenD : k < (List.drop (32 * m) (Lvm.Replay.bl (π.extract co (co + 1536)))).length := by
          rw [List.length_drop, bl_len, ByteArray.size_extract]; omega
        simp only [dg, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_append_left hlenD]
      exact ⟨t, htlt, by omega, by rwa [hwinEq]⟩
    · refine ⟨j4, hj4lt, le_rfl, ?_⟩
      have hq4 : L[j4].1 = Lvm.digestBytes a3 ++ π.extract (co + 1536) (co + 2048) := by
        rw [List.getElem?_eq_getElem hj4lt, Option.some.injEq] at hj4
        have h1 := congrArg Prod.fst hj4
        simpa only [show co + 512 + 512 + 512 = co + 1536 by omega,
                    show co + 512 + 512 + 512 + 512 = co + 2048 by omega] using h1
      rw [hq4]
      have hch4sz : (π.extract (co + 1536) (co + 2048)).size = 512 := by rw [ByteArray.size_extract]; omega
      have hq4sz : (Lvm.digestBytes a3 ++ π.extract (co + 1536) (co + 2048)).size = 544 := by
        rw [ByteArray.size_append, digestBytes_size, hch4sz]
      refine ⟨by rw [hq4sz]; decide, 32 * (m - 48 + 1), by rw [hq4sz]; exact refOffsets4Ary_covers_capChunk 544 (m - 48) (by unfold capChunkRoots4; omega),
        by rw [hq4sz]; omega, ?_⟩
      have hwinL : win (π.extract co (co + 2048)) (32 * m) =
          win (π.extract (co + 1536) (co + 2048)) (32 * (m - 48)) := by
        rw [← hcat1234]; unfold win; simp only [hqb]
        rw [Lvm.Replay.bl_append, List.drop_append,
          List.drop_of_length_le (l := Lvm.Replay.bl (π.extract co (co + 1536))) (by rw [bl_len, ByteArray.size_extract]; omega),
          List.nil_append, bl_len, ByteArray.size_extract]
        have he1 : min (co + 1536) π.size - co = 1536 := by omega
        rw [he1, show 32 * m - 1536 = 32 * (m - 48) by omega]
      rw [hwinL]; unfold win; simp only [hqb]
      have hdl : (Lvm.Replay.bl (Lvm.digestBytes a3)).length = 32 := by rw [bl_len, digestBytes_size]
      rw [Lvm.Replay.bl_append, List.drop_append,
        List.drop_of_length_le (l := Lvm.Replay.bl (Lvm.digestBytes a3)) (by rw [hdl]; omega),
        List.nil_append, hdl, show 32 * (m - 48 + 1) - 32 = 32 * (m - 48) by omega]
  have hhtEq : 2 ^ ht = 64 * 4 ^ ((ht - capLog4) / 2) := by rcases hht with rfl | rfl <;> decide
  have hwEq := word4Of_take hb hj4lt hhtEq hcapRoots (lb := 8 * wd)
  rw [hfullCat, ← hwEq] at hN4
  refine ⟨a4, j4, hco2048, ⟨_, hj4⟩, ?_, hN4⟩
  simpa only [absorbCapChunks4, show co + 512 + 512 + 512 + 512 = co + 2048 by omega] using hr4

private theorem openN4W_walkSim_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray)
    (co ht lb : ℕ) (hco : co + 2048 ≤ π.size) (hht : ht = 22 ∨ ht = 20) (hlb : 0 < lb) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (openN4W π co ht capLog4 lb ps off k).runLog L = some true →
      ∃ off' os, (k off' os).runLog L = some true ∧
        os.map (fun o => padRowOf kOfBytes (lb / 8) (lb / 8) (((Lvm.Replay.bl π).drop o).take lb)) =
          ps.map (fun p => word4Of L (π.extract co (co + 2048)) ht lb (p % 2 ^ ht))
  | [], off, k, hrun => ⟨off, [], hrun, rfl⟩
  | p :: ps, off, k, hrun => by
    unfold openN4W at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hsz
      have hle : off + lb ≤ π.size := by omega
      simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        have hfind := findA4_of_find_query hb hf
        obtain ⟨top, off', hwalk, hk1⟩ := climbN4W_runLog_bindsS hb π ((ht - capLog4) / 2) e.2 (p % 2 ^ ht) (off + lb) _ hrun
        split at hk1
        · rename_i hcap
          obtain ⟨off'', os, hk2, hmap⟩ := openN4W_walkSim_binds hb π co ht lb hco hht hlb ps off' _ hk1
          refine ⟨off'', off :: os, hk2, ?_⟩
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, hmap⟩
          simp only [capHit4, Bool.and_eq_true, decide_eq_true_eq] at hcap
          obtain ⟨hidxLt, hdig⟩ := hcap
          have hpow : 2 ^ (ht - capLog4) = 4 ^ ((ht - capLog4) / 2) := by rcases hht with rfl | rfl <;> decide
          have hwinCap : win (π.extract co (co + 2048)) (32 * (p % 2 ^ ht / 4 ^ ((ht - capLog4) / 2))) = top := by
            rw [← hpow, win_extract_2048 π co _ hco (by simpa [capLog4] using hidxLt), hdig]
          have hmodEq : (p % 2 ^ ht) % 2 ^ ht = p % 2 ^ ht := Nat.mod_mod _ _
          have hleafSz : (π.extract off (off + lb)).size = lb := by rw [ByteArray.size_extract]; omega
          unfold word4Of
          simp only [hmodEq, hwinCap, hwalk, hfind, hleafSz, ↓reduceIte, bl_extract_eq π off lb hle]
        · simp [OProg.runLog] at hk1

private theorem absorbCapChunks4_det {L : Log} (π : ByteArray) :
    ∀ (r : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (absorbCapChunks4 π r st off k).runLog L = some true →
      ∃ st', (k st' (off + 512 * r)).runLog L = some true ∧
        ∀ k' : Digest → ℕ → OProg Bool, (absorbCapChunks4 π r st off k').runLog L = (k' st' (off + 512 * r)).runLog L
  | 0, st, off, k, hr => ⟨st, by simpa [absorbCapChunks4] using hr, fun _ => by simp [absorbCapChunks4]⟩
  | r + 1, st, off, k, hr => by
    unfold absorbCapChunks4 at hr; dsimp only at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = capChunkQuery4 st (π.extract off (off + 32 * capChunkRoots4)))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr
        obtain ⟨st', hk', hall⟩ := absorbCapChunks4_det π r e.2 (off + 32 * capChunkRoots4) k hr
        have hoff : off + 32 * capChunkRoots4 + 512 * r = off + 512 * (r + 1) := by unfold capChunkRoots4; omega
        rw [hoff] at hk' hall
        refine ⟨st', hk', fun k' => ?_⟩
        unfold absorbCapChunks4; dsimp only
        rw [if_neg hge]; simp only [OProg.runLog, hf, Option.bind_some]
        exact hall k'

private theorem openN4W_det {L : Log} (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (openN4W π co ht lv lb ps off k).runLog L = some true →
      ∃ off' os, (k off' os).runLog L = some true ∧
        ∀ k' : ℕ → List ℕ → OProg Bool, (openN4W π co ht lv lb ps off k').runLog L = (k' off' os).runLog L := by
  have hclimb : ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4W π rem d q off k).runLog L = some true →
      ∃ top off', (k top off').runLog L = some true ∧
        ∀ k' : Digest → ℕ → OProg Bool, (climbN4W π rem d q off k').runLog L = (k' top off').runLog L := by
    intro rem
    induction rem with
    | zero => intro d _ off k hr; exact ⟨d, off, hr, fun _ => rfl⟩
    | succ rem ih =>
      intro d q off k hr
      unfold climbN4W at hr
      split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        simp only [OProg.runLog] at hr
        cases hf : L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
        | none => rw [hf] at hr; simp at hr
        | some e =>
          rw [hf] at hr
          obtain ⟨top, off', hk', hall⟩ := ih e.2 (q / 4) (off + 96) k hr
          refine ⟨top, off', hk', fun k' => ?_⟩
          unfold climbN4W; rw [ite_eq_right hge]; simp only [OProg.runLog, hf, Option.bind_some]
          exact hall k'
  intro ps
  induction ps with
  | nil => intro off k hr; exact ⟨off, [], hr, fun _ => rfl⟩
  | cons p ps ih =>
    intro off k hr
    unfold openN4W at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) with
      | none => rw [hf] at hr; simp at hr
      | some e =>
        rw [hf] at hr
        obtain ⟨top, off1, hk1, hall1⟩ := hclimb ((ht - lv) / 2) e.2 (p % 2 ^ ht) (off + lb) _ hr
        split at hk1
        · rename_i hcap
          obtain ⟨off', os, hk2, hall2⟩ := ih off1 (fun o os => k o (off :: os)) hk1
          refine ⟨off', off :: os, hk2, fun k' => ?_⟩
          unfold openN4W; rw [ite_eq_right hge]; simp only [OProg.runLog, hf, Option.bind_some]
          rw [hall1]; simp only [hcap, ↓reduceIte]
          exact hall2 (fun o os => k' o (off :: os))
        · simp [OProg.runLog] at hk1

/-- Verifies that every `.cap4`, every `.open4`, and the end of a schedule occur with `ns.buf = empty`. -/
def openBufAlignedAux4 : List Item4 → Bool → Bool
  | [], b => b
  | .E _ :: r, _ | .K _ :: r, _ => openBufAlignedAux4 r false
  | .D 0 :: r, b => openBufAlignedAux4 r b
  | .D (_ + 1) :: r, _ => openBufAlignedAux4 r true
  | .cap4 _ :: r, b => b && openBufAlignedAux4 r true
  | .open4 _ :: r, b => b && openBufAlignedAux4 r true
  | .G _ :: r, _ | .B :: r, _ | .pos _ _ :: r, _ => openBufAlignedAux4 r true

private theorem openBufAligned_leaf4 : openBufAlignedAux4 schedLeaf4_t8 true = true := by decide +kernel
private theorem openBufAligned_pure4 : openBufAlignedAux4 schedPure4_t7 true = true := by decide +kernel

private theorem rds_nil_of_buf_zero {L : Log} {π : ByteArray} {b : ℕ} {x : Hdr4} {ns : NS4}
    {remW : List ℕ} {trRem : List Val} (hs : WalkSim4WData L π b x ns remW trRem) (hbuf0 : ns.buf.size = 0) :
    hs.rds = [] := by
  have hbl0 : Lvm.Replay.bl ns.buf = [] := by
    cases hbl : Lvm.Replay.bl ns.buf with
    | nil => rfl
    | cons _ _ => have := bl_len ns.buf; rw [hbl] at this; simp at this; omega
  have hrds := hs.hRds
  rw [hbl0] at hrds
  cases hr : hs.rds with
  | nil => rfl
  | cons pr tl =>
    rw [hr] at hrds
    simp only [List.flatMap_cons, List.nil_eq, List.append_eq_nil_iff] at hrds
    have h1 := hs.hRdsLen pr (by rw [hr]; exact List.mem_cons_self ..)
    rw [hrds.1] at h1
    simp only [List.length_nil] at h1
    have hw0 : (rdWidths4 b).getD (nReads4 hs.h_cur) 16 = pr.1 := by
      have hdrop := hs.hWidths; rw [hr] at hdrop
      have h2 := congrArg (fun ll => ll.getD 0 16) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h2
    have hpos := rdWidths4_pos b (nReads4 hs.h_cur)
    omega

private theorem stepItem4_walkSim {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (levs : List Lev4)
    (hlevs : ∀ l ∈ levs, l.lv = capLog4 ∧ (l.ht = 22 ∨ l.ht = 20) ∧ 0 < l.leafB ∧ 8 * (l.leafB / 8) = l.leafB)
    {b : ℕ} {x : Hdr4} (it : Item4) (ns : NS4) (remW : List ℕ) (k : NS4 → OProg Bool)
    (hopenBuf : ∀ i, it = .open4 i → ns.buf.size = 0)
    (hrun : (stepItem4 π levs it ns k).runLog L = some true) :
    ∃ ns' trMid, (k ns').runLog L = some true ∧
      valsOfNV4 π ns'.acc = valsOfNV4 π ns.acc ++ trMid ∧
      ((match it with | .E _ | .K _ | .D 0 => False | _ => True) → ns'.buf.size = 0) ∧
      (it = .D 0 → ns'.buf = ns.buf) ∧
      ∀ trRest, WalkSim4W L π b x ns (rdWidths4Item it ++ remW) (trMid ++ trRest) →
        WalkSim4W L π b x ns' remW trRest := by
  have hrepRd : ∀ (w : ℕ), 0 < w → ∀ (m : ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (repStep4 (rdStep4 π w) m ns0 k0).runLog L = some true →
      ∃ ns' trM, (k0 ns').runLog L = some true ∧
        valsOfNV4 π ns'.acc = valsOfNV4 π ns0.acc ++ trM ∧
        ∀ rw trR, WalkSim4W L π b x ns0 (List.replicate m w ++ rw) (trM ++ trR) →
          WalkSim4W L π b x ns' rw trR := by
    intro w hw m
    induction m with
    | zero => intro ns0 k0 hr; exact ⟨ns0, [], hr, by simp, fun _ _ hs => hs⟩
    | succ m ih =>
      intro ns0 k0 hr
      unfold repStep4 at hr; unfold rdStep4 at hr
      split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        set ns1 := { ns0 with off := ns0.off + w, buf := ns0.buf ++ π.extract ns0.off (ns0.off + w),
                              acc := .rd ns0.off w :: ns0.acc }
        obtain ⟨ns', trM, hk', hvals', hsim'⟩ := ih ns1 k0 hr
        refine ⟨ns', Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns0.off).take w)) :: trM, hk', ?_, fun rw trR hs => ?_⟩
        · rw [hvals', valsOfNV4_cons, List.append_assoc]; rfl
        · have hs1 := (rdStep4_walkSim hw (k := fun _ => .ret true) hs (by unfold rdStep4; simp [hge, OProg.runLog])).1
          exact hsim' rw trR hs1
  have hrepDraw : ∀ (m : ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (m = 0 → ns0.buf.size = 0) →
      (repStep4 (drawStep4 tt keepPs) m ns0 k0).runLog L = some true →
      ∃ ns' trM, (k0 ns').runLog L = some true ∧
        valsOfNV4 π ns'.acc = valsOfNV4 π ns0.acc ++ trM ∧
        ns'.buf.size = 0 ∧
        ∀ rw trR, WalkSim4W L π b x ns0 rw (trM ++ trR) →
          WalkSim4W L π b x ns' rw trR := by
    intro m
    induction m with
    | zero => intro ns0 k0 hb0 hr; exact ⟨ns0, [], hr, by simp, hb0 rfl, fun _ _ hs => hs⟩
    | succ m ih =>
      intro ns0 k0 _ hr
      unfold repStep4 at hr
      obtain ⟨a, hf, hcap, hchk, hr1, _⟩ := drawStep4_walkSim hb hr (π := π) (b := b) (x := x) (remW := []) (trRem := [])
      set ns1 := { ns0 with st := a, buf := ByteArray.empty, ps := keepPs ns0.ps (Lvm.answerBits a), acc := .draw a :: ns0.acc }
      obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := ih ns1 k0 (fun _ => rfl) hr1
      refine ⟨ns', Val.c (chalOf a) :: trM, hk', ?_, hbf', fun rw trR hs => ?_⟩
      · rw [hvals', valsOfNV4_cons, List.append_assoc]; rfl
      · obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := tt) (upd := keepPs) (k := fun _ => .ret true)
          (by unfold drawStep4; rw [ite_eq_left hcap]; simp [OProg.runLog, hf, hchk]) (b := b) (x := x)
          (remW := rw) (trRem := trM ++ trR)
        rw [hf, Option.some.injEq, Prod.mk.injEq] at hf'
        have haEq : a' = a := hf'.2.symm; subst haEq
        exact hsim' rw trR (hstep hs)
  cases it with
  | E m =>
    obtain ⟨ns', trM, hk', hvals', hsim'⟩ := hrepRd 16 (by decide) m ns k hrun
    exact ⟨ns', trM, hk', hvals', fun h => False.elim h, fun h => (by cases h), fun trR hs => hsim' remW trR hs⟩
  | K m =>
    obtain ⟨ns', trM, hk', hvals', hsim'⟩ := hrepRd 8 (by decide) m ns k hrun
    exact ⟨ns', trM, hk', hvals', fun h => False.elim h, fun h => (by cases h), fun trR hs => hsim' remW trR hs⟩
  | D m =>
    cases m with
    | zero =>
      exact ⟨ns, [], hrun, by simp, fun h => False.elim h, fun _ => rfl, fun _ hs => hs⟩
    | succ m' =>
      obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := hrepDraw (m' + 1) ns k (fun h => by omega) hrun
      exact ⟨ns', trM, hk', hvals', fun _ => hbf', fun h => (by cases h), fun trR hs => hsim' remW trR hs⟩
  | B =>
    obtain ⟨a, hf, hcap, hchk, hk', _⟩ := drawStep4_walkSim hb hrun (π := π) (b := b) (x := x) (remW := []) (trRem := [])
    set ns' := { ns with st := a, buf := ByteArray.empty, ps := keepPs ns.ps (Lvm.answerBits a), acc := .draw a :: ns.acc }
    refine ⟨ns', [Val.c (chalOf a)], hk', by rw [valsOfNV4_cons]; rfl, fun _ => rfl, fun h => (by cases h), fun trR hs => ?_⟩
    obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := tt) (upd := keepPs) (k := fun _ => .ret true)
      (by unfold drawStep4; rw [ite_eq_left hcap]; simp [OProg.runLog, hf, hchk]) (b := b) (x := x)
      (remW := remW) (trRem := trR)
    rw [hf, Option.some.injEq, Prod.mk.injEq] at hf'
    have haEq : a' = a := hf'.2.symm; subst haEq
    exact hstep hs
  | G g =>
    unfold stepItem4 at hrun; dsimp only at hrun; unfold rdStep4 at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hge
      set ns1 := { ns with off := ns.off + 8, buf := ns.buf ++ π.extract ns.off (ns.off + 8), acc := .rd ns.off 8 :: ns.acc }
      obtain ⟨a, hf, hcap, hchk, hk', _⟩ := drawStep4_walkSim hb hrun (π := π) (b := b) (x := x) (remW := []) (trRem := [])
      set ns' := { ns1 with st := a, buf := ByteArray.empty, ps := keepPs ns1.ps (Lvm.answerBits a), acc := .draw a :: ns1.acc }
      refine ⟨ns', [Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take 8)), Val.c (chalOf a)], hk',
        by rw [valsOfNV4_cons, valsOfNV4_cons, List.append_assoc]; rfl, fun _ => rfl, fun h => (by cases h), fun trR hs => ?_⟩
      have hs1 := (rdStep4_walkSim (by decide) (k := fun _ => .ret true) hs (by unfold rdStep4; simp [hge, OProg.runLog])).1
      obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := Lvm6.V.pw g) (upd := keepPs) (k := fun _ => .ret true)
        (by unfold drawStep4; rw [ite_eq_left hcap]; simp [OProg.runLog, hf, hchk]) (b := b) (x := x)
        (remW := remW) (trRem := trR)
      rw [hf, Option.some.injEq, Prod.mk.injEq] at hf'
      have haEq : a' = a := hf'.2.symm; subst haEq
      exact hstep hs1
  | pos i g =>
    unfold stepItem4 at hrun; dsimp only at hrun; unfold rdStep4 at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hge
      set l := levs.getD i default
      set cs := cnts4 l
      set ns0p : NS4 := { ns with ps := [] }
      set ns1 : NS4 := { ns0p with off := ns.off + 8, buf := ns.buf ++ π.extract ns.off (ns.off + 8), acc := .rd ns.off 8 :: ns.acc }
      obtain ⟨a0, hf0, hcap0, hchk0, hrRest, _⟩ := drawStep4_walkSim hb hrun (π := π) (b := b) (x := x) (remW := []) (trRem := [])
      set ns2 : NS4 := { ns1 with st := a0, buf := ByteArray.empty, ps := addPs l.ht (cs.headD 0) [] (Lvm.answerBits a0), acc := .draw a0 :: ns1.acc }
      have hposRest : ∀ (cs' : List ℕ) (nsC : NS4), nsC.buf.size = 0 → (posRest4 π l.ht cs' nsC k).runLog L = some true →
          ∃ ns' trM, (k ns').runLog L = some true ∧
            valsOfNV4 π ns'.acc = valsOfNV4 π nsC.acc ++ trM ∧
            ns'.buf.size = 0 ∧
            ∀ rw trR, WalkSim4W L π b x nsC rw (trM ++ trR) → WalkSim4W L π b x ns' rw trR := by
        intro cs'
        induction cs' with
        | nil => intro nsC hb0 hr; exact ⟨nsC, [], hr, by simp, hb0, fun _ _ hs => hs⟩
        | cons c ctl ih =>
          intro nsC _ hr
          unfold posRest4 at hr
          split at hr
          · rename_i hcapC
            simp only [OProg.runLog] at hr
            cases hfC : L.find? (fun e => decide (e.1 = Lvm.digestBytes nsC.st ++ nsC.buf)) with
            | none => simp [hfC] at hr
            | some eC =>
              rw [hfC] at hr; simp only [Option.bind_some] at hr
              have hqeq : eC.1 = Lvm.digestBytes nsC.st ++ nsC.buf := by simpa using List.find?_some hfC
              rcases eC with ⟨qe, aC⟩; simp only at hqeq; subst hqeq
              set nsN := { nsC with st := aC, buf := ByteArray.empty, ps := addPs l.ht c nsC.ps (Lvm.answerBits aC), acc := .draw aC :: nsC.acc }
              obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := ih nsN rfl hr
              refine ⟨ns', Val.c (chalOf aC) :: trM, hk', by rw [hvals', valsOfNV4_cons, List.append_assoc]; rfl, hbf', fun rw trR hs => ?_⟩
              obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := tt) (upd := addPs l.ht c) (k := fun _ => .ret true)
                (by unfold drawStep4; rw [ite_eq_left hcapC]; simp [OProg.runLog, hfC, tt]) (b := b) (x := x)
                (remW := rw) (trRem := trM ++ trR)
              rw [hfC, Option.some.injEq, Prod.mk.injEq] at hf'
              have haEq : a' = aC := hf'.2.symm; subst haEq
              obtain ⟨hd⟩ := hstep hs
              exact hsim' rw trR ⟨{ hd with }⟩
          · simp [OProg.runLog] at hr
      obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := hposRest cs.tail ns2 rfl hrRest
      refine ⟨ns', Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take 8)) :: Val.c (chalOf a0) :: trM, hk',
        by rw [hvals', valsOfNV4_cons, valsOfNV4_cons]; simp only [List.append_assoc]; rfl, fun _ => hbf', fun h => (by cases h), fun trR hs => ?_⟩
      obtain ⟨hsd⟩ := hs
      have hs0p : WalkSim4W L π b x ns0p (8 :: remW)
          (Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take 8)) :: Val.c (chalOf a0) :: (trM ++ trR)) := ⟨{ hsd with }⟩
      have hs1 := (rdStep4_walkSim (by decide) (k := fun _ => .ret true) hs0p (by unfold rdStep4; simp [hge, OProg.runLog])).1
      obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := Lvm6.V.pw g) (upd := addPs l.ht (cs.headD 0)) (k := fun _ => .ret true)
        (by unfold drawStep4; rw [ite_eq_left hcap0]; simp [OProg.runLog, hf0, hchk0]) (b := b) (x := x)
        (remW := remW) (trRem := trM ++ trR)
      rw [hf0, Option.some.injEq, Prod.mk.injEq] at hf'
      have haEq : a' = a0 := hf'.2.symm; subst haEq
      obtain ⟨hd⟩ := hstep hs1
      exact hsim' remW trR ⟨{ hd with }⟩
  | cap4 i =>
    unfold stepItem4 at hrun; dsimp only at hrun
    set l := levs.getD i default
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hok
      push Not at hok
      obtain ⟨hbuf0, hlv⟩ := hok
      have hlMem : l ∈ levs := by
        cases lt_or_ge i levs.length with
        | inl hi => simp only [l, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        | inr hi =>
          have hdef : l = default := by simp [l, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
          rw [hdef] at hlv; exact absurd hlv (by decide)
      obtain ⟨_, hht, _, hlb8⟩ := hlevs l hlMem
      obtain ⟨st', hk', hall⟩ := absorbCapChunks4_det π capChunkCount4 ns.st ns.off _ hrun
      set ns' := { ns with off := ns.off + 2048, st := st', buf := ByteArray.empty,
                           caps := ns.caps ++ [(ns.off, l.ht, l.lv, l.leafB)],
                           acc := .cap4 i ns.off l.ht l.leafB :: ns.acc }
      refine ⟨ns', [Val.cap l.ht (l.leafB / 8)], hk', by rw [valsOfNV4_cons]; rfl, fun _ => rfl, fun h => (by cases h), fun trR hs => ?_⟩
      obtain ⟨hs⟩ := hs
      have hrds0 : hs.rds = [] := rds_nil_of_buf_zero hs hbuf0
      have hrep0 := hs.hReplay
      rw [hrds0] at hrep0; simp only [List.map_nil, List.nil_append, List.cons_append] at hrep0
      cases hp : hs.p_cur with
      | commit ht' wd' kProg =>
        rw [hp] at hrep0; simp only [Lvm6.V.replayP] at hrep0
        split_ifs at hrep0 with hc
        · obtain ⟨rfl, rfl⟩ := hc
          have ho : OpensTo4 hs.s hs.h_cur (.commit l.ht (l.leafB / 8) kProg) :=
            ⟨hp ▸ hs.hOpens, fun _ _ _ h => by cases h⟩
          have hr2 : (absorbCapChunks4 π capChunkCount4 ns.st ns.off (fun a _ => .ret (decide (a = st')))).runLog L = some true := by
            rw [hall]; simp [OProg.runLog]
          obtain ⟨st2, jF, hco2, hjF, hk2, hNF⟩ := absorbCap4_walkSim hb π hht hs.hj hs.hNode ho hr2
          simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hk2
          subst hk2
          rw [hlb8] at hNF
          exact ⟨{
            j := jF,
            s := ⟨kProg, hs.h_cur ++ [Ev.commit l.ht (l.leafB / 8) (word4Of L (π.extract ns.off (ns.off + 2048)) l.ht l.leafB)],
                         hs.h_cur ++ [Ev.commit l.ht (l.leafB / 8) (word4Of L (π.extract ns.off (ns.off + 2048)) l.ht l.leafB)]⟩,
            h_cur := hs.h_cur ++ [Ev.commit l.ht (l.leafB / 8) (word4Of L (π.extract ns.off (ns.off + 2048)) l.ht l.leafB)],
            p_cur := kProg, rds := [], capBytes := hs.capBytes ++ [(l.ht, π.extract ns.off (ns.off + 2048))],
            hNode := hNF, hj := hjF, hOpens := Relation.ReflTransGen.refl,
            hRds := rfl, hRdsLen := fun _ hp => (by cases hp),
            hWidths := by
              rw [nReads4_append, show nReads4 [Ev.commit l.ht (l.leafB / 8) _] = 0 from rfl, add_zero]
              simpa [hrds0, rdWidths4Item] using hs.hWidths,
            hCapsLen := by simp [ns', hs.hCapsLen],
            hCommits := by rw [commits_append_commit]; simp [ns', hs.hCommits],
            hCapEq := fun idx hidx => by
              simp only [ns', List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < ns.caps.length
              · obtain ⟨co, ht0, lv0, lb0, cb0, h1, h2, h3, h4, h5, h6, h7⟩ := hs.hCapEq idx hlt
                refine ⟨co, ht0, lv0, lb0, cb0, by rw [List.getElem?_append_left hlt]; exact h1,
                  by rw [List.getElem?_append_left (hs.hCapsLen ▸ hlt)]; exact h2, h3, h4, h5, h6,
                  by rw [commits_append_commit, List.getElem?_append_left (hs.hCommits.symm ▸ hlt)]; exact h7⟩
              · have heq : idx = ns.caps.length := by omega
                subst heq
                refine ⟨ns.off, l.ht, l.lv, l.leafB, π.extract ns.off (ns.off + 2048),
                  by simp [ns'], by rw [hs.hCapsLen]; simp, hco2, rfl, hlv, hht,
                  by rw [commits_append_commit, ← hs.hCommits]; simp⟩,
            hEvAcc := by
              have hE0 := hs.hEvAcc
              rw [hrds0] at hE0; simp only [List.map_nil, List.append_nil] at hE0
              simp only [ns', List.map_nil, List.append_nil, List.reverse_cons]
              exact forall₂_snoc4 hE0 ⟨rfl, rfl⟩,
            hReplay := hrep0 }⟩
      | ret _ | fail | read _ | sample _ | grind _ _ | query _ _ _ =>
        rw [hp] at hrep0; simp [Lvm6.V.replayP] at hrep0
  | open4 i =>
    unfold stepItem4 at hrun; dsimp only at hrun
    set l := levs.getD i default
    cases hc : ns.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some cap =>
      rw [hc] at hrun
      rcases cap with ⟨co, ht, lv, lb⟩
      dsimp only at hrun
      split at hrun
      · rename_i hok
        obtain ⟨_, rfl, rfl, rfl⟩ := hok
        obtain ⟨off', os, hk', hall⟩ := openN4W_det π co l.ht l.lv l.leafB ns.ps ns.off _ hrun
        set ns' := { ns with off := off', acc := .rows4 i ns.ps l.leafB os :: ns.acc }
        have hbuf0 : ns.buf.size = 0 := hopenBuf i rfl
        refine ⟨ns', [NV4.val π (.rows4 i ns.ps l.leafB os)], hk', by rw [valsOfNV4_cons], fun _ => hbuf0, fun h => (by cases h), fun trR hs => ?_⟩
        obtain ⟨hs⟩ := hs
        have hilt : i < ns.caps.length := by
          cases lt_or_ge i ns.caps.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hc
        obtain ⟨co0, ht0, lv0, lb0, cb0, h1, h2, hco2048, hcbEq, hlv0, hht0, hcm0⟩ := hs.hCapEq i hilt
        rw [hc, Option.some.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj h1
        have hlMem : l ∈ levs := by
          cases lt_or_ge i levs.length with
          | inl hi => simp only [l, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          | inr hi =>
            have hdef : l = default := by simp [l, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
            rw [hdef] at hlv0; exact absurd hlv0 (by decide)
        obtain ⟨_, _, hlbPos, _⟩ := hlevs l hlMem
        have hr2 : (openN4W π co l.ht capLog4 l.leafB ns.ps ns.off
            (fun o' os' => .ret (decide (o' = off' ∧ os' = os)))).runLog L = some true := by
          rw [← hlv0, hall]; simp [OProg.runLog]
        obtain ⟨off2, os2, hk2, hrowsEq⟩ := openN4W_walkSim_binds hb π co l.ht l.leafB hco2048 hht0 hlbPos ns.ps ns.off _ hr2
        simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hk2
        rw [hk2.2] at hrowsEq
        have hrds0 : hs.rds = [] := rds_nil_of_buf_zero hs hbuf0
        have hrep0 := hs.hReplay
        rw [hrds0] at hrep0; simp only [List.map_nil, List.nil_append, List.cons_append] at hrep0
        cases hp : hs.p_cur with
        | query qi qps qk =>
          rw [hp] at hrep0; simp only [Lvm6.V.replayP, NV4.val] at hrep0
          split_ifs at hrep0 with hqeq
          obtain ⟨hqi, hqps⟩ := hqeq
          have hans : answer hs.h_cur qi qps = some (os.map fun o =>
              padRowOf kOfBytes (l.leafB / 8) (l.leafB / 8) (((Lvm.Replay.bl π).drop o).take l.leafB)) := by
            rw [hqi, hqps]; unfold answer; rw [hcm0, hcbEq, hrowsEq]; rfl
          have ho' : Opens4 (hs.s.p, hs.s.h) (qk _, hs.h_cur ++ [Ev.query _]) :=
            hs.hOpens.tail (hp ▸ OpenStep4.mk hans)
          exact ⟨{
            j := hs.j, s := hs.s,
            h_cur := hs.h_cur ++ [Ev.query (os.map fun o =>
              padRowOf kOfBytes (l.leafB / 8) (l.leafB / 8) (((Lvm.Replay.bl π).drop o).take l.leafB))],
            p_cur := qk (os.map fun o =>
              padRowOf kOfBytes (l.leafB / 8) (l.leafB / 8) (((Lvm.Replay.bl π).drop o).take l.leafB)),
            rds := [], capBytes := hs.capBytes,
            hNode := hs.hNode, hj := hs.hj, hOpens := ho',
            hRds := by simpa [ns', hrds0] using hs.hRds, hRdsLen := fun _ hp => (by cases hp),
            hWidths := by
              rw [nReads4_append, show nReads4 [Ev.query _] = 0 from rfl, add_zero]
              simpa [hrds0, rdWidths4Item] using hs.hWidths,
            hCapsLen := hs.hCapsLen,
            hCommits := by rw [commits_append_query]; exact hs.hCommits,
            hCapEq := fun idx hidx => by rw [commits_append_query]; exact hs.hCapEq idx hidx,
            hEvAcc := by
              have hE0 := hs.hEvAcc
              rw [hrds0] at hE0; simp only [List.map_nil, List.append_nil] at hE0
              simp only [ns', List.map_nil, List.append_nil, List.reverse_cons]
              exact forall₂_snoc4 hE0 rfl,
            hReplay := hrep0 }⟩
        | ret _ | fail | read _ | sample _ | grind _ _ | commit _ _ _ =>
          rw [hp] at hrep0; simp [Lvm6.V.replayP, NV4.val] at hrep0
      · simp [OProg.runLog] at hrun

private theorem walk4_walkSim {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (levs : List Lev4)
    (hlevs : ∀ l ∈ levs, l.lv = capLog4 ∧ (l.ht = 22 ∨ l.ht = 20) ∧ 0 < l.leafB ∧ 8 * (l.leafB / 8) = l.leafB)
    {b : ℕ} {x : Hdr4} :
    ∀ (sched : List Item4) (bufEmpty : Bool) (ns : NS4) (k : NS4 → OProg Bool),
      openBufAlignedAux4 sched bufEmpty = true →
      (bufEmpty = true → ns.buf.size = 0) →
      (walk4 π levs sched ns k).runLog L = some true →
      ∃ nsFin trMid, (k nsFin).runLog L = some true ∧
        valsOfNV4 π nsFin.acc = valsOfNV4 π ns.acc ++ trMid ∧
        nsFin.buf.size = 0 ∧
        (WalkSim4W L π b x ns (sched.flatMap rdWidths4Item) trMid → WalkSim4W L π b x nsFin [] [])
  | [], bufEmpty, ns, k, hal, hbuf, hrun => by
    simp only [openBufAlignedAux4] at hal
    exact ⟨ns, [], hrun, by simp, hbuf hal, fun hs => hs⟩
  | it :: rest, bufEmpty, ns, k, hal, hbuf, hrun => by
    unfold walk4 at hrun
    have hopenBuf : ∀ i, it = .open4 i → ns.buf.size = 0 := by
      intro i heq; subst heq; simp only [openBufAlignedAux4, Bool.and_eq_true] at hal; exact hbuf hal.1
    obtain ⟨ns1, tr1, hr1, hv1, hbf1, hbd0, hsim1⟩ :=
      stepItem4_walkSim hb π levs hlevs it ns (rest.flatMap rdWidths4Item) _ hopenBuf hrun
    have hnext : ∃ b1 : Bool, openBufAlignedAux4 rest b1 = true ∧ (b1 = true → ns1.buf.size = 0) := by
      cases it with
      | E _ | K _ => exact ⟨false, hal, fun h => by cases h⟩
      | cap4 _ | open4 _ =>
        simp only [openBufAlignedAux4, Bool.and_eq_true] at hal
        exact ⟨true, hal.2, fun _ => hbf1 trivial⟩
      | G _ | B | pos _ _ => exact ⟨true, hal, fun _ => hbf1 trivial⟩
      | D m =>
        cases m with
        | zero => exact ⟨bufEmpty, hal, fun h => by rw [hbd0 rfl]; exact hbuf h⟩
        | succ _ => exact ⟨true, hal, fun _ => hbf1 trivial⟩
    obtain ⟨b1, hal1, hb1⟩ := hnext
    obtain ⟨nsFin, tr2, hkFin, hv2, hbfFin, hsim2⟩ := walk4_walkSim hb π levs hlevs rest b1 ns1 k hal1 hb1 hr1
    refine ⟨nsFin, tr1 ++ tr2, hkFin, by rw [hv2, hv1, List.append_assoc], hbfFin, fun hs => ?_⟩
    simp only [List.flatMap_cons] at hs
    exact hsim2 (hsim1 tr2 hs)

/-- Concrete proof/log trace correspondence between an accepted `walk4` run and its interactive history `h`. -/
def WalkHist4 (L : Log) (π : Proof) (b : ℕ) (nsFin : NS4) (h : List Ev) : Prop :=
  (∃ e0 e1,
    L.find? (fun e => decide (e.1 = ⟨q0Inner4.toArray⟩)) = some e0 ∧
    L.find? (fun e => decide (e.1 = Lvm.digestBytes e0.2 ++ π.extract 0 (modeHdrLen4 π))) = some e1 ∧
    ∀ k' : NS4 → OProg Bool,
      (walk4 π (if b == 0 then PLeaf4_t8.levels else levsPure4_t7)
        (if b == 0 then schedLeaf4_t8 else schedPure4_t7)
        ⟨modeHdrLen4 π, ByteArray.empty, e1.2, [], [], []⟩ k').runLog L = (k' nsFin).runLog L) ∧
  π.size ≤ nsFin.off ∧
  List.Forall₂ (EvMatchesNV4 π) h nsFin.acc.reverse ∧
  (commits h).length = nsFin.caps.length ∧
  ∀ idx < nsFin.caps.length,
    ∃ co ht lv lb,
      nsFin.caps[idx]? = some (co, ht, lv, lb) ∧
      co + 2048 ≤ π.size ∧
      lv = capLog4 ∧
      (ht = 22 ∨ ht = 20) ∧
      (commits h)[idx]? = some (ht, lb / 8, word4Of L (π.extract co (co + 2048)) ht lb)

private theorem walk4_det {L : Log} (π : ByteArray) (levs : List Lev4) :
    ∀ (sched : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (walk4 π levs sched ns k).runLog L = some true →
      ∃ nsFin, (k nsFin).runLog L = some true ∧
        ∀ k' : NS4 → OProg Bool, (walk4 π levs sched ns k').runLog L = (k' nsFin).runLog L := by
  have hrepRd : ∀ (w m : ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (repStep4 (rdStep4 π w) m ns0 k0).runLog L = some true →
      ∃ ns', (k0 ns').runLog L = some true ∧
        ∀ k', (repStep4 (rdStep4 π w) m ns0 k').runLog L = (k' ns').runLog L := by
    intro w m; induction m with
    | zero => intro ns0 k0 hr; exact ⟨ns0, hr, fun _ => rfl⟩
    | succ m ih =>
      intro ns0 k0 hr
      unfold repStep4 rdStep4 at hr; split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        obtain ⟨ns', hk', hall⟩ := ih _ k0 hr
        exact ⟨ns', hk', fun k' => by unfold repStep4 rdStep4; rw [if_neg hge]; exact hall k'⟩
  have hdraw : ∀ (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (drawStep4 chk upd ns0 k0).runLog L = some true →
      ∃ ns', (k0 ns').runLog L = some true ∧
        ∀ k', (drawStep4 chk upd ns0 k').runLog L = (k' ns').runLog L := by
    intro chk upd ns0 k0 hr
    unfold drawStep4 at hr; split at hr
    · rename_i hcap
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns0.st ++ ns0.buf)) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr; simp only [Option.bind_some] at hr
        split at hr
        · rename_i hchk
          exact ⟨_, hr, fun k' => by unfold drawStep4; rw [if_pos hcap]; simp [OProg.runLog, hf, hchk]⟩
        · simp [OProg.runLog] at hr
    · simp [OProg.runLog] at hr
  have hrepDraw : ∀ (m : ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (repStep4 (drawStep4 tt keepPs) m ns0 k0).runLog L = some true →
      ∃ ns', (k0 ns').runLog L = some true ∧
        ∀ k', (repStep4 (drawStep4 tt keepPs) m ns0 k').runLog L = (k' ns').runLog L := by
    intro m; induction m with
    | zero => intro ns0 k0 hr; exact ⟨ns0, hr, fun _ => rfl⟩
    | succ m ih =>
      intro ns0 k0 hr
      obtain ⟨ns1, hr1, hall1⟩ := hdraw tt keepPs ns0 _ hr
      obtain ⟨ns', hk', hall2⟩ := ih ns1 k0 hr1
      exact ⟨ns', hk', fun k' => (hall1 _).trans (hall2 k')⟩
  have hposRest : ∀ (ht : ℕ) (cs : List ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (posRest4 π ht cs ns0 k0).runLog L = some true →
      ∃ ns', (k0 ns').runLog L = some true ∧
        ∀ k', (posRest4 π ht cs ns0 k').runLog L = (k' ns').runLog L := by
    intro ht cs; induction cs with
    | nil => intro ns0 k0 hr; exact ⟨ns0, hr, fun _ => rfl⟩
    | cons c ctl ih =>
      intro ns0 k0 hr
      unfold posRest4 at hr; split at hr
      · rename_i hcap
        simp only [OProg.runLog] at hr
        cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns0.st ++ ns0.buf)) with
        | none => simp [hf] at hr
        | some e =>
          rw [hf] at hr; simp only [Option.bind_some] at hr
          obtain ⟨ns', hk', hall⟩ := ih _ k0 hr
          exact ⟨ns', hk', fun k' => by unfold posRest4; rw [if_pos hcap]; simp only [OProg.runLog, hf, Option.bind_some]; exact hall k'⟩
      · simp [OProg.runLog] at hr
  have hstep : ∀ (it : Item4) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (stepItem4 π levs it ns0 k0).runLog L = some true →
      ∃ ns', (k0 ns').runLog L = some true ∧
        ∀ k', (stepItem4 π levs it ns0 k').runLog L = (k' ns').runLog L := by
    intro it ns0 k0 hr
    cases it with
    | E m => exact hrepRd 16 m ns0 k0 hr
    | K m => exact hrepRd 8 m ns0 k0 hr
    | D m => exact hrepDraw m ns0 k0 hr
    | B => exact hdraw tt keepPs ns0 k0 hr
    | G g =>
      unfold stepItem4 at hr; dsimp only at hr; unfold rdStep4 at hr; split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        obtain ⟨ns', hk', hall⟩ := hdraw (Lvm6.V.pw g) keepPs _ k0 hr
        exact ⟨ns', hk', fun k' => by unfold stepItem4; dsimp only; unfold rdStep4; rw [if_neg hge]; exact hall k'⟩
    | pos i g =>
      unfold stepItem4 at hr; dsimp only at hr; unfold rdStep4 at hr; split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        set l := levs.getD i default
        obtain ⟨ns1, hr1, hall1⟩ := hdraw (Lvm6.V.pw g) (addPs l.ht ((cnts4 l).headD 0))
          { ns0 with ps := [], off := ns0.off + 8, buf := ns0.buf ++ π.extract ns0.off (ns0.off + 8), acc := .rd ns0.off 8 :: ns0.acc } _ hr
        obtain ⟨ns', hk', hall2⟩ := hposRest l.ht (cnts4 l).tail ns1 k0 hr1
        exact ⟨ns', hk', fun k' => by unfold stepItem4; dsimp only; unfold rdStep4; rw [if_neg hge]; exact (hall1 _).trans (hall2 k')⟩
    | cap4 i =>
      unfold stepItem4 at hr; dsimp only at hr; split at hr
      · simp [OProg.runLog] at hr
      · rename_i hne
        obtain ⟨st', hk', hall⟩ := absorbCapChunks4_det π capChunkCount4 ns0.st ns0.off _ hr
        exact ⟨_, hk', fun k' => by unfold stepItem4; dsimp only; rw [if_neg hne]; exact hall _⟩
    | open4 i =>
      unfold stepItem4 at hr; dsimp only at hr
      cases hc : ns0.caps[i]? with
      | none => rw [hc] at hr; simp [OProg.runLog] at hr
      | some cap =>
        rcases cap with ⟨co, ht, lv, lb⟩
        rw [hc] at hr; dsimp only at hr; split at hr
        · rename_i hok
          obtain ⟨hps, rfl, rfl, rfl⟩ := hok
          obtain ⟨off', os, hk', hall⟩ := openN4W_det π co (levs.getD i default).ht (levs.getD i default).lv
            (levs.getD i default).leafB ns0.ps ns0.off _ hr
          exact ⟨_, hk', fun k' => by unfold stepItem4; dsimp only; rw [hc]; dsimp only; rw [if_pos ⟨hps, rfl, rfl, rfl⟩]; exact hall _⟩
        · simp [OProg.runLog] at hr
  intro sched; induction sched with
  | nil => intro ns k hr; exact ⟨ns, hr, fun _ => rfl⟩
  | cons it rest ih =>
    intro ns k hr
    obtain ⟨ns1, hr1, hall1⟩ := hstep it ns _ hr
    obtain ⟨nsFin, hkFin, hall2⟩ := ih ns1 k hr1
    exact ⟨nsFin, hkFin, fun k' => (hall1 _).trans (hall2 k')⟩

/-- **Rich 4-ary `lv = 6` FS extraction theorem (`μI_inner4_final_rich`)**:
returns `ExtInner4`, `RGInner4` (WHIR descent facts), AND `WalkHist4` (deterministic `walk4` trace +
`EvMatchesNV4` + 4-ary Merkle commitment correspondence) for `Lvm6Inner4X`! -/
theorem μI_inner4_final_rich {fLeaf : Hdr4 → VF4 Bool} {fPure : Bool → Hdr4 → VF4 Bool}
    (hLeaf : StaticOkLeaf4 → StaticOkPure4 → ∀ x, Twin4 Eq (progInner4 inner4Phases 0 x) (fLeaf x))
    (hStep2 : StaticOkLeaf4 → StaticOkPure4 → ∀ x, Twin4 Eq (progInner4 inner4Phases 1 x) (fPure false x))
    (hRec : StaticOkLeaf4 → StaticOkPure4 → ∀ x, Twin4 Eq (progInner4 inner4Phases 2 x) (fPure true x))
    {L : Log} {vk c : Digest} {π : Proof}
    (hb : ¬ FullBad4 L) (hμ : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 (FInner4 fLeaf fPure)) vk c π).runLog L = some true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    ∃ (nsFin : NS4) (h : List Ev),
      ExtInner4 (Lvm.u64At π 8) (hdr4OfProof π) h ∧
      RGInner4 (Lvm.u64At π 8) h ∧
      WalkHist4 L π (Lvm.u64At π 8) nsFin h := by
  obtain ⟨h16, hsz, hhdr, hmode, hgd⟩ := VInner4Fast_guardGate_accept hacc
  obtain ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hgd
  refine ⟨hSL, hSP, hhdr, hmode, ?_⟩
  have hsumLt : sumT4 hSL hSP L < 1 := by
    unfold μI_inner4 at hμ
    rw [ite_eq_right hb, dif_pos ⟨hSL, hSP⟩] at hμ
    exact hμ
  unfold VInner4Fast at hacc; dsimp only at hacc
  have hmlEq : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
  rw [ite_eq_right (Nat.not_lt.mpr h16), hmlEq, ite_eq_right (Nat.not_lt.mpr hsz), hhdr] at hacc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OProg.runLog] at hacc
  cases hq0 : L.find? (fun e => decide (e.1 = ⟨q0Inner4.toArray⟩)) with
  | none => rw [hq0] at hacc; simp at hacc
  | some e0 =>
    rw [hq0] at hacc; simp only [Option.bind_some] at hacc
    cases hst : L.find? (fun e => decide (e.1 = Lvm.digestBytes e0.2 ++ π.extract 0 (modeHdrLen4 π))) with
    | none => rw [hst] at hacc; simp at hacc
    | some e1 =>
      rw [hst] at hacc; simp only [Option.bind_some] at hacc
      obtain ⟨i0, hi0lt, hi0get, hi0p⟩ := find_index_of_find?_some hq0
      obtain ⟨j0, hj0lt, hj0get, hj0p⟩ := find_index_of_find?_some hst
      have he0 : e0.1 = ⟨q0Inner4.toArray⟩ := by simpa using hi0p
      have he1 : e1.1 = Lvm.digestBytes e0.2 ++ π.extract 0 (modeHdrLen4 π) := by simpa using hj0p
      rcases e0 with ⟨q0e, a0⟩; rcases e1 with ⟨q1e, st0⟩; simp only at he0 he1; subst he0; subst he1
      have hhdrSz : (π.extract 0 (modeHdrLen4 π)).size = modeHdrLen4 π := by rw [ByteArray.size_extract]; omega
      have hq1sz : (Lvm.digestBytes a0 ++ π.extract 0 (modeHdrLen4 π)).size ≤ queryCap := by
        rw [ByteArray.size_append, digestBytes_size, hhdrSz]
        unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
      have hq1lo : 32 ≤ (Lvm.digestBytes a0 ++ π.extract 0 (modeHdrLen4 π)).size := by
        rw [ByteArray.size_append, digestBytes_size]; omega
      have hin0 : InWins4 a0 (Lvm.digestBytes a0 ++ π.extract 0 (modeHdrLen4 π)) := by
        have h0 := inWins4_fs_state hq1lo hq1sz
        rwa [win_digestBytes_append] at h0
      have hi0j0 : i0 < j0 := idx_lt_of_inWins4 hb hi0get hj0get hin0
      have hmlGe16 : 16 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split <;> omega
      have hbHdr : Lvm.u64At (π.extract 0 (modeHdrLen4 π)) 8 = Lvm.u64At π 8 := by
        unfold Lvm.u64At
        have hget : ∀ k < 8, (π.extract 0 (modeHdrLen4 π)).get! (8 + k) = π.get! (8 + k) := fun k hk => by
          have h1 : 8 + k < π.data.size := by rw [ByteArray.size] at h16; omega
          have h2 : 8 + k < (π.data.extract 0 (modeHdrLen4 π)).size := by
            rw [Array.size_extract]; rw [ByteArray.size] at hsz; omega
          show (π.extract 0 (modeHdrLen4 π)).data[8 + k]! = π.data[8 + k]!
          rw [ByteArray.data_extract, getElem!_pos (π.data.extract 0 (modeHdrLen4 π)) (8 + k) h2,
            getElem!_pos π.data (8 + k) h1, Array.getElem_extract]
          simp
        simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
          hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
      have hmag7 : (π.extract 0 (modeHdrLen4 π)).data.getD 7 0 = 0x02 := by
        have hhh := hhdr
        unfold hdrOkWith4 at hhh
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hhh
        have h7 := hhh.1.1 7 (by decide)
        have hlt7 : 7 < (π.extract 0 (modeHdrLen4 π)).data.size := by
          rw [← ByteArray.size, hhdrSz]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt7, Option.getD_some]
        have hgb : (π.extract 0 (modeHdrLen4 π)).get! 7 = (π.extract 0 (modeHdrLen4 π)).data[7] :=
          getElem!_pos _ 7 hlt7
        rw [← hgb, h7]; decide
      have hValidSeed : ValidSeedHdr4 (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) (hdr4OfProof π) := by
        refine ⟨hmag7, ?_⟩
        unfold hdr4OfProof modeHdrLen4 at *
        rcases hmode with hb0 | hb1 | hb2
        · left
          refine ⟨by rw [hbHdr, hb0], ?_, hb0, ?_⟩
          · rw [hhdrSz]; simp [hb0]
          · simp [hb0]
        · right
          refine ⟨Or.inl (by rw [hbHdr, hb1]), ?_, hbHdr.symm, ?_⟩
          · rw [hhdrSz]; simp [hb1]
          · simp [hb1]
        · right
          refine ⟨Or.inr (by rw [hbHdr, hb2]), ?_, hbHdr.symm, ?_⟩
          · rw [hhdrSz]; simp [hb2]
          · simp [hb2]
      have hN0 : IsNode4 L j0 (.prog (Lvm.u64At π 8) (hdr4OfProof π)
          ⟨progInner4 inner4Phases (Lvm.u64At π 8) (hdr4OfProof π), [], []⟩) :=
        IsNode4.seed hi0j0 hi0get hj0get hq1sz hValidSeed
      have hfinish : ∀ (levs : List Lev4) (sched : List Item4),
          levs = (if Lvm.u64At π 8 == 0 then PLeaf4_t8.levels else levsPure4_t7) →
          sched = (if Lvm.u64At π 8 == 0 then schedLeaf4_t8 else schedPure4_t7) →
          (∀ l ∈ levs, l.lv = capLog4 ∧ (l.ht = 22 ∨ l.ht = 20) ∧ 0 < l.leafB ∧ 8 * (l.leafB / 8) = l.leafB) →
          openBufAlignedAux4 sched true = true →
          rdWidths4 (Lvm.u64At π 8) = sched.flatMap rdWidths4Item →
          (walk4 π levs sched ⟨modeHdrLen4 π, ByteArray.empty, st0, [], [], []⟩
            (fun ns => .ret (guardGate4 (FInner4 fLeaf fPure) π ns.acc && decide (π.size ≤ ns.off)))).runLog L = some true →
          ∃ (nsFin : NS4) (h : List Ev),
            ExtInner4 (Lvm.u64At π 8) (hdr4OfProof π) h ∧
            RGInner4 (Lvm.u64At π 8) h ∧
            WalkHist4 L π (Lvm.u64At π 8) nsFin h := by
        intro levs sched hlevEq hschEq hlevs hal hrd hwalk
        obtain ⟨nsDet, hkDet, hdet⟩ := walk4_det π levs sched ⟨modeHdrLen4 π, ByteArray.empty, st0, [], [], []⟩ _ hwalk
        classical
        have hwalkDet : (walk4 π levs sched ⟨modeHdrLen4 π, ByteArray.empty, st0, [], [], []⟩
            (fun ns => .ret (decide (ns = nsDet)))).runLog L = some true := by
          rw [hdet]; simp [OProg.runLog]
        obtain ⟨nsFin, trMid, hkFinEq, hvFin, hbfFin, hsimFin⟩ :=
          walk4_walkSim hb π levs hlevs sched true ⟨modeHdrLen4 π, ByteArray.empty, st0, [], [], []⟩ _ hal (fun _ => rfl) hwalkDet
        simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hkFinEq
        subst hkFinEq
        simp only [OProg.runLog, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, guardGate4] at hkDet
        have hrep : replay (progInner4 inner4Phases (Lvm.u64At π 8) (hdr4OfProof π)) (valsOfNV4 π nsFin.acc) = true := by
          have hF := hkDet.1.2
          rwa [FInner4_eq_spec (hLeaf hSL hSP) (hStep2 hSL hSP) (hRec hSL hSP)] at hF
        rw [hvFin, valsOfNV4_nil, List.nil_append, Lvm6.V.replay_eq] at hrep
        have hrepP : replayP (progInner4 inner4Phases (Lvm.u64At π 8) (hdr4OfProof π)) trMid = some (true, []) := by
          cases hrp : replayP (progInner4 inner4Phases (Lvm.u64At π 8) (hdr4OfProof π)) trMid with
          | none => rw [hrp] at hrep; simp at hrep
          | some pr =>
            rw [hrp] at hrep
            rcases pr with ⟨ok, rst⟩
            cases rst with
            | cons _ _ => simp at hrep
            | nil => simp at hrep; subst hrep; rfl
        have hsim0 : WalkSim4W L π (Lvm.u64At π 8) (hdr4OfProof π)
            ⟨modeHdrLen4 π, ByteArray.empty, st0, [], [], []⟩ (sched.flatMap rdWidths4Item) trMid := ⟨{
          j := j0, s := ⟨progInner4 inner4Phases (Lvm.u64At π 8) (hdr4OfProof π), [], []⟩,
          h_cur := [], p_cur := progInner4 inner4Phases (Lvm.u64At π 8) (hdr4OfProof π),
          rds := [], capBytes := [], hNode := hN0, hj := ⟨_, hj0get⟩,
          hOpens := Relation.ReflTransGen.refl, hRds := rfl, hRdsLen := fun _ h => (by cases h),
          hWidths := by simpa [nReads4] using hrd,
          hCapsLen := rfl, hCommits := rfl, hCapEq := fun _ h => by simp at h,
          hEvAcc := List.Forall₂.nil,
          hReplay := hrepP }⟩
        obtain ⟨hsF⟩ := hsimFin hsim0
        have hrdsF : hsF.rds = [] := rds_nil_of_buf_zero hsF hbfFin
        have hrepF := hsF.hReplay
        rw [hrdsF] at hrepF; simp only [List.map_nil, List.nil_append] at hrepF
        cases hpF : hsF.p_cur with
        | ret ok =>
          rw [hpF] at hrepF; simp only [Lvm6.V.replayP, Option.some.injEq, Prod.mk.injEq] at hrepF
          obtain ⟨rfl, _⟩ := hrepF
          obtain ⟨hExt, hRG⟩ := extInner4Rich_of_node_ret hSL hSP hb hsumLt hsF.hNode
            ⟨hpF ▸ hsF.hOpens, fun _ _ _ h => by cases h⟩
          have hEvF : List.Forall₂ (EvMatchesNV4 π) hsF.h_cur nsFin.acc.reverse := by
            have h0 := hsF.hEvAcc; rw [hrdsF] at h0; simpa using h0
          refine ⟨nsFin, hsF.h_cur, hExt, hRG,
            ⟨⟨⟨⟨q0Inner4.toArray⟩, a0⟩, ⟨Lvm.digestBytes a0 ++ π.extract 0 (modeHdrLen4 π), st0⟩,
              hq0, hst, by rw [← hlevEq, ← hschEq]; exact hdet⟩,
             hkDet.2, hEvF, hsF.hCommits, fun idx hidx => ?_⟩⟩
          obtain ⟨co, ht, lv, lb, cb, h1, _, h3, h4, h5, h6, h7⟩ := hsF.hCapEq idx hidx
          exact ⟨co, ht, lv, lb, h1, h3, h5, h6, h4 ▸ h7⟩
        | fail | read _ | sample _ | grind _ _ | commit _ _ _ | query _ _ _ =>
          rw [hpF] at hrepF; simp [Lvm6.V.replayP] at hrepF
      rcases hmode with hb0 | hb1 | hb2
      · have h0 : (Lvm.u64At π 8 == 0) = true := by simp [hb0]
        rw [ite_eq_left h0] at hacc
        exact hfinish PLeaf4_t8.levels schedLeaf4_t8 (by simp [h0]) (by simp [h0])
          (fun l hl => by simp [PLeaf4_t8] at hl; rcases hl with rfl | rfl <;> decide)
          openBufAligned_leaf4 (by simp [rdWidths4, hb0]) hacc
      · have h0 : (Lvm.u64At π 8 == 0) = false := by simp [hb1]
        have h12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true := by simp [hb1]
        rw [ite_eq_right (by simp [h0]), ite_eq_left h12] at hacc
        exact hfinish levsPure4_t7 schedPure4_t7 (by simp [h0]) (by simp [h0])
          (fun l hl => by simp [levsPure4_t7] at hl; rcases hl with rfl | rfl <;> decide)
          openBufAligned_pure4 (by simp [rdWidths4, hb1]) hacc
      · have h0 : (Lvm.u64At π 8 == 0) = false := by simp [hb2]
        have h12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true := by simp [hb2]
        rw [ite_eq_right (by simp [h0]), ite_eq_left h12] at hacc
        exact hfinish levsPure4_t7 schedPure4_t7 (by simp [h0]) (by simp [h0])
          (fun l hl => by simp [levsPure4_t7] at hl; rcases hl with rfl | rfl <;> decide)
          openBufAligned_pure4 (by simp [rdWidths4, hb2]) hacc

/-- **Top-level 4-ary `lv = 6` FS extraction theorem (`μI_inner4_final`)**:
on any collision-free log (`¬ FullBad4 L`) with `μI_inner4 L < 1`, if `VInner4Fast (guardGate4 (FInner4 fLeaf fPure))`
accepts `(c, π)` (for any twins `(fLeaf, fPure)` of `progInner4 inner4Phases`), then there exists a history `h`
satisfying **`ExtInner4 (Lvm.u64At π 8) (hdr4OfProof π) h`**! -/
theorem μI_inner4_final {fLeaf : Hdr4 → VF4 Bool} {fPure : Bool → Hdr4 → VF4 Bool}
    (hLeaf : StaticOkLeaf4 → StaticOkPure4 → ∀ x, Twin4 Eq (progInner4 inner4Phases 0 x) (fLeaf x))
    (hStep2 : StaticOkLeaf4 → StaticOkPure4 → ∀ x, Twin4 Eq (progInner4 inner4Phases 1 x) (fPure false x))
    (hRec : StaticOkLeaf4 → StaticOkPure4 → ∀ x, Twin4 Eq (progInner4 inner4Phases 2 x) (fPure true x))
    {L : Log} {vk c : Digest} {π : Proof}
    (hb : ¬ FullBad4 L) (hμ : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 (FInner4 fLeaf fPure)) vk c π).runLog L = some true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    ∃ h : List Ev, ExtInner4 (Lvm.u64At π 8) (hdr4OfProof π) h := by
  obtain ⟨h1, h2, h3, h4, _, h, hExt, _, _⟩ := μI_inner4_final_rich hLeaf hStep2 hRec hb hμ hacc
  exact ⟨h1, h2, h3, h4, h, hExt⟩

/-! ## 6. Concrete Fast Executable Verifier Twins (`fLeaf4Concrete`, `fPure4Concrete`) & `Twin4 Eq` -/

open Lvm (FE2 FK)
open Lvm6.V (VF TwinF TwinP Twin tw_pure tw_bind tw_bindR tw_bindG twP_bind twP_pure tw_guard tw_guardG
  tw_require tw_e2Read tw_e2Reads tw_e2Sample tw_e2Samples tw_sumcheck tw_sumcheckPlain tw_sumcheckPlainL
  tw_packRoundsN tw_gPoint tw_treeProg tw_sep tw_draws tw_grp tw_commit twin_query tw_rounds tw_sumP
  tw_skipRead twin_samples fRead fReadF fE2Reads fE2Sample fE2Samples fSumcheck fPackRoundsN fGPoint
  fTreeProg fSep fDraws fGrp fCommit fQuery fRounds fSumP fSamples
  FClaim SliceF LClaim HeadOutF EndOutF TreeOutF RndF RowsF WRep KClaimF
  pcF pcF_dec pcDec batchF batchF_dec ringOfF ringOfF_dec powHead powHead_iff ansAt decAns map_fe2OfAns
  eqPtF toE2_eqPtF eqLF toE2_eqLF colLF toE2_colLF mleLF toE2_mleLF psum toE2_psum nwF nwF_spec kOfNat
  toBF64_kOfNat highEvalF highEval_eq fpolyEvalF fpolyEval_eq foldRowF foldRowE_eq valAtF valsE_eq
  fvE_eq domE_eq rowWordF toBF64_rowWordF laneF laneVal_eq posNF posListF posE2_val
  foldsCF foldsC_eq alphasF alphasE_map alphasE wFolds_val MA_le WR
  virtF toE2_virtF wBatchF toE2_wBatchF wGF toE2_wGF lineF map_lineF hEvalF toE2_hEvalF yOwnF toE2_yOwnF
  toE2_regSumW toE2_algebraMap toE2_add' toE2_mul' toE2_sub' toE2_one' toE2_zero' toE2_getD toE2_sum
  toE2_sumF toE2_eqAtF toE2_dot toE2_ofK' toE2_rc toE2_eq_iff toE2_arr_getD toE2_optGetD
  coe_tE tE map_bitsF firstWArr firstWArr_dec toKF toKF_dec laneWA map_laneWA z6 z6_length z6_eq
  map_eqKernelAF dot_weightedRef batchWF_outer scD l2D l3D coreD spD)

/-! ### 6a. `NV4` <-> `NV` Lifting (`nv4ToNV`, `ofVF`, `twin4_of_twinF`) -/

/-- Lift a 4-ary `NV4` transcript entry to a standard `Lvm6.V.NV` entry with identical `Val` projection. -/
def nv4ToNV : NV4 → Lvm6.V.NV
  | .rd o w => .rd o w
  | .draw a => .draw a
  | .cap4 _ _ ht leafB => .cap ht (leafB / 8)
  | .rows4 i ps leafB os => .rows i ps (leafB / 8) (leafB / 8) leafB os

theorem nv4ToNV_val (π : ByteArray) (e : NV4) :
    Lvm6.V.NV.val π (nv4ToNV e) = NV4.val π e := by
  cases e <;> rfl

theorem replayP_suffix {α : Type} (p : VerifierProgram α) :
    ∀ (tr : List Val) {a : α} {r : List Val}, replayP p tr = some (a, r) → r <:+ tr := by
  induction p with
  | ret _ =>
    intro tr _ _ h
    simp only [Lvm6.V.replayP, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | fail => intro tr _ _ h; cases tr <;> simp [Lvm6.V.replayP] at h
  | read k ih =>
    intro tr a r h; cases tr with
    | nil => simp [Lvm6.V.replayP] at h
    | cons v tr' =>
      cases v with
      | e x => simp only [Lvm6.V.replayP] at h; exact (ih x tr' h).trans (List.suffix_cons _ _)
      | c _ | cap _ _ | rows _ _ _ => simp [Lvm6.V.replayP] at h
  | sample k ih =>
    intro tr a r h; cases tr with
    | nil => simp [Lvm6.V.replayP] at h
    | cons v tr' =>
      cases v with
      | c x => simp only [Lvm6.V.replayP] at h; exact (ih x tr' h).trans (List.suffix_cons _ _)
      | e _ | cap _ _ | rows _ _ _ => simp [Lvm6.V.replayP] at h
  | grind _ _ => intro tr _ _ h; cases tr <;> simp [Lvm6.V.replayP] at h
  | commit _ _ k ih =>
    intro tr a r h; cases tr with
    | nil => simp [Lvm6.V.replayP] at h
    | cons v tr' =>
      cases v with
      | cap ht' wd' =>
        simp only [Lvm6.V.replayP] at h
        split_ifs at h
        exact (ih tr' h).trans (List.suffix_cons _ _)
      | e _ | c _ | rows _ _ _ => simp [Lvm6.V.replayP] at h
  | query _ _ k ih =>
    intro tr a r h; cases tr with
    | nil => simp [Lvm6.V.replayP] at h
    | cons v tr' =>
      cases v with
      | rows i' ps' rs' =>
        simp only [Lvm6.V.replayP] at h
        split_ifs at h
        exact (ih rs' tr' h).trans (List.suffix_cons _ _)
      | e _ | c _ | cap _ _ => simp [Lvm6.V.replayP] at h

/-- Lift any `Lvm6.V.VF β` twin to a `VF4 β` twin (called once at the top level of `fLeaf4Concrete` / `fPure4Concrete`). -/
def ofVF {β : Type} (fp : VF β) : VF4 β := fun π tr =>
  (fp π (tr.map nv4ToNV)).map fun res => (res.1, tr.drop (tr.length - res.2.length))

theorem twin4_of_twinF {α : Type} {p : VerifierProgram α} {fp : VF α}
    (ht : TwinF id p fp) : Twin4 Eq p (ofVF fp) := by
  intro π tr
  have hmap : (tr.map nv4ToNV).map (Lvm6.V.NV.val π) = tr.map (NV4.val π) := by
    rw [List.map_map]; refine List.map_congr_left fun e _ => nv4ToNV_val π e
  have h1 := ht π (tr.map nv4ToNV)
  rw [hmap] at h1
  unfold ofVF
  cases hre : replayP p (tr.map (NV4.val π)) <;> cases hfe : fp π (tr.map nv4ToNV)
  · trivial
  · rw [hre, hfe] at h1; cases h1
  · rw [hre, hfe] at h1; cases h1
  · rename_i r1 r2
    rw [hre, hfe] at h1
    cases h1 with
    | some hrel =>
      obtain ⟨hval, hrest⟩ := hrel
      simp only [Option.map_some, id_eq] at hval ⊢
      refine ⟨hval.symm, ?_⟩
      obtain ⟨pre, hpre⟩ := replayP_suffix p _ hre
      have hlen : r1.2.length = r2.2.length := by rw [hrest, List.length_map]
      have hpreLen : pre.length = tr.length - r2.2.length := by
        have h1 := congrArg List.length hpre
        rw [List.length_append, List.length_map, hlen] at h1; omega
      have hdrop : r1.2 = (tr.map (NV4.val π)).drop (tr.length - r2.2.length) := by
        rw [← hpre, List.drop_left' hpreLen]
      rw [hdrop, List.map_drop]

/-! ### 6b. Fast 2-OOD Commit Twin (`fCommit4`, `tw_commit4`) -/

private theorem drawsE2_eq_drawN : ∀ n, Lvm6.drawsE2 n = Lvm6.drawN n (fun cs => VerifierProgram.ret (cs.map e2OfE))
  | 0 => rfl
  | n + 1 => by
    unfold Lvm6.drawsE2 Lvm6.drawN
    simp only [Bind.bind, Pure.pure, VerifierProgram.sampleChallenge, VerifierProgram.bind]
    congr 1; funext c
    rw [drawsE2_eq_drawN n]
    have hbind : ∀ (m : ℕ) (f : List E → VerifierProgram (List E2)) (g : List E2 → VerifierProgram (List E2)),
        (Lvm6.drawN m f).bind g = Lvm6.drawN m (fun cs => (f cs).bind g) := by
      intro m
      induction m with
      | zero => intro f g; rfl
      | succ m ih => intro f g; unfold Lvm6.drawN; simp only [VerifierProgram.bind]; congr 1; funext x; exact ih _ _
    exact hbind n _ _

private theorem draws4E2_eq_drawsE2 (k : ℕ) : draws4E2 k = Lvm6.drawsE2 (k + 1) := by
  rw [draws4E2_eq_drawN, drawsE2_eq_drawN]

private theorem fDraws_len : ∀ n π tr res, fDraws n π tr = some res → res.1.length = n
  | 0, _, _, _, h => by simp [fDraws, Lvm6.V.VF.pure] at h; rw [← h]; rfl
  | n + 1, π, tr, res, h => by
    simp only [fDraws, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, _, r2, h2, h3⟩ := h
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at h3
    rw [← h3]; simp [fDraws_len n π r1.2 r2 h2]

private theorem twP_draws (n : ℕ) : TwinP (fun v => v.length = n) (List.map FE2.toE2) (Lvm6.drawsE2 n) (fDraws n) :=
  fun π tr => by
    have h := tw_draws n π tr
    cases hf : fDraws n π tr with
    | none =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => exact Option.Rel.none
      | some _ => rw [hr] at h; cases h
    | some r =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        cases h with
        | some hrel => exact Option.Rel.some ⟨⟨hrel.1, fDraws_len n π tr r hf⟩, hrel.2⟩

/-- Fast 2-OOD level-0 commit (`commit4 wd`). -/
def fCommit4 (wd : ℕ) : VF (List FClaim) :=
  Lvm6.V.VF.bind (fCommit 22 wd) fun _ =>
  Lvm6.V.VF.bind (fDraws 42) fun zv =>
  Lvm6.V.VF.bind fReadF fun y1 =>
  Lvm6.V.VF.bind fReadF fun y2 =>
  Lvm6.V.VF.pure [pcF (zv.take 21, y1), pcF (zv.drop 21, y2)]

theorem twP_commit4 (wd : ℕ) :
    TwinP (fun cs => ∀ c ∈ cs, c.dec.Multiaffine 21) (List.map FClaim.dec) (commit4 wd) (fCommit4 wd) := by
  unfold commit4 fCommit4
  rw [draws4E2_eq_drawsE2]
  refine tw_bindG (tw_commit 22 wd) fun _ => ?_
  refine twP_bind (twP_draws 42) fun zv hzv => ?_
  refine tw_bindG tw_e2Read fun y1 => tw_bindG tw_e2Read fun y2 => ?_
  refine twP_pure ?_ ?_
  · simp only [List.map_cons, List.map_nil, pcF_dec, pcDec, List.map_take, List.map_drop]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [pcF_dec]; exact multiaffine_eqPt21 _ (by simp [hzv]) _
    · rw [pcF_dec]; exact multiaffine_eqPt21 _ (by simp [hzv]) _

/-! ### 6c. Fast `Leaf4` Tree Phase Twin (`fTree4Leaf`, `twP_tree4Leaf`) -/

/-- The 12 21-variable column `FClaim`s matching `treeCols4` in `FE2`. -/
def treeCols4F (h : Digest) (out : TreeOutF) : List FClaim :=
  ((List.range 4).map fun m => pcF (out.ρ ++ [0] ++ bitsF m 3,
      out.dd.getD m 0 + eqAtF out.ρ 0 * algebraMap K FE2 (out.δ.getD m 0))) ++
  ((List.range 4).map fun m => pcF (out.ρ ++ [0] ++ bitsF (4 + m) 3, out.dd.getD (4 + m) 0)) ++
  ((List.range 4).map fun m => pcF (bitsF 0 18 ++ bitsF (4 + m) 3, algebraMap K FE2 (K.ofLane (dLane h m))))

theorem treeCols4F_dec (h : Digest) (out : TreeOutF) :
    (treeCols4F h out).map FClaim.dec = treeCols4 h out.dec := by
  have hA : ∀ k : K, tE (algebraMap K FE2 k) = algebraMap K E2 k := toE2_algebraMap
  simp only [treeCols4F, treeCols4, TreeOutF.dec, List.map_append, List.map_map, Function.comp_def,
    pcF_dec, pcDec, List.map_cons, List.map_nil, ← coe_tE, map_add, map_mul, map_zero,
    Lvm6.V.map_eqAtF, Lvm6.V.map_getD, map_bitsF tE, hA, kF]

/-- Fast `Leaf4` tree phase (`tree4Leaf x`). -/
def fTree4Leaf (x : Hdr4) : VF (SliceF × List FClaim) :=
  Lvm6.V.VF.bind (fTreeProg 18) fun out =>
  Lvm6.V.VF.pure (⟨out.en.pt.take 21, out.en.s⟩, treeCols4F x.h out)

private theorem fSumcheck_len (g : ℕ) (count : ℕ) :
    ∀ (rs : List (Option FE2)) (claim : FE2) π tr res, fSumcheck g claim count rs π tr = some res →
      res.1.1.length = rs.length
  | [], _, _, _, _, h => by simp [fSumcheck, Lvm6.V.VF.pure] at h; rw [← h]; rfl
  | _ :: rs, _, π, tr, res, h => by
    simp only [fSumcheck, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, _, r2, _, r3, h3, h4⟩ := h
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at h4
    rw [← h4]; simp [fSumcheck_len g count rs _ π r2.2 r3 h3]

private theorem fPackRoundsN_len (g : ℕ) :
    ∀ (rs : List FE2) (v : FE2) π tr res, fPackRoundsN g rs v π tr = some res → res.1.2.length = rs.length
  | [], _, _, _, _, h => by simp [fPackRoundsN, Lvm6.V.VF.pure] at h; rw [← h]
  | _ :: rs, _, π, tr, res, h => by
    simp only [fPackRoundsN, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, _, r2, _, r3, h3, h4⟩ := h
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at h4
    rw [← h4]; simp [fPackRoundsN_len g rs _ π r2.2 r3 h3]

private theorem fDDraws_len : ∀ n π tr res, Lvm6.V.fDDraws n π tr = some res → res.1.length = n
  | 0, _, _, _, h => by simp [Lvm6.V.fDDraws, Lvm6.V.VF.pure] at h; rw [← h]; rfl
  | n + 1, π, tr, res, h => by
    simp only [Lvm6.V.fDDraws, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, _, r2, h2, h3⟩ := h
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at h3
    rw [← h3]; simp [fDDraws_len n π r1.2 r2 h2]

private theorem fGPoint_len (g n : ℕ) (π tr res) (h : fGPoint g n π tr = some res) : res.1.length = n + 1 := by
  simp only [fGPoint, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
  obtain ⟨r1, _, r2, h2, h3⟩ := h
  simp only [Lvm6.V.VF.pure, Option.some.injEq] at h3
  rw [← h3]; simp [fDDraws_len n π r1.2 r2 h2]

private theorem fE2Samples_len (g : ℕ) : ∀ n π tr res, fE2Samples g n π tr = some res → res.1.length = n
  | 0, _, _, _, h => by simp [fE2Samples, Lvm6.V.VF.pure] at h; rw [← h]; rfl
  | n + 1, π, tr, res, h => by
    simp only [fE2Samples, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, _, r2, h2, h3⟩ := h
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at h3
    rw [← h3]; simp [fE2Samples_len g n π r1.2 r2 h2]

private theorem fLayers_pt_len (κ : ℕ) : ∀ (steps : List ℕ) (c : LClaim) π tr res,
    Lvm6.V.fLayers κ steps c π tr = some res → res.1.point.length = c.point.length
  | [], _, _, _, _, h => by simp [Lvm6.V.fLayers, Lvm6.V.VF.pure] at h; rw [← h]
  | step :: steps, c, π, tr, res, h => by
    simp only [Lvm6.V.fLayers, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    have hlen1 : r1.1.point.length = c.point.length := by
      simp only [Lvm6.V.fLayer, Lvm6.V.VF.bind, Lvm6.V.VF.guard, Option.bind_eq_some_iff] at h1
      obtain ⟨_, _, h1⟩ := h1
      split_ifs at h1
      simp only [Option.bind_eq_some_iff] at h1
      obtain ⟨_, _, vp, hvp, _, _, htl⟩ := h1
      simp only [Lvm6.V.fLayerTail, Lvm6.V.VF.bind, Lvm6.V.VF.guard, Option.bind_eq_some_iff] at htl
      obtain ⟨_, _, htl⟩ := htl
      split_ifs at htl
      simp only [Option.bind_eq_some_iff] at htl
      obtain ⟨_, _, hfin⟩ := htl
      simp only [Lvm6.V.VF.pure, Option.some.injEq] at hfin
      rw [← hfin]; exact fPackRoundsN_len _ _ _ _ _ _ hvp
    exact (fLayers_pt_len κ steps r1.1 π r1.2 res h2).trans hlen1

private theorem fTreeProg18_lens (π tr res) (h : fTreeProg 18 π tr = some res) :
    res.1.ρ.length = 17 ∧ res.1.en.pt.length = 22 := by
  simp only [fTreeProg, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ρ, hρ, _, _, _, _, _, _, hd, hhd, en, hen, hfin⟩ := h
  simp only [Lvm6.V.VF.pure, Option.some.injEq] at hfin
  rw [← hfin]
  have hρl : ρ.1.length = 17 := fGPoint_len _ 16 _ _ _ hρ
  have hhdPt : hd.1.claim.point.length = 14 := by
    simp only [Lvm6.V.fKHead6, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at hhd
    obtain ⟨_, _, cl, hcl, hf⟩ := hhd
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at hf
    rw [← hf]
    have := fLayers_pt_len 18 _ _ _ _ _ hcl
    simpa [Lvm6.V.fFirst, hρl] using this
  have henPt : en.1.pt.length = 22 := by
    simp only [Lvm6.V.fTreeEnd6, Lvm6.V.VF.bind, Lvm6.V.VF.guard, Option.bind_eq_some_iff] at hen
    obtain ⟨lv, hlv, _, _, hen⟩ := hen
    split_ifs at hen
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at hen
    have hlv8 : lv.1.1.length = 8 := by simpa using fSumcheck_len _ _ _ _ _ _ _ hlv
    rw [← hen]; simp [hlv8, Lvm6.V.toKF, hhdPt]
  exact ⟨hρl, henPt⟩

theorem twP_tree4Leaf (x : Hdr4) :
    TwinP (fun r => r.1.pt.length = 21 ∧ ∀ c ∈ r.2, c.dec.Multiaffine 21)
      (fun r => (r.1.dec, r.2.map FClaim.dec)) (tree4Leaf x) (fTree4Leaf x) := by
  unfold tree4Leaf fTree4Leaf
  have htw : TwinP (fun o : TreeOutF => o.ρ.length = 17 ∧ o.en.pt.length = 22)
      TreeOutF.dec (Lvm6.K.treeProg 18) (fTreeProg 18) := fun π tr => by
    have h := tw_treeProg 18 π tr
    cases hf : fTreeProg 18 π tr with
    | none =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => exact Option.Rel.none
      | some _ => rw [hr] at h; cases h
    | some r =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        cases h with
        | some hrel => exact Option.Rel.some ⟨⟨hrel.1, fTreeProg18_lens π tr r hf⟩, hrel.2⟩
  refine twP_bind htw fun out hout => twP_pure ?_ ?_
  · simp only [SliceF.dec, TreeOutF.dec, Lvm6.V.EndOutF.dec, List.map_take, treeCols4F_dec]
  · refine ⟨by simp [hout.2], fun c hc => ?_⟩
    simp only [treeCols4F, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
    · rw [pcF_dec]; exact multiaffine_eqPt21 _ (by simp [hout.1]) _
    · rw [pcF_dec]; exact multiaffine_eqPt21 _ (by simp [hout.1]) _
    · rw [pcF_dec]; exact multiaffine_eqPt21 _ (by simp) _

/-! ### 6d. Fast `Pure4` `S = 3, D = 8` Sponge + 2-Half Link Twin (`fSponge4Pure`, `twP_sponge4Pure`) -/

private theorem map_iotaGD8 {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGD8 h step point rc) = iotaGD8 h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGD8, Lvm6.V.map_sumF, List.map_map, Function.comp_def, map_mul, Lvm6.V.map_getD,
    ← List.map_drop, ← Lvm6.V.map_eqKernelF]

/-- Fast unpacked `S = 3, D = 8` layer tail (identical to `layerTailB` in `FE2`). -/
def fLayerTailD8 (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  Lvm6.V.VF.bind (fE2Reads 3) fun t =>
  Lvm6.V.VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  Lvm6.V.VF.bind (fE2Sample gC2) fun beta =>
  Lvm6.V.VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

private theorem tw_layerTailD8 (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (Lvm6.KB.layerTailB c.dec (point.map FE2.toE2) (scD lv)) (fLayerTailD8 c point lv) := by
  unfold Lvm6.KB.layerTailB fLayerTailD8
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
    rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_add, map_mul, map_one, Lvm6.V.map_getD, map_eqKernelAF, LClaim.dec,
      scD, List.map_take, List.map_drop]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, Lvm6.V.WRep.dec, scD, toE2_add', toE2_mul', toE2_getD, List.map_nil]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]

/-- Fast unpacked `S = 3, D = 8` Keccak GKR layer (`layer6D8 h step`). -/
def fLayerD8 (h step : ℕ) (c : LClaim) : VF LClaim :=
  Lvm6.V.VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGD8 h step c.point c.W.rc)) fun vp =>
  Lvm6.V.VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailD8 c vp.2 lv

private theorem tw_layer6D8 (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6D8 h step c.dec) (fLayerD8 h step c) := by
  unfold layer6D8 fLayerD8
  have hval : c.dec.value + iotaSD8 h step c.dec = FE2.toE2 (c.value + iotaGD8 h step c.point c.W.rc) := by
    have hiota : iotaSD8 h step c.dec = iotaGD8 h step c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1; rw [← coe_tE, map_iotaGD8]
    congr 1; funext x; exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
  exact tw_layerTailD8 c vp.2 lv hlv

def fLayersD8 (h : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => Lvm6.V.VF.pure c
  | step :: steps, c => Lvm6.V.VF.bind (fLayerD8 h step c) fun c' => fLayersD8 h steps c'

private theorem tw_layers6D8 (h : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (layers6D8 h steps c.dec) (fLayersD8 h steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6D8 h step c) fun c' => tw_layers6D8 h steps c'

private theorem fLayersD8_pt_len (h : ℕ) : ∀ (steps : List ℕ) (c : LClaim) π tr res,
    fLayersD8 h steps c π tr = some res → res.1.point.length = c.point.length
  | [], _, _, _, _, hr => by simp [fLayersD8, Lvm6.V.VF.pure] at hr; rw [← hr]
  | step :: steps, c, π, tr, res, hr => by
    simp only [fLayersD8, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at hr
    obtain ⟨r1, h1, h2⟩ := hr
    have hl1 : r1.1.point.length = c.point.length := by
      simp only [fLayerD8, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h1
      obtain ⟨vp, hvp, _, _, htl⟩ := h1
      simp only [fLayerTailD8, Lvm6.V.VF.bind, Lvm6.V.VF.guard, Option.bind_eq_some_iff] at htl
      obtain ⟨_, _, htl⟩ := htl
      split_ifs at htl
      simp only [Option.bind_eq_some_iff] at htl
      obtain ⟨_, _, hfin⟩ := htl; simp only [Lvm6.V.VF.pure, Option.some.injEq] at hfin
      rw [← hfin]; exact fPackRoundsN_len _ _ _ _ _ _ hvp
    exact (fLayersD8_pt_len h steps r1.1 π r1.2 res h2).trans hl1

/-- Fast `S = 3, D = 8` first claim (`firstClaimD8`). -/
def fFirstD8 (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 2 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, .mat (firstWArr lanesPt)⟩

private theorem fFirstD8_dec (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstD8 inst segment lanesPt output committed).dec =
      firstClaimD8 (inst.map FE2.toE2) (segment.map FE2.toE2) (lanesPt.map FE2.toE2)
        (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstD8, LClaim.dec, Lvm6.V.WRep.dec, firstClaimD8, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, Lvm6.V.map_getD, Lvm6.V.map_eqKernelF, Lvm6.V.map_dotF,
    List.map_take, List.map_append, List.map_nil]

def midWtD8F (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 2, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

private theorem toE2_midWtD8F (rseg rlane ϱ : List FE2) :
    FE2.toE2 (midWtD8F rseg rlane ϱ) = midWtD8 (rseg.map FE2.toE2) (rlane.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtD8F, midWtD8, ← coe_tE, map_mul, map_sum, Lvm6.V.map_eqAtF]

def fKHead6D8 (h : ℕ) (inst output : List FE2) : VF HeadOutF :=
  Lvm6.V.VF.bind (fGPoint Lvm6.KB.gSegB 6) fun sl =>
  Lvm6.V.VF.bind fReadF fun cst =>
  Lvm6.V.VF.bind (fLayersD8 h (List.range 8) (fFirstD8 inst (sl.take 2) (sl.drop 2) output cst)) fun claim =>
  Lvm6.V.VF.bind (fSumcheck gC2 cst 3 (List.replicate 7 none)) fun om =>
  Lvm6.V.VF.bind fReadF fun cout =>
  Lvm6.V.VF.guard (decide (midWtD8F (sl.take 2) (sl.drop 2) om.1 * cout = om.2))
    (Lvm6.V.VF.pure ⟨sl, cst, claim, om.1, cout⟩)

private theorem tw_kHead6D8 (h : ℕ) (inst output : List FE2) :
    TwinF HeadOutF.dec (kHead6D8 h (inst.map FE2.toE2) (output.map FE2.toE2)) (fKHead6D8 h inst output) := by
  unfold kHead6D8 fKHead6D8
  refine tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstD8_dec]
  refine tw_bind (tw_layers6D8 _ _ _) fun claim =>
    tw_bind (tw_sumcheckPlain gC2 3 7 cst) fun om => tw_bind tw_e2Read fun cout => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_midWtD8F, List.map_take, List.map_drop]; rfl

def spFastD8 {F : Type} [Field F] (eSeg eSlot w s : ℕ → F) : F :=
  ∑ l ∈ range 25, (∑ m ∈ range 3, eSeg m * eSlot (25 * m + l)) *
    (∑ z ∈ range 64, w (64 * l + z) * s z)

private theorem map_spFastD8 {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (eSeg eSlot w s : ℕ → F) :
    φ (spFastD8 eSeg eSlot w s) = spFastD8 (φ ∘ eSeg) (φ ∘ eSlot) (φ ∘ w) (φ ∘ s) := by
  simp only [spFastD8, map_sum, map_mul, Function.comp_apply]

private theorem spSumD8_eq (rseg w ϱs s : List E2) :
    ∑ z ∈ range 64, spWtD8 rseg w ϱs z * s.getD z 0 =
      spFastD8 (eqAtF rseg) (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold spWtD8 spFastD8
  have hL : ∑ z ∈ range 64, (∑ m ∈ range 3, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) *
        w.getD (64 * l + z) 0) * s.getD z 0 =
      ∑ l ∈ range 25, ∑ m ∈ range 3, ∑ z ∈ range 64,
        eqAtF rseg m * eqAtF ϱs (25 * m + l) * (w.getD (64 * l + z) 0 * s.getD z 0) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]

def spSumD8F (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  spFastD8 (eqAtF (c.point.drop h)) (eqAtF ϱ) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

private theorem toE2_spSumD8F (h : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumD8F h c ϱ s) = ∑ z ∈ range 64, spWtD8 (c.dec.point.drop h) c.dec.weights
      (ϱ.map FE2.toE2) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumD8_eq]
  simp only [spSumD8F]
  rw [← coe_tE, map_spFastD8]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [coe_tE, toE2_getD, KClaimF.dec]

def fSpongeEnd6D8 (h : ℕ) (c : KClaimF) : VF EndOutF :=
  Lvm6.V.VF.bind (fSumcheck gC2 c.value 3 (List.replicate 7 none)) fun lv =>
  Lvm6.V.VF.bind (fE2Reads 64) fun s =>
  Lvm6.V.VF.guard (decide (spSumD8F h c lv.1 s = lv.2))
    (Lvm6.V.VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

private theorem tw_spongeEnd6D8 (h : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (spongeEnd6D8 h c.dec) (fSpongeEnd6D8 h c) := by
  unfold spongeEnd6D8 fSpongeEnd6D8
  refine tw_bind (tw_sumcheckPlain gC2 3 7 c.value) fun lv =>
    tw_bind (tw_e2Reads 64) fun s => tw_guard _ _ ?_ (tw_pure ?_)
  · exact (Eq.congr_left (toE2_spSumD8F h c lv.1 s).symm).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take]

def fSpongeCore6D8 (h : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  Lvm6.V.VF.bind (fKHead6D8 h inst output) fun hd =>
  Lvm6.V.VF.bind (fSpongeEnd6D8 h (toKF hd.claim)) fun en => Lvm6.V.VF.pure (hd, en)

private theorem tw_spongeCore6D8 (h : ℕ) (inst output : List FE2) :
    TwinF coreD (spongeCore6D8 h (inst.map FE2.toE2) (output.map FE2.toE2)) (fSpongeCore6D8 h inst output) := by
  unfold spongeCore6D8 fSpongeCore6D8
  refine tw_bind (tw_kHead6D8 _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6D8 _ _) fun en => tw_pure rfl

def fSpCaller6D8 (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  Lvm6.V.VF.bind (fE2Samples gC1 h) fun r =>
  Lvm6.V.VF.bind (fE2Reads 25) fun v =>
  Lvm6.V.VF.bind (fSpongeCore6D8 h r v) fun res => Lvm6.V.VF.pure (r, v, res)

private theorem tw_spCaller6D8 (h : ℕ) : TwinF spD (spCaller6D8 h) (fSpCaller6D8 h) := by
  unfold spCaller6D8 fSpCaller6D8
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_spongeCore6D8 _ _ _) fun res => tw_pure rfl

private theorem fSpCaller6D8_lens (π tr res) (h : fSpCaller6D8 12 π tr = some res) :
    res.1.1.length = 12 ∧ res.1.2.2.1.ϱm.length = 7 ∧ res.1.2.2.2.pt.length = 19 := by
  simp only [fSpCaller6D8, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, _, _, cr, hcr, hfin⟩ := h
  simp only [Lvm6.V.VF.pure, Option.some.injEq] at hfin
  rw [← hfin]
  have hrl : r.1.length = 12 := fE2Samples_len _ 12 _ _ _ hr
  simp only [fSpongeCore6D8, Lvm6.V.VF.bind, Option.bind_eq_some_iff] at hcr
  obtain ⟨hd, hhd, en, hen, hcf⟩ := hcr
  simp only [Lvm6.V.VF.pure, Option.some.injEq] at hcf
  rw [← hcf]
  have hhdLen : hd.1.ϱm.length = 7 ∧ hd.1.claim.point.length = 14 := by
    simp only [fKHead6D8, Lvm6.V.VF.bind, Lvm6.V.VF.guard, Option.bind_eq_some_iff] at hhd
    obtain ⟨sl, hsl, _, _, cl, hcl, om, hom, _, _, hgf⟩ := hhd
    split_ifs at hgf
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at hgf
    rw [← hgf]
    have hsll : sl.1.length = 7 := fGPoint_len _ 6 _ _ _ hsl
    have homl : om.1.1.length = 7 := by simpa using fSumcheck_len _ _ _ _ _ _ _ hom
    have hcll := fLayersD8_pt_len 12 _ _ _ _ _ hcl
    exact ⟨homl, by simpa [fFirstD8, hrl, hsll] using hcll⟩
  have henLen : en.1.pt.length = 19 := by
    simp only [fSpongeEnd6D8, Lvm6.V.VF.bind, Lvm6.V.VF.guard, Option.bind_eq_some_iff] at hen
    obtain ⟨lv, hlv, _, _, hgf⟩ := hen
    split_ifs at hgf
    simp only [Lvm6.V.VF.pure, Option.some.injEq] at hgf
    have hlvl : lv.1.1.length = 7 := by simpa using fSumcheck_len _ _ _ _ _ _ _ hlv
    rw [← hgf]; simp [toKF, hhdLen.2, hlvl]
  exact ⟨hrl, hhdLen.1, henLen⟩

/-- Fast 2-half `ksLinkProg2` output in `FE2`. -/
structure Link2OutF where
  kchal : List FE2
  shift : List FE2
  val   : FE2
  vals  : List FE2

def Link2OutF.dec (o : Link2OutF) : Link2Out :=
  ⟨o.kchal.map FE2.toE2, o.shift.map FE2.toE2, FE2.toE2 o.val, o.vals.map FE2.toE2⟩

private theorem toE2_contShiftF (rows : List ℕ) (rho rho' : List FE2) :
    FE2.toE2 (contShiftF rows rho rho') = contShiftF rows (rho.map FE2.toE2) (rho'.map FE2.toE2) := by
  simp only [contShiftF, ← coe_tE, Lvm6.V.map_sumF, List.map_map, Function.comp_def, map_mul, Lvm6.V.map_eqAtF]

def fKsLinkProg2 (isB2 : Bool) : VF Link2OutF :=
  Lvm6.V.VF.bind (fE2Samples gC1 17) fun kchal =>
  Lvm6.V.VF.bind (fSumcheck gC2 0 3 (List.replicate 12 none)) fun sh =>
  Lvm6.V.VF.bind (fE2Reads 6) fun vals =>
  let rho := kchal.take 12
  let selX := sh.1.getD 9 0 * sh.1.getD 10 0
  let selLo64 := eqAtF ((sh.1.drop 6).take 3) 0
  let sel60 := eqAtF ((sh.1.drop 2).take 7) 15
  let xNet := vals.getD 3 0 + selLo64 * vals.getD 4 0 + sel60 * vals.getD 5 0
  Lvm6.V.VF.guard (decide (sh.2 =
    contShiftF (contRowsInner4 isB2) rho sh.1 * vals.getD 0 0 +
      eqEvalF rho sh.1 * (vals.getD 1 0 + vals.getD 2 0 + selX * xNet)))
    (Lvm6.V.VF.pure ⟨kchal, sh.1, sh.2, vals⟩)

private theorem twP_ksLinkProg2 (isB2 : Bool) :
    TwinP (fun o => o.shift.length = 12) Link2OutF.dec (ksLinkProg2 isB2) (fKsLinkProg2 isB2) := by
  unfold ksLinkProg2 fKsLinkProg2
  refine tw_bindG (tw_e2Samples _ 17) fun kchal =>
    twP_bind (tw_sumcheckPlainL gC2 3 12 0) fun sh hsh =>
      tw_bindG (tw_e2Reads 6) fun vals => ?_
  have hsh12 : sh.1.length = 12 := by simpa using hsh
  refine tw_guardG _ _ ?_ (twP_pure rfl hsh12)
  refine Iff.trans (Eq.congr_right ?_) (toE2_eq_iff _ _)
  have hev : ∀ a b : List FE2, FE2.toE2 (eqEvalF a b) = eqEvalF (a.map FE2.toE2) (b.map FE2.toE2) :=
    fun a b => Lvm6.V.map_eqEvalF tE a b
  simp only [scD, toE2_add', toE2_mul', toE2_getD, toE2_eqAtF, hev,
    List.map_take, List.map_drop, toE2_contShiftF]

/-- Fast 32 `Pure4` sponge + link `FClaim`s matching `spClaims4`. -/
def spClaims4F (sp : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : Link2OutF) : List FClaim :=
  let rS := sp.1
  let lam := lk.kchal.drop 12
  let rho' := lk.shift
  [pcF (rS ++ sp.2.2.1.ϱm ++ [0, 0], sp.2.2.1.cout)] ++
  ((List.range 25).map fun l => pcF (rS ++ bitsF (96 + l) 9, sp.2.1.getD l 0)) ++
  [⟨fun pt => ∑ l ∈ range 25, eqAtF lam l * eqPtF (rho' ++ bitsF (96 + l) 9) pt, lk.vals.getD 0 0⟩,
   ⟨fun pt => ∑ l ∈ range 25, eqAtF lam l * eqPtF (rho' ++ bitsF l 9) pt, lk.vals.getD 1 0⟩,
   ⟨fun pt => ∑ p ∈ (range 17 ×ˢ range 2) ×ˢ range 1590,
      (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
        eqPtF (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, lk.vals.getD 2 0⟩,
   ⟨fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPtF ((rho'.take 9 ++ [rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 3 0⟩,
   ⟨fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPtF ((rho'.take 6 ++ [0, 0, 0, rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 4 0⟩,
   ⟨fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPtF ((rho'.take 2 ++ [1, 1, 1, 1, 0, 0, 0, rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 5 0⟩]

private theorem spClaims4F_dec (sp : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : Link2OutF) :
    (spClaims4F sp lk).map FClaim.dec = spClaims4 (spD sp) lk.dec := by
  have hbits : ∀ v n, (bitsF v n).map FE2.toE2 = bitsF v n := fun v n => map_bitsF tE v n
  simp only [spClaims4F, spClaims4, spD, coreD, HeadOutF.dec, Link2OutF.dec,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, pcF_dec, pcDec, toE2_getD]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true]; funext pt
    simp only [List.map_append, List.map_cons, List.map_nil, toE2_zero']
  · refine List.map_congr_left fun l _ => ?_
    simp only [Prod.mk.injEq, and_true]; funext pt
    simp only [List.map_append, hbits]
  · refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
      (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))))
    · simp only [FClaim.dec, Prod.mk.injEq, toE2_getD, and_true]; funext pt
      rw [toE2_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [toE2_mul', toE2_eqAtF, toE2_eqPtF, Lvm6.V.map_toE2_ofE2, List.map_drop, List.map_append, hbits]
    · simp only [FClaim.dec, Prod.mk.injEq, toE2_getD, and_true]; funext pt
      rw [toE2_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [toE2_mul', toE2_eqAtF, toE2_eqPtF, Lvm6.V.map_toE2_ofE2, List.map_drop, List.map_append, hbits]
    · simp only [FClaim.dec, Prod.mk.injEq, toE2_getD, and_true]; funext pt
      rw [toE2_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [toE2_mul', toE2_mul', toE2_mul', toE2_eqAtF, toE2_eqAtF, toE2_eqAtF, toE2_eqPtF,
        Lvm6.V.map_toE2_ofE2, List.map_drop, List.map_take, List.map_cons, List.map_nil, toE2_getD, hbits]
    · simp only [FClaim.dec, Prod.mk.injEq, toE2_getD, and_true]; funext pt
      rw [toE2_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [toE2_mul', toE2_eqAtF, toE2_eqPtF, Lvm6.V.map_toE2_ofE2, List.map_drop, List.map_append, List.map_append,
        List.map_take, List.map_cons, List.map_nil, toE2_getD, hbits]
    · simp only [FClaim.dec, Prod.mk.injEq, toE2_getD, and_true]; funext pt
      rw [toE2_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [toE2_mul', toE2_eqAtF, toE2_eqPtF, Lvm6.V.map_toE2_ofE2, List.map_drop, List.map_append, List.map_append,
        List.map_take]
      simp only [List.map_cons, List.map_nil, toE2_zero', toE2_getD, hbits]
    · simp only [FClaim.dec, Prod.mk.injEq, toE2_getD, and_true]; funext pt
      rw [toE2_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [toE2_mul', toE2_eqAtF, toE2_eqPtF, Lvm6.V.map_toE2_ofE2, List.map_drop, List.map_append, List.map_append,
        List.map_take]
      simp only [List.map_cons, List.map_nil, toE2_one', toE2_zero', toE2_getD, hbits]

/-- Fast `Pure4` sponge + 2-half link phase (`sponge4Pure isB2 x`). -/
def fSponge4Pure (isB2 : Bool) : VF (SliceF × List FClaim) :=
  Lvm6.V.VF.bind (fSpCaller6D8 12) fun sp =>
  Lvm6.V.VF.bind (fKsLinkProg2 isB2) fun lk =>
  Lvm6.V.VF.pure (⟨sp.2.2.2.pt ++ [0, 0], sp.2.2.2.s⟩, spClaims4F sp lk)

theorem twP_sponge4Pure (isB2 : Bool) (x : Hdr4) :
    TwinP (fun r => r.1.pt.length = 21 ∧ ∀ c ∈ r.2, c.dec.Multiaffine 21)
      (fun r => (r.1.dec, r.2.map FClaim.dec)) (sponge4Pure isB2 x) (fSponge4Pure isB2) := by
  unfold sponge4Pure spongePhaseInner4 fSponge4Pure
  have hspP : TwinP (fun sp => sp.1.length = 12 ∧ sp.2.2.1.ϱm.length = 7 ∧ sp.2.2.2.pt.length = 19)
      spD (spCaller6D8 12) (fSpCaller6D8 12) := fun π tr => by
    have h := tw_spCaller6D8 12 π tr
    cases hf : fSpCaller6D8 12 π tr with
    | none =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => exact Option.Rel.none
      | some _ => rw [hr] at h; cases h
    | some r =>
      rw [hf] at h
      cases hr : replayP _ _ with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        cases h with
        | some hrel => exact Option.Rel.some ⟨⟨hrel.1, fSpCaller6D8_lens π tr r hf⟩, hrel.2⟩
  have hbindAssoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  rw [hbindAssoc]
  refine twP_bind hspP fun sp ⟨h12, h7, h19⟩ => ?_
  rw [hbindAssoc]
  refine twP_bind (twP_ksLinkProg2 isB2) fun lk hlk12 => ?_
  simp only [pure_bind]
  refine twP_pure ?_ ?_
  · simp only [SliceF.dec, spD, coreD, EndOutF.dec, List.map_append, List.map_cons, List.map_nil,
      toE2_zero', spClaims4F_dec]
  · refine ⟨by simp [h19], fun c hc => ?_⟩
    have hmem : c.dec ∈ spClaims4 (spD sp) lk.dec := by
      rw [← spClaims4F_dec]; exact List.mem_map_of_mem hc
    simp only [spClaims4, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h | ⟨l, _, h⟩) | (h | h | h | h | h | h)
    · rw [h]; exact multiaffine_eqPt21 _ (by simp [spD, coreD, HeadOutF.dec, h12, h7]) _
    · rw [← h]; exact multiaffine_eqPt21 _ (by simp [spD, h12]) _
    · rw [h]; exact multiaffine_sum21 (range 25) _ _ (fun _ _ => by simp [Link2OutF.dec, hlk12]) _
    · rw [h]; exact multiaffine_sum21 (range 25) _ _ (fun _ _ => by simp [Link2OutF.dec, hlk12]) _
    · rw [h]; exact multiaffine_sum21 ((range 17 ×ˢ range 2) ×ˢ range 1590) _ _ (fun _ _ => by simp) _
    · rw [h]; exact multiaffine_sum21 (range 17) _ _ (fun _ _ => by simp [Link2OutF.dec, hlk12]) _
    · rw [h]; exact multiaffine_sum21 (range 17) _ _ (fun _ _ => by simp [Link2OutF.dec, hlk12]) _
    · rw [h]; exact multiaffine_sum21 (range 17) _ _ (fun _ _ => by simp [Link2OutF.dec, hlk12]) _

/-! ### 6e. Fast `Pure4` 2-Child Typed Phase Twin (`fTyped4Pure`, `twP_typed4Pure`, using `inner4PhiBoth`) -/

def fZeroQ2_3 : VF (List FE2 × List FE2) :=
  Lvm6.V.VF.bind (fE2Samples Lvm6.Ty.gTau Lvm6.PhB.xVars2) fun τ =>
  Lvm6.V.VF.bind (fSumcheck Lvm6.Ty.gZero 0 3 (τ.map some)) fun rf =>
  Lvm6.V.VF.bind (fE2Reads 3) fun v =>
  Lvm6.V.VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (Lvm6.V.VF.pure (rf.1, v))

private theorem tw_zeroQ2_3 : TwinF l2D zeroProgQ2_3 fZeroQ2_3 := by
  unfold zeroProgQ2_3 fZeroQ2_3
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck Lvm6.Ty.gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 3) fun v => tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

/-- Fast word-field 2-copy virtual evaluator matching `virtFn4At layLeaf4 layPure4`. -/
def virtFn4F (isB2 : Bool) (x : Hdr4) (ry22 : List FE2) : FE2 :=
  let ry := ry22.take 21
  let ty := ry22.getD 21 0
  let ti0 := if isB2 then tiPure4 else tiLeaf4
  let ti1 := tiLeaf4Copy1
  (1 + ty) * virtF ti0 (pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase ti0)) ry +
  ty * virtF ti1 (pwCopy1 x.h x.vk (Lvm6.QD.pubBase ti1)) ry

private theorem toE2_virtF_closed (ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (ry : List FE2)
    (hry : ry.length = Lvm.Typed.yVars) :
    FE2.toE2 (virtF ti pw ry) = virtClosedE ti pw (ry.map FE2.toE2) := by
  have ht : (ry.take 10).length = 10 := by simp [hry, Lvm.Typed.yVars]
  have key : ∀ j < 2 ^ 10, FE2.toE2 (FE2.mulK ((eqKernelAF (ry.take 10)).getD j 0) (pw (Lvm6.QD.pubBase ti + j))) =
      eqAtF ((ry.map FE2.toE2).take 10) j * Lvm6.Mb.kG (pw (Lvm6.QD.pubBase ti + j)) := by
    intro j hj
    rw [FE2.toE2_mulK, ← FE2.toE2_ofK, Lvm6.V.eqKernelAF_getD, ite_eq_left (by rw [ht]; exact hj), toE2_eqAtF, List.map_take]
    rfl
  simp only [virtF, virtClosedE]
  rw [toE2_add', toE2_mul', toE2_eqAtF, toE2_sumF, toE2_sumF, sumF_eq_sum, sumF_eq_sum, List.map_map, List.map_map,
    Lvm6.V.lsumR, List.map_drop]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun j hj => key j (Finset.mem_range.mp hj))) ?_
  refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
  simp only [Function.comp_apply, toE2_eqAtF, List.map_drop]

private theorem toE2_virtFn4F (isB2 : Bool) (x : Hdr4) (ry22 : List FE2) (hry : ry22.length = 22) :
    FE2.toE2 (virtFn4F isB2 x ry22) = virtFn4At layLeaf4 layPure4 isB2 x (ry22.map FE2.toE2) := by
  have hry21 : (ry22.take 21).length = Lvm.Typed.yVars := by simp [hry, Lvm.Typed.yVars]
  have hv0 : FE2.toE2 (virtF (if isB2 then tiPure4 else tiLeaf4)
      (pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (if isB2 then tiPure4 else tiLeaf4))) (ry22.take 21)) =
      virtClosedE (if isB2 then tiPure4Of layLeaf4 layPure4 else tiLeaf4At 0 layLeaf4)
        (pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (if isB2 then tiPure4Of layLeaf4 layPure4 else tiLeaf4At 0 layLeaf4)))
        ((ry22.map FE2.toE2).take 21) := by
    cases isB2
    · rw [toE2_virtF_closed _ _ _ hry21, List.map_take]; rfl
    · rw [toE2_virtF_closed _ _ _ hry21, List.map_take]; rfl
  have hv1 : FE2.toE2 (virtF tiLeaf4Copy1 (pwCopy1 x.h x.vk (Lvm6.QD.pubBase tiLeaf4Copy1)) (ry22.take 21)) =
      virtClosedE (tiLeaf4At 1 layLeaf4) (pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4)))
        ((ry22.map FE2.toE2).take 21) := by
    rw [toE2_virtF_closed _ _ _ hry21, List.map_take]; rfl
  unfold virtFn4F virtFn4At
  simp only [toE2_add', toE2_mul', toE2_one', toE2_getD]
  rw [hv0, hv1]

def wg2Inner4F (isB2 : Bool) (tx ty γ : FE2) (vPure vLeaf : List FE2) : FE2 :=
  let wP := wGF γ vPure
  let wL := wGF γ vLeaf
  let w0 := if isB2 then wP else wL
  Lvm6.Q2.fac0 tx ty * w0 + Lvm6.Q2.fac1 tx ty * wL

private theorem toE2_wg2Inner4F (isB2 : Bool) (tx ty γ : FE2) (vPure vLeaf : List FE2) :
    FE2.toE2 (wg2Inner4F isB2 tx ty γ vPure vLeaf) =
      wg2Inner4 isB2 (FE2.toE2 tx) (FE2.toE2 ty) (FE2.toE2 γ) (vPure.map FE2.toE2) (vLeaf.map FE2.toE2) := by
  unfold wg2Inner4F wg2Inner4 Lvm6.Q2.fac0 Lvm6.Q2.fac1
  cases isB2 <;> simp [toE2_add', toE2_mul', toE2_one', toE2_wGF]

def fWire2Inner4 (isB2 : Bool) (x : Hdr4) (rx v : List FE2) :
    VF (FE2 × (List FE2 × FE2) × List FE2 × List FE2 × List FE2) :=
  Lvm6.V.VF.bind (fE2Sample Lvm6.Ty.gGamma) fun γ =>
  Lvm6.V.VF.bind (fSumcheck Lvm6.Ty.gWire (wBatchF γ v) 3 (List.replicate (Lvm.Typed.yVars + 1) none)) fun rf =>
  Lvm6.V.VF.bind (fE2Reads 4) fun vPure =>
  Lvm6.V.VF.bind (fE2Reads 4) fun vLeaf =>
  Lvm6.V.VF.bind (fE2Reads 4) fun rv =>
  let tx := rx.getD Lvm.Typed.xVars 0
  let ty := rf.1.getD Lvm.Typed.yVars 0
  Lvm6.V.VF.guard (decide (rf.2 = wg2Inner4F isB2 tx ty γ vPure vLeaf * (sumF rv + virtFn4F isB2 x rf.1)))
    (Lvm6.V.VF.pure (γ, rf, vPure, vLeaf, rv))

private def w2D (r : FE2 × (List FE2 × FE2) × List FE2 × List FE2 × List FE2) :
    E2 × (List E2 × E2) × List E2 × List E2 × List E2 :=
  (FE2.toE2 r.1, scD r.2.1, r.2.2.1.map FE2.toE2, r.2.2.2.1.map FE2.toE2, r.2.2.2.2.map FE2.toE2)

private theorem tw_wire2Inner4 (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (isB2 : Bool) (x : Hdr4)
    (rx v : List FE2) :
    TwinF w2D (wire2Inner4Prog isB2 (virtFn4At layLeaf4 layPure4 isB2 x) (rx.map FE2.toE2) (v.map FE2.toE2))
      (fWire2Inner4 isB2 x rx v) := by
  unfold wire2Inner4Prog fWire2Inner4
  refine tw_bind (tw_e2Sample _) fun γ => ?_
  dsimp only
  rw [← toE2_wBatchF]
  refine twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf =>
    tw_bind (tw_e2Reads 4) fun vPure => tw_bind (tw_e2Reads 4) fun vLeaf => tw_bind (tw_e2Reads 4) fun rv => ?_
  have hrf22 : rf.1.length = 22 := by simpa [Lvm.Typed.yVars] using hrf
  refine tw_guard _ _ ?_ (tw_pure rfl)
  have hsum : (rv.map FE2.toE2).sum = FE2.toE2 (sumF rv) := by rw [toE2_sumF, sumF_eq_sum]
  simp only [scD, hsum, ← toE2_virtFn4F isB2 x rf.1 hrf22, ← toE2_getD, ← toE2_wg2Inner4F,
    ← toE2_add', ← toE2_mul']
  exact toE2_eq_iff _ _

/-- Combined `Φ_both` selector-batched value in `FE2`. -/
def yBothF (vPure vLeaf κ : List FE2) (s : FE2) : FE2 :=
  (1 + s) * yOwnF vPure κ + s * yOwnF vLeaf κ

private theorem toE2_yBothF (vPure vLeaf κ : List FE2) (s : FE2) :
    FE2.toE2 (yBothF vPure vLeaf κ s) = yBothE (vPure.map FE2.toE2) (vLeaf.map FE2.toE2) (κ.map FE2.toE2) (FE2.toE2 s) := by
  simp only [yBothF, yBothE, toE2_add', toE2_mul', toE2_one', toE2_yOwnF]

/-- Fast 44-variable `qaccBothProg` twin backed by `inner4PhiBoth` (`phiFastPure4` + `phiFastLeaf4`)! -/
def fQaccBoth (yIn : FE2) (aIn rxy vPure vLeaf : List FE2) : VF Unit :=
  Lvm6.V.VF.bind (fE2Samples Lvm6.Ty.gKappa 3) fun sk =>
  Lvm6.V.VF.bind (fE2Reads (phiVarsBoth + 1)) fun hs =>
  Lvm6.V.VF.bind (fE2Sample Lvm6.Ty.gT) fun t =>
  let pt := lineF aIn (sk ++ rxy) t
  Lvm6.V.VF.guard
    (decide (hEvalF hs 0 = yIn) &&
     decide (hEvalF hs 1 = yBothF vPure vLeaf (sk.drop 1) (sk.getD 0 0)) &&
     decide (hEvalF hs t = inner4PhiBoth (pt.getD 0 0) (pt.drop 1)))
    (Lvm6.V.VF.pure ())

private theorem tw_qaccBoth (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (yIn : FE2) (aIn rxy vPure vLeaf : List FE2) :
    TwinF (fun _ : Unit => ())
      (qaccBothProg tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay (FE2.toE2 yIn) (aIn.map FE2.toE2)
        (rxy.map FE2.toE2) (vPure.map FE2.toE2) (vLeaf.map FE2.toE2))
      (fQaccBoth yIn aIn rxy vPure vLeaf) := by
  unfold qaccBothProg fQaccBoth
  refine tw_bind (tw_e2Samples _ 3) fun sk => tw_bind (tw_e2Reads _) fun hs => tw_bind (tw_e2Sample _) fun t => ?_
  refine tw_require _ _ ?_
  set pt := lineF aIn (sk ++ rxy) t
  have hphi : FE2.toE2 (inner4PhiBoth (pt.getD 0 0) (pt.drop 1)) =
      phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay (Lvm6.Ty.lineE (aIn.map FE2.toE2) (sk.map FE2.toE2 ++ rxy.map FE2.toE2) (FE2.toE2 t)) := by
    rw [phiBothE_eq_inner4PhiBoth hSL hSP, ← List.map_append, ← map_lineF]
    unfold phiBothE
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, toE2_getD, List.map_drop]
    rfl
  rw [← hphi, ← toE2_getD, ← List.map_drop, ← toE2_yBothF, ← toE2_zero', ← toE2_one',
    ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_hEvalF]
  simp only [Bool.and_eq_true, decide_eq_true_eq, FE2.toE2_injective.eq_iff, and_assoc]

/-- Fast word-field region weight matching `regWeight4`. -/
def regWeight4F (ti : Lvm6.Ty.TInst6) (s : Lvm.Typed.YSrc) (ry X : List FE2) : FE2 :=
  match s with
  | .com => Lvm6.Ty.regSumW ti (· == .com) fun y => eqAtF ry y * eqPtF (bitsF (ti.comW y) 21) X
  | .ks => Lvm6.Ty.regSumW ti (· == .ks) fun y => eqAtF ry y * eqPtF (bitsF (ti.ksW y) 21) X
  | .sigma => Lvm6.Ty.regSumW ti (· == .sigma) fun y => eqAtF ry y * eqPtF (bitsF (ti.sigmaW y) 21) X
  | .sflat => Lvm6.Ty.regSumW ti (· == .sflat) fun y =>
      if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y * eqPtF (bitsF (ti.sflatW y) 21) X else 0
  | _ => 0

private theorem toE2_regWeight4F (ti : Lvm6.Ty.TInst6) (s : Lvm.Typed.YSrc) (ry X : List FE2) :
    FE2.toE2 (regWeight4F ti s ry X) = regWeight4 ti s (ry.map FE2.toE2) (X.map FE2.toE2) := by
  have hbits : ∀ v n, (bitsF v n).map FE2.toE2 = bitsF v n := fun v n => map_bitsF tE v n
  cases s with
  | com | ks | sigma =>
    simp only [regWeight4F, regWeight4, toE2_regSumW, toE2_mul', toE2_eqAtF, toE2_eqPtF, hbits]
  | sflat =>
    simp only [regWeight4F, regWeight4, toE2_regSumW]
    refine Lvm6.Ty.regSumW_congr ti _ fun _ _ _ _ _ => ?_
    split_ifs
    · simp only [toE2_mul', toE2_eqAtF, toE2_eqPtF, hbits]
    · exact toE2_zero'
  | pub | qlt | one => exact toE2_zero'

def reg2Claim4F (isB2 : Bool) (s : Lvm.Typed.YSrc) (ry22 : List FE2) (v : FE2) : FClaim :=
  let ry := ry22.take 21
  let ty := ry22.getD 21 0
  let ti0 := if isB2 then tiPure4 else tiLeaf4
  let ti1 := tiLeaf4Copy1
  ⟨fun X => (1 + ty) * regWeight4F ti0 s ry X + ty * regWeight4F ti1 s ry X, v⟩

private theorem reg2Claim4F_dec (isB2 : Bool) (s : Lvm.Typed.YSrc) (ry22 : List FE2) (v : FE2) :
    (reg2Claim4F isB2 s ry22 v).dec = reg2Claim4 layLeaf4 layPure4 isB2 s (ry22.map FE2.toE2) (FE2.toE2 v) := by
  simp only [FClaim.dec, reg2Claim4F, reg2Claim4, Prod.mk.injEq, and_true]
  funext X
  simp only [toE2_add', toE2_mul', toE2_one', toE2_getD, toE2_regWeight4F, List.map_take, Lvm6.V.map_toE2_ofE2]
  cases isB2 <;> rfl

def ty2Claims4F (isB2 : Bool) (ry rv : List FE2) : List FClaim :=
  [reg2Claim4F isB2 .sflat ry (rv.getD 1 0),
   reg2Claim4F isB2 .sigma ry (rv.getD 2 0),
   reg2Claim4F isB2 .com   ry (rv.getD 0 0),
   reg2Claim4F isB2 .ks    ry (rv.getD 3 0)]

/-- Fast `Pure4` 2-child typed phase (`typed4Pure isB2 x`). -/
def fTyped4Pure (isB2 : Bool) (x : Hdr4) : VF (List FClaim) :=
  Lvm6.V.VF.guard (decide (x.accIn.1.length = phiVarsBoth)) <|
  Lvm6.V.VF.bind fZeroQ2_3 fun z =>
  Lvm6.V.VF.bind (fWire2Inner4 isB2 x z.1 z.2) fun w =>
  Lvm6.V.VF.bind (fQaccBoth (FE2.ofE2 x.accIn.2) (x.accIn.1.map FE2.ofE2)
      (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1) fun _ =>
  Lvm6.V.VF.pure (ty2Claims4F isB2 w.2.1.1 w.2.2.2.2)

theorem twP_typed4Pure (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (isB2 : Bool) (x : Hdr4) :
    TwinP (fun cs => ∀ c ∈ cs, c.dec.Multiaffine 21) (List.map FClaim.dec)
      (typed4Pure isB2 x) (fTyped4Pure isB2 x) := by
  unfold typed4Pure typed4PureAt ty2Inner4Prog3 fTyped4Pure
  refine tw_guardG _ _ (decide_eq_true_iff).symm ?_
  have hbindAssoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  rw [hbindAssoc]
  refine tw_bindG tw_zeroQ2_3 fun z => ?_
  rw [hbindAssoc]
  refine tw_bindG (tw_wire2Inner4 hSL hSP isB2 x z.1 z.2) fun w => ?_
  rw [hbindAssoc]
  have hq := tw_qaccBoth hSL hSP (FE2.ofE2 x.accIn.2) (x.accIn.1.map FE2.ofE2)
    (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1
  rw [FE2.toE2_ofE2, Lvm6.V.map_toE2_ofE2, List.map_append, List.map_take, List.map_take] at hq
  refine tw_bindG hq fun _ => twP_pure ?_ ?_
  · simp only [ty2Claims4F, ty2Claims4At, w2D, scD, List.map_cons, List.map_nil, reg2Claim4F_dec, toE2_getD]
  · intro c hc
    simp only [ty2Claims4F, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> (rw [reg2Claim4F_dec]; exact reg2Claim4_multiaffine _ _ _ _ _ _)

/-! ### 6f. Fast Single-Slice Ring Phase Twin (`fRing4`, `twP_ring4`) -/

def placeLeafCF (rt : FClaim) (st : List FClaim) : List FClaim :=
  st.take 1 ++ rt :: st.drop 1

private theorem placeLeafCF_dec (rt : FClaim) (st : List FClaim) :
    (placeLeafCF rt st).map FClaim.dec = placeLeafC rt.dec (st.map FClaim.dec) := by
  simp only [placeLeafCF, placeLeafC, List.map_append, List.map_cons, List.map_take, List.map_drop]

def ringOut4F (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 8).map Lvm6.V.fe2OfAns, ((as.drop 8).take 8).map Lvm6.V.fe2OfAns), ansAt as 16)

def claimOf4F (sl : SliceF) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (placeLeafCF (ringOfF sl o.1.1 o.1.2) st)

private theorem claimOf4F_dec (sl : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOf4F sl st (ringOut4F as)).dec = claimOf4 sl.dec (st.map FClaim.dec) (ringOut4 (as.map chalOf)) := by
  simp only [claimOf4F, claimOf4, batchF_dec, placeLeafCF_dec, ringOfF_dec, ringOut4F, ringOut4,
    decAns, map_fe2OfAns, List.map_take, List.map_drop]

/-- Fast single-slice ring phase (`ring4 gBatch sl st`). -/
def fRing4 (gBatch : ℕ) (sl : SliceF) (st : List FClaim) : VF FClaim :=
  Lvm6.V.VF.bind fSep fun _ =>
  Lvm6.V.VF.bind fRead fun _ =>
  Lvm6.V.VF.bind (fSamples 17) fun as =>
  Lvm6.V.VF.guard (powHead gBatch as) (Lvm6.V.VF.pure (claimOf4F sl st (ringOut4F as)))

private theorem twP_skipRead {α β : Type} {P : β → Prop} {d : β → α} {k : VerifierProgram α} {fk : VF β}
    (hk : TwinP P d k fk) :
    TwinP P d (VerifierProgram.readScalar >>= fun _ => k) (Lvm6.V.VF.bind fRead fun _ => fk) := by
  intro π tr
  cases tr with
  | nil => exact Option.Rel.none
  | cons e rest =>
    cases e with
    | rd o w =>
      simpa [Lvm6.V.VF.bind, fRead, Lvm6.V.replayP, VerifierProgram.readScalar, Bind.bind,
        VerifierProgram.bind, Lvm6.V.NV.val] using hk π rest
    | draw _ | cap _ _ | rows _ _ _ _ _ _ => exact Option.Rel.none

private theorem twP_bindR {α β α' β' : Type} {R : ByteArray → β → α → Prop} {P : β' → Prop} {d' : β' → α'}
    {p : VerifierProgram α} {fp : VF β} {k : α → VerifierProgram α'} {fk : β → VF β'}
    (hp : Twin R p fp) (hk : ∀ π b a, R π b a → ∀ tr,
      Option.Rel (fun r1 r2 => (d' r1.1 = r2.1 ∧ P r1.1) ∧ r2.2 = r1.2.map (Lvm6.V.NV.val π))
        (fk b π tr) (replayP (k a) (tr.map (Lvm6.V.NV.val π)))) :
    TwinP P d' (p >>= k) (Lvm6.V.VF.bind fp fk) := by
  intro π tr
  have h1 := hp π tr
  unfold Lvm6.V.VF.bind
  change Option.Rel _ _ (replayP (VerifierProgram.bind p k) _)
  rw [Lvm6.V.replayP_bind]
  cases hf : fp π tr with
  | none =>
    rw [hf] at h1
    cases hr : replayP p (tr.map (Lvm6.V.NV.val π)) with
    | none => exact Option.Rel.none
    | some _ => rw [hr] at h1; cases h1
  | some r1 =>
    rw [hf] at h1
    cases hr : replayP p (tr.map (Lvm6.V.NV.val π)) with
    | none => rw [hr] at h1; cases h1
    | some r2 =>
      rw [hr] at h1
      cases h1 with
      | some hrel =>
        simp only [Option.bind_some, hrel.2]
        exact hk π r1.1 r2.1 hrel.1 r1.2

theorem twP_ring4 (gBatch : ℕ) (sl : SliceF) (st : List FClaim)
    (hsl : sl.pt.length = 21) (hst : ∀ c ∈ st, c.dec.Multiaffine 21) :
    TwinP (fun cl => cl.dec.Multiaffine 21) FClaim.dec
      (ring4 gBatch sl.dec (st.map FClaim.dec)) (fRing4 gBatch sl st) := by
  unfold ring4 fRing4
  refine tw_bindG tw_sep fun _ => ?_
  refine twP_skipRead ?_
  unfold ringBody4
  refine twP_bindR (twin_samples 17) fun π as cs hcs tr => ?_
  subst hcs
  refine tw_guardG _ _ (powHead_iff gBatch as)
    (twP_pure (P := fun cl : FClaim => cl.dec.Multiaffine 21) (claimOf4F_dec sl st as) ?_) π tr
  rw [claimOf4F_dec, Lvm6.multiaffine_iff_mle 21]
  exact claimOf4_mle sl.dec (st.map FClaim.dec) _ (by simp [SliceF.dec, hsl]) fun c hc => by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (Lvm6.multiaffine_iff_mle 21 c'.dec).mp (hst c' hc')

/-! ### 6g. Standard Cantor-Basis 2-Level 4-ary WHIR Opening Twin (`fOpen4`, `tw_open4`) -/

/-- Level-0 full 64-bit `K` lane reader in `FE2` (`isPure = false` -> `Tree96` 96 lanes; `isPure = true` -> 98 contig lanes). -/
@[inline] def lane4KF (isPure : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    if isPure then
      if s < 98 then FE2.ofK (rowWordF π r o (97 - s)) else 0
    else
      match leaf4LaneIdx s with
      | some k => FE2.ofK (rowWordF π r o (95 - k))
      | none   => 0

private theorem lane4KF_eq (isPure : Bool) (π : ByteArray) (r : RowsF) (k s : ℕ) :
    (if isPure then lane4KContig 98 else lane4KTree96) ((r.dec π).getD k []) s =
      FE2.toE2 (lane4KF isPure π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]; unfold lane4KF; simp only
    cases isPure
    · simp only [Bool.false_eq_true, ↓reduceIte, lane4KTree96]
      cases leaf4LaneIdx s <;> simp
    · simp only [↓reduceIte, lane4KContig]
      split_ifs <;> simp
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((Lvm.Replay.bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]; unfold lane4KF; simp only
    cases isPure
    · simp only [Bool.false_eq_true, ↓reduceIte, lane4KTree96]
      cases leaf4LaneIdx s with
      | none => exact toE2_zero'.symm
      | some idx => rw [toE2_ofK', toBF64_rowWordF]
    · simp only [↓reduceIte, lane4KContig]
      split_ifs
      · rw [toE2_ofK', toBF64_rowWordF]
      · exact toE2_zero'.symm

private theorem lane4E2_eq (π : ByteArray) (r : RowsF) (k s : ℕ) :
    lane4E2 ((r.dec π).getD k []) s = FE2.toE2 (laneF false π r r.os[k]? s) :=
  laneVal_eq false π r k s

private theorem vals4KStd_eq (isPure : Bool) (rs : List RndF) (hi : List FE2)
    (ps : Fin 27 → Fin (2 ^ 22)) (π : ByteArray) (r : RowsF) (k : Fin 27) (p : ℕ) (hp : (ps k : ℕ) = p) :
    vals4KStd (if isPure then lane4KContig 98 else lane4KTree96) 22 7 14 (by norm_num)
      (rs.map RndF.dec) (hi.map FE2.toE2) ps (r.dec π) k =
      FE2.toE2 (valAtF 14 7 rs hi p (lane4KF isPure π r r.os[(k : ℕ)]?)) := by
  unfold vals4KStd valAtF Lvm6.Whir.rowAt
  rw [domE_eq 22 (by norm_num) (ps k) p hp, highEval_eq 14 7 (by norm_num) (by norm_num),
    foldRowE_eq _ 7 rs _ (lane4KF isPure π r r.os[(k : ℕ)]?) (fun v => lane4KF_eq isPure π r k _),
    Lvm6.V.bitsToNat_zero, toE2_sub']

private theorem fv4KStd_eq (rs : List RndF) (ps : Fin 20 → Fin (2 ^ 20)) (π : ByteArray) (r : RowsF)
    (k : Fin 20) (p : ℕ) (hp : (ps k : ℕ) = p) :
    fv4KStd lane4E2 20 5 (by norm_num) (rs.map RndF.dec) ps (r.dec π) k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) 5 rs (laneF false π r r.os[(k : ℕ)]?) 0) := by
  unfold fv4KStd Lvm6.Whir.rowAt
  rw [domE_eq 20 (by norm_num) (ps k) p hp,
    foldRowE_eq _ 5 rs _ (laneF false π r r.os[(k : ℕ)]?) (fun v => lane4E2_eq π r k _),
    Lvm6.V.bitsToNat_zero]

/-- Standard Cantor-basis 2-OOD glued weight in `FE2` (`φ + λ·eq(z1) + λ²·eq(z2) + λ·∑ λ^(k+2)·col_k`). -/
def glueF2 (φ : List FE2 → FE2) (z1 z2 : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF 14 z1 y + lam * lam * eqLF 14 z2 y +
    lam * (psum lam (fun k => colLF 14 (nwF (kOfNat (pk k))) y) 27).1

private theorem wGlueE2Std_2L_eq (w : WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x))
    (o : TailOut2 E2 13 27 (2 ^ 22))
    (zv : List FE2) (hz1 : o.z = gv ((zv.take 14).map FE2.toE2)) (hz2 : o.z' = gv ((zv.drop 14).map FE2.toE2))
    (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin 27, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (wGlueE2Std_2L 9 5 13 27 22 w o).2 (x.map FE2.toE2) =
      FE2.toE2 (glueF2 φ (zv.take 14) (zv.drop 14) lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * eqL o.z (x.map FE2.toE2) +
    o.lam ^ 2 * eqL o.z' (x.map FE2.toE2) +
    ∑ k : Fin 27, o.lam ^ ((k : ℕ) + 3) * colL 14 (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin 27, colL 14 (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF 14 (pk k) (by decide) x]
  have hsum : ∑ k : Fin 27, FE2.toE2 lam ^ ((k : ℕ) + 3) * FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x) =
      FE2.toE2 lam * ∑ k ∈ range 27, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF 14 (nwF (kOfNat (pk k))) x)) 27,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [hcol, hlam, hsum, ← (toE2_psum lam (fun k => colLF 14 (nwF (kOfNat (pk k))) x) 27).1]
  rw [hφ, hz1, hz2, ← toE2_eqLF 14 (zv.take 14) x, ← toE2_eqLF 14 (zv.drop 14) x,
    glueF2, pow_two, toE2_add', toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', toE2_mul']

/-- Fast level-1 final row check for `finLeaf4Std` (`ht = 20`, `c = 6`, `t = 20`, `κ = 9`, `ℓ = 5`). -/
def finRowsOK4 (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin 20, foldRowF (FE2.ofK (kOfNat (posNF 20 6 qv k))) 5 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF 9 5 s (nwF (kOfNat (posNF 20 6 qv k))))

private theorem finRowsOK4_iff (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOK4 π rs s qv r = true ↔ ∀ k : Fin finLeaf4Std.Fv.t,
      finLeaf4Std.fv (rs.map RndF.dec) (fPos finLeaf4Std.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLeaf4Std.Fv.fpoly (s.map FE2.toE2) lane0).eval
          (finLeaf4Std.Fv.dom (fPos finLeaf4Std.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOK4
  rw [decide_eq_true_iff]
  change (∀ k : Fin 20, _) ↔ ∀ k : Fin 20,
    fv4KStd lane4E2 20 5 (by norm_num) (rs.map RndF.dec)
        (posE2 20 6 4 20 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
      (fpolyE 9 5 (s.map FE2.toE2) lane0).eval
        (domE 20 (by norm_num) (posE2 20 6 4 20 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0) k))
  refine forall_congr' fun k => ?_
  have hp := posE2_val 20 6 4 20 (by norm_num) (by norm_num) qv k
  rw [fv4KStd_eq rs _ π r k (posNF 20 6 qv k) hp,
    domE_eq 20 (by norm_num) _ _ hp,
    fpolyEval_eq 9 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

private theorem roundsPT_eq_roundsP (g : ℕ) (hg : g ≤ 64) (n : ℕ) :
    roundsPT chalE2T (2 ^ (64 - g)) n = Lvm6.Whir.roundsP Lvm6.Whir.chalE2 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold roundsPT Lvm6.Whir.roundsP roundPT Lvm6.Whir.roundP
    rw [ih, Lvm6.Whir.chalE2T_toChal,
      show chalE2T.grpT (2 ^ (64 - g)) 1 = Lvm6.Whir.chalE2.grp g 1 from Lvm6.grp6T_two_pow hg 1]

/-- Fast level-1 final verifier (`finLeaf4Std`, `gFold = 16`, `finalLen = 517`, `gQ = 20`, `t = 20`, 9-rd sumcheck). -/
def fFin4 (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  Lvm6.V.VF.bind (fRounds 16 5) fun rs =>
  Lvm6.V.VF.bind (fE2Reads 517) fun s =>
  Lvm6.V.VF.bind fSep fun _ =>
  Lvm6.V.VF.bind (fGrp 20 3) fun qv =>
  Lvm6.V.VF.bind (fQuery 1 (posListF 20 6 20 qv)) fun r => fun π tr =>
    if finRowsOK4 π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 5 rs ++ y)) (mleLF 9 s) 9 [] (foldsCF 5 rs σ) π tr
    else none

private theorem tw_fin4 (w : WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 9 5 w φ) :
    TwinF id (finPS WtE chalE2T finLeaf4Std.Fv finLeaf4Std.Tf finLeaf4Std.Tq finLeaf4Std.i 5
      finLeaf4Std.fv finLeaf4Std.chk w (FE2.toE2 σ)) (fFin4 φ σ) := by
  unfold finPS fFin4
  have hrds : roundsPT chalE2T finLeaf4Std.Tf 5 = Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 5 :=
    roundsPT_eq_roundsP 16 (by decide) 5
  have hgrp : chalE2T.grpT finLeaf4Std.Tq finLeaf4Std.Fv.kq = Lvm6.Whir.chalE2.grp 20 3 :=
    Lvm6.grp6T_two_pow (g := 20) (by decide) 3
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (fPos finLeaf4Std.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 20 6 20 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 20 6 4 20 (by norm_num) (by norm_num) qv k)
  rw [hrds, hgrp]
  refine tw_bind (tw_rounds 16 5) fun rs => tw_bind (Lvm6.V.tw_readFs 517) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grp 20 3) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 1 (posListF 20 6 20 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOK4 π rs s qv r = true
  · rw [ite_eq_left hok, ite_eq_left ((finRowsOK4_iff π rs s qv r).mp hok)]
    exact tw_sumP 2 (wFolds WtE 5 (rs.map RndF.dec) w).2
      (mleL (msgOf 9 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 9 s) (wFolds_val 5 rs w φ (MA_le 5 9 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 9 s x).symm) 9 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [ite_eq_right hok, ite_eq_right (fun h => hok ((finRowsOK4_iff π rs s qv r).mpr h)), Lvm6.V.replayP_fail]
    exact Option.Rel.none

/-- Fast 21-variable zero-padding in `FE2` (matching `padN 21`). -/
def padF21 (y : List FE2) : List FE2 := List.ofFn fun i : Fin 21 => y.getD i 0

private theorem padN21_map (x : List FE2) : padN 21 (x.map FE2.toE2) = (padF21 x).map FE2.toE2 :=
  List.ext_getElem (by simp [padN, padF21]) fun i _ _ => by
    simp only [padN, padF21, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

/-- Fast 2-level 4-ary WHIR opening (`open4Leaf` if `isPure = false`, `open4Pure` if `isPure = true`). -/
def fOpen4 (isPure : Bool) (cl : FClaim) : VF Bool :=
  let φ0 : List FE2 → FE2 := fun y => cl.f ((padF21 y).drop 7 ++ (padF21 y).take 7)
  Lvm6.V.VF.bind (fRounds 16 7) fun rs =>
  Lvm6.V.VF.bind (fE2Reads 7) fun hi =>
  Lvm6.V.VF.bind fSep fun _ =>
  Lvm6.V.VF.bind (fCommit 20 64) fun _ =>
  Lvm6.V.VF.bind (fDraws 28) fun zv =>
  Lvm6.V.VF.bind fReadF fun y =>
  Lvm6.V.VF.bind fReadF fun y' =>
  Lvm6.V.VF.bind (fGrp 21 5) fun qv =>
  Lvm6.V.VF.bind (fGrp 16 0) fun lv =>
  Lvm6.V.VF.bind (fQuery 0 (posListF 22 5 27 qv)) fun r => fun π tr =>
    let lam := lv.getD 0 0
    let cSum := lam * (psum lam (fun k => valAtF 14 7 rs hi (posNF 22 5 qv k) (lane4KF isPure π r r.os[k]?)) 27).1
    let σ1 := foldsCF 7 rs cl.v + lam * y + lam * lam * y' + cSum
    let φ1 := glueF2 (fun z => φ0 (alphasF 7 rs ++ z)) (zv.take 14) (zv.drop 14) lam (posNF 22 5 qv)
    fFin4 φ1 σ1 π tr

private theorem ood2Split_gv28 (zv : List FE2) (hzv : zv.length = 28) :
    (ood2Split (midLeaf4Std.L) (gv (zv.map FE2.toE2))).1 = gv ((zv.take 14).map FE2.toE2) ∧
    (ood2Split (midLeaf4Std.L) (gv (zv.map FE2.toE2))).2 = gv ((zv.drop 14).map FE2.toE2) := by
  constructor
  · funext ⟨i, hi⟩
    have hi14 : i < 14 := hi
    simp [ood2Split, gv, Fin.appendEquiv, List.getD_eq_getElem?_getD, hi14]
  · funext ⟨i, hi⟩
    have hi14 : i < 14 := hi
    change (zv.map FE2.toE2).getD (14 + i) 0 = ((zv.drop 14).map FE2.toE2).getD i 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]

private theorem tw_open4_mid (isPure : Bool) (pl : PLv) (cl : FClaim) (hma : cl.dec.Multiaffine 21) :
    TwinF id (lad4PStd (mid4KStd (if isPure then lane4KContig 98 else lane4KTree96)
        (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64 pl
        13 7 22 9 5 20 5 27 5 (24137 - 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      finLeaf4Std (w₀4 cl.dec) cl.dec.2) (fOpen4 isPure cl) := by
  have hWok0 : wokE 14 7 (w₀4 cl.dec) := ⟨rfl, MA_w₀4 cl.dec hma⟩
  have hφ0 : ∀ x : List FE2, (w₀4 cl.dec).2 (x.map FE2.toE2) =
      FE2.toE2 (cl.f ((padF21 x).drop 7 ++ (padF21 x).take 7)) := fun x => by
    show FE2.toE2 (cl.f (((padN 21 (x.map FE2.toE2)).drop 7 ++ (padN 21 (x.map FE2.toE2)).take 7).map FE2.ofE2)) = _
    rw [padN21_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold lad4PStd tailP2_4ary mid4KStd fOpen4
  dsimp only
  rw [show (2 ^ 48 : ℕ) = 2 ^ (64 - 16) by decide,
    show (2 ^ 43 : ℕ) = 2 ^ (64 - 21) by decide,
    roundsPT_eq_roundsP 16 (by decide) 7, draws4E2_eq_drawsE2,
    show chalE2T.grpT (2 ^ (64 - 21)) (tailE2 13 7 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).kq = Lvm6.Whir.chalE2.grp 21 5 from
      Lvm6.grp6T_two_pow (by decide) 5,
    show chalE2T.grpT (2 ^ (64 - 16)) 0 = Lvm6.Whir.chalE2.grp 16 0 from Lvm6.grp6T_two_pow (by decide) 0]
  have hbindAssoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  refine tw_bind (tw_rounds 16 7) fun rs => ?_
  rw [hbindAssoc]; refine tw_bind (Lvm6.V.tw_readFs 7) fun hi => ?_
  rw [hbindAssoc]; refine tw_bind tw_sep fun _ => ?_
  rw [hbindAssoc]; refine tw_bind (tw_commit 20 64) fun _ => ?_
  rw [hbindAssoc]; refine twP_bind (twP_draws 28) fun zv hzv => ?_
  rw [hbindAssoc]; refine tw_bind tw_e2Read fun y => ?_
  rw [hbindAssoc]; refine tw_bind tw_e2Read fun y' => ?_
  rw [hbindAssoc]; refine tw_bind (tw_grp 21 5) fun qv => ?_
  rw [hbindAssoc]; refine tw_bind (tw_grp 16 0) fun lv => ?_
  set L0 := tailE2 13 7 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hps : (List.ofFn fun k => (qPos L0 (qv.map FE2.toE2) k : ℕ)) = posListF 22 5 27 qv :=
    congrArg List.ofFn (funext fun k => posE2_val 22 5 6 27 (by norm_num) (by norm_num) qv k)
  rw [hps, hbindAssoc]
  refine tw_bindR (twin_query 0 (posListF 22 5 27 qv)) fun π r rows hr tr => ?_
  subst hr
  dsimp only [Bind.bind, VerifierProgram.bind]
  set lam := lv.getD 0 0
  set o : TailOut2 E2 13 27 (2 ^ 22) :=
    ⟨hi.map FE2.toE2, (ood2Split L0 (gv (zv.map FE2.toE2))).1,
      (ood2Split L0 (gv (zv.map FE2.toE2))).2, FE2.toE2 y, FE2.toE2 y',
      qPos L0 (qv.map FE2.toE2), (lv.map FE2.toE2).getD 0 0,
      ∑ k : Fin 27, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
        vals4KStd (if isPure then lane4KContig 98 else lane4KTree96) 22 7 14 (by norm_num)
          (rs.map RndF.dec) (hi.map FE2.toE2) (qPos L0 (qv.map FE2.toE2)) (r.dec π) k⟩
  have hlam : o.lam = FE2.toE2 lam := (toE2_getD lv 0).symm
  obtain ⟨hz1, hz2⟩ := ood2Split_gv28 zv hzv
  have hcSum : o.cSum = FE2.toE2 (lam * (psum lam (fun k => valAtF 14 7 rs hi (posNF 22 5 qv k) (lane4KF isPure π r r.os[k]?)) 27).1) := by
    show ∑ k : Fin 27, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) * _ = _
    have hterm : ∀ k : Fin 27,
        ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
          vals4KStd (if isPure then lane4KContig 98 else lane4KTree96) 22 7 14 (by norm_num)
            (rs.map RndF.dec) (hi.map FE2.toE2) (qPos L0 (qv.map FE2.toE2)) (r.dec π) k =
        FE2.toE2 lam * (FE2.toE2 lam ^ ((k : ℕ) + 2) *
          FE2.toE2 (valAtF 14 7 rs hi (posNF 22 5 qv k) (lane4KF isPure π r r.os[(k : ℕ)]?))) := fun k => by
      have hv := vals4KStd_eq isPure rs hi (qPos L0 (qv.map FE2.toE2)) π r k
        (posNF 22 5 qv k) (posE2_val 22 5 6 27 (by norm_num) (by norm_num) qv k)
      calc _ = FE2.toE2 lam ^ ((k : ℕ) + 3) *
            FE2.toE2 (valAtF 14 7 rs hi (posNF 22 5 qv k) (lane4KF isPure π r r.os[(k : ℕ)]?)) :=
            congrArg₂ (· * ·) (congrArg (· ^ ((k : ℕ) + 3)) (toE2_getD lv 0).symm) hv
        _ = _ := by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) *
      FE2.toE2 (valAtF 14 7 rs hi (posNF 22 5 qv k) (lane4KF isPure π r r.os[k]?))) 27,
      toE2_mul', (toE2_psum lam _ 27).1]
  have hσEq : gluedCSum (foldsC 7 (rs.map RndF.dec) cl.dec.2) o.y o.y' o.lam o.cSum =
      FE2.toE2 (foldsCF 7 rs cl.v + lam * y + lam * lam * y' +
        lam * (psum lam (fun k => valAtF 14 7 rs hi (posNF 22 5 qv k) (lane4KF isPure π r r.os[k]?)) 27).1) := by
    unfold gluedCSum
    rw [show cl.dec.2 = FE2.toE2 cl.v from rfl, foldsC_eq 7 rs cl.v, hlam, hcSum, pow_two]
    simp only [toE2_add', toE2_mul']; rfl
  have hwr1 : WR 9 5 (wGlueE2Std_2L 9 5 13 27 22 (wFolds WtE 7 (rs.map RndF.dec) (w₀4 cl.dec)) o)
      (glueF2 (fun z => cl.f ((padF21 (alphasF 7 rs ++ z)).drop 7 ++ (padF21 (alphasF 7 rs ++ z)).take 7))
        (zv.take 14) (zv.drop 14) lam (posNF 22 5 qv)) := by
    refine ⟨hglue_E2Std_2L (by norm_num) (w₀4 cl.dec) hWok0 _ o, fun x => ?_⟩
    exact wGlueE2Std_2L_eq _ (fun z => cl.f ((padF21 (alphasF 7 rs ++ z)).drop 7 ++ (padF21 (alphasF 7 rs ++ z)).take 7))
      (fun z => wFolds_val 7 rs (w₀4 cl.dec) _ (MA_le 7 14 (w₀4 cl.dec).2 hWok0.2) hφ0 z)
      o zv hz1 hz2 lam hlam (posNF 22 5 qv) (fun k => posE2_val 22 5 6 27 (by norm_num) (by norm_num) qv k) x
  change Option.Rel _ _ (replayP (finPS WtE chalE2T finLeaf4Std.Fv finLeaf4Std.Tf finLeaf4Std.Tq finLeaf4Std.i 5
    finLeaf4Std.fv finLeaf4Std.chk (wGlueE2Std_2L 9 5 13 27 22 (wFolds WtE 7 (rs.map RndF.dec) (w₀4 cl.dec)) o)
    (gluedCSum (foldsC 7 (rs.map RndF.dec) cl.dec.2) o.y o.y' o.lam o.cSum)) _)
  rw [hσEq]
  exact tw_fin4 _ _ _ hwr1 π tr

private theorem tw_open4 (isPure : Bool) (cl : FClaim) (hma : cl.dec.Multiaffine 21) :
    TwinF id (lad4PStd (if isPure then midPure4Std else midLeaf4Std) finLeaf4Std (w₀4 cl.dec) cl.dec.2)
      (fOpen4 isPure cl) := by
  cases isPure
  · exact tw_open4_mid false whir4_leaf_static449.levels cl hma
  · exact tw_open4_mid true whir4_pure_static449.levels cl hma

/-! ### 6h. Top-Level Concrete Fast Verifier Twins (`fLeaf4Concrete`, `fPure4Concrete`) -/

/-- Full fast executable `Leaf4` (`b = 0`) verifier in `Lvm6.V.VF`. -/
def fLeaf4VF (x : Hdr4) : VF Bool :=
  Lvm6.V.VF.bind (fCommit4 96) fun c0 =>
  Lvm6.V.VF.bind (fTree4Leaf x) fun t =>
  Lvm6.V.VF.bind (fRing4 16 t.1 (c0 ++ t.2)) fun cl =>
  fOpen4 false cl

/-- Full fast executable `Pure4` (`b = 1` if `isB2 = false`, `b = 2` if `isB2 = true`) verifier in `Lvm6.V.VF`
(using `inner4PhiBoth` = `phiFastPure4` + `phiFastLeaf4`!). -/
def fPure4VF (isB2 : Bool) (x : Hdr4) : VF Bool :=
  Lvm6.V.VF.bind (fCommit4 98) fun c0 =>
  Lvm6.V.VF.bind (fSponge4Pure isB2) fun s =>
  Lvm6.V.VF.bind (fTyped4Pure isB2 x) fun ty =>
  Lvm6.V.VF.bind (fRing4 17 s.1 (c0 ++ s.2 ++ ty)) fun cl =>
  fOpen4 true cl

/-- **Concrete fast executable `Leaf4` (`b = 0`) transcript verifier `fLeaf4Concrete : Hdr4 → VF4 Bool`**. -/
def fLeaf4Concrete (x : Hdr4) : VF4 Bool := ofVF (fLeaf4VF x)

/-- **Concrete fast executable `Pure4` (`b ∈ {1, 2}`) transcript verifier `fPure4Concrete : Bool → Hdr4 → VF4 Bool`**. -/
def fPure4Concrete (isB2 : Bool) (x : Hdr4) : VF4 Bool := ofVF (fPure4VF isB2 x)

/-- Mode `b = 0` (`Leaf4`): `fLeaf4Concrete` refines `progInner4 inner4Phases 0 x` (`Twin4 Eq`)! -/
theorem twin4_leaf4 (x : Hdr4) : Twin4 Eq (progInner4 inner4Phases 0 x) (fLeaf4Concrete x) := by
  refine twin4_of_twinF ?_
  unfold progInner4 inner4Phases fLeaf4VF
  refine twP_bind (twP_commit4 96) fun c0 hc0 => ?_
  refine twP_bind (twP_tree4Leaf x) fun t ⟨hsl, ht2⟩ => ?_
  have hst : ∀ c ∈ c0 ++ t.2, c.dec.Multiaffine 21 := fun c hc => by
    rcases List.mem_append.mp hc with h1 | h2; exact hc0 c h1; exact ht2 c h2
  have hring := twP_ring4 16 t.1 (c0 ++ t.2) hsl hst
  rw [List.map_append] at hring
  refine twP_bind hring fun cl hcl => ?_
  exact tw_open4 false cl hcl

private theorem twin4_pure4 (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (isB2 : Bool) (x : Hdr4) :
    Twin4 Eq (progInner4 inner4Phases (if isB2 then 2 else 1) x) (fPure4Concrete isB2 x) := by
  refine twin4_of_twinF ?_
  have hp : progInner4 inner4Phases (if isB2 then 2 else 1) x =
      (commit4 98 >>= fun c0 => sponge4Pure isB2 x >>= fun s => typed4Pure isB2 x >>= fun ty =>
        ring4 17 s.1 (c0 ++ s.2 ++ ty) >>= fun cl => open4Pure cl) := by
    cases isB2 <;> rfl
  rw [hp]; unfold fPure4VF
  refine twP_bind (twP_commit4 98) fun c0 hc0 => ?_
  refine twP_bind (twP_sponge4Pure isB2 x) fun s ⟨hsl, hs2⟩ => ?_
  refine twP_bind (twP_typed4Pure hSL hSP isB2 x) fun ty hty => ?_
  have hst : ∀ c ∈ c0 ++ s.2 ++ ty, c.dec.Multiaffine 21 := fun c hc => by
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2; exact hc0 c h1; exact hs2 c h2
    · exact hty c h3
  have hring := twP_ring4 17 s.1 (c0 ++ s.2 ++ ty) hsl hst
  rw [List.map_append, List.map_append] at hring
  refine twP_bind hring fun cl hcl => ?_
  exact tw_open4 true cl hcl

/-- Mode `b = 1` (Step-2 `Pure4`, `Leaf4 + Leaf4`): `fPure4Concrete false` refines `progInner4 inner4Phases 1 x`! -/
theorem twin4_pure4_step2 (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x : Hdr4) :
    Twin4 Eq (progInner4 inner4Phases 1 x) (fPure4Concrete false x) :=
  twin4_pure4 hSL hSP false x

/-- Mode `b = 2` (Steps-3..15 `Pure4`, `Pure4 + Leaf4`): `fPure4Concrete true` refines `progInner4 inner4Phases 2 x`! -/
theorem twin4_pure4_rec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x : Hdr4) :
    Twin4 Eq (progInner4 inner4Phases 2 x) (fPure4Concrete true x) :=
  twin4_pure4 hSL hSP true x

/-- **Rich concrete `VInner4` interactive-extraction theorem (`μI_inner4_extract_rich`)**:
specializes `μI_inner4_final_rich` to `(fLeaf4Concrete, fPure4Concrete)`! -/
theorem μI_inner4_extract_rich {L : Log} {vk c : Digest} {π : Proof}
    (hb : ¬ FullBad4 L) (hμ : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    ∃ (nsFin : NS4) (h : List Ev),
      ExtInner4 (Lvm.u64At π 8) (hdr4OfProof π) h ∧
      RGInner4 (Lvm.u64At π 8) h ∧
      WalkHist4 L π (Lvm.u64At π 8) nsFin h :=
  μI_inner4_final_rich (fun _ _ => twin4_leaf4) twin4_pure4_step2 twin4_pure4_rec hb hμ hacc

/-- **Concrete `VInner4` interactive-extraction theorem (`μI_inner4_extract`)**:
specializes `μI_inner4_final` to `(fLeaf4Concrete, fPure4Concrete)`! -/
theorem μI_inner4_extract {L : Log} {vk c : Digest} {π : Proof}
    (hb : ¬ FullBad4 L) (hμ : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    ∃ h : List Ev, ExtInner4 (Lvm.u64At π 8) (hdr4OfProof π) h :=
  μI_inner4_final (fun _ _ => twin4_leaf4) twin4_pure4_step2 twin4_pure4_rec hb hμ hacc

end Lvm6.Inner4Ary.Whir4Ext
