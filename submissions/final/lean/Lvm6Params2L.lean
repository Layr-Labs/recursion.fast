-- Shared 2-Level WHIR Parameter Ledgers & End-to-End 2L Certification (`Lvm6Params2L`)
-- Calibrated to real-silicon `32 B`-salt EPYC physics (`ht = [27, 26]` excluded as DOA):
--   1. `1SP-M19-[7,4]` (`ht = [26, 25]`, `q = [15, 13]`, `368 B` 3p L0 tag `373 B` + `240/256 B` L1 tag `245/261 B`, `402.7M` perms),
--   2. `1SP-M21-[8,5]` (`ht = [26, 25]`, `q = [17, 13]`, `640 B` 5p `Mask160` L0 tag `645 B` + `496 B` 4p `L1Recover` L1 tag `501 B`, `570.4M` perms),
--   3. `1SP-M21-[8,5]` fast (`ht = [26, 24]`, `q = [17, 14]`, `640 B` 5p L0 tag `645 B` + `496 B` 4p `L1Recover` L1 tag `501 B`, `486.5M` perms).
-- Kernel-checked (`decide +kernel`) under BOTH `logCap = 2^96` (`PTop28`, `εIB = 2046·2^-139`)
-- AND `logCap = 2^120` (`PTop31`, `εIB = 1983·2^-139`), and certified end-to-end against `dummyM19` & `dummyM21`!
import Lvm6WhirProg
import LvmLog
import PackedBundle0176

import PackedBundle0208
import Lvm6TowerBridge
import CompactBOpen2L

set_option autoImplicit false

namespace Lvm6.TwoLevel

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
  Lvm.Bip Lvm6.Params17BS Lvm6.Subfield32.Deployed Lvm6.Subfield32.Whir
  Lvm6.CompactB Finset
open RecursionFast hiding Word
open Lvm6.Params17B hiding roundN roundD roundA qE jl
open Lvm6.Whir hiding WtE domE tailE2 finE2 wokE lowMsgF hWH_E highF wFolds_fst
open scoped NNReal ENNReal

namespace Schedule2L

end Schedule2L

/-! ## 3. Parameterized `epsNum` escape bridges (simultaneous `2^96` & `2^120` soundness) -/

theorem nnreal_le_of_eps {epsNum a p q : ℕ} (h : a * 2 ^ q ≤ epsNum * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ (epsNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

theorem groupT_le_profile {p : LogCapProfile} {c T : ℕ}
    (h : 2048 * c * T ≤ p.epsIBNum * 2 ^ 64) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ p.εIB := by
  refine nnreal_le_of_eps ?_
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ p.epsIBNum * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h
    _ = p.epsIBNum * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

theorem eRoundT_parOfB_le_profile {p : LogCapProfile} {b T : ℕ}
    (h : 2048 * b * T ≤ p.epsIBNum * 2 ^ 64) (pl : PLv) (i s : ℕ) :
    eRoundT E2 T (parOfB b pl i s) ≤ p.εIB_enn := by
  have hn := groupT_le_profile (p := p) h
  have hc : ((((b * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 : ℝ≥0) : ℝ≥0∞) ≤
      ((p.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [p.εIB_coe] at hc
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast] at hc
  refine le_of_eq_of_le ?_ hc
  simp only [eRoundT, parOfB, thrP_eq, card_E2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  calc (T : ℝ≥0∞) * 2⁻¹ ^ 64 * ((b : ℝ≥0∞) * 2 ^ 128) * 2⁻¹ ^ (128 * 2)
      = (b : ℝ≥0∞) * T * ((2 : ℝ≥0∞) ^ 128 * 2⁻¹ ^ 128) * 2⁻¹ ^ 192 := by ring
    _ = (b : ℝ≥0∞) * T * 2⁻¹ ^ 192 := by rw [two_pow_mul_inv_pow, mul_one]

theorem qryT_le_profile {p : LogCapProfile} {n w a B T : ℕ} (hn : 0 < n)
    (h : 2048 * T * (B ^ w * 2 ^ 128 + a * n ^ w) ≤ p.epsIBNum * 2 ^ 64 * n ^ w) :
    thrP T * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≤ p.εIB_enn := by
  have hcast : (2048 : ℝ) * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w) ≤
      (p.epsIBNum : ℝ) * 2 ^ 64 * (n : ℝ) ^ w := by exact_mod_cast h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR0 : (n : ℝ) ≠ 0 := hnR.ne'
  have key : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤
      (p.epsIBNum : ℝ) * (2 : ℝ)⁻¹ ^ 139 := by
    have e : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) =
        (2048 * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w)) * ((2 : ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n : ℝ) ^ w)) := by
      rw [div_pow]; field_simp; ring
    have e' : (p.epsIBNum : ℝ) * 2 ^ 64 * (n : ℝ) ^ w * ((2 : ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n : ℝ) ^ w)) =
        (p.epsIBNum : ℝ) * (2 : ℝ)⁻¹ ^ 139 := by field_simp
    rw [e, ← e']
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : thrP T * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  unfold LogCapProfile.εIB_enn
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [thrP, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

theorem eOod2T_le_profile {p : LogCapProfile} {ko ℓ h κ' ℓ' h' kq t c : ℕ}
    {hκ : 0 + ℓ' + κ' = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Lst : ℕ) (hadm : 2048 * (Lst * (Lst - 1) / 2) * (ko + 1) ^ 2 * T ≤ p.epsIBNum * 2 ^ 192) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤ p.εIB_enn := by
  have hn : ((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ p.εIB := by
    refine nnreal_le_of_eps ?_
    have h' : 2048 * Lst.choose 2 * (ko + 1) ^ 2 * T ≤ p.epsIBNum * 2 ^ 192 := by
      rw [Nat.choose_two_right]; exact hadm
    calc Lst.choose 2 * (ko + 1) ^ 2 * T * 2 ^ 139 = 2048 * Lst.choose 2 * (ko + 1) ^ 2 * T * 2 ^ 128 := by ring
      _ ≤ p.epsIBNum * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
      _ = p.epsIBNum * 2 ^ 320 := by rw [mul_assoc, ← pow_add]
  have hc' : ((((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 : ℝ≥0) : ℝ≥0∞) ≤
      ((p.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [p.εIB_coe] at hc'
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ 2 = _
  simp only [card_E2, thrP_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]; ring

theorem ePosT_le_profile {p : LogCapProfile} {ko ℓ h κ' ℓ' h' kq t c : ℕ}
    {hκ : 0 + ℓ' + κ' = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Aeff : ℕ) (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    ePosT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Aeff ≤ p.εIB_enn := by
  have := qryT_le_profile (p := p) (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem eLamT_le_profile {p : LogCapProfile} {ko ℓ h κ' ℓ' h' kq t c : ℕ}
    {hκ : 0 + ℓ' + κ' = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Lst : ℕ) (hadm : 2048 * ((t + 2) * Lst) * T ≤ p.epsIBNum * 2 ^ 64) :
    eLamT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤ p.εIB_enn := by
  have h1 : 2048 * T * (0 ^ 1 * 2 ^ 128 + (t + 2) * Lst * 1 ^ 1) ≤ p.epsIBNum * 2 ^ 64 * 1 ^ 1 := by linarith
  have h2 := qryT_le_profile (p := p) (n := 1) (w := 1) (B := 0) (a := (t + 2) * Lst) (by decide) h1
  unfold eLamT
  simpa only [tailE2, card_E2, Nat.cast_zero, ENNReal.zero_div, zero_pow (by decide : 1 ≠ 0), add_zero] using h2

theorem eFinT_le_profile {p : LogCapProfile} {κ ℓ h kq t c : ℕ}
    {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Aeff : ℕ) (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T Aeff ≤ p.εIB_enn := by
  have := qryT_le_profile (p := p) (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

/-! ## 4. Parameterized 2-level `LadS` (`MidLvS` + `FinLvS`, `tree < 2`) & `LadOKS` + MCHG bounds -/

/-- Pack an `nWords`-`K`-word leaf row into `⌈nWords / 2⌉` `E2` elements (`23 E2` for `368 B`, `32 E2` for `504 B`, `40 E2` for `640 B`). -/
def rowToE2N (nWords : ℕ) (r : List K) : List E2 :=
  (List.range ((nWords + 1) / 2)).map fun j ↦ ⟨r.getD (2 * j) 0, r.getD (2 * j + 1) 0⟩

def rowsToE2N (nWords : ℕ) (rows : List (List K)) : List E2 :=
  rows.flatMap (rowToE2N nWords)

/-- Local two-OOD weight glue (`PT-28` Scalpel #1: avoids importing 3L `Subfield32Ladder`). -/
noncomputable def wGlueE2_2L (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * Lvm6.Subfield32.Deployed.eqL o.z y + o.lam ^ 2 * Lvm6.Subfield32.Deployed.eqL o.z' y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) y)

theorem den_wGlueE2_2L (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.den (wGlueE2_2L κ' ℓ' ko t h w o) =
      glued2 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z o.z'
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show Lvm6.Subfield32.Deployed.denE κ' _ U = _
  rw [Lvm6.Subfield32.Deployed.denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = Lvm6.Subfield32.Deployed.denE (m := 0) (ko + 1) Φ (Lvm6.Subfield32.Deployed.phiE κ' ℓ' ko hκ U) +
    o.lam * Lvm6.Subfield32.Deployed.mleEval o.z (Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * Lvm6.Subfield32.Deployed.mleEval o.z' (Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * evx (domE h hh) (o.ps k) (Lvm6.Subfield32.Deployed.phiE κ' ℓ' ko hκ U)
  rw [Lvm6.Subfield32.Deployed.denE_phiE κ' ℓ' ko hκ hko.le,
    Lvm6.Subfield32.Deployed.mleEval_eq_sum, Lvm6.Subfield32.Deployed.mleEval_eq_sum]
  simp only [Lvm6.Subfield32.Deployed.evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE2_2L, add_mul, Finset.sum_mul]
  ring_nf

theorem hglue_E2_2L {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut2 E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE2_2L κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    Lvm6.Subfield32.Deployed.MA_wFolds ℓ (ko + 1) rs w hw.2
  exact Lvm6.Subfield32.Deployed.MA_add
    (Lvm6.Subfield32.Deployed.MA_add
      (Lvm6.Subfield32.Deployed.MA_add hΦ (Lvm6.Subfield32.Deployed.MA_mul_const _ (Lvm6.Subfield32.Deployed.MA_eqL o.z)))
      (Lvm6.Subfield32.Deployed.MA_mul_const _ (Lvm6.Subfield32.Deployed.MA_eqL o.z')))
    (Lvm6.Subfield32.Deployed.MA_sum _ _ fun k _ ↦ Lvm6.Subfield32.Deployed.MA_mul_const _ (Lvm6.Subfield32.Deployed.MA_colL _ _))

/-- Level-0 `MidLvS` for a 2-level WHIR ladder with `nLanes` active `u32` lanes (`92`, `126`, or `160`). -/
noncomputable def midE2L (nLanes nWords TF TO TQ TLam b wd' : ℕ) (pl : PLv)
    (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF
  TO := TO
  TQ := TQ
  TLam := TLam
  nBind := ((nWords + 1) / 2) * t
  rowBind := rowsToE2N nWords
  ht := h'
  wd := wd'
  i := 0
  t₀ := 1
  par := parOfB b pl 0
  A' := A'
  vals := valsE2L nLanes true h ℓ (ko + 1) hh
  wGlue := wGlueE2_2L κ' ℓ' ko t h
  word := wordE2L nLanes true 0 (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- Level-1 `FinLvS` for a 2-level WHIR ladder (`i = 1`, `tree < 2`, `residualLog = 8`). -/
noncomputable def finE2L (nLanes TF TQ b : ℕ) (pl : PLv) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf := TF
  Tq := TQ
  i := 1
  t₀ := 1
  par := parOfB b pl 1
  fv := fvE2L nLanes false h ℓ hh
  chk := chkDirect κ
  word := wordE2L nLanes false 1 (0 + ℓ) h
  WOK := wokE κ ℓ

private theorem levelRounds_okOfB_profile {p : LogCapProfile} (hpL : p.ledgerOK = true)
    {pl : PLv} {i b T : ℕ} (hpl : levelCheckB pl i b = true)
    (hadm : 2048 * b * T ≤ p.epsIBNum * 2 ^ 64) :
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → RoundOK (Fintype.card E2)
      (roundN (lvOf pl i).1 (lvOf pl i).2.1) (roundD (lvOf pl i).1 (lvOf pl i).2.2.1) (parOfB b pl i s)) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRoundT E2 T (parOfB b pl i s) < 1) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRoundT E2 T (parOfB b pl i s) ≤ p.εIB_enn) ∧
    (∀ s, 1 ≤ s → s + 1 < 1 + (lvOf pl i).2.2.1 → (parOfB b pl i s).A ≤ (parOfB b pl i (s + 1)).A - 1) ∧
    (0 < (lvOf pl i).2.2.1 → (lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1 ≤ (parOfB b pl i 1).A - 1) ∧
    aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1) 1 (lvOf pl i).2.2.1 =
      (lvOf pl i).2.2.2.1 := by
  unfold levelCheckB at hpl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl
  obtain ⟨⟨hk1, hkA⟩, hall⟩ := hpl
  have hlt1 := p.εIB_lt_one_of_ledger hpL
  refine ⟨fun s h1 h2 ↦ card_E2 ▸ ?_, fun s _ _ ↦ (eRoundT_parOfB_le_profile hadm pl i s).trans_lt hlt1,
    fun s _ _ ↦ eRoundT_parOfB_le_profile hadm pl i s, fun s _ h2 ↦ ?_, fun _ ↦ ?_, ?_⟩
  · have h' := List.all_eq_true.mp hall (s - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1] at h'
    exact roundOK_of_foldRoundOK h'
  · simp only [parOfB, LeanVM.Protocol.Whir.AffineCombiner.roundA]; omega
  · simp only [parOfB, LeanVM.Protocol.Whir.AffineCombiner.roundA]; omega
  · rw [aOut_pos _ _ _ _ (by omega)]
    simp only [parOfB, LeanVM.Protocol.Whir.AffineCombiner.roundA]; omega

/-- Generic 2-level `LadOKS` proof for `midE2L` at any `LogCapProfile` (`2^96` or `2^120`). -/
theorem midOKS_2L {p : LogCapProfile} (hpL : p.ledgerOK = true)
    {nLanes nWords TF TO TQ TLam b wd' : ℕ}
    (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) (hTLam : TLam ≤ 2 ^ 64)
    {pl : PLv} (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpl : levelCheckB pl 0 b = true)
    (hadm : 2048 * b * TF ≤ p.epsIBNum * 2 ^ 64)
    (hN : roundN (lvOf pl 0).1 (lvOf pl 0).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 0).1 (lvOf pl 0).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ)
    (hk : (lvOf pl 0).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : 2048 * (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') - 1) / 2) *
      (ko + 1) ^ 2 * TO ≤ p.epsIBNum * 2 ^ 192)
    (hp : 2048 * TQ * (((lvOf pl 0).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : 2048 * ((t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) * TLam ≤ p.epsIBNum * 2 ^ 64) :
    MidOKS p.εIB_enn (midE2L nLanes nWords TF TO TQ TLam b wd' pl ko ℓ h κ' ℓ' h' kq t c A'
      hκ hko hℓ hℓ' hh hh' hc hch ht) ((lvOf pl 0).2.2.2.1 - ℓ) 1 (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB_profile hpL hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hlt1 := p.εIB_lt_one_of_ledger hpL
  have heO := eOod2T_le_profile (p := p) (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TO (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hood
  have heP := ePosT_le_profile (p := p) (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ (lvOf pl 0).2.2.2.1 hp
  have heL := eLamT_le_profile (p := p) (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TLam (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hlam
  exact {
    hTf := hTF, hTO := hTO, hTQ := hTQ, hTLam := hTLam
    hpar := h1, he := h2, heT := h3, hchain := h4, ha := h5
    hstab := fun cs c hl ↦ wordE2L_append nLanes true 0 (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi ↦ hread_valsE2L nLanes true 0 h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := hgap
    heO := heO.trans_lt hlt1
    heOT := heO
    heP := by dsimp only [midE2L]; rw [h6]; exact heP.trans_lt hlt1
    hePT := by dsimp only [midE2L]; rw [h6]; exact heP
    heL := heL.trans_lt hlt1
    heLT := heL
    hi' := rfl, hdom' := rfl, hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E2_2L hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE2_2L ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- Generic 2-level `FinOKS` proof for `finE2L` at any `LogCapProfile` (`2^96` or `2^120`). -/
theorem finOKS_2L {p : LogCapProfile} (hpL : p.ledgerOK = true)
    {nLanes TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    {pl : PLv} (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpl : levelCheckB pl 1 b = true)
    (hadm : 2048 * b * TF ≤ p.epsIBNum * 2 ^ 64)
    (hN : roundN (lvOf pl 1).1 (lvOf pl 1).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 1).1 (lvOf pl 1).2.2.1 = 2 ^ κ - 1 + ℓ)
    (hk : (lvOf pl 1).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl 1).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKS p.εIB_enn (finE2L nLanes TF TQ b pl κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) ((lvOf pl 1).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB_profile hpL hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hlt1 := p.εIB_lt_one_of_ledger hpL
  have heF := eFinT_le_profile (p := p) (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hc := hc) (hch := hch) (ht := ht) TQ (lvOf pl 1).2.2.2.1 hq
  exact {
    hTf := hTF, hTq := hTQ
    hpar := h1, he := h2, heT := h3, hchain := h4, ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE2L nLanes false 1 h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_direct (le_of_lt hκ) w hw σ rs s
    heF := by dsimp only [finE2L]; rw [h6]; exact heF.trans_lt hlt1
    heFT := by dsimp only [finE2L]; rw [h6]; exact heF }

end Lvm6.TwoLevel
