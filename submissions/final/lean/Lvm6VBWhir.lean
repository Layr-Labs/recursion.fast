-- Shape B (3-level rate-jump WHIR): generalized 3-level ladder helpers (`midEOfW`, `midAtW`, `RowsOK3`, `finAt3`,
-- `ladAt3`) and Shape-B final-level bind `.B` after `readFs` (`finPB`, `ladPB`, `finSpecB`, `ladSpecB`, `openSpecLB`,
-- `ladSpecUB`), instantiated at `P17B` (`[6, 4, 5]`, `R = [6, 9, 13]`, `ht = [23, 22, 21]`, `tail = 8`).
import Lvm6WhirProgH
import Lvm6WhirPairSpec
import Lvm6FormatP17B

/-!
# The 3-level WHIR ladder of shape B

* `Whir.parOfG`, `Whir.levelCheckG`, `Whir.roundsCheckOfG`, `Whir.levelRounds_okOfG`, `Whir.finEOfIG`,
  `Whir.finOK_EOfIG`: `parOf`, `roundsCheckOf`, `levelRounds_okOf`, `finEOfI`, `finOK_EOfI` at a per-level fold grind
  `g ≥ 3` (budget `7·2^(g−3)`, per-round escape still `εI`); the grind-10 instances are the old ones (`parOfG_ten`,
  `roundsCheckOf_eq_G`, `finEOfI_eq_G`).
* `Whir.midEOfW` / `Whir.midOK_EOfW` / `Whir.midAtW` / `Whir.midOK_AtW`: parameterized by the next commitment's row
  width `wd'` (`64` when the next level folds `5`).
* `Whir.RowsOK3`, `Whir.finAt3`, `Whir.ladAt3`, `Whir.finOK_At3`, `Whir.ladAt3_ok`: 3-level WHIR ladder.
* `Whir.finPB`, `Whir.ladPB`, `Whir.finSpecB`, `Whir.ladSpecB`, `Whir.openSpecLB`, `Whir.ladSpecUB`: final level with
  a Fiat–Shamir bind `I.sep` right after `readFs` (leaves `OpenSemPair` unchanged).
* `rowsOK3_P17B`, `roundsCheckG_P17B`, `midRow_P17B`, `finRow_P17B`, `finB` (fold grind 11), `midB1`, `midB0L`,
  `ladB`, `ladB_ok`; controls `roundsCheck_P17B_ten_fails`, `fold2_no_witness_10`.
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal

/-! ## A per-level fold grind (`parOf`, `roundsCheckOf`, `levelRounds_okOf`, `finEOfI` at grind `g`) -/

/-- **PARAM's round `s` of level `i` at fold grind `g`**: `parOf` with numerator `foldBudget g · 2^128`
(`parOfG_ten`: `parOf` is the grind-10 instance). -/
def parOfG (g : ℕ) (pl : PLv) (i s : ℕ) : RoundPar :=
  ⟨roundA (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 s, (wOf pl i s).1, (wOf pl i s).2.1, (wOf pl i s).2.2,
    Lvm6.Params.foldBudget g * 2 ^ 128⟩

theorem parOfG_ten (pl : PLv) (i s : ℕ) : parOfG 10 pl i s = parOf pl i s := rfl

/-- **Level `i` passes PARAM's check at fold grind `g`**: `3 ≤ g` (so the budget is `7·2^(g−3)` exactly),
`1 ≤ k ≤ Aend`, and every round's witness passes `foldRoundOK` at `foldBudget g`. -/
def levelCheckG (pl : PLv) (i g : ℕ) : Bool :=
  decide (3 ≤ g) && decide (1 ≤ (lvOf pl i).2.2.1) && decide ((lvOf pl i).2.2.1 ≤ (lvOf pl i).2.2.2.1) &&
    (List.range (lvOf pl i).2.2.1).all fun j ↦
      Lvm6.Params.foldRoundOK (lvOf pl i).1 (lvOf pl i).2.1 (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 (j + 1)
        (wOf pl i (j + 1)).1 (wOf pl i (j + 1)).2.1 (wOf pl i (j + 1)).2.2 (Lvm6.Params.foldBudget g)

/-- **Every level `i` of PARAM's list passes at its own fold grind `gs[i]`.** -/
def roundsCheckOfG (pl : PLv) (gs : List ℕ) : Bool :=
  (List.range pl.length).all fun i ↦ levelCheckG pl i (gs.getD i 0)

/-- `roundsCheckOf` is `roundsCheckOfG` with fold grind 10 at every level. -/
theorem roundsCheckOf_eq_G (pl : PLv) : roundsCheckOf pl = roundsCheckOfG pl (List.replicate pl.length 10) := by
  unfold roundsCheckOf roundsCheckOfG levelCheckG
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  simp [List.getD_eq_getElem?_getD, hi]

theorem levelCheckG_of {pl : PLv} {gs : List ℕ} (h : roundsCheckOfG pl gs = true) {i : ℕ} (hi : i < pl.length) :
    levelCheckG pl i (gs.getD i 0) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- A round at fold grind `g ≥ 3` has escape exactly `εI = 7·2^-131` (`eRound_parOf` at grind `g`). -/
theorem eRound_parOfG {F : Type} [Fintype F] (hF : Fintype.card F = 2 ^ 128) {g : ℕ} (hg : 3 ≤ g) (pl : PLv)
    (i s : ℕ) : eRound F g (parOfG g pl i s) = 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  obtain ⟨e, rfl⟩ : ∃ e, g = e + 3 := ⟨g - 3, by omega⟩
  have hb : ((Lvm6.Params.foldBudget (e + 3) * 2 ^ 128 : ℕ) : ℝ≥0∞) = 7 * 2 ^ e * 2 ^ 128 := by
    norm_num [Lvm6.Params.foldBudget]
  have hq : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by norm_num
  show (2 : ℝ≥0∞)⁻¹ ^ (e + 3) * ((Lvm6.Params.foldBudget (e + 3) * 2 ^ 128 : ℕ) : ℝ≥0∞) /
    (Fintype.card F : ℝ≥0∞) ^ 2 = _
  rw [hF, hb, hq, div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  calc (2 : ℝ≥0∞)⁻¹ ^ (e + 3) * (7 * 2 ^ e * 2 ^ 128) * 2⁻¹ ^ (128 * 2)
      = 7 * ((2 : ℝ≥0∞) ^ e * 2⁻¹ ^ e) * (2 ^ 128 * 2⁻¹ ^ 128) * 2⁻¹ ^ 131 := by ring
    _ = 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by rw [two_pow_mul_inv_pow, two_pow_mul_inv_pow]; ring

/-- **The rounds of a level checked at fold grind `g`** meet the round hypotheses of the ladder at `εI`
(`levelRounds_okOf` with the level's own grind). -/
theorem levelRounds_okOfG {F : Type} [Fintype F] (hF : Fintype.card F = 2 ^ 128) {pl : PLv} {i g : ℕ}
    (hpl : levelCheckG pl i g = true) :
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → RoundOK (Fintype.card F)
      (roundN (lvOf pl i).1 (lvOf pl i).2.1) (roundD (lvOf pl i).1 (lvOf pl i).2.2.1) (parOfG g pl i s)) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRound F g (parOfG g pl i s) < 1) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRound F g (parOfG g pl i s) ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131) ∧
    (∀ s, 1 ≤ s → s + 1 < 1 + (lvOf pl i).2.2.1 → (parOfG g pl i s).A ≤ (parOfG g pl i (s + 1)).A - 1) ∧
    (0 < (lvOf pl i).2.2.1 → (lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1 ≤ (parOfG g pl i 1).A - 1) ∧
    aOut (fun s ↦ (parOfG g pl i s).A) ((lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1) 1 (lvOf pl i).2.2.1 =
      (lvOf pl i).2.2.2.1 := by
  unfold levelCheckG at hpl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl
  obtain ⟨⟨⟨hg, hk1⟩, hkA⟩, hall⟩ := hpl
  refine ⟨fun s h1 h2 ↦ hF ▸ ?_, fun s _ _ ↦ (eRound_parOfG hF hg pl i s).trans_lt εI_lt_one,
    fun s _ _ ↦ (eRound_parOfG hF hg pl i s).le, fun s _ h2 ↦ ?_, fun _ ↦ ?_, ?_⟩
  · have h' := List.all_eq_true.mp hall (s - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1] at h'
    exact roundOK_of_foldRoundOK h'
  · simp only [parOfG, roundA]
    omega
  · simp only [parOfG, roundA]
    omega
  · rw [aOut_pos _ _ _ _ (by omega)]
    simp only [parOfG, roundA]
    omega

/-- **The final level at commitment index `i` and fold grind `g`** (`finEOfI` with its grind a parameter;
`finEOfI_eq_G`: `finEOfI` is the grind-10 instance). -/
noncomputable def finEOfIG (g : ℕ) (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  g := g
  gq := gq
  i := i
  t₀ := 1
  par := parOfG g pl i
  fv := fvE false h ℓ hh
  chk := chkE 2 κ
  word := wordE false i (0 + ℓ) h
  WOK := wokE κ ℓ

theorem finEOfI_eq_G (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    finEOfI pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht = finEOfIG 10 pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht :=
  rfl

/-- **The final level's hypotheses at index `i` and fold grind `g`** (`finOK_EOfI` with `10 ↦ g`), from level `i`'s
check at `g`. -/
theorem finOK_EOfIG {pl : PLv} {i g : ℕ} (hpl : levelCheckG pl i g = true) (hg : g ≤ 64) (κ ℓ h kq t c gq : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hgq : gq ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 8 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 + 8 * (t + 1) * 0 * (2 ^ h) ^ t ≤
      7 * 2 ^ gq * (2 ^ h) ^ t) :
    FinOK chalE2 εW (finEOfIG g pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht) ((lvOf pl i).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfG (F := E2) card_E2 hpl
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfG g pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heF := eFin_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) gq (lvOf pl i).2.2.2.1 hq
  exact {
    hg := hg
    hgq := hgq
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false i h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_E (le_of_lt hκ) (by norm_num) (eSum_le_εI.trans_lt εW_lt_one)
      eSum_le_εI w hw σ rs s
    heF := by dsimp only [finEOfIG]; rw [hA]; exact heF.trans_lt εW_lt_one
    heFT := by dsimp only [finEOfIG]; rw [hA]; exact heF }

/-! ## Parameterized row width (`wd' = 2 * 2 ^ ℓ'`) and 3-level ladder -/

set_option maxRecDepth 4000 in
/-- Query budget with a degree w+2 discrepancy. -/
theorem qry_lePair {n w ℓ' B g : ℕ} (hn : 0 < n)
    (h : 8 * B ^ w * 2 ^ 128 + 8 * (w + 2) * ℓ' * n ^ w ≤ 7 * 2 ^ g * n ^ w) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((((w + 2) * ℓ' : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((B : ℝ≥0∞) / n) ^ w) ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  set a : ℕ := (w + 2) * ℓ'
  have hcast : (8 : ℝ) * (B : ℝ) ^ w * (2 : ℝ) ^ 128 + 8 * (a : ℝ) * (n : ℝ) ^ w ≤
      7 * (2 : ℝ) ^ g * (n : ℝ) ^ w := by
    have : ((8 * B ^ w * 2 ^ 128 + 8 * a * n ^ w : ℕ) : ℝ) ≤ ((7 * 2 ^ g * n ^ w : ℕ) : ℝ) := by
      exact_mod_cast (show 8 * B ^ w * 2 ^ 128 + 8 * a * n ^ w ≤ 7 * 2 ^ g * n ^ w by
        simpa [a, mul_assoc] using h)
    push_cast at this
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) ^ w := pow_pos hnR w
  have hQ : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hP : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have key : (2 : ℝ)⁻¹ ^ g * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤ 7 * (2 : ℝ)⁻¹ ^ 131 := by
    rw [div_pow, div_add_div _ _ hQ.ne' hN.ne', inv_pow, inv_pow, ← div_eq_inv_mul,
      div_div, div_le_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ 131 = 8 * 2 ^ 128 := by norm_num
    rw [e]
    have hmul := mul_le_mul_of_nonneg_right hcast hQ.le
    calc (a : ℝ) * (n : ℝ) ^ w + 2 ^ 128 * (B : ℝ) ^ w
        = ((8 * (B : ℝ) ^ w * 2 ^ 128 + 8 * (a : ℝ) * (n : ℝ) ^ w) * 2 ^ 128) /
            (8 * 2 ^ 128) := by field_simp; ring
      _ ≤ (7 * (2 : ℝ) ^ g * (n : ℝ) ^ w * 2 ^ 128) / (8 * 2 ^ 128) := by gcongr
      _ = 7 * (8 * 2 ^ 128)⁻¹ * (2 ^ 128 * (n : ℝ) ^ w * 2 ^ g) := by field_simp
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
theorem eOod_tailE2_lePair {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst : ℕ)
    (hadm : Lvm6.Params17B.pairAdmits (Lst.choose 2 * (ko + 1)) g = true) :
    eOodPair (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst ≤
      7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  unfold eOodPair
  rw [card_E2]
  exact pairErr_le hadm

/-- **The query message's escape** at a deployed level, from PARAM's `queryMsgOK` form. -/
theorem eQry_tailE2_lePair {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (g Lst A : ℕ)
    (hq : 8 * (A - 1) ^ t * 2 ^ 128 + 8 * (t + 2) * Lst * (2 ^ h) ^ t ≤ 7 * 2 ^ g * (2 ^ h) ^ t) :
    eQryPair (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst A ≤
      7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  unfold eQryPair
  rw [card_E2]
  exact qry_lePair (by positivity) hq

noncomputable def wGlueEPair (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOutPair E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * eqL (leftPt o.z) y + o.lam ^ 2 * eqL (rightPt o.z) y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * colL (ko + 1) (o.ps k) y)

/-- **The glue means `gluedPair`** for a weight of the level's `κ = ko + 1`. -/
theorem den_wGlueEPair (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOutPair E2 ko t (2 ^ h)) :
    WtE.den (wGlueEPair κ' ℓ' ko t h w o) =
      gluedPair (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [gluedPair, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) + o.lam * mleEval (leftPt o.z) (keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * mleEval (rightPt o.z) (keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le, mleEval_eq_sum, mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueEPair, add_mul, Finset.sum_mul]
  ring_nf

theorem hglue_EPair {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOutPair E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueEPair κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL (leftPt o.z)))) (MA_mul_const _ (MA_eqL (rightPt o.z))))
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))

structure MidRow.PairOK (pl : PLv) (r : MidRow) : Prop where
  hκ : 0 + r.ℓ' + r.κ' = r.ko + 1
  hko : r.ko + 1 < 64
  hℓ : 1 ≤ r.ℓ
  hℓ' : r.ℓ ≤ 64
  hh : r.h ≤ 64
  hh' : r.h' ≤ 64
  hc : 0 < r.c
  hch : r.c * r.h ≤ 128
  ht : r.t ≤ (r.kq + 1) * r.c
  hi : r.i < pl.length
  hgQ : r.gQ ≤ 64
  hN : roundN (lvOf pl r.i).1 (lvOf pl r.i).2.1 = 2 ^ r.h
  hD : roundD (lvOf pl r.i).1 (lvOf pl r.i).2.2.1 = 2 ^ (r.ko + 1) - 1 + r.ℓ
  hk : (lvOf pl r.i).2.2.1 = r.ℓ
  hgap : 2 ^ r.h' * (2 ^ r.κ' - 1 + r.ℓ') < r.A' * r.A'
  hadm : Lvm6.Params17B.pairAdmits ((jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ')).choose 2 * (r.ko + 1)) r.gO = true
  hq : 8 * ((lvOf pl r.i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 +
    8 * (r.t + 2) * jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ') * (2 ^ r.h) ^ r.t ≤
      7 * 2 ^ r.gQ * (2 ^ r.h) ^ r.t
  hgO : r.gO ≤ 64

instance (pl : PLv) (r : MidRow) : Decidable (r.PairOK pl) :=
  decidable_of_iff (0 + r.ℓ' + r.κ' = r.ko + 1 ∧ r.ko + 1 < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧
      r.h' ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧ r.t ≤ (r.kq + 1) * r.c ∧ r.i < pl.length ∧ r.gQ ≤ 64 ∧
      roundN (lvOf pl r.i).1 (lvOf pl r.i).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl r.i).1 (lvOf pl r.i).2.2.1 = 2 ^ (r.ko + 1) - 1 + r.ℓ ∧
      (lvOf pl r.i).2.2.1 = r.ℓ ∧ 2 ^ r.h' * (2 ^ r.κ' - 1 + r.ℓ') < r.A' * r.A' ∧
      Lvm6.Params17B.pairAdmits ((jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ')).choose 2 * (r.ko + 1)) r.gO = true ∧
      8 * ((lvOf pl r.i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 +
        8 * (r.t + 2) * jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ') * (2 ^ r.h) ^ r.t ≤
          7 * 2 ^ r.gQ * (2 ^ r.h) ^ r.t ∧ r.gO ≤ 64)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩⟩

noncomputable def midEOfW (gOd wd' : ℕ) (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLvPair E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  g := (if i = 0 then 10 else 11)
  gO := gOd
  gQ := gQ
  ht := h'
  wd := wd'
  i := i
  t₀ := 1
  par := parOfG (if i = 0 then 10 else 11) pl i
  A' := A'
  vals := valsE z h ℓ (ko + 1) hh
  wGlue := wGlueEPair κ' ℓ' ko t h
  word := wordE z i (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- A deployed level's hypotheses with arbitrary next commitment width `wd'`, from level `i`'s rounds checked at the
program's fold grind 10. -/
theorem midOK_EOfW {gOd : ℕ} (hgOd : gOd ≤ 64) (wd' : ℕ) {pl : PLv}
    (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hpl : levelCheckG pl i (if i = 0 then 10 else 11) = true) (hgQ : gQ ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hadm : Lvm6.Params17B.pairAdmits ((jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')).choose 2 * (ko + 1)) gOd = true)
    (hq : 8 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      8 * (t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t ≤ 7 * 2 ^ gQ * (2 ^ h) ^ t) :
    MidOKPair chalE2 εW (midEOfW gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfG (F := E2) card_E2 hpl
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfG (if i = 0 then 10 else 11) pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heQ := eQry_tailE2_lePair (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    (lvOf pl i).2.2.2.1 hq
  have heO := eOod_tailE2_lePair (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gOd (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hadm
  exact {
    hg := by show (if i = 0 then 10 else 11) ≤ 64; split <;> decide
    hgO := hgOd
    hgQ := hgQ
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hstab := fun cs c hl ↦ wordE_append z i (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi ↦ hread_valsE z i h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := hgap
    heO := heO.trans_lt εW_lt_one
    heOT := heO
    heQ := by dsimp only [midEOfW]; rw [hA]; exact heQ.trans_lt εW_lt_one
    heQT := by dsimp only [midEOfW]; rw [hA]; exact heQ
    hi' := rfl
    hdom' := rfl
    hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_EPair hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueEPair ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- Level `i` of a shape with next commitment row width `2 * 2 ^ ℓ'`. -/
noncomputable def midAtW (sh : Shape) (pl : PLv) (i : ℕ) (hr : (midRow sh pl i).PairOK pl) :
    MidLvPair E2 WtE (2 ^ (midRow sh pl i).h) (midRow sh pl i).ℓ (2 ^ (midRow sh pl i).h') (midRow sh pl i).ℓ' :=
  midEOfW (midRow sh pl i).gO (2 * 2 ^ (midRow sh pl i).ℓ') pl (midRow sh pl i).i (midRow sh pl i).ko
    (midRow sh pl i).ℓ (midRow sh pl i).h (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h'
    (midRow sh pl i).kq (midRow sh pl i).t (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A'
    (decide (i = 0)) hr.hκ hr.hko hr.hℓ hr.hℓ' hr.hh hr.hh' hr.hc hr.hch hr.ht

theorem midOK_AtW {sh : Shape} {pl : PLv} (i : ℕ) (hpl : levelCheckG pl i (if i = 0 then 10 else 11) = true) (hr : (midRow sh pl i).PairOK pl) :
    MidOKPair chalE2 εW (midAtW sh pl i hr) ((lvOf pl i).2.2.2.1 - (midRow sh pl i).ℓ) (i + 1)
      (domE (midRow sh pl i).h' hr.hh') (2 ^ (midRow sh pl i).κ' - 1 + (midRow sh pl i).ℓ')
      (wokE (midRow sh pl i).κ' (midRow sh pl i).ℓ') :=
  midOK_EOfW hr.hgO (2 * 2 ^ (midRow sh pl i).ℓ') (midRow sh pl i).i (midRow sh pl i).ko (midRow sh pl i).ℓ
    (midRow sh pl i).h (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h' (midRow sh pl i).kq
    (midRow sh pl i).t (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A' (decide (i = 0))
    hr.hκ hr.hko hr.hℓ hr.hℓ' hr.hh hr.hh' hr.hc hr.hch hr.ht hpl hr.hgQ hr.hN hr.hD hr.hk hr.hgap hr.hadm hr.hq

/-- **A three-level shape's rows hold** at PARAM's list: three levels, fold grinds 10 and 11 at rows 0–1 (the mid program's)
and the final level's own fold grind at most 64 (the final program grinds `(sh.lvl 2).gFold`, `finAt3`), rows 0–1 with
a next level (each at its next level's OOD grind, `MidRow.gO`), row 2 final at index 2. -/
structure RowsOK3 (sh : Shape) (pl : PLv) : Prop where
  hlen : sh.levels.length = 3
  hgr : (sh.lvl 0).gFold = 10 ∧ (sh.lvl 1).gFold = 11 ∧ (sh.lvl 2).gFold ≤ 64
  h0 : (midRow sh pl 0).PairOK pl
  h1 : (midRow sh pl 1).PairOK pl
  hf : FinRowI.Ok pl 2 (finRow sh 2)

/-- **The final level of a three-level shape** (level `2`, at its own fold grind `(sh.lvl 2).gFold`). -/
noncomputable def finAt3 (sh : Shape) (pl : PLv) (hr : FinRowI.Ok pl 2 (finRow sh 2)) :
    FinLv E2 WtE (2 ^ (finRow sh 2).h) (finRow sh 2).ℓ :=
  finEOfIG (sh.lvl 2).gFold pl 2 (finRow sh 2).κ (finRow sh 2).ℓ (finRow sh 2).h (finRow sh 2).kq (finRow sh 2).t
    (finRow sh 2).c (finRow sh 2).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht

/-- **The ladder of a three-level shape** (with next commitment widths `2 * 2 ^ ℓ'`). -/
noncomputable def ladAt3 (sh : Shape) (pl : PLv) (hr : RowsOK3 sh pl) :
    LadPair E2 WtE (2 ^ (sh.lvl 0).ht) (sh.lvl 0).fold :=
  .mid (midAtW sh pl 0 hr.h0) (.mid (midAtW sh pl 1 hr.h1) (.fin (finAt3 sh pl hr.hf)))

theorem finOK_At3 {sh : Shape} {pl : PLv} (hpl : levelCheckG pl 2 (sh.lvl 2).gFold = true)
    (hg : (sh.lvl 2).gFold ≤ 64) (hr : FinRowI.Ok pl 2 (finRow sh 2)) :
    FinOK chalE2 εW (finAt3 sh pl hr) ((lvOf pl 2).2.2.2.1 - (finRow sh 2).ℓ) :=
  finOK_EOfIG hpl hg (finRow sh 2).κ (finRow sh 2).ℓ (finRow sh 2).h (finRow sh 2).kq (finRow sh 2).t
    (finRow sh 2).c (finRow sh 2).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht hr.hgq hr.hN hr.hD
    hr.hk hr.hq

/-- A shape's fold grinds, read from a checked PARAM list: level `i` passes at `(sh.lvl i).gFold`. -/
theorem levelCheckG_lvl {sh : Shape} {pl : PLv} (hpl : roundsCheckOfG pl (sh.levels.map (·.gFold)) = true)
    {i : ℕ} (hi : i < pl.length) (hs : i < sh.levels.length) : levelCheckG pl i (sh.lvl i).gFold = true := by
  have h := levelCheckG_of hpl hi
  rwa [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, ← List.getD_eq_getElem _ default hs] at h

/-- **The ladder's hypotheses hold for a three-level shape** whose rows hold at a PARAM list checked at the shape's
fold grinds, from level 0's start agreement `Aend₀ − ℓ₀`. -/
theorem ladAt3_ok {sh : Shape} {pl : PLv} (hpl : roundsCheckOfG pl (sh.levels.map (·.gFold)) = true)
    (hr : RowsOK3 sh pl) :
    LadOKPair chalE2 εW (ladAt3 sh pl hr) ((lvOf pl 0).2.2.2.1 - (sh.lvl 0).fold) := by
  have hl {i : ℕ} (hi : i < pl.length) (hs : i < 3) : levelCheckG pl i (sh.lvl i).gFold = true :=
    levelCheckG_lvl hpl hi (hr.hlen ▸ hs)
  exact ⟨midOK_AtW 0 (hr.hgr.1 ▸ hl hr.h0.hi (by decide)) hr.h0,
    midOK_AtW 1 (hr.hgr.2.1 ▸ hl hr.h1.hi (by decide)) hr.h1, finOK_At3 (hl hr.hf.hi (by decide)) hr.hgr.2.2 hr.hf⟩

/-! ## Final level with Fiat–Shamir bind (`I.sep`) after `readFs` -/

section BindFin

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (I : ChalIface F)

/-- Final level program with a Fiat–Shamir bind `I.sep` right after reading the `Fv.nf` final scalars. -/
def finPB {n : ℕ} (Fv : FinIface F n) (g gq i ℓ : ℕ)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool) (w : WI.Wt (0 + ℓ)) (σ : F) :
    VerifierProgram Bool :=
  roundsP I g ℓ >>= fun rs ↦ readFs I Fv.nf >>= fun s ↦ I.sep >>= fun _ ↦ I.grp gq Fv.kq >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
  if ∀ k, fv rs (fPos Fv qv) rows k = (Fv.fpoly s lane0).eval (Fv.dom (fPos Fv qv k)) then
    chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
  else VerifierProgram.fail

/-- Ladder program using `finPB` at the final level. -/
def ladPB : {n ℓ : ℕ} → LadPair F WI n ℓ → WI.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, _, .fin V, w, σ => finPB WI I V.Fv V.g V.gq V.i _ V.fv V.chk w σ
  | _, ℓ, .mid M rest, w, σ =>
    roundsP I M.g ℓ >>= fun rs ↦ tailPPair M.L I M.ht M.wd M.i M.gO M.gQ (M.vals rs) >>= fun o ↦
      ladPB rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCPair (foldsC ℓ rs σ) o.y o.lam o.c)

variable {WI I} {εmax : ℝ≥0∞}

/-- `finSpec` with `I.sep` after `readFs`. -/
noncomputable def finSpecB {n : ℕ} (Fv : FinIface F n) (g gq i ℓ t₀ : ℕ) (hg : g ≤ I.gmax) (hgq : gq ≤ I.gmax)
    (par : ℕ → RoundPar)
    (hpar : ∀ s, t₀ ≤ s → s < t₀ + ℓ → RoundOK (Fintype.card F) n Fv.d (par s))
    (he : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRound F g (par s) < 1)
    (heT : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRound F g (par s) ≤ εmax)
    (hchain : ∀ s, t₀ ≤ s → s + 1 < t₀ + ℓ → (par s).A ≤ (par (s + 1)).A - 1)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool)
    (word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ))
    (hread : ∀ h, (commits h).length = i + 1 → ∀ rs ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
        fv rs ps rows = fun k ↦ foldsQ Fv.dom ℓ rs (word (commits h)) lane0 (ps k))
    (w : WI.Wt (0 + ℓ)) (σ : F) (a : ℕ) (ha : 0 < ℓ → a ≤ (par t₀).A - 1)
    (hchk : ∀ rs s, Nonempty (Spec (chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WI.den (wFolds WI ℓ rs w) (Fv.fpoly s) ≠ foldsC ℓ rs σ) (fun b _ ↦ b = false)
      εmax 0 0))
    (heF : eFin Fv gq (aOut (fun s ↦ (par s).A) a t₀ ℓ) < 1)
    (heFT : eFin Fv gq (aOut (fun s ↦ (par s).A) a t₀ ℓ) ≤ εmax) :
    Spec (finPB WI I Fv g gq i ℓ fv chk w σ)
      (fun h ↦ (commits h).length = i + 1 ∧
        TViol Fv.dom (word (commits h)) (WI.den w) σ a Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  set A := aOut (fun s ↦ (par s).A) a t₀ ℓ
  let Inv : List (Rnd F) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = i + 1 ∧ TViol Fv.dom (foldsQ Fv.dom ℓ rs (word cs)) (WI.den (wFolds WI ℓ rs w))
      (foldsC ℓ rs σ) A Fv.d (fun _ ↦ True)
  unfold finPB
  refine ((roundsSpecJ I Fv.dom (fun cs ↦ cs.length = i + 1) g hg par ℓ t₀ hpar he heT hchain word
    (WI.den w) σ a ha (fun _ _ ↦ True)).mono (fun _ h ↦ h) (fun rs h hp ↦ (⟨hp.1, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
        Inv rs (commits h))) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
  refine ((readFsSpec I (Inv := Inv rs) (T := 0) h0 h0 Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    le_rfl (by split_ifs <;> simp) le_rfl).bind' fun s ↦ ?_
  refine (I.sepSpec (Inv rs) εmax 0).bind' fun _ ↦ ?_
  let Qf : List (ℕ × ℕ × Word) → Wd F n 0 := fun cs ↦ foldsQ Fv.dom ℓ rs (word cs)
  refine ((I.grpSpec gq Fv.kq hgq (Inv rs) (fun u cs ↦ Inv rs cs ∧ PosOK Fv A (Fv.fpoly s) (Qf cs) u)
    (eFin Fv gq A) heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heFT le_rfl
    le_rfl).bind' fun qv ↦ ?_
  · unfold grpE
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ gq * ((Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) *
            (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t) / (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
            (t := univ.filter fun u ↦ ¬ PosOK Fv A (Fv.fpoly s) (Qf cs) u)
            fun u hu ↦ ?_)) (card_posBad_le Fv A _ _)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact fun h ↦ hu ⟨hI, h⟩
      _ = eFin Fv gq A := by
          have hQ0 : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ 0 := pow_ne_zero _ (by simp [hq])
          have hQt : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
          rw [mul_comm ((Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1)), ← mul_assoc,
            ENNReal.mul_div_cancel_right hQ0 hQt, eFin]
  set ps := fPos Fv qv
  let Post : List (List K) → List Ev → Prop := fun rows h ↦
    (Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv)) ∧
      fv rs ps rows = fun k ↦ Qf (commits h) lane0 (ps k)
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv))
    (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 rs ps rows hans
      have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [Post, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite (fun hc ↦ (Classical.choice (hchk rs s)).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl) (fun _ ↦ Spec.fail)
  obtain ⟨⟨⟨-, hT⟩, hpos⟩, hv⟩ := hp
  have hall : ∀ k, ps k ∈ agree Fv.dom (Fv.fpoly s) (Qf (commits h)) := fun k ↦ by
    rw [mem_agree0, ← hc k, hv]
  have hA : A ≤ (agree Fv.dom (Fv.fpoly s) (Qf (commits h))).card := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hpos (by omega)
    exact hk (hall k)
  exact hT (Fv.fpoly s) (Fv.fdeg s) hA trivial

/-- `ladSpec` for `ladPB`. -/
noncomputable def ladSpecB : {n ℓ : ℕ} → (lad : LadPair F WI n ℓ) → (a : ℕ) → LadOKPair I εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → lad.WOK w →
    Spec (ladPB WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧
      TViol lad.dom (lad.word (commits h)) (WI.den w) σ a lad.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, hw =>
    finSpecB V.Fv V.g V.gq V.i ℓ V.t₀ hok.hg hok.hgq V.par hok.hpar hok.he hok.heT hok.hchain
      V.fv V.chk V.word hok.hread w σ a hok.ha (hok.hchk w σ hw) hok.heF hok.heFT
  | _, ℓ, .mid M rest, a, hok, w, σ, hw => by
    obtain ⟨h, hrest⟩ := hok
    refine ((roundsSpecJ I M.L.dom (fun cs ↦ cs.length = M.i + 1) M.g h.hg M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain M.word (WI.den w) σ a h.ha (fun _ _ ↦ True)).mono (fun _ hp ↦ hp)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
    refine ((tailSpecJPair M.L I M.ht M.wd M.i M.gO M.gQ h.hgO h.hgQ (M.vals rs) (fun _ ↦ True)
      (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
      (h.hWH w hw rs) (foldsC ℓ rs σ)
      (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' (fun _ _ ↦ True)
      (fun cs c hl _ ↦ ⟨by rw [h.hstab cs c hl], rfl, trivial⟩)
      (fun h' hl _ ps rows hans hi ↦ h.hread rs h' hl ps rows hans hi) h.hgap h.heO h.heOT h.heQ
      h.heQT).mono (fun _ hp ↦ ⟨hp.1, trivial, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _
          (fun _ ↦ trivial) U⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
    refine (ladSpecB rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCPair (foldsC ℓ rs σ) o.y o.lam o.c) ?_).mono (fun hh hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
      le_rfl le_rfl
    · exact h.hglue w hw rs o
    · obtain ⟨⟨hl, -⟩, hT⟩ := hp
      refine ⟨by rw [hl, h.hi'], ?_⟩
      rw [h.den_wGlue w hw rs o, h.hdom', h.hd']
      exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial

/-- `openSpecL` for `ladPB`. -/
theorem openSpecLB {Stk : Type} {n ℓ : ℕ} (lad : LadPair F WI n ℓ) (a : ℕ) (hok : LadOKPair I εmax lad a)
    (dec : Tup F (0 + ℓ) → Stk) (Holds : Stk → Prop) (w : WI.Wt (0 + ℓ)) (σ : F)
    (hw : lad.WOK w)
    (hhold : ∀ cs U, DegLE lad.d U → a ≤ (agree lad.dom U (lad.word cs)).card →
      WI.den w U = σ → Holds (dec U)) :
    Nonempty (Spec (ladPB WI I lad w σ)
      (fun h ↦ (commits h).length = lad.i + 1 ∧ Doomed (ballPair lad dec a) Holds h)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(ladSpecB lad a hok w σ hw).mono (fun _ hp ↦ ⟨hp.1, fun U hU hag _ hWU ↦
    hp.2 (dec U) ⟨U, ⟨hU, hag⟩, rfl⟩ (hhold _ U hU hag hWU)⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
    le_rfl⟩

/-- `ladSpecU` for `ladPB`: proves the exact same `OpenSemPair` because `I.sep` sits inside the opaque suffix `l₄`. -/
noncomputable def ladSpecUB : {n ℓ : ℕ} → (lad : LadPair F WI n ℓ) → (a : ℕ) → LadOKPair I εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → (N : ℕ) →
    Spec (ladPB WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemPair WI I lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, N => by
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecU I V.Fv.dom (fun cs ↦ cs.length = V.i + 1) false V.g hok.hg V.par ℓ V.t₀ hok.hpar
      hok.he hok.heT hok.hchain Qf (WI.den w) σ a hok.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsP I V.g ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine (((((readFsSpec I (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.Fv.nf).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₁).frameAll J1
      hJ1).mono (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun s ↦
      Spec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h ↦ J1 h ∧ RunAt (readFs I V.Fv.nf) N₁ N₂ s h
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.append l⟩
    let Ag : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧
      A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h))).card
    have hAg : ∀ h l, Ag h → Ag (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [cur, Qf, take_commits_append hj.1 l]; exact hj.2⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : Spec (I.sep >>= fun _ ↦ I.grp V.gq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail) (fun h ↦ (commits h).length = V.i + 1)
        (fun b h ↦ (b = true → V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ) ∧ Ag h)
        εmax 0 0 := by
      classical
      refine (I.sepSpec (fun cs ↦ cs.length = V.i + 1) εmax 0).bind' fun _ ↦ ?_
      refine ((I.grpSpec V.gq V.Fv.kq hok.hgq (fun cs ↦ cs.length = V.i + 1)
        (fun u cs ↦ cs.length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
        (eFin V.Fv V.gq A) hok.heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heFT le_rfl
        le_rfl).bind' fun qv ↦ ?_
      · unfold grpE
        calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ V.gq * ((Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) *
                (((A - 1 : ℕ) : ℝ≥0∞) / _) ^ V.Fv.t) / (Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) := by
              gcongr
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
                (t := univ.filter fun u ↦ ¬ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
                fun u hu ↦ ?_)) (card_posBad_le V.Fv A _ _)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact fun h ↦ hu ⟨hI, h⟩
          _ = eFin V.Fv V.gq A := by
              have hQ0 : (Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) ≠ 0 := pow_ne_zero _ (by simp [hq])
              have hQt : (Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
              rw [mul_comm ((Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1)), ← mul_assoc,
                ENNReal.mul_div_cancel_right hQ0 hQt, eFin]
      let ps := fPos V.Fv qv
      let Post : List (List K) → List Ev → Prop := fun rows h ↦
        ((commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv)) ∧
          V.fv rs ps rows = fun k ↦ cur (commits h) lane0 (ps k)
      refine ((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
        (Pre := fun h ↦ (commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv))
        (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
      · unfold escRet
        rw [retExp_queryP]
        split
        · rename_i rows hans
          rw [List.append_nil] at hans
          have hv := hok.hread h₀ hP.1 rs ps rows hans
          have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
            simp only [Post, List.append_nil, commits_append_query]
            refine ⟨hP, ?_⟩
            rw [hv]
            simp only [cur, hQ _ hP.1]
          rw [List.append_nil] at hpost
          simp [hpost]
        · exact le_rfl
      · refine Spec.ite (c := ∀ k, V.fv rs ps rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (ps k)))
          (fun hc ↦ ((chkU (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (V.WOK w)
            (WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
            (fun hw ↦ ⟨(Classical.choice (hok.hchk w σ hw rs s)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl⟩)).frameAll Ag hAg).mono (fun h hp ↦ ⟨trivial, ?_⟩) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl) (fun _ ↦ Spec.fail)
        obtain ⟨⟨hl, hpos⟩, hv⟩ := hp
        refine ⟨le_of_eq hl.symm, ?_⟩
        exact agree_of_posOK hpos fun k ↦ by rw [mem_agree0]; exact (hc k).symm.trans (congrFun hv k)
    refine (Rem.frameAll J2 hJ2).mono (fun h hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨⟨hcl, -, hag⟩, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl hb⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, N => by
    obtain ⟨h, hrest⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecU I M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.g h.hg M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain Qf (WI.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsP I M.g ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, h.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailSpecUPair M.L I M.ht M.wd M.i M.gO M.gQ h.hgO h.hgQ (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heQ h.heQT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFactsPair M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailPPair M.L I M.ht M.wd M.i M.gO M.gQ (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecUB rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCPair (foldsC ℓ rs σ) o.y o.lam o.c) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩

end BindFin

end Lvm6.Whir

namespace Lvm6

/-- **The rows of `P17B` hold** (3-level `[6, 4, 5]`, `R = [6, 9, 13]`, `ht = [23, 22, 21]`, fold grinds
`[10, 11, 11]`, OOD grinds `[0, 0, 0]`, query grinds `[21, 21, 20]`; the final level 2 has no next list). -/
theorem rowsOK3_P17B : Whir.RowsOK3 P17B Params17B.levels :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The WHIR rounds check at `P17B`**, each level at its own fold grind `[10, 11, 11]`. -/
theorem roundsCheckG_P17B : Whir.roundsCheckOfG Params17B.levels Params17B.foldGrind = true := by decide +kernel

/-- Control: at fold grind 10 at every level (the check before L9) `P17B`'s rounds fail (level 2's witnesses need
grind 11 or more). -/
theorem roundsCheck_P17B_ten_fails : Whir.roundsCheckOf Params17B.levels = false := by decide +kernel

/-- What `foldRoundOK` needs of `B`: `B < A`, `n·(d + 1) < B²`, and `jl n B (d + 1) + 2·jl n (A − 1) d ≤ budget`. -/
theorem foldRoundOK_needs {κ R k Aend j m D B budget : ℕ}
    (h : Params.foldRoundOK κ R k Aend j m D B budget = true) :
    B < Params.roundA k Aend j ∧ Params.roundN κ R * (Params.roundD κ k + 1) < B * B ∧
      Params.jl (Params.roundN κ R) B (Params.roundD κ k + 1) +
        2 * Params.jl (Params.roundN κ R) (Params.roundA k Aend j - 1) (Params.roundD κ k) ≤ budget := by
  simp only [Params.foldRoundOK, Params.admissibleFast, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.2⟩

/-- **No witness at all** passes round `j` at `budget` when every `B ∈ [lo, A)` with `n·(d + 1) < B²` already
overshoots it through the list terms, and no `B < lo` clears `n·(d + 1) < B²`. -/
theorem foldRoundOK_none {κ R k Aend j budget lo : ℕ}
    (hlo : lo * lo ≤ Params.roundN κ R * (Params.roundD κ k + 1))
    (hall : (List.range' lo (Params.roundA k Aend j - lo)).all (fun B ↦
      decide (Params.roundN κ R * (Params.roundD κ k + 1) < B * B → budget <
        Params.jl (Params.roundN κ R) B (Params.roundD κ k + 1) +
          2 * Params.jl (Params.roundN κ R) (Params.roundA k Aend j - 1) (Params.roundD κ k))) = true)
    (m D B : ℕ) : Params.foldRoundOK κ R k Aend j m D B budget = false := by
  refine Bool.eq_false_iff.mpr fun hne ↦ ?_
  obtain ⟨hB, hsq, hjl⟩ := foldRoundOK_needs hne
  have hl : lo ≤ B := (Nat.mul_self_lt_mul_self_iff.mp (hlo.trans_lt hsq)).le
  have h := List.all_eq_true.mp hall B (List.mem_range'_1.mpr ⟨hl, by omega⟩)
  exact (of_decide_eq_true h hsq).not_ge hjl

/-- Control: **level 2 of `P17B` has no fold witness at grind 10**: whatever its witness list, round 1
(`A = 38,641`, `n = 2^22`, `d = 260`) fails `foldRoundOK` at `foldBudget 10 = 896`, so the level fails the check
(every `B` with `n·261 < B² `, `B < A` has `jl n B 261 + 2·jl n 38640 260 ≥ 404 + 798 > 896`). -/
theorem fold2_no_witness_10 (pl : Whir.PLv) (ws : List (ℕ × ℕ × ℕ))
    (h2 : Whir.lvOf pl 2 = (8, 13, 5, 25457, ws)) : Whir.levelCheckG pl 2 10 = false := by
  have h1 : ∀ m D B, Params.foldRoundOK 8 13 5 25457 1 m D B (Params.foldBudget 10) = false :=
    foldRoundOK_none (lo := 23395) (by decide +kernel) (by decide +kernel)
  refine Bool.eq_false_iff.mpr fun hc ↦ ?_
  simp only [Whir.levelCheckG, h2, Bool.and_eq_true] at hc
  have h0 := List.all_eq_true.mp hc.2 0 (by simp)
  rw [h1] at h0
  exact Bool.false_ne_true h0

/-- Controls of `levelCheckG` and `roundsCheckOfG` at `P17B`: level 2 passes at its grind 11 and fails at 10; level 0
fails at grind 2 (budget `foldBudget 2 = 7`, which its rounds miss as well, so this is not the guard's control: that is
`levelCheckG_guard_ctl`); the list fails at fold grinds `[10, 10, 10]`. -/
theorem levelCheckG_ctl :
    Whir.levelCheckG Params17B.levels 2 11 = true ∧ Whir.levelCheckG Params17B.levels 2 10 = false ∧
      Whir.levelCheckG Params17B.levels 0 2 = false ∧
      Whir.roundsCheckOfG Params17B.levels [10, 10, 10] = false := by
  decide +kernel

/-- A level fails `levelCheckG` at any fold grind below 3, whatever its rounds (the `3 ≤ g` guard). -/
theorem levelCheckG_lt_three (pl : Whir.PLv) (i : ℕ) {g : ℕ} (hg : g < 3) : Whir.levelCheckG pl i g = false := by
  simp [Whir.levelCheckG, show ¬ 3 ≤ g by omega]

/-- Control of the `3 ≤ g` guard alone: the one-round level `(κ 0, R 3, k 1, Aend 8)` with witness `(m 1, D 1, B 5)`
passes at grind 3 and fails at grind 2, and `foldBudget 2 = foldBudget 3 = 7`, so the two checks differ only in the
guard. -/
theorem levelCheckG_guard_ctl :
    Lvm6.Params.foldBudget 2 = Lvm6.Params.foldBudget 3 ∧
      Whir.levelCheckG [(0, 3, 1, 8, [(1, 1, 5)])] 0 3 = true ∧
      Whir.levelCheckG [(0, 3, 1, 8, [(1, 1, 5)])] 0 2 = false := by
  decide +kernel

/-- A single sample would exceed the budget at both new transitions. -/
theorem singleMidFails :
    ¬ Whir.MidRow.Ok Params17B.levels (Whir.midRow P17B Params17B.levels 0) ∧
    ¬ Whir.MidRow.Ok Params17B.levels (Whir.midRow P17B Params17B.levels 1) := by decide +kernel

/-- **The mid rows of `P17B`**: heights `23, 22`, queries `36, 24`. -/
theorem midRow_P17B : (List.range 2).map (Whir.midRow P17B Params17B.levels) =
    [⟨0, 16, 6, 23, 13, 4, 22, 7, 36, 5, 21, 189679 - 4, 0⟩,
      ⟨1, 12, 4, 22, 8, 5, 21, 4, 24, 5, 21, 25457 - 5, 0⟩] := by
  decide +kernel

theorem finRow_P17B : Whir.finRow P17B 2 = ⟨8, 5, 21, 2, 17, 6, 20⟩ := by decide +kernel

/-- Level 2 (final) at `P17B`. -/
noncomputable def finB : Whir.FinLv LeanVM.Parameters.E2 Whir.WtE (2 ^ 21) 5 :=
  Whir.finAt3 P17B Params17B.levels rowsOK3_P17B.hf

/-- Level 1 at `P17B`. -/
noncomputable def midB1 : Whir.MidLvPair LeanVM.Parameters.E2 Whir.WtE (2 ^ 22) 4 (2 ^ 21) 5 :=
  Whir.midAtW P17B Params17B.levels 1 rowsOK3_P17B.h1

/-- Level 0 at `P17B`. -/
noncomputable def midB0L : Whir.MidLvPair LeanVM.Parameters.E2 Whir.WtE (2 ^ 23) 6 (2 ^ 22) 4 :=
  Whir.midAtW P17B Params17B.levels 0 rowsOK3_P17B.h0

theorem midB0L_eq : midB0L = Whir.midEOfW 0 32 Params17B.levels 0 16 6 23 13 4 22 7 36 5 21 (189679 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl

theorem midB1_eq : midB1 = Whir.midEOfW 0 64 Params17B.levels 1 12 4 22 8 5 21 4 24 5 21 (25457 - 5) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) := rfl

theorem finB_eq : finB = Whir.finEOfIG 11 Params17B.levels 2 8 5 21 2 17 6 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- The ladder at `P17B`. -/
noncomputable def ladB : Whir.LadPair LeanVM.Parameters.E2 Whir.WtE (2 ^ (P17B.lvl 0).ht) (P17B.lvl 0).fold :=
  Whir.ladAt3 P17B Params17B.levels rowsOK3_P17B

/-- **The ladder's hypotheses at `P17B`**: from level 0's start agreement `A_end − ℓ₀ = 1,064,712 − 6`. -/
theorem ladB_ok :
    Whir.LadOKPair Whir.chalE2 Whir.εW ladB ((Whir.lvOf Params17B.levels 0).2.2.2.1 - (P17B.lvl 0).fold) :=
  Whir.ladAt3_ok (by decide +kernel) rowsOK3_P17B

end Lvm6
