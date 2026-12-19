-- Shape B (`M = 22`, `43L-ZeroQ-MCHG-262523-By`, `εIB = 2023·2^-139 (`εIBU`)`): the deployed slack ladder of `P17B`
-- over the generic two-OOD threshold ladder (`Lvm6WhirSL`): `wGlueE2`, `den_wGlueE2`, `hglue_E2`,
-- `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS`, and `ladB` (`fold = [6, 4, 4]`,
-- `ht = [23, 22, 21]`, `R = [10, 13, 15]`, `queries = [30, 22, 17]`, `Aends = [745553, 133114, 24534]`).
import Subfield32NumT
import Lvm6FormatP17B
import Lvm6WhirSL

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

/-- **MCHG-Merkle adaptive hypotheses for a deployed mid level** (`εIB = 2023·2^-139 (`εIBU`)`; the family's `hX`/`hM1`/`hM2` at the deployed tree). -/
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
    (hA2 : 2 ≤ (lvOf pl i).2.2.2.1)
    (hi3 : i < 3) (hhT : h = treeH i) (hAT : (lvOf pl i).2.2.2.1 = treeA i) (hTQi : TQ = Params17BS.queryT.getD i 0)
    (htW : t = treeW i) (hjl : jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') = Params17BS.nextList i) :
    MidOKSMchg Params17BS.εIB_enn (midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := midOKS_EOfWS hTF hTO hTQ wd' i ko ℓ h κ' ℓ' h' kq t (Params17BS.mchgDrawC i) A' z
    hκ hko hℓ hℓ' hh hh' hc hch ht hpl hadm hN hD hk hgap hood hq
  subst hhT htW hTQi
  obtain ⟨hX, hM1, hM2⟩ := hyps_deployed hi3
    (midEOfWS TF TO _ b wd' pl i ko ℓ _ κ' ℓ' h' kq _ _ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L rfl
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [midEOfWS]; rw [h6]; exact hA2
    hX := by
      dsimp only [midEOfWS]; rw [h6, hAT]
      intro x y; have hxy := hX x y; rw [← hjl] at hxy; exact hxy
    hM1 := by dsimp only [midEOfWS]; rw [h6, hAT]; exact hM1
    hM2 := hM2
    hcom := fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE z i (treeH i) ℓ (ko + 1) hh rs cs wd0 Wc hc0 hi ps rows r heq }

/-- **MCHG-Merkle adaptive hypotheses for the deployed final level** (`εIB = 2023·2^-139 (`εIBU`)`; the family's `hX`/`hM1` at the deployed tree). -/
theorem finOKSMchg_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t)
    (hA2 : 2 ≤ (lvOf pl i).2.2.2.1)
    (hi3 : i < 3) (hhT : h = treeH i) (hAT : (lvOf pl i).2.2.2.1 = treeA i) (hTQi : TQ = Params17BS.queryT.getD i 0)
    (htW : t = treeW i) :
    FinOKSMchg Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := finOKS_EOfIS hTF hTQ hpl hadm κ ℓ h kq t (Params17BS.mchgDrawC i) hκ hℓ hℓ' hh hc hch ht hN hD hk hq
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [finEOfIS]; rw [h6]; exact hA2
    hX := by
      dsimp only [finEOfIS]; rw [h6, hAT]
      subst hhT htW; rw [hTQi]
      exact (hyps_deployed_fin hi3 (finEOfIS TF TQ b pl i κ ℓ _ kq _ _ hκ hℓ hℓ' hh hc hch ht).Fv rfl).1
    hM1 := by
      dsimp only [finEOfIS]; rw [h6, hAT]
      subst hhT htW
      exact (hyps_deployed_fin hi3 (finEOfIS TF TQ b pl i κ ℓ _ kq _ _ hκ hℓ hℓ' hh hc hch ht).Fv rfl).2
    hcom := fun rs cs wd0 Wc _ hc0 ps rows r _ heq ↦
      hcom_fvE false i h ℓ hh rs cs wd0 Wc hc0 ps rows r heq
    hchk_ret := fun w σ rs s ↦ ⟨_, rfl⟩
    hchk_ok := fun w σ hw rs s hret ↦ by
      simp only [finEOfIS, Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.ret.injEq, decide_eq_true_eq] at hret
      dsimp only [finEOfIS, Lvm6.Subfield32.Deployed.finE2]
      rwa [Lvm6.Subfield32.Deployed.den_fpolyE hκ.le (wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
        (by rw [Lvm6.Subfield32.Deployed.wFolds_fst]; exact hw.1) s] }

end Lvm6.Subfield32.Deployed

namespace Lvm6.Subfield32.Deployed
open Lvm6 Lvm6.Whir
open Lvm6.Params17BS

/-- **Level 2 (final) of the slack ladder (`43L-ZeroQ-MCHG-262523-By`)**: index 2, `κ = 8`, `ℓ = 4`, `2^23` positions,
`kq = 2`, 14 openings of 5 positions a draw, fold threshold `foldT[2]` at need `3067`, query threshold `queryT[2]`. -/
noncomputable def finB : Lvm6.Whir.FinLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 21) 4 :=
  Lvm6.Subfield32.Deployed.finEOfIS 5941168598741775 37212895191455 3067 Lvm6.Params17BS.levels 2 8 4 21 2 17 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 1 of the slack ladder (`43L-ZeroQ-MCHG-262523-By`)**: index 1, `ko = 11`, 4 fold rounds, `2^25` positions,
next `κ' = 8` (4 rounds, row width 32) on `2^23`, `kq = 3`, 16 openings of 5 positions a draw, start agreement of
level 2 `A' = 49,075 − 4`, fold threshold `foldT[1]` at need `3196`, pair-OOD at `2^64`, query threshold `queryT[1]`. -/
noncomputable def midB1 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 (2 ^ 21) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 5701365485713713 (2 ^ 64) 46826330965340 3196 32 Lvm6.Params17BS.levels
    1 11 4 22 8 4 21 4 22 5 (24534 - 4) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 0 of the slack ladder (`43L-ZeroQ-MCHG-262523-By`)**: index 0 (the stack, `z = true`), `ko = 15`, 6 fold rounds,
`2^26` positions (`R = 10`), next `κ' = 12` (4 rounds, row width 32) on `2^25`, `kq = 5`, 21 openings of 4
positions a draw, start agreement of level 1 `A' = 376,494 − 4`, fold threshold `foldT[0]` at need `3193`,
pair-OOD at `2^64`, query threshold `queryT[0]`. -/
noncomputable def midB0L : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 (2 ^ 22) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 5706722233742883 (2 ^ 64) 1835111359556 3193 32 Lvm6.Params17BS.levels
    0 15 6 23 12 4 22 5 30 5 (133114 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The slack ladder at `P17B` (`43L-ZeroQ-MCHG-262523-By`)**. -/
noncomputable def ladB : Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 :=
  .mid midB0L (.mid midB1 (.fin finB))

/-- The ladder's literals are the slack ledger's: thresholds, needs, ends, queries, and `P17B`'s heights and folds. -/
theorem ladB_params : foldT = [5706722233742883, 5701365485713713, 5941168598741775] ∧
    queryT = [1835111359556, 46826330965340, 37212895191455] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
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

/-- **MCHG-Merkle adaptive hypotheses for `ladB`** (`εIB = 2023·2^-139 (`εIBU`)`, `OPT-A`; the θ-family hypotheses at
`A_end`). Each new equality is discharged by `decide +kernel`: `hTQi` because the ladder's `TQ` literal is
`queryT.getD i 0`; `hi3`, `hhT`, `hAT`, `htW`, `hjl`, `hA2` and the base row `hq` likewise. -/
theorem ladB_ok_mchg : Lvm6.Whir.LadOKSMchg Lvm6.Params17BS.εIB_enn ladB 23 (745553 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩⟩
  · exact midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) 32
      0 15 6 23 12 4 22 5 30 5 (133114 - 4) true _ _ _ _ _ _ _ _ _ rfl hc0 ha0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) 32
      1 11 4 22 8 4 21 4 22 5 (24534 - 4) false _ _ _ _ _ _ _ _ _ rfl hc1 ha1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finOKSMchg_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2
      8 4 21 2 17 6 _ _ _ _ _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end Lvm6.Subfield32.Deployed
