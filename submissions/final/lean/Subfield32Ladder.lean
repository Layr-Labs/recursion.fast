import Focus
-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`, `εIB = 2047·2^-139`): the deployed slack ladder of `P17B`
-- over the generic two-OOD threshold ladder (`Lvm6WhirSL`): `wGlueE2`, `den_wGlueE2`, `hglue_E2`,
-- `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS`, and `ladB` (`fold = [6, 4, 4]`,
-- `ht = [26, 25, 23]`, `R = [10, 13, 15]`, `queries = [21, 16, 14]`, `Aends = [2111257, 376494, 49075]`).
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

/-! ## Raw-leaf row-binding encoder (`open-before-lam`, `32` `K`-words = `16` `E2`s per leaf) -/

/-- Pack a `32`-`K`-word leaf row into `16` `E2` elements (`⟨w[2j], w[2j+1]⟩`). -/
def rowToE2 (r : List K) : List E2 :=
  (List.range 16).map fun j ↦ ⟨r.getD (2 * j) 0, r.getD (2 * j + 1) 0⟩

/-- Pack a list of opened leaf rows into `16 * rows.length` `E2` elements. -/
def rowsToE2 (rows : List (List K)) : List E2 :=
  rows.flatMap rowToE2

theorem rowToE2_length (r : List K) : (rowToE2 r).length = 16 := by
  simp [rowToE2]

theorem rowToE2_inj {r₁ r₂ : List K} (h1 : r₁.length = 32) (h2 : r₂.length = 32)
    (heq : rowToE2 r₁ = rowToE2 r₂) : r₁ = r₂ := by
  refine List.ext_getElem (by omega) fun idx hlt1 hlt2 ↦ ?_
  have hj : idx / 2 < 16 := by omega
  have hget := congrArg (fun l : List E2 ↦ l[idx / 2]?) heq
  simp only [rowToE2, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
  have hre := congrArg QuadraticAlgebra.re hget
  have him := congrArg QuadraticAlgebra.im hget
  by_cases hev : idx % 2 = 0
  · have hidx : 2 * (idx / 2) = idx := by omega
    rw [hidx, List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at hre
    exact hre
  · have hidx : 2 * (idx / 2) + 1 = idx := by omega
    rw [hidx, List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at him
    exact him

theorem rowsToE2_inj : ∀ {rows₁ rows₂ : List (List K)},
    rows₁.length = rows₂.length →
    (∀ r ∈ rows₁, r.length = 32) → (∀ r ∈ rows₂, r.length = 32) →
    rowsToE2 rows₁ = rowsToE2 rows₂ → rows₁ = rows₂
  | [], [], _, _, _, _ => rfl
  | r₁ :: rs₁, r₂ :: rs₂, hlen, h1, h2, heq => by
    simp only [rowsToE2, List.flatMap_cons] at heq
    have htake := congrArg (List.take 16) heq
    have hdrop := congrArg (List.drop 16) heq
    rw [List.take_left' (rowToE2_length r₁), List.take_left' (rowToE2_length r₂)] at htake
    rw [List.drop_left' (rowToE2_length r₁), List.drop_left' (rowToE2_length r₂)] at hdrop
    have hr := rowToE2_inj (h1 r₁ (by simp)) (h2 r₂ (by simp)) htake
    have hrs := rowsToE2_inj (by simpa using hlen) (fun r h => h1 r (by simp [h]))
      (fun r h => h2 r (by simp [h])) hdrop
    rw [hr, hrs]

/-! ## The deployed levels at thresholds -/

/-- **A deployed level with a next one at thresholds (`open-before-lam`)** (fold threshold `TF`, pair-OOD threshold `TO`,
position threshold `TQ`, post-opening `λ` threshold `TLam`, fold budget `b`, the two-point glue `wGlueE2`). -/
noncomputable def midEOfWS (TF TO TQ TLam b wd' : ℕ) (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF
  TO := TO
  TQ := TQ
  TLam := TLam
  nBind := 16 * t
  rowBind := rowsToE2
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

/-- **A deployed level's hypotheses at thresholds (`open-before-lam`, `εIB = 2046·2^-139`)**. -/
theorem midOKS_EOfWS {TF TO TQ TLam b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hTLam : TLam ≤ 2 ^ 64) (wd' : ℕ)
    {pl : PLv} (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hpl : levelCheckB pl i b = true)
    (hadm : Params17BS.admitsT b TF = true)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO = true)
    (hp : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ 2046 * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : Params17BS.lamOKT t 2 (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) TLam = true) :
    MidOKS Params17BS.εIB_enn (midEOfWS TF TO TQ TLam b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heP := ePosT_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ (lvOf pl i).2.2.2.1 hp
  have heL := eLamT_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TLam (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hlam
  have heO := eOod2T_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TO (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hood
  exact {
    hTf := hTF
    hTO := hTO
    hTQ := hTQ
    hTLam := hTLam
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
    heP := by dsimp only [midEOfWS]; rw [hA]; exact heP.trans_lt Params17BS.εIB_lt_one
    hePT := by dsimp only [midEOfWS]; rw [hA]; exact heP
    heL := heL.trans_lt Params17BS.εIB_lt_one
    heLT := heL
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

/-- **The final level's hypotheses at thresholds** (`εIB = 2046·2^-139`). -/
theorem finOKS_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ 2046 * 2 ^ 64 * (2 ^ h) ^ t) :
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

/-- **MCHG-Merkle adaptive hypotheses for a deployed mid level (`open-before-lam`, `εIB = 2046·2^-139`)**. -/
theorem midOKSMchg_EOfWS {TF TO TQ TLam b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hTLam : TLam ≤ 2 ^ 64) (wd' : ℕ)
    {pl : PLv} (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO = true)
    (hp : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ 2046 * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : Params17BS.lamOKT t 2 (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) TLam = true)
    (hA1 : 1 ≤ (lvOf pl i).2.2.2.1)
    (hp_mchg : 2048 * TQ * (((lvOf pl i).2.2.2.1 + Lvm6.Focus.deltaA i - 1) ^ t * 2 ^ 128) ≤
      2046 * 2 ^ 64 * (2 ^ h) ^ t) :
    MidOKSMchg Params17BS.εIB_enn (midEOfWS TF TO TQ TLam b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := midOKS_EOfWS hTF hTO hTQ hTLam wd' i ko ℓ h κ' ℓ' h' kq t (Params17BS.mchgDrawC i) A' z
    hκ hko hℓ hℓ' hh hh' hc hch ht hpl hadm hN hD hk hgap hood hp hlam
  have hePM := ePosT_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ ((lvOf pl i).2.2.2.1 + Lvm6.Focus.deltaA i) hp_mchg
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [midEOfWS]; rw [h6]; exact hA1
    hePT_mchg := by dsimp only [midEOfWS]; rw [h6]; exact hePM
    hcom := fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE z i h ℓ (ko + 1) hh rs cs wd0 Wc hc0 hi ps rows r heq }

/-- **MCHG-Merkle adaptive hypotheses for the deployed final level** (`εIB = 2046·2^-139`). -/
theorem finOKSMchg_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ 2046 * 2 ^ 64 * (2 ^ h) ^ t)
    (hA1 : 1 ≤ (lvOf pl i).2.2.2.1)
    (hq_mchg : 2048 * TQ * (((lvOf pl i).2.2.2.1 + Lvm6.Focus.deltaA i - 1) ^ t * 2 ^ 128) ≤
      2046 * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKSMchg Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := finOKS_EOfIS hTF hTQ hpl hadm κ ℓ h kq t (Params17BS.mchgDrawC i) hκ hℓ hℓ' hh hc hch ht hN hD hk hq
  have heFM := eFinT_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) TQ ((lvOf pl i).2.2.2.1 + Lvm6.Focus.deltaA i) hq_mchg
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

/-- **Level 2 (final) of the slack ladder (`A3b-W6+7A` `[26, 25, 24]`, `gFold = 16`)**: index 2, `κ = 8`, `ℓ = 4`, `2^24` positions,
`kq = 2`, 14 openings of 5 positions a draw, fold threshold `foldT[2]` at need `50433`, query threshold `queryT[2]`. -/
noncomputable def finB : Lvm6.Whir.FinLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 :=
  Lvm6.Subfield32.Deployed.finEOfIS 365410141677077 30665986917526 50433 Lvm6.Params17BS.levels 2 8 4 24 2 14 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 1 of the slack ladder (`A3b-W6+7A` `[26, 25, 24]`, `gFold = 16`)**: index 1, `ko = 11`, 4 fold rounds, `2^25` positions,
next `κ' = 8` (4 rounds, row width 32) on `2^24`, `kq = 3`, 17 openings of 5 positions a draw, start agreement of
level 2 `A' = 69,397 − 4`, fold threshold `foldT[1]` at need `51158`, pair-OOD at `2^64`, position threshold `queryT[1]`,
post-opening `λ` threshold `lamT[1]`. -/
noncomputable def midB1 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) 4 (2 ^ 24) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 360231628976896 (2 ^ 64) 593511542529 393163008025943 51158 32 Lvm6.Params17BS.levels
    1 11 4 25 8 4 24 3 16 5 (69397 - 4) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 0 of the slack ladder (`A3b-W6+7A` `[26, 25, 24]`, `gFold = 16`)**: index 0 (the stack, `z = true`), `ko = 15`, 6 fold rounds,
`2^26` positions (`R = 10`), next `κ' = 12` (4 rounds, row width 32) on `2^25`, `kq = 5`, 21 openings of 4
positions a draw, start agreement of level 1 `A' = 376,046 − 4`, fold threshold `foldT[0]` at need `51188`,
pair-OOD at `2^64`, position threshold `queryT[0]`, post-opening `λ` threshold `lamT[0]`. -/
noncomputable def midB0L : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 (2 ^ 25) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 360020506274909 (2 ^ 64) 1016884870461 248372323717621 51188 32 Lvm6.Params17BS.levels
    0 15 6 26 12 4 25 5 21 4 (376046 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The slack ladder at `P17B` (`A3b-W6+7A` `[26, 25, 24]`, `gFold = 16`)**. -/
noncomputable def ladB : Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 :=
  .mid midB0L (.mid midB1 (.fin finB))

/-- The ladder's literals are the slack ledger's: thresholds, needs, ends, queries, and `P17B`'s heights and folds. -/
theorem ladB_params : foldT = [360020506274909, 360231628976896, 365410141677077] ∧
    Lvm6.Focus.queryT = [1016884870461, 593511542529, 30665986917526] ∧
    lamT = [248372323717621, 393163008025943] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    foldNeed = [51188, 51158, 50433] ∧ Lvm6.Focus.queries = [21, 16, 14] ∧
    (List.range 3).map (fun i ↦ (Lvm6.Whir.lvOf levels i).2.2.2.1) = [2108457, 376046, 69397] ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) = [(26, 6), (25, 4), (24, 4)] := by
  decide +kernel

/-- **The slack ladder's hypotheses** at `εIB = 2046·2^-139`, from level 0's start agreement `2,108,457 − 6`. -/
theorem ladB_ok : Lvm6.Whir.LadOKS Lvm6.Params17BS.εIB_enn ladB (2108457 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) (by norm_num) 32
      0 15 6 26 12 4 25 5 21 4 (376046 - 4) true
      _ _ _ _ _ _ _ _ _ hc0 ha0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) (by norm_num) 32
      1 11 4 25 8 4 24 3 16 5 (69397 - 4) false
      _ _ _ _ _ _ _ _ _ hc1 ha1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKS_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2 8 4 24 2 14 5 _ _ _ _ _ _ _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **MCHG-Merkle adaptive hypotheses for `ladB`** (`εIB = 2046·2^-139`, `open-before-lam`, `A_eff = A_end + ΔA`). -/
theorem ladB_ok_mchg : Lvm6.Whir.LadOKSMchg Lvm6.Params17BS.εIB_enn ladB 26 (2108457 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩⟩
  · exact Lvm6.Subfield32.Deployed.midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) (by norm_num) 32
      0 15 6 26 12 4 25 5 21 4 (376046 - 4) true _ _ _ _ _ _ _ _ _ rfl hc0 ha0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) (by norm_num) 32
      1 11 4 25 8 4 24 3 16 5 (69397 - 4) false _ _ _ _ _ _ _ _ _ rfl hc1 ha1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKSMchg_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2
      8 4 24 2 14 5 _ _ _ _ _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lvm6.Subfield32.Deployed

#print axioms Lvm6.Subfield32.Deployed.ladB_ok_mchg
