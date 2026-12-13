import Lvm6VBWhir
import Subfield32Wok
import Subfield32Lanes
import Subfield32Num2

set_option maxRecDepth 5000
namespace Lvm6.Subfield32.Deployed
open _root_.Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal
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

/-- A deployed level with a next one whose commitment row width is `wd'` (`midEOf` generalized beyond `wd = 32`). -/
noncomputable def midEOfW (gOd wd' : ℕ) (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLv E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  g := 11
  gO := gOd
  gQ := gQ
  ht := h'
  wd := wd'
  i := i
  t₀ := 1
  par := parOfG 11 pl i
  A' := A'
  vals := valsE z h ℓ (ko + 1) hh
  wGlue := wGlueE κ' ℓ' ko t h
  word := wordE z i (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- A deployed level's hypotheses with arbitrary next commitment width `wd'`, from level `i`'s rounds checked at the
program's fold grind 11. -/
theorem midOK_EOfW {gOd : ℕ} (hgOd : gOd ≤ 64) (wd' : ℕ) {pl : PLv}
    (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hpl : levelCheckG pl i 11 = true) (hgQ : gQ ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hadm : Lvm6.Params.admits ((jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')).choose 2 * (ko + 1)) gOd = true)
    (hq : 8 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      8 * (t + 1) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t ≤ 7 * 2 ^ gQ * (2 ^ h) ^ t) :
    MidOK chalE2 εW (midEOfW gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfG (F := E2) card_E2 hpl
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfG 11 pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heQ := eQry_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    (lvOf pl i).2.2.2.1 hq
  have heO := eOod_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gOd (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hadm
  exact {
    hg := by show 11 ≤ 64; norm_num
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
    hglue := fun w hw rs o ↦ hglue_E hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- Level `i` of a shape with next commitment row width `2 * 2 ^ ℓ'`. -/
noncomputable def midAtW (sh : Shape) (pl : PLv) (i : ℕ) (hr : (midRow sh pl i).Ok pl) :
    MidLv E2 WtE (2 ^ (midRow sh pl i).h) (midRow sh pl i).ℓ (2 ^ (midRow sh pl i).h') (midRow sh pl i).ℓ' :=
  midEOfW (midRow sh pl i).gO (2 * 2 ^ (midRow sh pl i).ℓ') pl (midRow sh pl i).i (midRow sh pl i).ko
    (midRow sh pl i).ℓ (midRow sh pl i).h (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h'
    (midRow sh pl i).kq (midRow sh pl i).t (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A'
    (decide (i = 0)) hr.hκ hr.hko hr.hℓ hr.hℓ' hr.hh hr.hh' hr.hc hr.hch hr.ht

theorem midOK_AtW {sh : Shape} {pl : PLv} (i : ℕ) (hpl : levelCheckG pl i 11 = true) (hr : (midRow sh pl i).Ok pl) :
    MidOK chalE2 εW (midAtW sh pl i hr) ((lvOf pl i).2.2.2.1 - (midRow sh pl i).ℓ) (i + 1)
      (domE (midRow sh pl i).h' hr.hh') (2 ^ (midRow sh pl i).κ' - 1 + (midRow sh pl i).ℓ')
      (wokE (midRow sh pl i).κ' (midRow sh pl i).ℓ') :=
  midOK_EOfW hr.hgO (2 * 2 ^ (midRow sh pl i).ℓ') (midRow sh pl i).i (midRow sh pl i).ko (midRow sh pl i).ℓ
    (midRow sh pl i).h (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h' (midRow sh pl i).kq
    (midRow sh pl i).t (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A' (decide (i = 0))
    hr.hκ hr.hko hr.hℓ hr.hℓ' hr.hh hr.hh' hr.hc hr.hch hr.ht hpl hr.hgQ hr.hN hr.hD hr.hk hr.hgap hr.hadm hr.hq
noncomputable def finAt3 (sh : Shape) (pl : PLv) (hr : FinRowI.Ok pl 2 (finRow sh 2)) :
    FinLv E2 WtE (2 ^ (finRow sh 2).h) (finRow sh 2).ℓ :=
  finEOfIG (sh.lvl 2).gFold pl 2 (finRow sh 2).κ (finRow sh 2).ℓ (finRow sh 2).h (finRow sh 2).kq (finRow sh 2).t
    (finRow sh 2).c (finRow sh 2).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht

/-- **The ladder of a three-level shape** (with next commitment widths `2 * 2 ^ ℓ'`). -/
noncomputable def ladAt3 (sh : Shape) (pl : PLv) (hr : RowsOK3 sh pl) :
    Lad E2 WtE (2 ^ (sh.lvl 0).ht) (sh.lvl 0).fold :=
  .mid (midAtW sh pl 0 hr.h0) (.mid (midAtW sh pl 1 hr.h1) (.fin (finAt3 sh pl hr.hf)))

theorem finOK_At3 {sh : Shape} {pl : PLv} (hpl : levelCheckG pl 2 (sh.lvl 2).gFold = true)
    (hg : (sh.lvl 2).gFold ≤ 64) (hr : FinRowI.Ok pl 2 (finRow sh 2)) :
    FinOK chalE2 εW (finAt3 sh pl hr) ((lvOf pl 2).2.2.2.1 - (finRow sh 2).ℓ) :=
  finOK_EOfIG hpl hg (finRow sh 2).κ (finRow sh 2).ℓ (finRow sh 2).h (finRow sh 2).kq (finRow sh 2).t
    (finRow sh 2).c (finRow sh 2).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht hr.hgq hr.hN hr.hD
    hr.hk hr.hq

/-- A shape's fold grinds, read from a checked PARAM list: level `i` passes at `(sh.lvl i).gFold`. -/
theorem ladAt3_ok {sh : Shape} {pl : PLv} (hpl : roundsCheckOfG pl (sh.levels.map (·.gFold)) = true)
    (hr : RowsOK3 sh pl) :
    LadOK chalE2 εW (ladAt3 sh pl hr) ((lvOf pl 0).2.2.2.1 - (sh.lvl 0).fold) := by
  have hl {i : ℕ} (hi : i < pl.length) (hs : i < 3) : levelCheckG pl i (sh.lvl i).gFold = true :=
    levelCheckG_lvl hpl hi (hr.hlen ▸ hs)
  exact ⟨midOK_AtW 0 (hr.hgr.1 ▸ hl hr.h0.hi (by decide)) hr.h0,
    midOK_AtW 1 (hr.hgr.2.1 ▸ hl hr.h1.hi (by decide)) hr.h1, finOK_At3 (hl hr.hf.hi (by decide)) hr.hgr.2.2 hr.hf⟩


/-- The exact three-level terminal ladder on the embedded subfield domain. -/
noncomputable def ladder : Lvm6.Whir.Lad E2 WtE (2 ^ (P17B.lvl 0).ht) (P17B.lvl 0).fold :=
  ladAt3 P17B Params17B.levels Lvm6.rowsOK3_P17B

theorem ladder_ok : Lvm6.Whir.LadOK chalE2 εW ladder
    ((lvOf Params17B.levels 0).2.2.2.1 - (P17B.lvl 0).fold) :=
  ladAt3_ok (by decide +kernel) Lvm6.rowsOK3_P17B

/-- Only the query term of a middle-level proof changes at a fractional threshold. -/
private theorem retuneMid {n ℓ n' ℓ' a i' d' : ℕ} {M : MidLv E2 WtE n ℓ n' ℓ'}
    {dom' : Fin n' ↪ E2} {good : WtE.Wt (0+ℓ') → Prop}
    (old : MidOK chalE2 εW M a i' dom' d' good)
    (hq : eQryRate M.L (chalE2Q.query.rate M.gQ) (jl n' M.A' M.L.d')
      (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εW) : MidOK chalE2Q εW M a i' dom' d' good :=
  {old with heQ := hq.trans_lt εW_lt_one, heQT := hq}

/-- The final query has no next list or next-list batching charge. -/
private theorem retuneFin {n ℓ a : ℕ} {V : FinLv E2 WtE n ℓ} (old : FinOK chalE2 εW V a)
    (hq : eFinRate V.Fv (chalE2Q.query.rate V.gq)
      (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) ≤ εW) : FinOK chalE2Q εW V a :=
  {old with heF := hq.trans_lt εW_lt_one, heFT := hq}

private theorem finT_le {n w B T : ℕ} (hn : 0 < n)
    (h : 8 * T * (B^w * 2^128 + 0*n^w) ≤ 7 * 2^64 * n^w) :
    ((T : ℝ≥0∞) / 2^64) * ((B : ℝ≥0∞) / n)^w ≤ εW := by
  simpa only [Nat.cast_zero, ENNReal.zero_div, zero_add] using (qryT_le (a := 0) hn h)

theorem ladder_okQ :
    LadOK chalE2Q εW ladder ((lvOf Params17B.levels 0).2.2.2.1 - (P17B.lvl 0).fold) := by
  have old := ladder_ok
  refine ⟨retuneMid old.1 ?_, retuneMid old.2.1 ?_, retuneFin old.2.2 ?_⟩
  · rw [eQryRate, queryRate_eq, card_E2]
    apply qryT_le (by decide +kernel)
    decide +kernel
  · rw [eQryRate, queryRate_eq, card_E2]
    apply qryT_le (by decide +kernel)
    decide +kernel
  · rw [eFinRate, queryRate_eq]
    apply finT_le (by decide +kernel)
    decide +kernel


end Lvm6.Subfield32.Deployed
