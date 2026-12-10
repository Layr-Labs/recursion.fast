-- New for H3: the WHIR ladder of a four-level shape (`P17H`: `P17G` without level 4). The final level's data and
-- hypotheses with its commitment index as a parameter (`finEOfI`, `finOK_EOfI`: `finEOf`, `finOK_EOf` at index `i`,
-- word-for-word), the rows of a four-level shape (`RowsOK4`), the ladder `ladAt4` and `ladAt4_ok`, and the rows at
-- `P17H` (`rowsOK4_P17H`, decided).
import Lvm6FormatP17H

/-!
# The four-level WHIR ladder (`P17H`)

* **`finEOfI pl i …`**: the final level at commitment index `i` (`finEOf` is `finEOfI` at `4`: `finEOf_eq`).
* **`finOK_EOfI`**: its hypotheses from PARAM's numbers at level `i` (the proof of `finOK_EOf` with `4 ↦ i`).
* **`FinRowI.Ok pl i r`**, **`RowsOK4 sh pl`**: four levels, fold grind 10 and OOD grind 18, rows 0–2 with a next
  level (`midRow`), row 3 final (`finRow sh 3` at index 3); decidable.
* **`ladAt4 sh pl hr`**, **`ladAt4_ok`**: `LadOK chalE2 εW (ladAt4 …) (Aend₀ − ℓ₀)`.
* **`rowsOK4_P17H : RowsOK4 P17H Params17H.levels`**, `midRow_P17H`, `finRow_P17H`: the rows at `P17H` (the first
  three are `P17G`'s; the final row is `P17G`'s level 3 with no next list).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

/-- **The final level at commitment index `i`** (PARAM's list `pl`): `finEOf` with its index `4` a parameter. -/
noncomputable def finEOfI (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  g := 10
  gq := gq
  i := i
  t₀ := 1
  par := parOf pl i
  fv := fvE false h ℓ hh
  chk := chkE 2 κ
  word := wordE false i (0 + ℓ) h
  WOK := wokE κ ℓ

/-- `finEOf` is the final level at index `4`. -/
theorem finEOf_eq (pl : PLv) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    finEOf pl κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht = finEOfI pl 4 κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht := rfl

/-- **The final level's hypotheses at index `i`** from PARAM's numbers (`finOK_EOf` with `4 ↦ i`). -/
theorem finOK_EOfI {pl : PLv} (hpl : roundsCheckOf pl = true) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hi : i < pl.length) (hgq : gq ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 8 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 + 8 * (t + 1) * 0 * (2 ^ h) ^ t ≤
      7 * 2 ^ gq * (2 ^ h) ^ t) :
    FinOK chalE2 εW (finEOfI pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht) ((lvOf pl i).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOf (F := E2) card_E2 hpl hi
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOf pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heF := eFin_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) gq (lvOf pl i).2.2.2.1 hq
  exact {
    hg := by show 10 ≤ 64; norm_num
    hgq := hgq
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false i h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_E (le_of_lt hκ) (by norm_num) (eSum_le_εI.trans_lt εW_lt_one)
      eSum_le_εI w hw σ rs s
    heF := by dsimp only [finEOfI]; rw [hA]; exact heF.trans_lt εW_lt_one
    heFT := by dsimp only [finEOfI]; rw [hA]; exact heF }

/-- **The final row's conditions at level `i`** of PARAM's list (`FinRow.Ok` with `4 ↦ i`). -/
structure FinRowI.Ok (pl : PLv) (i : ℕ) (r : FinRow) : Prop where
  hκ : r.κ < 64
  hℓ : 1 ≤ r.ℓ
  hℓ' : r.ℓ ≤ 64
  hh : r.h ≤ 64
  hc : 0 < r.c
  hch : r.c * r.h ≤ 128
  ht : r.t ≤ (r.kq + 1) * r.c
  hi : i < pl.length
  hgq : r.gq ≤ 64
  hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ r.h
  hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ r.κ - 1 + r.ℓ
  hk : (lvOf pl i).2.2.1 = r.ℓ
  hq : 8 * ((lvOf pl i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 8 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
    7 * 2 ^ r.gq * (2 ^ r.h) ^ r.t

instance (pl : PLv) (i : ℕ) (r : FinRow) : Decidable (FinRowI.Ok pl i r) :=
  decidable_of_iff (r.κ < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧
      r.t ≤ (r.kq + 1) * r.c ∧ i < pl.length ∧ r.gq ≤ 64 ∧
      roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ r.κ - 1 + r.ℓ ∧ (lvOf pl i).2.2.1 = r.ℓ ∧
      8 * ((lvOf pl i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 8 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
        7 * 2 ^ r.gq * (2 ^ r.h) ^ r.t)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩⟩

/-- **A four-level shape's rows hold** at PARAM's list: four levels, fold grind 10 and OOD grind 18, rows 0–2 with
a next level, row 3 final at index 3. -/
structure RowsOK4 (sh : Shape) (pl : PLv) : Prop where
  hlen : sh.levels.length = 4
  hgr : ∀ l ∈ sh.levels, l.gFold = 10 ∧ l.gOod ≤ 64
  h0 : (midRow sh pl 0).Ok pl
  h1 : (midRow sh pl 1).Ok pl
  h2 : (midRow sh pl 2).Ok pl
  hf : FinRowI.Ok pl 3 (finRow sh 3)

/-- **The final level of a four-level shape** (level `3`). -/
noncomputable def finAt4 (sh : Shape) (pl : PLv) (hr : FinRowI.Ok pl 3 (finRow sh 3)) :
    FinLv E2 WtE (2 ^ (finRow sh 3).h) (finRow sh 3).ℓ :=
  finEOfI pl 3 (finRow sh 3).κ (finRow sh 3).ℓ (finRow sh 3).h (finRow sh 3).kq (finRow sh 3).t
    (finRow sh 3).c (finRow sh 3).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht

/-- **The ladder of a four-level shape.** -/
noncomputable def ladAt4 (sh : Shape) (pl : PLv) (hr : RowsOK4 sh pl) :
    Lad E2 WtE (2 ^ (sh.lvl 0).ht) (sh.lvl 0).fold :=
  .mid (midAt sh pl 0 hr.h0) (.mid (midAt sh pl 1 hr.h1) (.mid (midAt sh pl 2 hr.h2)
    (.fin (finAt4 sh pl hr.hf))))

theorem finOK_At4 {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : FinRowI.Ok pl 3 (finRow sh 3)) :
    FinOK chalE2 εW (finAt4 sh pl hr) ((lvOf pl 3).2.2.2.1 - (finRow sh 3).ℓ) :=
  finOK_EOfI hpl 3 (finRow sh 3).κ (finRow sh 3).ℓ (finRow sh 3).h (finRow sh 3).kq (finRow sh 3).t
    (finRow sh 3).c (finRow sh 3).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht hr.hi hr.hgq hr.hN hr.hD
    hr.hk hr.hq

/-- **The ladder's hypotheses hold for a four-level shape** whose rows hold at a checked PARAM list, from level
0's start agreement `Aend₀ − ℓ₀`. -/
theorem ladAt4_ok {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : RowsOK4 sh pl) :
    LadOK chalE2 εW (ladAt4 sh pl hr) ((lvOf pl 0).2.2.2.1 - (sh.lvl 0).fold) :=
  ⟨midOK_At hpl 0 hr.h0, midOK_At hpl 1 hr.h1, midOK_At hpl 2 hr.h2, finOK_At4 hpl hr.hf⟩

end Lvm6.Whir

namespace Lvm6

/-- **The rows of `P17H` hold** (fold grind 10, OOD grind 18; the final level 3 has no next list). -/
theorem rowsOK4_P17H : Whir.RowsOK4 P17H Params17H.levels :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **The rows of `P17H`** (`midE i ko ℓ h κ' ℓ' h' kq t c gQ A'`, `finE κ ℓ h kq t c gq`): rows 0–2 are `P17G`'s;
the final row has `κ = 6` (the residual's variables), 18 openings from 3 draws, query grind 18. -/
theorem midRow_P17H : (List.range 3).map (Whir.midRow P17H Params17H.levels) =
    [⟨0, 17, 6, 22, 14, 4, 21, 10, 54, 5, 22, 191450 - 4, 18⟩, ⟨1, 13, 4, 21, 10, 4, 20, 5, 31, 6, 22, 35745 - 4, 18⟩,
      ⟨2, 9, 4, 20, 6, 4, 19, 3, 22, 6, 21, 7261 - 4, 18⟩] := by
  decide +kernel

theorem finRow_P17H : Whir.finRow P17H 3 = ⟨6, 4, 19, 2, 18, 6, 18⟩ := by decide +kernel

/-- The ladder at `P17H` and its hypotheses. -/
noncomputable def ladH : Whir.Lad LeanVM.Parameters.E2 Whir.WtE (2 ^ (P17H.lvl 0).ht) (P17H.lvl 0).fold :=
  Whir.ladAt4 P17H Params17H.levels rowsOK4_P17H

theorem ladH_ok : Whir.LadOK Whir.chalE2 Whir.εW ladH ((Whir.lvOf Params17H.levels 0).2.2.2.1 - (P17H.lvl 0).fold) :=
  Whir.ladAt4_ok (by rw [levels_P17H]; decide +kernel) rowsOK4_P17H

end Lvm6
