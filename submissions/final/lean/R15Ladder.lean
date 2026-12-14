-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirProg, its leanVM and recursion.fast predecessors.
import R15Lanes
import Lvm6WhirProg
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal


-- The R13 interpolation witnesses. Use the imported predicates and actual R14 shape.
def ladderParams : PLv :=
  [(17, 2, 7, 264845, List.replicate 7 (35,4500,264838)),
   (13, 3, 4, 23935, List.replicate 4 (13,761,23930)),
   (9, 6, 4, 4513, List.replicate 4 (7,445,4509)),
   (5, 8, 4, 624, List.replicate 4 (39,1662,620))]

theorem roundsCheckH : roundsCheckOf ladderParams = true := by decide +kernel

theorem listCaps : ladderParams.map Params17.listOf = [49,28,37,49] ∧
    P17T24.L₀ = 49 ∧ P17T24.J₀ = 53 ∧ P17T24.gRing = 12 ∧
    Params.admits ((P17T24.J₀ + 4 - 1) * P17T24.L₀) P17T24.gRing = true := by
  decide +kernel

namespace Four19
noncomputable def midEOf (gOd : ℕ) (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLv E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  g := 10
  gO := gOd
  gQ := gQ
  ht := h'
  wd := 2 ^ (ℓ' + 1)
  i := i
  t₀ := 1
  par := parOf pl i
  A' := A'
  vals := valsE z h ℓ (ko + 1) hh
  wGlue := wGlueE κ' ℓ' ko t h
  word := wordE z i (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

noncomputable def finEOf (pl : PLv) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  g := 10
  gq := gq
  i := 3
  t₀ := 1
  par := parOf pl 3
  fv := fvE false h ℓ hh
  chk := chkE 2 κ
  word := wordE false 3 (0 + ℓ) h
  WOK := wokE κ ℓ

theorem εW_lt_one : εW < 1 := εI_lt_one

theorem midOK_EOf {gOd : ℕ} (hgOd : gOd ≤ 64) {pl : PLv} (hpl : roundsCheckOf pl = true) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ)
    (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hi5 : i < pl.length) (hgQ : gQ ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hadm : Lvm6.Params.admits ((jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')).choose 2 * (ko + 1)) gOd = true)
    (hq : 8 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      8 * (t + 1) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t ≤ 7 * 2 ^ gQ * (2 ^ h) ^ t) :
    MidOK chalE2 εW (midEOf gOd pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOf (F := E2) card_E2 hpl hi5
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOf pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heQ := eQry_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    (lvOf pl i).2.2.2.1 hq
  have heO := eOod_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gOd (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hadm
  exact {
    hg := by show 10 ≤ 64; norm_num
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
    heQ := by dsimp only [midEOf]; rw [hA]; exact heQ.trans_lt εW_lt_one
    heQT := by dsimp only [midEOf]; rw [hA]; exact heQ
    hi' := rfl
    hdom' := rfl
    hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

theorem finOK_EOf {pl : PLv} (hpl : roundsCheckOf pl = true) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (h4 : 3 < pl.length) (hgq : gq ≤ 64)
    (hN : roundN (lvOf pl 3).1 (lvOf pl 3).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 3).1 (lvOf pl 3).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl 3).2.2.1 = ℓ)
    (hq : 8 * ((lvOf pl 3).2.2.2.1 - 1) ^ t * 2 ^ 128 + 8 * (t + 1) * 0 * (2 ^ h) ^ t ≤
      7 * 2 ^ gq * (2 ^ h) ^ t) :
    FinOK chalE2 εW (finEOf pl κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht) ((lvOf pl 3).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOf (F := E2) card_E2 hpl h4
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOf pl 3 s).A) ((lvOf pl 3).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl 3).2.2.2.1 := h6
  have heF := eFin_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) gq (lvOf pl 3).2.2.2.1 hq
  exact {
    hg := by show 10 ≤ 64; norm_num
    hgq := hgq
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false 3 h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_E (le_of_lt hκ) (by norm_num) (eSum_le_εI.trans_lt εW_lt_one)
      eSum_le_εI w hw σ rs s
    heF := by dsimp only [finEOf]; rw [hA]; exact heF.trans_lt εW_lt_one
    heFT := by dsimp only [finEOf]; rw [hA]; exact heF }

noncomputable abbrev midE (gOd i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLv E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' :=
  midEOf gOd ladderParams i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht

noncomputable abbrev finE (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ :=
  finEOf ladderParams κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht

structure MidRow where
  i : ℕ
  ko : ℕ
  ℓ : ℕ
  h : ℕ
  κ' : ℕ
  ℓ' : ℕ
  h' : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ
  gQ : ℕ
  A' : ℕ
  gO : ℕ
deriving DecidableEq, Repr

structure FinRow where
  κ : ℕ
  ℓ : ℕ
  h : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ
  gq : ℕ
deriving DecidableEq, Repr

def koOf (sh : Shape) (i : ℕ) : ℕ := sh.nu (i + 1) - 1

def midRow (sh : Shape) (pl : PLv) (i : ℕ) : MidRow where
  i := i
  ko := koOf sh i
  ℓ := (sh.lvl i).fold
  h := (sh.lvl i).ht

  κ' := koOf sh (i + 1) + 1
  ℓ' := (sh.lvl (i + 1)).fold
  h' := (sh.lvl (i + 1)).ht
  kq := (sh.lev i).draws - 1
  t := (sh.lvl i).nOpen
  c := (sh.lev i).per
  gQ := (sh.lvl i).gQuery
  A' := (lvOf pl (i + 1)).2.2.2.1 - (sh.lvl (i + 1)).fold
  gO := (sh.lvl (i + 1)).gOod

def finRow (sh : Shape) (i : ℕ) : FinRow where
  κ := koOf sh i + 1
  ℓ := (sh.lvl i).fold
  h := (sh.lvl i).ht
  kq := (sh.lev i).draws - 1
  t := (sh.lvl i).nOpen
  c := (sh.lev i).per
  gq := (sh.lvl i).gQuery

structure MidRow.Ok (pl : PLv) (r : MidRow) : Prop where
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
  hadm : Lvm6.Params.admits ((jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ')).choose 2 * (r.ko + 1)) r.gO = true
  hq : 8 * ((lvOf pl r.i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 +
    8 * (r.t + 1) * jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ') * (2 ^ r.h) ^ r.t ≤
      7 * 2 ^ r.gQ * (2 ^ r.h) ^ r.t
  hgO : r.gO ≤ 64

instance (pl : PLv) (r : MidRow) : Decidable (r.Ok pl) :=
  decidable_of_iff (0 + r.ℓ' + r.κ' = r.ko + 1 ∧ r.ko + 1 < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧
      r.h' ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧ r.t ≤ (r.kq + 1) * r.c ∧ r.i < pl.length ∧ r.gQ ≤ 64 ∧
      roundN (lvOf pl r.i).1 (lvOf pl r.i).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl r.i).1 (lvOf pl r.i).2.2.1 = 2 ^ (r.ko + 1) - 1 + r.ℓ ∧
      (lvOf pl r.i).2.2.1 = r.ℓ ∧ 2 ^ r.h' * (2 ^ r.κ' - 1 + r.ℓ') < r.A' * r.A' ∧
      Lvm6.Params.admits ((jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ')).choose 2 * (r.ko + 1)) r.gO = true ∧
      8 * ((lvOf pl r.i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 +
        8 * (r.t + 1) * jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ') * (2 ^ r.h) ^ r.t ≤
          7 * 2 ^ r.gQ * (2 ^ r.h) ^ r.t ∧ r.gO ≤ 64)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, x⟩⟩

structure FinRow.Ok (pl : PLv) (r : FinRow) : Prop where
  hκ : r.κ < 64
  hℓ : 1 ≤ r.ℓ
  hℓ' : r.ℓ ≤ 64
  hh : r.h ≤ 64
  hc : 0 < r.c
  hch : r.c * r.h ≤ 128
  ht : r.t ≤ (r.kq + 1) * r.c
  h4 : 3 < pl.length
  hgq : r.gq ≤ 64
  hN : roundN (lvOf pl 3).1 (lvOf pl 3).2.1 = 2 ^ r.h
  hD : roundD (lvOf pl 3).1 (lvOf pl 3).2.2.1 = 2 ^ r.κ - 1 + r.ℓ
  hk : (lvOf pl 3).2.2.1 = r.ℓ
  hq : 8 * ((lvOf pl 3).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 8 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
    7 * 2 ^ r.gq * (2 ^ r.h) ^ r.t

instance (pl : PLv) (r : FinRow) : Decidable (r.Ok pl) :=
  decidable_of_iff (r.κ < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧
      r.t ≤ (r.kq + 1) * r.c ∧ 3 < pl.length ∧ r.gq ≤ 64 ∧
      roundN (lvOf pl 3).1 (lvOf pl 3).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl 3).1 (lvOf pl 3).2.2.1 = 2 ^ r.κ - 1 + r.ℓ ∧ (lvOf pl 3).2.2.1 = r.ℓ ∧
      8 * ((lvOf pl 3).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 8 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
        7 * 2 ^ r.gq * (2 ^ r.h) ^ r.t)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩⟩

structure RowsOK (sh : Shape) (pl : PLv) : Prop where
  hlen : sh.levels.length = 4
  hgr : ∀ l ∈ sh.levels, l.gFold = 10
  h0 : (midRow sh pl 0).Ok pl
  h1 : (midRow sh pl 1).Ok pl
  h2 : (midRow sh pl 2).Ok pl
  hf : (finRow sh 3).Ok pl

noncomputable def midAt (sh : Shape) (pl : PLv) (i : ℕ) (hr : (midRow sh pl i).Ok pl) :
    MidLv E2 WtE (2 ^ (midRow sh pl i).h) (midRow sh pl i).ℓ (2 ^ (midRow sh pl i).h')
      (midRow sh pl i).ℓ' :=
  midEOf (midRow sh pl i).gO pl (midRow sh pl i).i (midRow sh pl i).ko (midRow sh pl i).ℓ (midRow sh pl i).h
    (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h' (midRow sh pl i).kq (midRow sh pl i).t
    (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A' (i == 0) hr.hκ hr.hko hr.hℓ hr.hℓ'
    hr.hh hr.hh' hr.hc hr.hch hr.ht

noncomputable def finAt (sh : Shape) (pl : PLv) (hr : (finRow sh 3).Ok pl) :
    FinLv E2 WtE (2 ^ (finRow sh 3).h) (finRow sh 3).ℓ :=
  finEOf pl (finRow sh 3).κ (finRow sh 3).ℓ (finRow sh 3).h (finRow sh 3).kq (finRow sh 3).t
    (finRow sh 3).c (finRow sh 3).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht

noncomputable def ladAt (sh : Shape) (pl : PLv) (hr : RowsOK sh pl) :
    Lad E2 WtE (2 ^ (sh.lvl 0).ht) (sh.lvl 0).fold :=
  .mid (midAt sh pl 0 hr.h0) (.mid (midAt sh pl 1 hr.h1) (.mid (midAt sh pl 2 hr.h2)
    (.fin (finAt sh pl hr.hf))))

theorem midOK_At {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (i : ℕ)
    (hr : (midRow sh pl i).Ok pl) :
    MidOK chalE2 εW (midAt sh pl i hr) ((lvOf pl i).2.2.2.1 - (midRow sh pl i).ℓ) (i + 1)
      (domE (midRow sh pl i).h' hr.hh') (2 ^ (midRow sh pl i).κ' - 1 + (midRow sh pl i).ℓ')
      (wokE (midRow sh pl i).κ' (midRow sh pl i).ℓ') :=
  midOK_EOf hr.hgO hpl (midRow sh pl i).i (midRow sh pl i).ko (midRow sh pl i).ℓ (midRow sh pl i).h
    (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h' (midRow sh pl i).kq (midRow sh pl i).t
    (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A' (i == 0) hr.hκ hr.hko hr.hℓ hr.hℓ'
    hr.hh hr.hh' hr.hc hr.hch hr.ht hr.hi hr.hgQ hr.hN hr.hD hr.hk hr.hgap hr.hadm hr.hq

theorem finOK_At {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : (finRow sh 3).Ok pl) :
    FinOK chalE2 εW (finAt sh pl hr) ((lvOf pl 3).2.2.2.1 - (finRow sh 3).ℓ) :=
  finOK_EOf hpl (finRow sh 3).κ (finRow sh 3).ℓ (finRow sh 3).h (finRow sh 3).kq (finRow sh 3).t
    (finRow sh 3).c (finRow sh 3).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht hr.h4 hr.hgq hr.hN hr.hD
    hr.hk hr.hq

theorem ladAt_ok {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : RowsOK sh pl) :
    LadOK chalE2 εW (ladAt sh pl hr) ((lvOf pl 0).2.2.2.1 - (sh.lvl 0).fold) :=
  ⟨midOK_At hpl 0 hr.h0, midOK_At hpl 1 hr.h1, midOK_At hpl 2 hr.h2, 
    finOK_At hpl hr.hf⟩

end Four19
noncomputable abbrev midE := Four19.midE
noncomputable abbrev finE := Four19.finE
theorem rowsOK_P17 : Four19.RowsOK P17T24 ladderParams :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

noncomputable def finD : FinLv E2 WtE (2 ^ 13) 4 := Four19.finAt P17T24 ladderParams rowsOK_P17.hf
noncomputable def mid2 : MidLv E2 WtE (2 ^ 15) 4 (2 ^ 13) 4 := Four19.midAt P17T24 ladderParams 2 rowsOK_P17.h2
noncomputable def mid1 : MidLv E2 WtE (2 ^ 16) 4 (2 ^ 15) 4 := Four19.midAt P17T24 ladderParams 1 rowsOK_P17.h1
noncomputable def mid0 : MidLv E2 WtE (2 ^ 19) 7 (2 ^ 16) 4 := Four19.midAt P17T24 ladderParams 0 rowsOK_P17.h0
noncomputable def ladD : Lad E2 WtE (2 ^ 19) 7 :=
  .mid mid0 (.mid mid1 (.mid mid2 (.fin finD)))

theorem ladD_eq_ladAt : ladD = Four19.ladAt P17T24 ladderParams rowsOK_P17 := rfl

theorem ladD_ok : LadOK chalE2 εW ladD (264845 - 7) :=
  Four19.ladAt_ok roundsCheckH rowsOK_P17

theorem ladD_i : ladD.i = 0 := rfl

theorem ladD_dom : ladD.dom = domE 19 (by norm_num) := rfl

theorem ladD_d : ladD.d = 2 ^ 17 - 1 + 7 := rfl

theorem ladD_word : ladD.word = wordE true 0 (0 + 7) 19 := rfl

theorem mid0_eq : mid0 = midE 14 0 16 7 19 13 4 16 18 114 6 16 (23935 - 4) true (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

theorem mid1_eq : mid1 = midE 14 1 12 4 16 9 4 15 9 78 8 15 (4513 - 4) false (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

theorem mid2_eq : mid2 = midE 14 2 8 4 15 5 4 13 4 40 8 14 (624 - 4) false (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

theorem finD_eq : finD = finE 5 4 13 3 31 9 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) := rfl

def padD (y : List E2) : List E2 := List.ofFn fun i : Fin 24 ↦ y.getD i 0

noncomputable def w₀ (cl : (List E2 → E2) × E2) : WtE.Wt (0 + 7) :=
  (17, fun y ↦ cl.1 ((padD y).drop 7 ++ (padD y).take 7))

noncomputable def whirP (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladP chalE2 ladD (w₀ cl) cl.2

noncomputable def whirSpecD (cl : (List E2 → E2) × E2)
    (hma : MA 24 (w₀ cl).2) :
    Spec (whirP cl) (fun h ↦ (commits h).length = 1 ∧
      TViol (domE 19 (by norm_num)) (wordE true 0 (0 + 7) 19 (commits h)) (WtE.den (w₀ cl)) cl.2
        (264845 - 7) (2 ^ 17 - 1 + 7) (fun _ ↦ True)) (fun b _ ↦ b = false) εW 0 0 :=
  ladSpec ladD (264845 - 7) ladD_ok (w₀ cl) cl.2 ⟨rfl, hma⟩

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.roundsCheckH
#print axioms Lvm6.Whir.H19.listCaps
#print axioms Lvm6.Whir.H19.rowsOK_P17
#print axioms Lvm6.Whir.H19.ladD_ok
#print axioms Lvm6.Whir.H19.whirSpecD
