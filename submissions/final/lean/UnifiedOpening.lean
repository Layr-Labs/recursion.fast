import UnifiedCandidates

set_option autoImplicit false
namespace Packed674.Unified
open Lvm6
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

open Lvm6.Inner4Ary.Whir4Ext (ε4 ε4_lt_one mid4KStd finLeaf4Std
  vals4KStd fv4KStd hglue_E2Std_2L den_wGlueE2Std_2L lad4PStd lad4SpecStd)

/-- Use the ordinary Cantor domain throughout the shared opening. -/
noncomputable def initial : MidLvS E2 WtE (2 ^ 22) 8 (2 ^ 20) 5 :=
  mid4KStd lane (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    params.levels 13 8 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Domain-transfer lemmas specialized from Lvm6Inner4Whir4Ext.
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

private theorem initial_ok_120 :
    MidOKS ε4 initial (265000 - 8) 1 (domE 20 (by norm_num)) (2 ^ 9 - 1 + 5) (wokE 9 5) :=
  midOKS_transfer ladder_ok.1 rfl rfl rfl rfl rfl rfl rfl
    (Eq.refl 16391) (Eq.refl 516) (Eq.refl 14) (Eq.refl 27) rfl rfl rfl
    (fun cs c hl => word4K_append lane 0 (0 + 8) 22 cs c hl)
    (fun rs h₀ _ ps rows hans hi => hread_vals4KStd lane 0 22 8 14 (by norm_num) rs h₀ ps rows hans hi)
    (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
    (fun w hw rs o => hglue_E2Std_2L (by norm_num) w hw rs o)
    (fun w hw rs o =>
      den_wGlueE2Std_2L 13 8 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 8 rs w) (by rw [wFolds_fst]; exact hw.1) o)

private theorem finLeaf4Std_ok_120 :
    FinOKS ε4 finLeaf4Std (24137 - 5) :=
  have heSum : eSum E2 2 ≤ ε4 := eSum2_le_profile (p := profile4_120) (by decide)
  have heSumLt : eSum E2 2 < 1 := heSum.trans_lt ε4_lt_one
  finOKS_transfer ladLeaf4_t8_ok_120.2 rfl rfl rfl rfl (Eq.refl 516) (Eq.refl 20)
    (fun h₀ _ rs ps rows hans => hread_fv4KStd lane4E2 1 20 5 (by norm_num) rs h₀ ps rows hans)
    (fun w σ hw rs s => hchk_E (by norm_num) (by decide) heSumLt heSum w hw σ rs s)

noncomputable def opening (cl : StackClaim6) : VerifierProgram Bool :=
  lad4PStd initial finLeaf4Std (w₀4 cl) cl.2

noncomputable def opening_spec (cl : StackClaim6) (hcl : cl.Multiaffine 22) :
    Spec (opening cl)
      (fun h => (commits h).length = 1 ∧ Doomed (ball4) (fun q => cl.Holds 22 q) h)
      (fun b _ => b = false) ε4 0 0 := by
  have hw : initial.WOK (w₀4 cl) := ⟨rfl, MA_w₀4 cl hcl⟩
  have hTO : initial.TO = 2 ^ 64 := rfl
  refine (lad4SpecStd initial finLeaf4Std (265000 - 8) initial_ok_120 finLeaf4Std_ok_120 hTO
    (w₀4 cl) hw cl.2).mono (fun h ⟨hl, hd⟩ => ⟨hl, ?_⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro U hU hag _ hden
  have hmem : dec4 U ∈ ball4 h :=
    ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, rfl⟩
  exact hd (dec4 U) hmem (hhold4 cl (commits h) U hU hag hden)

end Packed674.Unified
