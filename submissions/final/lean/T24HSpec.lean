/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the typed phase's
  specification at T24 and the composed shape-B specification `specB` of the T24 program (a substitution twin of
  PR #78's `Lvm6PhBTyWire` (hot part), `Lvm6PhBTySpec`, `Lvm6PhBClaims` (`zwE_view`, `regB_eq`), `Lvm6PhBSpecTy`
  and `Lvm6VBChain`).

  What changes at T24: the lookup (`Lvm6.PhBTab.T24H`), the copies' views (`viewB24`, `pW24`, the T24 `C_rec` offset
  `recOffT24` in `toPairB24`), the region claims (`claimsOnStackB24`), the sponge body (`spongeBodyB24`, `SGoodB24`)
  and the programs (`typedProgB24`, `restB24`, `progB24`: R11's frozen definitions, bridged to the twins by
  `Lvm6.PhBTab.T24H.*24_eq`). Everything else is PR #78's.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HProg

set_option autoImplicit false

namespace Lvm6.PhB.T24H

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa gT wGE virtE regSumT zwE mleYE PhiQE phiVarsE matMleE
  mleZ_zOfE L6 WiringRelE wBatchE wBatchE_eq wGE_eq kE inOE colE colE_sum mleXE
  sum_slot_collapseE sum_k_collapseE sum_pos_collapseE sum_sel_filterE polyLEF_listSumE polyLEF_mleYE gamma_escapeE
  entsE entsE_fit selBitsE regSumW boolPt_eq_bitsF colOf regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64
  colOf_getD)
open Lvm6.Q2 (entsQ2 facQ2 copyB)
open Lvm6.PhBTab (RmB hotAcc mirrorDef rChunk selHi hotM hotW hotD hotChunk gHotL gHotA gHotR hotLinkB hotRowsB
  readPub hotRowsSpecB rmB_step getD_ofFn exists_ne_zero_one)
open Lvm6.PhBTab.T24H (PtrB LookupRelB mGamma hotDen hotAccessB readClaimB seedClaimB seedVal ptrB_of_cells
  hotLinkSpecB hotAccessSpecB readClaim_rowSum holds_seedClaimB mGamma_eq hotTerm readSumDef rowGamma hot_nil
  polyLEF_hotTerm)
open Lvm.M3 (Tab)
open Lvm6.NodeB (viewB24)
open Finset
open scoped ENNReal

/-- **The T24 node's typed pair of a stack**: `C_main` the stack's `2^24` words, `C_rec` its `2^18` words at the T24
`C_rec` offset (`recOffT24 = 14·2^18`, R11's `pW24`; PR #78's `Ty.toPair` at offset `Ty.recOff`). -/
def toPairB24 (q : Lvm6.Stack) : Column 24 × Column 18 :=
  (colOf 24 q, colOf 18 fun n ↦ q (V.T24B.recOffT24 + n))

/-! ## The wiring with the lookup's hot term (PR #78 `Lvm6PhBTyWire`) -/

/-- **The wiring's summand with the hot term**: `wireGES + hotTerm` at a point of the 22 wiring coordinates. -/
def wireGH (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (s : Lvm6.Stack) (τ : List E2) (γh γ2 γ ρ : E2)
    (rx : List E2) (y : List E2) : E2 :=
  wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 zz)) γ rx y + hotTerm s τ γh γ2 ρ y

theorem polyLEF_wireGH (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (s : Lvm6.Stack) (τ : List E2)
    (γh γ2 γ ρ : E2) (rx pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGH Q lay zz s τ γh γ2 γ ρ rx (pre ++ x :: post) :=
  (polyLEF_wireGES _ _ _ γ rx pre post).add (polyLEF_hotTerm s τ γh γ2 ρ pre post)

/-- **The start with the hot term**: the summand's cube sum is the batch of the zerocheck's three values plus
`ρ·Σ_j acc_q(τ, j)·M_γ(j)`. -/
theorem wire_nil_H (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK) (s : Lvm6.Stack) (τ : List E2)
    (γh γ2 γ ρ : E2) {rx : List E2} (hrx : rx.length = xVars2) :
    tCubeSumF (yVars + 1) (wireGH Q lay zz s τ γh γ2 γ ρ rx) [] = wBatchE γ (vals3Q2 Q lay zz rx) +
      ρ * ∑ j ∈ range (2 ^ Lvm6.PhBTab.hotW), hotAcc s τ (bitsF j Lvm6.PhBTab.hotW) *
        mGamma s γh γ2 (bitsF j Lvm6.PhBTab.hotW) := by
  have h1 := wire_nil_ES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 zz)) γ (yVars + 1) (entsQ2_fit Q lay hlay) hrx
  rw [vals3ES_Q2 Q lay hlay zz rx hrx] at h1
  rw [← h1, ← hot_nil s τ γh γ2 ρ, tCubeSumF_nil, tCubeSumF_nil, tCubeSumF_nil, ← sum_add_distrib]
  rfl

section PhaseH

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → ℕ → FK) (st : β → Lvm6.Stack) (R : β → Prop)


/-- **The end claim of the wiring with the hot term** for a candidate: the end value `e` is the summand
`wireGES + hotTerm` at `(r_x, r_y)`, for the lookup's link draws `(τ, γ_h, γ₂)` and the wiring's `(γ, ρ)`. -/
def WireEndQ2H (τ : List E2) (γh γ2 γ ρ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGH Q lay (zq q) (st q) τ γh γ2 γ ρ rx ry

/-- **The wiring sumcheck over `Q2` with the hot term**: from doom of "the three values are true at `r_x`, the
lookup's frame holds at `[]` and its read-sum deficit is `0`" (with `S` the candidate's read sum under `R`) to doom
of "the end value is the summand at `(r_x, r_y)` and the frame holds at `r_y`"; lead `0`; groups `(γ, ρ)`
(`errG gGamma 2`) and the rounds (`errG gWire 2`, the frame's escape `rmB_step` at degree `2`). -/
noncomputable def wireSumSpecQ2H (Ti : TInst6) (hst : Stable C) (hfin : ∀ h, (C h).Finite) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hlay : lay.Ok Q) (τ : List E2) (γh γ2 S : E2)
    (hS : ∀ q, R q → S = ∑ u ∈ range (2 ^ Lvm6.PhBTab.hotM), eqAtF τ u * rowGamma Ti (st q) γh γ2 u)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hε : εmax < 1)
    (hT : T ≤ εmax) (rx v : List E2) :
    Spec (wireSumQ2H v S)
      (fun h ↦ rx.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q lay (zq q) rx ∧
        RmB (st q) τ [] ∧ readSumDef Ti (st q) τ γh γ2 = 0 ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧
        Doomed C (fun q ↦ WireEndQ2H Q lay zq st τ γh γ2 w.1.1 w.1.2 rx w.2.1.1 w.2.1.2 q ∧
          RmB (st q) τ w.2.1.1 ∧ R q) h)
      εmax 0 T := by
  exact if hz : rx.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2H
    refine ((Lvm6.Mb.e2SampleNSpecPoly (n := 1) (d := 2) (T := 0) hst hfin hcard (by norm_num) _
      (fun gr q ↦ wBatchE (gr.getD 0 0) v + gr.getD 1 0 * S =
        tCubeSumF (yVars + 1) (wireGH Q lay (zq q) (st q) τ γh γ2 (gr.getD 0 0) (gr.getD 1 0) rx) [] ∧
          RmB (st q) τ [] ∧ R q) (fun q hq ↦ ?_) hγ hε).mono (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl).bind' fun gr ↦ ?_
    · by_cases hR : RmB (st q) τ [] ∧ R q
      · have hv3 : v = [v.getD 0 0, v.getD 1 0, v.getD 2 0] := by
          match v, hz.2 with
          | [_, _, _], _ => rfl
        obtain ⟨P, hP, hd, hev⟩ := wire_gamma_poly (v.getD 0 0 + (vals3Q2 Q lay (zq q) rx).getD 0 0)
          (v.getD 1 0 + (vals3Q2 Q lay (zq q) rx).getD 1 0) (v.getD 2 0 + (vals3Q2 Q lay (zq q) rx).getD 2 0)
          (readSumDef Ti (st q) τ γh γ2) fun ⟨h0, h1, h2, hc⟩ ↦ hq ⟨by
            rw [hv3, CharTwo.add_eq_zero.mp h0, CharTwo.add_eq_zero.mp h1, CharTwo.add_eq_zero.mp h2]; rfl,
            hR.1, hc, hR.2⟩
        refine ⟨P, hP, hd, fun y hy ↦ ?_⟩
        have e0 : (List.ofFn y).getD 0 0 = y 0 := getD_ofFn y 0
        have e1 : (List.ofFn y).getD 1 0 = y 1 := getD_ofFn y 1
        have hy1 := hy.1
        rw [e0, e1, wire_nil_H Q lay hlay _ _ _ _ _ _ _ hz.1, hS q hR.2] at hy1
        rw [hev, readSumDef]
        have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
        simp only [wBatchE] at hy1
        linear_combination hy1 + ((vals3Q2 Q lay (zq q) rx).getD 0 0 + y 0 * (vals3Q2 Q lay (zq q) rx).getD 1 0 +
          y 0 ^ 2 * (vals3Q2 Q lay (zq q) rx).getD 2 0 + y 1 * ∑ j ∈ range (2 ^ Lvm6.PhBTab.hotW),
            hotAcc (st q) τ (bitsF j Lvm6.PhBTab.hotW) * mGamma (st q) γh γ2 (bitsF j Lvm6.PhBTab.hotW)) * h2
      · exact ⟨1, one_ne_zero, by simp, fun y hy ↦ absurd hy.2 hR⟩
    refine ((sumcheckGSpecML (T := 0) hst hcard (fun q acc ↦ RmB (st q) τ acc ∧ R q) (fun q acc hacc hn ↦ ?_)
      (Fm := fun q acc ↦ tCubeSumF (yVars + 1) (wireGH Q lay (zq q) (st q) τ γh γ2 (gr.getD 0 0) (gr.getD 1 0) rx)
        acc)
      (tCubeSumF_plainFamily (yVars + 1) 2 _ fun q pre post ↦ polyLEF_wireGH Q lay _ _ τ γh γ2 _ _ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw (yVars + 1) [] _ (by simp)).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rf ↦ ?_
    · by_cases hR : R q
      · obtain ⟨P, hP, hd, hz⟩ := rmB_step (st q) τ acc hacc fun h ↦ hn ⟨h, hR⟩
        exact ⟨P, hP, hd, fun x hx ↦ hz x hx.1⟩
      · exact ⟨1, one_ne_zero, by simp, fun x hx ↦ absurd hx.2 hR⟩
    let E : β → Prop := fun q ↦ rf.2 = tCubeSumF (yVars + 1)
      (wireGH Q lay (zq q) (st q) τ γh γ2 (gr.getD 0 0) (gr.getD 1 0) rx) ([] ++ rf.1) ∧
        RmB (st q) τ ([] ++ rf.1) ∧ R q
    by_cases hry : rf.1.length = yVars + 1
    · refine ((e2ReadsSpec hst E zero_le 3).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vs ↦ ?_
      by_cases hvs : vs.length = 4
      · refine ((e2ReadsSpec hst E zero_le 3).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦ ?_
        by_cases hrv : rv.length = 4
        · refine ((e2ReadsSpec hst E hT 0).mono
            (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun m ↦ ?_
          refine (Spec.ret (Post := fun (w : WireOutH) h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧
            w.2.2.2.1.length = 4 ∧ Doomed C (fun q ↦ WireEndQ2H Q lay zq st τ γh γ2 w.1.1 w.1.2 rx w.2.1.1 w.2.1.2 q ∧
              RmB (st q) τ w.2.1.1 ∧ R q) h) _).mono ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          intro h hp
          refine ⟨hry, hvs, hrv, Doomed.mono hp.2 fun q ⟨hE, hF, hR⟩ ↦ ⟨?_, hF, hR⟩⟩
          rw [List.nil_append, tCubeSumF_full _ _ hry]
          exact hE
        · exact Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
      · exact Spec.dead.mono (fun _ hp ↦ hvs hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
    · exact Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end PhaseH

/-! ## The typed relation and spec (PR #78 `Lvm6PhBTySpec`) -/

section TySpec

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)


/-- Copy `t`'s P17 pair (through `viewB24 t`). -/
def pOfB (t : ℕ) (q : Column 23 × Column 18) : Column 24 × Column 18 := toPairB24 (NodeB.viewB24 t (sOfB q))

/-- **Copy `t`'s typed words** on a candidate. -/
def zzB (pB : List E2) (q : Column 23 × Column 18) (t : ℕ) : ℕ → FK :=
  Ti.zOf L6 (pwOfB Ti pwA pwB pB t) (pOfB t q).1 (pOfB t q).2

/-- **Shape B's typed relation** on a candidate: both copies' wiring relations and the pointer relation `PtrB Ti`
(copy `t`'s read rows read copy `t`'s seeded cells). `tabs` and `hτL` are kept as parameters and not read. -/
def TGoodB (_tabs : List Tab) (_hτL : ∀ t ∈ _tabs, t.τ ≤ LB.μ) (pB : List E2) (q : Column 23 × Column 18) : Prop :=
  (∀ t < 2, WiringRelE Ti.Q Ti.lay (zzB Ti pwA pwB pB q t)) ∧ PtrB Ti q

variable (tabs : List Tab) (hτL : ∀ t ∈ tabs, t.τ ≤ LB.μ) (acc : List E2 × E2) (pB : List E2)


/-- The region sum of source `s`, split by the copy bit. -/
def regB (s : YSrc) (ry : List E2) (ty : E2) (q : Column 23 × Column 18) : E2 :=
  cB ty 0 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 0)) ry +
    cB ty 1 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 1)) ry

/-- The four region values are true (split by `t_y`). -/
def RegsB (ry : List E2) (ty : E2) (rv : List E2) (q : Column 23 × Column 18) : Prop :=
  rv.getD 0 0 = regB Ti pwA pwB pB .com ry ty q ∧ rv.getD 1 0 = regB Ti pwA pwB pB .sflat ry ty q ∧
    rv.getD 2 0 = regB Ti pwA pwB pB .sigma ry ty q ∧ rv.getD 3 0 = regB Ti pwA pwB pB .ks ry ty q

/-- **What the typed phase's output means** on a candidate: all four region values (`S_flat`, `com`, `σ′`, `KS`)
are true (split by `t_y`), the lookup's stack claims and the pointer slice claim hold on the B stack. -/
def OutTrueB (out : OutB) (q : Column 23 × Column 18) : Prop :=
  out.rv.getD 1 0 = regB Ti pwA pwB pB .sflat (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 0 0 = regB Ti pwA pwB pB .com (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 2 0 = regB Ti pwA pwB pB .sigma (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 3 0 = regB Ti pwA pwB pB .ks (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    (∀ c ∈ out.cl, Lvm6.StackClaim6.Holds 23 c (sOfB q)) ∧ out.ptr.Holds 23 (sOfB q)

/-- Copy `t`'s word at a region word of source `s ∈ {com, ks, sflat, σ′}` is the view's at `V.T24B.pW24 s`. -/
theorem zwE_view (pB : List E2) (q : Column 23 × Column 18) (t : ℕ) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) {y : ℕ} (hy : Ti.src? y = some s) :
    Ty.zwE (zzB Ti pwA pwB pB q t) y = algebraMap K E2 (viewB24 t (sOfB q) (V.T24B.pW24 Ti s y)) := by
  unfold zzB pOfB toPairB24 Ty.zwE TInst6.zOf
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [hy, V.T24B.pW24]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp [colOf]
    · rw [V.T24B.viewB24_ge t _ (by simpa using h)]
  · simp only [hy, V.T24B.pW24]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp [colOf]
    · rw [V.T24B.viewB24_ge t _ (by simpa using h)]
  · simp only [hy, V.T24B.pW24]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : Ti.sflatW y < 2 ^ 18
    · have h' : Ti.sflatW y < 2 ^ L6.nuRec := h
      rw [dif_pos h', if_pos h]
      simp [colOf]
    · have h' : ¬ Ti.sflatW y < 2 ^ L6.nuRec := h
      rw [dif_neg h', if_neg h, V.T24B.viewB24_zero]
      rfl
  · simp only [hy, V.T24B.pW24]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : Ti.sigmaW y < 2 ^ 18
    · have h' : Ti.sigmaW y < 2 ^ L6.nuRec := h
      rw [dif_pos h', if_pos h]
      simp [colOf]
    · have h' : ¬ Ti.sigmaW y < 2 ^ L6.nuRec := h
      rw [dif_neg h', if_neg h, V.T24B.viewB24_zero]
      rfl

/-- **The region values of `OutTrueB` are the claims' values.** -/
theorem regB_eq (hTi : Ti.Ok) (pB : List E2) (q : Column 23 × Column 18) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) (ry : List E2) (ty : E2) :
    regB Ti pwA pwB pB s ry ty q = ∑ t ∈ range 2, cB ty t * regSumT Ti (· == s)
      (fun y ↦ algebraMap K E2 (viewB24 t (sOfB q) (V.T24B.pW24 Ti s y))) ry := by
  have hc : ∀ t, regSumT Ti (· == s) (Ty.zwE (zzB Ti pwA pwB pB q t)) ry = regSumT Ti (· == s)
      (fun y ↦ algebraMap K E2 (viewB24 t (sOfB q) (V.T24B.pW24 Ti s y))) ry := fun t ↦ by
    unfold regSumT
    refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
    have hS' : reg.src = s := by simpa using hS
    rw [zwE_view Ti pwA pwB pB q t s hs (by rw [src?_mem Ti hTi hreg hi, hS'])]
  unfold regB
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc 0, hc 1]

/-- **`LookupRelB Ti ⇒ PtrB Ti`** on a candidate pair. -/
theorem ptrB_of_lookupB (q : Column 23 × Column 18) (h : LookupRelB Ti (sOfB q)) : PtrB Ti q :=
  ptrB_of_cells Ti (sOfB q) q (fun w _ ↦ comCellG_sOfB q w) h

/-- **The deferred check's value is the end claim's** when the matrix values and the region values are true. -/
theorem endValue_B (hTi : Ti.Ok) (γ : E2) (rx ry : List E2) (tx ty y : E2) (vs rv : List E2)
    (hry : ry.length = yVars) (hrv : rv.length = 4)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])))
    (q : Column 23 × Column 18) (hR : RegsB Ti pwA pwB pB ry ty rv q) (hy : y = PhiQE Ti.Q Ti.lay pB) :
    wireGES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 (zwE (z2 (zzB Ti pwA pwB pB q))) γ (rx ++ [tx]) (ry ++ [ty]) =
      wGE γ vs * (sumF rv + virtB Ti pwA pwB ry ty y) := by
  rw [wireCheckQ2 Ti.Q Ti.lay hTi.1 _ γ rx ry vs tx ty hry hV]
  congr 1
  have e0 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 0) hTi (pOfB 0 q).1 (pOfB 0 q).2 hry
  have e1 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 1) hTi (pOfB 1 q).1 (pOfB 1 q).2 hry
  have p0 : pwOfB Ti pwA pwB pB 0 = pwA := if_pos rfl
  have p1 : pwOfB Ti pwA pwB pB 1 = pwB (PhiQE Ti.Q Ti.lay pB) := if_neg one_ne_zero
  obtain ⟨h0, h1, h2, h3⟩ := hR
  simp only [zzB] at e0 e1 h0 h1 h2 h3 ⊢
  rw [e0, e1, sumF_four rv hrv, h0, h1, h2, h3]
  unfold regB virtB cB
  simp only [zzB]
  rw [hy]
  conv_lhs => rw [p0, p1]
  conv_rhs => rw [p0, p1]
  ring

/-- **The derived access gives the wiring's end claim**: with the matrix values, the region values and the seed
value true and `den ≠ 0`, if the access `(fin + wGE γ vs·(Σ rv + virt(Φ_Q p_B)))·den⁻¹` is the candidate's
`acc_q(τ, r_j)`, the end value is `wireGES + hotTerm` at `(r_x, r_y)` (characteristic two). -/
theorem wireEnd_of_access (hTi : Ti.Ok) (z1 l ry2 vs rv : List E2) (γ ρ fin m : E2)
    (hz : z1.length = xVars2) (hry : ry2.length = yVars + 1) (hrv : rv.length = 4)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o
      (z1.take xVars ++ [z1.getD xVars 0] ++ (ry2.take yVars ++ [ry2.getD yVars 0])))
    (q : Column 23 × Column 18) (hR : RegsB Ti pwA pwB pB (ry2.take yVars) (ry2.getD yVars 0) rv q)
    (hseed : seedVal (sOfB q) (ry2.take hotW) = m) (hden : hotDen l ρ m ry2 ≠ 0)
    (ha : (fin + wGE γ vs * (sumF rv + virtB Ti pwA pwB (ry2.take yVars) (ry2.getD yVars 0)
      (PhiQE Ti.Q Ti.lay pB))) * (hotDen l ρ m ry2)⁻¹ = hotAcc (sOfB q) (l.take hotM) (ry2.take hotW)) :
    WireEndQ2H Ti.Q Ti.lay (zzB Ti pwA pwB pB) sOfB (l.take hotM) (l.getD hotM 0) (l.getD (hotM + 1) 0) γ ρ z1 ry2
      fin q := by
  have hryl : (ry2.take yVars).length = yVars := by rw [List.length_take, hry]; omega
  have hE := endValue_B Ti pwA pwB pB hTi γ (z1.take xVars) (ry2.take yVars) (z1.getD xVars 0)
    (ry2.getD yVars 0) _ vs rv hryl hrv hV q hR rfl
  rw [← split_take_getD z1 xVars hz, ← split_take_getD ry2 yVars hry] at hE
  have hd : hotDen l ρ m ry2 = ρ * selHi ry2 * mGamma (sOfB q) (l.getD hotM 0) (l.getD (hotM + 1) 0)
      (ry2.take hotW) := by
    rw [mGamma_eq, hseed, hotDen]
  have e := (eq_mul_inv_iff_mul_eq₀ hden).mp ha.symm
  rw [hd] at e
  unfold WireEndQ2H wireGH
  rw [hE, Lvm6.PhBTab.T24H.hotTerm]
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  linear_combination -e - wGE γ vs * (sumF rv + virtB Ti pwA pwB (ry2.take yVars) (ry2.getD yVars 0)
    (PhiQE Ti.Q Ti.lay pB)) * h2

section Spec

variable {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 23 × Column 18 → Prop)


open Classical in
/-- **The typed phase of shape B on a fixed candidate set.** -/
noncomputable def typedSpecInB (S : Set (Column 23 × Column 18)) (hS : S.ncard ≤ L₀) (hfin : S.Finite)
    (hTi : Ti.Ok) (_hmaps : Ti.MapsFit L6) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hε : εmax < 1) (herr : TErrsBH L₀ εmax T) :
    Spec (R11F.typedProgB24 Ti pwA pwB tabs acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti pwA pwB tabs hτL pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 T := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hfin' : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).Finite := fun _ ↦ hfin
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  have hT : T ≤ εmax := le_add_self.trans herr.alpha
  unfold R11F.typedProgB24
  simp only [Lvm6.PhBTab.T24H.readPub24_eq, Lvm6.PhBTab.T24H.hotAccessB24_eq,
    Lvm6.PhBTab.T24H.readClaimB24_eq, Lvm6.PhBTab.T24H.seedClaimB24_eq]
  -- the zerocheck, on the strong relation `LookupRelB Ti`
  refine ((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB)
      (fun q ↦ LookupRelB Ti (sOfB q) ∧ R q ∧ AccOkA Ti acc) hst hcard herr.tau herr.zero zero_le).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨⟨fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hTi.1 _ hq.1 t ht,
      ptrB_of_lookupB Ti q hq.2.1⟩, hq.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  -- the link group
  refine ((hotLinkSpecB Ti (C := fun _ ↦ S) (T := 0) hst hfin' hcard sOfB
      (fun q ↦ z.2 = vals3Q2 Ti.Q Ti.lay (zzB Ti pwA pwB pB q) z.1 ∧ R q ∧ AccOkA Ti acc) herr.link hε
      zero_le).mono (fun _ hp ↦ Doomed.mono hp.2.2 fun q hq ↦ ⟨hq.2.1, hq.1, hq.2.2⟩) (fun _ _ hp ↦ hp) le_rfl
    le_rfl le_rfl).bind' fun lk ↦ ?_
  by_cases hl' : lk.1.length = hotM + 2
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hl' hp.1) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  have hτl : (lk.1.take hotM).length = hotM := by rw [List.length_take, hl']; omega
  -- the wiring with the hot term; the read claim joins the carried predicate
  refine ((wireSumSpecQ2H (Ti := Ti) (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB) sOfB
      (fun q ↦ Lvm6.StackClaim6.Holds 23 (readClaimB Ti (lk.1.take hotM) (lk.1.getD hotM 0) lk.2) (sOfB q) ∧ R q ∧
        AccOkA Ti acc) hst hfin' hcard hTi.1 (lk.1.take hotM) (lk.1.getD hotM 0) (lk.1.getD (hotM + 1) 0)
      (lk.2 + lk.1.getD (hotM + 1) 0 * readPub (lk.1.take hotM))
      (fun q hq ↦ readClaim_rowSum Ti (sOfB q) hτl _ _ _ hq.1) herr.gamma herr.wire hε zero_le z.1 z.2).mono
    (fun _ hp ↦ ⟨hz'.1, hz'.2, Doomed.mono hp.2 fun q hq ↦ ⟨⟨hq.2.1, hq.2.2.1⟩, hq.1, hq.2.2.2.2⟩⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  -- the names of the deferred step
  set ry := w.2.1.1.take yVars with hry_def
  set ty := w.2.1.1.getD yVars 0 with hty_def
  set rx := z.1.take xVars with hrx_def
  set tx := z.1.getD xVars 0 with htx_def
  have hryl : ry.length = yVars := by rw [hry_def, List.length_take, hw'.1]; omega
  have hrxl : rx.length = xVars := by rw [hrx_def, List.length_take, hz'.1]; exact Nat.min_eq_left (Nat.le_succ _)
  let wireV : E2 → E2 := fun y ↦ wGE w.1.1 w.2.2.1 * (sumF w.2.2.2.1 + virtB Ti pwA pwB ry ty y)
  let den : E2 := hotDen lk.1 w.1.2 w.2.2.2.2 w.2.1.1
  let accV : E2 → E2 := fun y ↦ (w.2.1.2 + wireV y) * den⁻¹
  let Seed : Column 23 × Column 18 → Prop := fun q ↦
    Lvm6.StackClaim6.Holds 23 (seedClaimB (w.2.1.1.take hotW) w.2.2.2.2) (sOfB q)
  let Read : Column 23 × Column 18 → Prop := fun q ↦
    Lvm6.StackClaim6.Holds 23 (readClaimB Ti (lk.1.take hotM) (lk.1.getD hotM 0) lk.2) (sOfB q)
  -- the fold, carrying `M y h := den ≠ 0 → doom of "the access at `y` is true"` from the wiring's doom
  let Rest : Column 23 × Column 18 → Prop := fun q ↦
    RegsB Ti pwA pwB pB ry ty w.2.2.2.1 q ∧ Seed q ∧ RmB (sOfB q) (lk.1.take hotM) w.2.1.1 ∧ Read q ∧ R q
  let P : E2 → List Ev → Prop := fun a h ↦
    Doomed (fun _ ↦ S) (fun q ↦ a = hotAcc (sOfB q) (lk.1.take hotM) (w.2.1.1.take hotW) ∧ Rest q) h
  let M : E2 → List Ev → Prop := fun y h ↦ den ≠ 0 → P (accV y) h
  have hM : ∀ y h₀ l, M y h₀ → M y (h₀ ++ l) := fun _ _ _ hm hc ↦ hm hc
  refine ((Fold3.accSpecB (Q := Ti.Q) (lay := Ti.lay) (F := facQ2 tx ty) (yA := acc.2) (a := acc.1) (pB := pB)
      (rxy := rx ++ ry) (vs := w.2.2.1) hacc hpB
      (by rw [List.length_append, hrxl, hryl]) hw'.2.1 M hM herr.kappa herr.t).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun yB ↦ ?_
  · by_cases hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) acc.2 acc.1 (rx ++ ry) w.2.2.1
    · exact .inr fun hden ↦ Doomed.mono hp.2.2.2 fun q hq ↦
        ⟨wireEnd_of_access Ti pwA pwB pB hTi z.1 lk.1 w.2.1.1 w.2.2.1 w.2.2.2.1 w.1.1 w.1.2 w.2.1.2 w.2.2.2.2
          hz'.1 hw'.1 hw'.2.2 (matMleES_of_goodB Ti hTi rx ry w.2.2.1 tx ty acc.2 acc.1 hrxl hryl hg) q hq.2.1
          ((holds_seedClaimB _ _ _).mp hq.2.2.1) hden hq.1,
        hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hg.1⟩
    · exact .inl hg
  -- the access
  refine ((hotAccessSpecB (T := 0) lk.1 w.1.2 w.2.1.2 (wireV yB) w.2.2.2.2 w.2.1.1 P).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun a ↦ ?_
  -- the row side
  let R4 : Column 23 × Column 18 → Prop := fun q ↦ RegsB Ti pwA pwB pB ry ty w.2.2.2.1 q ∧ Seed q ∧ Read q ∧ R q
  refine ((hotRowsSpecB (C := fun _ ↦ S) (T := T) hst hfin' hcard sOfB R4 hτl (w.2.1.1.take hotW) a herr.alpha
      herr.row hε hT).mono (fun _ hp ↦ Doomed.mono hp.2.2 fun q hq ↦ ⟨hq.1.1, hq.2.1, hq.2.2.1,
        rmB_of_mirror hw'.1 (fun i hi ↦ by rw [← rChunk_take _ hi]; exact hq.1.2 i hi), hq.2.2.2.1, hq.2.2.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun ptr ↦ ?_
  exact (Spec.ret (Post := fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h)
      (⟨w.2.1.1, w.2.2.2.1, [readClaimB Ti (lk.1.take hotM) (lk.1.getD hotM 0) lk.2,
        seedClaimB (w.2.1.1.take hotW) w.2.2.2.2], ptr⟩ : OutB)).mono
    (fun _ hp ↦ Doomed.mono hp fun q hq ↦ ⟨hq.1.2.2.2.2.2,
      ⟨hq.1.2.1, hq.1.1, hq.1.2.2.1, hq.1.2.2.2.1⟩,
      hq.1.2.2.2.2.1 _ (by simp), hq.1.2.2.2.2.1 _ (by simp), hq.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

/-- **The typed phase of shape B, generic in the candidate sets** (glued, as `typedSpecGE`). -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 23 × Column 18)) (G : List Ev → Prop)
    (hTi : Ti.Ok) (hmaps : Ti.MapsFit L6) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hf : ∀ h, (C h).Finite) (hc : ∀ h, (C h).ncard ≤ L₀)
    (hε : εmax < 1) (herr : TErrsBH L₀ εmax T) :
    Spec (R11F.typedProgB24 Ti pwA pwB tabs acc pB)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti pwA pwB tabs hτL pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 T :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 23 × Column 18) // S.Finite ∧ S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hf h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti pwA pwB tabs hτL acc pB R S.1 S.2.2 S.2.1 hTi hmaps hacc hpB hε herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Spec

end TySpec

/-! ## The typed phase at the stack level (PR #78 `Lvm6PhBSpecTy`) -/


/-- **The typed stack claims give `OutTrueB`** (converse of `claimsB_of_outTrue`). -/
theorem outTrue_of_claimsB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (hTi : Ti.Ok) (pB : List E2)
    (out : OutB) (q : Column 23 × Column 18)
    (h : ∀ c ∈ V.T24B.claimsOnStackB24 Ti out, Lvm6.StackClaim6.Holds 23 c (sOfB q)) (hp : out.ptr.Holds 23 (sOfB q)) :
    OutTrueB Ti pwA pwB pB out q := by
  simp only [V.T24B.claimsOnStackB24, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨hsf, hsig, hcom, hks, hcl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, hcl, hp⟩
  · rw [regB_eq Ti pwA pwB hTi pB q .sflat (by simp)]
    exact ((V.T24B.holds_regClaimB24 Ti .sflat out.ry2 _ _).mp hsf).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .com (by simp)]
    exact ((V.T24B.holds_regClaimB24 Ti .com out.ry2 _ _).mp hcom).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .sigma (by simp)]
    exact ((V.T24B.holds_regClaimB24 Ti .sigma out.ry2 _ _).mp hsig).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .ks (by simp)]
    exact ((V.T24B.holds_regClaimB24 Ti .ks out.ry2 _ _).mp hks).symm

/-- **The typed relation of shape B on a stack**: both copies' wiring relations and the pointer relation `PtrB Ti` on
its pair, and `acc_A` true. -/
def TStackB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2)
    (pB : List E2) (q : Lvm6.Stack) : Prop :=
  (∃ hτ : ∀ t ∈ tabs, t.τ ≤ LB.μ, TGoodB Ti pwA pwB tabs hτ pB (toPairBS q)) ∧ AccOkA Ti acc

section Spec

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2)
  (pB : List E2)


open Classical in
/-- The typed phase on one subsingleton candidate set of stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti tabs acc) (hpB : pB.length = phiVarsE) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (R11F.typedProgB24 Ti pwA pwB tabs acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 23 × Column 18) := toPairBS '' S
  let R' : Column 23 × Column 18 → Prop := fun p ↦ ∃ q ∈ S, toPairBS q = p ∧ R q
  have hfin : S'.Finite := (hS.image toPairBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toPairBS)
  refine (typedSpecInB Ti pwA pwB tabs hs.hτ acc pB R' S' hcard hfin hs.ok hs.maps hs.accLen hpB Lvm6.εI_lt_one
    errsB_at).mono (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD q hqS hq ↦ hD (toPairBS q) ⟨q, hqS, rfl⟩ ⟨hq.1, q, hqS, rfl, hq.2⟩) le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨⟨hs.hτ, by rw [hq'p]; exact hA.1⟩, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the stack level**: on candidate sets fixed and subsingleton along `G`,
on histories with a commitment, doom of `TStackB ∧ R` becomes doom of "every typed stack claim and the pointer slice
claim hold ∧ R". -/
noncomputable def typedDoomB (hs : StaticB Ti tabs acc) (hpB : pB.length = phiVarsE)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W) :
    Spec (R11F.typedProgB24 Ti pwA pwB tabs acc pB)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed C (fun q ↦ ((∀ c ∈ V.T24B.claimsOnStackB24 Ti out, Lvm6.StackClaim6.Holds 23 c q) ∧
        out.ptr.Holds 23 q) ∧ R q) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (R11F.typedProgB24 Ti pwA pwB tabs acc pB)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti pwA pwB tabs acc pB hs hpB R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Lvm6.Mb.specOfFalseG fun _ hp ↦ hS hp.1
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp q hq hA ↦ hp q hq ⟨outTrue_of_claimsB Ti pwA pwB hs.ok pB out (toPairBS q)
      (fun c hc ↦ (holds_sOfB_toPairBS c q).mpr (hA.1.1 c hc)) ((holds_slice_sOfB_toPairBS _ q).mpr hA.1.2), hA.2⟩)
    le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB.T24H

/-! ## The composed shape-B specification of the T24 program (PR #78 `Lvm6VBChain`) -/

namespace Lvm6.VB.T24H

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open Lvm6.Ty (phiVarsE)
open Lvm6.VB (IB jt_ofB P17B_M P17B_L₀)
open scoped ENNReal

/-- **The T24 sponge body's doom transfer** (PR #78's `spongeDoomB`). -/
theorem spongeDoomB24 : DoomSpec SPB.spongeBodyB24 NodeB.R11F.SGoodB24 (fun o q ↦ o.Holds 23 q) :=
  K.doomSpec_of fun C hst hcard stk R ↦ ⟨SPB.bodySpecB24 hst hcard stk R⟩

/-- The typed stack claims of an instance. -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 := fun o ↦ V.T24B.claimsOnStackB24 i.Ti o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ tyOf (iB x)

/-- **A stack good at `p_B`**: the two-half sponge relation and the typed relation of shape B. -/
def GoodPB (i : ProgB.InstB) (pB : List E2) (q : Stack) : Prop :=
  NodeB.R11F.SGoodB24 q ∧ PhB.T24H.TStackB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB q

/-- **What an accepting shape-B history gives**: pinned, and a candidate good at some `p_B`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Whir.IDBc.pinned h ∧ ∃ q ∈ Whir.IDBc.cands h, ∃ pB : List E2, pB.length = phiVarsE ∧ GoodPB i pB q

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.tabs i.acc) (pB : List E2) (hpB : pB.length = phiVarsE)


/-- The typed phase on the candidates, framed with `JT c₀`. -/
noncomputable def typedPhaseB (c0 : StackClaim6) (R : Stack → Prop) :
    Spec (PhB.R11F.typedProgB24 i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB)
      (fun h ↦ JT IB P17B c0 h ∧ Doomed Whir.IDBc.cands
        (fun q ↦ PhB.T24H.TStackB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB q ∧ R q) h)
      (fun out h ↦ Doomed Whir.IDBc.cands
        (fun q ↦ ((∀ c ∈ tyOf i out, c.Holds 23 q) ∧ out.ptr.Holds 23 q) ∧ R q) h ∧ JT IB P17B c0 h) εI 0 0 :=
  ((PhB.T24H.typedDoomB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB hs hpB Whir.IDBc.cands R (JT IB P17B c0)
      (fun h₀ l hj ↦ Whir.IDBc.cands_append h₀ l hj.1) (fun h hj ↦ Whir.IDBc.pinned_sub h hj.1)
      (fun _ hj ↦ jt_ofB hj)).frame
    (JT IB P17B c0) (fun h₀ l hr hj ↦ jt_append (I := IB) P17B
      (PhB.R11F.typedProgB24_nc i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (shape B's `doomChain`). -/
noncomputable def doomChainB (c0 : StackClaim6) (h0 : c0.Multiaffine 23) :
    Spec (ProgB.R11F.restB24 i (tyOf i) pB c0)
      (fun h ↦ JT IB P17B c0 h ∧ Doomed Whir.IDBc.cands (GoodPB i pB) h) (fun b _ ↦ b = false) εI 0 0 :=
  ((phaseSpec (I := IB) P17B spongeDoomB24 SPB.spongeBodyB24_noCommit c0
      (fun q ↦ PhB.T24H.TStackB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB q)).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine 23) Lvm6.spongeBodyB24_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.claims, c.Multiaffine 23 then
  (((typedPhaseB i hs pB hpB c0 (fun q ↦ s.Holds 23 q)).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 23)
    (PhB.R11F.typedProgB24_ma i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB 23).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.2, hq.1⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 23 then
  ((Spec.require (c := 2 + (c0 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Whir.IDBc.cands
        (fun q ↦ ((∀ c ∈ tyOf i o, c.Holds 23 q) ∧ o.ptr.Holds 23 q) ∧ s.Holds 23 q) h ∧
        JT IB P17B c0 h) ∧ 2 + (c0 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 2 + (c0 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀ then
      (((ringSpecBH P17B s.slices o.ptr (c0 :: (s.claims ++ tyOf i o)) (by omega)
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | hc' | hc'
            · exact h0
            · exact hsc c hc'
            · exact hty c hc')
          Whir.IDBc.ball (fun h ↦ Whir.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Whir.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Whir.IDBc.ball_card h hp.1).1, (Whir.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Whir.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Whir.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨⟨hsl, hpt⟩, hst⟩ := hq
            exact ⟨hst c0 (by simp), ⟨fun c hc' ↦ hst c (by simp [hc']), hpt⟩, hsl,
              fun c hc' ↦ hst c (by simp [hc'])⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 23 then
        (Whir.openSpecDB cl (Whir.MA_w₀B cl hcl)).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

theorem extB_append {i : ProgB.InstB} {h₀ : List Ev} (l : List Ev) (h : ExtB i h₀) : ExtB i (h₀ ++ l) :=
  ⟨Whir.IDBc.pinned_append h₀ l h.1, by rw [Whir.IDBc.cands_append h₀ l h.1]; exact h.2⟩

/-- `ExtB`, one commitment, claim 0 tied. -/
def ExtTB (i : ProgB.InstB) (c0 : StackClaim6) (h : List Ev) : Prop :=
  ExtB i h ∧ (commits h).length = 1 ∧ Whir.IDBc.Tied 23 c0 h

theorem extTB_append {i : ProgB.InstB} {c0 : StackClaim6} {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtTB i c0 h₀) : ExtTB i c0 (h₀ ++ l) :=
  ⟨extB_append l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1,
    OpeningIface.Tied.append l h.1.1 h.2.2⟩

/-- A phase that commits nothing keeps `ExtTB`. -/
noncomputable def extTBSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (i : ProgB.InstB)
    (c0 : StackClaim6) : Spec p (ExtTB i c0) (fun _ h ↦ ExtTB i c0 h) εI 0 0 :=
  ((specTriv p).frame (ExtTB i c0) fun h₀ l hr h ↦ extTB_append (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

section ChainG

variable (i : ProgB.InstB) (pB : List E2)


open Classical in
/-- **The good-candidate branch with the ring's and the opening's facts** (`extChainG`'s twin). -/
noncomputable def extChainB (c0 : StackClaim6) (h0 : c0.Multiaffine 23) :
    Spec (ProgB.R11F.restB24 i (tyOf i) pB c0) (ExtTB i c0) (fun b h ↦ b = true → ExtB i h ∧ RGB h) εI 0 0 :=
  ((extTBSpec SPB.spongeBodyB24 SPB.spongeBodyB24_noCommit i c0).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine 23) Lvm6.spongeBodyB24_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.claims, c.Multiaffine 23 then
  (((extTBSpec _ (PhB.R11F.typedProgB24_nc i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB) i c0).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 23)
    (PhB.R11F.typedProgB24_ma i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB 23).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 23 then
  ((Spec.require (c := 2 + (c0 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀)
      (Post := fun _ h ↦ ExtTB i c0 h ∧ 2 + (c0 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 2 + (c0 :: (s.claims ++ tyOf i o)).length ≤ P17B.J₀ then
      (((ringSpecBHU P17B s.slices o.ptr (c0 :: (s.claims ++ tyOf i o)) (by omega)
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | hc' | hc'
            · exact h0
            · exact hsc c hc'
            · exact hty c hc')
          Whir.IDBc.ball Whir.IDBc.pinned (fun h₀ l hp ↦ Whir.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Whir.IDBc.ball_card h hp).1, (Whir.IDBc.ball_card h hp).2⟩)).frame
        (ExtTB i c0) fun h₀ l hr hj ↦ extTB_append (ringPhaseB_noCommit P17B _ _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Whir.openGood_B cl).some.frame
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 23 ∧ ∀ q ∈ Whir.IDBc.ball h, cl.Holds 23 q → q ∈ Whir.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Whir.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Whir.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (by simp))⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After `p_B` and the commitment**: a good candidate already (`extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.tabs i.acc) (pB : List E2)
    (hpB : pB.length = phiVarsE) (c0 : StackClaim6) (h0 : c0.Multiaffine 23) :
    Spec (ProgB.R11F.restB24 i (tyOf i) pB c0)
      (fun h ↦ Whir.IDBc.pinned h ∧ (commits h).length = 1 ∧ Whir.IDBc.Tied 23 c0 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtTB i c0)
    (fun h ↦ JT IB P17B c0 h ∧ Doomed Whir.IDBc.cands (GoodPB i pB) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomChainB i hs pB hpB c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainB i pB c0 h0
  · by_cases he : ExtB i h
    · exact ⟨true, he, hp.2.1, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, pB, hpB, hg⟩⟩

open Classical in
/-- **The composed specification of the shape-B program** (SIB's core), any instance map with static facts. -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti (iB (hdrView P17B x)).tabs (iB (hdrView P17B x)).acc) :
    Spec (ProgB.R11F.progB24 iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) εI 0 0 :=
  ((Lvm6.Mb.e2ReadsSpecP (εmax := εI) (T := 0) (fun h ↦ commits h = [])
      (fun h x hp ↦ by rw [VerifierProgram.commits_app, hp]; rfl) zero_le 42).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pB ↦
  if hpB : pB.length = phiVarsE then
    ((Whir.commitSpecB.retInv (fun c0 ↦ c0.Multiaffine 23) Whir.commitB_ma.ret).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if h0 : c0.Multiaffine 23 then
      (restSpecB (iB (hdrView P17B x)) hs pB hpB c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hpB hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.VB.T24H
