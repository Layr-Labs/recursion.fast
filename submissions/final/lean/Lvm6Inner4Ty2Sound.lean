-- Milestone B3-4a (Module 4): 2-child `Pure4` (`b ∈ {1, 2}`) typed phase `ty6_2` soundness
-- (`phiBothE` 44-var polynomial + `lineDegBothE` + `qaccBothProg`/`qaccBothSpec` degree-44 folding +
-- `wire2Inner4Prog`/`ty2Inner4Prog`/`ty2Inner4_doomSpec` -> `TGoodPure4` with `Copy 0` `isB2`-switched
-- between `tiLeaf4` (`b = 1`) and `tiPure4` (`b = 2`) and `Copy 1 = tiLeaf4`) +
-- Milestone B3-4a top-level umbrella theorem `Lvm6.Inner4Ary.b3_4a_all_verified`.
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import Lvm6Inner4SpD8Sound
import Lvm6PhBTyCheck
import Lvm6TySpec
import Lvm6Fold3

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Ty2

open RecursionFast (Digest)
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gTau gZero gGamma gWire gKappa gT selBitsE phiVarsE PhiQE matMleE entsE entsE_o entsE_fit
  deltaE yOwnE yOwnE_eq phiQE_fold lineE lineE_zero lineE_one hEvalE hPolyE eval_hPolyE natDegree_hPolyE
  lineDegE wBatchE wGE wGE_eq gamma_escapeE WiringRelE errG_le_εI εI)
open Lvm6.PhB (xVars2 vals3Q2 zeroProgQ2 zeroSpecQ2 wiringRel_of_zeroOnQ2 z2 WireEndQ2
  wireGES wireMES wireMES_vs wire_nil_ES vals3ES_Two entsTwo_fit polyLEF_wireGES
  wireMES_Two_eq_phiG4E mleYE_Q2 phiG4E sum_matMleE_eq_phiG4E)
open Lvm6.Q2 (entsTwo fac0 fac1)
open Lvm6.K (doomSpec_of εS_eq_εI)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Polynomial Finset
open scoped ENNReal

/-! ## 1. 44-Variable Combined Circuit Polynomial `phiBothE` (`Φ_both(s, ·)`) -/

/-- Number of variables of `Φ_both(s, κ_0, κ_1, r_x[0..19], r_y[0..20])`: `1 + 2 + 20 + 21 = 44`. -/
abbrev phiVarsBoth : ℕ := 44

/-- Specification-level 44-var combined circuit polynomial:
`Φ_both(s :: r) = (1 + s) · Φ_Pure(r) + s · Φ_Leaf(r)` (`s = 0` -> `Pure`, `s = 1` -> `Leaf`). -/
def phiBothE (QP : Program) (layP : Lay) (QL : Program) (layL : Lay) (pt : List E2) : E2 :=
  let s := pt.getD 0 0
  let r := pt.drop 1
  (1 + s) * PhiQE QP layP r + s * PhiQE QL layL r

theorem phiBothE_zero (QP : Program) (layP : Lay) (QL : Program) (layL : Lay) (r : List E2) :
    phiBothE QP layP QL layL (0 :: r) = PhiQE QP layP r := by
  simp [phiBothE]

theorem phiBothE_one (QP : Program) (layP : Lay) (QL : Program) (layL : Lay) (r : List E2) :
    phiBothE QP layP QL layL (1 :: r) = PhiQE QL layL r := by
  have h2 : (1 : E2) + 1 = 0 := by decide
  simp [phiBothE, h2]

/-- Fast word-field `inner4PhiBoth` matches `phiBothE` over abstract verified layouts `(lyL, lyP)`. -/
theorem phiBothE_eq_inner4PhiBoth_at (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (s : FE2) (r : List FE2) :
    FE2.toE2 (inner4PhiBoth s r) =
      phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
        (FE2.toE2 s :: r.map FE2.toE2) := by
  have hL := phiOk_leaf4_at lyL hSL r
  have hP := phiOk_pure4_at lyL lyP hSP r
  unfold inner4PhiBoth phiBothE
  simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
    FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
  rw [hP, hL, Lvm6.Ty.PhiQE, Lvm6.Ty.PhiQE, Lvm6.V.map_tofE2_toE2]

/-- Fast word-field `inner4PhiBoth` matches `phiBothE` at the deployed `(tiPure4, tiLeaf4)` layouts! -/
theorem phiBothE_eq_inner4PhiBoth (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (s : FE2) (r : List FE2) :
    FE2.toE2 (inner4PhiBoth s r) =
      phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay (FE2.toE2 s :: r.map FE2.toE2) :=
  phiBothE_eq_inner4PhiBoth_at layLeaf4 layPure4 hSL hSP s r

/-- **44-variable line-degree theorem (`lineDegBothE`)**:
on any line `lineE a b t` (`a.length = 44`), `t ↦ phiBothE QP layP QL layL (lineE a b t)` is a
univariate polynomial over `E2` of degree at most `44`! -/
theorem lineDegBothE (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (a b : List E2) (ha : a.length = phiVarsBoth) (hb : b.length = phiVarsBoth) :
    ∃ g : E2[X], g.natDegree ≤ phiVarsBoth ∧
      ∀ t, g.eval t = phiBothE QP layP QL layL (lineE a b t) := by
  cases a with
  | nil => simp [phiVarsBoth] at ha
  | cons sa a' =>
    cases b with
    | nil => simp [phiVarsBoth] at hb
    | cons sb b' =>
      have ha' : a'.length = phiVarsE := by simp [phiVarsBoth, phiVarsE] at ha ⊢; omega
      obtain ⟨gP, hgP, hvP⟩ := lineDegE QP layP a' b' ha'
      obtain ⟨gL, hgL, hvL⟩ := lineDegE QL layL a' b' ha'
      let sPoly : E2[X] := C sa + X * C (sa + sb)
      have hsDeg : sPoly.natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp)
          (natDegree_mul_le.trans (by have := natDegree_X_le (R := E2); simp only [natDegree_C]; omega)))
      have h1sDeg : (1 + sPoly).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) hsDeg)
      refine ⟨(1 + sPoly) * gP + sPoly * gL, ?_, fun t ↦ ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_mul_le.trans ((Nat.add_le_add h1sDeg hgP).trans (by decide))
        · exact natDegree_mul_le.trans ((Nat.add_le_add hsDeg hgL).trans (by decide))
      · have hline : lineE (sa :: a') (sb :: b') t = (sa + t * (sa + sb)) :: lineE a' b' t := rfl
        rw [hline]
        simp only [phiBothE, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
          eval_add, eval_mul, eval_one, eval_C, eval_X, sPoly, hvP, hvL]

/-! ## 2. 44-Variable `qacc6_both` Accumulator Soundness (`qaccBothProg`, `qaccBothSpec`) -/

/-- 3-bit (`w < 8`) matrix-evaluation mismatch table combining `Pure` (`w % 2 = 0`) and `Leaf` (`w % 2 = 1`). -/
def deltaBoth (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (vPure vLeaf rxy : List E2) (w : ℕ) : E2 :=
  if w % 2 = 0 then deltaE QP layP vPure rxy (w / 2)
  else deltaE QL layL vLeaf rxy (w / 2)

/-- Combined `Φ_both` selector-batched value `(1 + s) · yOwn(vPure, κ) + s · yOwn(vLeaf, κ)`. -/
def yBothE (vPure vLeaf κ : List E2) (s : E2) : E2 :=
  (1 + s) * yOwnE vPure κ + s * yOwnE vLeaf κ

/-- **3-bit selector split (`phiBothE_fold`)**: at `s :: κ ++ rxy`,
`yBothE vPure vLeaf κ s - phiBothE QP layP QL layL (s :: κ ++ rxy)` equals the 3-bit equality
extension of `deltaBoth` at `s :: κ`! -/
theorem phiBothE_fold (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (rxy vPure vLeaf : List E2) (hvP : vPure.length = 4) (hvL : vLeaf.length = 4)
    (s : E2) (κ : List E2) (hκ : κ.length = selBitsE) :
    yBothE vPure vLeaf κ s - phiBothE QP layP QL layL (s :: κ ++ rxy) =
      ∑ w ∈ range (2 ^ 3), eqAtF (s :: κ) w * deltaBoth QP layP QL layL vPure vLeaf rxy w := by
  have hP := phiQE_fold QP layP rxy vPure hvP κ hκ
  have hL := phiQE_fold QL layL rxy vLeaf hvL κ hκ
  have hsplit : ∑ w ∈ range (2 ^ 3), eqAtF (s :: κ) w * deltaBoth QP layP QL layL vPure vLeaf rxy w =
      (1 + s) * (∑ o ∈ range 4, eqAtF κ o * deltaE QP layP vPure rxy o) +
      s * (∑ o ∈ range 4, eqAtF κ o * deltaE QL layL vLeaf rxy o) := by
    rw [show 2 ^ 3 = 2 ^ (2 + 1) from rfl, sum_cube_succW, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [eqAtF_even, eqAtF_odd]
    simp only [deltaBoth, show 2 * o % 2 = 0 by omega, show (2 * o + 1) % 2 = 1 by omega,
      show 2 * o / 2 = o by omega, show (2 * o + 1) / 2 = o by omega, ite_true,
      show ¬ (1 = 0) by decide, ite_false]
    ring
  rw [hsplit]
  have hs2 : (2 : ℕ) ^ selBitsE = 4 := rfl
  rw [hs2] at hP hL
  rw [← hP, ← hL]
  unfold yBothE phiBothE
  simp only [List.cons_append, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  ring

/-- **44-variable accumulator goodness (`AccGoodBoth`)**:
the incoming 44-var accumulator holds (`Φ_both(aIn) = yIn`) AND all 4 matrix values of both
`Pure` (`vPure`) and `Leaf` (`vLeaf`) match their true multilinear extensions at `rxy`! -/
def AccGoodBoth (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (yIn : E2) (aIn rxy vPure vLeaf : List E2) : Prop :=
  phiBothE QP layP QL layL aIn = yIn ∧
  (∀ o < 4, vPure.getD o 0 = matMleE QP layP o rxy) ∧
  (∀ o < 4, vLeaf.getD o 0 = matMleE QL layL o rxy)

theorem accGoodBoth_of_zeroOn {QP : Program} {layP : Lay} {QL : Program} {layL : Lay}
    {yIn : E2} {aIn rxy vPure vLeaf : List E2}
    (hΦ : phiBothE QP layP QL layL aIn = yIn)
    (hz : ZeroOnF (deltaBoth QP layP QL layL vPure vLeaf rxy) [] 3) :
    AccGoodBoth QP layP QL layL yIn aIn rxy vPure vLeaf := by
  rw [zeroOnF_nil] at hz
  refine ⟨hΦ, fun o ho ↦ ?_, fun o ho ↦ ?_⟩
  · have h0 := hz (2 * o) (by omega)
    simp only [deltaBoth, show 2 * o % 2 = 0 by omega, show 2 * o / 2 = o by omega, ite_true,
      deltaE, sub_eq_zero] at h0
    exact h0
  · have h1 := hz (2 * o + 1) (by omega)
    simp only [deltaBoth, show (2 * o + 1) % 2 = 1 by omega, show ¬ (1 = 0) by decide, ite_false,
      show (2 * o + 1) / 2 = o by omega, deltaE, sub_eq_zero] at h1
    exact h1

/-- **Ideal 44-variable `qaccBothProg` verifier program** (matching `qacc6_both`):
draws 3-bit selector `sk = [sStar, κ_0, κ_1]` at grind `gKappa = 1`, reads `45` degree-44 line
coefficients `h`, draws `t` at grind `gT = 6`, and checks `h(0) = yIn`, `h(1) = yBoth`, and
`h(t) = phiBothE (lineE aIn (sk ++ rxy) t)`. -/
def qaccBothProg (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (yIn : E2) (aIn rxy vPure vLeaf : List E2) : VerifierProgram Unit :=
  e2Samples gKappa 3 >>= fun sk ↦
  e2Reads (phiVarsBoth + 1) >>= fun hs ↦
  e2Sample gT >>= fun t ↦
  VerifierProgram.require
    (hEvalE hs 0 = yIn ∧
     hEvalE hs 1 = yBothE vPure vLeaf (sk.drop 1) (sk.getD 0 0) ∧
     hEvalE hs t = phiBothE QP layP QL layL (lineE aIn (sk ++ rxy) t))

/-- `qaccBothProg` makes no commitment (`Stmt.noCommit`), proved via `Follows` without unfolding `e2Reads 45`. -/
theorem qaccBothProg_noCommit (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (yIn : E2) (aIn rxy vPure vLeaf : List E2) :
    Lvm6.Stmt.noCommit (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf) := by
  have hfol : Lvm6.Follows (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf)
      (Lvm6.opsOf [] (Lvm6.rep 3 [.G 1] ++ ([.E (phiVarsBoth + 1)] ++ [.G 6]))) := by
    refine Lvm6.QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
    simp only [Lvm6.opsOf_append]
    unfold qaccBothProg
    refine Lvm6.QK.FollowsQ.bind (Lvm6.QK.fq_e2Samples [] _ 1 3) fun _ _ ↦ ?_
    refine Lvm6.QK.FollowsQ.bind (Lvm6.QK.fq_e2Reads [] (phiVarsBoth + 1)) fun _ _ ↦ ?_
    exact (Lvm6.QK.fq_e2Sample [] _ 6).bind_nil fun _ _ ↦ Lvm6.QK.fq_require _
  refine Lvm6.QK.nc_of_follows hfol (Lvm6.QK.ops_nocap [] _ ?_)
  exact Lvm6.QK.allS_append (Lvm6.QK.allS_rep (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB]) _)
    (Lvm6.QK.allS_append (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB])
      (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB]))

section AccBothSpec

variable (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
variable (yIn : E2) (aIn rxy vPure vLeaf : List E2)

def PassBoth (sk hs : List E2) (t : E2) : Prop :=
  hEvalE hs 0 = yIn ∧
  hEvalE hs 1 = yBothE vPure vLeaf (sk.drop 1) (sk.getD 0 0) ∧
  hEvalE hs t = phiBothE QP layP QL layL (lineE aIn (sk ++ rxy) t)

def AliveSK (sk : List E2) (_ : Unit) : Prop :=
  sk.length = 3 → ZeroOnF (deltaBoth QP layP QL layL vPure vLeaf rxy) sk 3 ∧
    phiBothE QP layP QL layL aIn = yIn

def AliveHBoth (sk hs : List E2) (q : Unit) : Prop :=
  hs.length = phiVarsBoth + 1 → AliveSK QP layP QL layL yIn aIn rxy vPure vLeaf sk q

/-- **Degree-44 Schwartz-Zippel escape at `t`**:
a wrong degree-44 line polynomial agrees with `Φ_both ∘ line` with probability `≤ errG gT 44`! -/
theorem escape_tBoth (ha : aIn.length = phiVarsBoth) (hr : rxy.length = xVars + yVars)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4) (sk hs : List E2) (q : Unit)
    (hq : ¬ AliveHBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs q) :
    avgE (fun c ↦ indE (powOK gT c ∧ PassBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs (e2OfE c))) ≤
      errG gT phiVarsBoth := by
  unfold AliveHBoth AliveSK at hq
  have hhs : hs.length = phiVarsBoth + 1 := (not_imp.mp hq).1
  have hsk : sk.length = 3 := (not_imp.mp (not_imp.mp hq).2).1
  have hd := (not_imp.mp (not_imp.mp hq).2).2
  have hbLen : (sk ++ rxy).length = phiVarsBoth := by
    rw [List.length_append, hsk, hr]; rfl
  have hskCons : sk = sk.getD 0 0 :: sk.drop 1 := by
    cases sk with
    | nil => simp at hsk
    | cons x xs => rfl
  have hκLen : (sk.drop 1).length = selBitsE := by simp [hsk, selBitsE]
  by_cases hp : hEvalE hs 0 = yIn ∧ hEvalE hs 1 = yBothE vPure vLeaf (sk.drop 1) (sk.getD 0 0)
  · obtain ⟨g, hg, hgv⟩ := lineDegBothE QP layP QL layL aIn (sk ++ rxy) ha hbLen
    have hlen : aIn.length = (sk ++ rxy).length := by rw [ha, hbLen]
    have hne : hPolyE hs ≠ g := by
      intro he
      have e0 := hgv 0
      have e1 := hgv 1
      rw [← he, eval_hPolyE, lineE_zero _ _ hlen] at e0
      rw [← he, eval_hPolyE, lineE_one _ _ hlen] at e1
      refine hd ⟨(zeroOnF_full _ hsk).mpr ?_, by rw [← e0, hp.1]⟩
      have hfold := phiBothE_fold QP layP QL layL rxy vPure vLeaf hvP hvL (sk.getD 0 0) (sk.drop 1) hκLen
      rw [← hskCons] at hfold
      rw [← hfold, ← e1, hp.2, sub_self]
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (by norm_num) hne (natDegree_hPolyE hs phiVarsBoth hhs.le) hg)
    rw [eval_hPolyE, hgv]
    exact hc.2.2.2
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    exact hp ⟨hc.2.1, hc.2.2.1⟩

/-- Outside `AccGoodBoth`, `qaccBothProg` never returns in doom! -/
noncomputable def qaccBothBadSpec {εmax T : ℝ≥0∞}
    (ha : aIn.length = phiVarsBoth) (hr : rxy.length = xVars + yVars)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4)
    (hκ : errG gKappa 1 ≤ εmax) (ht : errG gT phiVarsBoth + T ≤ εmax) :
    Spec (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf)
      (fun _ ↦ ¬ AccGoodBoth QP layP QL layL yIn aIn rxy vPure vLeaf)
      (fun _ _ ↦ False) εmax 0 T :=
  ((zeroSpecE2 (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gKappa)
      (by norm_num) (fun _ ↦ deltaBoth QP layP QL layL vPure vLeaf rxy)
      (fun _ ↦ phiBothE QP layP QL layL aIn = yIn)
      (n := 3) (m := 2) le_rfl (by rw [Nat.cast_one, one_mul, add_zero]; exact hκ)).bind' fun sk ↦
    ((e2ReadsSpec (T := 0) (εmax := εmax) stable_unitC
        (AliveSK QP layP QL layL yIn aIn rxy vPure vLeaf sk) zero_le phiVarsBoth).mono
      (fun _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦ hk hl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun hs ↦
      ((doomE2SampleSpec (T := T) (εmax := εmax) stable_unitC ncard_unitC (g := gT)
          (AliveHBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs)
          (fun t _ ↦ PassBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs t)
          (errG gT phiVarsBoth) (escape_tBoth QP layP QL layL yIn aIn rxy vPure vLeaf ha hr hvP hvL sk hs)
          (by rw [Nat.cast_one, one_mul]; exact ht)).mono
        (fun _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦ hk hl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun t ↦
          Spec.require
            (Pre := Doomed unitC fun _ ↦ PassBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs t)
            (Post := fun _ _ ↦ False)
            fun _ hd hc ↦ doomed_unitC.mp hd ⟨hc.1, hc.2.1, hc.2.2⟩).mono
    (fun _ hg ↦ by
      rw [doomed_unitC]
      rintro ⟨hz, hΦ⟩
      exact hg (accGoodBoth_of_zeroOn hΦ hz))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **44-variable `qaccBothProg` soundness (`qaccBothSpec`)**:
from `¬ AccGoodBoth ∨ M` to `M` for any history-monotone predicate `M`, with escape `errG gKappa 1`
per selector coordinate `(s*, κ_0, κ_1)` and `errG gT 44` at `t`! -/
noncomputable def qaccBothSpec {εmax : ℝ≥0∞}
    (ha : aIn.length = phiVarsBoth) (hr : rxy.length = xVars + yVars)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4)
    (M : List Ev → Prop)
    (hM : ∀ h₀ l, (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf).Reach h₀ l → M h₀ → M (h₀ ++ l))
    (hκ : errG gKappa 1 ≤ εmax) (ht : errG gT phiVarsBoth ≤ εmax) :
    Spec (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf)
      (fun h ↦ ¬ AccGoodBoth QP layP QL layL yIn aIn rxy vPure vLeaf ∨ M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  ((qaccBothBadSpec QP layP QL layL yIn aIn rxy vPure vLeaf (T := 0) ha hr hvP hvL hκ
      (by rw [add_zero]; exact ht)).orStable hM zero_le).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (max_le zero_le le_rfl) le_rfl

end AccBothSpec

/-- PARAM admission check: `gT = 6` admits degree `44` (`44 / 2^134 ≤ 25 / 2^133 = εS`), so `errG gT 44 ≤ εS`! -/
theorem errG_gT_44_le_εS : errG gT phiVarsBoth ≤ Lvm.ASM.εS := by
  have h : ((1 : ℕ) : ℝ≥0∞) * errG gT phiVarsBoth + 0 ≤ Lvm.ASM.εS :=
    errG_le_εS (by unfold grpEps epsS gT phiVarsBoth; norm_num)
  simpa using h

/-! ## 3. 2-Child `Pure4` Typed Phase (`wire2Inner4Prog`, `ty2Inner4Prog`, `ty2Inner4_doomSpec`) -/

/-- Copy 0 circuit switched by `isB2` (`false`: `b = 1` Step-2 `Leaf4`; `true`: `b = 2` Steps-3..15 `Pure4`). -/
def qCopy0 (QP QL : Program) (isB2 : Bool) : Program := if isB2 then QP else QL

/-- Copy 0 layout switched by `isB2` (`false`: `Leaf4`; `true`: `Pure4`). -/
def layCopy0 (layP layL : Lay) (isB2 : Bool) : Lay := if isB2 then layP else layL

/-- Output of the 2-child `Pure4` wiring + accumulator phase `ty2Inner4Prog`. -/
structure Ty2Out where
  rx    : List E2
  ry    : List E2
  γ     : E2
  vPure : List E2
  vLeaf : List E2
  rv    : List E2

/-- **2-child `WireQ2` matrix weight** (`wire6_2:1007-1016`):
`wP = wGE γ vPure`, `wL = wGE γ vLeaf`, `w0 = if isB2 then wP else wL`,
`wg = fac0 tx ty * w0 + fac1 tx ty * wL`. -/
def wg2Inner4 (isB2 : Bool) (tx ty γ : E2) (vPure vLeaf : List E2) : E2 :=
  let wP := wGE γ vPure
  let wL := wGE γ vLeaf
  let w0 := if isB2 then wP else wL
  fac0 tx ty * w0 + fac1 tx ty * wL

/-- When `vPure` and `vLeaf` hold their true 4-matrix evaluations at `rxy`,
`wg2Inner4 isB2 tx ty γ vPure vLeaf` equals the exact `Q_two` batched matrix extension `wireMES`
for `(qCopy0 QP QL isB2, layCopy0 layP layL isB2) ⊕ (QL, layL)`! -/
theorem wg2Inner4_eq_wireMES (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (hP : layP.Ok QP) (hL : layL.Ok QL)
    (γ tx ty : E2) (rx ry vPure vLeaf : List E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars)
    (hvP : ∀ o < 4, vPure.getD o 0 = matMleE QP layP o (rx ++ ry))
    (hvL : ∀ o < 4, vLeaf.getD o 0 = matMleE QL layL o (rx ++ ry)) :
    wg2Inner4 isB2 tx ty γ vPure vLeaf =
      wireMES (entsTwo (entsE (qCopy0 QP QL isB2) (layCopy0 layP layL isB2)) (entsE QL layL))
        xVars2 γ (rx ++ [tx]) (ry ++ [ty]) := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  rw [wireMES_Two_eq_phiG4E _ _ _ _ hOk0 hL γ rx ry tx ty hrx hry]
  have hwP : wGE γ vPure = phiG4E QP layP γ (rx ++ ry) := by
    rw [wGE_eq, ← sum_matMleE_eq_phiG4E]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [hvP w (by simpa [selBitsE] using Finset.mem_range.mp hw)]
  have hwL : wGE γ vLeaf = phiG4E QL layL γ (rx ++ ry) := by
    rw [wGE_eq, ← sum_matMleE_eq_phiG4E]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [hvL w (by simpa [selBitsE] using Finset.mem_range.mp hw)]
  unfold wg2Inner4
  rw [hwP, hwL]
  cases isB2 <;> simp [qCopy0, layCopy0]

/-- **2-child `Pure4` wiring verifier program (`wire2Inner4Prog`)** (matching `wire6_2`):
takes `(rx ‖ [tx], [A, B, C])` and virtual-region evaluator `virtFn (ry ‖ [ty])`, runs the
22-round wiring sumcheck, reads `vPure` (`E 4`), `vLeaf` (`E 4`), `rv` (`E 4`), and checks
`endVal = wg2Inner4 isB2 tx ty γ vPure vLeaf * (rv.sum + virtFn (ry ‖ [ty]))`! -/
def wire2Inner4Prog (isB2 : Bool) (virtFn : List E2 → E2) (rx : List E2) (v : List E2) :
    VerifierProgram (E2 × (List E2 × E2) × List E2 × List E2 × List E2) :=
  e2Sample gGamma >>= fun γ ↦
  sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate (yVars + 1) none) >>= fun rf ↦
  e2Reads 4 >>= fun vPure ↦
  e2Reads 4 >>= fun vLeaf ↦
  e2Reads 4 >>= fun rv ↦
  let tx := rx.getD xVars 0
  let ty := rf.1.getD yVars 0
  VerifierProgram.require
    (rf.2 = wg2Inner4 isB2 tx ty γ vPure vLeaf * (rv.sum + virtFn rf.1)) >>= fun _ ↦
  pure (γ, rf, vPure, vLeaf, rv)

/-- **Complete 2-child `Pure4` typed verifier program (`ty2Inner4Prog`)** (matching `ty6_2`):
`zeroProgQ2` (21 vars) + `wire2Inner4Prog` (22 vars, `Copy 0` `isB2`-switched, `Copy 1 = Leaf4`) +
`qaccBothProg` (44-var `Φ_both` accumulator)! -/
def ty2Inner4Prog (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) : VerifierProgram Ty2Out :=
  zeroProgQ2 >>= fun z ↦
  wire2Inner4Prog isB2 virtFn z.1 z.2 >>= fun w ↦
  qaccBothProg QP layP QL layL yIn aIn (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1 >>= fun _ ↦
  pure ⟨z.1, w.2.1.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩

/-- **What the 2-child `Pure4` typed phase discharges on `(zz 0, zz 1)`**:
Copy 0 satisfies `WiringRelE (qCopy0 QP QL isB2) (layCopy0 layP layL isB2) (zz 0)`,
Copy 1 satisfies `WiringRelE QL layL (zz 1)`, AND the incoming 44-var accumulator holds
`phiBothE QP layP QL layL aIn = yIn`! -/
def TGood2At (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (aIn : List E2) (yIn : E2) (zz : ℕ → ℕ → FK) : Prop :=
  WiringRelE (qCopy0 QP QL isB2) (layCopy0 layP layL isB2) (zz 0) ∧
  WiringRelE QL layL (zz 1) ∧
  phiBothE QP layP QL layL aIn = yIn

/-- **Region-claim postcondition of `ty2Inner4Prog`**:
the 4 prover-supplied region sums `out.rv` plus the verifier's virtual-region term `virtFn out.ry`
equal the exact combined multilinear witness evaluation `mleYE out.ry (zwE (z2 zz))`! -/
def Ty2ClaimsAt (virtFn : List E2 → E2) (out : Ty2Out) (zz : ℕ → ℕ → FK) : Prop :=
  out.rx.length = xVars2 ∧ out.ry.length = yVars + 1 ∧
  out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4 ∧
  out.rv.sum + virtFn out.ry = Lvm6.Ty.mleYE out.ry (Lvm6.Ty.zwE (z2 zz))

section Ty2Spec

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax : ℝ≥0∞}

/-- Helper: wiring sumcheck (`wire2Inner4Prog` without the `require`) in the doom calculus. -/
noncomputable def wire2Inner4Spec (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (zq : β → ℕ → ℕ → FK) (R : β → Prop)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hP : layP.Ok QP) (hL : layL.Ok QL)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax)
    (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax)
    (rx v : List E2) :
    Spec (wire2Inner4Prog isB2 virtFn rx v)
      (fun h ↦ rx.length = xVars2 ∧ v.length = 3 ∧
        Doomed C (fun q ↦ v = vals3Q2 (qCopy0 QP QL isB2) (layCopy0 layP layL isB2) QL layL (zq q) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4 ∧
        Doomed C (fun q ↦
          ((∀ o < 4, w.2.2.1.getD o 0 = matMleE QP layP o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
           (∀ o < 4, w.2.2.2.1.getD o 0 = matMleE QL layL o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
           w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (z2 (zq q)))) ∧ R q) h)
      εmax 0 0 := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  let Q0 := qCopy0 QP QL isB2
  let lay0 := layCopy0 layP layL isB2
  exact if hz : rx.length = xVars2 ∧ v.length = 3 then by
    unfold wire2Inner4Prog
    refine ((doomE2SampleSpec (T := 0) hst hcard
        (fun q ↦ v = vals3Q2 Q0 lay0 QL layL (zq q) rx ∧ R q)
        (fun γ q ↦ wBatchE γ v =
          tCubeSumF (yVars + 1) (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2
            (Lvm6.Ty.zwE (z2 (zq q))) γ rx) [] ∧ R q)
        (errG gGamma 2) (fun q hq ↦ by
          by_cases hR : R q
          · have hne : v ≠ vals3Q2 Q0 lay0 QL layL (zq q) rx := fun h ↦ hq ⟨h, hR⟩
            refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
              (gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
            rw [h.2.1, wire_nil_ES _ _ _ _ _ (entsTwo_fit Q0 lay0 QL layL hOk0 hL) hz.1,
              vals3ES_Two Q0 lay0 QL layL hOk0 hL _ rx hz.1]
          · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF (yVars + 1)
        (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2 (Lvm6.Ty.zwE (z2 (zq q))) γ rx) acc)
      (tCubeSumF_plainFamily (yVars + 1) 2 _ fun q pre post ↦ polyLEF_wireGES _ _ _ γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw (yVars + 1) [] _
      (by simp)).bind' fun rf ↦ ?_
    exact if hry : rf.1.length = yVars + 1 then
      ((e2ReadsSpec (T := 0) hst
          (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
            (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2 (Lvm6.Ty.zwE (z2 (zq q))) γ rx)
            ([] ++ rf.1) ∧ R q) zero_le 3).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vPure ↦
      if hvP : vPure.length = 4 then
        ((e2ReadsSpec (T := 0) hst _ zero_le 3).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vLeaf ↦
        if hvL : vLeaf.length = 4 then
          ((e2ReadsSpec (T := 0) hst _ zero_le 3).mono
            (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦
          if hrv : rv.length = 4 then
            (Spec.require
              (Pre := fun h ↦ rv.length = 4 ∧ Doomed C (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
                (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2 (Lvm6.Ty.zwE (z2 (zq q))) γ rx)
                ([] ++ rf.1) ∧ R q) h)
              (Post := fun _ h ↦ Doomed C (fun q ↦
                ((∀ o < 4, vPure.getD o 0 = matMleE QP layP o (rx.take xVars ++ rf.1.take yVars)) ∧
                 (∀ o < 4, vLeaf.getD o 0 = matMleE QL layL o (rx.take xVars ++ rf.1.take yVars)) ∧
                 rv.sum + virtFn rf.1 = Lvm6.Ty.mleYE rf.1 (Lvm6.Ty.zwE (z2 (zq q)))) ∧ R q) h)
              fun _ hd hc ↦ Doomed.mono hd.2 fun q ⟨⟨hmP, hmL, hreg⟩, hR⟩ ↦ by
                have hrxSplit : rx = rx.take xVars ++ [rx.getD xVars 0] := by
                  have hl : rx.length = xVars + 1 := hz.1
                  conv_lhs => rw [← List.take_append_drop xVars rx]
                  congr 1
                  rw [List.drop_eq_getElem_cons (by omega : xVars < rx.length),
                    List.drop_of_length_le (by omega : rx.length ≤ xVars + 1),
                    List.getD_eq_getElem _ _ (by omega : xVars < rx.length)]
                have hrySplit : rf.1 = rf.1.take yVars ++ [rf.1.getD yVars 0] := by
                  have hl : rf.1.length = yVars + 1 := hry
                  conv_lhs => rw [← List.take_append_drop yVars rf.1]
                  congr 1
                  rw [List.drop_eq_getElem_cons (by omega : yVars < rf.1.length),
                    List.drop_of_length_le (by omega : rf.1.length ≤ yVars + 1),
                    List.getD_eq_getElem _ _ (by omega : yVars < rf.1.length)]
                have hrxT : (rx.take xVars).length = xVars := by simp [hz.1, xVars2]
                have hryT : (rf.1.take yVars).length = yVars := by simp [hry]
                have hwg := wg2Inner4_eq_wireMES QP layP QL layL isB2 hP hL γ
                  (rx.getD xVars 0) (rf.1.getD yVars 0) (rx.take xVars) (rf.1.take yVars)
                  vPure vLeaf hrxT hryT hmP hmL
                rw [← hrxSplit, ← hrySplit] at hwg
                refine ⟨?_, hR⟩
                rw [List.nil_append, tCubeSumF_full _ _ hry, wireGES, ← hwg, ← hreg]
                exact hc).bind' fun _ ↦
            (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧
                w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4 ∧
                Doomed C (fun q ↦
                  ((∀ o < 4, w.2.2.1.getD o 0 = matMleE QP layP o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
                   (∀ o < 4, w.2.2.2.1.getD o 0 = matMleE QL layL o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
                   w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (z2 (zq q)))) ∧ R q) h)
              (γ, rf, vPure, vLeaf, rv)).mono
              (fun _ hd ↦ ⟨hry, hvP, hvL, hrv, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          else Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
        else Spec.dead.mono (fun _ hp ↦ hvL hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
      else Spec.dead.mono (fun _ hp ↦ hvP hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

/-- **Full 2-child `Pure4` typed phase soundness (`ty2Inner4Spec`)**:
composes `zeroSpecQ2` + `wire2Inner4Spec` + `qaccBothSpec`!
From doom of `TGood2At` (`Copy 0` `isB2`-switched `WiringRelE`, `Copy 1` `Leaf4` `WiringRelE`,
and incoming 44-var `Φ_both` accumulator) to doom of `Ty2ClaimsAt` (`rv.sum + virt = mleYE`)! -/
noncomputable def ty2Inner4Spec (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2)
    (zq : β → ℕ → ℕ → FK) (R : β → Prop)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hP : layP.Ok QP) (hL : layL.Ok QL) (ha : aIn.length = phiVarsBoth)
    (hτ : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax)
    (hz : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax)
    (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax)
    (hκ : errG gKappa 1 ≤ εmax)
    (ht : errG gT phiVarsBoth ≤ εmax) :
    Spec (ty2Inner4Prog QP layP QL layL isB2 virtFn aIn yIn)
      (Doomed C (fun q ↦ TGood2At QP layP QL layL isB2 aIn yIn (zq q) ∧ R q))
      (fun out h ↦ Doomed C (fun q ↦ Ty2ClaimsAt virtFn out (zq q) ∧ R q) h)
      εmax 0 0 := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  let Q0 := qCopy0 QP QL isB2
  let lay0 := layCopy0 layP layL isB2
  unfold ty2Inner4Prog
  refine ((zeroSpecQ2 (C := C) (T := 0) Q0 lay0 QL layL zq
      (fun q ↦ phiBothE QP layP QL layL aIn = yIn ∧ R q) hst hcard hτ hz zero_le).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h0, hΦ, hR⟩ ↦ by
      obtain ⟨hW0, hW1⟩ := wiringRel_of_zeroOnQ2 Q0 lay0 QL layL hOk0 hL (zq q) h0
      exact ⟨⟨hW0, hW1, hΦ⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  refine (wire2Inner4Spec QP layP QL layL isB2 virtFn zq
      (fun q ↦ phiBothE QP layP QL layL aIn = yIn ∧ R q) hst hcard hP hL hγ hw z.1 z.2).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  have hrxy : (z.1.take xVars ++ w.2.1.1.take yVars).length = xVars + yVars := by
    rw [List.length_append, List.length_take, List.length_take, hz'.1, hw'.1]
    simp [xVars2]
  refine ((qaccBothSpec QP layP QL layL yIn aIn (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1
      ha hrxy hw'.2.1 hw'.2.2.1
      (Doomed C (fun q ↦ w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (z2 (zq q))) ∧ R q))
      (fun h₀ l hreach hd q hq ↦ by
        have hnc := qaccBothProg_noCommit QP layP QL layL yIn aIn
          (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1 h₀ l hreach
        rw [hst h₀ l hnc] at hq
        exact hd q hq) hκ ht).mono
    (fun _ hp ↦ by
      by_cases hg : AccGoodBoth QP layP QL layL yIn aIn (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1
      · exact .inr (Doomed.mono hp.2.2.2.2 fun q ⟨hreg, hR⟩ ↦ ⟨⟨hg.2.1, hg.2.2, hreg⟩, hg.1, hR⟩)
      · exact .inl hg)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  exact (Spec.ret (⟨z.1, w.2.1.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩ : Ty2Out)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨⟨_, _, _, _, _, hreg⟩, hR⟩ ↦ ⟨hreg, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Ty2Spec

/-! ## 4. Stack Views (`viewInner4`, `pwCopy0`, `pwCopy1`) & Deployed `DoomSpec` Exports -/

/-- Little-endian 64-bit word `i ∈ 0..3` of a 32-byte digest `d`, as `FK`. -/
def digWordK (d : Digest) (i : ℕ) : FK :=
  FK.ofBF64 (Lvm.FS.kOfBytes (d.toList.drop (8 * i)))

/-- Copy 0 public-input words (`PUB[1] = 1`, `PUB[7..10] = c'`, `PUB[11..14] = vk`, and
when `isB2 = true` also `PUB[15..104] = accIn`!). -/
def pwCopy0 (isB2 : Bool) (c' vk : Digest) (accWords : List FK) (pubBase0 y : ℕ) : FK :=
  if y = pubBase0 + 1 then 1
  else if pubBase0 + 7 ≤ y ∧ y < pubBase0 + 11 then digWordK c' (y - (pubBase0 + 7))
  else if pubBase0 + 11 ≤ y ∧ y < pubBase0 + 15 then digWordK vk (y - (pubBase0 + 11))
  else if isB2 ∧ pubBase0 + 15 ≤ y ∧ y < pubBase0 + 105 then accWords.getD (y - (pubBase0 + 15)) 0
  else 0

/-- Copy 1 (`Leaf4`) public-input words (`PUB[1] = 1`, `PUB[7..10] = h`, `PUB[11..14] = vk`). -/
def pwCopy1 (h vk : Digest) (pubBase1 y : ℕ) : FK :=
  if y = pubBase1 + 1 then 1
  else if pubBase1 + 7 ≤ y ∧ y < pubBase1 + 11 then digWordK h (y - (pubBase1 + 7))
  else if pubBase1 + 11 ≤ y ∧ y < pubBase1 + 15 then digWordK vk (y - (pubBase1 + 11))
  else 0

/-- Single-copy stack view `zViewOf4 (ti : TInst6) (pw : ℕ → FK) (q : Stack)`:
reads `com`, `ks`, `sflat` (active on low `2^15` matching `sflat2ClaimG`'s `1 + ry[15]`), and `sigma`
directly through `ti`'s exact disjoint `M = 21` stack maps (`regTgt4`, `ksWOf4`) with ZERO double-offset! -/
def zViewOf4 (ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (q : Stack) (y : ℕ) : FK :=
  match ti.src? y with
  | some .com   => FK.ofBF64 (q (ti.comW y))
  | some .ks    => FK.ofBF64 (q (ti.ksW y))
  | some .sflat =>
      if y - regBase6 ti.lay .sflat < 2 ^ 15 then FK.ofBF64 (q (ti.sflatW y)) else 0
  | some .sigma => FK.ofBF64 (q (ti.sigmaW y))
  | some .pub   => pw y
  | some .qlt   => ti.qltV y
  | some .one   => 1
  | none        => 0

/-- **2-child `Pure4` stack view (`viewInner4At`)**:
* `Copy 0`: `ti0 = if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL`, reading `sflat` at `10 * 2^15`,
  `sigma` at `174 * 2^11`, `com` at `1 * 2^19`, `ks` via `ksPInner4 0 isB2` (`mdRow = 1162/1589`), `PUB = pwCopy0`;
* `Copy 1`: `ti1 = tiLeaf4At 1 lyL`, reading `sflat` at `11 * 2^15`, `sigma` at `190 * 2^11`,
  `com` at `2 * 2^19`, `ks` via `ksPInner4 1 false` (`mdRow = 3637`), `PUB = pwCopy1`! -/
def viewInner4At (lyL lyP : Lay) (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (q : Stack) (copy y : ℕ) : FK :=
  if copy = 0 then
    let ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
    zViewOf4 ti0 (pwCopy0 isB2 c' vk accWords (Lvm6.QD.pubBase ti0)) q y
  else
    let ti1 := tiLeaf4At 1 lyL
    zViewOf4 ti1 (pwCopy1 h vk (Lvm6.QD.pubBase ti1)) q y

/-- **Deployed 2-child `Pure4` typed goodness (`TGoodPure4At` / `TGoodPure4`)**:
Copy 0 (`isB2 = false` -> `Leaf4`, `isB2 = true` -> `Pure4`) AND Copy 1 (`Leaf4`) BOTH satisfy
their exact typed wiring relations `WiringRelE` on `viewInner4At`, AND the incoming 44-var
`Φ_both` accumulator holds! -/
def TGoodPure4At (lyL lyP : Lay) (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) : Prop :=
  TGood2At (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
    isB2 aIn yIn (viewInner4At lyL lyP isB2 c' h vk accWords q)

abbrev TGoodPure4 (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) : Prop :=
  TGoodPure4At layLeaf4 layPure4 isB2 c' h vk accWords aIn yIn q

/-- **Leaf4 (`b = 0`) single-copy typed goodness (`TGoodLeaf4At` / `TGoodLeaf4`)**. -/
def TGoodLeaf4At (lyL : Lay) (pw : ℕ → FK) (q : Stack) : Prop :=
  WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (zViewOf4 (tiLeaf4At 0 lyL) pw q)

abbrev TGoodLeaf4 (pw : ℕ → FK) (q : Stack) : Prop := TGoodLeaf4At layLeaf4 pw q

/-- **S-level `DoomSpec` of `ty2Inner4Prog` parameterized over abstract `(lyL, lyP)`** (avoids hex unfolding!):
directly discharges `TGoodPure4At` at single-candidate error `εI = εS`! -/
theorem ty2Inner4_doomSpec_at (lyL lyP : Lay) (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) (ha : aIn.length = phiVarsBoth) :
    Lvm6.DoomSpec (ty2Inner4Prog (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay
        (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay isB2 virtFn aIn yIn)
      (TGoodPure4At lyL lyP isB2 c' h vk accWords aIn yIn)
      (fun out q ↦ Ty2ClaimsAt virtFn out (viewInner4At lyL lyP isB2 c' h vk accWords q)) := by
  have hg : ∀ (c g : ℕ), grpEps 1 c g ≤ epsS → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm.ASM.εS :=
    fun _ _ hadm ↦ errG_le_εS hadm
  refine doomSpec_of fun C hst hcard stk R ↦ ?_
  exact ⟨ty2Inner4Spec (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay
    (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay isB2 virtFn aIn yIn
    (fun q ↦ viewInner4At lyL lyP isB2 c' h vk accWords (stk q)) R
    hst hcard hSP.lay hSL.lay ha
    (hg 1 gTau (by unfold grpEps epsS gTau; norm_num))
    (hg 2 gZero (by unfold grpEps epsS gZero; norm_num))
    (hg 2 gGamma (by unfold grpEps epsS gGamma; norm_num))
    (hg 2 gWire (by unfold grpEps epsS gWire; norm_num))
    (by simpa using hg 1 gKappa (by unfold grpEps epsS gKappa; norm_num))
    errG_gT_44_le_εS⟩

/-- **Deployed S-level `DoomSpec` of `ty2Inner4Prog`** for BOTH `b = 1` (`isB2 = false`, Step-2
`Leaf4 + Leaf4`) and `b = 2` (`isB2 = true`, Steps-3..15 `Pure4 + Leaf4`)! -/
theorem ty2Inner4_doomSpec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) (ha : aIn.length = phiVarsBoth) :
    Lvm6.DoomSpec (ty2Inner4Prog tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 virtFn aIn yIn)
      (TGoodPure4 isB2 c' h vk accWords aIn yIn)
      (fun out q ↦ Ty2ClaimsAt virtFn out (viewInner4At layLeaf4 layPure4 isB2 c' h vk accWords q)) :=
  ty2Inner4_doomSpec_at layLeaf4 layPure4 hSL hSP isB2 c' h vk accWords virtFn aIn yIn ha

/-- **Mode dispatch summary (`ty2_mode_dispatch`)**:
* `b = 1` (`isB2 = false`): `TGoodPure4` gives `WiringRelE tiLeaf4` on Copy 0 AND `WiringRelE tiLeaf4` on Copy 1;
* `b = 2` (`isB2 = true`): `TGoodPure4` gives `WiringRelE tiPure4` on Copy 0, `WiringRelE tiLeaf4` on Copy 1,
  AND `phiBothE tiPure4 tiLeaf4 aIn = yIn`! -/
theorem ty2_mode_dispatch_at (lyL lyP : Lay) (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) :
    (TGoodPure4At lyL lyP false c' h vk accWords aIn yIn q →
      WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (viewInner4At lyL lyP false c' h vk accWords q 0) ∧
      WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (viewInner4At lyL lyP false c' h vk accWords q 1)) ∧
    (TGoodPure4At lyL lyP true c' h vk accWords aIn yIn q →
      WiringRelE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (viewInner4At lyL lyP true c' h vk accWords q 0) ∧
      WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (viewInner4At lyL lyP true c' h vk accWords q 1) ∧
      phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay aIn = yIn) := by
  refine ⟨fun h1 ↦ ⟨h1.1, h1.2.1⟩, fun h2 ↦ ⟨h2.1, h2.2.1, h2.2.2⟩⟩

theorem ty2_mode_dispatch (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) :
    (TGoodPure4 false c' h vk accWords aIn yIn q →
      WiringRelE tiLeaf4.Q tiLeaf4.lay (viewInner4At layLeaf4 layPure4 false c' h vk accWords q 0) ∧
      WiringRelE tiLeaf4.Q tiLeaf4.lay (viewInner4At layLeaf4 layPure4 false c' h vk accWords q 1)) ∧
    (TGoodPure4 true c' h vk accWords aIn yIn q →
      WiringRelE tiPure4.Q tiPure4.lay (viewInner4At layLeaf4 layPure4 true c' h vk accWords q 0) ∧
      WiringRelE tiLeaf4.Q tiLeaf4.lay (viewInner4At layLeaf4 layPure4 true c' h vk accWords q 1) ∧
      phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay aIn = yIn) :=
  ty2_mode_dispatch_at layLeaf4 layPure4 c' h vk accWords aIn yIn q

end Lvm6.Inner4Ary.Ty2

/-! ## 5. Top-Level Milestone B3-4a Umbrella Export (`Lvm6.Inner4Ary.b3_4a_all_verified`) -/

namespace Lvm6.Inner4Ary

/-- **Top-level Milestone B3-4a kernel-verified umbrella theorem** bundling all 4 `VInner4`
soundness modules (`Lvm6Inner4Phases`, `Lvm6Inner4Link4Sound`, `Lvm6Inner4SpD8Sound`,
`Lvm6Inner4Ty2Sound`), with ZERO `sorry`, ZERO `axiom`, standard axioms ONLY, and ZERO
legacy 3-level imports (`PT-28` Scalpels #1 & #2)! -/
theorem b3_4a_all_verified :
    -- Module 1 (`Lvm6Inner4Phases`): 3-mode `FInner4` refinement to ideal `progInner4`
    (∀ (Φ : Phases.Inner4Phases) (fLeaf : Hdr4 → Phases.VF4 Bool) (fPure : Bool → Hdr4 → Phases.VF4 Bool),
      (∀ x, Phases.Twin4 Eq (Phases.progInner4 Φ 0 x) (fLeaf x)) →
      (∀ x, Phases.Twin4 Eq (Phases.progInner4 Φ 1 x) (fPure false x)) →
      (∀ x, Phases.Twin4 Eq (Phases.progInner4 Φ 2 x) (fPure true x)) →
      ∀ (L : RecursionFast.Log) (vk c : RecursionFast.Digest) (π : RecursionFast.Proof),
        ¬ FullBad4 L →
        (VInner4Fast (guardGate4 (Phases.FInner4 fLeaf fPure)) vk c π).runLog L = some true →
        Asm.StaticOkLeaf4 ∧ Asm.StaticOkPure4 ∧
        Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true ∧
        hdrOkWith4 RecursionFast.leafStmt RecursionFast.nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
        (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
        ∃ nsFin, Phases.Acc4Bound L π nsFin ∧ π.size ≤ nsFin.off ∧
          Lvm6.V.replay (Phases.progInner4 Φ (Lvm.u64At π 8) (Phases.hdr4OfProof π))
            (Phases.valsOfNV4 π nsFin.acc) = true) ∧
    -- Module 2 (`Lvm6Inner4Link4Sound`): 4-ary `128 B` node reconstruction + `plans4_hdr_entries` + `ChildOk4` -> `accWith`
    (2 ≤ planLeaf4_t8.length ∧ planLeaf4_t8.getD 0 default = ⟨.q0, 7⟩ ∧
      planLeaf4_t8.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ ∧
      2 ≤ planPure4_t7.length ∧ planPure4_t7.getD 0 default = ⟨.q0, 7⟩ ∧
      planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩) ∧
    (∀ (F : ByteArray → List NV4 → Bool) (P : List Lvm6.Q.PE6) (isPure : Bool)
        (vk c : RecursionFast.Digest) (tr : RecursionFast.Trace) (σ : RecursionFast.Sig),
      Link4.ChildOk4 F P isPure vk c tr σ →
      Lvm.T.accWith vk ⟨Link4.reassemble4 P tr, tr, σ⟩
        (fun _ => VInner4Fast F vk c (Link4.reassemble4 P tr)) = true) ∧
    -- Module 3 (`Lvm6Inner4SpD8Sound`): `S = 3, D = 8` + 2-half `ksLinkG6_2` `SGoodInner4` doom soundness + noCommit
    (∀ isB2 : Bool,
      Lvm6.DoomSpec (SpD8.spongePhaseInner4 isB2) (SpD8.SGoodInner4 isB2)
        (fun out q ↦ SpD8.SpongeClaimsD8 12 25 (SpD8.spOf4 q) (SpD8.yOf4 q) out.1 ∧
          SpD8.KsClaimsInner4 (SpD8.spOf4 q) (fun i l ↦ SpD8.yOf4 q l i) (SpD8.mOf4 q) (SpD8.xOf4 q)
            (out.2.kchal.drop 12) out.2.shift out.2.vals)) ∧
    (∀ isB2 : Bool, Lvm6.Stmt.noCommit (SpD8.spongePhaseInner4 isB2)) ∧
    -- Module 4 (`Lvm6Inner4Ty2Sound`): 2-child `ty6_2` + 44-var `Φ_both` accumulator doom soundness
    (Asm.StaticOkLeaf4 → Asm.StaticOkPure4 →
      ∀ (isB2 : Bool) (c' h vk : RecursionFast.Digest) (accWords : List Lvm.FK)
        (virtFn : List LeanVM.Parameters.E2 → LeanVM.Parameters.E2)
        (aIn : List LeanVM.Parameters.E2) (yIn : LeanVM.Parameters.E2),
      aIn.length = Ty2.phiVarsBoth →
      Lvm6.DoomSpec
        (Ty2.ty2Inner4Prog Asm.tiPure4.Q Asm.tiPure4.lay Asm.tiLeaf4.Q Asm.tiLeaf4.lay isB2 virtFn aIn yIn)
        (Ty2.TGoodPure4 isB2 c' h vk accWords aIn yIn)
        (fun out q ↦ Ty2.Ty2ClaimsAt virtFn out (Ty2.viewInner4At Asm.layLeaf4 Asm.layPure4 isB2 c' h vk accWords q))) :=
  ⟨fun _ _ _ hL hS2 hR _ _ _ _ hb hacc ↦ Phases.VInner4Fast_refines hL hS2 hR hb hacc,
   Link4.plans4_hdr_entries,
   fun _ _ _ _ _ _ _ h ↦ Link4.accWith_VInner4Fast_of_childOk4 h,
   fun isB2 ↦ SpD8.spongePhaseInner4_doomSpec isB2,
   fun isB2 ↦ SpD8.spongePhaseInner4_noCommit isB2,
   fun hSL hSP isB2 c' h vk accWords virtFn aIn yIn ha ↦
     Ty2.ty2Inner4_doomSpec hSL hSP isB2 c' h vk accWords virtFn aIn yIn ha⟩

end Lvm6.Inner4Ary
