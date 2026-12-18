-- New for H6 (shape B): the typed phase of shape B composed (SPEC-B v1 §3.3–3.4): the zerocheck, the wiring
-- sumcheck and the relayout over Q2 = Q ⊕ Q, the three-claim fold (`accProgB`, y_B = h₁(1)), the deferred wiring
-- check with copy B's PUB at y_B, the doubled mini-bus at depth 13. Each copy's typed words are read through the
-- P17 view of the B stack (`viewB t`), so the conclusions are P17's objects per copy.
import Lvm6PhBTyCheck
import Lvm6PhBTyRelay
import Lvm6Fold3
import Lvm6PhBMb
import Lvm6NodeBView

/-!
# The typed phase of shape B: `typedSpecInB`

Candidates are pairs `q : Column 23 × Column 18` at `LB = ⟨23, 18⟩` (the B stack is `q.1`; the mini-bus reads
only `C_main`). Copy `t`'s P17 pair is `pOfB t q = toPair (viewB t (sOfB q))`; its typed words `zzB t q` are
`Ti.zOf L6 (pw t) (pOfB t q)` with copy A's public words `pwA` and copy B's `pwB (Φ_Q(p_B))` (the honest `y_B`).

* `typedProgB`: zero → wireSum → relay (`E(2)`) → `accProgB` (returns `y_B`) → the deferred check
  `rf = wGE γ vs · (Σ rv + Σ_t eq(t_y, t)·virtE (pw_t y_B))` → `miniBusLProgB`.
* **`typedSpecInB`**: on a fixed candidate set, from doom of "both copies' wiring relations, the doubled mini-bus
  relation, `R`, and `acc_A` true" to doom of "the relayout values, the region values (split by `t_y`), the mini-bus
  claims hold, and `R`".

The deferred check: all its inputs but `y_B` are known after the wiring sumcheck, so on `G` (the matrix values true,
the check true at `Φ_Q(p_B)`, `acc_A` true) the wiring doom becomes doom of the region values before the relayout;
the fold carries `M y h := check(y) → Doomed …` (`accSpecB`'s carried family), and off `G` either the fold's
`¬GoodB` or `M (Φ_Q p_B)` holds vacuously.
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa gT wGE virtE regSumT zwE mleYE PhiQE phiVarsE matMleE
  relayRounds relayGE recE mleZ_zOfE relay_trueE L6 toPair WiringRelE)
open Lvm6.Q2 (entsQ2 facQ2)
open Lvm6.Mb (ClaimE gLam gRd gY gYl)
open Lvm6.MbB (miniBusLProgB miniDepthB gABB MiniSpecL6StmtB)
open Lvm.M3 (Tab inst KeysOk AllSc LayOk FixOk)
open Finset
open scoped ENNReal

/-- Shape B's mini-bus layout: `C_main` = the B stack (`2^23` words); `C_rec` is unused by the tables. -/
abbrev LB : Lvm.M3.Lay := ⟨23, 18⟩

/-- The B stack of a candidate. -/
def sOfB (q : Column 23 × Column 18) : Lvm6.Stack := fun n ↦ q.1.values.getD n 0

/-- Copy `t`'s P17 pair (through `viewB t`). -/
def pOfB (t : ℕ) (q : Column 23 × Column 18) : Column 24 × Column 18 := toPair (NodeB.viewB t (sOfB q))

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)

/-- Copy `t`'s public words (copy B's at the honest `y_B = Φ_Q(p_B)`). -/
def pwOfB (pB : List E2) (t : ℕ) : ℕ → FK := if t = 0 then pwA else pwB (PhiQE Ti.Q Ti.lay pB)

/-- **Copy `t`'s typed words** on a candidate. -/
def zzB (pB : List E2) (q : Column 23 × Column 18) (t : ℕ) : ℕ → FK :=
  Ti.zOf L6 (pwOfB Ti pwA pwB pB t) (pOfB t q).1 (pOfB t q).2

/-- The copy weight `eq([t_y], t)`. -/
def cB (ty : E2) (t : ℕ) : E2 := eqAtF [ty] t

/-- The executable part of `z̃₂` with copy B's PUB at `y`. -/
def virtB (ry : List E2) (ty y : E2) : E2 := cB ty 0 * virtE Ti pwA ry + cB ty 1 * virtE Ti (pwB y) ry

/-- What the typed phase of shape B hands on: `r_y ‖ t_y` (22), the four region values, the relayout's point and
`S_A(r), S_B(r)`, the mini-bus claims. -/
structure OutB where
  ry2 : List E2
  rv : List E2
  r : List E2 × List E2
  cl : List ClaimE

/-- **The typed phase of shape B** (SPEC-B §3.3–3.4). -/
noncomputable def typedProgB (tabs : List Tab) (acc : List E2 × E2) (pB : List E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦ wireSumQ2 z.2 >>= fun w ↦
    relayProgQ2 Ti (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) (w.2.2.2.getD 1 0) >>= fun r ↦
      Fold3.accProgB Ti.Q Ti.lay (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
          (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 >>= fun yB ↦
        VerifierProgram.require (w.2.1.2 = wGE w.1 w.2.2.1 * (sumF w.2.2.2 +
          virtB Ti pwA pwB (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) >>= fun _ ↦
          miniBusLProgB LB tabs >>= fun cl ↦ pure ⟨w.2.1.1, w.2.2.2, r, cl⟩

/-! ## The relation and the conclusion -/

variable (tabs : List Tab) (hτL : ∀ t ∈ tabs, t.τ ≤ LB.μ) (acc : List E2 × E2) (pB : List E2)

/-- The doubled mini-bus relation on a candidate. -/
def M3B (q : Column 23 × Column 18) : Prop := M3Holds (inst LB tabs hτL) () (Lvm6.Mb.stackOf LB q.1 q.2)

/-- **Shape B's typed relation** on a candidate: both copies' wiring relations and the doubled mini-bus. -/
def TGoodB (q : Column 23 × Column 18) : Prop :=
  (∀ t < 2, WiringRelE Ti.Q Ti.lay (zzB Ti pwA pwB pB q t)) ∧ M3B tabs hτL q

/-- `acc_A` holds at `Φ_Q`. -/
def AccOkA : Prop := PhiQE Ti.Q Ti.lay acc.1 = acc.2

/-- The region sum of source `s`, split by the copy bit. -/
def regB (s : YSrc) (ry : List E2) (ty : E2) (q : Column 23 × Column 18) : E2 :=
  cB ty 0 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 0)) ry +
    cB ty 1 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 1)) ry

/-- The four region values are true (split by `t_y`). -/
def RegsB (ry : List E2) (ty : E2) (rv : List E2) (q : Column 23 × Column 18) : Prop :=
  rv.getD 0 0 = regB Ti pwA pwB pB .com ry ty q ∧ rv.getD 1 0 = regB Ti pwA pwB pB .sflat ry ty q ∧
    rv.getD 2 0 = regB Ti pwA pwB pB .sigma ry ty q ∧ rv.getD 3 0 = regB Ti pwA pwB pB .ks ry ty q

/-- **What the typed phase's output means** on a candidate: the relayout values are copy `t`'s `C_rec` at `r`, the
committed, `σ′` and `KS` region values are true (split by `t_y`), the mini-bus claims hold. -/
def OutTrueB (out : OutB) (q : Column 23 × Column 18) : Prop :=
  out.r.2.getD 0 0 = mleR out.r.1 (recE (pOfB 0 q).2) ∧ out.r.2.getD 1 0 = mleR out.r.1 (recE (pOfB 1 q).2) ∧
    out.rv.getD 0 0 = regB Ti pwA pwB pB .com (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 2 0 = regB Ti pwA pwB pB .sigma (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 3 0 = regB Ti pwA pwB pB .ks (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    ∀ c ∈ out.cl, ClaimE.Holds LB.nuMain c q.1

/-- The typed errors of shape B (P17's with the fingerprint at `G(17)`, `4·2^13`). -/
structure TErrsB (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  kappa : errG gKappa 1 ≤ εmax
  t : errG gT phiVarsE ≤ εmax
  ab : (L₀ : ℝ≥0∞) * errG gABB (4 * 2 ^ miniDepthB) + T ≤ εmax
  lam : (L₀ : ℝ≥0∞) * errG gLam 2 + T ≤ εmax
  rd : (L₀ : ℝ≥0∞) * errG gRd 5 + T ≤ εmax
  y : (L₀ : ℝ≥0∞) * errG gY 2 + T ≤ εmax
  yl : (L₀ : ℝ≥0∞) * errG gYl 4 + T ≤ εmax

/-! ## Algebra -/

theorem sumF_four (rv : List E2) (h : rv.length = 4) :
    sumF rv = rv.getD 0 0 + rv.getD 1 0 + rv.getD 2 0 + rv.getD 3 0 := by
  match rv, h with
  | [a, b, c, d], _ => simp [sumF]

theorem split_take_getD (l : List E2) (n : ℕ) (h : l.length = n + 1) : l = l.take n ++ [l.getD n 0] := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop n l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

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

/-! ## The composed spec -/

section Spec

variable {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 23 × Column 18 → Prop)

/-- The carried predicate before the zerocheck. -/
def A0B (q : Column 23 × Column 18) : Prop := M3B tabs hτL q ∧ R q ∧ AccOkA Ti acc

/-- Carried through the mini-bus: the relayout values, the three region values, `R`. -/
def aRmB (ry2 rv : List E2) (r : List E2 × List E2) (q : Column 23 × Column 18) : Prop :=
  (r.2.getD 0 0 = mleR r.1 (recE (pOfB 0 q).2) ∧ r.2.getD 1 0 = mleR r.1 (recE (pOfB 1 q).2) ∧
    rv.getD 0 0 = regB Ti pwA pwB pB .com (ry2.take yVars) (ry2.getD yVars 0) q ∧
    rv.getD 2 0 = regB Ti pwA pwB pB .sigma (ry2.take yVars) (ry2.getD yVars 0) q ∧
    rv.getD 3 0 = regB Ti pwA pwB pB .ks (ry2.take yVars) (ry2.getD yVars 0) q) ∧ R q

theorem matMleES_of_goodB (hTi : Ti.Ok) (rx ry vs : List E2) (tx ty yA : E2) (a : List E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars)
    (hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) yA a (rx ++ ry) vs) :
    ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) := by
  intro o ho
  have h0 := hg.2 o (by simp only [Ty.selBitsE]; omega)
  rw [Fold3.deltaB, sub_eq_zero] at h0
  rw [h0, matMleES_Q2 Ti.Q Ti.lay hTi.1 o rx ry tx ty hrx hry]

open Classical in
/-- **The typed phase of shape B on a fixed candidate set.** -/
noncomputable def typedSpecInB (S : Set (Column 23 × Column 18)) (hS : S.ncard ≤ L₀) (hfin : S.Finite)
    (hTi : Ti.Ok) (hmaps : Ti.MapsFit L6) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hsc : AllSc tabs) (hlay : LayOk LB tabs) (hkey : KeysOk tabs) (hfix : FixOk tabs)
    (hlin : Lvm6.Mb.mbLinB6 tabs = true) (hμ : (inst LB tabs hτL).μBus = miniDepthB) (hε : εmax < 1)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti pwA pwB tabs hτL pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 T := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  have hJ : ∀ {α : Type} (p : VerifierProgram α) (h₀ l : List Ev), p.Reach h₀ l →
      (∃ W, firstWord h₀ = some W) → ∃ W, firstWord (h₀ ++ l) = some W :=
    fun _ _ l _ ⟨W, hW⟩ ↦ ⟨W, firstWord_append hW l⟩
  unfold typedProgB
  refine (((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB) (A0B Ti tabs hτL acc R)
      hst hcard herr.tau herr.zero zero_le).frame _ (hJ _)).mono
    (fun _ hp ↦ ⟨Doomed.mono hp.2 fun q hq ↦ ⟨⟨fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hTi.1 _ hq.1 t ht,
      hq.2.1⟩, hq.2.2.1, hq.2.2.2⟩, hp.1⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1.1, hp.1.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine (((wireSumSpecQ2 (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB) (A0B Ti tabs hτL acc R)
      hst hcard hTi.1 herr.gamma herr.wire zero_le z.1 z.2).frame _ (hJ _)).mono
    (fun _ hp ↦ ⟨⟨hz'.1, hz'.2, hp.1.2.2⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  -- the names of the deferred check
  set ry := w.2.1.1.take yVars with hry_def
  set ty := w.2.1.1.getD yVars 0 with hty_def
  set rx := z.1.take xVars with hrx_def
  set tx := z.1.getD xVars 0 with htx_def
  have hryl : ry.length = yVars := by rw [hry_def, List.length_take, hw'.1]; omega
  have hrxl : rx.length = xVars := by rw [hrx_def, List.length_take, hz'.1]; exact Nat.min_eq_left (Nat.le_succ _)
  have hsplitY : w.2.1.1 = ry ++ [ty] := split_take_getD _ _ hw'.1
  have hsplitX : z.1 = rx ++ [tx] := split_take_getD _ _ hz'.1
  set G : Prop := (∀ o < 4, w.2.2.1.getD o 0 =
      matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty]))) ∧
    w.2.1.2 = wGE w.1 w.2.2.1 * (sumF w.2.2.2 + virtB Ti pwA pwB ry ty (PhiQE Ti.Q Ti.lay pB)) ∧
    AccOkA Ti acc with hG_def
  -- the relayout, carrying the region values on `G`
  have hrel : Spec (relayProgQ2 Ti ry ty (w.2.2.2.getD 1 0))
      (fun h ↦ (w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.length = 4 ∧
        Doomed (fun _ ↦ S) (fun q ↦ WireEndQ2 Ti.Q Ti.lay (zzB Ti pwA pwB pB) w.1 z.1 w.2.1.1 w.2.1.2 q ∧
          A0B Ti tabs hτL acc R q) h) ∧ ∃ W, firstWord h = some W)
      (fun r h ↦ (r.1.length = relayRounds ∧ r.2.length = 2 ∧ (G → Doomed (fun _ ↦ S) (fun q ↦
        M3B tabs hτL q ∧ aRmB Ti pwA pwB pB R w.2.1.1 w.2.2.2 r q) h)) ∧ ∃ W, firstWord h = some W)
      εmax 0 0 := by
    by_cases hG : G
    · refine ((relaySpecQ2 (C := fun _ ↦ S) hst hcard Ti ry ty (w.2.2.2.getD 1 0)
          (fun q t ↦ recE (pOfB t q).2)
          (fun q t ↦ regSumT Ti (· == .sflat) (zwE (zzB Ti pwA pwB pB q t)) ry)
          (fun q t ↦ relay_trueE Ti L6 (pwOfB Ti pwA pwB pB t) hTi hmaps (pOfB t q).1 (pOfB t q).2 ry)
          herr.wire (Tf := 0) zero_le
          (fun q ↦ (w.2.2.2.getD 0 0 = regB Ti pwA pwB pB .com ry ty q ∧
            w.2.2.2.getD 2 0 = regB Ti pwA pwB pB .sigma ry ty q ∧
            w.2.2.2.getD 3 0 = regB Ti pwA pwB pB .ks ry ty q) ∧ M3B tabs hτL q ∧ R q)).frame _ (hJ _)).mono
        (fun _ hp ↦ ⟨Doomed.mono hp.1.2.2.2 fun q hq ↦ ⟨?_, hq.2.2.1, hq.2.2.2, hG.2.2⟩, hp.2⟩)
        (fun _ _ hp ↦ ⟨⟨hp.1.1, hp.1.2.1, fun _ ↦ Doomed.mono hp.1.2.2 fun q hq ↦
          ⟨hq.2.1.1, hq.2.1.2.1, ⟨hq.2.1.2.2.1, hq.2.1.2.2.2.1, hq.2.1.2.2.2.2⟩, hq.1, hq.2.2⟩⟩, hp.2⟩)
        le_rfl le_rfl le_rfl
      have hRg : RegsB Ti pwA pwB pB ry ty w.2.2.2 q :=
        ⟨hq.2.1.1, hq.1, hq.2.1.2.1, hq.2.1.2.2⟩
      show w.2.1.2 = _
      rw [hsplitX, hsplitY, endValue_B Ti pwA pwB pB hTi w.1 rx ry tx ty _ w.2.2.1 w.2.2.2 hryl hw'.2.2 hG.1 q
        hRg rfl]
      exact hG.2.1
    · refine ((relaySpecQ2 (C := fun _ ↦ S) hst hcard Ti ry ty (w.2.2.2.getD 1 0)
          (fun q t ↦ recE (pOfB t q).2)
          (fun q t ↦ regSumT Ti (· == .sflat) (zwE (zzB Ti pwA pwB pB q t)) ry)
          (fun q t ↦ relay_trueE Ti L6 (pwOfB Ti pwA pwB pB t) hTi hmaps (pOfB t q).1 (pOfB t q).2 ry)
          herr.wire (Tf := 0) zero_le (fun _ ↦ False)).frame _ (hJ _)).mono
        (fun _ hp ↦ ⟨fun q _ hq ↦ hq.2, hp.2⟩)
        (fun _ _ hp ↦ ⟨⟨hp.1.1, hp.1.2.1, fun h ↦ absurd h hG⟩, hp.2⟩) le_rfl le_rfl le_rfl
  refine (hrel.mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
  -- the fold, carrying `M y h := check(y) → doom`
  let M : E2 → List Ev → Prop := fun y h ↦
    w.2.1.2 = wGE w.1 w.2.2.1 * (sumF w.2.2.2 + virtB Ti pwA pwB ry ty y) →
      Doomed (fun _ ↦ S) (fun q ↦ M3B tabs hτL q ∧ aRmB Ti pwA pwB pB R w.2.1.1 w.2.2.2 r q) h
  have hM : ∀ y h₀ l, M y h₀ → M y (h₀ ++ l) := fun _ _ _ hm hc ↦ hm hc
  refine (((Fold3.accSpecB (Q := Ti.Q) (lay := Ti.lay) (F := facQ2 tx ty) (yA := acc.2) (a := acc.1) (pB := pB)
      (rxy := rx ++ ry) (vs := w.2.2.1) hacc hpB
      (by rw [List.length_append, hrxl, hryl]) hw'.2.1 M hM herr.kappa herr.t).frame _ (hJ _)).mono
    (fun _ hp ↦ ⟨?_, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl).bind' fun yB ↦ ?_
  · by_cases hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) acc.2 acc.1 (rx ++ ry) w.2.2.1
    · refine .inr fun hc ↦ hp.1.2.2 ⟨matMleES_of_goodB Ti hTi rx ry w.2.2.1 tx ty acc.2 acc.1 hrxl hryl hg, hc,
        hg.1⟩
    · exact .inl hg
  refine (Spec.require (Pre := fun h ↦ M yB h ∧ ∃ W, firstWord h = some W)
      (Post := fun _ h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ M3B tabs hτL q ∧ aRmB Ti pwA pwB pB R w.2.1.1 w.2.2.2 r q) h)
      (εmax := εmax) (T := 0) fun _ hp hc ↦ ⟨hp.2, hp.1 hc⟩).bind' fun _ ↦ ?_
  refine ((Classical.choice (MbB.miniSpecL6B LB tabs hτL S (aRmB Ti pwA pwB pB R w.2.1.1 w.2.2.2 r) hfin hS
      hsc hlay hkey hfix hlin hμ hε herr.ab herr.lam herr.rd herr.y herr.yl)).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun cl ↦ ?_
  exact (Spec.ret (Post := fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h)
      (⟨w.2.1.1, w.2.2.2, r, cl⟩ : OutB)).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦
      ⟨fun c hc ↦ hq.1.2.2.2.2.2 c hc,
        ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1⟩, hq.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

/-- **The typed phase of shape B, generic in the candidate sets** (glued, as `typedSpecGE`). -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 23 × Column 18)) (G : List Ev → Prop)
    (hTi : Ti.Ok) (hmaps : Ti.MapsFit L6) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hsc : AllSc tabs) (hlay : LayOk LB tabs) (hkey : KeysOk tabs) (hfix : FixOk tabs)
    (hlin : Lvm6.Mb.mbLinB6 tabs = true) (hμ : (inst LB tabs hτL).μBus = miniDepthB)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hf : ∀ h, (C h).Finite) (hc : ∀ h, (C h).ncard ≤ L₀)
    (hε : εmax < 1) (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti pwA pwB tabs hτL pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 T :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 23 × Column 18) // S.Finite ∧ S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hf h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti pwA pwB tabs hτL acc pB R S.1 S.2.2 S.2.1 hTi hmaps hacc hpB hsc hlay hkey hfix hlin
        hμ hε herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
