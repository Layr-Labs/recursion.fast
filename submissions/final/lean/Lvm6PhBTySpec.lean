-- Shape B typed phase composed (`M = 22`, zero Hotwire, zero mini-bus, zero relayout, direct `S_flat` region total):
-- zerocheck over Q2 -> wiring over Q2 -> 3-claim check `accProgB` -> deferred wiring check -> single region total.
import Lvm6PhBTyCheck
import Lvm6Fold3
import Lvm6NodeBView

/-!
# The typed phase of shape B (`typedSpecInB`, `M = 22`, zero Hotwire)

Candidates are pairs `q : Column 22 × Column 16` at `LB = ⟨22, 16⟩` (the B stack is `q.1`). Copy `t`'s P17 pair is
`pOfB t q = toPair (viewB t (sOfB q))`.

* `typedProgB`: zero → `wireSumQ2` → `accProgB` (returns `y_B`) → `require (fin = wGE γ vs · (Σ rv + virt(y_B)))`.
* **`TGoodB`**: both copies' wiring relations (`∀ t < 2, WiringRelE …`).
* **`typedSpecInB`**: from doom of "`TGoodB`, `R`, and `acc_A` true" to doom of "the region total holds and `R`".
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa wGE virtE regSumT zwE mleYE PhiQE phiVarsE matMleE
  mleZ_zOfE L6 toPair WiringRelE)
open Lvm6.Q2 (entsQ2 facQ2)
open Finset
open scoped ENNReal

/-- Shape B's layout `⟨22, 16⟩`: `C_main` = the B stack (`2^22` words), `C_rec` 16 variables. -/
abbrev LB : Lvm.M3.Lay := ⟨22, 16⟩

/-- The B stack of a candidate. -/
def sOfB (q : Column 22 × Column 16) : Lvm6.Stack := fun n ↦ q.1.values.getD n 0

/-- Copy `t`'s P17 pair (through `viewB t`). -/
def pOfB (t : ℕ) (q : Column 22 × Column 16) : Column 22 × Column 16 := toPair (NodeB.viewB t (sOfB q))

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)

/-- Copy `t`'s public words (copy B's at the honest `y_B = Φ_Q(p_B)`). -/
def pwOfB (pB : List E2) (t : ℕ) : ℕ → FK := if t = 0 then pwA else pwB (PhiQE Ti.Q Ti.lay pB)

/-- **Copy `t`'s typed words** on a candidate. -/
def zzB (pB : List E2) (q : Column 22 × Column 16) (t : ℕ) : ℕ → FK :=
  Ti.zOf L6 (pwOfB Ti pwA pwB pB t) (pOfB t q).1 (pOfB t q).2

/-- The copy weight `eq([t_y], t)`. -/
def cB (ty : E2) (t : ℕ) : E2 := eqAtF [ty] t

/-- The executable part of `z̃₂` with copy B's PUB at `y`. -/
def virtB (ry : List E2) (ty y : E2) : E2 := cB ty 0 * virtE Ti pwA ry + cB ty 1 * virtE Ti (pwB y) ry

/-- The additive `W = h42` bit-plane contribution to the wiring equation at `(r_y, t_y)`. -/
def wBitEval (ry : List E2) (ty : E2) (ws : List E2) : E2 :=
  ∑ t ∈ range 2, cB ty t * ∑ idx ∈ range 8, eqAtF (ry.drop 16) (NodeB.wHalfs.getD idx 0) * ws.getD (8 * t + idx) 0

/-- What the typed phase of shape B hands on: `r_y ‖ t_y` (22), the algebraically recovered region total (`[rv0]`),
and the 16 `W = h42` bit-plane evaluations (`E(16)`). -/
structure OutB where
  /-- The wiring point `r_y ‖ t_y` (22 coordinates). -/
  ry2 : List E2
  /-- The algebraically recovered sum of the four non-`W` regions (`com`, `S_flat`, `σ′`, `KS`). -/
  rv : List E2
  /-- The 16 claimed `W = h42` bit-plane evaluations at `r_y[0..16]`. -/
  wSlices : List E2

/-- **The typed phase of shape B (43L, `W = h42`, algebraic `rv` recovery)**:
zerocheck over `Q2`, wiring over `Q2` (`E(4)` + `E(16)`), 3-claim accumulator check `accProgB`,
algebraic `rv` recovery with retained wiring guard `fin = d * (rv0 + wEval + virt)`. -/
noncomputable def typedProgB (acc : List E2 × E2) (pB : List E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦
    wireSumQ2 z.2 >>= fun w ↦
      Fold3.accProgB Ti.Q Ti.lay (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
          (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 >>= fun yB ↦
        let d := wGE w.1 w.2.2.1
        let ry := w.2.1.1.take yVars
        let ty := w.2.1.1.getD yVars 0
        let virt := virtB Ti pwA pwB ry ty yB
        let wEval := wBitEval ry ty w.2.2.2
        let rv0 := w.2.1.2 * d⁻¹ + virt + wEval
        VerifierProgram.require (w.2.1.2 = d * (rv0 + wEval + virt)) >>= fun _ ↦
          pure ⟨w.2.1.1, [rv0], w.2.2.2⟩

/-! ## The relation and the conclusion -/

/-- **Shape B's typed relation** on a candidate: both copies' wiring relations. -/
def TGoodB (pB : List E2) (q : Column 22 × Column 16) : Prop :=
  ∀ t < 2, WiringRelE Ti.Q Ti.lay (zzB Ti pwA pwB pB q t)

variable (acc : List E2 × E2) (pB : List E2)

/-- `acc_A` holds at `Φ_Q`. -/
def AccOkA : Prop := PhiQE Ti.Q Ti.lay acc.1 = acc.2

/-- The region sum of source `s`, split by the copy bit. -/
def regB (s : YSrc) (ry : List E2) (ty : E2) (q : Column 22 × Column 16) : E2 :=
  cB ty 0 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 0)) ry +
    cB ty 1 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 1)) ry

/-- The wiring equation uses this exact sum of committed sources (non-`W` region sum + `W = h42` planes). -/
def RegsB (ry : List E2) (ty : E2) (rv wSlices : List E2) (q : Column 22 × Column 16) : Prop :=
  sumF rv + wBitEval ry ty wSlices = regB Ti pwA pwB pB .com ry ty q + regB Ti pwA pwB pB .sflat ry ty q +
    regB Ti pwA pwB pB .sigma ry ty q + regB Ti pwA pwB pB .ks ry ty q

/-- The committed region total + `W = h42` bit-plane contribution holds. -/
def OutTrueB (out : OutB) (q : Column 22 × Column 16) : Prop :=
  RegsB Ti pwA pwB pB (out.ry2.take yVars) (out.ry2.getD yVars 0) out.rv out.wSlices q

/-- **The typed errors of shape B (zero Hotwire)**: `tau`, `zero`, `gamma`, `wire`, `kappa`. -/
structure TErrsB (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  kappa : errG gKappa 1 ≤ εmax
  tLe : T ≤ εmax

/-! ## Algebra -/

theorem split_take_getD (l : List E2) (n : ℕ) (h : l.length = n + 1) : l = l.take n ++ [l.getD n 0] := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop n l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **The deferred check's value is the end claim's** when the matrix values and region total + `W` planes are true. -/
theorem endValue_B (hTi : Ti.Ok) (γ : E2) (rx ry : List E2) (tx ty y : E2) (vs rv wSlices : List E2)
    (hry : ry.length = yVars)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])))
    (q : Column 22 × Column 16) (hR : RegsB Ti pwA pwB pB ry ty rv wSlices q) (hy : y = PhiQE Ti.Q Ti.lay pB) :
    wireGES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 (zwE (z2 (zzB Ti pwA pwB pB q))) γ (rx ++ [tx]) (ry ++ [ty]) =
      wGE γ vs * (sumF rv + wBitEval ry ty wSlices + virtB Ti pwA pwB ry ty y) := by
  rw [wireCheckQ2 Ti.Q Ti.lay hTi.1 _ γ rx ry vs tx ty hry hV]
  congr 1
  have e0 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 0) hTi (pOfB 0 q).1 (pOfB 0 q).2 hry
  have e1 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 1) hTi (pOfB 1 q).1 (pOfB 1 q).2 hry
  have p0 : pwOfB Ti pwA pwB pB 0 = pwA := if_pos rfl
  have p1 : pwOfB Ti pwA pwB pB 1 = pwB (PhiQE Ti.Q Ti.lay pB) := if_neg one_ne_zero
  unfold RegsB at hR
  unfold zzB
  rw [e0, e1, hR]
  unfold regB virtB cB
  simp only [zzB]
  rw [hy]
  conv_lhs => rw [p0, p1]
  conv_rhs => rw [p0, p1]
  ring

/-! ## The composed spec -/

section Spec

variable {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 22 × Column 16 → Prop)

theorem matMleES_of_goodB (hTi : Ti.Ok) (rx ry vs : List E2) (tx ty yA : E2) (a : List E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars)
    (hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) yA a (rx ++ ry) vs) :
    ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) := by
  intro o ho
  have h0 := hg.2 o (by simp only [Ty.selBitsE]; omega)
  rw [Fold3.deltaB, sub_eq_zero] at h0
  rw [h0, matMleES_Q2 Ti.Q Ti.lay hTi.1 o rx ry tx ty hrx hry]

open Classical in
/-- **The typed phase of shape B on a fixed candidate set (zero Hotwire).** -/
noncomputable def typedSpecInB (S : Set (Column 22 × Column 16)) (hS : S.ncard ≤ L₀)
    (hTi : Ti.Ok) (_hacc : acc.1.length = phiVarsE) (_hpB : pB.length = phiVarsE)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti pwA pwB acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti pwA pwB pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ out.ry2.length = yVars + 1 ∧ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 0 := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  unfold typedProgB
  refine ((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB)
      (fun q ↦ R q ∧ AccOkA Ti acc) hst hcard herr.tau herr.zero zero_le).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hTi.1 _ hq.1 t ht,
      hq.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine ((wireSumSpecQ2 (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB)
      (fun q ↦ R q ∧ AccOkA Ti acc) hst hcard hTi.1 herr.gamma herr.wire zero_le z.1 z.2).mono
    (fun _ hp ↦ ⟨hz'.1, hz'.2, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  set ry := w.2.1.1.take yVars with hry_def
  set ty := w.2.1.1.getD yVars 0 with hty_def
  set rx := z.1.take xVars with hrx_def
  set tx := z.1.getD xVars 0 with htx_def
  have hryl : ry.length = yVars := by rw [hry_def, List.length_take, hw'.1]; omega
  have hrxl : rx.length = xVars := by rw [hrx_def, List.length_take, hz'.1]; exact Nat.min_eq_left (Nat.le_succ _)
  let d := wGE w.1 w.2.2.1
  let wEval := wBitEval ry ty w.2.2.2
  let rvOf : E2 → E2 := fun y ↦ w.2.1.2 * d⁻¹ + virtB Ti pwA pwB ry ty y + wEval
  let wireV : E2 → E2 := fun y ↦ d * (rvOf y + wEval + virtB Ti pwA pwB ry ty y)
  let M : E2 → List Ev → Prop := fun y h ↦
    w.2.1.2 = wireV y → Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB ⟨w.2.1.1, [rvOf y], w.2.2.2⟩ q ∧ R q) h
  have hM : ∀ y h₀ l, M y h₀ → M y (h₀ ++ l) := fun _ _ _ hm hc ↦ hm hc
  refine ((Fold3.accSpecB (Q := Ti.Q) (lay := Ti.lay) (F := facQ2 tx ty) (yA := acc.2) (a := acc.1) (pB := pB)
      (rxy := rx ++ ry) (vs := w.2.2.1) hw'.2.1 M hM herr.kappa).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun yB ↦ ?_
  · by_cases hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) acc.2 acc.1 (rx ++ ry) w.2.2.1
    · refine .inr fun hreq ↦ Doomed.mono hp.2.2.2 fun q ⟨hR, hRq⟩ ↦ ⟨?_, hRq, hg.1⟩
      unfold WireEndQ2
      rw [hreq, split_take_getD z.1 xVars hz'.1, split_take_getD w.2.1.1 yVars hw'.1]
      have hrv : rvOf (PhiQE Ti.Q Ti.lay pB) = sumF [rvOf (PhiQE Ti.Q Ti.lay pB)] := by simp [sumF]
      change wireV (PhiQE Ti.Q Ti.lay pB) = _
      dsimp only [wireV, d, wEval]
      rw [hrv]
      exact (endValue_B Ti pwA pwB pB hTi w.1 rx ry tx ty _ w.2.2.1 [rvOf (PhiQE Ti.Q Ti.lay pB)] w.2.2.2 hryl
        (matMleES_of_goodB Ti hTi rx ry w.2.2.1 tx ty acc.2 acc.1 hrxl hryl hg) q hR rfl).symm
    · exact .inl hg
  refine (Spec.require (Pre := M yB)
    (Post := fun _ h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB ⟨w.2.1.1, [rvOf yB], w.2.2.2⟩ q ∧ R q) h)
    fun _ hm hc ↦ hm hc).bind' fun _ ↦
    (Spec.ret (Post := fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h)
      (⟨w.2.1.1, [rvOf yB], w.2.2.2⟩ : OutB)).mono
      (fun _ hp ↦ ⟨hw'.1, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The typed phase of shape B, generic in the candidate sets.** -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 22 × Column 16)) (G : List Ev → Prop)
    (hTi : Ti.Ok) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hc : ∀ h, (C h).ncard ≤ L₀)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti pwA pwB acc pB)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti pwA pwB pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ out.ry2.length = yVars + 1 ∧ Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 0 :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 22 × Column 16) // S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti pwA pwB acc pB R S.1 S.2 hTi hacc hpB herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
