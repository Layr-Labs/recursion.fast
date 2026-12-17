-- Shape B typed phase composed (`1-SP` `T0-3L-S6D4`: `M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words,
-- two-circuit `Φ_both` Copy 0 = `Pure4` (`Ti0`) + Copy 1 = `Leaf4` (`Ti1`), folded 21-rd wiring,
-- 24-plane `W` bit-packed in `q32[127*2^14..]`, constant `ksConstB` folded into `virtB`, direct char-2 `rv0`).
import Lvm6PhBTyWire21
import Lvm6NodeBView

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire virtE regSumT regSumW mleYE WiringRelE)
open Lvm6.Inner4Ary.Ty2 (phiBothE phiVarsBoth zViewOf4)
open Finset
open scoped ENNReal

/-- Candidate `M_32 = 21` `GF(2^32)` stack extracted from `Column 21`. -/
def qOfCol (q : Column 21) : Lvm6.Stack := fun n ↦ q.values.getD n 0

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-- Copy `t`'s typed words on a `Column 21` candidate through the unified `Pure4`-shaped `viewB`. -/
def zzB (q : Column 21) (t : ℕ) : ℕ → FK :=
  if t = 0 then zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q))
  else zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q))

/-- Constant `.ks` contribution on inactive `Y` rows (`rowMapB = none`, `zeroKeccakOut`). -/
def ksConstSumE (Ti : TInst6) (ry : List E2) : E2 :=
  regSumT Ti (· == .ks) (fun y ↦ algebraMap K E2 (NodeB.ksConstB (Ti.ksW y))) ry

/-- Total stack-independent virtual contribution weighted by `(c0, c1)` (public + `one` + `ksConstB`). -/
def virtB (ry : List E2) (c0 c1 : E2) : E2 :=
  c0 * (virtE Ti0 pwA ry + ksConstSumE Ti0 ry) +
  c1 * (virtE Ti1 pwB ry + ksConstSumE Ti1 ry)

/-- What the typed phase of shape B hands on: `r_y` (21), folded copy weights `(c0, c1)`,
the algebraically recovered non-`W`/non-const region total (`[rv0]`), and the merged `W` scalar `wEval` (`E(1)`). -/
structure OutB where
  /-- The 21-coordinate wiring point `r_y`. -/
  ry : List E2
  /-- Copy-0 (`Pure4`) folded wiring weight `eq([t_x], 0) · phiG4E(Q0, γ, r_x ++ r_y)`. -/
  c0 : E2
  /-- Copy-1 (`Leaf4`) folded wiring weight `eq([t_x], 1) · phiG4E(Q1, γ, r_x ++ r_y)`. -/
  c1 : E2
  /-- The algebraically recovered sum of the four `vB`-relocated regions (`com`, `sflat`, `sigma`, `ks`). -/
  rv : List E2
  /-- The merged `W` (24-plane) contribution claim at `(r_y, c0, c1)` (`E(1)`). -/
  wEval : E2

/-- **The Step-16 `1-SP` typed phase** (folded 21-rd `Pure4 ⊕ Leaf4`, `W` `E(1)` merged, 44-var `Φ_both` acc check). -/
noncomputable def typedProgB (acc : List E2 × E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦
    wireSumQ2B z.2 >>= fun w ↦
      accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc >>= fun _ ↦
        let rx := z.1.take xVars
        let tx := z.1.getD xVars 0
        let ry := w.2.1.1
        let c0 := eqAtF [tx] 0 * phiG4E Ti0.Q Ti0.lay w.1 (rx ++ ry)
        let c1 := eqAtF [tx] 1 * phiG4E Ti1.Q Ti1.lay w.1 (rx ++ ry)
        let virt := virtB Ti0 Ti1 pwA pwB ry c0 c1
        let wEval := w.2.2
        let rv0 := w.2.1.2 + virt + wEval
        pure ⟨ry, c0, c1, [rv0], wEval⟩

/-! ## The relation and the conclusion -/

/-- **Shape B's typed relation**: Copy 0 (`Pure4`) wiring AND Copy 1 (`Leaf4`) wiring on `viewB`. -/
def TGoodB (q : Column 21) : Prop :=
  WiringRelE Ti0.Q Ti0.lay (zzB Ti0 Ti1 pwA pwB q 0) ∧
    WiringRelE Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB q 1)

/-- The region sum of source `s`, weighted by folded copy weights `(c0, c1)` (`Ti0` + `Ti1`). -/
def regB (s : YSrc) (ry : List E2) (c0 c1 : E2) (q : Column 21) : E2 :=
  c0 * regSumT Ti0 (· == s) (Ty.zwE (zzB Ti0 Ti1 pwA pwB q 0)) ry +
    c1 * regSumT Ti1 (· == s) (Ty.zwE (zzB Ti0 Ti1 pwA pwB q 1)) ry

/-- The folded 21-round wiring equation uses this exact sum of committed sources (non-`W` + `W` + `ksConstB`). -/
def RegsB (ry : List E2) (c0 c1 : E2) (rv : List E2) (wEval : E2) (q : Column 21) : Prop :=
  sumF rv + wEval + (c0 * ksConstSumE Ti0 ry + c1 * ksConstSumE Ti1 ry) =
    regB Ti0 Ti1 pwA pwB .com ry c0 c1 q + regB Ti0 Ti1 pwA pwB .sflat ry c0 c1 q +
    regB Ti0 Ti1 pwA pwB .sigma ry c0 c1 q + regB Ti0 Ti1 pwA pwB .ks ry c0 c1 q

/-- The committed region total + `W` scalar contribution holds. -/
def OutTrueB (out : OutB) (q : Column 21) : Prop :=
  RegsB Ti0 Ti1 pwA pwB out.ry out.c0 out.c1 out.rv out.wEval q

/-- **The typed errors of shape B**: `tau`, `zero`, `gamma`, `wire`. -/
structure TErrsB (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  tLe : T ≤ εmax

/-! ## Algebra: `mleYE` of `zViewOf4` and deferred end check -/

/-- Exact region partition of `mleYE ry (zwE (zViewOf4 Ti pw q))` for any `Ti.Ok`. -/
theorem mleYE_zViewOf4 (Ti : TInst6) (pw : ℕ → FK) (hTi : Ti.Ok) (q : Lvm6.Stack)
    {ry : List E2} (hry : ry.length = yVars) :
    mleYE ry (Ty.zwE (zViewOf4 Ti pw q)) =
      regSumT Ti (· == .com) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      regSumT Ti (· == .sflat) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      regSumT Ti (· == .sigma) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      regSumT Ti (· == .ks) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      virtE Ti pw ry := by
  obtain ⟨hP, hfit⟩ := Ty.yregs_pairwise Ti hTi
  rw [mleYE, hry,
    Ty.sum_regionsW (2 ^ yVars) _ hP hfit (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y)
      (fun y hy ↦ by simp only [Ty.zwE, zViewOf4, Ty.src?_eq, ysrcL_none hy, Ty.kG_zero, mul_zero]),
    ← Ty.regSumW_sources Ti (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y)]
  have hc : ∀ (s : YSrc) (f : ℕ → E2),
      (∀ y, Ti.src? y = some s → f y = eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) →
      regSumW Ti (· == s) f = regSumW Ti (· == s) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) :=
    fun s f hf ↦ Ty.regSumW_congr Ti (· == s) fun reg hreg hS i hi ↦ by
      rw [hf _ (by rw [Ty.src?_mem Ti hTi hreg hi]; simpa using hS)]
  have hv : virtE Ti pw ry =
      regSumW Ti (· == .pub) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) +
      regSumW Ti (· == .qlt) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) +
      regSumW Ti (· == .one) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) := by
    unfold virtE regSumT
    have hp := hc .pub (fun y ↦ eqAtF ry y * Lvm6.Mb.kG (pw y)) fun y hy ↦ by simp [Ty.zwE, zViewOf4, hy]
    have hqlt := hc .qlt (fun y ↦ eqAtF ry y * Lvm6.Mb.kG (Ti.qltV y)) fun y hy ↦ by simp [Ty.zwE, zViewOf4, hy]
    have ho := hc .one (fun y ↦ eqAtF ry y * 1) fun y hy ↦ by
      have hz1 : Ty.zwE (zViewOf4 Ti pw q) y = 1 := by unfold Ty.zwE zViewOf4; rw [hy]; exact Ty.kG_one
      rw [hz1]
    rw [hp, hqlt, ho]
  unfold regSumT
  rw [hv]

/-- **The folded 21-round deferred check's value is the end claim's** when `RegsB` holds. -/
theorem endValue_B (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (γ : E2) (rx2 ry : List E2) (rv : List E2) (wEval : E2)
    (hry : ry.length = yVars) (q : Column 21)
    (hR : RegsB Ti0 Ti1 pwA pwB ry
      (eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry))
      (eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry))
      rv wEval q) :
    wireGTwo21 Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB q) γ rx2 ry =
      sumF rv + wEval +
        virtB Ti0 Ti1 pwA pwB ry
          (eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry))
          (eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry)) := by
  rw [wireCheckTwo21_phiG4E Ti0.Q Ti0.lay Ti1.Q Ti1.lay _ γ rx2 ry]
  have z0 : zzB Ti0 Ti1 pwA pwB q 0 = zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)) := rfl
  have z1 : zzB Ti0 Ti1 pwA pwB q 1 = zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)) := rfl
  have e0 := mleYE_zViewOf4 Ti0 pwA hTi0 (NodeB.viewB (qOfCol q)) hry
  have e1 := mleYE_zViewOf4 Ti1 pwB hTi1 (NodeB.viewB (qOfCol q)) hry
  unfold RegsB regB at hR
  rw [z0, z1, e0, e1]
  rw [z0, z1] at hR
  unfold virtB
  have hchar : ∀ a : E2, a + a = 0 := CharTwo.add_self_eq_zero
  set c0 := eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry)
  set c1 := eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry)
  have h1 :
      c0 * (regSumT Ti0 (· == .com) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti0 (· == .sflat) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti0 (· == .sigma) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti0 (· == .ks) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            virtE Ti0 pwA ry) +
      c1 * (regSumT Ti1 (· == .com) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti1 (· == .sflat) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti1 (· == .sigma) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti1 (· == .ks) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            virtE Ti1 pwB ry) =
      (c0 * regSumT Ti0 (· == .com) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
       c1 * regSumT Ti1 (· == .com) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
       (c0 * regSumT Ti0 (· == .sflat) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .sflat) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry) +
       (c0 * regSumT Ti0 (· == .sigma) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .sigma) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry) +
       (c0 * regSumT Ti0 (· == .ks) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .ks) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry)) +
      (c0 * virtE Ti0 pwA ry + c1 * virtE Ti1 pwB ry) := by ring
  rw [h1, ← hR]
  ring

/-! ## The composed spec -/

section Spec

variable (acc : List E2 × E2) {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 21 → Prop)

open Classical in
/-- **The Step-16 `1-SP` typed phase on a fixed candidate set (`Φ_both`, 21-rd wiring, `W` `E(1)` merged).** -/
noncomputable def typedSpecInB (S : Set (Column 21)) (hS : S.ncard ≤ L₀)
    (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (_hacc : acc.1.length = phiVarsBoth)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti0 Ti1 pwA pwB q ∧ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
      εmax 0 0 := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  unfold typedProgB
  refine ((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB)
      (fun q ↦ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) hst hcard herr.tau herr.zero zero_le).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦
      ⟨wiringRel_of_zeroOnQ2 Ti0.Q Ti0.lay Ti1.Q Ti1.lay hTi0.1 hTi1.1 _ hq.1, hq.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine ((wireSumSpecQ2B (C := fun _ ↦ S) (T := 0) Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB)
      (fun q ↦ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) hst hcard hTi0.1 hTi1.1 herr.gamma herr.wire zero_le z.1 z.2).mono
    (fun _ hp ↦ ⟨hz'.1, hz'.2, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' hp.1) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  set ry := w.2.1.1 with hry_def
  set rx := z.1.take xVars with hrx_def
  set tx := z.1.getD xVars 0 with htx_def
  let c0 := eqAtF [tx] 0 * phiG4E Ti0.Q Ti0.lay w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * phiG4E Ti1.Q Ti1.lay w.1 (rx ++ ry)
  let virt := virtB Ti0 Ti1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  let M : List Ev → Prop := fun h ↦
    Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB ⟨ry, c0, c1, [rv0], wEval⟩ q ∧ R q) h
  refine ((accSpecBoth (Q0 := Ti0.Q) (lay0 := Ti0.lay) (Q1 := Ti1.Q) (lay1 := Ti1.lay) (acc := acc) M).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  · by_cases hg : AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc
    · refine .inr (Doomed.mono hp.2 fun q ⟨hR, hRq⟩ ↦ ⟨?_, hRq, hg⟩)
      unfold WireEndQ2B
      have hrv : sumF [rv0] + wEval + virt = w.2.1.2 := by
        simp only [sumF, List.foldl_cons, List.foldl_nil, zero_add, rv0]
        rw [add_assoc (w.2.1.2 + virt), CharTwo.add_self_eq_zero, add_zero, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      rw [← hrv]
      exact (endValue_B Ti0 Ti1 pwA pwB hTi0 hTi1 w.1 z.1 ry [rv0] wEval hw' q hR).symm
    · exact .inl hg
  exact (Spec.ret (Post := fun out h ↦ out.ry.length = yVars ∧
      Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
    (⟨ry, c0, c1, [rv0], wEval⟩ : OutB)).mono
    (fun _ hp ↦ ⟨hw', hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The Step-16 `1-SP` typed phase, generic in the candidate sets.** -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 21)) (G : List Ev → Prop)
    (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (hacc : acc.1.length = phiVarsBoth)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hc : ∀ h, (C h).ncard ≤ L₀)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti0 Ti1 pwA pwB q ∧ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed C (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
      εmax 0 0 :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 21) // S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti0 Ti1 pwA pwB acc R S.1 S.2 hTi0 hTi1 hacc herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
