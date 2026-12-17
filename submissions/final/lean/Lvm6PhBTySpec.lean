-- Shape B typed phase composed (`A3b`: `M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words, two-circuit `Phi_two`
-- Copy 0 = `P17` (`Ti0`), Copy 1 = `Pure-Leaf_16` (`Ti1`), zero `p_B`, zero `y_B`, `W = h31` `13` bit planes):
-- zerocheck over Q2 -> wiring over Q2 (`E(4) E(13)`) -> 2-circuit accumulator check `accProgB` -> algebraic `rv0`.
import Lvm6PhBTyCheck
import Lvm6Fold3
import Lvm6NodeBView

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa wGE virtE regSumT zwE mleYE PhiQE phiVarsE matMleE
  mleZ_zOfE L6 toPair WiringRelE)
open Lvm6.Q2 (entsTwo fac0 fac1)
open Lvm6.Tower32 (unpackStack32)
open Finset
open scoped ENNReal

/-- Shape B's `K`-word layout `⟨21, 16⟩`: `C_main` = unpacked `M = 21` `K`-stack (`2^21` words), `C_rec` unused. -/
abbrev LB : Lvm.M3.Lay := ⟨21, 16⟩

/-- The `M = 21` unpacked `K`-stack of a candidate. -/
def sOfB (q : Column 21 × Column 16) : Lvm6.Stack := fun n ↦ q.1.values.getD n 0

/-- Copy `t`'s P17/Leaf pair (through `viewB t`). -/
def pOfB (t : ℕ) (q : Column 21 × Column 16) : Column 22 × Column 16 := toPair (NodeB.viewB t (sOfB q))

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-- Copy `t`'s typed instance (`Ti0` for Copy 0 `P17`, `Ti1` for Copy 1 `Pure-Leaf_16`). -/
def tiOfB (t : ℕ) : TInst6 := if t = 0 then Ti0 else Ti1

/-- Copy `t`'s public words (no `p_B`, no `y_B`). -/
def pwOfB (t : ℕ) : ℕ → FK := if t = 0 then pwA else pwB

/-- **Copy `t`'s typed words** on a candidate. -/
def zzB (q : Column 21 × Column 16) (t : ℕ) : ℕ → FK :=
  (tiOfB Ti0 Ti1 t).zOf L6 (pwOfB pwA pwB t) (pOfB t q).1 (pOfB t q).2

/-- The copy weight `eq([t_y], t)`. -/
def cB (ty : E2) (t : ℕ) : E2 := eqAtF [ty] t

/-- The executable part of `z̃₂` weighted by `(c0, c1)` (Copy 0 `Ti0` + Copy 1 `Ti1`, zero `y_B`). -/
def virtB (ry : List E2) (c0 c1 : E2) : E2 := c0 * virtE Ti0 pwA ry + c1 * virtE Ti1 pwB ry

/-- What the typed phase of shape B hands on: `r_y` (21), folded copy weights `(c0, c1)`,
the algebraically recovered region total (`[rv0]`), and the single merged `W = h31` scalar claim `wEval` (`E(1)`). -/
structure OutB where
  /-- The 21-coordinate wiring point `r_y`. -/
  ry : List E2
  /-- Copy-0 folded wiring weight `eq([t_x], 0) · phiG4E(Q0, γ, r_x ++ r_y)`. -/
  c0 : E2
  /-- Copy-1 folded wiring weight `eq([t_x], 1) · phiG4E(Q1, γ, r_x ++ r_y)`. -/
  c1 : E2
  /-- The algebraically recovered sum of the four non-`W` regions (`com`, `S_flat`, `σ′`, `KS`). -/
  rv : List E2
  /-- The merged `W = h31` contribution claim at `(r_y, c0, c1)` (`E(1)`). -/
  wEval : E2

/-- **The typed phase of shape B (`A3b`, folded 21-rd `Q0 ⊕ Q1`, `W = h31` `E(1)` merged, zero `p_B`, direct char-2 `rv0`)**. -/
noncomputable def typedProgB (acc : List E2 × E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦
    wireSumQ2 z.2 >>= fun w ↦
      Fold3.accProgB Ti0.Q Ti0.lay acc.2 acc.1 >>= fun _ ↦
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

/-- **Shape B's typed relation** on a candidate: Copy 0 wiring (`Ti0`) and Copy 1 wiring (`Ti1`). -/
def TGoodB (q : Column 21 × Column 16) : Prop :=
  WiringRelE Ti0.Q Ti0.lay (zzB Ti0 Ti1 pwA pwB q 0) ∧
    WiringRelE Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB q 1)

variable (acc : List E2 × E2)

/-- `acc_A` holds at `Φ_{Q0}`. -/
def AccOkA : Prop := PhiQE Ti0.Q Ti0.lay acc.1 = acc.2

/-- The region sum of source `s`, weighted by folded copy weights `(c0, c1)` (`Ti0` + `Ti1`). -/
def regB (s : YSrc) (ry : List E2) (c0 c1 : E2) (q : Column 21 × Column 16) : E2 :=
  c0 * regSumT Ti0 (· == s) (zwE (zzB Ti0 Ti1 pwA pwB q 0)) ry +
    c1 * regSumT Ti1 (· == s) (zwE (zzB Ti0 Ti1 pwA pwB q 1)) ry

/-- The folded 21-round wiring equation uses this exact sum of committed sources (non-`W` region sum + `W = h31` `wEval`). -/
def RegsB (ry : List E2) (c0 c1 : E2) (rv : List E2) (wEval : E2) (q : Column 21 × Column 16) : Prop :=
  sumF rv + wEval =
    regB Ti0 Ti1 pwA pwB .com ry c0 c1 q + regB Ti0 Ti1 pwA pwB .sflat ry c0 c1 q +
    regB Ti0 Ti1 pwA pwB .sigma ry c0 c1 q + regB Ti0 Ti1 pwA pwB .ks ry c0 c1 q

/-- The committed region total + `W = h31` scalar contribution holds. -/
def OutTrueB (out : OutB) (q : Column 21 × Column 16) : Prop :=
  RegsB Ti0 Ti1 pwA pwB out.ry out.c0 out.c1 out.rv out.wEval q

/-- **The typed errors of shape B**: `tau`, `zero`, `gamma`, `wire` (zero `κ`). -/
structure TErrsB (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  tLe : T ≤ εmax

/-! ## Algebra -/

theorem split_take_getD (l : List E2) (n : ℕ) (h : l.length = n + 1) : l = l.take n ++ [l.getD n 0] := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop n l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **The folded 21-round deferred check's value is the end claim's** when the region total + `W` scalar are true. -/
theorem endValue_B (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (γ : E2) (rx2 ry : List E2) (rv : List E2) (wEval : E2)
    (hry : ry.length = yVars) (q : Column 21 × Column 16)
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
  have e0 := mleZ_zOfE Ti0 L6 pwA hTi0 (pOfB 0 q).1 (pOfB 0 q).2 hry
  have e1 := mleZ_zOfE Ti1 L6 pwB hTi1 (pOfB 1 q).1 (pOfB 1 q).2 hry
  have z0 : zzB Ti0 Ti1 pwA pwB q 0 = Ti0.zOf L6 pwA (pOfB 0 q).1 (pOfB 0 q).2 := rfl
  have z1 : zzB Ti0 Ti1 pwA pwB q 1 = Ti1.zOf L6 pwB (pOfB 1 q).1 (pOfB 1 q).2 := rfl
  unfold RegsB at hR
  rw [z0, z1, e0, e1, hR]
  unfold regB virtB
  rw [z0, z1]
  ring

/-! ## The composed spec -/

section Spec

variable {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 21 × Column 16 → Prop)

open Classical in
/-- **The typed phase of shape B on a fixed candidate set (`Phi_two`, 21-rd wiring, zero `p_B`, zero `vs`/`κ`, `W = h31` `E(13)`).** -/
noncomputable def typedSpecInB (S : Set (Column 21 × Column 16)) (hS : S.ncard ≤ L₀)
    (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (_hacc : acc.1.length = phiVarsE)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti0 Ti1 pwA pwB q ∧ R q ∧ AccOkA Ti0 acc) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
      εmax 0 0 := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  unfold typedProgB
  refine ((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB)
      (fun q ↦ R q ∧ AccOkA Ti0 acc) hst hcard herr.tau herr.zero zero_le).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦
      ⟨wiringRel_of_zeroOnQ2 Ti0.Q Ti0.lay Ti1.Q Ti1.lay hTi0.1 hTi1.1 _ hq.1, hq.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine ((wireSumSpecQ2 (C := fun _ ↦ S) (T := 0) Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB)
      (fun q ↦ R q ∧ AccOkA Ti0 acc) hst hcard hTi0.1 hTi1.1 herr.gamma herr.wire zero_le z.1 z.2).mono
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
  refine ((Fold3.accSpecB (Q0 := Ti0.Q) (lay0 := Ti0.lay) (yA := acc.2) (a := acc.1) M).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  · by_cases hg : Fold3.GoodB Ti0.Q Ti0.lay acc.2 acc.1
    · refine .inr (Doomed.mono hp.2 fun q ⟨hR, hRq⟩ ↦ ⟨?_, hRq, hg⟩)
      unfold WireEndQ2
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

/-- **The typed phase of shape B, generic in the candidate sets.** -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 21 × Column 16)) (G : List Ev → Prop)
    (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (hacc : acc.1.length = phiVarsE)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hc : ∀ h, (C h).ncard ≤ L₀)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti0 Ti1 pwA pwB q ∧ R q ∧ AccOkA Ti0 acc) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed C (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
      εmax 0 0 :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 21 × Column 16) // S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti0 Ti1 pwA pwB acc R S.1 S.2 hTi0 hTi1 hacc herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
