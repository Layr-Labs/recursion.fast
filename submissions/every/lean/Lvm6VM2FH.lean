-- New for every H(0) (Δ6 step 1): the H(0) `m2B` chain (`Lvm6VM2KH`) equals the H(0) twins (`Lvm6VTwFH`), so the
-- fast decision `FBH` is the specification's H(0) decision `F6H` (beside `Lvm6VM2F`; ← `SmallCapsSoundBase`, removed in
-- the swap).
import Lvm6VM2KH
import Lvm6VTwFH
import Lvm6VGuard6H

/-!
# MUL2 for the H(0) head: `FBH` is `F6H`

* `fKHead6HB_eq`, `fTreeProgHB_eq`, `fTreeProgS6HB_eq`, `fTreePhHB_eq`, `fRest6HB_eq`, `fProg6HB_eq`, **`FBH_eq`**:
  each `m2B` definition of `Lvm6VM2KH` is its `Lvm6VTwFH` twin (← `fKHead6B_eq` … `FB_eq`, which pass through
  VS1's `fProg6H`; here the VS1 phase twins `fTypedPhase6XH`, `fWhirH` are folded into the same step).
* **`FBH_F6H`**: `FBH inst ev sh π acc = F6H (typedPhase6 · (inst ·)) ringPhase6 whirP sh vk π acc` under the
  leader's twin hypotheses (`F_eq_phi`'s, without `MAOK`: `Lvm6VTwFH` proves the H(0) phases' multiaffinity).
* **`fastDecisionH_eq`**: at the H(0) guard (`guard6H`, `base6H`, `inst6FH`, `phiFast6H`) and `P17H`, `FBH` is
  `F6H` at the instance `inst6H` (← `fastDecision_eq`, `SmallCapsSoundBase`, removed in the swap). The same at the
  leader's guard, `fastDecisionHL_eq`, was in the leader-side `Lvm6VM2FHL`, removed in the swap.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The `m2B` chain is the twins' -/

theorem fKHead6HB_eq : fKHead6HB = fKHead6H := by
  funext κ inst output
  simp only [fKHead6HB, fKHead6H, fTreeLayersHB_eq, fFirstB_eq]

theorem fTreeProgHB_eq : fTreeProgHB = fTreeProgH := by
  funext κ
  simp only [fTreeProgHB, fTreeProgH, fKHead6HB_eq, fTreeEnd6B_eq, toKFB_eq]

theorem fTreeProgS6HB_eq : fTreeProgS6HB = fTreeProgS6H := by
  funext sh x
  simp only [fTreeProgS6HB, fTreeProgS6H, fTreeProgHB_eq]

theorem fTreePhHB_eq : fTreePhHB = fTreePhH := by
  funext sh x
  simp only [fTreePhHB, fTreePhH, fTreeProgS6HB_eq, treePhFB_eq]

theorem fRest6HB_eq : fRest6HB = fRest6H0 := by
  funext inst ev sh x c0
  simp only [fRest6HB, fRest6H0, fTreePhHB_eq, fSpongePhaseHB_eq, fTypedPhase6XB_eq, fTypedPhase6XH_eq,
    fRingPhase6B_eq, fWhirB_eq, fWhirH_eq]

theorem fProg6HB_eq : fProg6HB = fProg6H0 := by
  funext inst ev sh x
  simp only [fProg6HB, fProg6H0, fCommit6B_eq, fRest6HB_eq]

/-- **`FBH` is `FH0`.** -/
theorem FBH_eq : FBH = FH0 := by
  funext inst ev sh π acc
  simp only [FBH, FH0, fProg6HB_eq]
  rfl

/-! ## `FBH` is the specification's H(0) decision -/

/-- **`FBH` is `F6H`** of the leader's typed (at `inst`), ring and opening programs, under `F_eq_phi`'s hypotheses
on the instance map and the evaluator `ev` of `Φ_Q`. -/
theorem FBH_F6H (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay) (hreg : ∀ x, regsOkB (inst x).Ti = true)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FBH inst ev sh π acc =
      F6H (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl => Whir.whirP cl) sh vk π acc := by
  rw [FBH_eq]
  exact FH0_eq_F6H inst ev hlay hpt hreg sh hM vk π acc

/-- **The deployed H(0) fast decision is the specification's**: behind `guard6H`, `FBH` at the H(0) instance and
class table is `F6H` at `P17H` with the typed phase at `inst6H base6H` (← `fastDecision_eq`). -/
theorem fastDecisionH_eq (h : guard6H = true) (vk : Digest) :
    FBH (inst6FH base6H (guard6H_ok h)) phiFast6H P17H =
      F6H (fun sh x => Ty.typedPhase6 sh (inst6H base6H (guard6H_ok h) x)) ringPhase6
        (fun _ cl => Whir.whirP cl) P17H vk := by
  rw [inst6FH_eq, phiFast6H_eq]
  funext π acc
  have o := guard6H_ok h
  exact FBH_F6H (inst6H base6H (guard6H_ok h)) phiP6H.eval (fun _ => o.tyLay) (fun _ => phiChk_ok o.lay o.phi)
    (fun _ => o.regs) P17H rfl vk π acc

end Lvm6.V
