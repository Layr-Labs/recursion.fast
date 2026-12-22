import Lvm6VTwTTy
import Lvm6Fold3
import Lvm6PhBTySpec
import Lvm6KMultiTwB

section
-- Lvm6VTwBFold
-- Computable twin of the direct shape-B accumulator check `Lvm6Fold3.accProgB` (zero `κ`, zero `vs`).

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **Fast `Fold3.accProgB`**: checks `ev a = yA` and returns `ev pB`. -/
def fAccProgB (ev : List FE2 → FE2) (yA : FE2) (a pB : List FE2) : VF FE2 :=
  VF.guard (decide (ev a = yA)) (VF.pure (ev pB))

theorem tw_accProgB {Q : Program} {lay : Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay)
    (yA : FE2) (a pB : List FE2) :
    TwinF FE2.toE2 (Fold3.accProgB Q lay (FE2.toE2 yA) (a.map FE2.toE2) (pB.map FE2.toE2))
      (fAccProgB ev yA a pB) := by
  unfold Fold3.accProgB fAccProgB
  refine tw_guard _ _ ?_ (tw_pure (by rw [Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab]))
  rw [Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab]
  simp only [decide_eq_true_eq, FE2.toE2_injective.eq_iff]

end Lvm6.V

end

-- Computable twin of shape B's typed end (`Lvm6PhBTySpec.typedEndB`, `M = 22`, zero Hotwire, zero mini-bus, zero
-- relayout; `rf7`: the zerocheck's and the wiring's rounds ride the sponge core, `Lvm6KMultiTwB`): `E(1)` (`v_W`),
-- the accumulator check (`Φ_Q` evaluated three times), the deferred wiring check on the riders' output.

/-!
# Fast twin: the shape-B typed phase (`M = 22`, zero Hotwire)

* `facQ2_toE2`, `virtBF`, `toE2_virtBF`, `phiG4F`, `toE2_phiG4F`.
* `OutBF`, `outBD`, **`fTypedEndB`**, **`tw_typedEndB`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire)
open Lvm6.QD (TyLayOk StreamRegs6)
open Lvm6.Q2 (facQ2)

/-! ## The copy factor and the deferred check's executable part -/

theorem facQ2_toE2 (a b : FE2) : facQ2 (FE2.toE2 a) (FE2.toE2 b) = FE2.toE2 (facQ2 a b) := by
  simp only [facQ2, ← coe_tE, map_add, map_mul, map_one]

/-- `PhB.virtB` in the word field: `eq([t_y],0)·virt(pw_A) + eq([t_y],1)·virt(pw_B(y))`. -/
def virtBF (Ti : TInst6) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (ry : List FE2) (ty y : FE2) : FE2 :=
  eqAtF [ty] 0 * virtF Ti pwA ry + eqAtF [ty] 1 * virtF Ti (pwBF y) ry

theorem toE2_virtBF {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (ry : List FE2) (hry : ry.length = yVars)
    (ty y : FE2) :
    FE2.toE2 (virtBF Ti pwA pwBF ry ty y) = PhB.virtB Ti pwA pwB (ry.map FE2.toE2) (FE2.toE2 ty) (FE2.toE2 y) := by
  simp only [virtBF, PhB.virtB, PhB.cB, toE2_add', toE2_mul', toE2_virtF hok hlay _ _ hry, hpw, toE2_eqAtF,
    List.map_cons, List.map_nil]

/-! ## Direct `Φ_Q` `γ`-batched four-matrix evaluation -/

/-- `PhB.phiG4E` in the word field off evaluator `ev`. -/
def phiG4F (ev : List FE2 → FE2) (γ : FE2) (rxy : List FE2) : FE2 :=
  ev ([0, 0] ++ rxy) + γ * ev ([1, 0] ++ rxy) + (γ * γ) * (ev ([0, 1] ++ rxy) + ev ([1, 1] ++ rxy))

theorem toE2_phiG4F {Q : Program} {lay : Lvm.Typed.Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay)
    (γ : FE2) (rxy : List FE2) :
    FE2.toE2 (phiG4F ev γ rxy) = PhB.phiG4E Q lay (FE2.toE2 γ) (rxy.map FE2.toE2) := by
  have hev : ∀ a0 a1 : FE2,
      FE2.toE2 (ev ([a0, a1] ++ rxy)) = Lvm6.Ty.PhiQE Q lay ([FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2) := by
    intro a0 a1
    rw [Lvm6.Ty.PhiQE,
      show [FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2 = ([a0, a1] ++ rxy).map FE2.toE2 by simp,
      map_tofE2_toE2, ← htab]
  unfold phiG4F PhB.phiG4E
  simp only [toE2_add', toE2_mul', hev, toE2_zero', toE2_one']

/-! ## The typed phase -/

/-- What the fast typed phase hands on (`PhB.OutB` in the word field). -/
structure OutBF where
  /-- The wiring point `r_y ‖ t_x`. -/
  ry2 : List FE2
  /-- The algebraically recovered single committed non-`W` region sum. -/
  rv : List FE2
  /-- The claimed `W = h42` plane contribution to the wiring equation (`rf6`: a claim of the Frobenius switch). -/
  vW : FE2

/-- Its decoding. -/
def outBD (o : OutBF) : PhB.OutB :=
  ⟨o.ry2.map FE2.toE2, o.rv.map FE2.toE2, FE2.toE2 o.vW⟩

/-! ## `rf7`: the typed end (the rounds ride the sponge core) -/

/-- **Fast `PhB.typedEndB`** (`ev` evaluates `Φ_Q`): `E(1)` (`v_W`), the accumulator check, the deferred wiring
check on the riders' output (`x*`, `γ`, `r_y`, `w_fin`), the algebraic `rv0`. -/
def fTypedEndB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK)
    (acc : List FE2 × FE2) (pB : List FE2) (ro : VBMulti.RideOutF) : VF OutBF :=
  VF.bind fReadF fun vW =>
  VF.bind (fAccProgB ev acc.2 acc.1 pB) fun yB =>
  let rx := ro.xpt.take xVars
  let tx := ro.xpt.getD xVars 0
  let ry := ro.ry
  let d := phiG4F ev ro.γ (rx ++ ry)
  let virt := virtBF Ti pwA pwBF ry tx yB
  let rv0 := ro.wfin * d⁻¹ + virt + vW
  VF.guard (decide (ro.wfin = d * (rv0 + vW + virt)))
    (VF.pure ⟨ry ++ [tx], [rv0], vW⟩)

theorem tw_typedEndB {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti)
    {ev : List FE2 → FE2} (htab : PhiOk ev Ti.Q Ti.lay) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (acc : List FE2 × FE2)
    (pB : List FE2) (ro : VBMulti.RideOutF) (hry : ro.ry.length = yVars)
    (acc' : List E2 × E2) (pB' : List E2) (ro' : Lvm6.Ride.RideOut)
    (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2)) (hpB : pB' = pB.map FE2.toE2) (hro : ro' = ro.dec) :
    TwinF outBD (PhB.typedEndB Ti pwA pwB acc' pB' ro') (fTypedEndB Ti ev pwA pwBF acc pB ro) := by
  subst hacc hpB hro
  unfold PhB.typedEndB fTypedEndB
  refine tw_bind tw_e2Read fun vW => ?_
  refine tw_bind (tw_accProgB htab acc.2 acc.1 pB) fun yB => ?_
  simp only [VBMulti.RideOutF.dec]
  have hd : FE2.toE2 (phiG4F ev ro.γ (ro.xpt.take xVars ++ ro.ry)) =
      PhB.phiG4E Ti.Q Ti.lay (FE2.toE2 ro.γ) ((ro.xpt.map FE2.toE2).take xVars ++ ro.ry.map FE2.toE2) := by
    rw [toE2_phiG4F htab, List.map_append, List.map_take]
  have hvirt : FE2.toE2 (virtBF Ti pwA pwBF ro.ry (ro.xpt.getD xVars 0) yB) =
      PhB.virtB Ti pwA pwB (ro.ry.map FE2.toE2) ((ro.xpt.map FE2.toE2).getD xVars 0) (FE2.toE2 yB) := by
    rw [← toE2_getD]
    exact toE2_virtBF hok hlay pwA pwB pwBF hpw _ hry _ _
  have hrv : FE2.toE2 (ro.wfin * (phiG4F ev ro.γ (ro.xpt.take xVars ++ ro.ry))⁻¹ +
        virtBF Ti pwA pwBF ro.ry (ro.xpt.getD xVars 0) yB + vW) =
      FE2.toE2 ro.wfin * (PhB.phiG4E Ti.Q Ti.lay (FE2.toE2 ro.γ)
          ((ro.xpt.map FE2.toE2).take xVars ++ ro.ry.map FE2.toE2))⁻¹ +
        PhB.virtB Ti pwA pwB (ro.ry.map FE2.toE2) ((ro.xpt.map FE2.toE2).getD xVars 0) (FE2.toE2 yB) +
        FE2.toE2 vW := by
    rw [toE2_add', toE2_add', toE2_mul', FE2.toE2_inv, hd, hvirt]
  refine tw_guard _ _ ?_ (tw_pure (by
    simp only [outBD, List.map_append, List.map_cons, List.map_nil, toE2_getD, hrv]))
  rw [← hrv, ← hd, ← hvirt, ← toE2_add', ← toE2_add', ← toE2_mul']
  exact toE2_eq_iff _ _

end Lvm6.V
