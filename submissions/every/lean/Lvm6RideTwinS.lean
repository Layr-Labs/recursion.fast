-- New for M-c3v (C7 stage 2, deployed verifier, item 1): the fast joint program in the top-level form
-- (`rideProgS`: shape test, header view, the tree's `TreeOut` mapped by `toS`), and its twin lemma.
import Lvm6RideTwinD
import Lvm6VTwX

/-!
# The fast `rideProgS`

* **`fRideProgS inst evOf sh x`**: `if RideShapeOK sh` then `fRideProg` on `inst x` with `κ = logN + 1`, the tree's
  output mapped by `toSF`; otherwise the failing program. `evOf x` is the `Φ_Q` evaluator of `inst x`
  (`phiFast (mkPhiTab (entsE …))` in the deployed verifier, `phiOk_mk`).
* **`tw_rideProgS`**: a twin of `rideProgS inst sh x` (decoding `rpSD`) when `inst x` has CD's layout and `evOf x`
  evaluates its `Φ_Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

/-- **The fast `rideProgS`.** -/
def fRideProgS (inst : Lvm6.Hdr → Ty.TyInst6) (evOf : Lvm6.Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Lvm6.Hdr) : VF (TreeSF × PhF × List FClaim) :=
  if RideShapeOK sh then
    VF.bind (fRideProg (inst x).Ti (inst x).pw (evOf x) (inst x).acc (sh.logN + 1)) fun o =>
      VF.pure (toSF (sh.logN + 1) x.h o.1, o.2.1, o.2.2)
  else fun _ _ => none

/-- The decoding of `fRideProgS`'s result. -/
def rpSD (r : TreeSF × PhF × List FClaim) : Lvm6.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6 :=
  (r.1.dec, r.2.1.dec, r.2.2.map FClaim.dec)

/-- **The fast `rideProgS` is a twin of `rideProgS`** at a header view whose typed instance has CD's layout and
whose evaluator computes `Φ_Q` (`Ti.Ok` is `(inst x).ok`). -/
theorem tw_rideProgS (inst : Lvm6.Hdr → Ty.TyInst6) (evOf : Lvm6.Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Lvm6.Hdr) (hlay : Lvm6.QD.TyLayOk (inst x).Ti)
    (htab : PhiOk (evOf x) (inst x).Ti.Q (inst x).Ti.lay) :
    TwinF rpSD (rideProgS inst sh x) (fRideProgS inst evOf sh x) := by
  unfold rideProgS fRideProgS
  by_cases h : RideShapeOK sh
  · rw [if_pos h, if_pos h]
    refine tw_bind (tw_rideProg (inst x).ok hlay (inst x).pw htab (inst x).acc _) fun o => tw_pure ?_
    exact Prod.ext (toSF_dec _ _ _) rfl
  · rw [if_neg h, if_neg h]
    intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.K.RideP
