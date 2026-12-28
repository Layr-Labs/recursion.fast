-- New for M-c3u (C7 stage 2, package 3, item C/D, fill, first part): the derived `t₀` of a host close with riders,
-- in the fast twin's terms (`fCloseR`'s guard), for the stage-2 fill.
import Lvm6RideTwinL
import LvmE2VRingA

/-!
# The stage-2 fill at the host closes

At a host close the compact front leaves out `t₀`. The fast close `fCloseR` checks
`W·(S·t₀ + (S + t₁)·t₂) = lv.2 + Σ μ b`, with `W = c.W.dot …` (the claim's weights against `eq(lv.1)`),
`S = Σ instWeights(s)` and `lv.2` the host's running claim after the position rounds, which already carries every
join `μ·b` and every rider end `μ·endF` of the layer (`fRideRounds`). So the fill's value is
`t0CloseF … = t0Of W S (lv.2 + fBsum …) t₁ t₂` (`Lvm6RideProg.t0Of`), and `fCloseR_guard_iff`: for `W, S ≠ 0` the
close's guard holds iff `t₀` is that value. This covers the 9 crossing closes (`fBsum ≠ 0`) and the 8 layers where a
rider ends (the end is in `lv.2`) alike, and the closes without riders (`inflightAt = []`, `fBsum = 0`) as today.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

/-- The close's weight `⟨eq(lv.1), w⟩` in the fast form. -/
def closeW (c : LClaim) (lv : List FE2 × FE2) : FE2 :=
  c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6))

/-- The close's scale `Σ instWeights(s)`. -/
def closeS (s : FE2) : FE2 := sumF (instWeightsF s)

/-- **The derived `t₀` of a host close with riders** (the stage-2 fill's value at a close). -/
def t0CloseF (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (c : LClaim) (s : FE2)
    (lv : List FE2 × FE2) (t1 t2 : FE2) (bs : List FE2) : FE2 :=
  t0Of (closeW c lv) (closeS s) (lv.2 + fBsum P L acts bs) t1 t2

/-- **The close's guard determines `t₀`**: for `W, S ≠ 0`, `fCloseR`'s check holds iff `t₀ = t0CloseF …`. -/
theorem fCloseR_guard_iff (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (c : LClaim) (s : FE2)
    (lv : List FE2 × FE2) (bs t : List FE2) (hW : closeW c lv ≠ 0) (hS : closeS s ≠ 0) :
    (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
        (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
        lv.2 + fBsum P L acts bs) ↔
      t.getD 0 0 = t0CloseF P L acts c s lv (t.getD 1 0) (t.getD 2 0) bs :=
  t0_recover (closeW c lv) (closeS s) _ _ _ _ hW hS

end Lvm6.K.RideP
