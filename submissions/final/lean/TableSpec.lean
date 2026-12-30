-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import HiddenWire
import HiddenComposition
import UnifiedGridSpec
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section

open Packed674.Columns14.Internal.Algebra

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (es : List EntT) (fit : Fits es) (z : β → ℕ → K)
variable (a₁ a₂ : β → Weights) (F : β → List E2 → E2) (y : β → E2)
variable (linear : ∀ q, Linear (F q))
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard fit linear
open Classical in
def tableSpec (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (hiddenJoined es)
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        ZeroOnF (rawDelta (table es (z q))) [] xVars ∧ functional 23 (a₁ q) (fun r => functional 21 (a₂ q) (fun u => F q (r++u))) = y q ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧ p.groups.length = 6 ∧
        p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ finalRelation a₁ a₂ F y p q ∧ R q) h) εS 0 0 := by
  exact hiddenJoinedSpec (fun q => table es (z q)) es (fun e he => (fit e he).2.1)
    z (fun q => table_wire fit (z q)) a₁ a₂ F y linear hst hcard R col Y

end
end Packed674.Shared
