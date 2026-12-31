import TableSpec
import TensorEndpoint

namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Columns14.Internal
open Packed674.Columns14.Internal.Algebra
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
attribute [local irreducible] liveCache liveLay program liveOk checkedData baseEntries blocks physical
noncomputable section

def opened (p : HiddenEnd) (z : Nat → K) (F : List E2 → E2) (y : E2) :=
  let x := p.point.take 23
  let b := p.weights.take 15
  let d := p.weights.drop 15
  p.groups = values z leftBlocks b x ++ values z rightBlocks d p.ry ∧
  p.last = p.groups.prod * F p.point +
    (Packed674.Columns14.Internal.Algebra.factor (bitsF 0 23) b x *
      Packed674.Columns14.Internal.Algebra.factor (bitsF 0 21) d p.ry) * y

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (z : β → ℕ → K) (F : β → List E2 → E2) (y : β → E2)
variable (linear : ∀ q, Linear (F q))
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)

omit [Finite β] in
theorem opened_end (p : HiddenEnd) (q : β) (hs : p.ry.length = 21)
    (h : opened p (z q) (F q) (y q)) :
    finalRelation (fun q => masks (z q) leftBlocks) (fun q => masks (z q) rightBlocks) F y p q := by
  intro x b d hx hb _ e f
  have tx : p.point.take 23 = x := by rw [e,← hx,List.take_left]
  have tb : p.weights.take 15 = b := by rw [f,← hb,List.take_left]
  have td : p.weights.drop 15 = d := by rw [f,← hb,List.drop_left]
  simp only [opened,tx,tb,td] at h
  exact arbitrary_endpoint (z q) x b d p.ry hx hs (F q) (y q) p.last p.groups h.1
    (by rw [← e]; exact h.2)

include hst hcard linear in
def stackSpec (valid : liveOk = true) (check : checkedData.1 = true)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (hiddenJoined (augment baseEntries physical))
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        WiringRelE program liveLay (Packed674.Compact.Matrix.restore Packed674.Compact.columns (z q ∘ redirect)) ∧
        F q (blocks.toList.flatMap (pointOf (z q))) = y q ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧ p.groups.length = 6 ∧
        p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ opened p (z q) (F q) (y q) ∧ R q) h) εS 0 0 := by
  have fit : Fits baseEntries := by
    rw [baseEntries]
    exact substitute_fit _ Packed674.Compact.columns_fit program liveLay (live_sound valid).1
  have low := base_low valid check
  refine (tableSpec _ (augment_fits fit) z (fun q => masks (z q) leftBlocks)
    (fun q => masks (z q) rightBlocks) F y linear hst hcard R col Y).mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro _ hd q hq h
    have e := genuine baseEntries low (z q) h.2.2.1 (F q) (linear q)
    have w := restore_wiring _ Packed674.Compact.columns_fit program liveLay (live_sound valid).1
      (by unfold baseEntries at low; exact low) (z q) (by unfold baseEntries at h; exact h.2.2.1)
    exact hd q hq ⟨h.1,h.2.1,w,e.symm.trans h.2.2.2.1,h.2.2.2.2⟩
  · intro p _ h
    obtain ⟨sp,hr,hg,hp,hw,hy,hd⟩ := h
    exact ⟨sp,hr,hg,hp,hw,hy,Doomed.mono hd fun q hq =>
      ⟨hq.1,hq.2.1,opened_end z F y p q hr hq.2.2.1,hq.2.2.2⟩⟩

end
end Packed674.Shared

namespace Packed674.Shared
open Packed674.Columns14.Internal Packed674.Unified.Terminal Lvm6.V
attribute [local irreducible] liveCache liveLay program liveOk checkedData baseEntries blocks physical
theorem checked_rounds (valid : liveOk = true) :
    TwinF decodeEnd (hiddenJoined (augment baseEntries physical)) (rounds checkedMatrix) :=
  joined_eq (checkedMatrix_ok valid)

end Packed674.Shared
