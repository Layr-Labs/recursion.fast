import G3RChildSchedule
import Lvm6FSCert

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm6.V.T24N

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

noncomputable def scheme24 (inst : T24.Inst24) (vk : Digest) : Scheme :=
  schemeP T24.shV24 vk (prog6 (phases24 inst) T24.P17T24 vk)

variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}

/-- The parent invariant-to-knowledge construction at the actual T24 driver schedule. -/
noncomputable def kcert24 (inst : T24.Inst24) (vk : Digest)
    (SI : ∀ x, Spec ((scheme24 inst vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Ext x h) (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (X : Ext6 (scheme24 inst vk) R Ext) :
    KCert (scheme24 inst vk) R :=
  kcertOfInv (S := scheme24 inst vk) (εI := εI6) (εL := εL6) SI hL
    (fun x _ hr ↦ reach_grindBits (prog6_noGrind24 inst vk x) hr)
    X.BL X.BL_nil X.BL_read X.BL_commit X.BL_group εI6_add_εL6_lt_one X.ext X.extract

theorem εFS_kcert24 {inst : T24.Inst24} {vk : Digest}
    {SI : ∀ x, Spec ((scheme24 inst vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Ext x h) (εI6 : ℝ≥0∞) L 0}
    {hL : L ≤ εI6} {X : Ext6 (scheme24 inst vk) R Ext} :
    Scheme.εFS (kcert24 inst vk SI hL X) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0 : ℝ≥0) + (εI6 + εL6) + (2 : ℝ≥0)⁻¹ ^ 139 ≤ (2 : ℝ≥0)⁻¹ ^ 128
    exact Params17.ledger_total)

end Lvm6.V.T24N
