import OpeningTrace76Live
import PackedBundle0344
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Table Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext Lvm6.CombinedCert Machine
open _root_.Trial.Entry.Opening.Trace
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit
theorem secure (price : ListPrice) (e : Events)
    {R : Digest → Wit → Prop} {V : Digest → Proof → OProg Bool}
    {E : Digest → Proof → Log → Option Wit} {qV : Nat}
    (cap : ∀ H c π, ((V c π).queries H).length ≤ qV)
    (extract : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → ¬ FullBad L →
      μI_inner4 L < 1 → (L ≠ [] → ∃ v, Live e L v) →
      (V c π).runLog L = some true → ∃ w, E c π L = some w ∧ R c w) :
    KS R V E ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine variable_ks (Machine.load_budget (off := _root_.Trial.Entry.Opening.Trace.Late.Bad) small) (priced price e) cap ?_
  intro L c π len no low acc
  obtain ⟨legacy,late⟩ := not_or.mp no
  obtain ⟨clean,_,inner⟩ := Machine.joint_small low
  exact extract L c π len legacy clean inner (fun ne => live ne len late low) acc
end
end Packed674.Opening76Domain
