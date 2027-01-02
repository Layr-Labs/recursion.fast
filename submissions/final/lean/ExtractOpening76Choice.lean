import OpeningTrace76Security
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Balanced Table Finset Opening76Bank Opening76Ledger
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (withDomain joint_small)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit projected excluded
def Many (e : Events) (L : Log) : Prop :=
  ∀ ok : Assignment keys → Prop,
    (↑(univ.filter fun u => ¬ok u).card : ℝ≥0) / Fintype.card (Assignment keys) ≤ 3 / 2^528 →
    ∃ u, Live e L (Table.complete L u) ∧ ok u
theorem Many.any {e : Events} {L : Log} (h : Many e L) : ∃ v, Live e L v := by
  obtain ⟨_,q,_⟩ := h (fun _ => True) (by simp)
  exact ⟨_,q⟩
private theorem average_visible {α : Type} [Fintype α] [Nonempty α]
    (p : α → ℝ≥0) (bad : α → Prop) [inst : DecidablePred bad]
    (low : (∑ i, p i) / Fintype.card α + (∑ i, if bad i then (1:ℝ≥0) else 0) /
        Fintype.card α + 3 / 2^528 < 1)
    (ok : α → Prop) (loss : (↑(univ.filter fun i => ¬ok i).card : ℝ≥0) / Fintype.card α ≤ 3 / 2^528) :
    ∃ i, (¬bad i ∧ p i < 1) ∧ ok i := by
  have pos : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have cost : (∑ i, if ¬ok i then (1:ℝ≥0) else 0) / Fintype.card α ≤ 3 / 2^528 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact loss
  have bound := lt_of_le_of_lt (add_le_add_right cost _) low
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at bound
  by_contra h
  apply bound.not_ge
  have hsum : ∑ _ : α, (1:ℝ≥0) = Fintype.card α := by simp
  rw [← hsum]
  refine sum_le_sum fun i _ => ?_
  by_cases a : ok i
  · rw [ite_eq_right (not_not.mpr a),add_zero]
    split
    · exact le_add_self
    next b => exact (le_of_not_gt fun c => h ⟨i,⟨b,c⟩,a⟩).trans le_self_add
  · rw [ite_eq_left a]
    exact le_add_self
theorem many {e : Events} {L : Log} (ne : L ≠ []) (cap : L.length ≤ logCap)
    (late : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad L) (low : Machine.joint (total e) L < 1) :
    Many e L := by
  intro ok loss
  obtain ⟨clean,lt,_⟩ := joint_small low
  unfold total potential at lt
  have cost := lt_of_le_of_lt le_add_self lt
  have small := lt_of_le_of_lt le_self_add lt
  rw [withDomain,ite_eq_right ne,ite_eq_right ne] at small
  unfold Plans.value risk14 at small
  obtain ⟨u,⟨good,funds⟩,pass⟩ := average_visible (inst := fun _ => Finset.decidableMem _ _) (fun u => Plans.funds (plans e) (Table.complete L u) L)
    (fun u => projected [] (Table.complete L u) ∈ excluded) small ok loss
  have all := Plans.funds_live _ _ _ funds
  refine ⟨u,⟨good,⟨clean,late,cap,cost,point_read L u,?_⟩,all⟩,pass⟩
  rw [← primary_plan]
  exact all _
end
end Packed674.Opening76Domain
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
theorem secure_many (price : ListPrice) (e : Events)
    {R : Digest → Wit → Prop} {V : Digest → Proof → OProg Bool}
    {E : Digest → Proof → Log → Option Wit} {qV : Nat}
    (cap : ∀ H c π, ((V c π).queries H).length ≤ qV)
    (extract : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → ¬ FullBad L →
      μI_inner4 L < 1 → (L ≠ [] → Many e L) →
      (V c π).runLog L = some true → ∃ w, E c π L = some w ∧ R c w) :
    KS R V E ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine variable_ks (Machine.load_budget (off := _root_.Trial.Entry.Opening.Trace.Late.Bad) small) (priced price e) cap ?_
  intro L c π len no low acc
  obtain ⟨legacy,late⟩ := not_or.mp no
  obtain ⟨clean,_,inner⟩ := Machine.joint_small low
  exact extract L c π len legacy clean inner (fun ne => many ne len late low) acc
end
end Packed674.Opening76Domain
