import OpeningTrace76Law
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
structure Live (e : Events) (L : Log) (v : Assignment keys) : Prop where
  good : projected [] v ∉ excluded
  safe : Safe (points v) (polynomials (points v)) (base e v (primary v)) L
  active : ∀ i, (Machine.Future.book (plans e v i) L).failed = false
private theorem average {α : Type} [Fintype α] [Nonempty α]
    (p : α → ℝ≥0) (bad : α → Prop) [inst : DecidablePred bad]
    (low : (∑ i, p i) / Fintype.card α + (∑ i, if bad i then (1:ℝ≥0) else 0) /
        Fintype.card α < 1) : ∃ i, ¬bad i ∧ p i < 1 := by
  have pos : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at low
  by_contra! h
  apply low.not_ge
  have hsum : ∑ _ : α, (1:ℝ≥0) = Fintype.card α := by simp
  rw [← hsum]
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_add_self
  next ok => simpa using h i ok
theorem live {e : Events} {L : Log} (ne : L ≠ []) (cap : L.length ≤ logCap)
    (late : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad L) (low : Machine.joint (total e) L < 1) :
    ∃ v, Live e L v := by
  obtain ⟨clean,lt,_⟩ := joint_small low
  unfold total potential at lt
  have cost := lt_of_le_of_lt le_add_self lt
  have small := lt_of_le_of_lt (le_self_add.trans le_self_add) lt
  rw [withDomain,ite_eq_right ne] at small
  unfold Plans.value risk14 at small
  obtain ⟨u,good,funds⟩ := average (inst := fun _ => Finset.decidableMem _ _) (fun u => Plans.funds (plans e) (Table.complete L u) L)
    (fun u => projected [] (Table.complete L u) ∈ excluded) small
  have all := Plans.funds_live _ _ _ funds
  refine ⟨_,good,⟨clean,late,cap,cost,point_read L u,?_⟩,all⟩
  rw [← primary_plan]
  exact all _
end
end Packed674.Opening76Domain
