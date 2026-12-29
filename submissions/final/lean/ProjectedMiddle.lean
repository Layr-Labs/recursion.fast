import QuadEntropyMiddleRows02
import QuadEntropyMiddleRows10
import QuadEntropyMiddleRows18
import QuadEntropyMiddleRows22
import QuadEntropyMiddleRows26
import ProjectedCode
import QuadInnerPhysicalParameters
import QuadEntropyMiddleRows29

section
section SourceQuadEntropyMiddleEnd
namespace Quad.Tasks.Inner.Exposure.Middle
theorem all_checked:Checked 0 count :=
  (Checked.join (Checked.join (Checked.join (Checked.join rows0 (Checked.join rows406 rows2743)) (Checked.join (Checked.join rows13292 rows22564) (Checked.join rows31362 rows36061))) (Checked.join (Checked.join (Checked.join rows40518 rows45474) (Checked.join rows49679 rows52976)) (Checked.join (Checked.join rows53371 rows54468) (Checked.join rows57259 rows57641)))) (Checked.join (Checked.join (Checked.join rows58670 (Checked.join rows61640 rows62054)) (Checked.join (Checked.join rows63395 rows66036) (Checked.join rows66323 rows66936))) (Checked.join (Checked.join (Checked.join rows68370 rows70454) (Checked.join rows70995 rows72503)) (Checked.join (Checked.join rows74849 rows75135) (Checked.join rows75631 rows76521)))))
theorem middleReplay:MiddleReplay:=of_checked all_checked
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleEnd
end

-- ProjectedMiddle.lean
section
namespace Lvm6.ProjectedCode
open Finset RecursionFast Quad.Tasks.Inner
noncomputable section
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
abbrev middleRows (P:Parameters K) (w:Fin (2^21)→Digest):Rows K (2^21) 4096 :=
  fun j => middleRow P.middle P.val (w j)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
private theorem mul101085 (u:ℕ):101084*u + u=101085*u:=by omega
theorem middleScalar (P:Parameters K) :
    ∃ E:Finset (Fin (2^21)→Digest),
      E.card * 2^197≤101085 * Fintype.card (Fin (2^21)→Digest) ∧
      ∀ w∉E,Scalar (middleRows P w) 12905 3367 5171:=by
  obtain ⟨B,hB,hL⟩:=Exposure.middle_of_replay P Exposure.Middle.middleReplay
  let r:=middleRow P.middle P.val
  let D:=exceptions r (2^21) 5172
  have hD:D.card * 2^197≤Fintype.card (Fin (2^21)→Digest) :=
    rare (card_field P.val) (middle_rate P.middle P.val) middle_cost
  refine ⟨B∪D,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (card_union_le B D)).trans ?_
    rw [add_mul]
    have hh:=Nat.add_le_add hB hD
    rw [mul101085] at hh
    exact hh
  intro w hw
  obtain ⟨hwB,hwD⟩:=not_or.mp (mt mem_union.mpr hw)
  constructor
  · intro x hx
    exact Nat.le_of_lt_succ (distance hwD hx)
  · intro y S hS ha
    have h:=(sum_le_sum ha).trans ((count_hits r w y S).trans
      (Nat.add_le_add_left (hL w hwB y S hS) _))
    rw [sum_const,smul_eq_mul,hS] at h
    exact (by decide : ¬(3367+1)*12905≤2^21 + 41366763) h
theorem middleSetup (P:Parameters K) :
    ∃ E:Finset (Fin (2^21)→Digest),
      E.card * 2^160≤Fintype.card (Fin (2^21)→Digest) ∧
      ∀ w∉E,∀ {F:Type} [DecidableEq F],∀ (b:F ≃ (Fin 2→K)) (s:ℕ),
        Whole (extend (middleRows P w) b s) 12905 3367 5171:=by
  obtain ⟨E,h,hS⟩:=middleScalar P
  refine ⟨E,?_,fun w hw _ _ b s => middle (card_field P.val) (hS w hw) b s⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide:0 < 2^37)
  rw [mul_left_comm,← pow_add]
  exact h.trans (Nat.mul_le_mul_right _ (by decide:101085≤2^37))
open Quad.Tasks.OuterSetup.Geometry.EC
theorem physicalMiddle :
    ∃ E:Finset (Fin (2^21)→Digest),
      E.card * 2^160≤Fintype.card (Fin (2^21)→Digest) ∧
      ∀ w∉E,∀ {F:Type} [DecidableEq F],∀ (b:F ≃ (Fin 2→Physical.K)) (s:ℕ),
        Whole (extend (middleRows Physical.parameters w) b s) 12905 3367 5171 :=
  middleSetup Physical.parameters
end
end Lvm6.ProjectedCode
end
