-- R15 port of CryptoOps #140 G3PSchedule for the exact R14 node.
import R14Node
import Lvm6FSGroup

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace Lvm6.Node.R14
open RecursionFast Lvm Lvm.T Lvm6.Q Lvm6.Node.Mb

/-- One kernel reduction shares the walk, openings and cap offsets across the static checks.
The statement uses the actual deployed plan and includes the parent's read-height comparison. -/
theorem checkedPlan24 :
    ((streamOkL6F P6T24 = true ∧ opensOKF P6T24 opens24 = true ∧ qOkS6F P6T24 opens24 17 6 11 = true) ∧
      (hashedLen6 P6T24 = 551952 ∧ Lvm.KSponge.nBlk (hashedLen6 P6T24) = 4059)) ∧
    ((P6T24.all (fun e => decide (e.len ≤ queryCap)) = true ∧ refsOK P6T24 = true ∧ P6T24.length ≤ qVlvm) ∧
      opens24.all (fun o => decide (0 < o.per ∧ o.pd0 + o.t / o.per < P6T24.length ∧ o.per * o.h ≤ 128)) = true) ∧
    ((seedBlocks24.length = 76 ∧ capTaus24 = [6,6,6,6,6,6,6,6,6,6,6,6,4,4,4,4,5,5,5,5,3,3,3,3,4,4,4,4,4,4,4,4]) ∧
      (seedBlocks24.length ≤ 128 ∧ capTaus24.length ≤ 64 ∧
        seedBlocks24.all (fun q ↦ decide (q < 2 ^ 14)) = true ∧
        capTaus24.all (fun τ ↦ decide (τ ≤ mbτMax)) = true ∧
        Nat.clog 2 (seedBlocks24.length * 16 + (capTaus24.map (2 ^ ·)).sum) = Lvm6.Mb.miniDepth)) := by
  decide +kernel

end Lvm6.Node.R14

namespace R15.Schedule
open Lvm6.Node.R14

open Lvm6 Lvm6.Q Lvm.E2V
open scoped ENNReal NNReal

abbrev childSchedule := sched6T24 P17T24
abbrev childPlan := planT24 P17T24
abbrev childOpens := opensT24 P17T24

/-- The T24 schedule must be used explicitly. The parent's `qSOf` calls `sched6`. -/
theorem qS_P17T24 : 2 + V.queriesOf P17T24.levs childSchedule = P17T24.qS := by decide +kernel

theorem piLen_P17T24 : hdrLen P17T24 + V.bytesOf P17T24.levs childSchedule = P17T24.piLen := by
  decide +kernel

theorem fsLenOK_P17T24 : V.fsLenOK P17T24.levs childSchedule = true := by decide +kernel

-- The old predicate explicitly requires six first folds. Check the actual wide row
-- together with the unchanged remaining format conditions.
theorem inherited_six_fold : shapeOKS P17T24 = false := by decide +kernel

theorem wideShape :
    P17T24.lanes ≤ 128 ∧ P17T24.levels ≠ [] ∧
    (P17T24.lvl 0).fold = 7 ∧ (P17T24.lvl 0).leafB = 8 * P17T24.lanes ∧
    (P17T24.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) = true ∧
    P17T24.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) = true ∧
    (P17T24.levels.map (·.fold)).sum + P17T24.tail = P17T24.M ∧
    P17T24.finalLen = 2 ^ P17T24.tail + (P17T24.lvl (P17T24.levels.length - 1)).fold ∧
    levKeysOK P17T24.levs = true ∧
    P17T24.levs.map (·.wd) = [128,32,32,32] ∧
    P17T24.levs.map (·.lb) = [224,256,256,256] := by decide +kernel

theorem stackOK_P17T24 : stackOK P17T24 = true := by decide +kernel

theorem qV_P17T24 : Params17.qV ≤ 2 ^ 16 ∧
    (2 + V.queriesOf P17T24.levs childSchedule) * 3 / 2 ≤ Params17.qV := by
  rw [qS_P17T24]
  decide

open Lvm6.Node.R14 (checkedPlan24 P6T24 opens24)

private theorem childPlan_eq : childPlan = P6T24 := rfl
private theorem childOpens_eq : childOpens = opens24 := rfl

theorem blocks_P17T24 : hashedLen6 childPlan = 551952 ∧ Lvm.KSponge.nBlk (hashedLen6 childPlan) = 4059 := by
  rw [childPlan_eq]
  exact checkedPlan24.1.2

theorem nonceCount_P17T24 : V.noncesOf childSchedule = 1158 := by decide +kernel

theorem streamOk_P17T24 : streamOkL6 childPlan = true := by
  rw [streamOkL6_eq_F, childPlan_eq]
  exact checkedPlan24.1.1.1

theorem opensOK_P17T24 : opensOK childPlan childOpens = true := by
  rw [opensOK_eq_F, childPlan_eq, childOpens_eq]
  exact checkedPlan24.1.1.2.1

theorem qOkS_P17T24 : qOkS6 childPlan childOpens 17 6 11 = true := by
  rw [qOkS6_eq_F, childPlan_eq, childOpens_eq]
  exact checkedPlan24.1.1.2.2

/-- Only the three layout size lower bounds enter this transport. -/
theorem qOk_P17T24 (lay : Layout6) (hm : 17 ≤ lay.m) (hK : 6 ≤ lay.K) (ha : 11 ≤ lay.aQ) :
    qOk6 childPlan childOpens lay = true :=
  qOk6_of_S streamOk_P17T24 (qOkS6_mono qOkS_P17T24 hm hK ha)

/-- The changed lane group is one ground sample and four further draws at grind 3. -/
theorem laneGroupAdmitted24 : Lvm6.Params.admits 5 3 = true := by decide

theorem laneGroupError24 : errG 3 5 ≤ ((7 * (2 : ℝ≥0)⁻¹ ^ 131 : ℝ≥0) : ℝ≥0∞) :=
  errG_le_εI laneGroupAdmitted24

/-- The fixed PARAM rows, with row 2 replaced by the tape lane group. Row 7 is unused by T24. -/
def paramRows24 : List (ℕ × ℕ) := Params17.groups.set 2 (5, 3)

theorem paramRowsAdmitted24 : paramRows24.all (fun (count, grind) ↦ Params.admits count grind) = true := by
  decide +kernel

end R15.Schedule

#print axioms Lvm6.Node.R14.checkedPlan24
#print axioms R15.Schedule.fsLenOK_P17T24
#print axioms R15.Schedule.blocks_P17T24
#print axioms R15.Schedule.wideShape
#print axioms R15.Schedule.qOk_P17T24
#print axioms R15.Schedule.piLen_P17T24
#print axioms R15.Schedule.qV_P17T24
