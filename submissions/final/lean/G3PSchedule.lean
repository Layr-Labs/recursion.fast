import T24Sched
import Lvm6FSGroup

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace R8T24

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

theorem shapeOKS_P17T24 : shapeOKS P17T24 = true := by decide +kernel

theorem stackOK_P17T24 : stackOK P17T24 = true := by decide +kernel

theorem qV_P17T24 : Params17.qV ≤ 2 ^ 16 ∧
    (2 + V.queriesOf P17T24.levs childSchedule) * 3 / 2 ≤ Params17.qV := by
  rw [qS_P17T24]
  decide

theorem blocks_P17T24 : hashedLen6 childPlan = 565592 ∧ Lvm.KSponge.nBlk (hashedLen6 childPlan) = 4159 := by
  decide +kernel

theorem nonceCount_P17T24 : V.noncesOf childSchedule = 1160 := by decide +kernel

theorem streamOk_P17T24 : streamOkL6 childPlan = true := by
  rw [streamOkL6_eq_F]
  decide +kernel

theorem opensOK_P17T24 : opensOK childPlan childOpens = true := by
  rw [opensOK_eq_F]
  decide +kernel

theorem qOkS_P17T24 : qOkS6 childPlan childOpens 17 6 11 = true := by
  rw [qOkS6_eq_F]
  decide +kernel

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

end R8T24
