-- New for lvm6 (PORT17 L1): `Q_link`'s static checks at `P17` (`Lvm6QLinkP18`'s form, KDQ's memo pattern), the
-- openings' literal (`Lvm6QFast.opensTabP18`'s form) and the simulation's static facts (`Lvm6QDriveV.simOK_P18`'s).
import Lvm6QLink
import Lvm6QFast
import Lvm6QDriveV
import Lvm6P17Memo
import Lvm6Plan2Memo

/-!
# `Q_link`'s static checks at `P17` (Strike 2B, `M = 22`)

The plan of `P17`'s schedule (`planOf`, `phiVars = 43`, `|HDR| = 824`, the seed `a₀ ‖ HDR` of 856 bytes, 3263
entries) passes the bridge's stream facts (`streamOkL6`), its openings `opens6` match it (`opensOK`), and `qOk6`
holds at **every** layout with `m ≥ 16`, `K ≥ 6`, `aQ ≥ 11` (CD's `STREAM` at `P17` is `2^16` words, `m = 16`).
Each check rewrites `planOf P17` and `opensP17` to their literals (`planP17`, `opensTabP17`) and decides
the kernel-friendly copy of the check (`Lvm6QFast`), so no check rebuilds the plan.

**`cdConsts_P17`**: CD's constants at `P17` (`sB = 31 * 2^11`, `STREAM = 2^16` words) against the plan.

**`simOK_P17`**: the static facts of `V_S`'s simulation (`Lvm6QDriveV.simOK`) hold at `P17`.
-/

set_option autoImplicit false

namespace Lvm6

open Q

/-- **The openings of `P17`'s plan**, written out. -/
noncomputable def opensTabP17 : List Open6Q :=
  ([
    ⟨1066, 75, 192, 15, 20, 1052, 6, 2, 32⟩,
    ⟨2297, 46, 256, 14, 18, 2289, 7, 1034, 32⟩,
    ⟨3001, 29, 256, 14, 17, 2996, 7, 2275, 32⟩
  ] : List Open6Q)

/-- **The openings of `P17`'s plan are `opensTabP17`.** -/
theorem opens6_P17 : opens6 (lvOf P17) (itsOf P17) = opensTabP17 := by
  unfold itsOf
  rw [sched6_P17_eq]
  decide +kernel

end Lvm6

namespace Lvm6.Q

open Lvm.QLink

/-- The openings of `P17`'s plan. -/
def opensP17 : List Open6Q := Lvm6.Plan2.opens2S

/-- **`opensP17` is the literal `opensTabP17`.** -/
theorem opensP17_eq : opensP17 = Lvm6.Plan2.opensTab2 := Lvm6.Plan2.opens2S_eq

theorem streamOkP17 : streamOkL6 Lvm6.Plan2.plan2S = true := by
  rw [Lvm6.Plan2.plan2S_eq, streamOkL6_eq_F]
  decide +kernel

theorem opensOKP17 : opensOK Lvm6.Plan2.plan2S opensP17 = true := by
  rw [Lvm6.Plan2.plan2S_eq, opensP17_eq, opensOK_eq_F]
  decide +kernel

theorem qOkSP17 : qOkS6 Lvm6.Plan2.plan2S opensP17 16 6 11 = true := by
  rw [Lvm6.Plan2.plan2S_eq, opensP17_eq, qOkS6_eq_F]
  decide +kernel

/-- **`qOk6` at `P17`**, for every layout with `m ≥ 16`, `K ≥ 6`, `aQ ≥ 11` (CD at `P17`: `m = 16`). -/
theorem qOkP17 (lay : Layout6) (hm : 16 ≤ lay.m) (hK : 6 ≤ lay.K) (haQ : 11 ≤ lay.aQ) :
    qOk6 Lvm6.Plan2.plan2S opensP17 lay = true :=
  qOk6_of_S streamOkP17 (qOkS6_mono qOkSP17 hm hK haQ)

/-- **CD's constants against the plan at `P17`** (`sB = 31 * 2^11`, `STREAM = 2^16`). -/
theorem cdConsts_P17 :
    Lvm6.P17.phiVars = 43 ∧ Lvm6.hdrLen Lvm6.P17 = 824 ∧ (Lvm6.Plan2.plan2S.getD 0 default).len = 7 ∧
      (Lvm6.Plan2.plan2S.getD 1 default).len = 856 ∧ 2 ≤ Lvm6.Plan2.plan2S.length ∧
      17 * nBlk (hashedLen6 Lvm6.Plan2.plan2S) ≤ 31 * 2 ^ 11 ∧ 31 * 2 ^ 11 + 2 * 597 ≤ 2 ^ 16 := by
  rw [Lvm6.Plan2.plan2S_eq]
  decide +kernel

/-- **The static facts hold at `P17`.** -/
theorem simOK_P17 : simOK Lvm6.P17 = true := by
  unfold simOK
  rw [planOf_P17.1, Lvm6.planOf_P17_eq, Lvm6.sched6_P17_eq]
  decide +kernel

end Lvm6.Q
