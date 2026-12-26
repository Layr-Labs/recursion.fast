-- New for every H(0) (Δ5 C1): `Q_link`'s static checks at `P17H` (the leader's `Lvm6QLinkP17` at H(0)) and the
-- H(0) openings' literal.
import Lvm6QLink
import Lvm6QFast
import Lvm6P17MemoH

/-!
# `Q_link`'s static checks at `P17H`

The H(0) plan (`planOfH P17H`, 3,294 entries) passes the bridge's stream facts (`streamOkL6`), its openings
(`opens6` over `sched6H P17H`) match it (`opensOK`), and `qOkS6` holds at `m = 16`, `K = 6`, `aQ = 11`, the leader's
constants. Each check rewrites the plan and the openings to their literals (`planP17H`, `opensTabP17H`) and decides
the kernel-friendly copy (`Lvm6QFast`).

**`opensTabP17H_groups`**: the openings are `layoutH`'s groups (`i0` = 946, 2,161, 2,850: the leader's 992, 2,207,
2,896 less the 46 entries the H(0) tree part drops).
-/

set_option autoImplicit false

namespace Lvm6

open Q

/-- **The openings of the H(0) plan**, written out. -/
noncomputable def opensTabP17H : List Open6Q :=
  ([
    ⟨1007, 30, 208, 23, 24, 1000, 5, 2, 32⟩,
    ⟨1755, 20, 256, 23, 24, 1750, 5, 982, 32⟩,
    ⟨2249, 15, 512, 22, 23, 2246, 5, 1736, 32⟩
  ] : List Open6Q)

/-- **The H(0) openings are `opensTabP17H`.** -/
theorem opens6_P17H : opens6 (lvOf P17H) (itsOfH P17H) = opensTabP17H := by
  unfold itsOfH
  rw [sched6H_P17H_eq]
  decide +kernel

end Lvm6

namespace Lvm6.Q

/-- **The H(0) openings** (`opens6` over the H(0) schedule). -/
def opensP17H : List Open6Q := opens6 (lvOf Lvm6.P17H) (itsOfH Lvm6.P17H)

/-- **`opensP17H` is the literal `opensTabP17H`.** -/
theorem opensP17H_eq : opensP17H = Lvm6.opensTabP17H := Lvm6.opens6_P17H

/-- **The H(0) openings are `layoutH`'s groups.** -/
theorem opensTabP17H_groups : Lvm6.opensTabP17H = Multiproof.SmallCaps.layoutH.groups := by
  rw [← Lvm6.opens6_P17H]
  exact Multiproof.SmallCaps.groups_P17H

/-- **The H(0) openings' first entries**: 46 before the leader's (`opensTabP17`). -/
theorem opensTabP17H_i0 :
    Lvm6.opensTabP17H.map (·.i0) = [1007, 1755, 2249] ∧
      Lvm6.opensTabP17.map (·.i0) = (Lvm6.opensTabP17H.map (·.i0)).map (· + 46) := by
  decide +kernel

/-- **The H(0) plan passes the bridge's stream facts.** -/
theorem streamOkP17H : streamOkL6 (planOfH Lvm6.P17H) = true := by
  rw [Lvm6.planOfH_P17H_eq, streamOkL6_eq_F]
  decide +kernel

/-- **The H(0) openings match the H(0) plan.** -/
theorem opensOKP17H : opensOK (planOfH Lvm6.P17H) opensP17H = true := by
  rw [Lvm6.planOfH_P17H_eq, opensP17H_eq, opensOK_eq_F]
  decide +kernel

/-- **`qOkS6` at `P17H`** (`m = 16`, `K = 6`, `aQ = 11`). -/
theorem qOkSP17H : qOkS6 (planOfH Lvm6.P17H) opensP17H 16 6 11 = true := by
  rw [Lvm6.planOfH_P17H_eq, opensP17H_eq, qOkS6_eq_F]
  decide +kernel

end Lvm6.Q
