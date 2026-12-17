-- New for lvm6 (WP MBT, item 3). The deployed typed instance's base `tiOf6 P : TyBase6`: the program `progQ6 layQ6`
-- (NODE3's `famQ6` at LAY5's `bOf` and NODE3's lanes `lanesD`), the layout `layQ6` (the exporter's two passes),
-- the region targets `regTgt`, and the class table `P`. Compiled code builds `progQ6` by ST-5's fast twin through
-- `tyBaseOfQ` (`Lvm6NodeTiQ`, `Lvm6NodeBuildF`).
import Lvm6VGuard
import Lvm6NodeLay
import Lvm6NodeBuildF

/-!
# The deployed `TyBase6` (`tiOf6`)

* **`tiOfL lay`**: the deployed typed instance on a layout: `progQ6 lay`, the region maps `regW6 (regTgt lay)`,
  `KS` by KSA's `ksWOf lay`, no `QLT` region (`qltV = 0`).
* **`tyBaseOf lay P`**: its `TyBase6`. The `S_flat`/`σ` bases are the layout's first regions of those sources
  (`tyLayOkRB` checks them); everything else about `lay` is the guard's (`staticOk6`).
* **`tiOf6 P = tyBaseOf layQ6 P`**; `P` is the exporter's class table, checked by `phiChk`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Ti

open Lvm6.Node.Dep Lvm6.Node.LayQ

/-- The base of the first region of source `s` (`0` if none). -/
def regBase6 (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : ℕ :=
  ((lay.yregs.find? fun r => r.src == s).map (·.base)).getD 0

/-- **The deployed typed instance on a layout**: the program `progQ6 lay`, the region targets `regTgt lay`,
no `QLT` region. -/
def tiOfL (lay : Lvm.Typed.Lay) : Ty.TInst6 :=
  ⟨progQ6 lay, lay, regW6 (regTgt lay) lay .com, ksWOf lay, regW6 (regTgt lay) lay .sflat,
    regW6 (regTgt lay) lay .sigma, fun _ ↦ 0⟩

/-- **The `TyBase6` of a layout and a class table.** -/
def tyBaseOf (lay : Lvm.Typed.Lay) (P : Lvm6.V.PT) : Lvm6.V.TyBase6 where
  Ti := tiOfL lay
  P := P
  bs := regBase6 lay .sflat
  bg := regBase6 lay .sigma
  mapsReg := ⟨rfl, rfl, rfl⟩

/-- **The deployed typed instance's base** (class table `P`, the exporter's `.cls`, checked by `phiChk`). -/
def tiOf6 (P : Lvm6.V.PT) : Lvm6.V.TyBase6 := tyBaseOf layQ6 P

theorem tiOf6_Q (P : Lvm6.V.PT) : (tiOf6 P).Ti.Q = progQ6 layQ6 := by
  unfold tiOf6 tyBaseOf tiOfL; rfl
theorem tiOf6_P (P : Lvm6.V.PT) : (tiOf6 P).P = P := by
  unfold tiOf6 tyBaseOf tiOfL; rfl

end Lvm6.Node.Ti
