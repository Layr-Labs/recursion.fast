-- New for every H(0) (Δ5 C4). The deployed H(0) base: the H(0) instance on a given build of `progQ6HF`
-- (`Lvm6NodeTiQ` at H(0)), and the load-time build `progQ6_6H` on `layQ6H`. Additive.
import Lvm6NodeTiQ
import Lvm6NodeBuildFH
import Lvm6NodeLayH

/-!
# The deployed H(0) `TyBase6` (`tyBaseOfQMH`)

* **`regW6_H`**: off the `KS` regions, the H(0) word maps are the leader's (`regTgtH` and `regTgt` differ only on
  `KS` regions), so the H(0) instance meets `MapsReg`.
* **`tyBaseOfQMH lay p h P`**: the base with instance `tiOfLMH lay p` (`p = progQ6HF lay`), class table `P`;
  **`tyBaseOfQMH_Ti`**: its instance is `tiOfLH lay`.
* **`progQ6_6H`** `= progQ6HF layQ6H`, built once at load time.
-/

set_option autoImplicit false

namespace Lvm6.Node.Ti

open Lvm.Typed Lvm6.Node.Dep Lvm6.BF

/-- **Off `KS`, the H(0) word maps are the leader's.** -/
theorem regW6_H (lay : Lay) (s : YSrc) (hs : s ≠ .ks) : regW6 (regTgtH lay) lay s = regW6 (regTgt lay) lay s := by
  funext y
  unfold regW6
  split
  · rename_i r hr
    have h := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [regTgtH_eq (h.1 ▸ hs)]
  · rfl

/-- **The deployed H(0) base, built fast, on a given build** `p` (`= progQ6HF lay`). -/
def tyBaseOfQMH (lay : Lay) (p : Lvm.Loop.Program) (_h : p = progQ6HF lay) (P : Lvm6.V.PT) : Lvm6.V.TyBase6 where
  Ti := tiOfLMH lay p
  P := P
  bs := regBase6 lay .sflat
  bg := regBase6 lay .sigma
  mapsReg := ⟨regW6_H lay .com (by decide), regW6_H lay .sflat (by decide), regW6_H lay .sigma (by decide)⟩

/-- **Its instance is `tiOfLH lay`** (the H(0) program `progQ6H lay`). -/
theorem tyBaseOfQMH_Ti (lay : Lay) {p : Lvm.Loop.Program} (h : p = progQ6HF lay) (P : Lvm6.V.PT) :
    (tyBaseOfQMH lay p h P).Ti = tiOfLH lay := by
  subst h
  exact tiOfLQH_eq lay

/-- **The deployed H(0) program, built once at load time** (`progQ6HF layQ6H`). -/
def progQ6_6H : Lvm.Loop.Program := progQ6HF Lvm6.Node.LayQ.layQ6H

end Lvm6.Node.Ti
