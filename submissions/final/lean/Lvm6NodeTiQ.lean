-- New for lvm6 (INT5): the deployed base with the fast build as its field, for compiled code.
import Lvm6NodeTi
import Lvm6GspKsW

/-!
# The deployed `TyBase6`, built fast (`tyBaseOfQ`)

* `tiOfLQ lay`: `tiOfL lay` with `progQ6F lay` and GSP's `KS` map on a window table `ksWT (cowTbl lay)`;
  **`tiOfLQ_eq : tiOfLQ lay = tiOfL lay`** (`progQ6F_eq`, `ksWT_eq`).
* **`tyBaseOfQ lay P`**: its `TyBase6` (`tyBaseOfQ_eq : tyBaseOfQ lay P = tyBaseOf lay P`).
* `tiOfLM lay p`/`tyBaseOfQM lay p h P` take the built program `p = progQ6F lay` as an argument;
  **`progQ6_6 = progQ6F layQ6`** is one load-time constant read by `base6`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Ti

open Lvm6.Node.Dep Lvm6.BF

/-- `tiOfLQ`'s instance on a given program `p` (the deployed base passes the load-time constant `progQ6_6`). -/
def tiOfLM (lay : Lvm.Typed.Lay) (p : Lvm.Loop.Program) : Ty.TInst6 :=
  ⟨p, lay, regW6 (regTgt lay) lay .com, Lvm6.Gsp.ksWT (Lvm6.Gsp.cowTbl lay), regW6 (regTgt lay) lay .sflat,
    regW6 (regTgt lay) lay .sigma, fun _ ↦ 0⟩

/-- `tiOfL` with the fast build of the program (`progQ6F`). -/
def tiOfLQ (lay : Lvm.Typed.Lay) : Ty.TInst6 := tiOfLM lay (progQ6F lay)

theorem tiOfLQ_eq (lay : Lvm.Typed.Lay) : tiOfLQ lay = tiOfL lay := by
  simp only [tiOfLQ, tiOfLM, tiOfL, progQ6F_eq, Lvm6.Gsp.ksWT_eq]

theorem tiOfLM_eq (lay : Lvm.Typed.Lay) {p : Lvm.Loop.Program} (h : p = progQ6F lay) :
    tiOfLM lay p = tiOfL lay := by
  subst h
  exact tiOfLQ_eq lay

/-- **The deployed base, built fast, on a given build** `p` (`= progQ6F lay`): `tyBaseOf lay P` with
`tiOfLM lay p` as its instance. -/
def tyBaseOfQM (lay : Lvm.Typed.Lay) (p : Lvm.Loop.Program) (h : p = progQ6F lay)
    (P : Lvm6.V.PT) : Lvm6.V.TyBase6 where
  Ti := tiOfLM lay p
  P := P
  bs := regBase6 lay .sflat
  bg := regBase6 lay .sigma
  mapsReg := by rw [tiOfLM_eq lay h]; exact (tyBaseOf lay P).mapsReg

/-- **The deployed base, built fast**: `tyBaseOf lay P` with `tiOfLQ lay` as its instance. -/
def tyBaseOfQ (lay : Lvm.Typed.Lay) (P : Lvm6.V.PT) : Lvm6.V.TyBase6 := tyBaseOfQM lay (progQ6F lay) rfl P

/-- Two bases with the same instance, table and stream bases are equal (the other fields are proofs). -/
theorem tyBase6_ext {B B' : Lvm6.V.TyBase6} (hT : B.Ti = B'.Ti) (hP : B.P = B'.P) (hs : B.bs = B'.bs)
    (hg : B.bg = B'.bg) : B = B' := by
  cases B
  cases B'
  cases hT
  cases hP
  cases hs
  cases hg
  rfl

/-- `tyBaseOfQM` is `tyBaseOf`, for every build equal to `progQ6F lay`. -/
theorem tyBaseOfQM_eq (lay : Lvm.Typed.Lay) {p : Lvm.Loop.Program} (h : p = progQ6F lay)
    (P : Lvm6.V.PT) : tyBaseOfQM lay p h P = tyBaseOf lay P :=
  tyBase6_ext (tiOfLM_eq lay h) rfl rfl rfl

/-- **It is `tyBaseOf`.** -/
theorem tyBaseOfQ_eq (lay : Lvm.Typed.Lay) (P : Lvm6.V.PT) : tyBaseOfQ lay P = tyBaseOf lay P :=
  tyBaseOfQM_eq lay rfl P

/-- **The deployed program, built once at load time** (`progQ6F layQ6`). -/
def progQ6_6 : Lvm.Loop.Program := progQ6F Lvm6.Node.LayQ.layQ6

end Lvm6.Node.Ti
