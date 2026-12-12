/-
  CryptoOps RECURSION R12 (2026-12-12): the T24 entry's deployed verifier, in a form the kernel never evaluates.

  R11's `Lvm6.V.T24E.VSE` matches directly on the compiled-in instance `inst24`. Any kernel definitional check that
  meets `match inst24 with …` evaluates the recursor's major premise, i.e. decodes the 13 MB compiled-in class table,
  and overflows. `VSEof o fl` is the same verifier as a function of the instance `o` and the flag `fl`; the deployed
  `VSD := VSEof inst24 flagD` with `flagD := flagOf inst24` has R11's behaviour: `VScU3T24` on the compiled-in
  instance behind the 11 T24 guard conjuncts, `capInB24` and `regChkB24`, each closed term evaluated once per process.
  The data (`Lvm6Data24Lay`, `Lvm6Data24Phi`, R10 Gate A) and `VScU3T24` are unchanged.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24Entry
import Lvm6WOnly

set_option autoImplicit false

namespace Lvm6.V.T24E

open RecursionFast Lvm.T

/-- The start-up flag of an instance (R11's `flag24`, as a function). -/
def flagOf : Option (Lvm6.Ty.TInst6 × V.PT) → Bool
  | some (Ti, P) => V.T24B.flagB24 Ti P
  | none => false

/-- The step verifier of an instance behind a flag (R11's `VSE`, as a function). -/
def VSEof (o : Option (Lvm6.Ty.TInst6 × V.PT)) (fl : Bool) : Lvm.T.SProg := fun vk c π =>
  match o with
  | some (Ti, P) => if fl = true then V.T24B.VScU3T24 Ti P vk c π else .ret false
  | none => .ret false

/-- **The deployed flag** (one closed constant, evaluated once per process). -/
def flagD : Bool := flagOf inst24

/-- **The deployed step verifier**: `VScU3T24` on the compiled-in instance, behind `flagD`. -/
def VSD : Lvm.T.SProg := VSEof inst24 flagD

theorem flagOf_some (Ti : Lvm6.Ty.TInst6) (P : V.PT) : flagOf (some (Ti, P)) = V.T24B.flagB24 Ti P := rfl

theorem VSEof_on (Ti : Lvm6.Ty.TInst6) (P : V.PT) {fl : Bool} (hf : fl = true) :
    VSEof (some (Ti, P)) fl = V.T24B.VScU3T24 Ti P := by
  subst hf
  rfl

theorem VSEof_off (Ti : Lvm6.Ty.TInst6) (P : V.PT) {fl : Bool} (hf : fl = false) :
    VSEof (some (Ti, P)) fl = Lvm6.W.VSoff := by
  subst hf
  rfl

theorem VSEof_none (fl : Bool) : VSEof none fl = Lvm6.W.VSoff := rfl

end Lvm6.V.T24E
