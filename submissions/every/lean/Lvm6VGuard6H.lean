-- New for every H(0) (Δ5 C4). The deployed H(0) guard: the H(0) layout `layQ6H` and class table `phiP6H` through
-- `tyBaseOfQMH`, the guard `staticOk6HC` with the H(0) pointer cache, and the typed instance its proof builds.
-- Additive: `Lvm6VGuard6` at H(0).
-- Δ6 swap: the leader modules named here as sources (`Lvm6VGuard6`) were removed in the swap.
import Lvm6VGuardH
import Lvm6NodeTiQH
import Lvm6VPhiP6H
import SmallCapsFastReader
import Lvm6VPhiReg

/-!
# The deployed H(0) guard

* **`base6H`** = `tyBaseOfQMH layQ6H progQ6_6H rfl phiP6H`; **`base6H_Ti`**: its instance is `tiOfLH layQ6H`.
* **`guard6H`** = `staticOk6HC layR6H pS0H base6H`; **`guard6H_ok`**: `guard6H = true` gives `StaticOk6H base6H`.
* **`inst6H B o x`**: the typed instance at header `x` from the H(0) guard's facts `o` (`inst6` at H(0));
  **`inst6FH`**: with the public words read from an array (`inst6FH_eq`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast

/-- **The deployed H(0) `TyBase6`**: the H(0) layout and the H(0) class table (untrusted, checked by `phiChkG`). -/
def base6H : TyBase6 := Lvm6.Node.Ti.tyBaseOfQMH Lvm6.Node.LayQ.layQ6H Lvm6.Node.Ti.progQ6_6H rfl phiP6H

theorem base6H_Ti : base6H.Ti = Lvm6.Node.Ti.tiOfLH Lvm6.Node.LayQ.layQ6H :=
  Lvm6.Node.Ti.tyBaseOfQMH_Ti _ _ _

/-- **The deployed H(0) guard.** -/
def guard6H : Bool := staticOk6HC Lvm6.Node.LayQ.layR6H Lvm6.Node.LayQ.pS0H base6H

theorem guard6H_ok (h : guard6H = true) : StaticOk6H base6H := staticOk6HC_ok Lvm6.Node.LayQ.pS0H_eq h

/-- **The deployed H(0) region shift check** (arity-0 constant, evaluated once at startup). -/
def regsOk6H : Bool := regsOkB base6H.Ti

/-- **The H(0) typed instance at a header** (public words `pwOf` of the header's bytes, accumulator `accFix`), built
from the H(0) guard's facts. -/
def inst6H (B : TyBase6) (o : StaticOk6H B) (x : Hdr) : Ty.TyInst6 :=
  ⟨B.Ti, QD.pwOf B.Ti (Lvm6.hdrBytes x), accFix x, ⟨o.lay, o.one⟩, o.maps, accFix_len x⟩

/-- `inst6H` with the public words read from an array (`inst6F` at H(0)). -/
def inst6FH (B : TyBase6) (o : StaticOk6H B) (x : Hdr) : Ty.TyInst6 :=
  let pb := QD.pubBase B.Ti
  { inst6H B o x with pw := Lvm6.Cert.pwOfW pb (Lvm6.hdrBytes x).toArray }

theorem inst6FH_eq (B : TyBase6) (o : StaticOk6H B) : inst6FH B o = inst6H B o := by
  funext x
  simp only [inst6FH, Lvm6.Cert.pwOfW_eq, Lvm6.Cert.pwOfA_toArray]
  rfl

end Lvm6.V
