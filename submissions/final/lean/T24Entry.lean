/-
  CryptoOps RECURSION (2026-12-11): the T24 entry's deployed verifier on PR #78
  (`85abf755b99007bb73f9af3f2999418ef5875fec`).

  The R10 Gate A T24 layout and class table are compiled in (`Lvm6Data24Lay`, `Lvm6Data24Phi`, generated from the
  files with sha256 `7174519d…fb04` and `7ac2841a…2d`). `inst24` decodes them once per process (a top-level
  constant), and `flag24` (the 11 T24 guard conjuncts `staticOkT24`, `capInB24`, `regChkB24`) is evaluated once per
  process, as PR #78's `flagB`/`guard6`. The deployed step verifier `VSE` is R11's `VScU3T24` (`T24B.lean`, frozen)
  on that instance, behind `flag24`: shape-B (step-16) proofs by `VSBcompact24`, node proofs by R10's `VSc24N`.

  `submissionT24` sets only `V`. Its extractor fields are still PR #78's (`EXU3C`/`extXU3C` on the parent's child
  format): the T24 extractor is an open certificate obligation, so this module is a candidate, not a submission.
  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24B
import Lvm6Data24Lay
import Lvm6Data24Phi

set_option autoImplicit false

namespace Lvm6.V.T24E

open RecursionFast

/-- **The deployed T24 instance** (the compiled-in layout and class table, decoded once per process). -/
def inst24 : Option (Lvm6.Ty.TInst6 × Lvm6.V.PT) :=
  Lvm6.V.T24N.tiOfHex Lvm6.Data24.layHex24 Lvm6.Data24.phiHex24

/-- **The deployed flag**, one constant (evaluated once per process, as PR #78's `flagB`). -/
def flag24 : Bool :=
  match inst24 with
  | some (Ti, P) => Lvm6.V.T24B.flagB24 Ti P
  | none => false

/-- **The deployed step verifier**: `VScU3T24` on the compiled-in instance, behind `flag24`. -/
def VSE : Lvm.T.SProg := fun vk c π =>
  match inst24 with
  | some (Ti, P) => if flag24 = true then Lvm6.V.T24B.VScU3T24 Ti P vk c π else .ret false
  | none => .ret false

/-- The candidate submission: `V` behind the kind test, as PR #78's (`VwithS`). Extractor fields: PR #78's (open). -/
def submissionT24 : Submission := { Lvm6.CompactB.submissionCompact with V := Lvm6.VTw.VwithS VSE }

end Lvm6.V.T24E
