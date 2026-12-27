-- New for every H(0) (Δ6 R-A, statements only): the H(0) instances of the guard-generic objects (`Lvm6VGuardAt`):
-- the H(0) guard's facts as `StaticOk6At`, the H(0) sponge relation `SGood6H`, the relation `rest6H`, the H(0)
-- certificate phases `phasesWH` and their statement `Stmt.phaseSpecsWH`. Additive: no existing definition changes.
import Lvm6VGuardAt
import Lvm6VGuard6H
import Lvm6HeadH

/-!
# The H(0) R-A objects (Δ6 R-A)

* **`staticOk6H_at`**: `StaticOk6H B ↔ StaticOk6At powAnsH (planOfH P17H) bitsSpecs6H regsOfH KSAliasOkH B` (field
  by field). The Δ6 node proofs read the H(0) facts through it.
* **`guard6HG`**, **`guard6HG_ok`**: the H(0) guard as a function of the base (`staticOk6HC layR6H pS0H`), and its
  facts in the template's form; `guard6H = guard6HG base6H`.
* **`SGood6H`**: the sponge relation over the H(0) continuation rows `contRows6H` (`B = 2,967`).
* **`rest6H B o`**: the relation `rest` of the H(0) node at the facts `o : StaticOk6H B`: `SGood6H` and the typed
  relation of `inst6H B o`. With `inst6H` it is what S9′ `Stmt.node6VH_deployed` is applied to.
* **`phasesWH inst`**: the certificate's phases at H(0) (`phases6H` with the shape-keyed opening, as `phasesW`).
* **`Stmt.phaseSpecsWH inst`** (statement): `PhaseSpecs` of `phasesWH inst` at `SGood6H` and the typed relation of
  `inst`. It is the H(0) form of `phaseSpecsW`; its proof is Δ6's (the H(0) tree phase by S5, the H(0) sponge
  phase over `contRows6H`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Typed Lvm6.Node.Dep

/-- **The H(0) guard's facts are the template's** at the H(0) slots. -/
theorem staticOk6H_at (B : TyBase6) :
    StaticOk6H B ↔ StaticOk6At powAnsH (Lvm6.Q.planOfH Lvm6.P17H) bitsSpecs6H regsOfH KSAliasOkH B :=
  ⟨fun o ↦ ⟨o.lay, o.regs, o.phi, o.tyLay, o.one, o.maps,
      ⟨o.node.pow, o.node.cst, o.node.pub, o.node.noPub, o.node.bits, o.node.regCom, o.node.regKs, o.node.grd,
        o.node.ks⟩, o.streamRegs, o.asm⟩,
    fun o ↦ ⟨o.lay, o.regs, o.phi, o.tyLay, o.one, o.maps,
      ⟨o.node.pow, o.node.cst, o.node.pub, o.node.noPub, o.node.bits, o.node.regCom, o.node.regKs, o.node.grd,
        o.node.ks⟩, o.streamRegs, o.asm⟩⟩

/-- **The deployed H(0) guard as a function of the base**: `staticOk6HC` at the H(0) layout's pointer cache. -/
def guard6HG (B : TyBase6) : Bool := staticOk6HC Lvm6.Node.LayQ.layR6H Lvm6.Node.LayQ.pS0H B

/-- The H(0) guard's facts, in the template's form. -/
theorem guard6HG_ok (B : TyBase6) (h : guard6HG B = true) :
    StaticOk6At powAnsH (Lvm6.Q.planOfH Lvm6.P17H) bitsSpecs6H regsOfH KSAliasOkH B :=
  (staticOk6H_at B).mp (staticOk6HC_ok Lvm6.Node.LayQ.pS0H_eq h)

/-- **The sponge relation of the H(0) stack**: `SGood6At` over the H(0) continuation rows `contRows6H`. -/
def SGood6H (q : Stack) : Prop := SGood6At SP.contRows6H q

/-- **The relation `rest` of the H(0) node** at the facts `o`: the H(0) sponge relation and the typed relation of
`inst6H B o` at the header. -/
def rest6H (B : TyBase6) (o : StaticOk6H B) (x : Hdr) (q : Stack) : Prop :=
  SGood6H q ∧ Ty.TGood6 (inst6H B o x) q

/-- **The certificate's phases at H(0)**: `phases6H` with the typed phases of `inst`, ring switching and the
shape-keyed opening (`phasesW` at H(0)). -/
noncomputable def phasesWH (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6H (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (whirAt Whir.whirP)

end Lvm6.V

namespace Lvm6

open Lvm6.V

/-- **R-A, the H(0) phase statements** (statement; `phaseSpecsW` at H(0)): `PhaseSpecs` of `phasesWH inst` over
W1's seam `I6`, with the H(0) sponge relation and the typed relation of `inst`. Declared in `Lvm6` so that its name
is `Lvm6.Stmt.phaseSpecsWH`, like the other statements (RA-r1: a namespace change only). -/
def Stmt.phaseSpecsWH (inst : Hdr → Ty.TyInst6) : Prop :=
  PhaseSpecs (phasesWH inst) Whir.I6 (fun _ q => SGood6H q) (fun x q => Ty.TGood6 (inst x) q)

end Lvm6
