-- Wave 1A R-A objects: `staticOk6H_at`, `guard6HG`, `guard6HG_ok`, `SGood6H`, `rest6H`, `phasesWH`.
import Lvm6VGuardAt
import Lvm6VGuard6H
import Lvm6HeadH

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

/-- **The sponge relation of the Wave 1A stack**: `SGood6At` over `contRows6H` (`Bh = 2,027`). -/
def SGood6H (q : Stack) : Prop := SGood6At SP.contRows6H q

/-- **The relation `rest` of the Wave 1A node** at the facts `o`: `SGood6H` and `Ty.TGood6 (inst6H B o x)`. -/
def rest6H (B : TyBase6) (o : StaticOk6H B) (x : Hdr) (q : Stack) : Prop :=
  SGood6H q ∧ Ty.TGood6 (inst6H B o x) q

/-- **The certificate's phases at Wave 1A**: `phases6H` with `whirAt Whir.whirP`. -/
noncomputable def phasesWH (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6H inst (whirAt Whir.whirP)

end Lvm6.V
