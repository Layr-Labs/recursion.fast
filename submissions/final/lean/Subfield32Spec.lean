-- Shape B composed verifier program (`M = 22`, 43L `W = h42`, `rf7`: the typed zerocheck and wiring ride the sponge
-- core's rounds, then the typed end; `rf6`: the Frobenius switch on the sponge's and the planes' bit-linear claims,
-- then the batch).
import Subfield32Good
import Lvm6PhBRing
import Lvm6PhBClaims

set_option autoImplicit false

namespace Lvm6.Subfield32.SpecB
open Lvm6.ProgB Lvm6.V
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 c1 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyR >>= fun s ↦ PhB.typedEndB i.Ti i.pwA (i.pwB pB) i.acc pB s.2 >>= fun o ↦
    frobEndB s.1.bit (PhB.wBitOf o) >>= fun fin ↦
      VerifierProgram.require ((c0 :: c1 :: (s.1.claims ++ ty o)).length + 1 ≤ P17B.J₀) >>= fun _ ↦
        ringPhaseB P17B fin (c0 :: c1 :: (s.1.claims ++ ty o)) >>= fun cl ↦
          Lvm6.Subfield32.Deployed.whirPB cl

/-- **The composed shape-B program** of header bytes `x` (SPEC-B §2 order). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  e2Reads phiVarsE >>= fun pB ↦ commitB >>= fun c ↦
    restB (iB (hdrView P17B x)) (tyC (hdrView P17B x)) pB c.1 c.2

/-- **The decision of `progB`** on the driver's transcript (newest first). -/
noncomputable def FBspec (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB P17B)))) (acc.map (V.NV.val π)).reverse

end Lvm6.Subfield32.SpecB
