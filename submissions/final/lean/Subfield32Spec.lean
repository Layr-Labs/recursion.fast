-- Shape B composed verifier program (`A3b`: `M_32 = 22`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`),
-- `W = h31` `E(13)`, 2 shared-`(f[4], g[8])` `Ring32` 32-slice claims).
import Subfield32Good
import Lvm6VTwBProg
import Lvm6PhBClaims

set_option autoImplicit false

namespace Lvm6.Subfield32.SpecB
open Lvm6.ProgB Lvm6.V
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (c0 c1 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun sp ↦ PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc >>= fun o ↦
    frobEndB sp o >>= fun fb ↦
    VerifierProgram.require (1 + (c0 :: c1 :: ty o).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B fb (c0 :: c1 :: ty o) >>= fun cl ↦
        Lvm6.Subfield32.Deployed.whirPB cl

/-- **The composed shape-B program** of header bytes `x` (zero `p_B`: starts directly at `commitB`). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  commitB >>= fun c ↦ restB (iB (hdrView P17B x)) (tyC (hdrView P17B x)) c.1 c.2

/-- **The decision of `progB`** on the driver's transcript (newest first). -/
noncomputable def FBspec (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB P17B)))) (acc.map (V.NV.val π)).reverse

end Lvm6.Subfield32.SpecB
