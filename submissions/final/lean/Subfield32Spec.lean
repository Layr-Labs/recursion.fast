import DPackBOpen
import Subfield32Good
import Lvm6VTwBProg
set_option autoImplicit false
namespace Lvm6.Subfield32.SpecB
open Lvm6.ProgB Lvm6.V
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring
noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun s ↦ PhB.typedProgB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB >>= fun o ↦
    VerifierProgram.require (2 + (c0 :: (s.claims ++ ty o)).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B s.slices o.ptr (c0 :: (s.claims ++ ty o)) >>= fun cl ↦ Lvm6.Subfield32.Deployed.PackB.program cl

/-- **The composed shape-B program** of header bytes `x` (SPEC-B v1 §2 order). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  e2Reads phiVarsE >>= fun pB ↦ commitB >>= fun c0 ↦ restB (iB (hdrView P17B x)) (tyC (hdrView P17B x)) pB c0

/-- **The decision of `progB`** on the driver's transcript (newest first). -/
noncomputable def FBspec (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB P17B)))) (acc.map (V.NV.val π)).reverse

end Lvm6.Subfield32.SpecB
