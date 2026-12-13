import Commit26
import Lvm6VTwBProg
set_option autoImplicit false
namespace Lvm6.Subfield32.SpecB.B26
open Lvm6.ProgB Lvm6.V
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring
noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 c1 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun s ↦ PhB.typedProgB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB >>= fun o ↦
    VerifierProgram.require (2 + (c0 :: c1 :: (s.claims ++ ty o)).length ≤ _root_.Wide.P17Bwide.J₀) >>= fun _ ↦
      ringPhaseB _root_.Wide.P17Bwide s.slices o.ptr (c0 :: c1 :: (s.claims ++ ty o)) >>= fun cl ↦ Lvm6.Subfield32.Deployed.B26.whirPB cl

/-- **The composed shape-B program** of header bytes `x` (SPEC-B v1 §2 order). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  e2Reads phiVarsE >>= fun pB ↦ commitWide >>= fun c ↦
    restB (iB (hdrView _root_.Wide.P17Bwide x)) (tyC (hdrView _root_.Wide.P17Bwide x)) pB c.1 c.2

/-- **The decision of `progB`** on the driver's transcript (newest first). -/
noncomputable def FBspec (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB _root_.Wide.P17Bwide)))) (acc.map (V.NV.val π)).reverse

end Lvm6.Subfield32.SpecB.B26
