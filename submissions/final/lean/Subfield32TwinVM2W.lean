import Subfield32Spec
import Subfield32TwinVS1Wh
import Subfield32Good
import Lvm6VM2W
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm.M3 Lvm6.Mb
open Lvm6.Ty (TInst6 TyInst6)

theorem valAtFB_eq : valAtFB = valAtFH := by
  funext κ ℓ rs hi p lane
  simp only [valAtFB, valAtFH, foldRowFB_eq]

theorem valsMidFB_eq : valsMidFB = valsMidFH := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFB, valsMidFH, valAtFB_eq]

theorem glueFB_eq : glueFB = glueFH := by
  funext ko t φ zv lam pk y
  simp only [glueFB, glueFH, colGoB_eq]

end Lvm6.Subfield32.Fast
