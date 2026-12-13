import Subfield32Spec
import Subfield32TwinVTwBF
import Subfield32Good
import Lvm6VTwBFast
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset
open Lvm.E2V
open Lvm6.QD (pubBase onesOf)
open Lvm6.Node.Mb (seedBlocks6)

theorem fMidBW_eq : fMidBW = fMidW := by
  funext gOd wd' i ko ℓ h h' kq t c gQ z frest φ σ
  simp only [fMidBW, fMidW, valsMidFB_eq, valsMidFH_eq, glueFB_eq, glueFH_eq]

theorem finRowsOKBW_eq : finRowsOKBW = finRowsOKW := by
  funext ℓ h c t τ π rs s qv r
  simp only [finRowsOKBW, finRowsOKW, foldRowFB_eq, nwFH_eq, fpolyEvalB_eq]

theorem fFinBBW_eq : fFinBBW = fFinBW := by
  funext gF gQ i ℓ h c t kq τ φ σ
  simp only [fFinBBW, fFinBW, finRowsOKBW_eq, mleFoldB_fun]

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fMidBW_eq, fFinBBW_eq]

theorem packedProgram_eq : packedProgram = PackB.program := by
  funext phi C
  simp only [packedProgram, packedShort, packedRest, PackB.program, PackB.shortF, PackB.restF, fMidBW_eq, fFinBBW_eq, valsMidFB_eq, valsMidFH_eq, glueFB_eq, glueFH_eq]
  rfl

theorem fProgBB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    fProgBB iB ev tyF pwS = fProgB iB ev tyF := by
  funext x
  unfold fProgBB fProgB fRestBB fRestB
  have e : ∀ pB, (fun y => (pwS x pB y).f) = (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :=
    fun pB => funext fun y => h x pB y
  simp only [fTypedProgBBS_eq, e, fCommitBB_eq, fSpongeBodyBB_eq, fTypedProgBB_eq, fRingPhaseBB_eq, packedProgram_eq]

theorem FBcB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    FBcB iB ev tyF pwS = FBc iB ev tyF := by
  funext π acc
  simp only [FBcB, FBc, fProgBB_eq iB ev tyF pwS h]
  rfl

end Lvm6.Subfield32.Fast
