import Subfield32Spec
import Subfield32TwinFVTwin
import Subfield32Good
import Lvm6VS1Wh
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

theorem nwFH_eq : nwFH = nwF := by
  funext a
  have hl : rootsN.length = 20 := (rootsUpTo_spec 20).1
  have hv : (vanL rootsN a).length = 21 := by rw [vanL_length, hl]
  have hi : invRootsN.length = 20 := by rw [invRootsN, List.length_map, hl]
  apply List.ext_getElem
  · simp only [nwFH, nwF, List.length_zipWith, hv, hi, List.length_ofFn]
    rfl
  · intro i h1 h2
    simp only [nwFH, List.length_zipWith, hv, hi] at h1
    simp only [nwFH, nwF, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (vanL rootsN a).length by omega),
      List.getElem?_eq_getElem (show i < invRootsN.length by omega), Option.getD_some, fkMulB_eq]

def valAtFH (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

theorem valAtFH_eq : valAtFH = valAtF := by
  funext κ ℓ rs hi p lane
  simp only [valAtFH, valAtF, nwFH_eq]

def valsMidFH (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFH κ ℓ rs hi (posNF h c qv k) (laneF32 z π r r.os[(k : ℕ)]?)

theorem valsMidFH_eq : valsMidFH = valsMidF := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFH, valsMidF, valAtFH_eq]

def glueFH (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGo (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFH_eq : glueFH = glueF := by
  funext ko t φ zv lam pk y
  simp only [glueFH, glueF, nwFH_eq, colGo_eq]

end Lvm6.Subfield32.Fast
