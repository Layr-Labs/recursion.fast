import Subfield32Domain
import CompactBVerify
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)

@[inline] def kOfNat (n : ℕ) : FK := ⟨(Lvm6.Subfield32.encode n).toUInt64⟩

@[inline] def eF (n : ℕ) : FK := kOfNat (2 ^ n)

def rootsUpTo : ℕ → List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]

def rootsN : List FK := rootsUpTo 20

def invRootsN : List FK := rootsN.map (·⁻¹)

def nwFH (a : FK) : List FK := List.zipWith (· * ·) (vanL rootsN a) invRootsN

def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

def valsMidFB (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF z π r r.os[(k : ℕ)]?)

def glueFB (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

end Lvm6.Subfield32.Fast
