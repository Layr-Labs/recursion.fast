import Lvm6VTwBSp
import Lvm6VTwBClaims
import PackedBundle0237Part1
import PackedBundle0144Part1
import Lvm6FSCert
import Lvm6VPhiRK
import Lvm6PhBTyCheck
import PackedBundle0187Part1
import PackedBundle0202
import PackedBundle0266
import LvmLog
import Lvm6VHdr
import Lvm6VM2W
import PackedBundle0204

section BroadPackedBundle0268
section ScopeLvm6VTwBProg
-- Step-16 `1-SP` §6.1, Direct-Frobenius end (`subTB.bus = [.G 2, .E 31]`), and §6.5
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `256 B` L0, `SP-NO-SEG0` `spFrobWtB_bot` + `μ·spFrobWtB 0 12` + `μ²·wFrobWtB`,
-- `4×8` `frobCombine` 13 draws, `J₀ = 4`, `L₀ = 2527`): `commitB`, `frobBundleOf`, `frobEndB`, `ringPhaseB`, and twins.

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6)
open Lvm6.Ring Lvm6.Tower32

/-- The two-circuit typed data a Step-16 `1-SP` header determines (`Ti0` = `Pure4`, `Ti1` = `Leaf4`, 44-var `acc`). -/
structure InstB where
  Ti0 : TInst6
  Ti1 : TInst6
  pwA : ℕ → FK
  pwB : ℕ → FK
  acc : List E2 × E2

end Lvm6.ProgB

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.Tower32
open Lvm6.Ty (TInst6)

/-! ## Direct-Frobenius end phase (`subTB.bus = [.G 2, .E 31]`) -/

/-- Computable `frobBundleOf` in `FE2` (`SP-NO-SEG0` `spFrobWtB_botF` + `μ·spFrobWtBF 0` + `μ²·wFrobWtBF`). -/
def frobBundleOfF (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    spFrobWtB_botF sp.1 k pt + invFrobFE2 k.1 μ * spFrobWtBF 0 sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * wFrobWtBF o k pt, tK k⟩⟩

/-! ## §6.5 at Step-16 `1-SP` (`4×8` `frobCombine`, 13 draws) -/

def ringOutB1F (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 4).map fe2OfAns, ((as.drop 4).take 8).map fe2OfAns), ansAt as 12)

end Lvm6.V

end ScopeLvm6VTwBProg

section ScopeCombinedCommit
-- Step-16 `1-SP` §6.1 commit soundness (`T0-3L-S6D4-Mid`: `M_32 = 21`, `ht = [25, 24, 24]`, `L₀ = 2527`):
-- `ProgB.commitB` (`CAP(0)`, `G(0) D(41)`, `E(2)`: two independent OOD points of 21 coordinates at grind 0),
-- run after a commit-free prefix, pins `IDBc` (`= IDB`, `L₀ = 2527`, agreement `≥ 1,055,113 − 6`),
-- makes one commitment, and ties `(claim0B, claim1B)` to `IDBc.cands`.

set_option autoImplicit false

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-! ## The pin's collision count (`M = 21`, `L₀ = 2527`) -/

theorem boolPt_bitsB (b : Fin 21 → Bool) :
    boolPt 21 (bitsToNat b) = List.ofFn fun i : Fin 21 ↦ if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

end Lvm6.Subfield32.Deployed

end ScopeCombinedCommit

section ScopeSubfield32Badge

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

def nwFH (a : FK) : List FK := List.zipWith fkMulB (vanL rootsN a) invRootsN

def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

end Lvm6.Subfield32.Fast

end ScopeSubfield32Badge
end BroadPackedBundle0268

section BroadLvm6VBRing
-- Direct-Frobenius end phase (`frobEndB`, `subTB.bus = [.G 2, .E 31]`) and T4' at Step-16 `1-SP`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `h = 12`, `SP-NO-SEG0`, single merged `FrobBundle32`, `4×8` `frobCombine`,
-- 13 draws = `B, G(0), D(12)`, threshold `batchT`), sound on `Subfield32.low`-valued stacks.

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset Polynomial
open Lvm6.Ring Lvm6.Tower32
open scoped ENNReal

section FrobSpecB

variable {β : Type} [Finite β] {C : List Ev → Set β}

end FrobSpecB

section CountB

variable (M : ℕ)

end CountB

section DslB

variable {β : Type}

end DslB

end Lvm6
end BroadLvm6VBRing
