import LvmFields
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
-- Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (formal rev 40f877dc), Part 2 without
-- the compiled reading (lines 164-295; `VerifierProgramState`, `climb`, `openOne`, `openAll`,
-- `openPhase`, `run`, `runProof` cut: they are the duplex/Merkle reading, which lvm replaces by a
-- hash chain over the contract oracle), and `formal/Statement/Prover/Script.lean` (the prover's
-- language), as `LvmDsl` for lvm (WP-2).


section
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
inductive VerifierProgram (α:Type):Type where
  | ret (a:α)
  | fail
  | read (k:E→VerifierProgram α)
  | sample (k:E→VerifierProgram α)
  | grind (bits:ℕ) (k:VerifierProgram α)
  | commit (height width:ℕ) (k:VerifierProgram α)
  | query (i:ℕ) (positions:List ℕ) (k:List (List K)→VerifierProgram α)
namespace VerifierProgram
variable {α β γ:Type}
def bind:VerifierProgram α→(α→VerifierProgram β)→VerifierProgram β
  | ret a,f => f a
  | fail,_ => fail
  | read k,f => read fun x ↦ (k x).bind f
  | sample k,f => sample fun x ↦ (k x).bind f
  | grind b k,f => grind b (k.bind f)
  | commit h w k,f => commit h w (k.bind f)
  | query i ps k,f => query i ps fun r ↦ (k r).bind f
instance:Monad VerifierProgram where
  pure:=ret
  bind:=bind
def readScalar:VerifierProgram E:=read ret
def readScalars:ℕ→VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← readScalar
    let xs ← readScalars n
    return x :: xs
def sampleChallenge:VerifierProgram E:=sample ret
def sampleChallenges:ℕ→VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleChallenge
    let xs ← sampleChallenges n
    return x :: xs
def grindProofOfWork (bits:ℕ):VerifierProgram Unit:=grind bits (ret ())
def readCommitment (height width:ℕ):VerifierProgram Unit:=commit height width (ret ())
def queryOpenings (i:ℕ) (positions:List ℕ):VerifierProgram (List (List K)):=query i
    positions ret
def require (c:Prop) [Decidable c]:VerifierProgram Unit:=if c then ret () else fail
end VerifierProgram
abbrev Bytes:Type:=List UInt8
def powOk (bits:ℕ) (nonce challenge:E):Bool :=
  if bits=0 then decide (nonce.limb 0=0∧nonce.limb 1=0∧nonce.limb 2=0)
  else decide ((challenge.limb 0).lane.toNat % 2 ^ bits=0)
structure Opening where
  leafIndex:ℕ
  leaf:List K
  path:List Digest
structure Proof where
  stream:List E
  openings:List (List Opening)
end LeanVM.Protocol.Compile
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters
abbrev Word:Type:=ℕ→List K
end LeanVM.Protocol.Compile
namespace LeanVM.Prover
open LeanVM.Parameters LeanVM.Protocol.Compile
inductive Script (α:Type):Type where
  | ret (a:α)
  | send (x:E) (k:Script α)
  | sample (k:E→Script α)
  | grind (k:Script α)
  | commit (word:Word) (k:Script α)
  | query (k:List (List K)→Script α)
namespace Script
variable {α β:Type}
def bind:Script α→(α→Script β)→Script β
  | ret a,f => f a
  | send x k,f => send x (k.bind f)
  | sample k,f => sample fun c ↦ (k c).bind f
  | grind k,f => grind (k.bind f)
  | commit w k,f => commit w (k.bind f)
  | query k,f => query fun r ↦ (k r).bind f
instance:Monad Script where
  pure:=ret
  bind:=bind
def sendE (x:E):Script Unit:=send x (ret ())
def sendList:List E→Script Unit
  | [] => ret ()
  | x :: xs => send x (sendList xs)
def sampleE:Script E:=sample ret
def sampleN:ℕ→Script (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleE
    let xs ← sampleN n
    return x :: xs
def grindS:Script Unit:=grind (ret ())
def commitS (word:Word):Script Unit:=commit word (ret ())
def queryS:Script (List (List K)):=query ret
def alongside {α:Type} [Inhabited α]:VerifierProgram α→Script β→Script α
  | .ret a,_ => ret a
  | .read k,send x S => send x (alongside (k x) S)
  | .sample k,sample S => sample fun c ↦ alongside (k c) (S c)
  | .grind _ k,grind S => grind (alongside k S)
  | .commit _ _ k,commit w S => commit w (alongside k S)
  | .query _ _ k,query S => query fun rows ↦ alongside (k rows) (S rows)
  | _,_ => ret default
end Script
def wire:Option E→List E→List E
  | none,c => c.headD 0 :: c.drop 2
  | some _,c => c.drop 1
def sumcheckBy {σ:Type} (round:σ→List E) (fold:σ→E→σ) :
    List (Option E)→σ→Script (List E × σ)
  | [],st => .ret ([],st)
  | mode :: modes,st =>
    (Script.sendList (wire mode (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
      (sumcheckBy round fold modes (fold st c)).bind fun r ↦ .ret (c :: r.1,r.2)
end LeanVM.Prover
end
