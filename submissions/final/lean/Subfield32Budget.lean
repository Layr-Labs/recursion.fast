import CompactBCert
import Subfield32FDLane
import Subfield32Fold
import CombinedEnd
import Subfield32TwinVTwBFast
import Lvm6Inner4Node
import PackedBundle0209
import Subfield32Frame
import PackedBundle0181Part1
import PackedBundle0231
import Lvm6XDescIR
import Lvm6XBExp
import PackedBundle0245Part1
import Lvm6VPhiRK
import PackedBundle0240Part1
import PackedBundle0237

section BroadPackedBundle0293
section ScopeSubfield32Desc

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Lvm6.Subfield32.Desc
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB Lvm6.CompactB
def foldsIR (h : ℕ) : (m j : ℕ) → (bf ch : ℕ → ℕ) → XIR
  | _, 0, _, _ => .blk []
  | m, j + 1, bf, ch => .seq (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0))
      (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)))

def trIR (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR := .seq (foldsIR h m j bf ch) (tabsIR j m tb tS bf j)

def tr0IR (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIR h base (bf 0)) (trIR h 0 6 bf ch tb tS)

def trM (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' ℓ colB' str' hA colB str) (trIR h 0 ℓ bf ch tb tS)

def tr0M (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IR h base bf ch tb tS)

def trF (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (startIR κ ℓ sA colB str) (trIR h 0 ℓ bf ch tb tS)

def tr0IRB (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRB h base (bf 0)) (trIR h 0 6 bf ch tb tS)

def tr0MB (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRB h base bf ch tb tS)

def laneX (N ℓ m B : ℕ) (ld : XIR) : XIR := .seq ld (.seq (Lvm6.Subfield32.FD.laneIR N ℓ m B) (cpyX ℓ B))

def lanesX (N ℓ m B : ℕ) (ld : XIR) (n : ℕ) : XIR := .loopK cLn nLn (toWord n) (laneX N ℓ m B ld)

def roundL (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq g.sb (.seq (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) (.seq (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) (.seq (lanesX N ℓ g.m B g.ld g.n) (.blk [.op .add rRd rRd cOne]))))

def groupX (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq (.blk [.const nRd (toWord g.nr)]) (.loopK cRd nRd (toWord g.nr) (roundL N ℓ B colB str g))

def groupsX (N ℓ B colB str : ℕ) : List GroupX → XIR
  | [] => .blk []
  | g :: gs => .seq (groupX N ℓ B colB str g) (groupsX N ℓ B colB str gs)

def laneB2 (N ℓ B colB str d : ℕ) : XIR :=
  .seq (sIR [.cst bU (toWord str), .op .mul Lvm6.X.bT bQ bU, .cst bU (toWord colB), .op .add ySr Lvm6.X.bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))])
    (.seq (mcpLoop (d + 1))
    (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
    (.seq (.blk [.const rA0 (toWord (rwA B ℓ))])
    (.seq (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ))
    (.seq (sIR [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
        .cst Lvm6.X.bN2 (toWord (2 ^ ℓ))])
    (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody)
      (sIR [.op .add bQ bQ cOne])))))))

def sbIR (N ℓ B colB str d tS K : ℕ) : XIR :=
  .seq (sIR (sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) (.seq (zeroIR (2 ^ ℓ) (flA B ℓ))
    (.seq (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB2 N ℓ B colB str d)) (scanIR ℓ B d))))

def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.BD i) (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) K, Lvm6.X.ldF (Lvm6.XGB.tbD i) (Lvm6.XGB.BD i) (Lvm6.XGB.ht6 i), nr, n,
    Lvm6.XGB.dD i + 3⟩

def gsD : ℕ → List GroupX
  | 0 => [grpD 0 2 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 128 64]
  | 1 => [grpD 1 2 8 4, grpD 1 1 16 8, grpD 1 1 32 16]
  | _ => [grpD 2 2 8 4, grpD 2 2 32 16]

def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (Lvm6.XGB.kapD 1) 4 (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (F.hi 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (Lvm6.XGB.ht6 0) (Lvm6.XGB.wB6 0) (Lvm6.XGB.bfD 0) (F.ch 0)
      (Lvm6.XGB.tbD 0) (Lvm6.XGB.tSD 0), gsD 0, Lvm6.XGB.BD 0, Lvm6.XGB.colBD 0, Lvm6.XGB.strD 0⟩
  | 1 => ⟨trM (Lvm6.XGB.kapD 2) 4 4 (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (F.hi 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.bfD 1)
      (F.ch 1) (Lvm6.XGB.tbD 1) (Lvm6.XGB.tSD 1), gsD 1, Lvm6.XGB.BD 1, Lvm6.XGB.colBD 1, Lvm6.XGB.strD 1⟩
  | _ => ⟨trF (Lvm6.XGB.kapD 2) 4 F.s (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (Lvm6.XGB.ht6 2) (Lvm6.XGB.bfD 2) (F.ch 2) (Lvm6.XGB.tbD 2) (Lvm6.XGB.tSD 2), gsD 2, Lvm6.XGB.BD 2,
      Lvm6.XGB.colBD 2, Lvm6.XGB.strD 2⟩

def levelX (i : ℕ) (L : LevelX) : XIR :=
  .seq L.tr (.seq (.blk [.const rRd 0]) (groupsX (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str L.gs))

def descX6 (L : ℕ → LevelX) (fin : XIR) : XIR :=
  .seq (levelX 2 (L 2)) (.seq (levelX 1 (L 1)) (.seq (levelX 0 (L 0)) fin))

def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    Lvm6.X.ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

def gsB0 : List GroupX := [grpB0 2 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 128 64]

def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => LvD F (i + 1)

def descB (F : FrontA) : XIR := descX6 (LvB F) finXB

def descBcC : XIR := .seq fillIRBC (descB FDep)

end Lvm6.Subfield32.Desc

end ScopeSubfield32Desc

section ScopeCombinedWire
-- Compact verifier dispatch and query bounds.

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.CombinedWire

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open Lvm6.Inner4Ary (VInner4Fast guardGate4 VInner4Fast_queries_le_qVlvm)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.Inner4Ary.Node (FInner4Concrete ksRegAffInner4B)

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Step-16 `1-SP` verifier** (`0x03`, DIET-Wire v2 + MCHG-Merkle + `DirectDot7`). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-- **The unified 2-format S-proof verifier (`0x03` Step-16 `VSBcompact` + `0x02` Steps `1..15` `VInner4Fast`)**. -/
def VScFinal : Lvm.T.SProg := fun vk c π =>
  if Lvm6.Cert.isB π then VSBcompact vk c π
  else VInner4Fast (guardGate4 FInner4Concrete) vk c π

theorem VScFinal_notB (vk c : Digest) (π : Proof) (h : Lvm6.Cert.isB π = false) :
    VScFinal vk c π = VInner4Fast (guardGate4 FInner4Concrete) vk c π := by
  simp [VScFinal, h]

/-! ## 1. Query caps (`queries_VSBcompact`, `queries_VScFinal`) -/

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedCB_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedCB (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

theorem queries_VScFinal (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScFinal vk c π).queries H).length ≤ qVlvm := by
  unfold VScFinal
  split
  · exact queries_VSBcompact H vk c π
  · exact VInner4Fast_queries_le_qVlvm (guardGate4 FInner4Concrete) H vk c π

end Lvm6.CombinedWire

end ScopeCombinedWire

section ScopeSubfield32Static

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Lvm6.Subfield32.Static
open Lvm.X Lvm6.FD

def writesB : XIR → Nat → Bool
  | .blk p, i => p.any fun q => q.dst == i
  | .load d _, i | .input d _, i => i == d
  | .store .., i => i == cTmp
  | .out _, _ => false
  | .seq p q, i | .ite _ p q, i => writesB p i || writesB q i
  | .loopK c _ _ p, i => i == c || i == cTmp || writesB p i
  | .loopT c _ _ p, i => i == c || writesB p i

theorem writesB_iff (p : XIR) (i : Nat) : writesB p i = true ↔ Writes p i := by
  induction p <;> simp_all [writesB, Writes, or_assoc]

def wellFormed : XIR → Bool
  | .blk ps => ps.all fun p => decide (4 ≤ p.dst)
  | .load d _ | .input d _ => decide (4 ≤ d)
  | .store a _ => a != cTmp
  | .out _ => true
  | .seq p q | .ite _ p q => wellFormed p && wellFormed q
  | .loopK c n _ b | .loopT c n _ b =>
    decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !writesB b c && wellFormed b

theorem wellFormed_iff (p : XIR) : wellFormed p = true ↔ WF p := by
  induction p <;> simp_all [wellFormed, WF, ← writesB_iff, and_assoc]

def fixed : XIR → Bool
  | .seq p q | .ite _ p q => fixed p && fixed q
  | .loopK _ _ _ p => fixed p
  | .loopT .. => false
  | _ => true

theorem fixed_iff (p : XIR) : fixed p = true ↔ NoLoopT p := by
  induction p <;> simp_all [fixed, NoLoopT]

theorem cost_fixed (p : XIR) (t : Nat) (h : NoLoopT p) : cost p t = cost p 0 := by
  induction p <;> simp_all [cost, NoLoopT]

theorem outs_zero (p : XIR) (t : Nat) (h : hasOutF p = false) : outs p t = 0 := by
  induction p <;> simp_all [outs, hasOutF]

end Lvm6.Subfield32.Static

end ScopeSubfield32Static

section ScopeSubfield32GlueXDescBack

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}

end

end Lvm6.Subfield32.X

namespace Lvm6.Subfield32.Whir
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir

open scoped ENNReal

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

end Ladder

end Lvm6.Subfield32.Whir

end ScopeSubfield32GlueXDescBack

section ScopeSubfield32GlueXDescTr

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

 def tA : ℕ := 236
 def tV : ℕ := 237

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescTr

section ScopeSubfield32GlueXIndChain

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open scoped ENNReal

section Steps

variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}

end Steps

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXIndChain

end BroadPackedBundle0293

section BroadSubfield32Budget
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static Lvm6.Subfield32.Desc

-- Level 0 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
-- Level 1 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
-- Level 2 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
end Lvm6.Subfield32
end BroadSubfield32Budget
