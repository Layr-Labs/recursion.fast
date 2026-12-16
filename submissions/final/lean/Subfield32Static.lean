import Subfield32Desc
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Lvm6.Subfield32.Static
open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm6.FD Lvm6.X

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

theorem hasOutF_cpsIR : ∀ tab, hasOutF (cpsIR tab) = false
  | [] => rfl
  | e :: es => by
    rcases e with ⟨b, _, _⟩
    cases b <;> simp [cpsIR, cp1IR, hasOutF, hasOutF_cpsIR es]

/-- Single-pass static summary of an `XIR` for algebraic composition without repeated AST traversal. -/
structure XirStats where
  wf : Bool
  fx : Bool
  ho : Bool
  wRd : Bool
  wLn : Bool
  wB1 : Bool
  c0 : Nat
  sz : Nat
deriving DecidableEq

def XirStats.seq (a b : XirStats) : XirStats :=
  ⟨a.wf && b.wf, a.fx && b.fx, a.ho || b.ho,
   a.wRd || b.wRd, a.wLn || b.wLn, a.wB1 || b.wB1,
   a.c0 + b.c0 + 1, a.sz + b.sz + 1⟩

def XirStats.loopK (c n : Nat) (K : Word) (wC : Bool) (a : XirStats) : XirStats :=
  ⟨decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !wC && a.wf,
   a.fx, a.ho,
   cRd == c || cRd == cTmp || a.wRd,
   cLn == c || cLn == cTmp || a.wLn,
   Lvm6.X.bC1 == c || Lvm6.X.bC1 == cTmp || a.wB1,
   8 + K.toNat * (a.c0 + 3), a.sz + 11⟩

def xirStats : XIR → XirStats
  | .blk ps =>
    ⟨ps.all fun p => decide (4 ≤ p.dst), true, false,
     ps.any fun q => q.dst == cRd, ps.any fun q => q.dst == cLn, ps.any fun q => q.dst == Lvm6.X.bC1,
     blkSteps ps.length, blkSteps ps.length⟩
  | .load d _ | .input d _ =>
    ⟨decide (4 ≤ d), true, false, cRd == d, cLn == d, Lvm6.X.bC1 == d, 1, 1⟩
  | .store a _ =>
    ⟨a != cTmp, true, false, cRd == cTmp, cLn == cTmp, Lvm6.X.bC1 == cTmp, 4, 5⟩
  | .out _ => ⟨true, true, true, false, false, false, 1, 1⟩
  | .seq p q => (xirStats p).seq (xirStats q)
  | .ite _ p q =>
    let a := xirStats p; let b := xirStats q
    ⟨a.wf && b.wf, a.fx && b.fx, a.ho || b.ho,
     a.wRd || b.wRd, a.wLn || b.wLn, a.wB1 || b.wB1,
     max a.c0 b.c0 + 1, a.sz + b.sz + 1⟩
  | .loopK c n K b => XirStats.loopK c n K (writesB b c) (xirStats b)
  | .loopT c n cap b =>
    let r := xirStats b
    ⟨decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !writesB b c && r.wf,
     false, r.ho,
     cRd == c || r.wRd, cLn == c || r.wLn, Lvm6.X.bC1 == c || r.wB1,
     3 + cap.eval 0 * (r.c0 + 3), r.sz + 5⟩

theorem xirStats_eq (p : XIR) :
    xirStats p = ⟨wellFormed p, fixed p, hasOutF p, writesB p cRd, writesB p cLn, writesB p Lvm6.X.bC1,
      cost p 0, sizeIR p⟩ := by
  induction p <;> simp_all [xirStats, XirStats.seq, XirStats.loopK, wellFormed, fixed, hasOutF, writesB, cost, sizeIR]

theorem xirStats_seq (p q : XIR) : xirStats (.seq p q) = (xirStats p).seq (xirStats q) := rfl

theorem xirStats_loopK_cRd (n : Nat) (K : Word) (b : XIR) :
    xirStats (.loopK cRd n K b) = XirStats.loopK cRd n K (xirStats b).wRd (xirStats b) := by
  rw [xirStats, xirStats_eq b]

theorem xirStats_loopK_cLn (n : Nat) (K : Word) (b : XIR) :
    xirStats (.loopK cLn n K b) = XirStats.loopK cLn n K (xirStats b).wLn (xirStats b) := by
  rw [xirStats, xirStats_eq b]

theorem xirStats_loopK_bC1 (n : Nat) (K : Word) (b : XIR) :
    xirStats (.loopK Lvm6.X.bC1 n K b) = XirStats.loopK Lvm6.X.bC1 n K (xirStats b).wB1 (xirStats b) := by
  rw [xirStats, xirStats_eq b]

end Lvm6.Subfield32.Static
