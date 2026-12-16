import FocusExtractor
import Subfield32FDIR
import Subfield32Fold
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Lvm6.Subfield32.Desc
open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB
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
  | 0 => [grpD 0 2 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 100 64]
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

def gsB0 : List GroupX := [grpB0 2 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 100 64]

def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => LvD F (i + 1)

def descB (F : FrontA) : XIR := descX6 (LvB F) finXB

def descBcC : XIR := .seq fillIRBC (descB FDep)

end Lvm6.Subfield32.Desc
