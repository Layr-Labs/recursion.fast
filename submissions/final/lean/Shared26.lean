import Subfield32Budget
set_option maxRecDepth 800000
set_option maxHeartbeats 8000000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB Lvm6.CompactB
open Lvm6.Subfield32.Desc
/- The original N² values are followed by N blocks of 1536 lookup words.
   The three 9-bit slices start at bit offsets 0, 9 and 18. -/
def fillOne (N : ℕ) : XIR :=
  .seq (.blk [.const uX 511, .op .and rBs rQ uX, .op .shr uX rQ fU, .op .mul uX uX Lvm.X.fW, .op .shl rBs rBs uX])
    (.seq (alphaNIR N) (.seq (.store rA0 fAl) (.blk [.op .add rQ rQ cOne, .op .add rA0 rA0 cOne])))
def fillRow (N : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .const rN1 1536, .const fU 9, .const Lvm.X.fW 9])
    (.seq (.loopK rC1 rN1 1536 (fillOne N)) (.blk [.const uX (toWord N), .op .add rTr rTr uX]))
def extra : ℕ := 262144
def tables (N tb : ℕ) : XIR :=
  .seq (Lvm6.Subfield32.NTT.wtabNIR N tb)
    (.seq (.blk [.const rTr (toWord tb), .const rA0 (toWord (tb+extra)), .const rN3 (toWord N)])
      (.loopK rC3 rN3 (toWord N) (fillRow N)))
def lookup9 : XIR := .seq (.blk [.op .remu rBit rBs uT2,.op .add rBit rTa rBit])
    (.seq (.load Lvm.X.fG rBit) (.blk [.op .xor fAl fAl Lvm.X.fG, .op .shr rBs rBs uI,
      .op .add rTa rTa uT2]))
def fastAlpha (_N : ℕ) : XIR :=
  .seq (.blk [.const fAl 0, .const uT2 512, .const uI 9, .const rN2 3,
    .op .or rTa rTr rTr]) (.loopK rC2 rN2 3 lookup9)
def pairNBody (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (fastAlpha N) (.seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))


def levelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (pairNBody N))


def lvlNStep (N ℓ : ℕ) : XIR :=
  .seq (levelNIR N ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 1536, .op .add rTr rTr uT1])


def bflyNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord (tb + extra)), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlNStep N ℓ))



def fpairNBody (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (fastAlpha N) (.seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))


def flevelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (fpairNBody N))


def fPreN (_N : ℕ) : List Prim :=
  [.op .sub rLv rKf cOne, .const uT1 1536, .op .mul rTr rLv uT1, .op .add rTr rTr rTbf]


def fStepN (N ℓ : ℕ) : XIR := .seq (.blk (fPreN N)) (.seq (flevelNIR N ℓ) (.blk [.op .sub rKf rKf cOne]))


def fwdNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord (tb + extra)), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStepN N ℓ))



def parentBody (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.op .or zA zP zP, .const zD (toWord (2 ^ (h + 1))), .op .add zB zP zD,
      .const Lvm6.FD.zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ))]) (.seq (bflyNIR N (h + 1) (tbA B))
    (.seq (fwdNIR N (h + 2) (tbA B)) (.seq (.blk [.const rA0 (toWord (wA B ℓ))])
    (.seq (bflyNIR N (h + 1) (tbA B)) (.seq (fwdNIR N (h + 2) (tbA B))
    (.seq (.blk [.op .or zA zP zP, .const Lvm6.FD.zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))), .op .add zP zP zD]))))))))))


def tLevelIR (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBody N ℓ B h))


def treeIR (N ℓ B : ℕ) : ℕ → XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIR N ℓ B h) (tLevelIR N ℓ B h)



/-- The table is already in place after the scan. The scan writes only d + 3 slots. -/
def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (Lvm6.Subfield32.FD.leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIR N ℓ B ℓ) (invsIR ℓ B)))

def laneIR (N ℓ m B : ℕ) : XIR :=
  .seq (zeroGIR ℓ B) (.seq (Lvm6.Subfield32.FD.synIR ℓ m B) (.seq (Lvm6.Subfield32.FD.corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B)) (.seq (fwdNIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (bflyNIR N (ℓ + 1) (tbA B)))))))))

def laneB (N ℓ B colB str d : ℕ) : XIR :=
  .seq (sIR [.cst bU (toWord str), .op .mul Lvm6.X.bT bQ bU, .cst bU (toWord colB), .op .add ySr Lvm6.X.bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))])
    (.seq (mcpLoop (d + 1))
    (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
    (.seq (.blk [.const rA0 (toWord (rwA B ℓ))])
    (.seq (fwdNIR N ℓ (tbA B))
    (.seq (sIR [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
        .cst Lvm6.X.bN2 (toWord (2 ^ ℓ))])
    (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody)
      (sIR [.op .add bQ bQ cOne])))))))



def laneX (N ℓ m B : ℕ) (ld : XIR) : XIR := .seq ld (.seq (laneIR N ℓ m B) (cpyX ℓ B))

def lanesX (N ℓ m B : ℕ) (ld : XIR) (n : ℕ) : XIR := .loopK cLn nLn (toWord n) (laneX N ℓ m B ld)

def roundL (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq g.sb (.seq (lamIR N ℓ g.m B) (.seq (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) (.seq (lanesX N ℓ g.m B g.ld g.n) (.blk [.op .add rRd rRd cOne]))))

def groupX (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq (.blk [.const nRd (toWord g.nr)]) (.loopK cRd nRd (toWord g.nr) (roundL N ℓ B colB str g))

def groupsX (N ℓ B colB str : ℕ) : List GroupX → XIR
  | [] => .blk []
  | g :: gs => .seq (groupX N ℓ B colB str g) (groupsX N ℓ B colB str gs)

def sbIR (N ℓ B colB str d tS K : ℕ) : XIR :=
  .seq (sIR (sbPro tS)) (.seq (tables N (tbA B)) (.seq (zeroIR (2 ^ ℓ) (flA B ℓ))
    (.seq (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) (scanIR ℓ B d))))


def ht (i : ℕ) : ℕ := if i=0 then 26 else if i=1 then 23 else 22
def shift : ℕ := (2^26-2^24)*46
def endRows : ℕ := 134217728 + 46*2^26
def buff (i k : ℕ) : ℕ :=
  if i=0 then endRows + ([0,128,192,224,240,248,252].getD k 0)*2^26
  else Lvm6.XGB.bfD i k + shift
def tabA (i : ℕ) : ℕ := if i=0 then endRows + 254*2^26 else Lvm6.XGB.tbD i + shift
def statA (i : ℕ) := tabA i + 16
def scratch (i : ℕ) := tabA i + 80
def cols (i : ℕ) := scratch i + 4096 + 11*2^ht i
def groupAt (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht i+1) (ht i) (scratch i) (cols i) (2^ht i) (dB i) (statA i) K,
    Lvm6.X.ldF (tabA i) (scratch i) (ht i), nr, n, dB i + 3⟩
def groupsAt : ℕ → List GroupX
  | 0 => [groupAt 0 1 4 2, groupAt 0 1 8 4, groupAt 0 1 16 8, groupAt 0 1 32 16,
    groupAt 0 1 64 32, groupAt 0 1 92 64]
  | 1 => [groupAt 1 2 8 4, groupAt 1 2 32 16]
  | _ => [groupAt 2 3 16 8, groupAt 2 2 64 32]
def levelAt (i : ℕ) : XIR :=
  let tr := if i = 0 then Lvm6.Subfield32.Desc.tr0MB (Lvm6.XGB.kapD 1) 4 (cols 1) (2^23) (FDep.hi 0) (cols 0) (2^26) 26
    (Lvm6.XGB.wB6 0) (buff 0) (FDep.ch 0) (tabA 0) (statA 0) else if i=1 then
    Lvm6.Subfield32.Desc.trM (Lvm6.XGB.kapD 2) 5 4 (cols 2) (2^22) (FDep.hi 1) (cols 1) (2^23) 23 (buff 1) (FDep.ch 1) (tabA 1) (statA 1)
    else Lvm6.Subfield32.Desc.trF (Lvm6.XGB.kapD 2) 5 FDep.s (cols 2) (2^22) 22 (buff 2) (FDep.ch 2) (tabA 2) (statA 2)
  .seq tr (.seq (.blk [.const rRd 0]) (groupsX (ht i+1) (ht i) (scratch i) (cols i) (2^ht i) (groupsAt i)))
end Wide.Priced
