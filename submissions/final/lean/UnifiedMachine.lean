import SparsePack000
import Lvm6Inner4XDesc

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def messages := (0, headerBytes) :: msgsAux4 shape.levels schedule headerBytes 0
def message (p : ℕ) := messages.getD (p-1) (0,0)
def logWord : ℕ := 20806
def logBase : ℕ := 10000000000
def rows : ℕ := 700000000
def buffer (i : ℕ) := 2000000000 + 2^32 - 2^(32-i)
def tables : ℕ := 6300000000
def scratch := tables + 128
def columns : ℕ := 6600000000

def challengeCopies (level start n : ℕ) :=
  (List.range n).flatMap fun k =>
    (List.range 4).map fun i =>
      (true, ansB + 4*(start + 2*k + i/2) + i%2, FDep4.ch level k + i)

def fill : XIR :=
  .seq (cpsIR (challengeCopies 0 1102 8 ++ challengeCopies 1 1158 5))
    (.seq (tcpMemIR 8613 (FDep4.hi 0) 16) (tcpMemIR 16766 FDep4.s 1034))

def front : XIR :=
  .seq (idxIR4 logBase logWord)
    (.seq (chainIR logWord 1182 (tab4 message 1182) sd6)
      (.seq (read4IR logBase logWord 124 rows 22 1552)
        (.seq (read4IR logBase logWord 8629 (wB4 1) 20 512) fill)))

/-- Each row is traversed backwards. After 98 node lanes, skip the
    remaining 30 lanes and expand the sparse tree slots in the high half.
    The read cursor moves back 194 words then forwards 388. -/
def expandRow : XIR :=
  .seq (expInnerK 98)
    (.seq (sIR [.cst x36 60, .op .add xD xD x36, .cst x36 16]) expOutLeaf4)

def expand : XIR :=
  .seq (zeroIR (512 * 2^22) (buffer 0))
    (.seq (sIR [.cst xS (toWord (rows+193)), .cst xD (toWord (buffer 0)),
        .cst x2 2, .cst x92 388, .cst x36 16, .cst xN1 (toWord (2^22))])
      (.loopK xC1 xN1 (toWord (2^22)) expandRow))

def group (rounds lanes k : ℕ) : GroupX :=
  ⟨sbIR 23 22 scratch columns (2^22) 16391 (tables+16) k,
   ldF tables scratch 22, rounds, lanes, 16394⟩

/-- The level-one frame theorem preserves a prefix of memory. Put both
    input matrices below its first write and keep its output below buffer 0. -/
def cutoff := bDep4 + 1000000000
def buffer1 (i : ℕ) := if i = 0 then wB4 1 else bf4 1 i + 1000000000
def tables1 := tb4 1 + 1000000000
def scratch1 := B4 1 + 1000000000
def columns1 := colB4 1 + 1000000000
def lastGroup : GroupX :=
  ⟨sbIR 21 20 scratch1 columns1 (2^20) 516 (tables1+16) 32,
   ldF tables1 scratch1 20, 5, 64, 519⟩
def last : LevelX :=
  ⟨trF 9 5 FDep4.s columns1 (2^20) 20 buffer1 (FDep4.ch 1) tables1 (tables1+16),
   [lastGroup], scratch1, columns1, 2^20⟩

def first : LevelX :=
  ⟨.seq (glueIR 9 5 8 columns1 (str4 1) (FDep4.hi 0) columns (2^22))
    (.seq expand (trIR 22 0 8 buffer (FDep4.ch 0) tables (tables+16))),
   [group 4 32 16, group 4 512 256], scratch, columns, 2^22⟩

def descent : XIR := .seq (levelX4 20 last) (levelX4 22 first)

/-- Tape words 0..3 hold c and 6..9 hold A, immediately after the tag. -/
def selectA : XIR :=
  .seq (readAt 128 6) (.seq (readAt 129 7) (.seq (readAt 130 8) (.seq (readAt 131 9)
  (.seq (readAt 80 0) (.seq (readAt 81 1) (.seq (readAt 82 2) (.seq (readAt 83 3)
    (.blk [.op .eq 80 80 128, .op .eq 81 81 129, .op .eq 82 82 130,
      .op .eq 83 83 131, .op .and 80 80 81, .op .and 82 82 83, .op .and 80 80 82]))))))))

def source (lane : ℕ) := columns + 2^22 * (2*lane)
def pair (k : ℕ) : XIR :=
  .seq (mcpIR stride4 (source k) 1 tB6)
    (mcpIR stride4 (source (k+1)) 1 (tB6+stride4))

def node : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 18 4) (.seq (tcp6IR 22 4)
    (.seq (pair 20) (.seq (child4OutIR pure4OutSpec tB6 sBInner4_4)
      (.seq (pair 22) (child4OutIR leaf4OutSpec tB6 sBInner4_4))))))

def leaf : XIR :=
  .seq (finIR4 (fun k => source (128+k)) 64) (leafOutIR (2^17) colB6 (2^18))

def output : XIR := .seq selectA (.ite 80 node leaf)
def decoder : XIR := .seq front (.seq descent output)

theorem transcript_offsets :
    messages.length + 1 = 1182 ∧
    message 2 = (952,512) ∧ message 1118 = (68864,128) ∧
    message 1119 = (68992,512) ∧ message 1168 = (134088,8272) ∧
    (∀ k : Fin 8, (message (1102 + 2*k.val)).2 = 72 ∧
      (message (1103 + 2*k.val)).2 = 0) ∧
    (∀ k : Fin 5, (message (1158 + 2*k.val)).2 = 72 ∧
      (message (1159 + 2*k.val)).2 = 0) := by decide +kernel

theorem layout : logWord = posL 166408 ∧ wB4 1 + 64 * 2^20 ≤ rows ∧
    rows + 194 * 2^22 ≤ cutoff ∧ cutoff ≤ buffer 0 ∧
    columns1 + 64 * 2^20 ≤ buffer 0 ∧
    (∀ i : Fin 8, buffer i.val + 2^(31-i.val) = buffer (i.val+1)) ∧
    buffer 8 + 2^23 ≤ tables ∧ fdEnd scratch 22 ≤ columns ∧
    columns + 512 * 2^22 ≤ logBase ∧ logBase < 2^36 := by decide +kernel

theorem select_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) :
    rd (semXIR I selectA s).M 80 ≠ 0 ↔
      [I.getD 0 0,I.getD 1 0,I.getD 2 0,I.getD 3 0] =
      [I.getD 6 0,I.getD 7 0,I.getD 8 0,I.getD 9 0] := by
  simp only [regs] at hs
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only
    [selectA,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,
     BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,XOp.eval,List.cons.injEq]
  split_ifs <;> simp_all

end Packed674.Unified.Machine
