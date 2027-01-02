import Machine76
import UnifiedFast
namespace Packed674.ExtractChild76
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
open Packed674.Unified (headerBytes)
open _root_.Trial.Replay (cfg)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def schedule := Trial.items cfg.shape
def messages := (0, headerBytes) :: msgsAux4 cfg.shape.levels schedule headerBytes 0
def sources := srcsAux4 cfg.shape.levels schedule headerBytes 1
def message (p : ℕ) := messages.getD (p-1) (0,0)
def logWord : ℕ := 20239
def logBase : ℕ := 10000000000
def rows : ℕ := 700000000
def buffer (i : ℕ) := 2000000000 + 2^31 - 2^(31-i)
def tables : ℕ := 4200000000
def scratch := tables + 128
def columns : ℕ := 4600000000
def fill : XIR :=
  .seq (cpsIR (Unified.Machine.challengeCopies 0 1102 7 ++ Unified.Machine.challengeCopies 1 1159 6))
    (.seq (tcpMemIR 8604 (FDep4.hi 0) 14) (tcpMemIR 14917 FDep4.s 1036))
def front : XIR :=
  .seq (idxIR4 logBase logWord)
    (.seq (chainIR logWord 1185 (tab4 message 1185) sd6)
      (.seq (read4IR logBase logWord 124 rows 22 776)
        (.seq (read4IR logBase logWord 8618 (wB4 1) 20 1024) fill)))
def chunk : XIR := .seq (expInnerK 4) (sIR [.op .add xD xD x36])
def expandRow : XIR :=
  .seq (expInnerK 49) (.seq (sIR [.cst x36 30, .op .add xD xD x36, .cst x36 8])
    (.seq (expInnerK 32) (.seq chunk (.seq chunk (.seq chunk (.seq chunk
      (sIR [.op .add xS xS x92])))))))
def expand : XIR :=
  .seq (zeroIR (256 * 2^22) (buffer 0))
    (.seq (sIR [.cst xS (toWord (rows+96)), .cst xD (toWord (buffer 0)),
        .cst x2 2, .cst x92 194, .cst x36 8, .cst xN1 (toWord (2^22))])
      (.loopK xC1 xN1 (toWord (2^22)) expandRow))
def group (rounds lanes k : ℕ) : GroupX :=
  ⟨sbIR 23 22 scratch columns (2^22) 32774 (tables+16) k,
   ldF tables scratch 22, rounds, lanes, 32777⟩
def cutoff := 1200000000
def buffer1 (i : ℕ) := if i = 0 then wB4 1 else cutoff + 2^27 - 2^(28-i)
def tables1 := 1400000000
def scratch1 := tables1 + 128
def columns1 := 1600000000
def lastGroup : GroupX :=
  ⟨sbIR 21 20 scratch1 columns1 (2^20) 517 (tables1+16) 64,
   ldF tables1 scratch1 20, 6, 128, 520⟩
def last : LevelX :=
  ⟨trF 9 6 FDep4.s columns1 (2^20) 20 buffer1 (FDep4.ch 1) tables1 (tables1+16),
   [lastGroup], scratch1, columns1, 2^20⟩
def first : LevelX :=
  ⟨.seq (glueIR 9 6 7 columns1 (str4 1) (FDep4.hi 0) columns (2^22))
    (.seq expand (trIR 22 0 7 buffer (FDep4.ch 0) tables (tables+16))),
   [group 4 32 16, group 3 256 128], scratch, columns, 2^22⟩
def descent : XIR := .seq (levelX4 20 last) (levelX4 22 first)
def source (lane : ℕ) := columns + 2^22 * (2*(lane/2)) + stride4 * (lane%2)
def splitCols : ℕ → XIR
  | 0 => .blk []
  | k+1 => .seq (splitCols k) (mcpIR stride4 (source k) 1 (Unified.Machine.source k))
def decoder : XIR := .seq front (.seq descent (.seq (splitCols 256) Unified.Machine.output))
theorem layout : logWord = posL 161872 ∧ wB4 1 + 128 * 2^20 ≤ rows ∧
    rows + 97 * 2^22 ≤ cutoff ∧ cutoff ≤ buffer 0 ∧
    columns1 + 128 * 2^20 ≤ buffer 0 ∧
    (∀ i : Fin 7, buffer i.val + 2^(30-i.val) = buffer (i.val+1)) ∧
    buffer 7 + 2^23 ≤ tables ∧ fdEnd scratch 22 ≤ columns ∧
    columns + 256 * 2^22 ≤ Unified.Machine.columns ∧
    Unified.Machine.columns + 512 * 2^22 ≤ logBase ∧ logBase < 2^36 := by decide +kernel
end Packed674.ExtractChild76
