-- Four-level H19 child descent. Lvm6XLv18, #140 and #229.
import R15Final
import R15Fill
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD

def kap : ℕ → ℕ
  | 0 => 17 | 1 => 13 | 2 => 9 | _ => 5
def deg (i : ℕ) := 2 ^ kap i - 1 + rndH i
def pitch (i : ℕ) := 2 ^ htH i
def bf : ℕ → ℕ → ℕ
  | 0, k => [536870912,671088640,738197504,771751936,788529152,796917760,801112064,803209216].getD k 0
  | i+1, k => if k = 0 then wB6 (i+1) else 335544320 + i * 33554432 + k * 32 * pitch (i+1)
def tb (i : ℕ) := if i = 0 then 804257792 else bf i 5
def ts (i : ℕ) := tb i + 16
def scratch (i : ℕ) := tb i + 64
def cols (i : ℕ) := if i = 0 then 838860800 else scratch i + 4096 + 12 * pitch i

def grp (i nr n k : ℕ) : GroupX :=
  ⟨sbIR (htH i + 1) (htH i) (scratch i) (cols i) (pitch i) (deg i) (ts i) k,
    ldF (tb i) (scratch i) (htH i), nr, n, deg i + 3⟩

-- In round seven only the real part of the first 28 lanes will be copied.
-- Keep all 128 input and 256 output coordinates through the final round.
def gs : ℕ → List GroupX
  | 0 => [grp 0 1 4 2, grp 0 1 8 4, grp 0 1 16 8, grp 0 1 32 16,
          grp 0 1 64 32, grp 0 1 128 64, grp 0 1 256 128]
  | i+1 => [grp (i+1) 4 32 16]

def tr : ℕ → XIR
  | 0 => .seq (glueIR (kap 1) 4 7 (cols 1) (pitch 1) (F17.hi 0) (cols 0) (pitch 0))
      (tr0IR (htH 0) (wB6 0) (bf 0) (F17.ch 0) (tb 0) (ts 0))
  | 3 => trF (kap 3) 4 F17.s (cols 3) (pitch 3) (htH 3) (bf 3) (F17.ch 3) (tb 3) (ts 3)
  | i => trM (kap (i+1)) 4 4 (cols (i+1)) (pitch (i+1)) (F17.hi i) (cols i) (pitch i)
      (htH i) (bf i) (F17.ch i) (tb i) (ts i)

def level (i : ℕ) : XIR := .seq (tr i) (.seq (.blk [.const rRd 0])
  (groupsX (htH i + 1) (htH i) (scratch i) (cols i) (pitch i) (gs i)))
def slotH (m : ℕ) := cols 0 + pitch 0 * (2 * m)
def finish : XIR := finIR slotH 28
def descent : XIR := .seq fillIR24 (.seq (level 3) (.seq (level 2) (.seq (level 1)
  (.seq (level 0) finish))))
def decodeH : XIR := .seq frontIR24 (.seq descent outIR24)
def singleH : XProg := toProg mem6 mpwX (extIRWith pz24 decodeH)

theorem finish_holds (I : Array Word) (s : St) (hM : Inv s.M) (hsz : mem6 ≤ s.M.size)
    (q : Stack) (hq : ∀ m < 28, ∀ r < strideH,
      rd s.M (slotH m + r) = stW q (m * strideH + r)) :
    HeapHoldsH (semXIR I finish s).M q := by
  apply finIR_heapHolds I slotH _ s hM ((by decide : colB6 + 28 * strideH ≤ mem6).trans hsz) q hq
  intro m hm
  simp only [regs, colB6, strideH, slotH, cols, pitch, htH, ite_true]
  norm_num
  omega

#print axioms finish_holds
end Lvm6.X.Wide
