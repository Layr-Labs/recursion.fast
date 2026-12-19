-- New for every H(0) (Δ6 cone 3): the stack readers (`stW`, `wsS`, `sigV`, `trOfS`, `σOfS`, `σlOfS`), moved unchanged
-- from `Lvm6NodeAsmG` (removed in the swap) so that the statements naming them (S9′, `Lvm6StmtH`) do not
-- import the leader guard (`Lvm6VGuardL`, removed in the swap).
import Lvm6NodeAsmR
import Lvm6NodeCells
import Lvm6NodeBitsSound
import Lvm6TyStmt

/-!
# The stack's `STREAM` words and the readers (Δ6 cone 3)

Moved unchanged from `Lvm6NodeAsmG` (removed in the swap).
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6 colOf)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Dep
open LeanVM.Parameters

/-! ## The stack's `STREAM` words and the readers -/

/-- **Stream word `j` of a stack** (`C_rec`'s slot 33). -/
def stW (q : Stack) (j : ℕ) : FK := FK.ofBF64 (q (QD.streamIdx j))

/-- The stream words of a stack. -/
def wsS (q : Stack) : List Word := (List.range (2 ^ 16)).map fun j ↦ (stW q j).val.toBitVec

/-- The signature cells' values read off a stack: cell `sgC + i` is stream word `sB + i`. -/
def sigV (q : Stack) (n : ℕ) : FK := stW q (QD.sB + (n - sgC))

/-- **The child's trace read off a stack.** -/
def trOfS (q : Stack) : Trace := decode6 physicalPlan (wsS q)

/-- **`σ'` read off a stack** (stream words `sB …`, `readSig`'s order). -/
def σOfS (q : Stack) : Sig := sigAt' (sigV q) sgC

/-- **`σ_leaf` read off a stack** (stream words `sB + 597 …`, as stored). -/
def σlOfS (q : Stack) : Sig := sigAt' (sigV q) (sgC + 597)

end Lvm6.Node.Asm
