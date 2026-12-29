import PackedBundle0231
import PackedBundle0131
import PackedBundle0172Part1
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
namespace Lvm6.Subfield32.Fold

open Lvm6.X (rdE2 HoldsW foldArith bitsToNat_cons')
open Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

/-! ## The straight-line kit -/

/-- A straight-line operation. -/
inductive SOp where
  | cst (d : ℕ) (w : Word)
  | op (o : XOp) (d a b : ℕ)
  | mul (d a b : ℕ)
  | ld (d a : ℕ)
  | point (d : ℕ)

namespace SOp

/-- The operation as `XIR`. -/
def ir : SOp → XIR
  | cst d w => .blk [.const d w]
  | op o d a b => .blk [.op o d a b]
  | mul d a b => .blk (mulKC d a b)
  | point d => basisCode d gates
  | ld d a => .load d a

end SOp

/-- The operations in order. -/
def sIR : List SOp → XIR
  | [] => .blk []
  | o :: os => .seq o.ir (sIR os)

/-! ## The fold program -/

/-- Fold registers. -/ def fC : ℕ := 210
/-- A fold register. -/ def fNn : ℕ := 211
/-- A fold register. -/ def fK : ℕ := 212
/-- A fold register. -/ def fP : ℕ := 213
/-- A fold register. -/ def fQ : ℕ := 214
/-- A fold register. -/ def fX : ℕ := 216
/-- A fold register. -/ def fA0 : ℕ := 217
/-- A fold register. -/ def fA1 : ℕ := 218
/-- A fold register. -/ def fB0 : ℕ := 219
/-- A fold register. -/ def fB1 : ℕ := 220
/-- A fold register. -/ def fT : ℕ := 221
/-- A fold register. -/ def fa0 : ℕ := 222
/-- A fold register. -/ def fa1 : ℕ := 223
/-- A fold register. -/ def fb0 : ℕ := 224
/-- A fold register. -/ def fb1 : ℕ := 225
/-- A fold register. -/ def fc0 : ℕ := 226
/-- A fold register. -/ def fc1 : ℕ := 227
/-- A fold register. -/ def ft0 : ℕ := 228
/-- A fold register. -/ def ft1 : ℕ := 229
/-- A fold register. -/ def ft2 : ℕ := 230
/-- A fold register. -/ def ft3 : ℕ := 231
/-- A fold register. -/ def ft4 : ℕ := 232
/-- A fold register. -/ def fG : ℕ := 233
/-- A fold register. -/ def fV : ℕ := 234
/-- A fold register. -/ def fW : ℕ := 235
/-- A fold register. -/ def f4 : ℕ := 236
/-- A fold register. -/ def f2 : ℕ := 237
/-- A fold register. -/ def fQ1 : ℕ := 238
/-- Outer position-loop counter. -/ def fC2 : ℕ := 239
/-- Outer position-loop bound (`2 ^ h`). -/ def fN2 : ℕ := 240

/-- The prologue: pointers, constants, outer/inner bounds, and challenges `α` (`fA0`, `fA1`), `β` (`fB0`, `fB1`). -/
def foldPro (h m inB outB chA : ℕ) : List SOp :=
  [.cst fP (toWord inB), .cst fQ (toWord outB), .cst fK (toWord 0), .cst fG (toWord 2), .cst f4 (toWord 4),
    .cst f2 (toWord 2), .cst fNn (toWord (2 ^ m)), .cst fN2 (toWord (2 ^ h)), .cst fT (toWord chA),
    .ld fA0 fT, .op .add fT fT cOne, .ld fA1 fT, .op .add fT fT cOne,
    .ld fB0 fT, .op .add fT fT cOne, .ld fB1 fT]

/-- Hoisted per-position setup: `x = pt(p)`, `c = α + β·x` computed once per position `p < 2^h`. -/
def foldPosPre : List SOp :=
  [.op .or fX fK fK, .point fX, .mul fc0 fB0 fX, .op .xor fc0 fc0 fA0, .mul fc1 fB1 fX, .op .xor fc1 fc1 fA1]

/-- One lane at fixed position `p`: the loads and `out = b + c·a` (5 products, no `.point`). -/
def foldLanePre : List SOp :=
  [.ld fa0 fP, .op .add fT fP cOne, .ld fa1 fT, .op .add fT fT cOne, .ld fb0 fT, .op .add fT fT cOne, .ld fb1 fT,
    .mul ft0 fc0 fa0, .mul ft1 fc1 fa1, .mul ft2 fc0 fa1, .mul ft3 fc1 fa0, .mul ft4 fG ft1,
    .op .xor fV ft0 ft1, .op .xor fV fV fb0, .op .xor fW ft2 ft3, .op .xor fW fW ft4, .op .xor fW fW fb1,
    .op .add fQ1 fQ cOne]

/-- Inner-loop pointer steps. -/
def foldLanePost : List SOp := [.op .add fP fP f4, .op .add fQ fQ f2]

/-- Inner lane-loop body. -/
def foldLaneBody : XIR := .seq (sIR foldLanePre) (.seq (.store fQ fV) (.seq (.store fQ1 fW) (sIR foldLanePost)))

/-- Outer-loop position step. -/
def foldPosPost : List SOp := [.op .add fK fK cOne]

/-- Outer position-loop body: compute `c(p)` once, then fold all `2^m` lanes at position `p`. -/
def foldPosBody (m : ℕ) : XIR :=
  .seq (sIR foldPosPre) (.seq (.loopK fC fNn (toWord (2 ^ m)) foldLaneBody) (sIR foldPosPost))

/-- **The `E2` fold** of `2^(h+m)` output lanes, with `.point` hoisted to the outer `2^h` loop. -/
def foldIR (h m inB outB chA : ℕ) : XIR :=
  .seq (sIR (foldPro h m inB outB chA)) (.loopK fC2 fN2 (toWord (2 ^ h)) (foldPosBody m))

end Lvm6.Subfield32.Fold
