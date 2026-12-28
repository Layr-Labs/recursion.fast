import PackedBundle0266
import Lvm6Inner4Node

section BroadLvm6NodeBCopy
-- Step-16 `1-SP` child readers (`childB0`, `childB1`, `witOfB`) directly on `M_32 = 21` stack `q32`,
-- and exact equality to `Lvm6.Inner4Ary.Node.wsOfQ4` / `sigOfQ4` on `viewB q32` (zero legacy 3L imports!).

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node

/-- Copy 0 (`Pure4`) `STREAM_0` words read directly from `unpackStack32 q32` at `29 * 2^15 + [0, 19771)`. -/
def wsB0 (q32 : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j ↦
    if j < 19771 then BF64.toBitVec (unpackStack32 q32 (29 * 2 ^ 15 + j)) else BF64.toBitVec 0

/-- Copy 1 (`Leaf4`) `STREAM_1` words read directly from `unpackStack32 q32` at `30 * 2^15 + [0, 27072)`. -/
def wsB1 (q32 : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j ↦
    if j < 27072 then BF64.toBitVec (unpackStack32 q32 (30 * 2 ^ 15 + j)) else BF64.toBitVec 0

/-- Copy 0 (`Pure4`) signature read directly from `unpackStack32 q32` at `479 * 2^11`. -/
def sigB0 (q32 : Stack) : Sig :=
  Lvm.QSig.sigAt'
    (fun a ↦ FK.ofBF64 (unpackStack32 q32 (479 * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg

/-- Copy 1 (`Leaf4`) signature read directly from `unpackStack32 q32` at `495 * 2^11`. -/
def sigB1 (q32 : Stack) : Sig :=
  Lvm.QSig.sigAt'
    (fun a ↦ FK.ofBF64 (unpackStack32 q32 (495 * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg

/-- Copy 0 (`Pure4`) signed child extracted from Step-16 `1-SP` stack `q32`. -/
def childB0 (q32 : Stack) : Signed :=
  let tr := Lvm6.Q.decode6 planPure4_t7 (wsB0 q32)
  ⟨reassemble4 planPure4_t7 tr, tr, sigB0 q32⟩

/-- Copy 1 (`Leaf4`) signed child extracted from Step-16 `1-SP` stack `q32`. -/
def childB1 (q32 : Stack) : Signed :=
  let tr := Lvm6.Q.decode6 planLeaf4_t8 (wsB1 q32)
  ⟨reassemble4 planLeaf4_t8 tr, tr, sigB1 q32⟩

/-- Step-16 `1-SP` witness extracted from `(x, q32)`. -/
def witOfB (x : Lvm6.Hdr) (q32 : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB0 q32) (childB1 q32)

end Lvm6.NodeB
end BroadLvm6NodeBCopy

section BroadLvm6NodeBThm
set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Asm
open Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node

end Lvm6.NodeB
end BroadLvm6NodeBThm
