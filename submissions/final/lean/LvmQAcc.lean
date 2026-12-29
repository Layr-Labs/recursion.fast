import LvmQAccParts
import LvmDecideM3Real
import LvmQLinkArithRead
import LvmQEqKeccakRead
section
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1 DM
def hdrLaneS (vk:Vector UInt8 32) (sig:ByteArray) (i:Nat):FK :=
  if 1≤ i∧i < 5 then (digestLanes vk).getD (i - 1) 0 else kAt sig (8 * (11 + i))
theorem list_eq_range_getD (l:List FK):l=(List.range l.length).map fun i => l.getD i 0:=by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD,h1]
theorem map_range_add (f:Nat→FK) (a b:Nat) :
    (List.range (a + b)).map f=(List.range a).map f ++ (List.range b).map fun i => f (a + i):=by
  rw [List.range_add,List.map_append,List.map_map]; rfl
end Lvm.QAcc
end
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1
structure AccIn where
  L:Nat
  dk:Nat
  la:Nat
  τp:Nat
  pb:Nat
  rc:List Cell
  ppt:List Cell
  pv:Cell
  fx:List Cell
namespace AccIn
variable (A:AccIn)
def kap (i:Nat):Nat:=A.L + 5 + 9 * i
def h0:Nat:=A.L + 9 * A.dk
def hL (j:Nat):Nat:=A.h0 + 5 + 3 * j
def tL:Nat:=A.h0 + 3 * (accVars + 1) + 5
def z0:Nat:=A.h0 + 3 * (accVars + 1) + 9
def zL:Nat:=A.z0 + 5
def bC (kb i:Nat):Cell:=(A.rc ++ (List.range A.dk).map fun j => ec (kb + j)).getD i (ec 0)
def pp (i:Nat):Cell:=A.ppt.getD i (ec 0)
end AccIn
def accLane (j:Nat):Nat:=626 + 3 * j
def qacc (A:AccIn):BM Unit:=do
  let g:=kc A.pb
  let zo ← consts A.pb
  let kb ← ldEsB ((List.range A.dk).map A.kap)
  let sP ← qpub A.pp zo.1 zo.2 A.τp 11 (A.pb + 1) pubLanes
  assertEqE A.pv sP g
  let y ← qyown kb A.la A.dk zo.1 zo.2 A.fx
  let hb ← ldEsB ((List.range (accVars + 1)).map A.hL)
  let ab ← ldEsB ((List.range (accVars + 1)).map accLane)
  assertEqE (ec hb) (ec (ab + accVars)) g
  let sh ← macChain ((List.range (accVars + 1)).map fun j => (zo.2,ec (hb + j))) zo.1
  assertEqE sh y g
  let t ← ldE A.tL
  let hv ← horner ((List.range (accVars + 1)).map fun j => ec (hb + j)) t zo.1
  let pts ← linePts ((List.range accVars).map fun i => (ec (ab + i),A.bC kb i)) t
  let pc ← ldEsB ((List.range (accVars + 1)).map fun j => A.pb + 615 + 3 * j)
  let _ ← assertEqs ((List.range accVars).map fun i => (pts.getD i default,ec (pc + i))) g
  assertEqE hv (ec (pc + accVars)) g
  let zz ← ldE A.zL
  assert0 zz g
end Lvm.QAcc
