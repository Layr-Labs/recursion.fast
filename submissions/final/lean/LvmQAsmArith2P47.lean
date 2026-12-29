import LvmQAsmLay
import LvmQWire
import LvmQAsmBorrow
import LvmQLinkArithKS
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm
def phaseByte (p:Params) (ph:Phase):Nat :=
  ((phaseFirst p).find? (·.1 == ph)).elim 0 (·.2.2)
def arithPos (p:Params):List Nat :=
  let tp:=phaseByte p .tape + 24 * p.tableEvals
  let ks:=phaseByte p .ks
  [tp,tp + 72 * p.logN,tp + 72 * p.logN + 24 * lanes,phaseByte p .wire,
   ks,ks + 72 * p.ksLog,ks + 72 * p.ksLog + 24 * lanes,phaseByte p .ksLink]
def aLane (p:Params) (k:Nat):Nat:=((arithPos p).getD k 0 + 40) / 8
def loadEs (D a st:Nat):BM LoopOut :=
  loop [D] [⟨.loadE,.E,[.abs ⟨.K,a,[st]⟩,.abs ⟨.K,a + 1,[st]⟩,.abs ⟨.K,a + 2,[st]⟩]⟩]
def sbCells (C:QCfg):List Cell:=(List.range 256).map fun q => kc (bsB C + q)
structure P47Out where
  r:List Cell
  v:List Cell
  tape:Lvm.Q1.TapeOut
  mb:List Cell
  wire:Lvm.Q1.WireOut
  rk:List Cell
  vk:List Cell
  kko:Lvm.Q1.GkrOut
def phases47 (C:QCfg):BM P47Out:=do
  let g:=kc (pbB C)
  let p:=C.p
  let r ← loadEs (clog2 p.logN) (aLane p 0) 9
  let v ← loadEs 5 (aLane p 1) 3
  let tp ← Lvm.Q1.tapeGadget (p.logN - 5) (aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← Lvm.Q1.wireGadget (p.logN - 5) (aLane p 3) tp.cv mb (sbCells C) g z.n
  let rk ← loadEs (clog2 p.ksLog) (aLane p 4) 9
  let vk ← loadEs 5 (aLane p 5) 3
  let kko ← Lvm.Q1.gkrGadget (p.ksLog - 4) (aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (clog2 p.ksLog) (aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0),(List.range 25).map (v.cell 0),tp,mb,wo,
    (List.range p.ksLog).map (rk.cell 0),(List.range 25).map (vk.cell 0),kko⟩
end Lvm.Har
