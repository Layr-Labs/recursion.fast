import LvmQAsmTabs
import LvmTypedLayout
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QAsm
def affOn (f:Nat→Nat) (x₀ l:Nat):Option (Nat × Nat) :=
  let b:=f x₀
  let s:=f (x₀ + 1) - b
  if l=0 then some (b,0)
  else if b≤f (x₀ + 1)∧(List.range (2 ^ l)).all (fun j => f (x₀ + j) == b + s * j) then some (b,s) else none
def _root_.Lvm.BitsTab.BSpec.cellFns (S:BSpec):List (Nat→Nat) :=
  (if S.rd then [S.wc] else []) ++ (List.range S.outs.length).map fun j => S.oc j
def _root_.Lvm.BitsTab.BSpec.cellTabs (S:BSpec):List (Array Nat):=S.cellFns.map fun f => (Array.range S.n).map f
def affOnA (a:Array Nat) (x₀ l:Nat):Bool :=
  let b:=a.getD x₀ 0
  let s:=a.getD (x₀ + 1) 0 - b
  l == 0 || (decide (b≤a.getD (x₀ + 1) 0) && (List.range (2 ^ l)).all fun j => a.getD (x₀ + j) 0 == b + s * j)
theorem tab_getD (f:Nat→Nat) {n i:Nat} (hi:i < n):((Array.range n).map f).getD i 0=f i:=by
  simp [Array.getD_eq_getD_getElem?,hi]
def _root_.Lvm.BitsTab.BSpec.affChunk (ts:List (Array Nat)) (x₀ l:Nat):Bool:=ts.all fun a => affOnA a x₀ l
def _root_.Lvm.BitsTab.BSpec.chunkAt (S:BSpec) (ts:List (Array Nat)) (x₀:Nat):Nat→Nat
  | 0 => 0
  | l + 1 => if x₀ % 2 ^ (l + 1)=0∧x₀ + 2 ^ (l + 1)≤S.n∧BSpec.affChunk ts x₀ (l + 1) then l + 1
    else S.chunkAt ts x₀ l
def _root_.Lvm.BitsTab.BSpec.chunksGo (S:BSpec) (ts:List (Array Nat)):Nat→Nat→List (Nat × Nat)
  | 0,_ => []
  | fuel + 1,x₀ =>
    if S.n≤x₀ then [] else
      let l:=S.chunkAt ts x₀ (Nat.log2 (S.n - x₀))
      (x₀,l) :: S.chunksGo ts fuel (x₀ + 2 ^ l)
def _root_.Lvm.BitsTab.BSpec.chunks (S:BSpec):List (Nat × Nat):=S.chunksGo S.cellTabs S.n 0
def cellAddr (f:Nat→Nat) (x₀ l:Nat):Addr :=
  match affOn f x₀ l with
  | some (b,s) => ⟨.K,b,[s]⟩
  | none => ⟨.K,f x₀,[0]⟩
def bitOp (bw x₀ z:Nat):AOp := .word (bw + 64 * x₀ + z) 64
def _root_.Lvm.BitsTab.BSpec.chunkRows (S:BSpec) (bw x₀ l:Nat):List ARow :=
  ((List.range 64).map fun z => (⟨[(0,bitOp bw x₀ z,1),(1,bitOp bw x₀ z,1),(2,bitOp bw x₀ z,1)]⟩:ARow)) ++
  (if S.rd then [⟨(2,.cell (cellAddr S.wc x₀ l),1) ::
      (List.range 64).map fun z => (2,bitOp bw x₀ z,FE.ofK (wt z))⟩] else []) ++
  (List.range S.outs.length).map fun j =>
    ⟨(2,.cell (cellAddr (S.oc j) x₀ l),1) ::
      ((List.range 64).filter fun z => (S.out j).coef z != 0).map fun z => (2,bitOp bw x₀ z,FE.ofK ((S.out j).coef z))⟩
def _root_.Lvm.BitsTab.BSpec.ablks (S:BSpec) (bw:Nat):List ABlk:=S.chunks.map fun c => ⟨c.2,S.chunkRows bw c.1 c.2⟩
def noData:QData:=⟨[],[],[],0,[]⟩
def bitsAux (C:QCfg) (bw:Nat→Nat):List ABlk :=
  (bspecs C noData).zipIdx.flatMap fun x => x.1.ablks (bw x.2)
def bitsWords (C:QCfg):List Nat:=(bspecs C noData).map fun S => 64 * S.n
end Lvm.QTyped
