import LvmLoopIR
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
structure Cell where
  ty:Ty
  n:Nat
  deriving DecidableEq,Repr,Inhabited
def Cell.addr (c:Cell):Addr:=⟨c.ty,c.n,[]⟩
abbrev kc (n:Nat):Cell:=⟨.K,n⟩
abbrev ec (n:Nat):Cell:=⟨.E,n⟩
structure Ptr where
  k:Nat
  e:Nat
  deriving DecidableEq,Repr,Inhabited
def Ptr.at (p:Ptr):Ty→Nat
  | .K => p.k
  | .E => p.e
inductive Seg where
  | row (r:Row)
  | blk (B:Block)
  deriving Repr
def Seg.w (τ:Ty):Seg→Nat
  | .row r => r.w τ
  | .blk B => B.tw τ * B.size
def segsW (τ:Ty) (δ:List Seg):Nat:=(δ.map (Seg.w τ)).sum
def Ptr.adv (p:Ptr) (δ:List Seg):Ptr:=⟨p.k + segsW .K δ,p.e + segsW .E δ⟩
def BM (α:Type):Type:=Ptr→α × List Seg
@[inline] def BM.bind {α β:Type} (m:BM α) (f:α→BM β):BM β:=fun p =>
  let r:=m p
  let r':=f r.1 (p.adv r.2)
  (r'.1,r.2 ++ r'.2)
instance:Monad BM where
  pure x:=fun _ => (x,[])
  bind:=BM.bind
def getPtr:BM Ptr:=fun p => (p,[])
def emit (r:Row):BM Unit:=fun _ => ((),[.row r])
def rowRes (τ:Ty) (r:Row):BM Cell:=fun p => (⟨τ,p.at τ⟩,[.row r])
def emitBlk (B:Block):BM Unit:=fun _ => ((),[.blk B])
def seqAll {α:Type}:List (BM α)→BM (List α)
  | [] => pure []
  | m :: ms => do
    let x ← m
    let xs ← seqAll ms
    pure (x :: xs)
def forN {α:Type} (n:Nat) (f:Nat→BM α):BM (List α):=seqAll ((List.range n).map f)
def jn:Ty→Ty→Ty
  | .K,.K => .K
  | _,_ => .E
def mulAdd (τ:Ty) (a b d:Cell):BM Cell:=rowRes τ ⟨.muladd,τ,[a.addr,b.addr,d.addr]⟩
def lin (τ:Ty) (k k':FK) (a b:Cell):BM Cell:=rowRes τ ⟨.lin k k',τ,[a.addr,b.addr]⟩
def assert0 (a gate:Cell):BM Unit:=emit ⟨.assert0,.K,[a.addr,gate.addr]⟩
def loadE (a₀ a₁ a₂:Cell):BM Cell:=rowRes .E ⟨.loadE,.E,[a₀.addr,a₁.addr,a₂.addr]⟩
def readd (τ:Ty) (lo m:Nat) (α:Cell):BM Cell:=rowRes τ ⟨.readd lo m,τ,[α.addr]⟩
def fixmul (τ:Ty) (a d:Cell):BM Cell:=rowRes τ ⟨.fixmul,τ,[a.addr,d.addr]⟩
def mad (a b d:Cell):BM Cell:=mulAdd (jn (jn a.ty b.ty) d.ty) a b d
def add (a b:Cell):BM Cell:=lin (jn a.ty b.ty) 1 0 a b
def addK (a:Cell) (k':FK):BM Cell:=lin a.ty 0 k' a a
def scale (k:FK) (a:Cell):BM Cell:=lin a.ty (k + 1) 0 a a
def const (τ:Ty) (k':FK) (x:Cell):BM Cell:=lin τ 1 k' x x
def copy (a:Cell):BM Cell:=lin a.ty 0 0 a a
def assertEq (a b gate:Cell):BM Unit:=do
  let d ← add a b
  assert0 d gate
def assertEqK (a:Cell) (k':FK) (gate:Cell):BM Unit:=do
  let d ← addK a k'
  assert0 d gate
def gpow (e:Nat):FK:=FK.x ^ e
def gpowBits (lo s:Nat) (x:Cell):List Cell→BM Cell
  | [] => const .K (gpow lo) x
  | β₀ :: bs => do
    let a₀ ← lin .K (gpow lo * (gpow s + 1) + 1) (gpow lo) β₀ β₀
    gpowBitsGo s 1 a₀ bs
where
  gpowBitsGo (s k:Nat) (acc:Cell):List Cell→BM Cell
    | [] => pure acc
    | β :: bs => do
      let u ← lin .K (gpow (s * 2 ^ k)) 0 acc acc
      let acc' ← mulAdd .K β u acc
      gpowBitsGo s (k + 1) acc' bs
inductive Opd where
  | abs (a:Addr)
  | cur (t:Nat)
  | prev (t:Nat)
  deriving Repr,Inhabited
def Cell.opd (c:Cell):Opd := .abs c.addr
structure LRow where
  op:Op
  ty:Ty
  args:List Opd
  deriving Repr
instance:Inhabited LRow:=⟨⟨.assert0,.K,[]⟩⟩
def LRow.w (τ:Ty) (r:LRow):Nat:=Row.w τ ⟨r.op,r.ty,[]⟩
def ltw (τ:Ty) (tpl:List LRow):Nat:=(tpl.map (LRow.w τ)).sum
def lrank (τ:Ty) (tpl:List LRow) (t:Nat):Nat:=((tpl.take t).map (LRow.w τ)).sum
def scaledStrides:List Nat→Nat→List Nat
  | [],_ => []
  | d :: ds,w => w :: scaledStrides ds (w * 2 ^ d)
def curAddr (p:Ptr) (dims:List Nat) (tpl:List LRow) (t:Nat):Addr :=
  let τ:=(tpl.getD t default).ty
  ⟨τ,p.at τ + lrank τ tpl t,scaledStrides dims (ltw τ tpl)⟩
def Opd.resolve (p:Ptr) (dims:List Nat) (tpl:List LRow):Opd→Addr
  | .abs a => a
  | .cur t => curAddr p dims tpl t
  | .prev t =>
    let a:=curAddr p dims tpl t
    { a with base:=a.base - ltw a.ty tpl }
def mkLoop (p:Ptr) (dims:List Nat) (tpl:List LRow):Block :=
  ⟨dims,tpl.map fun r => ⟨r.op,r.ty,r.args.map (Opd.resolve p dims tpl)⟩⟩
structure LoopOut where
  p:Ptr
  dims:List Nat
  tpl:List LRow
def LoopOut.cell (o:LoopOut) (t jf:Nat):Cell :=
  let τ:=(o.tpl.getD t default).ty
  ⟨τ,o.p.at τ + lrank τ o.tpl t + ltw τ o.tpl * jf⟩
def LoopOut.addr (o:LoopOut) (t:Nat):Addr:=curAddr o.p o.dims o.tpl t
def loop (dims:List Nat) (tpl:List LRow):BM LoopOut:=fun p =>
  (⟨p,dims,tpl⟩,[.blk (mkLoop p dims tpl)])
def prologueRow (init:Nat→Cell) (t:Nat) (r:LRow):List Seg :=
  match r.op with
  | .assert0 => []
  | _ => [.row ⟨.lin 0 0,r.ty,[(init t).addr,(init t).addr]⟩]
def prologueSegs (init:Nat→Cell):Nat→List LRow→List Seg
  | _,[] => []
  | t,r :: rs => prologueRow init t r ++ prologueSegs init (t + 1) rs
def prologue (tpl:List LRow) (init:Nat→Cell):BM Unit:=fun _ => ((),prologueSegs init 0 tpl)
def loopP (dims:List Nat) (tpl:List LRow) (init:Nat→Cell):BM LoopOut:=do
  prologue tpl init
  loop dims tpl
def glueCap:Nat:=49152
def groupAux:List Seg→List Row × List Block
  | [] => ([],[])
  | .row r :: δ =>
    let g:=groupAux δ
    if decide (glueCap≤g.1.length) then
      ([r],if g.1.isEmpty then g.2 else ⟨[],g.1⟩ :: g.2)
    else (r :: g.1,g.2)
  | .blk B :: δ => let g:=groupAux δ; ([],B :: (if g.1.isEmpty then g.2 else ⟨[],g.1⟩ :: g.2))
def group (δ:List Seg):List Block :=
  let g:=groupAux δ
  if g.1.isEmpty then g.2 else ⟨[],g.1⟩ :: g.2
def toProgram {α:Type} (nInK nInE:Nat) (m:BM α):Program :=
  let bs:=group (m ⟨nInK,nInE⟩).2
  ⟨nInK,nInE,bs,(List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩
def rowOkC (cl:Ty→Nat) (dims:List Nat) (tw:Ty→Nat) (r:Row):Bool :=
  r.typeOk &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides dims (tw a.ty) < cl a.ty)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m≤cl r.ty)
  | _ => true
def blockOkAt (p:Ptr) (B:Block):Bool :=
  (List.range B.tpl.length).all fun t =>
    rowOkC (fun τ => p.at τ + B.rank τ t) B.dims B.tw (B.tpl.getD t default)
def segsOk:Ptr→List Seg→Bool
  | _,[] => true
  | p,.row r :: δ => rowOkC p.at [] (fun _ => 0) r && segsOk (p.adv [.row r]) δ
  | p,.blk B :: δ => blockOkAt p B && segsOk (p.adv [.blk B]) δ
end Lvm.Loop.Build
