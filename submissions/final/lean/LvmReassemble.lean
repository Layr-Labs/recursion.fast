import LvmDriver
set_option autoImplicit false
namespace Lvm.Replay
open RecursionFast Lvm
def bl (b:ByteArray):List UInt8:=b.data.toList
def dflt:ByteArray × Digest:=(ByteArray.empty,zeroDigest)
def qOf (tr:Trace) (i:Nat):ByteArray:=(tr.getD i dflt).1
def aOf (tr:Trace) (i:Nat):Digest:=(tr.getD i dflt).2
def posVal (tr:Trace) (pe h j:Nat):Nat:=(answerBits (aOf tr (pe + j / 8)) >>> (j % 8 * h)) % 2 ^ h
inductive EK where
  | q0
  | fs (st:Nat)
  | leaf
  | node (pe h j lvl:Nat) (cap:Option (Nat × Nat × Nat))
  deriving DecidableEq,Repr,Inhabited
structure PE where
  k:EK
  len:Nat
  deriving DecidableEq,Repr,Inhabited
structure WS where
  i:Nat
  pend:Nat
  st:Nat
  pcaps:List (Ref × Nat × Nat)
  caps:List (Ref × Nat × Nat × Nat)
  pe:Nat
  posRef:Option Ref
  ok:Bool
  deriving Repr
def WS.settle (w:WS):WS :=
  { w with caps:=w.pcaps.map (fun c => (c.1,w.i,32 + c.2.1,c.2.2)) ++ w.caps,pcaps:=[] }
def openPlan (L:Level) (pe ce co:Nat):List PE :=
  (List.range L.t).flatMap fun j => ⟨.leaf,L.row⟩ :: (List.range L.path).map fun lvl =>
    ⟨.node pe L.height j lvl (if lvl + 1=L.path then some (ce,co,L.path) else none),64⟩
def planItem (p:Params) (w:WS):Item→List PE × WS
  | .read m => ([],{ w with pend:=w.pend + eBytes * m })
  | .readW m wd => ([],{ w with pend:=w.pend + wd * m })
  | .cap c r => ([],{ w with pcaps:=(r,w.pend,nodeBytes * 2 ^ c) :: w.pcaps,
                              pend:=w.pend + nodeBytes * 2 ^ c })
  | .sample => ([⟨.fs w.st,32 + w.pend⟩],{ w.settle with i:=w.i + 1,pend:=0,st:=w.i })
  | .positions r =>
    let n:=(p.level r).nPosQ
    ((List.range n).map (fun k => if k=0 then ⟨.fs w.st,32 + w.pend⟩ else ⟨.fs (w.i + k - 1),32⟩),
      { w.settle with i:=w.i + n,pend:=0,st:=w.i + n - 1,pe:=w.i,posRef:=some r,
                      ok:=w.ok && decide (1≤n) })
  | .opening r =>
    let L:=p.level r
    match w.caps.find? (·.1 == r) with
    | none => ([],{ w with ok:=false })
    | some (_,ce,co,nb) =>
      (openPlan L w.pe ce co,
        { w with i:=w.i + L.t * (1 + L.path),
                 ok:=w.ok && w.pend == 0 && w.pcaps.isEmpty && w.posRef == some r &&
                   decide (1≤L.path) && decide (L.path≤L.height) &&
                   decide (nodeBytes * 2 ^ (L.height - L.path)≤nb) && decide (L.row≤queryCap) &&
                   decide (positionsPerAnswer * (L.nPosQ - 1) < L.t) && decide (L.t≤positionsPerAnswer * L.nPosQ) })
def planItems (p:Params):WS→List Item→List PE × WS
  | w,[] => ([],w)
  | w,it :: its =>
    let a:=planItem p w it
    let b:=planItems p a.2 its
    (a.1 ++ b.1,b.2)
def w0:WS:=⟨2,0,1,[],[],0,none,true⟩
def planAll (p:Params):List PE × WS:=planItems p w0 (schedule p)
def plan (p:Params):List PE:=⟨.q0,7⟩ :: ⟨.fs 0,seedLenP p⟩ :: (planAll p).1
def PlanOk (p:Params):Prop :=
  (planAll p).2.ok=true∧(planAll p).2.pend=0∧(planAll p).2.pcaps=[]
instance (p:Params):Decidable (PlanOk p):=by unfold PlanOk; infer_instance
def Good (tr:Trace) (i:Nat) (e:PE):Prop :=
  (qOf tr i).size=e.len ∧
  match e.k with
  | .q0 => qOf tr i=q0Query
  | .fs st => (bl (qOf tr i)).take 32=(aOf tr st).toList
  | .leaf => True
  | .node pe h j lvl cap =>
    (if (posVal tr pe h j >>> lvl) % 2=0 then (bl (qOf tr i)).take 32 else (bl (qOf tr i)).drop 32) =
        (aOf tr (i - 1)).toList ∧
      match cap with
      | none => True
      | some (ce,co,path) =>
        aOf tr i=Vector.ofFn fun x => (qOf tr ce).get! (co + nodeBytes * (posVal tr pe h j >>> path) + x.val)
def LinkOk (p:Params) (tr:Trace):Prop :=
  tr.length=(plan p).length ∧ ∀ i < tr.length,Good tr i ((plan p).getD i default)
def contrib (tr:Trace) (i:Nat) (e:PE):List UInt8 :=
  match e.k with
  | .q0 => []
  | .fs _ => (bl (qOf tr i)).drop 32
  | .leaf => bl (qOf tr i)
  | .node .. =>
    if (bl (qOf tr i)).take 32=(aOf tr (i - 1)).toList then (bl (qOf tr i)).drop 32 else (bl (qOf tr i)).take 32
def bodyFrom (tr:Trace) (P:List PE) (i:Nat):List UInt8 :=
  (List.range' i (P.length - i)).flatMap fun k => contrib tr k (P.getD k default)
def hdr8:List UInt8:=[0x53,0,0,0,0,0,0,0]
def reassemble (p:Params) (tr:Trace):ByteArray:=⟨(hdr8 ++ bodyFrom tr (plan p) 0).toArray⟩
end Lvm.Replay
