import LvmTypedLay
import LvmQAsmProg
import LvmQTypedBits
import LvmQAsmArith2Tab
import LvmQAccParts
import LvmQAcc
import LvmVFastQ
import LvmTypedV
import LvmKS14Layout
import LvmBusILookup
import LvmWiringKF
import LvmTyped
import LvmQBuildWf
import LvmQTypedSWire
import LvmWiringX

-- LvmTypedLayQ.lean
section
-- New for lvm2 (roll 8 = B1, B1-K): the layout specification of the node program (`LSpec`): its input regions
-- (`LvmQAsmLay`), QLT's static `readd` targets (`qltPadded`, B1-P1P2 §1 "Row kinds"), the `BITS` tables
-- (`bspecs`); and the typed layouts `layQ C D`. Adapted from B1-W's `mkWorld` (its probe tool).







section
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har
abbrev tX:Nat:=20
abbrev tY:Nat:=21
abbrev tR:Nat:=19
abbrev tVars:Nat:=2 + tX + tY
abbrev tMB:Nat:=12
def zRP (P:Nat):Nat:=P + 72 * tX
def zAbcP (P:Nat):Nat:=zRP P + 120 * tX
def wGP (P:Nat):Nat:=zAbcP P + 72
def wRP (P:Nat):Nat:=wGP P + 72
def wVP (P:Nat):Nat:=wRP P + 120 * tY
def rRP (P:Nat):Nat:=wVP P + 192
def rVP (P:Nat):Nat:=rRP P + 120 * tR
def aP (P:Nat):Nat:=rVP P + 24
def mbP (P:Nat):Nat:=aP P + 144 + 24 * (tVars + 1) + 72 + 24
def neg1 (x:Cell):BM Cell:=addK x 1
def eqConstG (z o:Cell):List Cell→Nat→BM Cell
  | [],_ => pure o
  | r :: rs,b => do
    let t ← eqConstG z o rs (b / 2)
    if b % 2=1 then mulAdd .E t r z else do
      let u ← neg1 r
      mulAdd .E t u z
def dotConstG (al:Nat→Cell) (z o:Cell) (n:Nat) (cs:List FK):BM Cell:=do
  let eb ← Lvm.Loop.Build.eqTab al z o false n
  let rec go:List (Nat × FK)→Cell→BM Cell
    | [],acc => pure acc
    | (k,c) :: l,acc => do
      let acc' ← if c=0 then pure acc else lin .E c 0 acc (ec (eb + k))
      go l acc'
  go (cs.zipIdx.map fun x => (x.2,x.1)) z
structure TReg where
  base:Nat
  log:Nat
  off:Nat
  deriving Repr,Inhabited,DecidableEq
structure TData where
  com:List TReg
  ks:List TReg
  sig:List TReg
  sflat:Nat
  pub:Nat
  one:Nat
  qlt:Option (Nat × Nat × List FK)
  mbS:List TShape
  mbR:Nat
  mbFix:List (Nat × Nat × Nat × Nat)
  mbD:Nat:=tMB
instance:Inhabited TData:=⟨⟨[],[],[],0,0,0,none,[],0,[],tMB⟩⟩
def zeroG (z g:Cell) (P:Nat):BM (List Cell × List Cell):=do
  let tb ← ldEsP ((P + 40) / 8) 9 tX
  let q ← getPtr
  let fin ← QB.scRunQ3 (binParts tX) (zRP P / 8) (fun i => tb.1 + i) (fun _ => 1) z
  let abc ← ldEs ((zAbcP P + 40) / 8) 3 3
  let t ← mulAdd .E (abc.getD 0 z) (abc.getD 1 z) (abc.getD 2 z)
  assertEq fin t g
  pure ((List.range tX).map fun i => ec (q.e + 3 + 7 * i),abc)
def regSelG (z o:Cell) (ry:List Cell) (R:TReg):BM Cell:=eqConstG z o (ry.drop R.log) (R.base >>> R.log)
def virtG (z o:Cell) (T:TData) (pb:Nat) (ry:List Cell):BM Cell:=do
  let sP ← regSelG z o ry ⟨T.pub,10,0⟩
  let vP ← Lvm.QAcc.qpub (fun i => ry.getD i z) z o 10 11 (pb + 1) pubLanes
  let w ← mulAdd .E sP vP z
  let e1 ← eqConstG z o ry T.one
  let w ← add w e1
  match T.qlt with
  | none => pure w
  | some (b,l,cs) => do
    let sQ ← regSelG z o ry ⟨b,l,0⟩
    let vQ ← dotConstG (fun i => ry.getD i z) z o l cs
    mulAdd .E sQ vQ w
def wireG (z o g:Cell) (T:TData) (pb P:Nat) (abc:List Cell) :
    BM (List Cell × List Cell × List Cell):=do
  let γ ← Lvm.QAcc.ldE ((wGP P + 40) / 8)
  let u ← mulAdd .E γ (abc.getD 2 z) (abc.getD 1 z)
  let c0 ← mulAdd .E γ u (abc.getD 0 z)
  let q ← getPtr
  let fin ← QB.scRunP3 (binParts tY) (wRP P / 8) c0
  let ry:=(List.range tY).map fun i => ec (q.e + 3 + 6 * i)
  let vs ← ldEs ((wVP P + 40) / 8) 3 4
  let rv ← ldEs ((wVP P + 40) / 8 + 12) 3 4
  let dw ← add (vs.getD 2 z) (vs.getD 3 z)
  let m1 ← mulAdd .E γ dw (vs.getD 1 z)
  let m2 ← mulAdd .E γ m1 (vs.getD 0 z)
  let ve ← virtG z o T pb ry
  let s ← sumG z (rv ++ [ve])
  let pr ← mulAdd .E m2 s z
  assertEq fin pr g
  pure (ry,vs,rv)
def divStep (z:Cell) (ρi:Cell) (ri:Option Cell) (W:List (Option Cell)):BM (List (Option Cell)):=do
  let nρ ← neg1 ρi
  let c ← match ri with
    | none => pure [(0,0,nρ),(1,0,ρi)]
    | some r => do
      let nr ← neg1 r
      let c00 ← mulAdd .E nρ nr z
      let c10 ← mulAdd .E ρi nr z
      let c01 ← mulAdd .E nρ r z
      let c11 ← mulAdd .E ρi r z
      pure [(0,0,c00),(1,0,c10),(0,1,c01),(1,1,c11)]
  let ins (r':Nat):List (Cell × Cell) :=
    (List.range 17).flatMap fun rem => match W.getD rem none with
      | none => []
      | some w => c.filterMap fun x =>
        let v:=2 * rem + x.1
        let qb:=if 17≤v then 1 else 0
        if qb=x.2.1∧v - 17 * qb=r' then some (w,x.2.2) else none
  seqAll ((List.range 17).map fun r' => match ins r' with
    | [] => pure none
    | l => do
      let s ← Lvm.QAcc.macChain l z
      pure (some s))
def divRun (z o:Cell) (ρ r:List Cell):Nat→List (Option Cell)→BM (List (Option Cell))
  | 0,W => pure W
  | n + 1,W => do
    let W' ← divStep z (ρ.getD n z) (if n < 14 then some (r.getD n z) else none) W
    divRun z o ρ r n W'
def tailG (z o:Cell) (ρ r:List Cell):BM Cell:=do
  let ts ← forN 19 fun i => do
    let a:=ρ.getD i z
    let b:=r.getD i z
    let na ← neg1 a
    let nb ← neg1 b
    let d0 ← mulAdd .E na nb z
    let d1 ← mulAdd .E a b z
    let t ← add d0 d1
    pure (d0,d1,t)
  let lo ← Lvm.QAcc.macChain [] o
  let prodG (l:List Cell):BM Cell:=l.foldlM (fun acc x => mulAdd .E acc x z) lo
  let pT ← prodG ((ts.take 14).map (·.2.2))
  let pM ← prodG (((ts.drop 14).take 4).map (·.2.2))
  let pZ ← prodG (((ts.drop 14).take 4).map (·.1))
  let df ← add pM pZ
  let h ← mulAdd .E pT (ts.getD 18 (z,z,z)).2.1 z
  mulAdd .E h df z
def relayKernG (z o:Cell) (T:TData) (ry r:List Cell):BM Cell:=do
  let sel ← regSelG z o ry ⟨T.sflat,19,0⟩
  let ρ:=ry.take 19
  let W ← divRun z o ρ r 19 ((List.range 17).map fun i => if i=0 then some o else none)
  let a ← Lvm.QAcc.eqDot (fun i => r.getD (14 + i) z) 2 5 z o (W.map fun w => w.getD z)
  let b ← tailG z o ρ r
  let s ← add a b
  mulAdd .E sel s z
def relayG (z o g:Cell) (T:TData) (P:Nat) (ry:List Cell) (vS:Cell):BM (List Cell × Cell):=do
  let q ← getPtr
  let fin ← QB.scRunP3 (binParts tR) (rRP P / 8) vS
  let rr:=(List.range tR).map fun i => ec (q.e + 3 + 6 * i)
  let vR ← Lvm.QAcc.ldE ((rVP P + 40) / 8)
  let k ← relayKernG z o T ry rr
  let pr ← mulAdd .E k vR z
  assertEq fin pr g
  pure (rr,vR)
def qaccT (L pb:Nat) (rx ry vs:List Cell):BM Unit:=do
  let g:=kc pb
  let zo ← Lvm.QAcc.consts pb
  let kb ← Lvm.QAcc.ldEsB ((List.range 2).map fun i => L + 5 + 9 * i)
  let y ← Lvm.QAcc.qyown kb 1 2 zo.1 zo.2 vs
  let h0:=L + 18
  let hb ← Lvm.QAcc.ldEsB ((List.range (tVars + 1)).map fun j => h0 + 5 + 3 * j)
  let ab ← Lvm.QAcc.ldEsB ((List.range (tVars + 1)).map Lvm.QAcc.accLane)
  Lvm.QAcc.assertEqE (ec hb) (ec (ab + tVars)) g
  let sh ← Lvm.QAcc.macChain ((List.range (tVars + 1)).map fun j => (zo.2,ec (hb + j))) zo.1
  Lvm.QAcc.assertEqE sh y g
  let t ← Lvm.QAcc.ldE (h0 + 3 * (tVars + 1) + 5)
  let hv ← Lvm.QAcc.horner ((List.range (tVars + 1)).map fun j => ec (hb + j)) t zo.1
  let bc:=(List.range 2).map (fun j => ec (kb + j)) ++ rx ++ ry
  let pts ← Lvm.QAcc.linePts ((List.range tVars).map fun i => (ec (ab + i),bc.getD i (ec 0))) t
  let pc ← Lvm.QAcc.ldEsB ((List.range (tVars + 1)).map fun j => pb + 615 + 3 * j)
  let _ ← Lvm.QAcc.assertEqs ((List.range tVars).map fun i => (pts.getD i default,ec (pc + i))) g
  Lvm.QAcc.assertEqE hv (ec (pc + tVars)) g
  let zz ← Lvm.QAcc.ldE (h0 + 3 * (tVars + 1) + 9 + 5)
  assert0 zz g
def powColGo (z:Cell):List Cell→FK→Cell→BM Cell
  | [],_,acc => pure acc
  | x :: xs,c,acc => do
    let u ← lin .E (c + 1) 1 z x
    let acc' ← mulAdd .E acc u z
    powColGo z xs (c * c) acc'
def powColG (z:Cell) (b s:Nat) (r:List Cell):BM Cell:=do
  let c ← const .E (Lvm.Loop.Build.gpow b) z
  powColGo z r (Lvm.Loop.Build.gpow s) c
section
variable {c:Ctx} {M:Mem}
theorem powColGo_spec {z:Cell} (hz:z.val M=0) : ∀ (xs:List Cell) (k:FK) (acc:Cell) (p:Ptr),
    SegsHold c M p (powColGo z xs k acc p).2 →
      (powColGo z xs k acc p).1.val M=acc.val M * powEval (xs.map (Cell.val M)) k
  | [],_,_,_,_ => by simp [powColGo,pure,powEval]
  | x :: xs,k,acc,p,h => by
    simp only [powColGo,bind_apply] at h ⊢
    rw [segsHold_append,segsHold_append] at h
    rw [powColGo_spec hz xs _ _ _ h.2.2,mulAdd_spec h.2.1,lin_spec h.1,hz,List.map_cons,powEval,
      Lvm.Loop.Build.ofK_add,Lvm.Loop.Build.ofK_one]
    rw [CharTwo.sub_eq_add]
    ring
theorem powColG_spec {z:Cell} (hz:z.val M=0) (b s:Nat) (r:List Cell) (p:Ptr)
    (h:SegsHold c M p (powColG z b s r p).2) :
    (powColG z b s r p).1.val M=FE.ofK (FK.x ^ b) * powEval (r.map (Cell.val M)) (FK.x ^ s):=by
  simp only [powColG,bind_apply] at h ⊢
  rw [segsHold_append] at h
  rw [powColGo_spec hz _ _ _ _ h.2,const,lin_spec h.1,hz,ofK_one]
  simp [Lvm.Loop.Build.gpow]
end
def busEndD (d P:Nat):Nat:=layersEnd (gkrSteps d) 0 (busP1 P + 48) + 24
def busGD (d:Nat) (z o g:Cell) (P:Nat):BM BusC:=do
  let al ← ldEs ((P + 40) / 8) 9 busBits
  let be ← Lvm.Har.ldE ((P + 40) / 8 + 9 * busBits)
  let sh ← Lvm.Har.ldE ((busP1 P + 40) / 8)
  let cnt ← Lvm.Har.ldE ((busP1 P + 40) / 8 + 3)
  QB.countNZ z o g cnt
  let r ← layersG z o g (gkrSteps d) (busP1 P + 48) [sh,sh,cnt] ⟨0,0,0,0,0⟩
  let ld ← Lvm.Har.ldE ((busEndD d P + 16) / 8)
  assert0 ld g
  pure ⟨al,be,cnt,r.2.cells,r.1⟩
def miniG (z o g:Cell) (T:TData) (P:Nat):BM (BusC × List (List Cell × List Cell)):=do
  let bus ← busGD T.mbD z o g P
  let tab ← tabG T.mbS T.mbR (busEndD T.mbD P) z o g bus
  let _ ← seqAll (T.mbFix.map fun f => do
    let e:=tab.getD f.1 default
    let v ← powColG z f.2.2.1 f.2.2.2 e.1
    assertEq (e.2.getD f.2.1 z) v g)
  pure (bus,tab)
structure TypedC where
  rx:List Cell
  ry:List Cell
  abc:List Cell
  vs:List Cell
  rv:List Cell
  rr:List Cell
  vR:Cell
  bus:BusC
  tab:List (List Cell × List Cell)
def regClaimG (z o:Cell) (com:Com) (nu:Nat) (rs:List TReg) (ry:List Cell) (v:Cell):BM CClaim:=do
  let parts ← seqAll (rs.map fun R => do
    let s ← regSelG z o ry R
    pure (s,(⟨R.log,R.off⟩:Placement),ry.take R.log))
  pure ⟨com,.sum nu parts,v⟩
def typedClaimsC (z o:Cell) (T:TData) (nuMain sOff:Nat) (t:TypedC):BM (List CClaim × List CClaim):=do
  let cS ← regClaimG z o .main nuMain T.sig t.ry (t.rv.getD 2 z)
  let cC ← regClaimG z o .main nuMain T.com t.ry (t.rv.getD 0 z)
  let cK ← regClaimG z o .main nuMain T.ks t.ry (t.rv.getD 3 z)
  let mb:=tabClaims T.mbS t.tab z
  pure (⟨.main,.point ⟨tR,sOff⟩ t.rr,t.vR⟩ :: cS :: mb.filter (·.com == .crec),
    cC :: cK :: mb.filter (·.com == .main))
def typedG (T:TData) (pb P:Nat) (z o:Cell):BM TypedC:=do
  let g:=kc pb
  let zr ← zeroG z g P
  let w ← wireG z o g T pb P zr.2
  let r ← relayG z o g T P w.1 (w.2.2.getD 1 z)
  qaccT (aP P / 8) pb zr.1 w.1 w.2.1
  let mb ← miniG z o g T (mbP P)
  pure ⟨zr.1,w.1,zr.2,w.2.1,w.2.2,r.1,r.2,mb.1,mb.2⟩
def typedPos (p:Params):Nat:=busPos p
end Lvm.QTyped
end
section
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Har Lvm.M3 Lvm.QLink
def capRegions (p:Params):List (Nat × Nat) :=
  ((opens p).map fun o => (eLane p o.ce + 1 + o.co / 8,o.L.height - o.L.path)).eraseDups
def laneRows (a n l:Nat):Nat × Nat:=((a + 16 - l) / 17,(a + n + 16 - l) / 17)
def laneBlocks (a n l t:Nat):List Nat :=
  let b0:=(laneRows a n l).1 / 2 ^ t
  (List.range (((n + 16) / 17 + 2 ^ t - 2) / 2 ^ t + 1)).map fun i => (b0 + i) * 2 ^ t
abbrev mbBlk:Nat:=4
def mbBlocks (p:Params):List (Nat × Nat) :=
  ((capRegions p).flatMap fun c => (List.range 17).flatMap fun l =>
    (laneBlocks c.1 (4 * 2 ^ c.2) l mbBlk).map fun q => (l,q)).eraseDups
def mbArrs (C:QCfg) (fin:Nat→Bool × Nat):List InArr :=
  (mbBlocks C.p).zipIdx.map fun x =>
    ⟨.K,mbBlk,(lay C).sb + 17 * x.1.2 + x.1.1,17,[(false,Lvm.sCol C.p x.1.1 + x.1.2)],fin x.2,none⟩
def mbFixOf (C:QCfg):List (Nat × Nat × Nat × Nat) :=
  (mbArrs C fun _ => (false,0)).zipIdx.map fun a => (a.2,a.1.val.length + 1,a.1.base,a.1.stride)
def qlinkProg (C:QCfg):Program:=toProgram (nK C) 0 (qlink C.p (lay C))
def readdRows (B:Block):List Nat :=
  (List.range B.tpl.length).filter fun t => match (B.tpl.getD t default).op with
    | .readd _ _ => true
    | _ => false
def capReadRows (Q:Program):List (Nat × Nat) :=
  (List.range Q.blocks.length).flatMap fun b =>
    if (readdRows (Q.blk b)).length=4 then (readdRows (Q.blk b)).map (b,·) else []
def resCell (Q:Program) (b t jf:Nat):Nat :=
  Q.start .K b + (Q.blk b).tw .K * jf + (Q.blk b).rank .K t
def adrCell (Q:Program) (b t jf:Nat):Nat :=
  (((Q.blk b).tpl.getD t default).args.getD 0 default).at (unflat (Q.blk b).dims jf)
def readKey:Key:=⟨sep .K,CPoly.var 0,[CPoly.var 1]⟩
def readTab (τ wa wv wc:Nat):Tab where
  τ:=τ
  cols:=[.com false wa,.com false wv,.com false wc]
  cons:=[]
  reads:=[(readKey,2)]
  seeds:=[]
  deg:=by
    refine ⟨fun C hC ↦ by simp at hC,fun r hr ↦ ?_,fun s hs ↦ by simp at hs⟩
    simp only [List.mem_singleton] at hr; subst hr
    have hv : ∀ i,CPoly.Deg2 (CPoly.var i):=fun i m hm ↦ by
      simp [CPoly.var] at hm; subst hm; simp
    exact ⟨hv _,fun P hP ↦ by simp [readKey] at hP; subst hP; exact hv _⟩
def capReads (C:QCfg) (wordK:Nat→Nat) (cnt:Nat→Nat):List Tab :=
  let Q:=qlinkProg C
  (capReadRows Q).zipIdx.map fun x =>
    readTab (Q.blk x.1.1).lsize (wordK (adrCell Q x.1.1 x.1.2 0)) (wordK (resCell Q x.1.1 x.1.2 0)) (cnt x.2)
def MbFit (C:QCfg) (wordK:Nat→Nat):Prop :=
  ∀ x∈capReadRows (qlinkProg C),∀ jf < 2 ^ ((qlinkProg C).blk x.1).lsize,
    wordK (adrCell (qlinkProg C) x.1 x.2 jf)=wordK (adrCell (qlinkProg C) x.1 x.2 0) + jf ∧
    wordK (resCell (qlinkProg C) x.1 x.2 jf)=wordK (resCell (qlinkProg C) x.1 x.2 0) + jf
def mbT (C:QCfg) (wordK:Nat→Nat) (fin:Nat→Bool × Nat) (cnt:Nat→Nat):List Tab :=
  (mbArrs C fin).map InArr.tab ++ capReads C wordK cnt
def capBlocksOk (C:QCfg):Bool :=
  let Q:=qlinkProg C
  (capReadRows Q).all fun x =>
    let B:=Q.blk x.1
    (capRegions C.p).any fun r =>
      B.tpl.length == 2 * r.2 + 16 &&
      (match (B.tpl.getD 2 default).op with
        | .lin _ k' => k' == Lvm.Loop.Build.gpow ((lay C).sb + r.1)
        | _ => false) &&
      (match (B.tpl.getD x.2 default).op with
        | .readd lo m => lo == (lay C).sb && m == (lay C).m
        | _ => false)
end Lvm.QTyped
end
section
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Har Lvm.M3 Lvm.QLink Lvm.QSig
def qarithB (C:QCfg) (T:TData) (o:P47Out):BM Unit:=do
  let g:=kc (pbB C)
  let p:=C.p
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let ksB:Placement:=⟨p.ksLog + slotLog,(layout0 p).ks⟩
  let t ← typedG T (pbB C) (typedPos p) z one
  let tc ← typedClaimsC z one T p.nuMain (layout0 p).s t
  let rgK ← ringGkr (p.ksLog - 4) (Lvm.Har.aLane p 6) z.n
  let clK ← ksLinkG p (Lvm.Har.aLane p 7) z.n one.n
  let cs:=tc.1 ++ tc.2 ++ (tapeClaimsC p z.n one.n o ++ kClaimsC ksB o.kko rgK) ++
    ksOutC p o.rk o.vk z.n one.n ++ clK
  openG (cfgMain p (posBase C) (pwBase C))
    (p.logN == 20 && p.nuMain == CMain.nu20) cs o.mb z one g
def qprogB (C:QCfg) (T:TData):BM Unit:=do
  qlink C.p (lay C)
  let _ ← qsig (sigIn C)
  phases47 C >>= qarithB C T
def QB (C:QCfg) (T:TData):Program:=toProgram (nK C) 0 (qprogB C T)
def tdataP (C:QCfg):TData where
  com:=[⟨0,20,0⟩]
  ks:=[⟨3 * 2 ^ 19 + 2 ^ 14,14,0⟩]
  sig:=[⟨3 * 2 ^ 19,10,17 * 2 ^ 14⟩]
  sflat:=2 ^ 20
  pub:=3 * 2 ^ 19 + 2 ^ 10
  one:=3 * 2 ^ 19 + 2 ^ 11
  qlt:=none
  mbS:=(mbT C (fun _ => 0) (fun _ => (false,0)) (fun _ => 0)).map Tab.shape
  mbR:=((mbT C (fun _ => 0) (fun _ => (false,0)) (fun _ => 0)).map (·.τ)).foldl max 0
  mbFix:=mbFixOf C
end Lvm.QTyped
end
section
-- New for lvm2 (roll 8 = B1, B1-IX-S): the typed V_S's start-up. The `BITS` classes (`bspecs`) and QLT's data
-- with their parameters computed once: `bspecsF = bspecs`, `qltPaddedF = qltPadded`, `qltCstF = qltCst`.
-- Adapts V-PERF's `posCellF`/`posOcF` (`LvmVFast`, not imported: it imports a submission) and `qltEntriesF`.
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.QAsm Lvm.QLink Lvm.BitsTab Lvm.Bits Lvm.VF Lvm.Replay Lvm.SigBits
def posCellS (H t pT nR bb sb fl pa2 px x:Nat):BOut × Nat × Nat→Nat
  | (_,0,n) =>
    let j:=8 * x + n / H
    if j < pT then bb + H * j + n % H else sb + 2 * (8 * nR - t) + H * (j - pT) + n % H
  | (_,kind,i) =>
    let j:=8 * x + i
    if j < t then fl + (if kind=1 then 0 else pa2) + (px + j) else sb + 2 * (j - t) + (kind - 1)
theorem posCellS_eq (C:QCfg) (k:Nat) (o:OpenInfo) (x:Nat) (u:BOut × Nat × Nat) :
    posCellS o.L.height o.L.t (padT o.L.t) (nRows o) (bitBase C.p (lay C) k)
      (spB C + spBefore C.p k) (flB C) (2 ^ C.pa) (posIdx C.p k 0) x u=posCell C k o x u:=by
  obtain ⟨b,kind,n⟩:=u
  cases kind with
  | zero => rfl
  | succ kind =>
    have hp:posIdx C.p k (8 * x + n)=posIdx C.p k 0 + (8 * x + n):=by unfold posIdx; omega
    simp only [posCellS,posCell]
    rw [hp]
def posOcS (l:Nat) (u:BOut) (LO:List (BOut × Nat × Nat)) (fl pa2:Nat) (b:Nat × Nat × Nat)
    (r:Nat × OpenInfo × Nat × Nat) (j:Nat):Nat :=
  match LO.find? (fun e => e.1 == u) with
  | some e => posCellS r.2.1.L.height r.2.1.L.t (padT r.2.1.L.t) (nRows r.2.1) b.1 b.2.1 fl pa2 b.2.2 r.2.2.1 e
  | none => r.2.2.2 + (j - QAsm.laneBits r.2.1.L.height l)
theorem posOcS_eq (C:QCfg) (l:Nat) (U:List BOut) (r:Nat × OpenInfo × Nat × Nat) (j:Nat) :
    posOcS l (U.getD j (.bit 0)) (laneOuts r.2.1.L.height l) (flB C) (2 ^ C.pa)
      (bitBase C.p (lay C) r.1,spB C + spBefore C.p r.1,posIdx C.p r.1 0) r j=posOc C l U r j:=by
  unfold posOcS posOc
  generalize (laneOuts r.2.1.L.height l).find? (fun e => e.1 == U.getD j (.bit 0))=d
  cases d with
  | none => rfl
  | some e => exact posCellS_eq C r.1 r.2.1 r.2.2.1 e
def opBase (C:QCfg) (k:Nat):Nat × Nat × Nat:=(bitBase C.p (lay C) k,spB C + spBefore C.p k,posIdx C.p k 0)
def opBaseT (C:QCfg):Array (Nat × Nat × Nat) :=
  let OP:=opens C.p
  let bb:=(lay C).bb
  let sp:=spB C
  (Array.range OP.length).map fun k =>
    (bb + ((OP.take k).map fun o => padT o.L.t * o.L.height).sum,sp + ((OP.take k).map spOf).sum,
      ((OP.take k).map fun o => o.L.t).sum + 0)
def tabOr {α:Type} (A:Array α) (f:Nat→α) (k:Nat):α:=if h:k < A.size then A[k] else f k
theorem tabOr_eq {α:Type} (n:Nat) (f:Nat→α) (A:Array α) (hA:A=(Array.range n).map f) :
    tabOr A f=f:=by
  funext k
  unfold tabOr
  split
  · subst hA; simp
  · rfl
theorem opBaseT_eq (C:QCfg):tabOr (opBaseT C) (opBase C)=opBase C :=
  tabOr_eq (opens C.p).length (opBase C) (opBaseT C) rfl
def rdOf (C:QCfg) (l:Nat) (R:List (Nat × OpenInfo × Nat × Nat)) (BT:Array (Nat × Nat × Nat)) (y:Nat) :
    (Nat × OpenInfo × Nat × Nat) × List (BOut × Nat × Nat) × (Nat × Nat × Nat) :=
  let r:=R.getD y default
  (r,laneOuts r.2.1.L.height l,tabOr BT (opBase C) r.1)
def ocT (l fl pa2:Nat) (UA:Array BOut)
    (RD:Array ((Nat × OpenInfo × Nat × Nat) × List (BOut × Nat × Nat) × (Nat × Nat × Nat)))
    (rd:Nat→(Nat × OpenInfo × Nat × Nat) × List (BOut × Nat × Nat) × (Nat × Nat × Nat)) (j y:Nat):Nat :=
  let d:=tabOr RD rd y
  posOcS l (UA.getD j (.bit 0)) d.2.1 fl pa2 d.2.2 d.1 j
theorem ocT_spec (C:QCfg) (l j y:Nat) :
    ocT l (flB C) (2 ^ C.pa) (lnOuts C.p l).toArray
      ((Array.range (posRows C l).length).map (rdOf C l (posRows C l) (opBaseT C)))
      (rdOf C l (posRows C l) (opBaseT C)) j y=posOc C l (lnOuts C.p l) ((posRows C l).getD y default) j:=by
  unfold ocT
  rw [tabOr_eq _ _ _ rfl]
  simp only [rdOf,opBaseT_eq,opBase,toArray_getD]
  exact posOcS_eq C l _ _ j
def wcT (C:QCfg) (l:Nat) (O0:Array Nat) (PA:Array Replay.PE) (RA:Array (Nat × OpenInfo × Nat × Nat))
    (y:Nat):Nat :=
  let r:=RA.getD y default
  ansLaneF O0 PA C.p (r.2.1.pe + r.2.2.1) + l
theorem wcT_spec (C:QCfg) (l y:Nat) :
    wcT C l (offs C.p) (plan C.p).toArray (posRows C l).toArray y =
      ansLane C.p (((posRows C l).getD y default).2.1.pe + ((posRows C l).getD y default).2.2.1) + l:=by
  simp only [wcT,toArray_getD,ansLaneF_eq']
def posSpecF (C:QCfg) (bpl:Nat→Nat→Bool × Nat) (l:Nat):BSpec :=
  let U:=lnOuts C.p l
  let R:=posRows C l
  let rd:=rdOf C l R (opBaseT C)
  let RD:=(Array.range R.length).map rd
  let fl:=flB C
  let pa2:=2 ^ C.pa
  let UA:=U.toArray
  let O0:=offs C.p
  let PA:=(plan C.p).toArray
  let RA:=R.toArray
  { τ:=clog2 R.length,n:=R.length,outs:=U,rd:=true,
    wc:=wcT C l O0 PA RA,
    oc:=ocT l fl pa2 UA RD rd,
    pl:=bpl l,sh:=lnSh C.p l,
    hsh:=fun j hj x hx => (ocT_spec C l j x).trans
      ((posOc_sh C l j hj x hx).trans (congrArg (· + j) (ocT_spec C l 0 x).symm)) }
theorem posSpecF_eq (C:QCfg) (bpl:Nat→Nat→Bool × Nat) (l:Nat):posSpecF C bpl l=posSpec C bpl l:=by
  unfold posSpecF posSpec
  simp only [BSpec.mk.injEq,true_and,and_true]
  exact ⟨funext fun y => wcT_spec C l y,funext fun j => funext fun y => ocT_spec C l j y⟩
def posSpecsF (C:QCfg) (bpl:Nat→Nat→Bool × Nat):List BSpec:=(List.range (nPosCls C)).map (posSpecF C bpl)
theorem posSpecsF_eq (C:QCfg) (bpl:Nat→Nat→Bool × Nat):posSpecsF C bpl=posSpecs C bpl:=by
  unfold posSpecsF posSpecs
  rw [show posSpecF C bpl=posSpec C bpl from funext (posSpecF_eq C bpl)]
def sSpecF (C:QCfg) (pl:Nat→Bool × Nat):BSpec :=
  let hd:=(sigIn C).hd
  let bs:=bsB C
  ⟨2,4,(List.range 64).map BOut.bit,true,fun x => hd + 9 + x,fun j x => bs + 64 * x + j,pl,
    64,by intros; omega⟩
theorem sSpecF_eq (C:QCfg) (pl:Nat→Bool × Nat):sSpecF C pl=sSpec C pl:=rfl
def powSpecF (C:QCfg) (pl:Nat→Bool × Nat):BSpec :=
  let OP:=opens C.p
  let OA:=OP.toArray
  let O0:=offs C.p
  let PA:=(plan C.p).toArray
  let pw:=pwB C
  ⟨clog2 OP.length,OP.length,[BOut.fld 0 (64 - C.p.grind) 0],true,
    fun x => ansLaneF O0 PA C.p ((OA.getD x default).pe - 1) + 2,fun _ x => pw + x,pl,0,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem powSpecF_eq (C:QCfg) (pl:Nat→Bool × Nat):powSpecF C pl=powSpec C pl:=by
  unfold powSpecF powSpec
  simp only [BSpec.mk.injEq,true_and,and_true]
  funext x
  rw [toArray_getD,ansLaneF_eq']
def bspecsF (C:QCfg) (D:QData):List BSpec :=
  sigSpecs (sigIn C) (sigOut C) (bplOf D) ++ posSpecsF C (fun c => bplOf D (6 + c)) ++
    ([sSpecF C (bplOf D (6 + nPosCls C)),powSpecF C (bplOf D (7 + nPosCls C))] ++
      (if C.p.leafOut then Lvm.QSig.sigSpecsC (sigInLC C) (sigInLC C).ys (sigOutSC C).2.pa
        (fun k => bplOf D (8 + nPosCls C + k)) else []))
theorem bspecsF_eq (C:QCfg) (D:QData):bspecsF C D=bspecs C D:=by
  unfold bspecsF bspecs
  rw [posSpecsF_eq,sSpecF_eq,powSpecF_eq]
def qltPaddedF (p:Params) (lay:Layout):List (Nat × Nat × Nat) :=
  let E:=qltEntriesF p lay
  E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb,lay.sb + 1,lane0C)
theorem qltPaddedF_eq (p:Params) (lay:Layout):qltPaddedF p lay=qltPadded p lay:=by
  unfold qltPaddedF qltPadded
  rw [qltEntriesF_eq]
end Lvm.QTyped
end
set_option autoImplicit false
namespace Lvm.Typed
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm
def inRegs (C:QCfg):List (ℕ × ℕ × YSrc) :=
  [(0,nStream C,.sflat),(sgB C,sgB C + 2 ^ sgLog C,.sigma),(xsB C,ysB C,.ks),(ysB C,mdB C,.ks)] ++
    (List.range 4).map (fun l ↦ (mdB C + l,mdB C + l + 1,YSrc.ks)) ++
    [(pbB C,pbB C + 2 ^ 10,.pub),(obB C,nK C,.com)]
def inLanesQ:List ℕ:=[1,1,17,4,1,1,1,1,1,1]
def qltCst (C:QCfg):List (ℕ × List FK) :=
  let vs:=Lvm.QLink.qltData C.p (lay C)
  [(qtB C,vs ++ List.replicate (2 ^ C.aQT - vs.length) 0)]
def qltCstF (C:QCfg):List (ℕ × List FK) :=
  let vs:=Lvm.VF.qltDataF C.p (lay C)
  [(qtB C,vs ++ List.replicate (2 ^ C.aQT - vs.length) 0)]
theorem qltCstF_eq (C:QCfg):qltCstF C=qltCst C:=by
  unfold qltCstF qltCst
  rw [Lvm.VF.qltDataF_eq]
def gpowL (k:FK):Option ℕ:=[1,2,3,4].find? fun l ↦ Build.gpow l + (1:FK) == k
def qltAliasE (C:QCfg) (Q:Program) (pad:List (ℕ × ℕ × ℕ)):Array (Array (Option (List ℕ))) :=
  let qt:=qtB C
  let ents:=pad.toArray
  let qb:=Q.blocks.toArray
  let stK:=K.psumA (qb.map fun B ↦ B.tw .K * B.size) Q.nInK
  (Array.range qb.size).map fun b ↦
    let B:=qb.getD b default
    let tp:=B.tpl.toArray
    let rk:=K.psumA (tp.map (Row.w .K)) 0
    tp.map fun r ↦
      match r.op with
      | .readd .. =>
        let a:=r.args.getD 0 default
        let srcL:Option (ℕ × ℕ) :=
          if a.base == qt then some (0,0) else if a.base == qt + 1 then some (1,0) else
          let st:=stK.getD b 0
          if a.base≥st && a.base < st + B.tw .K then
            match (List.range tp.size).find? fun t' ↦ rk.getD t' 0 == a.base - st && (tp.getD t' default).w .K == 1 with
            | some t' =>
              let r':=tp.getD t' default
              match r'.op with
              | .lin k _ =>
                let a':=r'.args.getD 0 default
                match gpowL k with
                | some l => if a'.base == qt then some (0,l) else if a'.base == qt + 1 then some (1,l) else none
                | none => none
              | _ => none
            | none => none
          else none
        srcL.map fun (src,l) ↦ (List.range B.size).map fun jf ↦
          let e:=ents.getD jf (0,0,0)
          (if src == 0 then e.1 else e.2.1) + l
      | _ => none
def qltAlias (C:QCfg) (Q:Program):Array (Array (Option (List ℕ))):=qltAliasE C Q (Lvm.QLink.qltPadded C.p (lay C))
def qltAliasF (C:QCfg) (Q:Program):Array (Array (Option (List ℕ))) :=
  qltAliasE C Q (QTyped.qltPaddedF C.p (lay C))
theorem qltAliasF_eq (C:QCfg) (Q:Program):qltAliasF C Q=qltAlias C Q:=by
  unfold qltAliasF qltAlias
  rw [QTyped.qltPaddedF_eq]
def moveAux (d:ℕ) (A:ABlk):ABlk :=
  let mv:AOp→AOp:=fun
    | .word b s => .word (b + d) s
    | a => a
  ⟨A.l,A.rows.map fun r ↦ ⟨r.ops.map fun e ↦ (e.1,mv e.2.1,e.2.2)⟩⟩
def specQRef (C:QCfg) (Q:Program):LSpec :=
  let al:=qltAlias C Q
  let blks0:Array (List ABlk):=((bspecs C QTyped.noData).map fun S ↦ S.ablks 0).toArray
  ⟨inRegs C,fun b t ↦ (al.getD b #[]).getD t none,QTyped.bitsWords C,
    fun bw ↦ (List.range blks0.size).flatMap (fun k ↦ (blks0.getD k []).map (moveAux (bw k))),qltCst C,
    inLanesQ⟩
def specQ (C:QCfg) (Q:Program):LSpec :=
  let al:=qltAliasF C Q
  let bs:=QTyped.bspecsF C QTyped.noData
  let blks0:Array (List ABlk):=(bs.map fun S ↦ S.ablks 0).toArray
  ⟨inRegs C,fun b t ↦ (al.getD b #[]).getD t none,bs.map fun S ↦ 64 * S.n,
    fun bw ↦ (List.range blks0.size).flatMap (fun k ↦ (blks0.getD k []).map (moveAux (bw k))),qltCstF C,
    inLanesQ⟩
theorem specQ_eq (C:QCfg) (Q:Program):specQ C Q=specQRef C Q:=by
  unfold specQ specQRef
  rw [qltAliasF_eq,QTyped.bspecsF_eq,qltCstF_eq]
  rfl
end Lvm.Typed
end

-- LvmQTypedData.lean
section
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.QAsm Lvm.Typed
open Lvm.M3 (Tab pushLeavesR sumcheckTabs)
structure TFrz where
  com:List TReg
  ks:List TReg
  sig:List TReg
  sflat:Nat
  pub:Nat
  one:Nat
  mbW:List (Nat × Nat)
  mbFin:List Nat
  mbCnt:List Nat
  deriving Repr,Inhabited,DecidableEq
def TFrz.wordK (F:TFrz) (n:Nat):Nat:=((F.mbW.find? (·.1 == n)).map (·.2)).getD 0
def mbTOf (C:QCfg) (F:TFrz):List Tab :=
  mbT C F.wordK (fun k => (false,F.mbFin.getD k 0)) (fun k => F.mbCnt.getD k 0)
def tdataOf (C:QCfg) (F:TFrz):TData :=
  let ts:=mbTOf C F
  ⟨F.com,F.ks,F.sig,F.sflat,F.pub,F.one,none,ts.map Tab.shape,(ts.map (·.τ)).foldl max 0,mbFixOf C,
    log2Ceil (pushLeavesR ts)⟩
def TFrz.dst (F:TFrz) (b:Nat):Nat :=
  (((F.com ++ F.ks ++ F.sig).find? (·.base == b)).map (·.off)).getD 0
def nregsOf (lay:Typed.Lay) (F:TFrz):List TypedV.NReg:=lay.yregs.map fun y => ⟨y.base,y.log,y.src,F.dst y.base⟩
def layOkN (N:TypedV.TNat) (lay:Typed.Lay):Bool :=
  lay.yregs == N.regs.map fun r ↦ (⟨r.base,r.log,r.src⟩:YReg)
def tnatOf (C:QCfg) (lay:Typed.Lay) (F:TFrz) (c:PhiCache):TypedV.TNat:=⟨nregsOf lay F,PhiQC c,mbTOf C F⟩
def ksYCol (p:Params) (l:Nat):Nat :=
  if p.stage=3 then (layout0 p).ks + 2 ^ p.ksLog * l else (layout0 p).ks + 2 ^ p.ksLog * (50 + l)
def ksDst (C:QCfg) (lo:Nat):Nat :=
  let p:=C.p
  if lo < ysB C then Lvm.xCol p ((lo - xsB C) / 2 ^ 9) + (lo - xsB C) % 2 ^ 9
  else if lo < mdB C then ksYCol p ((lo - ysB C) / 2 ^ ysLog C) + ysRow0 C + (lo - ysB C) % 2 ^ ysLog C
  else ksYCol p (lo - mdB C) + (spongeBlocks p - 1)
def ksDstL (C:QCfg) (lo l:Nat):Nat :=
  let p:=C.p
  if lo < ysB C then Lvm.xCol p l else ksYCol p l + ysRow0 C
def mbPlace (items:List Nat) (lo:Nat):List Nat:=Id.run do
  let sorted:=items.zipIdx.mergeSort fun a b => decide (b.1≤a.1)
  let top:=(sorted.head?.map (·.1)).getD 0
  let mut off:=(lo + 2 ^ top - 1) / 2 ^ top * 2 ^ top
  let mut out:=Array.replicate items.length 0
  for (τ,i) in sorted do
    out:=out.set! i off
    off:=off + 2 ^ τ
  return out.toList
def readRowsOf (C:QCfg):List ((Nat × Nat) × Nat) :=
  let Q:=qlinkProg C
  (capReadRows Q).map fun x => (x,(Q.blk x.1).lsize)
def frzOf (C:QCfg) (lay:Typed.Lay):TFrz :=
  let p:=C.p
  let L:=layout0 p
  let ins:=(inRegs C).zip lay.inp
  let reg (e:(ℕ × ℕ × YSrc) × DReg) (dst:Nat):TReg:=⟨e.2.bases.headD 0,Typed.clog2 (e.1.2.1 - e.1.1),dst⟩
  let comLog:=(lay.yregs.headD default).log
  let Q:=qlinkProg C
  let rr:=readRowsOf C
  let nSeed:=(mbBlocks p).length
  let offs:=mbPlace (rr.map (·.2) ++ List.replicate nSeed mbBlk) L.freeLo
  { com:=[⟨0,comLog,L.t⟩]
    ks:=(ins.filter (·.1.2.2 == .ks)).flatMap fun e =>
      if e.2.lanes≤1 then [reg e (ksDst C e.1.1)]
      else (List.range e.2.lanes).map fun l =>
        ⟨e.2.laneBases.getD l 0,Typed.clog2 (e.2.n / e.2.lanes),ksDstL C e.1.1 l⟩
    sig:=(ins.filter (·.1.2.2 == .sigma)).map fun e => reg e (Lvm.sCol p recStreamCols)
    sflat:=((ins.find? (·.1.2.2 == .sflat)).map (·.2.bases.headD 0)).getD 0
    pub:=((ins.find? (·.1.2.2 == .pub)).map (·.2.bases.headD 0)).getD 0
    one:=lay.one
    mbW:=rr.flatMap fun x =>
      [(adrCell Q x.1.1 x.1.2 0,L.t + lay.wordK (adrCell Q x.1.1 x.1.2 0)),
       (resCell Q x.1.1 x.1.2 0,L.t + lay.wordK (resCell Q x.1.1 x.1.2 0))]
    mbFin:=offs.drop rr.length
    mbCnt:=offs.take rr.length }
def mbTop (C:QCfg) (F:TFrz):Nat :=
  let rr:=readRowsOf C
  ((rr.zip F.mbCnt).map (fun (x:((Nat × Nat) × Nat) × Nat) => x.2 + 2 ^ x.1.2) ++
    F.mbFin.map (· + 2 ^ mbBlk)).foldl max (layout0 C.p).freeLo
end Lvm.QTyped
end

-- LvmQTypedGuard.lean
section
section
set_option autoImplicit false
namespace Lvm.Fin
open Lvm Lvm.Loop Lvm.Loop.Build
/-! ## The program check in one pass per block (adapted from WP-16a-QFX's uncommitted
`LvmQAsmFactsFast`): `blockOkAt` recomputes a row's rank (a prefix of the template) per row, quadratic
in the template (6.3 s natively at `P20`); `rowsOkF` advances a pointer, with the block's widths
computed once. -/
def rowsOkF (dims:List Nat) (tw:Ty→Nat):Ptr→List Row→Bool
  | _,[] => true
  | c,r :: rs => rowOkC c.at dims tw r && rowsOkF dims tw (c.adv [.row r]) rs
def twKE (k e:Nat):Ty→Nat
  | .K => k
  | .E => e
def rowsOkKE (dims:List Nat) (k e:Nat):Ptr→List Row→Bool
  | _,[] => true
  | c,r :: rs => rowOkC c.at dims (twKE k e) r && rowsOkKE dims k e (c.adv [.row r]) rs
theorem rowsOkKE_eq (dims:List Nat) (k e:Nat) : ∀ (c:Ptr) (rs:List Row),
    rowsOkKE dims k e c rs=rowsOkF dims (twKE k e) c rs
  | _,[] => rfl
  | c,r :: rs => by rw [rowsOkKE,rowsOkF,rowsOkKE_eq dims k e _ rs]
theorem twKE_tw (B:Block):twKE (B.tw .K) (B.tw .E)=B.tw:=by
  funext τ; cases τ <;> rfl
def blockOkF (p:Ptr) (B:Block):Bool:=rowsOkKE B.dims (B.tw .K) (B.tw .E) p B.tpl
def segsOkF:Ptr→List Seg→Bool
  | _,[] => true
  | p,.row r :: δ => rowOkC p.at [] (fun _ => 0) r && segsOkF (p.adv [.row r]) δ
  | p,.blk B :: δ => blockOkF p B && segsOkF (p.adv [.blk B]) δ
theorem adv_row_at (c:Ptr) (r:Row) (τ:Ty):(c.adv [.row r]).at τ=c.at τ + r.w τ:=by
  cases τ <;> simp [Ptr.adv,Ptr.at,segsW,Seg.w]
theorem rowsOkF_eq (dims:List Nat) (tw:Ty→Nat) : ∀ (c:Ptr) (rs:List Row),
    rowsOkF dims tw c rs=(List.range rs.length).all fun t =>
      rowOkC (fun τ => c.at τ + ((rs.take t).map (Row.w τ)).sum) dims tw (rs.getD t default)
  | c,[] => by simp [rowsOkF]
  | c,r :: rs => by
    rw [rowsOkF,rowsOkF_eq dims tw _ rs,List.length_cons,List.range_succ_eq_map,List.all_cons,
      List.all_map]
    have h0:(fun τ => c.at τ + (((r :: rs).take 0).map (Row.w τ)).sum)=c.at:=by
      funext τ; simp
    have h1 : ∀ t,(fun τ => c.at τ + (((r :: rs).take (t + 1)).map (Row.w τ)).sum) =
        fun τ => (c.adv [.row r]).at τ + ((rs.take t).map (Row.w τ)).sum:=fun t => by
      funext τ; rw [adv_row_at]; simp [Nat.add_assoc]
    simp only [h0,List.getD_cons_zero,Function.comp_def,h1,List.getD_cons_succ]
theorem blockOkF_eq (p:Ptr) (B:Block):blockOkF p B=blockOkAt p B:=by
  rw [blockOkF,rowsOkKE_eq,twKE_tw,rowsOkF_eq]; rfl
theorem segsOkF_eq : ∀ (p:Ptr) (δ:List Seg),segsOkF p δ=segsOk p δ
  | _,[] => rfl
  | p,.row r :: δ => by rw [segsOkF,segsOk,segsOkF_eq _ δ]
  | p,.blk B :: δ => by rw [segsOkF,segsOk,segsOkF_eq _ δ,blockOkF_eq]
end Lvm.Fin
end
section
set_option autoImplicit false
namespace Lvm.Typed.K
open Lvm.Loop
def tab3 {α:Type} (n:ℕ) (m:ℕ→ℕ) (k:ℕ→ℕ→ℕ) (f:ℕ→ℕ→ℕ→α):Array (Array (Array α)) :=
  (Array.range n).map fun i ↦ (Array.range (m i)).map fun j ↦ (Array.range (k i j)).map fun l ↦ f i j l
def look3 {α:Type} (A:Array (Array (Array α))) (i j l:ℕ) (d:Unit→α):α :=
  match (A[i]?.bind (·[j]?)).bind (·[l]?) with
  | some x => x
  | none => d ()
structure EntTab where
  rows:Array (Array (Array (Array Ent)))
  aux:Array (Array (Array (Array Ent)))
def EntTab.of (G:FLF):EntTab :=
  ⟨tab3 G.F.qb.size (fun b ↦ (G.F.tpls.getD b #[]).size) (fun b t ↦ 2 ^ G.F.srcL (.row b t))
      (fun b t jf ↦ (G.srcEnts (.row b t) jf).toArray),
    tab3 G.F.lay.aux.length (fun k ↦ (G.F.lay.aux.getD k default).rows.length) (fun k r ↦ 2 ^ G.F.srcL (.aux k r))
      (fun k r j ↦ (G.srcEnts (.aux k r) j).toArray)⟩
def EntTab.get (E:EntTab) (G:FLF):TSrc→ℕ→Array Ent
  | .row b t,jf => look3 E.rows b t jf fun _ ↦ (G.srcEnts (.row b t) jf).toArray
  | .aux k r,j => look3 E.aux k r j fun _ ↦ (G.srcEnts (.aux k r) j).toArray
def termsChecked (G:FLF):Array CTerm × Bool :=
  let ea:=(EntTab.of G).get G
  let ts:=deriveTermsG ea G.F
  (ts,checkTermsGA ea CTerm.atF ts)
end Lvm.Typed.K
end
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Typed
open Lvm.M3 (Tab pushLeavesR)
section
open Lvm.Har Lvm.Loop.QRing Lvm.Q1
def wireGadgetF (P qw:Nat) (cv:Nat→Cell) (mb sb:List Cell) (b:Cell) (zE:Nat):BM Lvm.Q1.WireOut :=
  let w:=P + 5
  let D:=Nat.log2 (2 * w - 1)
  let G:=Lvm.Q1.preW P (fun j => gkS (cv j)) (mb.map gkS) (sb.map gkS) (gkS b) 0
  VF.loopF [] (tplOf G.2) >>= fun pre =>
  scGadget D 2 qw .plain (G.1.target.gkCell pre) >>= fun sc =>
  let σ:=(List.range w).map fun i => sc.cell 2 i
  let H:=Lvm.Q1.postW P (qw + 15 * w) (fun j => gkS (cv j)) (mb.map gkS) (σ.map gkS)
    (G.1.lt.map (Src.gkOut pre)) (G.1.z.gkOut pre) (G.1.one.gkOut pre) (gkS (sc.cell 5 (w - 1))) (gkS b) 0
  VF.loopF [] (tplOf H.2) >>= fun post =>
  scGadget 1 2 (qw + 15 * w + 3) .plain (H.1.gkCell post) >>= fun sl =>
  let τ:=(List.range 2).map fun i => sl.cell 2 i
  VF.loopF [] (tplOf (Lvm.Q1.slotW (qw + 15 * w + 33) (G.1.om.map (Src.gkOut pre)) (τ.map gkS) (G.1.z.gkOut pre)
    (G.1.one.gkOut pre) (gkS (sl.cell 5 1)) (gkS b) 0).2) >>= fun _ =>
  ringG (qw + 15 * w + 225) (qw + 15 * w + 33) zE >>= fun rg =>
  pure ⟨σ,H.1.gkCell post,τ,rg⟩
def phases47S (C:QCfg):BM Lvm.Har.P47Out:=do
  let g:=kc (pbB C)
  let p:=C.p
  let r ← Lvm.Har.loadEs (QAsm.clog2 p.logN) (Lvm.Har.aLane p 0) 9
  let v ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 1) 3
  let tp ← VF.tapeGadgetF (p.logN - 5) (Lvm.Har.aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← Lvm.Har.borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← wireGadgetF (p.logN - 5) (Lvm.Har.aLane p 3) tp.cv mb (Lvm.Har.sbCells C) g z.n
  let rk ← Lvm.Har.loadEs (QAsm.clog2 p.ksLog) (Lvm.Har.aLane p 4) 9
  let vk ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 5) 3
  let kko ← VF.gkrGadgetF (p.ksLog - 4) (Lvm.Har.aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (QAsm.clog2 p.ksLog) (Lvm.Har.aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0),(List.range 25).map (v.cell 0),tp,mb,wo,
    (List.range p.ksLog).map (rk.cell 0),(List.range 25).map (vk.cell 0),kko⟩
end
def qprogBF (C:QCfg) (T:TData):BM Unit:=do
  Lvm.QLink.qlink C.p (lay C)
  let _ ← Lvm.QSig.qsig (sigIn C)
  phases47S C >>= qarithB C T
def mbFitBW (C:QCfg) (wk:Nat→Nat):Bool :=
  let Q:=qlinkProg C
  (capReadRows Q).all fun x =>
    (List.range (2 ^ (Q.blk x.1).lsize)).all fun jf =>
      wk (adrCell Q x.1 x.2 jf) == wk (adrCell Q x.1 x.2 0) + jf &&
        wk (resCell Q x.1 x.2 jf) == wk (resCell Q x.1 x.2 0) + jf
def mbFitB (C:QCfg) (lay:Typed.Lay):Bool:=mbFitBW C fun n => (layout0 C.p).t + lay.wordK n
def mbFitBF (C:QCfg) (Q:Program) (lay:Typed.Lay):Bool :=
  let t:=(layout0 C.p).t
  let F:=K.FL.ofLay Q lay
  mbFitBW C fun n => t + F.wordK n
theorem mbFitBF_eq (C:QCfg) (Q:Program) (lay:Typed.Lay) (hlay:lay.Ok Q):mbFitBF C Q lay=mbFitB C lay:=by
  unfold mbFitBF mbFitB
  simp only [K.fl_wordK Q lay hlay]
theorem mbFit_of (C:QCfg) (lay:Typed.Lay) (h:mbFitB C lay=true) :
    MbFit C fun n => (layout0 C.p).t + lay.wordK n:=by
  intro x hx jf hjf
  simp only [mbFitB,mbFitBW,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  exact h x hx jf hjf
structure StaticFactsT (C:QCfg) (T:TData) (F:TFrz) (Q:Program) (lay:Typed.Lay) (c:PhiCache)
    (N:TypedV.TNat):Prop where
  wf:Q.wf=true
  hlay:lay.Ok Q
  cache:c.okB Q lay=true
  regs:N.okB C.p.nuMain C.p.nuRec=true
  hlayOk:layOkN N lay=true
  mini:TypedV.fitsMiniB C.p N.mbT=true
  mbFit:MbFit C fun n => (layout0 C.p).t + lay.wordK n
  mbW : ∀ e∈F.mbW,e.2=(layout0 C.p).t + lay.wordK e.1
  cst:lay.cst=qltCst C
  inj:GInj (max (Q.cells .K) (Q.cells .E))
  noE2:Typed.NoE2 Q
def cacheOfTerms (ts:Array CTerm):PhiCache:=⟨ts.toList,K.compileTF ts⟩
end Lvm.QTyped
end

-- LvmWiringXF.lean
section
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop LeanVM.Parameters
namespace K.FL
variable (F:FL)
def rowEntsX (b t jf:ℕ):List Ent :=
  let Bq:=F.qb.getD b default
  let row:=(F.tpls.getD b #[]).getD t default
  let j:=unflat Bq.dims jf
  let x:=match (F.crA.getD b #[]).getD t none with
    | some r => F.slotR b r jf
    | none => 0
  let arg (k:ℕ) (w:FE):List (ℕ × FE) :=
    let a:=row.args.getD k default
    F.cellEnts a.ty (a.at j) w
  let ck:=F.stK.getD b 0 + Bq.tw .K * jf + (F.rkK.getD b #[]).getD t 0
  let ce:=F.stE.getD b 0 + Bq.tw .E * jf + (F.rkE.getD b #[]).getD t 0
  let res:List (ℕ × FE):=F.cellEnts row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1:List (ℕ × FE):=F.cellEnts .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => F.rowEnts b t jf
end K.FL
namespace K.FLF
variable (G:FLF)
def rowEntsX (b t jf:ℕ):List Ent :=
  let F:=G.F
  let Bq:=F.qb.getD b default
  let row:=(F.tpls.getD b #[]).getD t default
  let j:=unflat Bq.dims jf
  let x:=match (F.crA.getD b #[]).getD t none with
    | some r => F.slotR b r jf
    | none => 0
  let arg (k:ℕ) (w:FE):List (ℕ × FE) :=
    let a:=row.args.getD k default
    F.cellEntsF a.ty (a.at j) w
  let ck:=F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce:=F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res:List (ℕ × FE):=F.cellEntsF row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1:List (ℕ × FE):=F.cellEntsF .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => G.rowEnts b t jf
end K.FLF
def srcEntsXF (G:K.FLF) (s:Bool):TSrc→ℕ→List Ent
  | .row b t,jf => ((G.rowEntsX b t jf).filter fun e ↦ (e.o / 4 == 1) == s).map fun e ↦ { e with o:=e.o % 4 }
  | .aux k r,j => if s then [] else G.auxEnts k r j
def deriveTermsXF (Q:Program) (lay:Lay) (s:Bool):Array CTerm :=
  let E:=srcEntsXF (K.FLF.ofLay Q lay) s
  let ents:TSrc→ℕ→Array Ent:=fun src jf ↦ (E src jf).toArray
  ((rowsOf Q lay).map fun src ↦ K.rowTermsG ents src (srcL Q lay src) (E src 0).length
    (match src with
      | .row b _ => K.fields (Q.blk b).dims
      | .aux k _ => [(0,(lay.aux.getD k default).l)])).foldl (· ++ ·) #[]
def cacheWXF (Q:Program) (lay:Lay):PhiCacheX :=
  let t0:=deriveTermsXF Q lay false
  let t1:=deriveTermsXF Q lay true
  ⟨⟨t0.toList,K.compileTF t0⟩,⟨t1.toList,K.compileTF t1⟩⟩
def PhiCache.okBXF (Q:Program) (lay:Lay) (s:Bool) (c:PhiCache):Bool :=
  let E:=srcEntsXF (K.FLF.ofLay Q lay) s
  c.terms.map (fun t ↦ (t.src,t.idx)) ==
      (rowsOf Q lay).flatMap (fun src ↦ (List.range (E src 0).length).map (src,·)) &&
    c.terms.all (fun t ↦ t.l == srcL Q lay t.src && K.termWFB t) &&
    K.checkTermsGA (fun src jf ↦ (E src jf).toArray) CTerm.atF c.terms.toArray
def PhiCacheX.okBF (Q:Program) (lay:Lay) (c:PhiCacheX):Bool :=
  c.c0.okBXF Q lay false && c.c1.okBXF Q lay true
theorem flf_rowEntsX (Q:Program) (lay:Lay) (b t jf:ℕ) :
    (K.FLF.ofLay Q lay).rowEntsX b t jf=(K.FL.ofLay Q lay).rowEntsX b t jf:=by
  have hK:(K.FLF.ofLay Q lay).twK.getD b 0=((K.FL.ofLay Q lay).qb.getD b default).tw .K :=
    K.sw_getD_map _ _ (K.sw_tw_default .K) b
  have hE:(K.FLF.ofLay Q lay).twE.getD b 0=((K.FL.ofLay Q lay).qb.getD b default).tw .E :=
    K.sw_getD_map _ _ (K.sw_tw_default .E) b
  unfold K.FLF.rowEntsX K.FL.rowEntsX
  rw [hK,hE,K.flf_rowEnts]
  simp only [K.cellEntsF_eq]
  rfl
theorem fl_rowEntsX (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (b t jf:ℕ) :
    (K.FL.ofLay Q lay).rowEntsX b t jf=instEntsX Q lay (Q.inst b jf t):=by
  unfold K.FL.rowEntsX K.FL.rowEnts instEntsX instEnts Lay.slot
  simp only [K.fl_qb_getD,K.fl_tpls_getD,K.fl_crA_getD,K.fl_cellEnts_app Q lay hlay,K.fl_lay,K.fl_Q,
    Program.inst,Lay.argEnts,Lay.resEnts]
  have hsl : ∀ r,(lay.blocks.getD b default).cr.getD t none=some r →
      (K.FL.ofLay Q lay).slotR b r jf=lay.slotR b r jf:=by
    intro r hr
    refine K.fl_slotR Q lay b r jf ?_
    by_contra hb
    rw [K.fl_getD_ge lay.blocks b default (by omega)] at hr
    cases hr
  have hbd:((Q.blk b).tpl.getD t default).op ≠ .assert0→b < Q.blocks.length∧t < (Q.blk b).tpl.length:=by
    intro h
    by_contra hc
    apply h
    by_cases ht:t < (Q.blk b).tpl.length
    · have hb : ¬ b < Q.blocks.length:=fun hb ↦ hc ⟨hb,ht⟩
      have:Q.blk b=default:=K.fl_getD_ge Q.blocks b default (by omega)
      rw [this] at ht; cases ht
    · rw [K.fl_getD_ge _ t default (by omega)]; rfl
  have hck:((Q.blk b).tpl.getD t default).op ≠ .assert0 →
      (K.FL.ofLay Q lay).stK.getD b 0 + (Q.blk b).tw Ty.K * jf + ((K.FL.ofLay Q lay).rkK.getD b #[]).getD t 0 =
        Q.start .K b + (Q.blk b).tw .K * jf + (Q.blk b).rank .K t:=by
    intro h
    obtain ⟨hb,ht⟩:=hbd h
    rw [K.fl_stK Q lay b hb.le,K.fl_rkK Q lay b t hb ht.le]
  have hce:((Q.blk b).tpl.getD t default).op ≠ .assert0 →
      (K.FL.ofLay Q lay).stE.getD b 0 + (Q.blk b).tw Ty.E * jf + ((K.FL.ofLay Q lay).rkE.getD b #[]).getD t 0 =
        Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t:=by
    intro h
    obtain ⟨hb,ht⟩:=hbd h
    rw [K.fl_stE Q lay b hb.le,K.fl_rkE Q lay b t hb ht.le]
  clear hbd
  generalize hc:(lay.blocks.getD b default).cr.getD t none=c at hsl
  generalize (Q.blk b).tpl.getD t default=row at hck hce
  obtain ⟨op,ty,args⟩:=row
  rcases c with _ | r <;>
  rcases op with _ | _ | _ | _ | _ | _ | ⟨_ | _,_ | _⟩ <;> cases ty <;>
    simp only [Inst.clock,ne_eq,reduceCtorEq,not_false_eq_true,hck,hce,hsl]
theorem srcEntsXF_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (s:Bool) :
    srcEntsXF (K.FLF.ofLay Q lay) s=srcEntsX Q lay s:=by
  funext src jf
  cases src with
  | row b t =>
    simp only [srcEntsXF,srcEntsX]
    rw [flf_rowEntsX,fl_rowEntsX Q lay hlay]
  | aux k r =>
    simp only [srcEntsXF,srcEntsX]
    have h:=rowEnts_eq Q lay hlay (.aux k r) jf
    rw [← K.flf_srcEnts] at h
    simp only [K.FLF.srcEnts,srcEnts] at h
    rw [h]
theorem deriveTermsXF_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (s:Bool) :
    deriveTermsXF Q lay s=deriveTermsX Q lay s:=by
  unfold deriveTermsXF deriveTermsX
  rw [srcEntsXF_eq Q lay hlay s]
  rfl
theorem cacheWXF_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q):cacheWXF Q lay=cacheWX Q lay:=by
  unfold cacheWXF cacheWX
  rw [deriveTermsXF_eq Q lay hlay false,deriveTermsXF_eq Q lay hlay true,K.compileTF_eq]
theorem okBXF_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (s:Bool) (c:PhiCache) :
    c.okBXF Q lay s=c.okBX Q lay s:=by
  unfold PhiCache.okBXF PhiCache.okBX termKeysX
  rw [srcEntsXF_eq Q lay hlay s,K.cterm_atF,K.checkTermsG_eqA]
theorem okBF_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (c:PhiCacheX):c.okBF Q lay=c.okB Q lay:=by
  unfold PhiCacheX.okBF PhiCacheX.okB
  rw [okBXF_eq Q lay hlay false,okBXF_eq Q lay hlay true]
theorem PhiQCX_eqF (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (hc:(cacheWXF Q lay).okBF Q lay=true)
    (pt:List FE) (hpt:pt.length=phiVarsX):PhiQCX (cacheWXF Q lay) pt=PhiQFX Q lay pt:=by
  rw [cacheWXF_eq Q lay hlay] at hc ⊢
  rw [okBF_eq Q lay hlay] at hc
  exact PhiQCX_eq Q lay hlay hc pt hpt
end Lvm.Typed
end
