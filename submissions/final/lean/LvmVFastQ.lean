import LvmQAsmProg
import LvmQAsmArith2P47
set_option autoImplicit false
namespace Lvm.VF
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QAsm Lvm.M3 Lvm.Q1
theorem toArray_getD {α:Type} (l:List α) (i:Nat) (d:α):l.toArray.getD i d=l.getD i d:=by
  simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
structure TC where
  rK:Array Nat
  rE:Array Nat
  wK:Nat
  wE:Nat
  rows:Array LRow
def tcOf (tpl:List LRow):TC :=
  ⟨(psums (tpl.map (LRow.w .K)) 0).toArray,(psums (tpl.map (LRow.w .E)) 0).toArray,
    ltw .K tpl,ltw .E tpl,tpl.toArray⟩
def rankA (R:Array Nat) (τ:Ty) (tpl:List LRow) (t:Nat):Nat :=
  if t < R.size then R.getD t 0 else lrank τ tpl t
theorem rankA_eq (τ:Ty) (tpl:List LRow) (t:Nat) :
    rankA (psums (tpl.map (LRow.w τ)) 0).toArray τ tpl t=lrank τ tpl t:=by
  unfold rankA
  by_cases h:t < (psums (tpl.map (LRow.w τ)) 0).toArray.size
  · rw [if_pos h]
    simp only [List.size_toArray,length_psums,List.length_map] at h
    rw [toArray_getD,psums_getD _ _ _ (by simp only [List.length_map]; omega),lrank,List.map_take]
    simp
  · rw [if_neg h]
def TC.rank (c:TC) (tpl:List LRow):Ty→Nat→Nat
  | .K,t => rankA c.rK .K tpl t
  | .E,t => rankA c.rE .E tpl t
def TC.tw (c:TC):Ty→Nat
  | .K => c.wK
  | .E => c.wE
theorem tcOf_rank (tpl:List LRow) (τ:Ty) (t:Nat):(tcOf tpl).rank tpl τ t=lrank τ tpl t:=by
  cases τ <;> exact rankA_eq _ _ _
theorem tcOf_tw (tpl:List LRow) (τ:Ty):(tcOf tpl).tw τ=ltw τ tpl:=by
  cases τ <;> rfl
def curAddrF (c:TC) (p:Ptr) (dims:List Nat) (tpl:List LRow) (t:Nat):Addr :=
  let τ:=(c.rows.getD t default).ty
  ⟨τ,p.at τ + c.rank tpl τ t,Build.scaledStrides dims (c.tw τ)⟩
theorem curAddrF_eq (p:Ptr) (dims:List Nat) (tpl:List LRow) (t:Nat) :
    curAddrF (tcOf tpl) p dims tpl t=curAddr p dims tpl t:=by
  unfold curAddrF curAddr
  simp only [tcOf_rank,tcOf_tw]
  rw [show (tcOf tpl).rows=tpl.toArray from rfl,toArray_getD]
def resolveF (c:TC) (p:Ptr) (dims:List Nat) (tpl:List LRow):Opd→Addr
  | .abs a => a
  | .cur t => curAddrF c p dims tpl t
  | .prev t =>
    let a:=curAddrF c p dims tpl t
    { a with base:=a.base - c.tw a.ty }
theorem resolveF_eq (p:Ptr) (dims:List Nat) (tpl:List LRow) :
    resolveF (tcOf tpl) p dims tpl=Opd.resolve p dims tpl:=by
  funext o
  cases o with
  | abs a => rfl
  | cur t => exact curAddrF_eq p dims tpl t
  | prev t => simp only [resolveF,Opd.resolve,curAddrF_eq,tcOf_tw]
def mkLoopF (p:Ptr) (dims:List Nat) (tpl:List LRow):Block :=
  let c:=tcOf tpl
  ⟨dims,tpl.map fun r => ⟨r.op,r.ty,r.args.map (resolveF c p dims tpl)⟩⟩
theorem mkLoopF_eq (p:Ptr) (dims:List Nat) (tpl:List LRow):mkLoopF p dims tpl=mkLoop p dims tpl:=by
  unfold mkLoopF mkLoop
  dsimp only
  rw [resolveF_eq]
def loopF (dims:List Nat) (tpl:List LRow):BM LoopOut:=fun p =>
  (⟨p,dims,tpl⟩,[.blk (mkLoopF p dims tpl)])
theorem loopF_eq:loopF=loop:=by
  funext dims tpl p
  unfold loopF loop
  rw [mkLoopF_eq]
def groupAuxN:List Seg→List Row × Nat × List Block
  | [] => ([],0,[])
  | .row r :: δ =>
    let g:=groupAuxN δ
    if decide (glueCap≤g.2.1) then
      ([r],1,if g.1.isEmpty then g.2.2 else ⟨[],g.1⟩ :: g.2.2)
    else (r :: g.1,g.2.1 + 1,g.2.2)
  | .blk B :: δ =>
    let g:=groupAuxN δ
    ([],0,B :: (if g.1.isEmpty then g.2.2 else ⟨[],g.1⟩ :: g.2.2))
theorem groupAuxN_eq : ∀ δ:List Seg,
    groupAuxN δ=((groupAux δ).1,(groupAux δ).1.length,(groupAux δ).2)
  | [] => rfl
  | .row r :: δ => by
    simp only [groupAuxN,groupAux,groupAuxN_eq δ]
    split_ifs <;> simp
  | .blk B :: δ => by
    simp only [groupAuxN,groupAux,groupAuxN_eq δ]
    simp
def gStepN:Seg→List Row × Nat × List Block→List Row × Nat × List Block
  | .row r,g =>
    if decide (glueCap≤g.2.1) then
      ([r],1,if g.1.isEmpty then g.2.2 else ⟨[],g.1⟩ :: g.2.2)
    else (r :: g.1,g.2.1 + 1,g.2.2)
  | .blk B,g => ([],0,B :: (if g.1.isEmpty then g.2.2 else ⟨[],g.1⟩ :: g.2.2))
theorem groupAuxN_foldr : ∀ δ:List Seg,groupAuxN δ=δ.foldr gStepN ([],0,[])
  | [] => rfl
  | .row r :: δ => by rw [groupAuxN,List.foldr_cons,← groupAuxN_foldr δ]; rfl
  | .blk B :: δ => by rw [groupAuxN,List.foldr_cons,← groupAuxN_foldr δ]; rfl
def groupF (δ:List Seg):List Block :=
  let g:=δ.toArray.foldr gStepN ([],0,[])
  if g.1.isEmpty then g.2.2 else ⟨[],g.1⟩ :: g.2.2
theorem groupF_eq:groupF=group:=by
  funext δ
  unfold groupF group
  rw [List.foldr_toArray,← groupAuxN_foldr,groupAuxN_eq]
def toProgramF {α:Type} (nInK nInE:Nat) (m:BM α):Program :=
  let bs:=groupF (m ⟨nInK,nInE⟩).2
  ⟨nInK,nInE,bs,(List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩
theorem toProgramF_eq : @toProgramF = @toProgram:=by
  funext α nInK nInE m
  unfold toProgramF toProgram
  rw [groupF_eq]
def gkrGadgetF (P qs:Nat) (inst out:Nat→Cell) (b:Cell):BM GkrOut :=
  getPtr >>= fun p =>
  loopF [] (tplOf (cstIns (gkS b))) >>= fun _ =>
  loopF [] (tplOf (preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F:=(preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loopF [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loopF [4] (layTpl P (qs + 57) p.k) >>= fun lay =>
  let cb:=cbOf P
  let qO:=gkrQO P qs
  scGadget 3 2 qO .plain (F.com.gkCell pre) >>= fun sc1 =>
  scGadget 2 2 (qO + 93) .plain (lay.cell cb 11) >>= fun sc2 =>
  scGadget 3 2 (qO + 153) .plain (sc2.cell 5 3) >>= fun sc3 =>
  let G:=fin1TB qO (gkS b) ((List.range 6).map fun i => gkS (sc1.cell 2 i))
    ((List.range 6).map fun i => gkS (sc3.cell 2 i)) ((List.range 6).map fun i => gkS (lay.cell (cb + 44 + P + i) 11))
    (F.seg.gkOut pre) (gkS (sc1.cell 5 5)) (F.lanes.map (Src.gkOut pre))
  loopF [] (tplOf (G 0).2) >>= fun f1 =>
  loopF [6] (tplOf (rotIns ((G 0).1.ea.map (Src.gkOut f1)) f1.p.e ((G 0).1.z.gkOut f1))) >>= fun rot =>
  loopF [] (tplOf (fin2TB (gkS b) ((G 0).1.z.gkOut f1)
    ((List.range 25).map fun l => gkS (lay.cell (cb + 19 + P + l) 11))
    (fun s => gkS (rot.cell 63 ((64 - s) % 64))) ((G 0).1.e3.map (Src.gkOut f1))
    (gkS (lay.cell (cb + 18 + P) 11)) ((List.range 16).map fun i => gkS (lay.cell (cb + 1 + i) 11))
    ((List.range 4).map fun i => gkS (sc2.cell 2 i)) (gkS (sc3.cell 5 5)) 0).2) >>= fun _ =>
  pure ⟨(List.range (P + 4)).map inst ++ (List.range 6).map (fun i => sc1.cell 2 i),
    (G 0).1.word.gkCell f1,
    (List.range 4).map (fun i => sc2.cell 2 i) ++ (List.range P).map (fun i => lay.cell (cb + 18 + i) 11) ++
      (List.range 6).map (fun i => sc3.cell 2 i),
    (List.range 64).map fun k => ((G 0).1.sl.getD k default).gkCell f1⟩
theorem gkrGadgetF_eq:gkrGadgetF=gkrGadget:=by
  funext P qs inst out b
  unfold gkrGadgetF
  rw [loopF_eq]
  rfl
def tapeGadgetF (P qs:Nat) (inst out:Nat→Cell) (b:Cell):BM TapeOut :=
  getPtr >>= fun p =>
  loopF [] (tplOf (cstInsT (gkS b))) >>= fun _ =>
  loopF [] (tplOf (preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F:=(preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loopF [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loopF [4] (layTpl P (tapeQ qs) p.k) >>= fun _ =>
  loopF [3] (layTpl P (tapeQ qs + 16 * (lay0 P).str) (p.k + 16 * 16)) >>= fun lay =>
  pure ⟨fun j => lay.cell (cbOf P + j) 7⟩
theorem tapeGadgetF_eq:tapeGadgetF=tapeGadget:=by
  funext P qs inst out b
  unfold tapeGadgetF
  rw [loopF_eq]
  rfl
def phases47F (C:QCfg):BM Lvm.Har.P47Out:=do
  let g:=kc (pbB C)
  let p:=C.p
  let r ← Lvm.Har.loadEs (clog2 p.logN) (Lvm.Har.aLane p 0) 9
  let v ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 1) 3
  let tp ← tapeGadgetF (p.logN - 5) (Lvm.Har.aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← Lvm.Har.borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← Lvm.Q1.wireGadget (p.logN - 5) (Lvm.Har.aLane p 3) tp.cv mb (Lvm.Har.sbCells C) g z.n
  let rk ← Lvm.Har.loadEs (clog2 p.ksLog) (Lvm.Har.aLane p 4) 9
  let vk ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 5) 3
  let kko ← gkrGadgetF (p.ksLog - 4) (Lvm.Har.aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (clog2 p.ksLog) (Lvm.Har.aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0),(List.range 25).map (v.cell 0),tp,mb,wo,
    (List.range p.ksLog).map (rk.cell 0),(List.range 25).map (vk.cell 0),kko⟩
def qarithF (C:QCfg):BM Unit:=phases47F C >>= Lvm.Har.qarithRest C
def qprogF (C:QCfg):BM Unit:=do
  qlink C.p (lay C)
  let _ ← Lvm.QSig.qsig (sigIn C)
  qarithF C
def QF (C:QCfg):Program:=toProgramF (nK C) 0 (qprogF C)
theorem QF_eq (C:QCfg):QF C=QAsm.Q C:=by
  unfold QF QAsm.Q qprogF qprogC qarithF qarith phases47F Lvm.Har.phases47
  rw [tapeGadgetF_eq,gkrGadgetF_eq,toProgramF_eq]
def offs (p:Params):Array Nat:=(psums ((lens p).map (40 + ·)) 1).toArray
def eLaneF (O:Array Nat) (p:Params) (i:Nat):Nat :=
  if i < O.size then O.getD i 0 / 8 else eLane p i
theorem eLaneF_eq (p:Params):eLaneF (offs p) p=eLane p:=by
  funext i
  unfold eLaneF offs
  by_cases h:i < (psums ((lens p).map (40 + ·)) 1).toArray.size
  · rw [if_pos h]
    simp only [List.size_toArray,length_psums,List.length_map] at h
    rw [toArray_getD,psums_getD _ _ _ (by simp only [List.length_map]; omega),eLane,bOff,slenS,
      List.map_take]
  · rw [if_neg h]
theorem eLaneF_eq' (p:Params) (i:Nat):eLaneF (offs p) p i=eLane p i:=by rw [eLaneF_eq]
def ansLaneF (O:Array Nat) (PA:Array Replay.PE) (p:Params) (i:Nat):Nat :=
  if i=0 then 2 else eLaneF O p i + 1 + (PA.getD i default).len / 8
theorem ansLaneF_eq (p:Params):ansLaneF (offs p) (plan p).toArray p=ansLane p:=by
  funext i
  unfold ansLaneF ansLane
  rw [eLaneF_eq,toArray_getD]
theorem ansLaneF_eq' (p:Params) (i:Nat):ansLaneF (offs p) (plan p).toArray p i=ansLane p i:=by
  rw [ansLaneF_eq]
def qltEntriesF (p:Params) (lay:Layout):List (Nat × Nat × Nat) :=
  let O:=offs p
  let PA:=(plan p).toArray
  [(lay.sb,lay.sb + 1,lane0C),(lay.sb + 1,lay.sb + 2,lane1C)] ++
  ((plan p).zipIdx.filterMap fun x => match x.1.k with
    | .fs st => some (lay.sb + eLaneF O p x.2,lay.sb + ansLaneF O PA p st,x.1.len)
    | _ => none) ++
  ((List.range (17 * nBlk (hashedLen p) - hashedLen p / 8)).map fun k =>
    let q:=hashedLen p / 8 + k
    (lay.sb + q,lay.sb + q + 1,padLane (hashedLen p) q))
theorem qltEntriesF_eq (p:Params) (lay:Layout):qltEntriesF p lay=qltEntries p lay:=by
  unfold qltEntriesF qltEntries
  simp only [ansLaneF_eq',eLaneF_eq']
  rfl
def qltDataF (p:Params) (lay:Layout):List FK :=
  let E:=qltEntriesF p lay
  tblOf (E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb,lay.sb + 1,lane0C))
theorem qltDataF_eq (p:Params) (lay:Layout):qltDataF p lay=qltData p lay:=by
  unfold qltDataF qltData qltPadded
  rw [qltEntriesF_eq]
end Lvm.VF
