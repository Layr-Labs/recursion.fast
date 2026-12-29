import LvmM3LoopTab
import LvmFieldCorrect
namespace Lvm.M3
open Lvm.Loop
def psums:List Nat→Nat→List Nat
  | [],a => [a]
  | x :: xs,a => a :: psums xs (a + x)
theorem length_psums : ∀ (l:List Nat) (a:Nat),(psums l a).length=l.length + 1
  | [],_ => rfl
  | _ :: xs,a => by simp [psums,length_psums xs]
theorem psums_getD : ∀ (l:List Nat) (a i:Nat),i≤l.length →
    (psums l a).getD i 0=a + (l.take i).sum
  | [],a,i,h => by
    have:i=0:=by simpa using h
    subst this; simp [psums]
  | _ :: _,a,0,_ => by simp [psums]
  | x :: xs,a,i + 1,h => by
    simp only [psums,List.getD_cons_succ,List.take_succ_cons,List.sum_cons]
    rw [psums_getD xs (a + x) i (by simp at h; omega)]; omega
theorem toArray_getD {α:Type} (l:List α) (i:Nat) (d:α):l.toArray.getD i d=l.getD i d:=by
  simp [Array.getD,List.getD_eq_getElem?_getD]
  split <;> simp_all
structure BC where
  B:Block
  tpl:Array Row
  sK:Nat
  sE:Nat
  tK:Nat
  tE:Nat
  rK:Array Nat
  rE:Array Nat
def mkBC (B:Block) (sK sE:Nat):BC :=
  ⟨B,B.tpl.toArray,sK,sE,B.tw .K,B.tw .E,(psums (B.tpl.map (Row.w .K)) 0).toArray,
    (psums (B.tpl.map (Row.w .E)) 0).toArray⟩
namespace BC
variable (c:BC)
def start:Ty→Nat
  | .K => c.sK
  | .E => c.sE
def tw:Ty→Nat
  | .K => c.tK
  | .E => c.tE
def rank (τ:Ty) (t:Nat):Nat :=
  if t≤c.B.tpl.length then (match τ with | .K => c.rK | .E => c.rE).getD t 0 else c.B.rank τ t
end BC
structure PC where
  Q:Program
  bcs:Array BC
  pcs:Array (Piece × Array Nat)
  glue:List (Piece × FCol)
def cache (Q:Program):PC :=
  let sK:=psums (Q.blocks.map fun B => B.tw .K * B.size) Q.nInK
  let sE:=psums (Q.blocks.map fun B => B.tw .E * B.size) Q.nInE
  let ps:=Q.pieces
  ⟨Q,((Q.blocks.zip (sK.zip sE)).map fun (B,k,e) => mkBC B k e).toArray,
    (ps.map fun p => (p,p.ts.toArray)).toArray,
    (ps.filter fun p => Q.glue.contains p.blk).flatMap fun p =>
      (p.shape.fcols.filter (· != .F)).map fun c => (p,c)⟩
namespace PC
variable (C:PC)
def bc (b:Nat):BC :=
  if h:b < C.bcs.size then C.bcs[b] else mkBC (C.Q.blk b) (C.Q.start .K b) (C.Q.start .E b)
def pieceOf (n:Nat):Piece × Array Nat :=
  if h:n < C.pcs.size then C.pcs[n] else (default,#[])
end PC
def kOf (c:FCol) (op:Op):FK :=
  match c,op with
  | .k,.lin k _ => k
  | .k',.lin _ k' => k'
  | .k,.e2 (.lin k _ _) _ => k
  | .k',.e2 (.lin _ k₀ k₁) h => if h then k₁ else k₀
  | _,_ => 0
def colAffineF (bc:BC) (c:FCol) (t:Nat):Nat × List Nat :=
  let r:=bc.tpl.getD t default
  match c with
  | .res => (bc.start r.ty + bc.rank r.ty t,scaledStrides bc.B.dims (bc.tw r.ty))
  | .arg o => ((r.args.getD o default).base,(r.args.getD o default).strides)
  | _ => (0,[])
def pieceEvalF (C:PC) (pc:Piece × Array Nat) (c:FCol) (r:List FE):FE :=
  let bc:=C.bc pc.1.blk
  let rJ:=r.take bc.B.lsize
  let rI:=r.drop bc.B.lsize
  match c with
  | .res | .arg _ => tplSum rI fun i =>
      let (base,s):=colAffineF bc c (pc.2.getD i 0)
      FE.ofK (FK.x ^ base) * boxEval bc.B.dims s rJ
  | .k | .k' => tplSum rI fun i => FE.ofK (kOf c (bc.tpl.getD (pc.2.getD i 0) default).op)
  | .F => 0
def heightF (C:PC) (p:Piece):Nat:=p.a + (C.bc p.blk).B.lsize
def fixFEvalF (C:PC) (p:Piece) (r:List FE):FE :=
  let dims:=(C.bc p.blk).B.dims
  let dc:=dims.getD 0 0
  let dx:=dims.getD 1 0
  let rc:=r.take dc
  let rx:=(r.drop dc).take dx
  let ec:=eqKernel' rc
  ((C.glue.zipIdx).map fun ((gp,gc),c) ↦
    let h:=heightF C gp
    ec.getD c 0 * pieceEvalF C (gp,gp.ts.toArray) gc (rx.take h ++ List.replicate (h - rx.length) 0) *
      ((rx.drop h).map (1 - ·)).foldl (· * ·) 1).foldl (· + ·) 0
def pieceFixEvalF (C:PC) (pc:Piece × Array Nat) (c:FCol) (r:List FE):FE :=
  match c with
  | .F => fixFEvalF C pc.1 r
  | c => pieceEvalF C pc c r
def grpEvalF (C:PC) (g:Grp) (c:FCol) (r:List FE):FE :=
  (g.mem.map fun (n,off) ↦
    let pc:=C.pieceOf n
    let h:=heightF C pc.1
    eqSel (off >>> h) (r.drop h) * pieceFixEvalF C pc c (r.take h)).foldl (· + ·) 0
def mleF:List FE→(Nat→FE)→FE
  | [],f => f 0
  | r :: rs,f =>
    let a:=mleF rs (fun x => f (2 * x))
    a + r * (mleF rs (fun x => f (2 * x + 1)) - a)
def boxMul (a:FE) (dims s:List Nat) (r:List FE):FE :=
  match dims with
  | [] => a
  | _ :: _ => a * boxEval dims s r
def coefS (bc:BC) (ts:Array Nat) (c:FCol) (i:Nat):FE :=
  match c with
  | .res | .arg _ => FE.ofK (FK.x ^ (colAffineF bc c (ts.getD i 0)).1)
  | .k | .k' => FE.ofK (kOf c (bc.tpl.getD (ts.getD i 0) default).op)
  | .F => 0
structure PE where
  p:Piece
  ts:Array Nat
  pre:List (FCol × Array FE)
def mkPE (bc:BC) (p:Piece):PE :=
  let ts:=p.ts.toArray
  ⟨p,ts,(p.shape.fcols.filter (· != .F)).map fun c => (c,Array.ofFn (n:=2 ^ p.a) fun i => coefS bc ts c i.val)⟩
@[simp] theorem mkPE_p (bc:BC) (p:Piece):(mkPE bc p).p=p:=rfl
@[simp] theorem mkPE_ts (bc:BC) (p:Piece):(mkPE bc p).ts=p.ts.toArray:=rfl
def coefF (bc:BC) (pe:PE) (c:FCol) (i:Nat):FE :=
  match pe.pre.find? (fun x => x.1 == c) with
  | some (_,A) => if h:i < A.size then A[i] else coefS bc pe.ts c i
  | none => coefS bc pe.ts c i
theorem coefF_eq (bc:BC) (p:Piece) (c:FCol) (i:Nat) :
    coefF bc (mkPE bc p) c i=coefS bc p.ts.toArray c i:=by
  unfold coefF
  split
  · rename_i c' A hf
    have hm:=List.mem_of_find?_eq_some hf
    have hc:c'=c:=by simpa using List.find?_some hf
    obtain ⟨c'',-,he⟩:=List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩:=he
    subst hc
    split
    · simp [mkPE]
    · rfl
  · rfl
structure PG where
  C:PC
  pes:Array PE
  glueE:List (PE × FCol)
def cacheG (Q:Program):PG :=
  let C:=cache Q
  ⟨C,(Q.pieces.map fun p => mkPE (C.bc p.blk) p).toArray,
    Q.glueCols.map fun (p,c) => (mkPE (C.bc p.blk) p,c)⟩
def PG.pe (G:PG) (n:Nat):PE :=
  if h:n < G.pes.size then G.pes[n] else mkPE (G.C.bc (default:Piece).blk) default
def pieceEvalG (G:PG) (pe:PE) (c:FCol) (r:List FE):FE :=
  let bc:=G.C.bc pe.p.blk
  let rJ:=r.take bc.B.lsize
  let rI:=r.drop bc.B.lsize
  match c with
  | .res | .arg _ => mleF rI fun i =>
      boxMul (coefF bc pe c i) bc.B.dims (colAffineF bc c (pe.ts.getD i 0)).2 rJ
  | .k | .k' => mleF rI (coefF bc pe c)
  | .F => 0
def fixFEvalG (G:PG) (p:Piece) (r:List FE):FE :=
  let dims:=(G.C.bc p.blk).B.dims
  let dc:=dims.getD 0 0
  let dx:=dims.getD 1 0
  let rc:=r.take dc
  let rx:=(r.drop dc).take dx
  let ec:=eqKernel' rc
  ((G.glueE.zipIdx).map fun ((pe,gc),c) ↦
    let h:=heightF G.C pe.p
    ec.getD c 0 * pieceEvalG G pe gc (rx.take h ++ List.replicate (h - rx.length) 0) *
      ((rx.drop h).map (1 - ·)).foldl (· * ·) 1).foldl (· + ·) 0
def pieceFixEvalG (G:PG) (pe:PE) (c:FCol) (r:List FE):FE :=
  match c with
  | .F => fixFEvalG G pe.p r
  | c => pieceEvalG G pe c r
def grpEvalG (G:PG) (g:Grp) (c:FCol) (r:List FE):FE :=
  (g.mem.map fun (n,off) ↦
    let pe:=G.pe n
    let h:=heightF G.C pe.p
    eqSel (off >>> h) (r.drop h) * pieceFixEvalG G pe c (r.take h)).foldl (· + ·) 0
def lvmTabsC (G:PG) (pl:Nat→Var→Bool × Nat) (groups:List Grp) (arrs:List InArr)
    (aux:List Tab):List Tab :=
  (List.range groups.length).map (fun i ↦
    shapeTab (groups.getD i default).σ (groups.getD i default).τ (grpFix G.C.Q (groups.getD i default))
      (grpEvalG G (groups.getD i default)) (pl i)) ++
    arrs.map InArr.tab ++ aux
def pubCell (vals:List FK) (x:Nat):FK:=vals.getD x 0
def pubEval (vals:List FK) (r:List FE):FE :=
  let a:=vals.toArray
  mleF r fun x => FE.ofK (a.getD x 0)
def pubArr (τ base stride:Nat) (val fin:Bool × Nat) (vals:List FK):InArr :=
  ⟨.K,τ,base,stride,[val],fin,some (pubCell vals,pubEval vals)⟩
end Lvm.M3
