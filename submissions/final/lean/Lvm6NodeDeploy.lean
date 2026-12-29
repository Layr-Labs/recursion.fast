import Lvm6NodeQ
import Lvm6QDSig
import Lvm6QSig
import Lvm6QCFinM
import Lvm6KSParams
import Lvm6QCRing6
import Lvm6NodeLanes
import LvmVFastQ
import Lvm6QltF
import Lvm6QLinkP17
import TerminalHorner10
import MultiproofCircuitLink
import SmallCapsLayerStatic
/-!
# The deployed node circuit (`famQ6`, WP NODE3)
The text is the exporter's (`/home/devops/scratch-lvm6/LAY5/probe/exportN.tpl`, LAY5, the blob `q6-lay5.blob`),
with the tracing (`CT`, instance marks, classes) left out: the exporter should import this module instead of
carrying its own copy, so the program it exports is `toProgramF nK 0 (famQ6 lay)`.
* **`bOf B j = B + [0, 4096, 5120, 6144, 6656][j]`** (LAY5, W3 lever 1): level `j`'s position-bit block inside
  `ccbC`'s `2^13` cells. It was an exporter-side constant only; here it is the argument `posGen (bOf B j)` of the
  circuit's definition (`levCall`, `ccGI`), so the circuit and the blob fix the same values. `bOf_blocks`: the
  five blocks (`128·(kq+1)` cells each) are disjoint and inside the region.
* **CC's inputs** (NODE3 phase 2): `famQ6` runs CC on `node6E`'s output cells (`ccGo`, `inpReal`, `ccPre`;
  ORD's order); the stream lanes (`z₀`, `y₀`, ring and level lanes) are derived from `sched6 P17` (`lanesD`).
  `ccG` (representative `mkInp`) is kept for comparison only.
-/
set_option autoImplicit false
namespace Lvm6.Node.Dep
section Consts
open Lvm.Typed
def sbC:ℕ:=0
def pbC:ℕ:=2 ^ 19
def sgC:ℕ:=2 ^ 19 + 2 ^ 11
def ksC:ℕ:=2 ^ 20
def xsC:ℕ:=ksC
def ysC:ℕ:=ksC + 2 ^ 15
def mdC:ℕ:=ksC + 2 ^ 15 + 2 ^ 13
def zC:ℕ:=2 ^ 20 + 2 ^ 18
def X0:ℕ:=2 ^ 20 + 2 ^ 18 + 2 ^ 16
def qtC:ℕ:=X0
def bbC:ℕ:=X0 + 2 ^ 13
def obC:ℕ:=X0 + 2 * 2 ^ 13
def olC:ℕ:=X0 + 3 * 2 ^ 13
def dstC:ℕ:=X0 + 4 * 2 ^ 13
def hdC:ℕ:=X0 + 4 * 2 ^ 13 + 2 ^ 11
def ccbC:ℕ:=X0 + 5 * 2 ^ 13
def nK:ℕ:=X0 + 6 * 2 ^ 13
def ksT:Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 224 * 2 ^ 12,2 ^ 21 + 200 * 2 ^ 12,2 ^ 12,2 ^ 10,3072,3584,3020⟩
def ksCD:Lvm6.KSP.KSCells:=⟨xsC,ysC,ysC + 4 * 2 ^ 10,mdC,17,912,10,4,449,10,400,9⟩
def ksXs:Lvm6.KSP.KSFam:=ksT.xFam ksCD
def ksYs:Lvm6.KSP.KSFam:=ksT.yFam ksCD
def ksYsl:Lvm6.KSP.KSFam:=ksT.ylFam ksCD
def ksMd:Lvm6.KSP.KSFam:=ksT.mdFam ksCD
def ksP:Lvm6.KSP.KSParams:=ksT.params ksCD
theorem ksP_ok:ksP.Ok:=by decide
def ksWOf (lay:Lay):ℕ→ℕ:=Lvm6.KSP.ksWOf ksP lay
def ksTgt (lay:Lay) (r:YReg):ℕ:=Lvm6.KSP.ksTgt ksP lay r
def regTgt (lay:Lay) (r:YReg):ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgt lay r
  | _ => 0
def regW6 (tgt:YReg→ℕ) (lay:Lay) (s:YSrc) (y:ℕ):ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base≤y∧y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0
end Consts
section CC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC
def walkA (L:List V.Lev):List V.Item→List ℕ→ℕ→ℕ→List ℕ
  | [],_,_,_ => []
  | it :: its,lens,a,off =>
    a :: (match it with
      | .E _ => walkA L its lens (layEnd [it] a) off
      | .K _ => walkA L its lens (layEnd [it] a) off
      | .cap _ => walkA L its lens (layEnd [it] a) off
      | .open i =>
        let n:=V.queriesI L (.open i)
        let off':=off + Lvm.QLink.slenS (lens.take n)
        walkA L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n:=V.queriesI L it
        walkA L its (lens.drop n) (layEnd [it] a) (off + Lvm.QLink.slenS (lens.take n)))
def lanesD:Array ℕ :=
  (walkA P17.levs (sched6 P17) ((Lvm6.Q.lens6 (Lvm6.Q.planOf P17)).drop 2)
    (Lvm6.Q.bOff6 (Lvm6.Q.planOf P17) 2 / 8 + 5) (Lvm6.Q.bOff6 (Lvm6.Q.planOf P17) 2)).toArray
structure Geo where
  ln:Array ℕ
  it:Array V.Item
def laneAt (G:Geo) (i:ℕ):ℕ:=G.ln.getD i 0
def itAt (G:Geo) (i:ℕ):V.Item:=G.it.getD i default
def drawsAt (G:Geo) (i:ℕ):List C2 :=
  let a:=laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []
def scalarsAt (G:Geo) (i:ℕ):List C2 :=
  match itAt G i with
  | .E n => (List.range n).map fun j ↦ ld2 (laneAt G i + 2 * j)
  | _ => []
def drawsIn (G:Geo) (lo hi:ℕ):List C2:=(List.range (hi - lo)).flatMap fun d ↦ drawsAt G (lo + d)
def scalarsIn (G:Geo) (lo hi:ℕ):List C2 :=
  (List.range (hi - lo)).flatMap fun d ↦ scalarsAt G (lo + d)
def iT:ℕ:=P17.commitPart.length
def iS:ℕ:=iT + P17.treePart.length
def iSc:ℕ:=iS + P17.subT.spCaller.length
def iSl:ℕ:=iSc + P17.spongeCore.length
def iTy:ℕ:=iS + P17.spongePart.length
def iBus:ℕ:=iTy + P17.subT.typed.length
def iR:ℕ:=iBus + P17.subT.bus.length
def iO:ℕ:=iR + P17.ringPart.length
def iLev (j:ℕ):ℕ:=iO + ((List.range j).map fun i ↦ (P17.levelPart i).length).sum
structure LP where
  ko:ℕ
  ℓ:ℕ
  h:ℕ
  kq:ℕ
  t:ℕ
  c:ℕ
def lp:ℕ→LP
  | 0 => ⟨16,5,20,12,74,6⟩
  | 1 => ⟨12,4,18,6,45,7⟩
  | _ => ⟨9,4,17,4,29,7⟩
def bOf (B j:ℕ):ℕ:=B + [0,4096,5120].getD j 0
def sigBg:ℕ:=2 ^ 19 + 2 ^ 11
structure Inp where
  aRing:ℕ
  aLev:List ℕ
  z0:List C2
  y0:List C2
  svT:List C2
  svS:List C2
  treeX:List C2
  tRho:List C2
  spX:List C2
  rS:List C2
  rhoM:List C2
  rhoP:List C2
  lamL:List C2
  rY:List C2
  vs:List C2
  sflatB:ℕ
  sigB:ℕ
  comQs:List (ℕ × ℕ × ℕ)
  ksQs:List (ℕ × ℕ × ℕ)
def mkInp (G:Geo):Inp :=
  let tyD:=drawsIn G iTy iBus
  let spc:=drawsIn G iSc iSl
  let lk:=drawsIn G iSl iTy
  let y0:=scalarsAt G 4
  { aRing:=laneAt G iR
    aLev:=(List.range 3).map fun j ↦ laneAt G (iLev j)
    z0:=drawsIn G 2 4
    y0:=y0
    svT:=scalarsAt G (iS - 1)
    svS:=scalarsAt G (iSl - 1)
    treeX:=(drawsIn G iT iS).reverse.take 22 |>.reverse
    tRho:=((drawsIn G iT iS).reverse.take 22 |>.reverse).take 17
    spX:=spc.reverse.take 22 |>.reverse
    rS:=drawsIn G iS (iS + 12)
    rhoM:=(spc.drop (spc.length - 20)).take 8
    rhoP:=lk.take 12
    lamL:=(lk.drop 12).take 5
    rY:=(tyD.drop 41).take 21
    sflatB:=0
    sigB:=sigBg
    comQs:=[(19,0,3 * 2 ^ 20)]
    ksQs:=[(18,2 ^ 20,2 ^ 21 + 224 * 2 ^ 12)]
    vs:=y0 ++ (scalarsAt G (iT + 5)).take 12 ++ scalarsAt G (iS + 12) ++ scalarsAt G (iTy - 1) ++
      scalarsAt G (iTy + 104) ++ scalarsAt G (iTy + 105) }
def geoD:Geo:=⟨lanesD,(sched6 P17).toArray⟩
def inpD:Inp:=mkInp geoD
def Inp.aL (I:Inp) (j:ℕ):ℕ:=I.aLev.getD j 0
def levCall (I:Inp) (B j:ℕ) (gate:Cell):BM (List RndC × TailOutC × List (List C2)) :=
  let q:=lp j
  levelGenW q.ℓ q.ko q.t (posGen (bOf B j) q.h q.c q.kq q.t) (valsGenW (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate
def treeClaimGs (I:Inp):List (List C2→Cell→BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 5) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 22
def claimGs (I:Inp) (rp:RingPhC):List (List C2→Cell→BM C2) :=
  [eqClaimG I.z0,ringClaimG 22 I.treeX rp.ft rp.gt] ++
  treeClaimGs I ++
  [ringClaimG 22 I.spX rp.fs rp.gs,eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (736 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 736 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2848 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]
def ccGI (I:Inp) (B:ℕ) (gate:Cell):BM Unit:=do
  let rp ← ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate
  let (r0,c0,p0) ← levCall I B 0 gate
  let (r1,c1,p1) ← levCall I B 1 gate
  let s1 ← claimGlueG rp.val r0 c0
  let s2 ← claimGlueG s1 r1 c1
  let w0:=wBatchG (claimGs I rp) rp.lam
  let w1:=glueGW w0 r0 c0 p0
  let w2:=glueGW w1 r1 c1 p1
  let lev:=P17.lvl 2
  let _ ← finGen P17.finalLen lev.nOpen (posGen (bOf B 2) lev.ht 7 4 lev.nOpen)
    (fvGen lev.ht lev.fold P17.tail) fpGenHorner10 w2
    lev.gFold 2 P17.tail lev.fold lev 32 (I.aL 2) s2 gate
  pure ()
def ccG (B:ℕ) (gate:Cell):BM Unit:=ccGI inpD B gate
def hdrLaneC (l:ℕ):Cell:=kc (11 + l)
def ccPre (o:Lvm6.Node.NodeOutE):BM (C2 × C2 × List C2) :=
  g2Zero o.tree.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.tree.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.tree.δ.getD m z.re,z.re⟩ (o.tree.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z,one,tv)
def regsOf (lay:Lvm.Typed.Lay) (s:Lvm.Typed.YSrc):List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r,regTgt lay r)
def sflatBgOf (lay:Lvm.Typed.Lay):ℕ:=(((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0
def sigBgOf (lay:Lvm.Typed.Lay):ℕ:=(((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0
def inpReal (o:Lvm6.Node.NodeOutE) (lay:Lvm.Typed.Lay) (z one:C2) (tv:List C2):Inp :=
  let kC:Cell→C2:=fun k ↦ ⟨k,z.re⟩
  { inpD with
    sflatB:=sflatBgOf lay
    sigB:=sigBgOf lay
    comQs:=regQs (regsOf lay .com)
    ksQs:=regQs (regsOf lay .ks)
    svT:=o.tree.s
    svS:=o.sp.s
    treeX:=o.tree.pt
    tRho:=o.tree.ρ
    spX:=o.sp.pt ++ bitC z one 2 2
    rS:=o.sp.r
    rhoM:=o.sp.ϱm
    rhoP:=o.link.shift
    lamL:=o.link.kchal.drop 12
    rY:=o.ty.wire.ry
    vs:=inpD.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.wire.rv.getD 1 z,o.ty.wire.rv.getD 2 z,o.ty.wire.rv.getD 0 z,o.ty.wire.rv.getD 3 z] }
def ccGo (o:Lvm6.Node.NodeOutE) (lay:Lvm.Typed.Lay) (B:ℕ) (gate:Cell):BM Unit :=
  ccPre o >>= fun pr ↦ ccGI (inpReal o lay pr.1 pr.2.1 pr.2.2) B gate
end CC
section Cells
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)
def lay6:Layout6:=⟨sbC,pbC + 1,qtC,bbC,16,6,11,pbC + 7⟩
def sigI:SigIn :=
  ⟨pbC + 1,pbC + 11,pbC + 7,pbC + 18,hdC,sgC,mdC,ysC,ysC + 4 * 430,ysC + 4 * 447,ysC + 4 * 448,
    obC,obC + 18,obC + 274,obC + 284,obC + 3476,obC + 4540,obC + 4820,obC + 4796,obC + 4804,obC + 4812,
    xsC,18⟩
def sigIl:SigIn :=
  { sigI with
    sg:=dstC
    ys:=ysC + 4 * 2 ^ 10
    yc:=ysC + 4 * 2 ^ 10 + 4 * (nStepRowsC + 31)
    yls:=ysC + 4 * 2 ^ 10 + 4 * 447
    yns:=ysC + 4 * 2 ^ 10 + 4 * 448
    bi:=olC
    bd:=olC + 18
    bc:=olC + 274
    bx:=olC + 18
    be:=olC + 18 + gBxC 3
    bp:=olC + 18 + gBxC 3 + 1064
    xs:=xsC + 17 * 2 ^ 9 }
def powAnsOf (P:List Lvm6.Q.PE6):List (ℕ × ℕ) :=
  let A:=(Lvm6.Q.offsL P 1).toArray
  let PA:=P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1≤g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i,g) else none
    | _ => none
theorem powAnsOf_eq (P:List Lvm6.Q.PE6):powAnsOf P =
    (List.range P.length).filterMap fun i ↦ match (P.getD i default).k with
      | .fs _ g => if 1≤g then some (sbC + Lvm6.Q.ansLane6 P i,g) else none
      | _ => none:=by
  simp only [powAnsOf,Lvm6.Q.ansLaneF_eq,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
def powAns:List (ℕ × ℕ):=powAnsOf P6
theorem powAns_eq:powAns=(List.range P6.length).filterMap fun i ↦ match (P6.getD i default).k with
    | .fs _ g => if 1≤g then some (sbC + Lvm6.Q.ansLane6 P6 i,g) else none
    | _ => none:=powAnsOf_eq P6
def hdrW (k:ℕ):ℕ:=11 + k
theorem hdrLaneC_eq (l:ℕ):hdrLaneC l=kc (sbC + hdrW l):=by
  simp [hdrLaneC,sbC,hdrW]
def ainC:List C2:=(List.range 43).map fun i ↦ ld2 (sbC + hdrW (15 + 2 * i))
def yInC:C2:=ld2 (sbC + hdrW (15 + 86))
def ownC:List C2:=(List.range 43).map fun i ↦ ld2 (pbC + 15 + 2 * i)
def ownYC:C2:=ld2 (pbC + 15 + 86)
def gateC:Cell:=kc (pbC + 1)
def tiOf (lay:Lay):Lvm6.Ty.TInst6:=⟨toProgram 0 0 (pure ()),lay,id,ksWOf lay,id,id,fun _ ↦ 0⟩
def pubCOf (lay:Lay) (y:ℕ):Cell :=
  let l:=y - pubBase (tiOf lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC
def layerLink:BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlan opensP17 lay6
def famR:BM Unit :=
  layerLink >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)
def famQ6 (lay:Lay):BM Unit :=
  node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦ famR >>= fun _ ↦
    ccGo o lay ccbC gateC
def progQ6 (lay:Lay):Program:=Lvm.VF.toProgramF nK 0 (famQ6 lay)
def nodeStaticB:Bool :=
  opensP17.all (fun o ↦ decide (0 < o.per)) &&
    Lvm6.Node.P6.all fun e ↦ match e.k with
      | .fs _ g => decide (g≤64)
      | _ => true
def nodeStaticG (P:List Lvm6.Q.PE6) (O:List Lvm6.Q.Open6Q):Bool :=
  O.all (fun o ↦ decide (0 < o.per)) &&
    P.all fun e ↦ match e.k with
      | .fs _ g => decide (g≤64)
      | _ => true
theorem nodeStaticG_lit:nodeStaticG Lvm6.planP17 Lvm6.opensTabP17=true:=by decide +kernel
theorem nodeStaticB_true:nodeStaticB=true:=by
  have hp:Lvm6.Node.P6=Lvm6.planP17:=Lvm6.planOf_P17_eq
  have ho:opensP17=Lvm6.opensTabP17:=Lvm6.Q.opensP17_eq
  have h:=nodeStaticG_lit
  unfold nodeStaticG at h
  simpa only [nodeStaticB,hp,ho] using h
end Cells
theorem bOf_blocks : ∀ j < 3,bOf 0 j + 128 * ((lp j).kq + 1)≤(if j + 1 < 3 then bOf 0 (j + 1) else 2 ^ 13):=by
  decide
theorem bOf_add (B j:ℕ):bOf B j=B + bOf 0 j:=by
  simp [bOf]
end Lvm6.Node.Dep
