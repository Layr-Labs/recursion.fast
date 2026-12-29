import LvmSigBits
import LvmQSigLeafPerm
set_option autoImplicit false
namespace Lvm.QSig
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.BitsTab
def qsigNoSl (I:SigIn):BM SigOut:=do
  let pre ← gPre I
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  header I pre.1 pre.2.1
  assert0 (kc (I.bi + 17)) (kc I.flag)
  let px ← getPtr
  let msg ← gMsg I pre.1.n (Tbase pre)
  gXeq I px.k
  pure ⟨pre,cm,cc,ck,pa,msg,px.k⟩
def gMsgW (I:SigIn) (Zn Tb:Nat):BM MsgOut:=do
  let xm ← loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16:Nat).toUInt64)) I.bx 24)
  let xc ← forN 5 fun u => loop [] (stepsTpl I Zn (oA Zn)
    (fun s => ((128 + u).toUInt64 <<< (8:Nat).toUInt64) ^^^ (s.toUInt64 <<< (16:Nat).toUInt64))
    (I.bx + 24 * (128 + u)) 0)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  pure ⟨xm,xc,la,lb,lc,xp,dLoop,dLoop⟩
/-- **The walk's message lanes are the `KS` inputs**: `x[x0 + j] = xs[j]`, gated, for `j < 7599 = 447·17`
(`4096 + 2048 + 1024 + 256 + 128 + 32 + 8 + 4 + 2 + 1`). -/
def gXeqW (I:SigIn) (x0:Nat):BM Unit:=do
  let _ ← loop [12] (xeqTpl I x0 0)
  let _ ← loop [11] (xeqTpl I x0 4096)
  let _ ← loop [10] (xeqTpl I x0 6144)
  let _ ← loop [8] (xeqTpl I x0 7168)
  let _ ← loop [7] (xeqTpl I x0 7424)
  let _ ← loop [5] (xeqTpl I x0 7552)
  let _ ← loop [3] (xeqTpl I x0 7584)
  let _ ← loop [2] (xeqTpl I x0 7592)
  let _ ← loop [1] (xeqTpl I x0 7596)
  let _ ← loop [0] (xeqTpl I x0 7598)
  pure ()
def qsigW (I:SigIn) (pre:Cell × Cell × List LoopOut):BM SigOut:=do
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  let g:=kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let msg ← gMsgW I pre.1.n (Tbase pre)
  gXeqW I px.k
  pure ⟨pre,cm,cc,ck,pa,msg,px.k⟩
def digLanes (d:RecursionFast.Digest):List UInt64 :=
  (List.range 4).map fun l => (List.range 8).foldl (fun a t => a ||| ((d.toList.getD (8 * l + t) 0).toUInt64 <<< (8 * t).toUInt64)) 0
def mdLeaf:List UInt64:=digLanes (RecursionFast.traceDigest [])
def qsigS (I I2:SigIn) (md:List UInt64):BM (SigOut × SigOut):=do
  let o1 ← qsigNoSl I
  let ms ← forN 4 fun l => const .K (w64 (md.getD l 0)) (kc I.flag)
  let o2 ← qsigW { I2 with md:=(ms.headD (kc 0)).n } o1.pre
  pure (o1,o2)
section Specs
variable (I:SigIn) (o:SigOut) (pl:Nat→Bool × Nat)
def s8W:BSpec :=
  ⟨10,660,[.shl 8,.shr 56],true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n,
    fun j x => if x < 532 then I.be + 2 * x + j else I.bp + 2 * (x - 532) + j,pl,2,
    by intros; split_ifs <;> omega⟩
def sigSpecsW (bpl:Nat→Nat→Bool × Nat):List BSpec :=
  [SigBits.sIdx I (bpl 0),SigBits.sMd I (bpl 1),SigBits.sCs I (bpl 2),SigBits.s24 I o (bpl 3),s8W I o (bpl 4)]
end Specs
def clogC (n:Nat):Nat:=if n≤1 then 0 else (n - 1).log2 + 1
def gLogC (d:Nat):Nat:=clogC (grpC d).length
def gRowC (d:Nat):Nat:=((List.range d).map fun e => 2 ^ gLogC e * (3 - e)).sum
def nStepRowsC:Nat:=gRowC 3
def gBxC (d:Nat):Nat:=((List.range d).map fun e => 2 ^ gLogC e * 8 * (3 - e)).sum
def gStepsTplC (I:SigIn) (Zn cT d:Nat):List LRow :=
  (List.range (3 - d)).flatMap fun t =>
    stepLanes I Zn (oS (cT + gOffC d) 1) ((d + t).toUInt64 <<< (16:Nat).toUInt64) (I.bx + gBxC d + 8 * t) (8 * (3 - d))
def gXeqN (I:SigIn) (x0 n:Nat):BM Unit:=do
  let bs:=((List.range 14).reverse).filter fun b => n / 2 ^ b % 2 == 1
  let _ ← forN bs.length fun q =>
    let b:=bs.getD q 0
    let off:=((bs.take q).map fun c => 2 ^ c).sum
    loop [b] (xeqTpl I x0 off)
  pure ()
structure WalkC where
  cT:Nat
  pa:LoopOut
  gs:List LoopOut
  la:LoopOut
  lb:LoopOut
  lc:LoopOut
  xp:LoopOut
  x0:Nat
def qsigC (I:SigIn) (Zn:Nat):BM WalkC:=do
  let tc ← forN 133 fun k => const .K (w64 ((permC.getD k 0).toUInt64 <<< (8:Nat).toUInt64)) (kc I.flag)
  let cT:=(tc.headD (kc 0)).n
  let pa ← loop [4] (pathTpl I)
  let g:=kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let gs ← forN 3 fun d => loop [gLogC d] (gStepsTplC I Zn cT d)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  gXeqN I px.k (17 * (nStepRowsC + 48))
  pure ⟨cT,pa,gs,la,lb,lc,xp,px.k⟩
def qsigSC (I I2:SigIn):BM (SigOut × WalkC):=do
  let o1 ← qsigNoSl I
  let o2 ← qsigC I2 o1.pre.1.n
  pure (o1,o2)
def endC (I:SigIn) (ys i l:Nat):Nat :=
  let d:=dLeaf.getD i 0
  let k:=posC i - gOffC d
  if d=3 then I.sg + 1 + 4 * posC i + l else ys + 4 * (gRowC d + (3 - d) * k + (2 - d)) + l
def stepsC:List (Nat × Nat × Nat) :=
  (List.range 3).flatMap fun d => (List.range (grpC d).length).flatMap fun k =>
    (List.range (3 - d)).map fun t => (d,k,t)
def s24wcC (I:SigIn) (ys:Nat) (S:Array (Nat × Nat × Nat)) (x:Nat):Nat :=
  match S.getD (x / 4) (0,0,0) with
  | (d,k,t) => if t=0 then I.sg + 1 + 4 * (gOffC d + k) + x % 4 else ys + 4 * (gRowC d + (3 - d) * k + t - 1) + x % 4
def s24ocC (I:SigIn) (S:Array (Nat × Nat × Nat)) (x:Nat):Nat :=
  match S.getD (x / 4) (0,0,0) with
  | (d,k,t) => I.bx + gBxC d + 8 * (3 - d) * k + 8 * t + 2 * (x % 4)
def sigSpecsC (I:SigIn) (ys:Nat) (pa:LoopOut) (bpl:Nat→Nat→Bool × Nat):List BSpec :=
  let S:=stepsC.toArray
  [SigBits.sIdx I (bpl 0),
   ⟨clogC (4 * S.size),4 * S.size,[.shl 24,.shr 40],true,s24wcC I ys S,fun j x => s24ocC I S x + j,bpl 1,2,
    by intros; omega⟩,
   ⟨10,660,[.shl 8,.shr 56],true,
    fun x => if x < 532 then endC I ys (x / 4) (x % 4)
      else (pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n,
    fun j x => if x < 532 then I.be + 2 * x + j else I.bp + 2 * (x - 532) + j,bpl 2,2,
    by intros; split_ifs <;> omega⟩]
end Lvm.QSig
