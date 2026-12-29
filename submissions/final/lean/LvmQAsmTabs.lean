import LvmQAsmLay
import LvmLoopMleFast
import LvmQSig
set_option autoImplicit false
namespace Lvm.QAsm
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab Lvm.M3 Lvm.SigBits
def p1C (C:QCfg):Ptr:=(⟨nK C,0⟩:Ptr).adv (qlink C.p (lay C) ⟨nK C,0⟩).2
def sigOut (C:QCfg):SigOut:=(qsig (sigIn C) (p1C C)).1
def sigOutS (C:QCfg):SigOut × SigOut:=(qsigS (sigIn C) (sigInL C) mdLeaf (p1C C)).1
def sigOutSC (C:QCfg):SigOut × WalkC:=(qsigSC (sigIn C) (sigInLC C) (p1C C)).1
def mdLC (C:QCfg):Nat:=((p1C C).adv (qsigNoSl (sigIn C) (p1C C)).2).k
def sigInLm (C:QCfg):SigIn:={ sigInL C with md:=mdLC C }
def p2C (C:QCfg):Ptr:=(p1C C).adv (qsig (sigIn C) (p1C C)).2
structure QData where
  groups:List Grp
  gpl:List (List Nat)
  afin:List Nat
  aval:Nat
  bpl:List (List Nat)
def plOf (D:QData) (i:Nat) (u:Var):Bool × Nat :=
  (false,(D.gpl.getD i []).getD ((D.groups.getD i default).σ.committed.idxOf u) 0)
def bplOf (D:QData) (k c:Nat):Bool × Nat :=
  (false,(D.bpl.getD k []).getD (if c≤65 then c else c - 1) 0)
def xOff (C:QCfg):Nat:=if C.rl=14 then CMain.xOff20 else CMain.xOff8
def ksY (C:QCfg) (l:Nat):Nat :=
  if C.rl=14 then CMain.ksYW20 l 0 else CMain.ksOff8 + (50 + l) * 2 ^ (C.rl + 1)
def xCol (C:QCfg) (l:Nat):Nat :=
  if C.rl=14 then CMain.ksXW20 l 0 else CMain.xOff8 + l * 2 ^ C.rl
def hdrOfPub (P:Pub):List FK:=P.hdrLanes
def fin (D:QData) (i:Nat):Bool × Nat:=(false,D.afin.getD i 0)
def arrs (C:QCfg) (D:QData) (P:Pub):List InArr :=
  (List.range 17).map (fun l => ⟨.K,C.rl,l,17,[(false,Lvm.sCol C.p l)],fin D l,none⟩) ++
  [⟨.K,sgLog C,sgB C,1,[(false,Lvm.sCol C.p 17)],fin D 17,none⟩] ++
  (List.range 17).map (fun l => ⟨.K,9,xsB C + l,17,[(false,Lvm.QAsm.xCol C l)],fin D (18 + l),none⟩) ++
  (List.range 4).map (fun l => ⟨.K,ysLog C,ysB C + l,4,[(false,ksY C l + ysRow0 C)],fin D (35 + l),none⟩) ++
  (List.range 4).map (fun l =>
    ⟨.K,0,mdB C + l,4,[(false,ksY C l + (spongeBlocks C.p - 1))],fin D (39 + l),none⟩) ++
  [pubArr 10 (pbB C) 1 (false,0) (fin D 43) (hdrOfPub P),
   pubArr C.aQT (qtB C) 1 (false,0) (fin D 44) (qltData C.p (lay C)),
   ⟨.K,C.bo,obB C,1,[(false,D.aval)],fin D 45,none⟩]
def bspecs (C:QCfg) (D:QData):List BSpec :=
  sigSpecs (sigIn C) (sigOut C) (bplOf D) ++ posSpecs C (fun c => bplOf D (6 + c)) ++
    ([sSpec C (bplOf D (6 + nPosCls C)),powSpec C (bplOf D (7 + nPosCls C))] ++
      (if C.p.leafOut then Lvm.QSig.sigSpecsC (sigInLC C) (sigInLC C).ys (sigOutSC C).2.pa
        (fun k => bplOf D (8 + nPosCls C + k)) else []))
def aux (C:QCfg) (D:QData):List Tab:=(bspecs C D).map BSpec.tab
def tabs (C:QCfg) (G:PG) (D:QData) (P:Pub):List Tab :=
  lvmTabsC G (plOf D) D.groups (arrs C D P) (aux C D)
end Lvm.QAsm
