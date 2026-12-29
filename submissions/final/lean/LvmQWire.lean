import LvmQKeccakGkr
import LvmQRingG
import LvmWireKernel
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.Loop.QRing
def wPos:List Nat:=[0,1,6] ++ (List.range 257).map (· + 8) ++ [1087]
def wIx (p:Nat):Nat:=3 + p
def gOmega (z:Src) (B eZ:List Src) (j:Nat):TB Src :=
  gLaneForm z B (fun s => eZ.getD ((j % 64 + s) % 64) default) (j / 64)
def gThrStep (z r b:Src) (q:Src × Src):TB (Src × Src) :=
  gAdd q.1 q.2 >>= fun d => gMul b r z >>= fun t => gAdd r t >>= fun u => gMul u d q.1 >>= fun n1 =>
  gAdd b t >>= fun w => gMul w d q.2 >>= fun n2 => pure (n1,n2)
def gThrTail (z one:Src):List Src→List Src→TB (Src × Src)
  | r :: ρ,b :: tb => gThrTail z one ρ tb >>= fun q => gThrStep z r b q
  | _,_ => pure (one,z)
def gLtTab (z one:Src) (tb4:List Src):TB (List Src) :=
  gEqTab z [one] tb4 >>= fun e =>
  mapTB (fun k => gSum z (e.take k)) (List.range 17)
def gThr (z one:Src) (ρ μ tb lt:List Src):TB Src :=
  gThrTail z one ρ (tb.drop 4) >>= fun q =>
  gSum z μ >>= fun sm =>
  gDot z ((List.range 16).map fun d => (μ.getD d default,lt.getD d default)) >>= fun L =>
  gAdd q.1 q.2 >>= fun d => gMul sm q.1 z >>= fun x => gMul d L x
abbrev Q4:=Src × Src × Src × Src
def gMsStep (z:Src) (al be ga de:Src) (t:Bool) (q:Q4):TB Q4 :=
  let (q00,q01,q10,q11):=q
  if t then
    gDot z [(al,q00),(be,q00)] >>= fun f00 => gDot z [(al,q00),(be,q01)] >>= fun f01 =>
    gDot z [(ga,q00),(de,q10)] >>= fun f10 => gDot z [(ga,q01),(de,q10)] >>= fun f11 =>
    pure (f00,f01,f10,f11)
  else
    gDot z [(al,q00),(be,q01)] >>= fun f00 => gDot z [(al,q01),(be,q01)] >>= fun f01 =>
    gDot z [(ga,q01),(de,q10)] >>= fun f10 => gDot z [(ga,q01),(de,q11)] >>= fun f11 =>
    pure (f00,f01,f10,f11)
def gMix (b f1 f0:Src):TB Src:=gAdd f1 f0 >>= fun d => gMul b d f0
def gMsStepA (z a r b:Src) (q:Q4):TB Q4 :=
  gMul a r z >>= fun ar => gAdd a r >>= fun s => gAdd s ar >>= fun al0 => gOne al0 >>= fun al =>
  gAdd r ar >>= fun ga => gAdd a ar >>= fun de =>
  gMsStep z al ar ga de true q >>= fun f1 => gMsStep z al ar ga de false q >>= fun f0 =>
  gMix b f1.1 f0.1 >>= fun n00 => gMix b f1.2.1 f0.2.1 >>= fun n01 =>
  gMix b f1.2.2.1 f0.2.2.1 >>= fun n10 => gMix b f1.2.2.2 f0.2.2.2 >>= fun n11 =>
  pure (n00,n01,n10,n11)
def gMsTail (z one:Src):List Src→List Src→List Src→TB Q4
  | a :: σ,r :: ρ,b :: tb => gMsTail z one σ ρ tb >>= fun q => gMsStepA z a r b q
  | _,_,_ => pure (one,z,z,z)
def gMs (z one:Src) (ρ μ σ tb lt:List Src):TB Src :=
  gMsTail z one (σ.drop 4) (ρ.take (σ.length - 4)) (tb.drop 4) >>= fun q =>
  gEqTab z [one] (σ.take 4) >>= fun e4 =>
  mapTB (fun d => gMul (e4.getD d default) (μ.getD ((d + 1) % 16) default) z) (List.range 16) >>= fun A =>
  gSum z (A.take 15) >>= fun sA =>
  gDot z ((List.range 15).map fun d => (A.getD d default,lt.getD (d + 1) default)) >>= fun L =>
  gMul sA q.1 z >>= fun x1 => gMul (A.getD 15 default) q.2.2.1 x1 >>= fun x2 =>
  gAdd q.2.1 q.1 >>= fun d => gMul d L x2
def gEq0 (z:Src):Src→List Src→TB Src
  | acc,[] => pure acc
  | acc,r :: rs => gOne r >>= fun r1 => gMul acc r1 z >>= fun acc' => gEq0 z acc' rs
structure PreW where
  z:Src
  one:Src
  om:List Src
  lt:List Src
  target:Src
def preW (P:Nat) (cv:Nat→Src) (mb sb:List Src) (b:Src):TB PreW :=
  let value:=cv 0
  let mu:=(List.range 16).map fun i => cv (1 + i)
  let rho:=(List.range (P + 1)).map fun i => cv (18 + i)
  let B:=(List.range 25).map fun l => cv (19 + P + l)
  let a:=(List.range 6).map fun i => cv (44 + P + i)
  gZero b >>= fun z => gOne z >>= fun one =>
  gEqTab z [one] a >>= fun eZ =>
  mapTB (gOmega z B eZ) wPos >>= fun om =>
  gEq0 z one rho >>= fun e0 =>
  gMul e0 (mu.getD 0 default) z >>= fun io0 =>
  gLtTab z one (mb.take 4) >>= fun lt =>
  gThr z one rho mu mb lt >>= fun thr =>
  gSum z [om.getD 0 default,om.getD 1 default,om.getD 2 default,om.getD 259 default,
    om.getD 260 default] >>= fun c43 =>
  gDot c43 ((List.range 256).map fun p => (om.getD (wIx p) default,sb.getD p default)) >>= fun pd =>
  gAdd thr io0 >>= fun ti => gMul c43 ti value >>= fun t1 => gMul io0 pd t1 >>= fun tgt =>
  pure ⟨z,one,om,lt,tgt⟩
def postW (P qg:Nat) (cv:Nat→Src) (mb σ lt:List Src) (z one final b:Src):TB Src :=
  let mu:=(List.range 16).map fun i => cv (1 + i)
  let rho:=(List.range (P + 1)).map fun i => cv (18 + i)
  gLoad qg [] >>= fun g =>
  gMs z one rho mu σ mb lt >>= fun ms =>
  gMul ms g final >>= fun e => gAssert e b >>= fun _ => pure g
def slotW (qs:Nat) (om τ:List Src) (z one final b:Src):TB Unit :=
  mapTB (fun k => gLoad (qs + 3 * k) []) (List.range 64) >>= fun sl =>
  gEqTab z [one] τ >>= fun et =>
  mapTB (fun zz => gDot z ((List.range 4).map fun o => (et.getD o default,om.getD (wIx (64 * o + zz)) default)))
    (List.range 64) >>= fun W =>
  gDot final ((List.range 64).map fun zz => (W.getD zz default,sl.getD zz default)) >>= fun e =>
  gAssert e b
structure WireOut where
  sigma:List Cell
  gD:Cell
  tau:List Cell
  ring:RingOut
def wireEnd (P qw:Nat):Nat:=qw + 15 * (P + 5) + 225 + 54
def wireGadget (P qw:Nat) (cv:Nat→Cell) (mb sb:List Cell) (b:Cell) (zE:Nat):BM WireOut :=
  let w:=P + 5
  let D:=Nat.log2 (2 * w - 1)
  let G:=preW P (fun j => gkS (cv j)) (mb.map gkS) (sb.map gkS) (gkS b) 0
  loop [] (tplOf G.2) >>= fun pre =>
  scGadget D 2 qw .plain (G.1.target.gkCell pre) >>= fun sc =>
  let σ:=(List.range w).map fun i => sc.cell 2 i
  let H:=postW P (qw + 15 * w) (fun j => gkS (cv j)) (mb.map gkS) (σ.map gkS)
    (G.1.lt.map (Src.gkOut pre)) (G.1.z.gkOut pre) (G.1.one.gkOut pre) (gkS (sc.cell 5 (w - 1))) (gkS b) 0
  loop [] (tplOf H.2) >>= fun post =>
  scGadget 1 2 (qw + 15 * w + 3) .plain (H.1.gkCell post) >>= fun sl =>
  let τ:=(List.range 2).map fun i => sl.cell 2 i
  loop [] (tplOf (slotW (qw + 15 * w + 33) (G.1.om.map (Src.gkOut pre)) (τ.map gkS) (G.1.z.gkOut pre)
    (G.1.one.gkOut pre) (gkS (sl.cell 5 1)) (gkS b) 0).2) >>= fun _ =>
  ringG (qw + 15 * w + 225) (qw + 15 * w + 33) zE >>= fun rg =>
  pure ⟨σ,H.1.gkCell post,τ,rg⟩
end Lvm.Q1
