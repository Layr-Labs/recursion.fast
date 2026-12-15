-- R14 development exporter. Adapted from the #140 T24Node and #229 four-level CC.
import T24Core
import Lvm6NodeTiQ
import Lvm6QLinkP17

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lvm6.Node.R14

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm6 Lvm6.QK Lvm6.QC Lvm6.QD
open Lvm6.Node Lvm6.Node.Dep Lvm6.BF Lvm6.Node.Mb Lvm6.Node.Ti
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

def layerT24 (sh : Lvm6.Shape) (κ : ℕ) : List Lvm6.Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ Lvm6.rep (κ - 4) (Lvm6.rnd 2 sh.gr.eqR) ++
    Lvm6.rep sh.posRounds (Lvm6.rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

def coreT24 (sh : Lvm6.Shape) (κ : ℕ) : List Lvm6.Item :=
  [.G 3, .D 4] ++ Lvm6.rep 24 (layerT24 sh κ) ++ Lvm6.rep 11 (Lvm6.rnd 2 sh.gr.inR) ++ [.E 64]

def treePartT24 (sh : Lvm6.Shape) : List Lvm6.Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++ coreT24 sh sh.κ

def sched6T24 (sh : Lvm6.Shape) : List Lvm6.Item :=
  sh.commitPart ++ treePartT24 sh ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++ sh.openPart

def P17T24 : Lvm6.Shape :=
  { Lvm6.P17 with lanes := 28,
                   levels := [⟨19, 7, 224, 114, 7, 10, 15, 16⟩, ⟨16, 6, 256, 78, 4, 10, 14, 15⟩,
                     ⟨15, 6, 256, 40, 4, 10, 14, 14⟩, ⟨13, 5, 256, 31, 4, 10, 14, 13⟩],
                   gRing := 12, J₀ := 53, L₀ := 49, finalLen := 36, tail := 5,
                   qS := 4366, piLen := 246040 }

def itsT24 (sh : Lvm6.Shape) : List Lvm6.Q.It := (sched6T24 sh).flatMap (Lvm6.Q.itOfs (Lvm6.Q.lvOf sh))

def planT24 (sh : Lvm6.Shape) : List Lvm6.Q.PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, seedLen sh⟩ :: (Lvm6.Q.walk (Lvm6.Q.lvOf sh) Lvm6.Q.w06 (itsT24 sh)).1

def opensT24 (sh : Lvm6.Shape) : List Lvm6.Q.Open6Q := Lvm6.Q.opens6 (Lvm6.Q.lvOf sh) (itsT24 sh)

def P6T24 : List Lvm6.Q.PE6 := planT24 P17T24

def opens24 : List Lvm6.Q.Open6Q := opensT24 P17T24

def lkB : ℕ := 4059
def lkK1 : ℕ := 7567
def lkK2 : ℕ := 8032

def partLane24 (pre : List V.Item) : ℕ :=
  Lvm6.Q.eLane6 P6T24 (2 + V.queriesOf P17T24.levs pre) + 5 + pendL P17T24.levs pre 0

def aTree24 : ℕ := partLane24 P17T24.commitPart
def aSp24 : ℕ := partLane24 (P17T24.commitPart ++ treePartT24 P17T24)
def aLink24 : ℕ := layEnd (spItems 13) aSp24
def aTy24 : ℕ := partLane24 (P17T24.commitPart ++ treePartT24 P17T24 ++ P17T24.spongePart)

def lanesD24 : Array ℕ :=
  (walkA P17T24.levs (sched6T24 P17T24) ((Lvm6.Q.lens6 P6T24).drop 2)
    (Lvm6.Q.bOff6 P6T24 2 / 8 + 5) (Lvm6.Q.bOff6 P6T24 2)).toArray

def geo24 : Geo := ⟨lanesD24, (sched6T24 P17T24).toArray⟩

def iT24 : ℕ := P17T24.commitPart.length
def iS24 : ℕ := iT24 + (treePartT24 P17T24).length
def iSc24 : ℕ := iS24 + P17T24.subT.spCaller.length
def iSl24 : ℕ := iSc24 + (P17T24.keccakCore P17T24.κs false).length
def iTy24 : ℕ := iS24 + P17T24.spongePart.length
def iBus24 : ℕ := iTy24 + P17T24.subT.typed.length
def iR24 : ℕ := iBus24 + P17T24.subT.bus.length
def iO24 : ℕ := iR24 + P17T24.ringPart.length
def iLev24 (j : ℕ) : ℕ := iO24 + ((List.range j).map fun i ↦ (P17T24.levelPart i).length).sum

def inpD24 : Inp :=
  let G := geo24
  { inpD with
    aRing := laneAt G iR24
    aLev := (List.range 4).map fun j ↦ laneAt G (iLev24 j)
    z0 := drawsIn G 2 4
    y0 := scalarsAt G 4
    busD := drawsIn G iBus24 iR24
    busS := scalarsIn G iBus24 iR24 }

def slot24 (s : ℕ) : ℕ :=
  if s < 8 then s else if s = 33 then 14 else if s = 34 then 12 else if s = 35 then 13
  else if 36 ≤ s ∧ s ≤ 39 then s - 28 else if s = 40 then 15 else if s = 41 then 16 else if s = 42 then 17
  else 64 + s

def reloc24 (w : ℕ) : ℕ := slot24 (w / 2 ^ 18) * 2 ^ 18 + w % 2 ^ 18

def recOff24 : ℕ := 14 * 2 ^ 18

def ksT24 : Lvm6.KSP.KSTgt := ⟨15 * 2 ^ 18, 17 * 2 ^ 18, 2 ^ 13, 2 ^ 10, 7168, 7680, lkB - 1⟩

def ksP24 : Lvm6.KSP.KSParams := ksT24.params ksCD

def ksWOf24 (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP24 lay

def ksTgt24 (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksP24 lay r

def regTgt24 (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => reloc24 (regTgt lay r)
  | .ks => ksTgt24 lay r
  | _ => regTgt lay r

def regsOf24 (lay : Lay) (s : YSrc) : List (YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt24 lay r)

def tiOf24 (lay : Lay) : Lvm6.Ty.TInst6 := { tiOf lay with ksW := ksWOf24 lay }

def mbPar24 (lay : Lay) : Lvm6.Node.Mb.MbPar := ⟨sbC, Ty.L6.nuMain, 16 * 2 ^ 18, regTgt24 lay⟩

structure NodeOut24 where
  tree : R9T24.TreeOut24C
  sp : SpOutC
  link : LinkOutC
  ty : TyOutC

def node6EF24 (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : FM NodeOut24 :=
  lift (R9T24.treeG24 .idRC false 17 (List.range 24) 18 aTree24 gate) >>= fun t ↦
  spG6F 13 aSp24 gate >>= fun s ↦
  lift (ksLinkG6 13 10 lkB lkK1 lkK2 aLink24 gate) >>= fun l ↦
  lift (Lvm6.QD.ty6 Ti pubC ain yIn own ownY aTy24 gate) >>= fun y ↦ pure ⟨t, s, l, y⟩

def famR24 : BM Unit :=
  Lvm6.Q.qlink6 P6T24 opens24 lay6 >>= fun _ ↦ (Lvm6.Q.qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

def preQ24 (lay : Lay) : FM NodeOut24 :=
  node6EF24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦ lift famR24 >>= fun _ ↦ pure o

def ccPre24 (o : NodeOut24) : BM (C2 × C2 × List C2) :=
  g2Zero o.tree.hd.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.tree.hd.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.tree.hd.δ.getD m z.re, z.re⟩ (o.tree.hd.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

def inpReal24 (o : NodeOut24) (lay : Lay) (z one : C2) (tv : List C2)
    (mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2) : Inp :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpD24 with
    sigB := sigBgOf lay
    comQs := regQs (regsOf24 lay .com)
    ksQs := regQs (regsOf24 lay .ks)
    svT := o.tree.en.2.2
    svS := o.sp.s
    treeX := o.tree.en.2.1
    tPt2 := []
    tRho := o.tree.hd.ρ
    spX := o.sp.pt ++ bitC z one 6 5
    rS := o.sp.r
    rhoM := o.sp.ϱm
    rhoP := o.link.shift
    lamL := o.link.kchal.drop 13
    rY := o.ty.wire.ry
    rrc := o.ty.relay.rr
    mbP := mo.1
    vs := inpD24.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.hd.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.relay.vR, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] ++
      mo.2 }

def treeClaimGs24 (I : Inp) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 7) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 24

-- Logical regions translated to the H19 columns, with lengths expressed in words.
abbrev H14 : ℕ := 131072
def moved14 : List (ℕ × ℕ × ℕ) :=
  [(16*H14,16*H14,8*H14), (24*H14,24*H14,4*H14), (28*H14,9*H14,H14),
   (29*H14,15*H14,2048), (30*H14,11*H14,H14), (31*H14,13*H14,H14),
   (32*H14,15*H14+8192,8192), (34*H14,15*H14+16384,17408)]

def movedAt (a : ℕ) : ℕ :=
  let t := moved14.find? fun e ↦ decide (e.1 ≤ a ∧ a < e.1 + e.2.2)
  match t with
  | some e => e.2.1 + (a - e.1)
  | none => 2^24

-- Test every compactly translated subclaim before accepting an export.
def aligned14 (a k : ℕ) : Bool :=
  let n := 2 ^ k
  a % n == 0 && movedAt a % n == 0 &&
    moved14.any fun e ↦ decide (e.1 ≤ a ∧ a + n ≤ e.1 + e.2.2)

-- Coefficients at the logical suffix, multiplied by the physical multilinear selector.
def pair14 (f : List C2 → Cell → BM C2) (a b k c d l : ℕ) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
  f (x.take k ++ bitC z one (a / 2^k) (24-k)) gate >>= fun r ↦
  f (x.take l ++ bitC z one (c / 2^l) (24-l)) gate >>= fun s ↦
  eqAtG z one (x.drop k) (b / 2^k) >>= fun u ↦
  eqAtG z one (x.drop l) (d / 2^l) >>= fun v ↦
  g2Mul r u z >>= fun t ↦ g2Mul s v t

def claimGs24 (I : Inp) (rp : RingPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, Lvm6.QC.ringClaimG 24 I.treeX rp.ft rp.gt] ++
  treeClaimGs24 I ++
  [Lvm6.QC.ringClaimG 24 I.spX rp.fs rp.gs, eqBitsClaimG (I.rS ++ I.rhoM) 6 5] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (movedAt (30 * H14 + 8192 * l) / 8192) 11) ++
  [pair14 (laneSumG I.lamL I.rhoP 25 (15 * 32) 5 11) (30*H14) (11*H14) 17 (31*H14) (13*H14) 17,
   laneSumG I.lamL I.rhoP 25 (6 * 64) 6 11,
   cMGG 24 17 9 7168 I.lamL I.rhoP,
   pair14 (laneSumG I.lamL (I.rhoP.take 10) 17 (17 * 2 ^ 8) 8 14)
     (34*H14) (15*H14+16384) 14 (34*H14+16384) (15*H14+32768) 10,
   pair14 (relayClaimGG 18 recOff24 I.rrc) (28*H14) (9*H14) 17 (29*H14) (15*H14) 11,
   regClaimG I.rY [(QD.sigLog, I.sigB, 15*H14)],
   regClaimG I.rY I.comQs,
   regClaimG I.rY (I.ksQs.map fun r ↦ (r.1,r.2.1,movedAt r.2.2))] ++
  (List.range 3).map fun s ↦ Lvm6.Node.MbS.mbClaimFG 24 ((mbQs I s).map fun p ↦
    (p.1, ⟨p.2.1.variableCount, movedAt p.2.1.index⟩, p.2.2))

def placeC24 {α : Type} (rt rs : α) (st : List α) : List α :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13

def ringPhaseGen24 (svT svS vs : List C2) (a : ℕ) : BM RingPhC :=
  let c := ring6Cells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    tgtG z x svS c.fs c.gs >>= fun tS ↦ Lvm6.QC.hornerG z c.lam (placeC24 tT tS vs) >>= fun v ↦
      pure (ring6Cells (a + 9) v)

def foldGF14 (z x : C2) : ℕ → List RndC → List C2 → FM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => lift (g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α) >>= fun cc ↦
      mapBF (fun u ↦ lift (g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z))) (List.range (min (2 ^ j) ((ls.length + 1) / 2))) >>=
        fun ls' ↦ foldGF14 z x j rc.tail ls'

def valAtWF14 (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : FM (C2 × List C2) :=
  lift (vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩) >>= fun ws ↦
  mapBF (fun i ↦ lift (nStep z (k.2.getD i z) (ws.getD i z))) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapBF (fun s ↦ lift (novG z one nws s)) (List.range ℓ) >>= fun novs ↦
  lift (g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z))) >>= fun d ↦
  lift (g2Mul (nws.getD κ z) d z) >>= fun hv ↦
  foldGF14 z ⟨pc, z.re⟩ ℓ rc (if zz then
    ((r.dropWhile Option.isNone).reverse.map fun t ↦ (⟨entC z.re t, z.re⟩ : C2)) else lanesC false z.re ℓ r) >>= fun fv ↦
  lift (g2Add fv hv) >>= fun o ↦ pure (o, nws)

def valsGenWF14 (zz : Bool) (h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : FM (List C2 × List (List C2)) :=
  valsPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ valAtWF14 e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

def lp14 : ℕ → LP
  | 0 => ⟨16, 7, 19, 18, 114, 6⟩
  | 1 => ⟨12, 4, 16, 9, 78, 8⟩
  | 2 => ⟨8, 4, 15, 4, 40, 8⟩
  | _ => ⟨4, 4, 13, 3, 31, 9⟩

def bOf14 (B j : ℕ) := B + [0, 2560, 4096, 5120].getD j 0

def wdOf14 (j : ℕ) : ℕ := if j = 0 then 128 else 32

def levCallF24 (I : Inp) (B j : ℕ) (gate : Cell) : FM (List RndC × TailOutC × List (List C2)) :=
  let q := lp14 j
  levelGenWF q.ℓ q.ko q.t (posGenF (bOf14 B j) q.h q.c q.kq q.t) (valsGenWF14 (j == 0) q.h q.ℓ (q.ko + 1)) 10 q.ℓ
    (P17T24.lvl j) (wdOf14 j) (P17T24.lvl (j + 1)).lv (I.aL j) gate

def ccGIF24 (I : Inp) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ringPhaseGen24 I.svT I.svS I.vs I.aRing) >>= fun rp ↦
  levCallF24 I B 0 gate >>= fun l0 ↦ levCallF24 I B 1 gate >>= fun l1 ↦ levCallF24 I B 2 gate >>= fun l2 ↦
  lift (claimGlueG rp.val l0.1 l0.2.1) >>= fun s1 ↦ lift (claimGlueG s1 l1.1 l1.2.1) >>= fun s2 ↦
  lift (claimGlueG s2 l2.1 l2.2.1) >>= fun s3 ↦
  let w0 := wBatchGF (claimGs24 I rp) rp.lam
  let w3 := glueGWF (glueGWF (glueGWF w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2) l2.1 l2.2.1 l2.2.2
  finGenF 36 31 (posGenF (bOf14 B 3) 13 9 3 31) (fun rc ↦ fvGenF 13 4 5 rc) (fpGenF 5 4) w3 10 2 5 4
    (P17T24.lvl 3) 32 (I.aL 3) s3 gate >>= fun _ ↦ pure ()

def ccGoF24 (o : NodeOut24) (lay : Lay) (tabs : List Lvm.M3.Tab) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPre24 o) >>= fun pr ↦
  lift (Lvm6.Node.MbC.mbPreG tabs o.ty.mb.alphas o.ty.mb.beta o.ty.mb.point o.ty.mb.values gate) >>= fun mo ↦
    ccGIF24 (inpReal24 o lay pr.1 pr.2.1 pr.2.2 mo) B gate

open Lvm6.Node.Mb in

def capRegs24 : List (ℕ × ℕ) := opens24.map fun o => (Lvm6.Q.eLane6 P6T24 o.ce + 1 + o.co / 8, o.h - o.path)

open Lvm6.Node.Mb in

def seedBlocks24 : List ℕ :=
  (capRegs24.flatMap fun c => (List.range ((c.1 + 4 * 2 ^ c.2 - 1) / 2 ^ mbBlk6 + 1 - c.1 / 2 ^ mbBlk6)).map
    fun i => c.1 / 2 ^ mbBlk6 + i).eraseDups

def capTaus24 : List ℕ := opens24.flatMap fun o => (Lvm.QLink.pchunks o.t).flatMap fun c => List.replicate 4 c.2

def streamIdx24 (w : ℕ) : ℕ := w + recOff24

open Lvm6.Node.Mb in

def seedArr24 (P : MbPar) (i q : ℕ) : Lvm.M3.InArr :=
  ⟨.K, mbBlk6, P.sb + 2 ^ mbBlk6 * q, 1, [(false, streamIdx24 (2 ^ mbBlk6 * q))], (false, fin6 P i), none⟩

open Lvm6.Node.Mb in

def mbTOf24 (P : MbPar) (wa wv : ℕ → ℕ) : List Lvm.M3.Tab :=
  seedBlocks24.zipIdx.map (fun x => (seedArr24 P x.2 x.1).tab) ++
    capTaus24.zipIdx.map fun x =>
      Lvm.QTyped.readTab x.1 (alignW P x.1 (wa x.2)) (alignW P x.1 (wv x.2)) (cnt6 P x.2)

open Lvm6.Node.Mb in

def mbTLF24 (P : MbPar) (Q : Lvm.Loop.Program) (lay : Lay) : List Lvm.M3.Tab :=
  let cw := wordsOf P (capCellsF Q) lay
  mbTOf24 P (fun k => (cw.getD k (0, 0)).1) (fun k => (cw.getD k (0, 0)).2)

open Lvm6.Node.Mb in

def minibusLines24 (P : MbPar) (Q : Lvm.Loop.Program) (lay : Lay) : List String :=
  let cw := wordsOf P (capCellsF Q) lay
  (seedBlocks24.zipIdx.map fun x =>
    let a := seedArr24 P x.2 x.1
    s!"1 {a.base} {a.stride} {a.τ} {streamIdx24 (2 ^ mbBlk6 * x.1)} {fin6 P x.2}") ++
  (capTaus24.zipIdx.map fun x =>
    s!"1 {x.1} {alignW P x.1 (cw.getD x.2 (0, 0)).1} {alignW P x.1 (cw.getD x.2 (0, 0)).2} {cnt6 P x.2}")

def nDraws24 (k : ℕ) : ℕ :=
  ((opens24.getD k default).t + (opens24.getD k default).per - 1) / (opens24.getD k default).per

def usedBits24 (k : ℕ) : ℕ := (opens24.getD k default).per * (opens24.getD k default).h

def posOut24 (k q n : ℕ) : ℕ :=
  let o := opens24.getD k default
  if n < usedBits24 k then Lvm6.Q.bitBase6 opens24 lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
  else lay6.bb + 6144 + 512 * k + q * (128 - usedBits24 k) + (n - usedBits24 k)

open Lvm.BitsTab in

def posSpec24 (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDraws24 k) + 1, nDraws24 k, (List.range 64).map Lvm.Bits.BOut.bit, true,
    fun q ↦ sbC + Lvm6.Q.ansLane6 P6T24 ((opens24.getD k default).pd0 + q) + l,
    fun z q ↦ posOut24 k q (64 * l + z), noPl, 0, by intros; omega⟩

open Lvm.BitsTab in
def posSpecs24 : List BSpec := (List.range opens24.length).flatMap fun k ↦ [posSpec24 k 0, posSpec24 k 1]

open Lvm.BitsTab Lvm.QSig in

def bitsSpecsS24 (so : SigOut × WalkC) : List BSpec :=
  (Lvm.SigBits.sigSpecs sigI so.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys so.2.pa (fun _ ↦ noPl)) ++ posSpecs24

open Lvm.BitsTab Lvm.QSig in

def bitsRowsS24 (so : SigOut × WalkC) : List (BSpec × ℕ) :=
  (bitsSpecsS24 so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

def progMbT24 (lay : Lay) : Lvm.Loop.Program × List Lvm.M3.Tab :=
  let r := preQ24 lay st0Q
  let T := mbTLF24 (mbPar24 lay) (progOfSt r.2) lay
  (progOfSt (ccGoF24 r.1 lay T ccbC gateC r.2).2, T)

def inpAudit (lay : Lay) : Inp :=
  let r := preQ24 lay st0Q
  let T := mbTLF24 (mbPar24 lay) (progOfSt r.2) lay
  let o := r.1
  let p1 := (lift (ccPre24 o)) r.2
  let p2 := (lift (Lvm6.Node.MbC.mbPreG T o.ty.mb.alphas o.ty.mb.beta o.ty.mb.point o.ty.mb.values gateC)) p1.2
  inpReal24 o lay p1.1.1 p1.1.2.1 p1.1.2.2 p2.1

def preSF24 (lay : Lay) : FM Unit :=
  node6EF24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun _ ↦ lift (Lvm6.Q.qlink6 P6T24 opens24 lay6)

def pSF24 (lay : Lay) (p : Ptr) : Ptr := (preSF24 lay ⟨p, #[], []⟩).2.p

def powAns24 : List (ℕ × ℕ) := powAnsOf P6T24

open Lvm.QSig Lvm6.Node.Dep in

def soOf24 (lay : Lay) : Lvm.QSig.SigOut × Lvm.QSig.WalkC := (Lvm6.Q.qsig6 sigI sigIl sbC (pSF24 lay ⟨nK, 0⟩)).1

def cstOf6T24 : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F P6T24 lay6)]

def auxOf6T24 (so : Lvm.QSig.SigOut × Lvm.QSig.WalkC) (base : ℕ → ℕ) : List Lvm.Typed.ABlk :=
  ((List.range powAns24.length).map fun k ↦ Lvm.Q2.powBlk (powAns24.getD k (0, 0)).2 (base k) (powAns24.getD k (0, 0)).1) ++
    ((bitsRowsS24 so).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powAns24.length + 2 * i)) r.2, outBlk6 r.1 (base (powAns24.length + 2 * i)) r.2]

def auxOf6FT24 (so : Lvm.QSig.SigOut × Lvm.QSig.WalkC) (base : ℕ → ℕ) : List Lvm.Typed.ABlk :=
  ((List.range powAns24.length).map fun k ↦ Lvm.Q2.powBlk (powAns24.getD k (0, 0)).2 (base k) (powAns24.getD k (0, 0)).1) ++
    ((bitsRowsS24 so).zipIdx).flatMap fun (r, i) ↦
      [⟨0, boolRowsF (base (powAns24.length + 2 * i))⟩, ⟨0, outRowsL r.1 (base (powAns24.length + 2 * i)) r.2⟩]

end Lvm6.Node.R14
