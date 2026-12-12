/-
R10 (CryptoOps RECURSION): the T24 node program (S1-b, S1-c, S1-d), executable definitions only.

The parent is PR #46's deployed node program (`Lvm6.Node.Ti.progMbQ`, unchanged in #50, #77, #78). Every
definition below is a copy of a parent definition with exactly the T24 changes, listed here:

  * child shape and plan: `P17T24` (18 lanes, a 144-byte level-0 leaf, `qS` 4,575), `sched6T24`, `planT24`,
    `opensT24` (R8 `T24Sched`, verbatim);
  * stream lanes: `partLane24`, `aTree24`, `aSp24`, `aLink24`, `aTy24`, `lanesD24`, the item indices `i*24`
    (the parent's on `sched6 P17`/`planOf P17`);
  * tree: R9's T24 gadget `R9T24.treeG24` (`idRC`, the parent's input end), validated in R9 against R4's Rust
    verifier and the upstream specification;
  * KS link: `B` 4,159 (the T24 child's trace rows), `K₁, K₂` 7,567, 8,032 unchanged (key-leaf rows; R4's Rust);
  * KS alias targets `ksT24`: `Y` slot 15, `X` slot 17, the digest row `B − 1` (the parent's `ksT`);
  * Q_link: `qlink6` on the T24 plan and openings (the parent's `qlink6 P6 opensP17 lay6`);
  * CC: the stacked claims without the middle state (52, the parent's 53: tree claim 2 `c_out` at `(u, ρ, ϱm)`
    removed), so `vs` without `c_out` and `treeClaimGs24` with the 8 wiring and 4 root claims;
  * 18-lane placement (R4's map, `slot24`): `C_rec` slot 33 → 14, SP 34–35 → 12–13 (`bits(17, 5)` → `bits(6, 5)`),
    `C_main` com 36–39 → 8–11, Y 40 → 15, counts 41 → 16, X 42 → 17, applied to `regTgt` (com), `mbPar6`, the
    sponge and link claims' slot literals, `cMG`'s slot, and the relay and `σ′` claims' window;
  * WHIR level 0: `P17T24.lvl 0` (144-byte leaf; the other levels are `P17`'s).

Nothing else differs. In particular the signature walk (`qsig6 sigI sigIl sbC`), `σ_leaf` copy, the typed phases
(`ty6`), the sponge caller (`spG6F`), the mini-bus walk and the level parameters `lp` are the parent's.

Model-assisted (claude-opus-5-5) development code, not a certificate: the parent's `Rep`/`Har` theorems for these
definitions are G3 obligations (`OBLIGATIONS.md`).
-/
import T24Core
import Lvm6NodeTiQ
import Lvm6QLinkP17

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lvm6.Node.T24

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm6 Lvm6.QK Lvm6.QC Lvm6.QD
open Lvm6.Node Lvm6.Node.Dep Lvm6.BF Lvm6.Node.Mb Lvm6.Node.Ti
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## 1. The T24 child (R8 `T24Sched`, verbatim) -/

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
  { Lvm6.P17 with lanes := 18, levels := ⟨20, 7, 144, 117, 6, 10, 16, 14⟩ :: Lvm6.P17.levels.drop 1, qS := 4575, piLen := 244472 }

def itsT24 (sh : Lvm6.Shape) : List Lvm6.Q.It := (sched6T24 sh).flatMap (Lvm6.Q.itOfs (Lvm6.Q.lvOf sh))

def planT24 (sh : Lvm6.Shape) : List Lvm6.Q.PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, seedLen sh⟩ :: (Lvm6.Q.walk (Lvm6.Q.lvOf sh) Lvm6.Q.w06 (itsT24 sh)).1

def opensT24 (sh : Lvm6.Shape) : List Lvm6.Q.Open6Q := Lvm6.Q.opens6 (Lvm6.Q.lvOf sh) (itsT24 sh)

/-- The T24 child's plan (the parent's `P6 = planOf P17`). -/
def P6T24 : List Lvm6.Q.PE6 := planT24 P17T24

/-- The T24 child's openings (the parent's `opensP17`). -/
def opens24 : List Lvm6.Q.Open6Q := opensT24 P17T24

/-- The T24 child's KS-link constants: `B` = the T24 child's trace-digest rows, 4,159 (`⌊L/136⌋ + 1`; R4
`P17S_T24_TRACE_ROWS`; the parent's 4,020). The key-leaf rows `K₁ = SPLIT + 399`, `K₂ = SPLIT + 864` (`SPLIT` = 7,168;
R4 `r3sponge::witness::KEY_LEAVES`) do not depend on the child's trace and stay 7,567 and 8,032. (R9's size runs
used 7,706 and 8,171, a shift by `B`'s +139 that R10 corrects; R9 measured the layouts identical either way.) -/
def lkB : ℕ := 4159
def lkK1 : ℕ := 7567
def lkK2 : ℕ := 8032

/-! ## 2. Stream lanes on the T24 schedule -/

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

/-- `mkInp` on the T24 geometry: the fields `inpReal24` keeps (`aRing`, `aLev`, `z₀`, `y₀`, the bus draws and
scalars); every other field is overwritten by `inpReal24`. -/
def inpD24 : Inp :=
  let G := geo24
  { inpD with
    aRing := laneAt G iR24
    aLev := (List.range 5).map fun j ↦ laneAt G (iLev24 j)
    z0 := drawsIn G 2 4
    y0 := scalarsAt G 4
    busD := drawsIn G iBus24 iR24
    busS := scalarsIn G iBus24 iR24 }

/-! ## 3. The 18-lane placement (R4's slot map) -/

def slot24 (s : ℕ) : ℕ :=
  if s < 8 then s else if s = 33 then 14 else if s = 34 then 12 else if s = 35 then 13
  else if 36 ≤ s ∧ s ≤ 39 then s - 28 else if s = 40 then 15 else if s = 41 then 16 else if s = 42 then 17
  else 64 + s

def reloc24 (w : ℕ) : ℕ := slot24 (w / 2 ^ 18) * 2 ^ 18 + w % 2 ^ 18

/-- `C_rec`'s offset: slot 14 (the parent's `Ty.recOff = 33·2^18`). -/
def recOff24 : ℕ := 14 * 2 ^ 18

/-- **The T24 `KS` alias targets** (the parent's `ksT = ⟨40·2^18, 42·2^18, 2^13, 2^10, 7168, 7680, 4019⟩`): `Y` in
slot 15, `X` in slot 17 (R4's map), the trace digest's row `B − 1 = 4,158`; the lane strides and the key-leaf row
windows (`SPLIT`, `SPLIT + 512`) unchanged. -/
def ksT24 : Lvm6.KSP.KSTgt := ⟨15 * 2 ^ 18, 17 * 2 ^ 18, 2 ^ 13, 2 ^ 10, 7168, 7680, lkB - 1⟩

def ksP24 : Lvm6.KSP.KSParams := ksT24.params ksCD

def ksWOf24 (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP24 lay

def ksTgt24 (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksP24 lay r

/-- `regTgt` at the 18-lane placement: `com` at slots 8–11 (`2·2^20 + y`, the parent's `9·2^20 + y`, slots 36–39),
`KS` by `ksT24`; `σ′`'s and `S_flat`'s `C_rec`-relative targets unchanged. -/
def regTgt24 (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => reloc24 (regTgt lay r)
  | .ks => ksTgt24 lay r
  | _ => regTgt lay r

def regsOf24 (lay : Lay) (s : YSrc) : List (YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt24 lay r)

def tiOf24 (lay : Lay) : Lvm6.Ty.TInst6 := { tiOf lay with ksW := ksWOf24 lay }

/-- The mini-bus's parameters: the count words in slot 16 (the parent's 41), the targets `regTgt24`. -/
def mbPar24 (lay : Lay) : Lvm6.Node.Mb.MbPar := ⟨sbC, Ty.L6.nuMain, 16 * 2 ^ 18, regTgt24 lay⟩

/-! ## 4. The node's families -/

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

/-! ## 5. CC without the middle state -/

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

/-- Tree claims 2–13 (the parent's 3–14): the 8 wiring claims at `ρ ‖ 0 ‖ bits(m, 6)` and the 4 root claims. -/
def treeClaimGs24 (I : Inp) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 7) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 24

/-- **The level-0 claims' weight gadgets** (52): 0, ring 1, tree 2–13, ring 14, 15–51, at the 18-lane placement:
the parent's `claimGs` at the T24 placement. The two lane-sum claims at relocated blocks take a smaller split
`m` (`laneSumG … N t m n`): `laneClaim_ok` needs `t % 2^m = 0` and `N ≤ 2^m`, and the weight it proves does not
depend on `m`. The parent's `(40·32, m 6)` and `(42·2^8, m 9)` are aligned; at T24 `15·32 = 480` and
`17·2^8 = 4352` are not aligned at 6 and 9, so the gadget computed the weight of blocks `448 + ℓ`/`4096 + ℓ`.
Chosen: the largest `m` ≤ the parent's with both conditions, `5` and `8`. Found by R10's per-claim weight
comparison against `F24N` on an honest T24 child (50/52 equal before, claims 41 and 44 differing). -/
def claimGs24 (I : Inp) (rp : RingPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, Lvm6.QC.ringClaimG 24 I.treeX rp.ft rp.gt] ++
  treeClaimGs24 I ++
  [Lvm6.QC.ringClaimG 24 I.spX rp.fs rp.gs, eqBitsClaimG (I.rS ++ I.rhoM) 6 5] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (15 * 32 + l) 11) ++
  [laneSumG I.lamL I.rhoP 25 (15 * 32) 5 11,
   laneSumG I.lamL I.rhoP 25 (6 * 64) 6 11,
   cMGG 24 18 14 7168 I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 (17 * 2 ^ 8) 8 14,
   relayClaimGG 18 recOff24 I.rrc,
   sigClaimGG 18 recOff24 QD.sigLog QD.sB I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs] ++
  (List.range 3).map fun s ↦ Lvm6.Node.MbS.mbClaimFG 24 (mbQs I s)

/-- `placeC` with the T24 tree's **12** column claims (the parent's 13: `Lvm6QCRing6.placeC` takes 13, drops 14):
the ring phase's batched value must place the sponge's ring target at claim 14, where `claimGs24` places its weight
and V1's `T24V.placeRingF24` its claim. Found on the first T24 node step (R10 Gate B correctness run): the
T24 prover's typed witness failed exactly the final level's gated check (`fin·w − s`, slot 256747), every earlier
row holding. A literal, so the plan cone (plan-derived data only) could not see it. -/
def placeC24 {α : Type} (rt rs : α) (st : List α) : List α :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13

/-- `ringPhaseGen` with `placeC24` (cells, layout and gadgets otherwise the parent's). -/
def ringPhaseGen24 (svT svS vs : List C2) (a : ℕ) : BM RingPhC :=
  let c := ring6Cells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    tgtG z x svS c.fs c.gs >>= fun tS ↦ Lvm6.QC.hornerG z c.lam (placeC24 tT tS vs) >>= fun v ↦
      pure (ring6Cells (a + 9) v)

def levCallF24 (I : Inp) (B j : ℕ) (gate : Cell) : FM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenWF q.ℓ q.ko q.t (posGenF (bOf B j) q.h q.c q.kq q.t) (valsGenWF (j == 0) q.h q.ℓ (q.ko + 1)) 10 q.ℓ
    (P17T24.lvl j) (wdOf j) (P17T24.lvl (j + 1)).lv (I.aL j) gate

def ccGIF24 (I : Inp) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ringPhaseGen24 I.svT I.svS I.vs I.aRing) >>= fun rp ↦
  levCallF24 I B 0 gate >>= fun l0 ↦ levCallF24 I B 1 gate >>= fun l1 ↦ levCallF24 I B 2 gate >>= fun l2 ↦
  levCallF24 I B 3 gate >>= fun l3 ↦
  lift (claimGlueG rp.val l0.1 l0.2.1) >>= fun s1 ↦ lift (claimGlueG s1 l1.1 l1.2.1) >>= fun s2 ↦
  lift (claimGlueG s2 l2.1 l2.2.1) >>= fun s3 ↦ lift (claimGlueG s3 l3.1 l3.2.1) >>= fun s4 ↦
  let w0 := wBatchGF (claimGs24 I rp) rp.lam
  let w4 := glueGWF (glueGWF (glueGWF (glueGWF w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2) l2.1 l2.2.1 l2.2.2)
    l3.1 l3.2.1 l3.2.2
  finGenF 8 29 (posGenF (bOf B 4) 12 10 2 29) (fun rc ↦ fvGenF 12 4 2 rc) (fpGenF 2 4) w4 10 2 2 4
    (P17T24.lvl 4) 32 (I.aL 4) s4 gate >>= fun _ ↦ pure ()

def ccGoF24 (o : NodeOut24) (lay : Lay) (tabs : List Lvm.M3.Tab) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPre24 o) >>= fun pr ↦
  lift (Lvm6.Node.MbC.mbPreG tabs o.ty.mb.alphas o.ty.mb.beta o.ty.mb.point o.ty.mb.values gate) >>= fun mo ↦
    ccGIF24 (inpReal24 o lay pr.1 pr.2.1 pr.2.2 mo) B gate

/-! ## 5b. Plan-derived tables at the T24 plan

Found by R10's plan cone (`tools/defcone_plan.py`: every executable declaration reaching the parent child plan
`Lvm6.P17` through `P6 = planOf P17` or `opensP17`): two families compute stream positions from the PARENT plan and
must be re-derived at `P6T24`/`opens24`, whose entries after the tree batch sit 305 plan entries later.

  * the mini-bus seeds (`Lvm6NodeMbT.capRegs6`/`seedBlocks6`: the stream blocks holding the openings' Merkle caps,
    `eLane6 P6 o.ce + 1 + o.co / 8`) and reads (`capTaus6`);
  * the `BITS` position classes (`Lvm6NodeBits.posSpec6`: the answer word `sbC + ansLane6 P6 (pd0 + q) + l` each
    position draw's bits decompose);
  * the seed arrays' stream column (`seedArr6`: `QD.streamIdx`, the parent's stream slot 33; T24's is slot 14);
  * the ring phase's claim placement (`placeC`: 13 tree column claims; T24 has 12): `placeC24`, `ringPhaseGen24`.

The definitions are the parent's, word for word, with `P6T24`/`opens24` for `P6`/`opensP17`. -/

open Lvm6.Node.Mb in
/-- The cap regions of the T24 openings (`capRegs6`). -/
def capRegs24 : List (ℕ × ℕ) := opens24.map fun o => (Lvm6.Q.eLane6 P6T24 o.ce + 1 + o.co / 8, o.h - o.path)

open Lvm6.Node.Mb in
/-- The seeded stream blocks (`seedBlocks6`). -/
def seedBlocks24 : List ℕ :=
  (capRegs24.flatMap fun c => (List.range ((c.1 + 4 * 2 ^ c.2 - 1) / 2 ^ mbBlk6 + 1 - c.1 / 2 ^ mbBlk6)).map
    fun i => c.1 / 2 ^ mbBlk6 + i).eraseDups

/-- The read tables' log-heights (`capTaus6`). -/
def capTaus24 : List ℕ := opens24.flatMap fun o => (Lvm.QLink.pchunks o.t).flatMap fun c => List.replicate 4 c.2

/-- The T24 stream's stack index (the parent's `QD.streamIdx w = w + 2^18·recSlot`, `recSlot` 33): slot 14,
`recOff24`. Found by the T24 prover's own static check (`r3mb::tables::check_static`: every committed mini-bus
column lies in the 18 committed lanes) on the first export, after the plan cone. -/
def streamIdx24 (w : ℕ) : ℕ := w + recOff24

open Lvm6.Node.Mb in
/-- **Seed array `i`** over block `q` at the T24 stream (`seedArr6` with `streamIdx24`). -/
def seedArr24 (P : MbPar) (i q : ℕ) : Lvm.M3.InArr :=
  ⟨.K, mbBlk6, P.sb + 2 ^ mbBlk6 * q, 1, [(false, streamIdx24 (2 ^ mbBlk6 * q))], (false, fin6 P i), none⟩

open Lvm6.Node.Mb in
/-- **The T24 mini-bus tables** (`mbTOf6` with `seedBlocks24`, `seedArr24`, `capTaus24`). -/
def mbTOf24 (P : MbPar) (wa wv : ℕ → ℕ) : List Lvm.M3.Tab :=
  seedBlocks24.zipIdx.map (fun x => (seedArr24 P x.2 x.1).tab) ++
    capTaus24.zipIdx.map fun x =>
      Lvm.QTyped.readTab x.1 (alignW P x.1 (wa x.2)) (alignW P x.1 (wv x.2)) (cnt6 P x.2)

open Lvm6.Node.Mb in
/-- **The T24 deployed mini-bus tables of a program and its layout** (`mbTLF`). -/
def mbTLF24 (P : MbPar) (Q : Lvm.Loop.Program) (lay : Lay) : List Lvm.M3.Tab :=
  let cw := wordsOf P (capCellsF Q) lay
  mbTOf24 P (fun k => (cw.getD k (0, 0)).1) (fun k => (cw.getD k (0, 0)).2)

open Lvm6.Node.Mb in
/-- The exporter's `MINIBUS` lines (`minibusLines`) for the T24 seeds and reads. -/
def minibusLines24 (P : MbPar) (Q : Lvm.Loop.Program) (lay : Lay) : List String :=
  let cw := wordsOf P (capCellsF Q) lay
  (seedBlocks24.zipIdx.map fun x =>
    let a := seedArr24 P x.2 x.1
    s!"1 {a.base} {a.stride} {a.τ} {streamIdx24 (2 ^ mbBlk6 * x.1)} {fin6 P x.2}") ++
  (capTaus24.zipIdx.map fun x =>
    s!"1 {x.1} {alignW P x.1 (cw.getD x.2 (0, 0)).1} {alignW P x.1 (cw.getD x.2 (0, 0)).2} {cnt6 P x.2}")

/-- The draws of T24 opening `k`'s position group (`nDraws`). -/
def nDraws24 (k : ℕ) : ℕ :=
  ((opens24.getD k default).t + (opens24.getD k default).per - 1) / (opens24.getD k default).per

/-- Answer bits opening `k`'s positions use per draw (`usedBits`). -/
def usedBits24 (k : ℕ) : ℕ := (opens24.getD k default).per * (opens24.getD k default).h

/-- Answer bit `n` of draw `q` of T24 opening `k`: `Q_link`'s position-bit cell, or scratch (`posOut`). -/
def posOut24 (k q n : ℕ) : ℕ :=
  let o := opens24.getD k default
  if n < usedBits24 k then Lvm6.Q.bitBase6 opens24 lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
  else lay6.bb + 6144 + 256 * k + q * (128 - usedBits24 k) + (n - usedBits24 k)

open Lvm.BitsTab in
/-- **`Q_link`'s position bits at the T24 plan** (`posSpec6`): the answer word of draw `q` is the T24 stream's. -/
def posSpec24 (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDraws24 k) + 1, nDraws24 k, (List.range 64).map Lvm.Bits.BOut.bit, true,
    fun q ↦ sbC + Lvm6.Q.ansLane6 P6T24 ((opens24.getD k default).pd0 + q) + l,
    fun z q ↦ posOut24 k q (64 * l + z), noPl, 0, by intros; omega⟩

open Lvm.BitsTab in
def posSpecs24 : List BSpec := (List.range opens24.length).flatMap fun k ↦ [posSpec24 k 0, posSpec24 k 1]

open Lvm.BitsTab Lvm.QSig in
/-- The `BITS` classes from `Q_sig`'s outputs (`bitsSpecsS`, with the T24 position classes). -/
def bitsSpecsS24 (so : SigOut × WalkC) : List BSpec :=
  (Lvm.SigBits.sigSpecs sigI so.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys so.2.pa (fun _ ↦ noPl)) ++ posSpecs24

open Lvm.BitsTab Lvm.QSig in
/-- The `BITS` rows `(S, x)` in order (`bitsRowsS`). -/
def bitsRowsS24 (so : SigOut × WalkC) : List (BSpec × ℕ) :=
  (bitsSpecsS24 so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

/-! ## 6. The T24 node program -/

/-- **The T24 node program and its mini-bus tables** (the parent's `progMbQ`). -/
def progMbT24 (lay : Lay) : Lvm.Loop.Program × List Lvm.M3.Tab :=
  let r := preQ24 lay st0Q
  let T := mbTLF24 (mbPar24 lay) (progOfSt r.2) lay
  (progOfSt (ccGoF24 r.1 lay T ccbC gateC r.2).2, T)

/-- Diagnostics (R10 Gate B debugging): the CC inputs' cells as `ccGoF24` allocates them: the 50 non-ring claim
values `vs`, the slices `svT`/`svS`, the ring phase's `λ` and batched value. -/
def ccCellsDiag (lay : Lay) : List (String × C2) :=
  let r := preQ24 lay st0Q
  let T := mbTLF24 (mbPar24 lay) (progOfSt r.2) lay
  let o := r.1
  let p1 := (lift (ccPre24 o)) r.2
  let p2 := (lift (Lvm6.Node.MbC.mbPreG T o.ty.mb.alphas o.ty.mb.beta o.ty.mb.point o.ty.mb.values gateC)) p1.2
  let I := inpReal24 o lay p1.1.1 p1.1.2.1 p1.1.2.2 p2.1
  let p3 := (lift (ringPhaseGen24 I.svT I.svS I.vs I.aRing)) p2.2
  let l0 := levCallF24 I ccbC 0 gateC p3.2
  let l1 := levCallF24 I ccbC 1 gateC l0.2
  let l2 := levCallF24 I ccbC 2 gateC l1.2
  let l3 := levCallF24 I ccbC 3 gateC l2.2
  let s1 := (lift (claimGlueG p3.1.val l0.1.1 l0.1.2.1)) l3.2
  let s2 := (lift (claimGlueG s1.1 l1.1.1 l1.1.2.1)) s1.2
  let s3 := (lift (claimGlueG s2.1 l2.1.1 l2.1.2.1)) s2.2
  let s4 := (lift (claimGlueG s3.1 l3.1.1 l3.1.2.1)) s3.2
  [("s1", s1.1), ("s2", s2.1), ("s3", s3.1), ("s4", s4.1)] ++
  (I.treeX.zipIdx.map fun (c, i) ↦ (s!"treeX {i}", c)) ++ (I.spX.zipIdx.map fun (c, i) ↦ (s!"spX {i}", c)) ++
  (I.tRho.zipIdx.map fun (c, i) ↦ (s!"tRho {i}", c)) ++
  (I.vs.zipIdx.map fun (c, i) ↦ (s!"vs {i}", c)) ++ [("lam", p3.1.lam), ("val", p3.1.val)] ++
    (I.svT.zipIdx.map fun (c, i) ↦ (s!"svT {i}", c)) ++ (I.svS.zipIdx.map fun (c, i) ↦ (s!"svS {i}", c))

/-- The program before CC (the families), for the pointer `Q_sig` starts at (the parent's `preSF`/`pSF`). -/
def preSF24 (lay : Lay) : FM Unit :=
  node6EF24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun _ ↦ lift (Lvm6.Q.qlink6 P6T24 opens24 lay6)

def pSF24 (lay : Lay) (p : Ptr) : Ptr := (preSF24 lay ⟨p, #[], []⟩).2.p

/-- The PoW answers of the T24 plan (the parent's `powAns = powAnsOf P6`). -/
def powAns24 : List (ℕ × ℕ) := powAnsOf P6T24

/-! ## 7. The layout's program-dependent data (the parent's `cstOf6`, `auxOf6`, `auxOf6F`, `Q_sig`'s outputs) -/

open Lvm.QSig Lvm6.Node.Dep in
/-- `Q_sig`'s outputs (the `BITS` rows' cells) on layout `lay`, from the T24 pointer. -/
def soOf24 (lay : Lay) : Lvm.QSig.SigOut × Lvm.QSig.WalkC := (Lvm6.Q.qsig6 sigI sigIl sbC (pSF24 lay ⟨nK, 0⟩)).1

/-- The constants: the zero word and the T24 plan's `QLT` table (the parent's `cstOf6`). -/
def cstOf6T24 : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F P6T24 lay6)]

def auxOf6T24 (so : Lvm.QSig.SigOut × Lvm.QSig.WalkC) (base : ℕ → ℕ) : List Lvm.Typed.ABlk :=
  ((List.range powAns24.length).map fun k ↦ Lvm.Q2.powBlk (powAns24.getD k (0, 0)).2 (base k) (powAns24.getD k (0, 0)).1) ++
    ((bitsRowsS24 so).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powAns24.length + 2 * i)) r.2, outBlk6 r.1 (base (powAns24.length + 2 * i)) r.2]

def auxOf6FT24 (so : Lvm.QSig.SigOut × Lvm.QSig.WalkC) (base : ℕ → ℕ) : List Lvm.Typed.ABlk :=
  ((List.range powAns24.length).map fun k ↦ Lvm.Q2.powBlk (powAns24.getD k (0, 0)).2 (base k) (powAns24.getD k (0, 0)).1) ++
    ((bitsRowsS24 so).zipIdx).flatMap fun (r, i) ↦
      [⟨0, boolRowsF (base (powAns24.length + 2 * i))⟩, ⟨0, outRowsL r.1 (base (powAns24.length + 2 * i)) r.2⟩]

end Lvm6.Node.T24
