-- New for lvm6 (WP NODE3, item 7). The deployed node circuit's definition in Lean: the cell bases, `Q_link`'s
-- and `Q_sig`'s layouts, CC's generator at `P18` (`ccG`, with LAY5's aligned position-bit blocks `bOf`) and the
-- five families in program order (`famQ6`). Until now these lived only in LAY's exporter (`exportN.tpl`).
import Lvm6NodeQ
import Lvm6QRideTop
import Lvm6QRideHTop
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
import Lvm6PQ2Params17
import Lvm6QCFrob6
import Lvm6QCL1PQ2
import Lvm6QCPQ2
import Lvm6QRideEVDef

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

def sbC : ℕ := 0
def pbC : ℕ := 2 ^ 19
def sgC : ℕ := 2 ^ 19 + 2 ^ 11
def ksC : ℕ := 2 ^ 20
def xsC : ℕ := ksC
def ysC : ℕ := ksC + 2 ^ 15
def mdC : ℕ := ksC + 2 ^ 15 + 2 ^ 13
def zC : ℕ := 2 ^ 20 + 2 ^ 18
def X0 : ℕ := 2 ^ 20 + 2 ^ 18 + 2 ^ 16
def qtC : ℕ := X0
def bbC : ℕ := X0 + 2 ^ 13
def obC : ℕ := X0 + 2 * 2 ^ 13
def olC : ℕ := X0 + 3 * 2 ^ 13
def dstC : ℕ := X0 + 4 * 2 ^ 13
def hdC : ℕ := X0 + 4 * 2 ^ 13 + 2 ^ 11
/-- CC's `posGen` bit cells (`128` per draw, levels 0–4: `128·38` cells), its own committed region. -/
def ccbC : ℕ := X0 + 5 * 2 ^ 13
def nK : ℕ := X0 + 6 * 2 ^ 13

/-! ### The `KS` alias parameters (WP KSA, RV4 B2; `Lvm6KSParams`, guarded by `Lvm6NodeKS.ksAliasB`) -/

/-- **The deployed `C_main` targets** (`place17`, `M = 22`): `Y` at `2^21 + 128·2^12` (`2^12` words a lane), `X` at
`2^21 + 104·2^12` (`2^10` a lane); `ys` from row 3072, `ysl` from row 3584, `md` at row 2883 (`B - 1`, stage 2's `B = 2,884`). -/
def ksT : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 128 * 2 ^ 12, 2 ^ 21 + 104 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 3072, 3584, 2964⟩
/-- **The deployed alias cells**: `xs` 17 lanes × 912 rows (`2^10` a lane), `ys` 4 × 449 (`2^10`), `ysl` 4 × 400
(`2^9`, from `ysC + 4·2^10`), `md` 4 single words. -/
def ksCD : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 10, mdC, 17, 912, 10, 4, 449, 10, 400, 9⟩
def ksXs : Lvm6.KSP.KSFam := ksT.xFam ksCD
def ksYs : Lvm6.KSP.KSFam := ksT.yFam ksCD
def ksYsl : Lvm6.KSP.KSFam := ksT.ylFam ksCD
def ksMd : Lvm6.KSP.KSFam := ksT.mdFam ksCD
/-- **The deployed `KS` alias parameters.** -/
def ksP : Lvm6.KSP.KSParams := ksT.params ksCD

/-- **The instance meets the interface** (lanes, rows, aligned targets, disjoint windows). -/
theorem ksP_ok : ksP.Ok := by decide

/-- **The deployed `KS` word map.** -/
def ksWOf (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP lay

/-- **A `KS` region's target base** (claim 49's `regTgt`, the blob's `TYPED` offset). -/
def ksTgt (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksP lay r

/-- **A region's `C_main`/`C_rec` target base** (the blob's `TYPED` offset; CC's claims 48, 49): `com` words at
`3·2^20 + y` (half-slots 24–31), `σ′` at `QD.sB = 31·2^11`, `KS` per KSA's `ksTgt` (one target base per lane region). -/
def regTgt (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgt lay r
  | _ => 0

/-- **The region-affine word map**: a word in a region `r` of source `s` maps to `tgt r + (y - r.base)`. -/
def regW6 (tgt : YReg → ℕ) (lay : Lay) (s : YSrc) (y : ℕ) : ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC

/-! ## Stream lanes of `sched6 P18` (NODE's `laneWalk`, recording the lane at every item) -/

/-- The lane `a` at every item (as `Lvm6.Node.laneWalk`: resynchronised after each opening). -/
def walkA (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ => walkA L its lens (layEnd [it] a) off
      | .K _ => walkA L its lens (layEnd [it] a) off
      | .cap _ => walkA L its lens (layEnd [it] a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkA L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := V.queriesI L it
        walkA L its (lens.drop n) (layEnd [it] a) (off + Lvm.QLink.slenS (lens.take n)))

/-- The stream lanes of `sched6 P17` (the node's shape; the name is kept until C1's rename). -/
def lanesD : Array ℕ :=
  (walkA P17.levs (sched6 P17) ((Lvm6.Q.lens6 Lvm6.Node.P6).drop 2)
    (Lvm6.Q.bOff6 Lvm6.Node.P6 2 / 8 + 5) (Lvm6.Q.bOff6 Lvm6.Node.P6 2)).toArray


/-- The schedule's items and their lanes, computed once and passed around. -/
structure Geo where
  ln : Array ℕ
  it : Array V.Item

def laneAt (G : Geo) (i : ℕ) : ℕ := G.ln.getD i 0
def itAt (G : Geo) (i : ℕ) : V.Item := G.it.getD i default

/-- The answer cells of the draws of item `i` (`layItems`' geometry). -/
def drawsAt (G : Geo) (i : ℕ) : List C2 :=
  let a := laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

/-- The scalar cells of item `i` (`E n`). -/
def scalarsAt (G : Geo) (i : ℕ) : List C2 :=
  match itAt G i with
  | .E n => (List.range n).map fun j ↦ ld2 (laneAt G i + 2 * j)
  | _ => []

def drawsIn (G : Geo) (lo hi : ℕ) : List C2 := (List.range (hi - lo)).flatMap fun d ↦ drawsAt G (lo + d)
def scalarsIn (G : Geo) (lo hi : ℕ) : List C2 :=
  (List.range (hi - lo)).flatMap fun d ↦ scalarsAt G (lo + d)

/-! ### Item indices of the parts of `sched6 P17` -/

def iT : ℕ := P17.commitPart.length
def iS : ℕ := iT + P17.treePart.length
def iSc : ℕ := iS + P17.subT.spCaller.length
def iSl : ℕ := iSc + P17.spongeCore.length
def iTy : ℕ := iS + P17.spongePart.length
def iBus : ℕ := iTy + P17.subT.typed.length
def iR : ℕ := iBus + P17.subT.bus.length
def iO : ℕ := iR + P17.ringPart.length
def iLev (j : ℕ) : ℕ := iO + ((List.range j).map fun i ↦ (P17.levelPart i).length).sum

/-! ### The level parameters of `P17` (W1's `lad`; P17-freeze §3.3) -/

structure LP where
  ko : ℕ
  ℓ : ℕ
  h : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ

/-- Levels 0–1 (`midE i ko ℓ h … kq t c`), level 2 = the final level (`h = 17, ℓ = 4, kq = 4, t = 29, c = 7`). -/
def lp : ℕ → LP
  | 0 => ⟨16, 5, 20, 12, 75, 6⟩
  | 1 => ⟨12, 4, 18, 6, 46, 7⟩
  | _ => ⟨9, 4, 17, 2, 17, 7⟩

/-- Level `j`'s position-bit region: aligned blocks of `128·(kq + 1)` cells (1664, 896, 512) inside `ccbC`'s `2^13`. -/
def bOf (B j : ℕ) : ℕ := B + [0, 4096, 5120].getD j 0

/-! ### Inputs: derived stream lanes and representative ones (computed once, `Inp`) -/

def sigBg : ℕ := 2 ^ 19 + 2 ^ 11

structure Inp where
  aRing : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  svT : List C2
  svS : List C2
  treeX : List C2
  /-- The tree's `ρ` (claims 2–9's point `ρ ‖ 0 ‖ bits(m, 4)`). -/
  tRho : List C2
  spX : List C2
  rS : List C2
  rhoM : List C2
  rhoP : List C2
  lamL : List C2
  rY : List C2
  vs : List C2
  /-- Claim 46's `S_flat` region base (`sflatBgOf`). -/
  sflatB : ℕ
  /-- Claim 47's `σ` region base (`sigBgOf`). -/
  sigB : ℕ
  /-- Claims 48 and 49's regions `(log, base, target)` (B1: the layout's `com` and `ks` regions, `regsOf`). -/
  comQs : List (ℕ × ℕ × ℕ)
  ksQs : List (ℕ × ℕ × ℕ)

/-- Representative inputs from the stream lanes of `sched6 P17` (`inpD`; `inpReal` overwrites all real cells). -/
def mkInp (G : Geo) : Inp :=
  let tyD := drawsIn G iTy iBus
  let spc := drawsIn G iSc iSl
  let lk := drawsIn G iSl iTy
  let y0 := scalarsAt G 4
  { aRing := laneAt G iR
    aLev := (List.range 3).map fun j ↦ laneAt G (iLev j)
    z0 := drawsIn G 2 4
    y0 := y0
    svT := scalarsAt G (iS - 1)
    svS := scalarsAt G (iSl - 1)
    treeX := (drawsIn G iT iS).reverse.take 22 |>.reverse
    tRho := ((drawsIn G iT iS).reverse.take 22 |>.reverse).take 17
    spX := spc.reverse.take 22 |>.reverse
    rS := drawsIn G iS (iS + 12)
    rhoM := (spc.drop (spc.length - 20)).take 8
    rhoP := lk.take 12
    lamL := (lk.drop 12).take 5
    rY := (tyD.drop 41).take 21
    sflatB := 0
    sigB := sigBg
    comQs := [(19, 0, 3 * 2 ^ 20)]
    ksQs := [(18, 2 ^ 20, 2 ^ 21 + 128 * 2 ^ 12)]
    vs := y0 ++ (scalarsAt G (iT + 5)).take 12 ++ scalarsAt G (iS + 12) ++ scalarsAt G (iTy - 1) ++
      scalarsAt G (iTy + 104) ++ scalarsAt G (iTy + 105) }

def geoD : Geo := ⟨lanesD, (sched6 P17).toArray⟩

/-! ### Stage 2's ring and level lanes (M-c7f: `inpD` carries them in place; `Node2.inpD2 = inpD`) -/

/-- EV-HPQ2 lane walk (`layStepEV` so `.pos 2` uses 3 draws). -/
def walkAEV (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ => walkAEV L its lens (Lvm6.Node.layStepEV L it a) off
      | .K _ => walkAEV L its lens (Lvm6.Node.layStepEV L it a) off
      | .cap _ => walkAEV L its lens (Lvm6.Node.layStepEV L it a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off2 := off + Lvm.QLink.slenS (lens.take n)
        walkAEV L its (lens.drop n) (off2 / 8 + 5) off2
      | _ =>
        let n := V.queriesI L it
        walkAEV L its (lens.drop n) (Lvm6.Node.layStepEV L it a) (off + Lvm.QLink.slenS (lens.take n)))

/-- **Stage 2's stream lanes** at every item of `its2S` (`Node2.lanes2`, EV-HPQ2 `levsPQ2`). -/
def lanesS : Array ℕ :=
  (walkAEV Lvm6.PQ2Params17.levsPQ2 Lvm6.Plan2.its2S ((Lvm6.Q.lens6 Lvm6.Node.P6).drop 2)
    (Lvm6.Q.bOff6 Lvm6.Node.P6 2 / 8 + 5) (Lvm6.Q.bOff6 Lvm6.Node.P6 2)).toArray

def geoS : Geo := ⟨lanesS, Lvm6.Plan2.its2S.toArray⟩

/-- Level 0 and Level 1 entry lists inside `s66PQ2`. -/
def s66L0PQ2 : List Lvm6.Ride.Ent :=
  Lvm6.Ride.repE 5 Lvm6.Ride.foldE ++
    [.e (Lvm6.Ride.zs 5), .i .B, .i (.cap 1), .i .B, .i (.G 16), .i (.D 16), .e (Lvm6.Ride.zs 1),
      .i (.pos 0 17), .i (.D 1), .i (.open 0)]
def s66L1PQ2 : List Lvm6.Ride.Ent :=
  Lvm6.Ride.repE 4 Lvm6.Ride.foldE ++
    [.e (Lvm6.Ride.zs 4), .i .B, .i (.cap 2), .i .B, .i (.G Lvm6.PQ2Params17.gSmpPQ2),
      .i (.D (2 * Lvm6.PQ2Params17.samplesPQ2 - 1)), .e (Lvm6.Ride.zs Lvm6.PQ2Params17.samplesPQ2),
      .i .B, .i (.pos 1 16), .i (.D 1), .i (.open 1)]

/-- The FROB6 ring part's first item in `its2S` (`Node2.i2R`, index 1346, lane 12959). -/
def iRS : ℕ := (Lvm6.Ride.itemsOf (Lvm6.PQ2Params17.patchFrobSlices
  (Lvm6.Ride.s61E ++ Lvm6.Ride.treeEAK Lvm6.Ride.kdH Lvm6.Ride.PH Lvm6.K.RideP.preE))).length
/-- The opening's first item in `its2S` (`Node2.i2O`, index 1361, lane 13060). -/
def iOS : ℕ := iRS + (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s65Frob6).length
/-- Level `j`'s first item in `its2S` (`Node2.i2Lev`, indices 1361/1386/1409, lanes 13060/32288/44785). -/
def iLevS : ℕ → ℕ
  | 0 => iOS
  | 1 => iOS + (Lvm6.Ride.itemsOf s66L0PQ2).length
  | _ => iOS + (Lvm6.Ride.itemsOf s66L0PQ2).length + (Lvm6.Ride.itemsOf s66L1PQ2).length

/-- **CC's representative inputs**: `mkInp geoD` with stage 2's ring and level lanes (M-c7f). -/
def inpD : Inp :=
  { mkInp geoD with aRing := laneAt geoS iRS, aLev := (List.range 3).map fun j ↦ laneAt geoS (iLevS j) }

def Inp.aL (I : Inp) (j : ℕ) : ℕ := I.aLev.getD j 0

/-- `levelGenW` at level `j`, the generator. -/
def levCall (I : Inp) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenW q.ℓ q.ko q.t (posGen (bOf B j) q.h q.c q.kq q.t) (valsGenW (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate

/-- **Tree claims 2–13** (`K.treeColsS`, zero-midstate `D = 24, S = 1`, slots `0..7`): `ρ ‖ 0 ‖ bits(m, 4)`
for `m < 8` (tail `bits(2 * m, 5)`); `bits(0, 18) ‖ bits(4 + m, 4) = bits((4 + m)·2^18, 22)` for `m < 4`. -/
def treeClaimGs (I : Inp) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 5) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 22

/-- **The level-0 claims' weight gadgets** in ORD's order (`placeRing`): 0, ring 1, 2–13, ring 14, 15–48 (49
gadgets; claim `cM` is CLG's `cMG λ ρ'`; the last four are the four region claims). -/
def claimGs (I : Inp) (rp : RingPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, ringClaimG 22 I.treeX rp.ft rp.gt] ++
  treeClaimGs I ++
  [ringClaimG 22 I.spX rp.fs rp.gs, eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (640 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 640 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2464 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]


/-- The recursive check runs the ring phase and the three opening levels. -/
def ccGI (I : Inp) (B : ℕ) (gate : Cell) : BM Unit := do
  let rp ← ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate
  let (r0, c0, p0) ← levCall I B 0 gate
  let (r1, c1, p1) ← levCall I B 1 gate
  let s1 ← claimGlueG rp.val r0 c0
  let s2 ← claimGlueG s1 r1 c1
  let w0 := wBatchG (claimGs I rp) rp.lam
  let w1 := glueGW w0 r0 c0 p0
  let w2 := glueGW w1 r1 c1 p1
  let lev := P17.lvl 2
  let _ ← finGen P17.finalLen lev.nOpen (posGen (bOf B 2) lev.ht 7 4 lev.nOpen)
    (fvGen lev.ht lev.fold P17.tail) fpGenHorner10 w2
    lev.gFold 2 P17.tail lev.fold lev 32 (I.aL 2) s2 gate
  pure ()

/-- **`ccG`** at the stream lanes of `P17` (`inpD`: representative claim data; superseded by `ccGo`). -/
def ccG (B : ℕ) (gate : Cell) : BM Unit := ccGI inpD B gate

/-- The child header's lane `l` in the stream (`HDR` from word `hdrW 0` of `S_flat`, at `sbC = 0`). -/
def hdrLaneC (l : ℕ) : Cell := kc (11 + l)

/-- **CC's computed inputs** from the node's outputs: a zero and a one, and tree claims 3–6's values
`D⁰_m + eq(ρ, 0)·δ_m` (`K.treeColsS`). -/
def ccPre (o : Lvm6.Node.NodeOutE) : BM (C2 × C2 × List C2) :=
  g2Zero o.tree.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.tree.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.tree.δ.getD m z.re, z.re⟩ (o.tree.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

/-- **The layout's regions of a source** with their targets (CC's claims 48, 49: `RegAff`'s list). -/
def regsOf (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt lay r)

/-- **The layout's `S_flat` region base** (CC's claim 46). -/
def sflatBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0

/-- **The layout's `σ′` region base** (CC's claim 47). -/
def sigBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0

/-- **CC's real inputs** (NODE3 phase 2), in ORD's order, from the cells of `node6E`'s outputs:
* slices: the tree's `en` (`pt`, `s`), the sponge core's (`pt ‖ bits(0, 4)`, `s`) (`K.toS`, `SP.spS`);
* tree claims 2–14 (`treeClaimGs`) with values `c_out`, `D⁰_m + eq(ρ, 0)·δ_m` (`ccPre`), `D¹_m`, and the child
  header's root lanes `h_m` (`HDR` bytes 24–55, lanes 3–6) as `K` cells;
* sponge claims: `r`, `ϱm`, `v` (caller), `ρ'` = the link's `shift`, `λ` = `kchal` past 12, the link's values;
* typed: `r_y` (wiring), the four region values `rv[1]` (`S_flat`), `rv[2]` (`σ`), `rv[0]` (`com`), `rv[3]` (`KS`).
`z₀`, `y₀`, the ring and level lanes are the stream's (`mkInp`, derived). -/
def inpReal (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) : Inp :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpD with
    sflatB := sflatBgOf lay
    sigB := sigBgOf lay
    comQs := regQs (regsOf lay .com)
    ksQs := regQs (regsOf lay .ks)
    svT := o.tree.s
    svS := o.sp.s
    treeX := o.tree.pt
    tRho := o.tree.ρ
    spX := o.sp.pt ++ bitC z one 2 2
    rS := o.sp.r
    rhoM := o.sp.ϱm
    rhoP := o.link.shift
    lamL := o.link.kchal.drop 12
    rY := o.ty.wire.ry
    vs := inpD.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] }

/-- **EV10 Level-1 H-PQ2 generator** (`roundsGen` + `posGen` + `valsGenW false 18 4 13`). -/
def levCall1PQ2 (B aL1 : ℕ) (gate : Cell) : BM (List RndC × Lvm6.QC.L1PQ2.PQ2TailOutC × List (List C2)) :=
  let aTail := aL1 + 27 * 4
  let aSmp := Lvm6.QC.L1PQ2.pq2SmpAt 4 1 aTail
  let aq := Lvm6.QC.L1PQ2.pq2QAt 4 1 80 aTail
  let hi := (List.range 4).map fun j ↦ ld2 (aTail + 2 * j)
  let xi := (List.range 80).map fun j ↦ ansAt aSmp (2 * j)
  let alpha := (List.range 80).map fun j ↦ ansAt aSmp (2 * j + 1)
  let vs := (List.range 80).map fun j ↦ ld2 (aSmp + 10 + 9 * 159 + 2 * j)
  roundsGen 9 4 aL1 gate >>= fun rc ↦
  posGen (bOf B 1) 18 7 6 46 (fun j ↦ ansAt aq j) gate >>= fun ps ↦
  valsGenW false 18 4 13 rc hi ps (openRows (P17.lvl 1) 32 (Lvm6.QC.L1PQ2.pq2TailOpenAt 4 1 80 6 aTail - 4) 46) gate >>= fun vw ↦
  pure (rc, ⟨hi, xi, alpha, vs, ps, ansAt aq 7, vw.1⟩, vw.2)

/-- **EV10 Level-0 claim weight gadgets** (`frobClaimG` replacing the two `ringClaimG`s). -/
def claimGsEV (I : Inp) (fp : Lvm6.QC.Frob6.FrobPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, Lvm6.QC.Frob6.frobClaimG I.treeX I.svT I.spX I.svS fp.mu (fp.rls.map Prod.snd)] ++
  treeClaimGs I ++
  [eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (640 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 640 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2464 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]

def lev2PQ2 : Lvm6.Level := ⟨17, 1, 256, 17, 4, 9, 1, 17⟩

/-- **EV10 CC generator** (`frobPhaseGen` + L0 `levCall` + L1 `levCall1PQ2` + L2 `pq2FinGen`, matching `ProbeEVExport`). -/
def ccGIEV (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) : BM Unit :=
  Lvm6.QC.Frob6.frobPhaseGen P17.gRing vT vS I.vs I.aRing gate >>= fun fp ↦
  levCall I B 0 gate >>= fun l0 ↦
  levCall1PQ2 B (I.aL 1) gate >>= fun l1 ↦
  (Lvm6.QC.PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ ↦ pure ()) >>= fun _ ↦
  claimGlueG fp.batchVal l0.1 l0.2.1 >>= fun s1 ↦
  Lvm6.QC.PQ2.claimGlueNoOodG s1 l1.1 l1.2.1.lam l1.2.1.c >>= fun s2 ↦
  let w0 := wBatchG (claimGsEV I fp) fp.lam
  let w1 := glueGW w0 l0.1 l0.2.1 l0.2.2
  let w2 := Lvm6.QC.PQ2.glueGWNoOod w1 l1.1 l1.2.1.lam 13 l1.2.2
  let smpC : Lvm6.QC.PQ2.PQ2SmpC := ⟨l1.2.1.xi, l1.2.1.alpha, l1.2.1.v⟩
  let posG (ds : Fin 3 → C2) (g : Cell) : BM (List Cell) :=
    Lvm6.QC.PQ2.posGenB32 (bOf B 2) 17 7 2 17 ds g >>= fun ps ↦
    Lvm6.QC.PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ ↦ pure ps
  Lvm6.QC.PQ2.pq2FinGen posG w2 lev2PQ2 32 (I.aL 2) smpC s2 gate >>= fun _ ↦
  pure ()

/-- Read the `NodeOutE` projection off `RideOutEV` (`sp.s` is the 64 slice weights `enS.take 64`). -/
def outOfRideEV (r : Lvm6.QR.EV.RideOutEV) : Lvm6.Node.NodeOutE :=
  ⟨r.tree, ⟨r.d.r, r.d.v, r.d.ϱm, r.d.cout, r.d.enPt, r.d.enS.take 64⟩,
    ⟨r.d.kchal, r.d.lpt, r.d.lfin, r.d.vals⟩,
    ⟨⟨r.d.rx, r.d.abc⟩, ⟨r.d.ry, r.d.vs, r.d.rv⟩⟩⟩

/-- **The deployed EV10 CC part**: `ccPre`, then `ccGIEV` on the real inputs and `(r.vT, r.d.enS[64])`. -/
def ccGo (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre (outOfRideEV r) >>= fun pr ↦
  ccGIEV (inpReal (outOfRideEV r) lay pr.1 pr.2.1 pr.2.2) r.vT (r.d.enS.getD 64 pr.1) B gate
end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- `Q_link`'s layout (`m = 16`: the stream's `2^16` cells at `P17` Strike 2B; CD's `K = 6`, `aQ = 11`; `cp` = the child's statement cells, `Q_sig`'s `I.cL`). -/
def lay6 : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 11, pbC + 7⟩

/-- `Q_sig`'s walk over `σ'` (season 1's `sigIn` offsets; `KS` rows lane-split). NODE3 F1 (N4-cells): the key
`vk = pbC + 11` and `cL = pbC + 7` are FORMAT6 §2's `PUB` lanes (season 1's order put them at `+2`, `+6`). -/
def sigI : SigIn :=
  ⟨pbC + 1, pbC + 11, pbC + 7, pbC + 18, hdC, sgC, mdC, ysC, ysC + 4 * 430, ysC + 4 * 447, ysC + 4 * 448,
    obC, obC + 18, obC + 274, obC + 284, obC + 3476, obC + 4540, obC + 4820, obC + 4796, obC + 4804, obC + 4812,
    xsC, 18⟩

/-- The leaf walk over `σ_leaf` (variant C's offsets, `sigInLC`; its own `KS` rows and `BITS` region). -/
def sigIl : SigIn :=
  { sigI with
    sg := dstC
    ys := ysC + 4 * 2 ^ 10
    yc := ysC + 4 * 2 ^ 10 + 4 * (nStepRowsC + 31)
    yls := ysC + 4 * 2 ^ 10 + 4 * 447
    yns := ysC + 4 * 2 ^ 10 + 4 * 448
    bi := olC
    bd := olC + 18
    bc := olC + 274
    bx := olC + 18
    be := olC + 18 + gBxC 3
    bp := olC + 18 + gBxC 3 + 1064
    xs := xsC + 17 * 2 ^ 9 }

/-- The PoW answers of a plan, the lanes by lookups (SU2; `powAnsOf_eq`). -/
def powAnsOf (P : List Lvm6.Q.PE6) : List (ℕ × ℕ) :=
  let A := (Lvm6.Q.offsL P 1).toArray
  let PA := P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i, g) else none
    | _ => none

theorem powAnsOf_eq (P : List Lvm6.Q.PE6) : powAnsOf P =
    (List.range P.length).filterMap fun i ↦ match (P.getD i default).k with
      | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P i, g) else none
      | _ => none := by
  simp only [powAnsOf, Lvm6.Q.ansLaneF_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]

/-- The PoW answers `(stream cell of the answer, g)`: every chain entry `fs st g` with `g ≥ 1` (`PowOK6`;
`powAns_eq`). -/
def powAns : List (ℕ × ℕ) := powAnsOf P6

theorem powAns_eq : powAns = (List.range P6.length).filterMap fun i ↦ match (P6.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P6 i, g) else none
    | _ => none := powAnsOf_eq P6

def hdrW (k : ℕ) : ℕ := 11 + k

theorem hdrLaneC_eq (l : ℕ) : hdrLaneC l = kc (sbC + hdrW l) := by
  simp [hdrLaneC, sbC, hdrW]
def ainC : List C2 := (List.range 43).map fun i ↦ ld2 (sbC + hdrW (15 + 2 * i))
def yInC : C2 := ld2 (sbC + hdrW (15 + 86))
def ownC : List C2 := (List.range 43).map fun i ↦ ld2 (pbC + 15 + 2 * i)
def ownYC : C2 := ld2 (pbC + 15 + 86)
def gateC : Cell := kc (pbC + 1)

/-- The deployed typed instance (WP KSA: `ksW := ksWOf lay`, the `KS` aliases' targets). -/
def tiOf (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOf lay, id, id, fun _ ↦ 0⟩

def pubCOf (lay : Lay) (y : ℕ) : Cell :=
  let l := y - pubBase (tiOf lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC
/-- The child stream groups its Merkle queries by depth. -/
def layerLink : BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlan opensP17 lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy** (the exporter's `famM lay 3` after `node6E`). -/
def famR : BM Unit :=
  layerLink >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

end Cells
end Lvm6.Node.Dep

namespace Lvm6.Node2

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Node Lvm6.Node.Dep
open Lvm6.QK Lvm6.QR Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-- Stage 2 EV10 items (`itsPQ2`). -/
abbrev its2 : List V.Item := Lvm6.Plan2.its2S

/-- **Stage 2's plan** (`planPQ2`). -/
abbrev plan2 : List Lvm6.Q.PE6 := Lvm6.Node.P6

/-- The former definition of `plan2` (`planPQ2`) is `P6`. -/
theorem plan2_def : plan2 = ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen P17⟩ ::
    (Lvm6.Q.walk Lvm6.PQ2Params17.lvPQ2 Lvm6.Q.w06 (its2.flatMap (Lvm6.Q.itOfs Lvm6.PQ2Params17.lvPQ2))).1 := rfl

/-- **Stage 2's stream lanes** at every item (EV-HPQ2 `levsPQ2`). -/
abbrev lanes2 : Array ℕ := lanesS

abbrev geo2 : Geo := geoS

/-- The tree part's first item (after `s61E`). -/
def i2T : ℕ := (Lvm6.Ride.itemsOf Lvm6.Ride.s61E).length
/-- The ring part's first item (after the tree hosting the riders). -/
abbrev i2R : ℕ := iRS
/-- The opening's first item. -/
abbrev i2O : ℕ := iOS
/-- Level `j`'s first item. -/
abbrev i2Lev : ℕ → ℕ := iLevS

/-- **The tree's first lane** in stage 2. -/
def aTree2 : ℕ := laneAt geo2 i2T

/-- **The stage-1 output record read off `RideOutEV`**. -/
abbrev outOfRide (r : Lvm6.QR.EV.RideOutEV) : NodeOutE := outOfRideEV r

/-- **The stage-2 EV10 node's stream families**: `rideGFEV` at `aTree2`. -/
def node6E2 (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM Lvm6.QR.EV.RideOutEV :=
  Lvm6.QR.EV.rideGFEV Ti pubC ain yIn own ownY aTree2 gate

end Lvm6.Node2

namespace Lvm6.Node.Dep
section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- **The deployed node circuit**: `node6E` (tree, sponge caller and link, typed), then `famR`, then CC on
`node6E`'s output cells (`ccGo`). -/
def famQ6 (lay : Lay) : BM Unit :=
  Lvm6.Node2.node6E2 (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun r ↦ famR >>= fun _ ↦
    ccGo r lay ccbC gateC

/-- **The deployed program** on the layout `lay`. -/
def progQ6 (lay : Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6 lay)

/-- **The node's static Booleans over `opensP17` and the plan**: every opening's `0 < per` (`Asm.opens_per`) and
every plan grind `≤ 64` (`Dep.powG64B_P17`). -/
def nodeStaticB : Bool :=
  opensP17.all (fun o ↦ decide (0 < o.per)) &&
    Lvm6.Node.P6.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

def nodeStaticG (P : List Lvm6.Q.PE6) (O : List Lvm6.Q.Open6Q) : Bool :=
  O.all (fun o ↦ decide (0 < o.per)) &&
    P.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

theorem nodeStaticG_lit : nodeStaticG Lvm6.Plan2.planP2 Lvm6.Plan2.opensTab2 = true := by decide +kernel

theorem nodeStaticB_true : nodeStaticB = true := by
  have hp : Lvm6.Node.P6 = Lvm6.Plan2.planP2 := Lvm6.Plan2.plan2S_eq
  have ho : opensP17 = Lvm6.Plan2.opensTab2 := Lvm6.Q.opensP17_eq
  have h := nodeStaticG_lit
  unfold nodeStaticG at h
  simpa only [nodeStaticB, hp, ho] using h

end Cells

/-- **LAY5's position-bit blocks** lie in `ccbC`'s `2^13` cells, in order and disjoint: level `j`'s block has
`128·(kq_j + 1)` cells (`kq` = 12, 6, 3 at `P17`). -/
theorem bOf_blocks : ∀ j < 3, bOf 0 j + 128 * ((lp j).kq + 1) ≤ (if j + 1 < 3 then bOf 0 (j + 1) else 2 ^ 13) := by
  decide

theorem bOf_add (B j : ℕ) : bOf B j = B + bOf 0 j := by
  simp [bOf]

end Lvm6.Node.Dep
