import SparsePack000
import Lvm6Inner4Out
import PackedBundle0208
import RecursionFast.Library.Words
import UnifiedDirect
import Lvm6Inner4Rel
import Lvm6TowerBridge

section ScopeUnifiedEmit
namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def plan := planOnly4 shape.levels headerBytes schedule
def openings := opensOnly4 shape.levels schedule

/-- The first sponge block starts with T and the 7-byte seed query.
    All subsequent lengths are word aligned. -/
def spec : Plan4OutSpec where
  len0 := 984
  preBlks :=
    [(1, [(1,984),(4,544),(44,32),(1,104),(16,32),(1,168),(1,376),(4,32)]),
     (24, [(1,792),(14,72),(12,88)]),
     (1, [(8,72),(1,1064),(11,40),(1,440),(6,32),(1,88),(13,72),(12,88)]),
     (7, [(14,72),(12,88)]),
     (1, [(7,72),(1,88),(6,72),(1,1064),(16,40),(12,72),(1,136),(20,40),(21,72),
          (1,88),(22,72),(1,232),(2,40),(1,760),(1,32),(1,40),(32,32)]),
     (8, [(1,104),(1,32)]),
     (1, [(1,160),(4,544),(28,32),(1,72),(5,32),(1,40)])]
  midBlks := [(5, [(1,104),(1,32)]), (1, [(1,8304),(1,40),(3,32)])]
  postBlks := [(1, [(9,72)])]
  iOpen0 := 1158
  uOpen0 := 19305
  leafW0 := 194
  nLvls0 := 8
  pd0 := 1151
  a0Pd0 := 19246
  per0 := 5
  ht0 := 22
  nOpen0 := 27
  uMid := 29214
  iOpen1 := 1416
  uOpen1 := 30429
  leafW1 := 64
  nLvls1 := 7
  pd1 := 1412
  a0Pd1 := 30398
  per1 := 6
  ht1 := 20
  nOpen1 := 20
  uPost := 34749
  proofWords := 20801
  totalWords := 34875

theorem geometry : (plan.map Q.PE6.len == lengths) = true ∧ Q.hashedLen6 plan = 279000 ∧
    plan4OkB plan openings = true ∧ plan4OutOk plan spec = true := by decide +kernel

/-- One child can be reconstructed solely from the trace and signature
    region of the outer decoded stack. The underlying WHIR witness is absent. -/
def child (m : Mem) (tB sB : Nat) : Signed :=
  let tr := readTrace6 (blkLens spec.trBlks) (fun u => rd m (tB+u))
  ⟨reassemble4 plan tr, tr, sigOf (rd m) sB⟩

def twice (tB sB : Nat) : XIR :=
  .seq (child4OutIR spec tB sB) (child4OutIR spec tB sB)

theorem child_frame {m m' : Mem} {tB sB : Nat} (ht : regs ≤ tB) (hb : regs ≤ sB)
    (frame : ∀ x, regs ≤ x → rd m' x = rd m x) :
    child m' tB sB = child m tB sB := by
  have same : (fun u => rd m' (tB+u)) = (fun u => rd m (tB+u)) :=
    funext fun u => frame _ (by omega)
  unfold child
  rw [same]
  simp (disch := omega) only [sigOf,wsAt,frame]

private theorem duplicate (p : XIR) (v : Mem → Signed)
    (stable : ∀ {m m' : Mem}, (∀ x, regs ≤ x → rd m' x = rd m x) → v m' = v m)
    (run : ∀ (I : Array Word) (s : St), Inv s.M →
      (semXIR I p s).o.toList = s.o.toList ++ RecursionFast.signedWords (v s.M) ∧
      (∀ x, regs ≤ x → rd (semXIR I p s).M x = rd s.M x) ∧ Inv (semXIR I p s).M)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    (semXIR I (.seq p p) s).o.toList =
       s.o.toList ++ RecursionFast.signedWords (v s.M) ++ RecursionFast.signedWords (v s.M) := by
  obtain ⟨o,f,h⟩ := run I s hs
  rw [semXIR_seq,(run I _ h).1,o,stable f]

theorem twice_sem (I : Array Word) (s : St) (hs : Inv s.M) (tB sB : Nat)
    (ht : regs ≤ tB) (htw : tB + spec.totalWords < 2^40)
    (hb : regs ≤ sB) (hsw : sB + 597 < 2^64) :
    (semXIR I (twice tB sB) s).o.toList =
      s.o.toList ++ RecursionFast.signedWords (child s.M tB sB) ++ RecursionFast.signedWords (child s.M tB sB) := by
  unfold twice
  refine duplicate (child4OutIR spec tB sB) (fun m => child m tB sB) ?_ ?_ I s hs
  · intro m m' f
    exact child_frame ht hb f
  · intro i z hz
    unfold child
    exact child4OutIR_sem i geometry.2.2.2 z hz ht htw hb hsw

end Packed674.Unified.Emit
end ScopeUnifiedEmit

section ScopeTerminalCore
namespace Packed674.Unified.Cost
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm hiding dot gpow
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
set_option autoImplicit false

def layout : Layout6 := { lay6Leaf4 with aQ := 11 }
def geo := mkGeo4 shape.levels Emit.plan schedule
def itree := shape.commitPart2.length
def isp := itree + shape.treePart.length
def ity := isp + (spongePartD8 12).length

def valAtJoint (z one : C2) (k : List C2 × List C2) (κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) 8 - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) 8)) >>= fun nws ↦
  mapB (novG z one nws) (List.range 8) >>= fun novs ↦
  g2Dot z ((List.range 8).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG98 z ⟨pc, z.re⟩ rc ((List.range 98).map (laneCN 194 z.re r)) >>= fun lo ↦
  foldGTree96 z ⟨pc, z.re⟩ rc ((List.range 96).map (laneCN 96 z.re r)) >>= fun upper ↦
  g2Mul ((rc.drop 7).headD (zR z)).β ⟨pc, z.re⟩ ((rc.drop 7).headD (zR z)).α >>= fun c ↦
  g2Mul c lo upper >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenJoint (_h κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ 8 gate >>= fun e ↦
    mapB (fun k ↦ valAtJoint e.1 e.2.1 e.2.2 κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)


def iring := ity + typedPart2.length
def iopen := iring + (shape.ringPart true).length

def restrictHalf (selector : C2) (gs : List (List C2 → Cell → BM (List C2)))
    (x : List C2) (g : Cell) : BM (List C2) := do
  let z ← g2Zero selector
  let ws ← mapB (fun gen => gen (x.take 21) g) gs
  mapB (fun w => g2Mul w selector z) ws.flatten

/-- The shared opening following the two-slice ring batch. -/
def afterBatch (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : ℕ) (gate : Cell)
    (z one : C2) (rp : RingPhC) : BM Unit := do
  let z0All := geo.drawsIn 1 2
  let z0 := z0All.take 22
  let z0' := z0All.drop 22
  let o0 := Emit.openings.getD 0 default
  let o1 := Emit.openings.getD 1 default
  let i0Rnd := iopen
  let i0Hi  := i0Rnd + 24
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 15
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0, c0, p0) ← levelGenW4_2 8 13 o0.t
    (posGen (bOf4 B 0) 22 5 5 o0.t) (valsGenJoint 22 14)
    (geo.laneAt i0Rnd) (geo.laneAt i0Hi) (geo.laneAt i0Ood)
    (geo.laneAt i0Y) (geo.laneAt i0Pos) (geo.laneAt i0Lam)
    o0 (eLane6 Emit.plan o0.i0) 194 gate
  let s1 ← claimGlue2G rp.val r0 c0
  let rS := o.sp.r
  let rhoP := o.link.shift
  let lamL := o.link.kchal.drop 12
  let rY := o.ty.ry.take 21
  let tY := o.ty.ry.getD 21 z
  let rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 z]
  let rhoXLo64 := rhoP.take 6 ++ [z, z, z, rhoP.getD 11 z]
  let rhoX60_63 := rhoP.take 2 ++ [one, one, one, one, z, z, z, rhoP.getD 11 z]
  let nodeGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqBitsClaimG (rS ++ o.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY o.isB2 (sflatBgOf layL) (sflatBgOf layP)),
     wSingle (sig2ClaimG rY tY o.isB2 (sigBgOf layL) (sigBgOf layP)),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .com)) (regQs (regsOf4 0 true layP .com))
       (regQs (regsOf4 1 false layL .com))),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .ks)) (regQs (regsOf4 0 true layP .ks))
       (regQs (regsOf4 1 false layL .ks)))]
  let w0 := fun (rc : List RndC) (τ : List C2) (g : Cell) => do
    let x := τ ++ rc.map (·.α)
    let top := x.getD 21 z
    let bot ← g2Add one top
    let y ← eqClaimG z0 x g
    let y' ← eqClaimG z0' x g
    let rt ← ringClaimG 22 (t.pt.take 21 ++ [one]) rp.ft rp.gt x g
    let rs ← ringClaimG 22 (((o.sp.pt ++ bitC z one 0 2).take 21) ++ [z]) rp.fs rp.gs x g
    let tree ← restrictHalf top [eqBitsEvenFanG t.ρ 3, fun u _ => do
      let e0 ← eqAtG z one (u.take 18) 0
      let eTop ← g2Mul e0 (u.getD 20 z) z
      eqTreeScaledG z eTop ((u.drop 18).take 2)] x g
    let node ← restrictHalf bot nodeGs x g
    QC.hornerG z rp.lam (placeC rt rs ([y,y'] ++ tree ++ node))
  let w1 := glueGW2 w0 r0 c0 p0
  let _ ← finGen4 517 9 5 (posGen (bOf4 B 1) 20 6 3 o1.t)
    (fvGen 20 5 9) fpGenHorner10_5 w1
    (geo.laneAt i1Rnd) (geo.laneAt i1Sc) (geo.laneAt i1Pos)
    (geo.laneAt i1Sum) o1 (eLane6 Emit.plan o1.i0) 64 s1 gate
  pure ()

def opening (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : ℕ) (gate : Cell) : BM Unit := do
  let (z, one, tv) ← ccPreL t
  let y0 := geo.scalarsAt 2
  let vs := y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ (⟨hdrLaneC (21 + m), z.re⟩ : C2)) ++
    [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]
  let rp ← ringPhaseGen 17 t.s o.sp.s vs (geo.laneAt iring) gate
  afterBatch t o layL layP B gate z one rp

def reductions : BM (TreeOutC × PureOutE) := do
  let t ← treeG6 18 (geo.laneAt itree) gateC
  let z ← g2Zero ⟨gateC,gateC⟩
  let b ← mkIsB2 z
  let sp ← spG6MultiD8 12 (geo.laneAt isp) gateC
  let l ← ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC
  let ty ← ty6_2 (tiOf layLeaf4) (tiOf layPure4) b ainC44 yInC44 ownC44 ownYC44 (geo.laneAt ity) gateC
  pure (t, ⟨b,sp,l,ty⟩)

def signature : BM SigOut := do
  let pre ← gPre sigI4
  qsigW sigI4 pre

/-- Each address triple is fixed by the schedule. Compare its length
    and four digest words directly, without a padded lookup table. -/
def directLinks : BM Unit := do
  let _ ← directTable Emit.plan layout
  let os := Emit.openings
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoops4 (eLane6 Emit.plan) layout (bitBase4 os layout k) (os.getD k default))
  seedChk Emit.plan layout

def core : BM Unit := do
  let (t,o) ← reductions
  directLinks
  let _ ← signature
  opening t o layLeaf4 layPure4 ccbC gateC

def measure {α : Type} (name : String) (m : BM α) : IO Nat := do
  let p := Lvm.VF.toProgramF nK 0 m
  let rows := (p.blocks.map fun b => b.size * b.tpl.length).sum
  let cells := (p.blocks.map fun b => b.size * b.tw .K).sum
  IO.println s!"{name} rows={rows} cells={cells} blocks={p.blocks.length}"
  return cells

end Packed674.Unified.Cost
end ScopeTerminalCore

section ScopeTerminalTyped
namespace Packed674.Unified.Terminal
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm hiding dot gpow
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
set_option autoImplicit false

open Cost
/-- Fixed two-child version of the typed wiring check. Word positions are
    relative to the unified header in the trace, after the initial digest. -/
def wire (tiL tiP : Lvm6.Ty.TInst6) (tx : C2) (v : List C2) (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let z ← g2Zero (ld2 a)
  let o ← g2Const 1 (ld2 a)
  let γ := ld2 (a + 1)
  let γ2 ← g2Mul γ γ z
  let t1 ← g2Mul γ (v.getD 1 z) (v.getD 0 z)
  let st ← g2Mul γ2 (v.getD 2 z) t1
  let rf ← sc2 22 (a + 10) st
  let ry := rf.1.take 21
  let ty := rf.1.getD 21 z
  let vPure := (List.range 4).map fun i ↦ ld2 (a + 318 + 2 * i)
  let vLeaf := (List.range 4).map fun i ↦ ld2 (a + 326 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 334 + 2 * i)
  let wP ← wGEG z γ γ2 vPure
  let wL ← wGEG z γ γ2 vLeaf
  let ntx ← g2Add o tx
  let nty ← g2Add o ty
  let fac0 ← g2Mul ntx nty z
  let fac1 ← g2Mul tx ty z
  let wg0 ← g2Mul fac0 wP z
  let wg ← g2Mul fac1 wL wg0
  let srv ← g2Sum z rv
  -- Shared 128-entry PUB eq table over ry[0..6], gated by eq(ry[7..9], 0)
  let tab7 ← g2EqTab z [o] (ry.take 7)
  let eMid ← g2Sel z o ((ry.drop 7).take 3) 0
  let kCell : ℕ → C2 := fun w ↦ kC2 (kc w) z.re
  -- The first child takes C, vk and the 90 accumulator limbs.
  let pd0Base ← g2Dot z (
    (tab7.getD 1 z, o) ::
    ((List.range 4).map fun l ↦ (tab7.getD (7 + l) z, kCell (sbC + Lvm6.Q.hdrW (13 + l)))) ++
    ((List.range 4).map fun l ↦ (tab7.getD (11 + l) z, kCell (sbC + Lvm6.Q.hdrW (9 + l)))))
  let pd0Acc ← g2Dot z ((List.range 90).map fun j ↦
    (tab7.getD (15 + j) z, kCell (sbC + Lvm6.Q.hdrW (25 + j))))
  let pd0Raw ← g2Add pd0Acc pd0Base
  let pd0 ← g2Mul eMid pd0Raw z
  -- The second child takes D and vk.
  let pd1Raw ← g2Dot z (
    (tab7.getD 1 z, o) ::
    ((List.range 4).map fun l ↦ (tab7.getD (7 + l) z, kCell (sbC + Lvm6.Q.hdrW (17 + l)))) ++
    ((List.range 4).map fun l ↦ (tab7.getD (11 + l) z, kCell (sbC + Lvm6.Q.hdrW (9 + l)))))
  let pd1 ← g2Mul eMid pd1Raw z
  let selPubL ← g2Sel z o (ry.drop 10) (pubBase tiL / 2 ^ 10)
  let selPubP ← g2Sel z o (ry.drop 10) (pubBase tiP / 2 ^ 10)
  let onesL ← onesSum6 z o ry (onesOf tiL)
  let onesP ← onesSum6 z o ry (onesOf tiP)
  let virt0 ← g2Mul selPubP pd0 onesP
  let virt1 ← g2Mul selPubL pd1 onesL
  let v0w ← g2Mul nty virt0 z
  let virt ← g2Mul ty virt1 v0w
  let zt ← g2Add srv virt
  let m ← g2Mul wg zt z
  let d ← g2Add rf.2 m
  let _ ← g2Assert d gate
  pure ⟨[], rf.1, vPure, vLeaf, rv⟩

def accIn := (List.range 44).map fun i => ld2 (sbC + Q.hdrW (25 + 2*i))
def accValue := ld2 (sbC + Q.hdrW 113)

def typed (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let zo ← zero6_2 a gate
  let wo ← wire (tiOf layLeaf4) (tiOf layPure4) (zo.rx.getD 20 (ld2 a)) zo.abc (aW2 a) gate
  qacc6_both accIn accValue (zo.rx.take 20 ++ wo.ry.take 21)
    wo.vPure wo.vLeaf ownC44 ownYC44 (aA2 a) gate
  pure { wo with rx := zo.rx }

def reduce : BM (TreeOutC × PureOutE) := do
  let t ← treeG6 18 (geo.laneAt itree) gateC
  let b ← g2Const 1 ⟨gateC,gateC⟩
  let sp ← spG6MultiD8 12 (geo.laneAt isp) gateC
  let l ← ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC
  let ty ← typed (geo.laneAt ity) gateC
  pure (t, ⟨b,sp,l,ty⟩)

/-- The three four-word digests are C, D and the new data root. The
    adjacent shift cells feed the rate lanes of nodeStmt and leafStmt. -/
def digestParts (I : SigIn) : BSpec :=
  ⟨4, 12, [.shl 8, .shr 56], true,
    fun x => sbC + Q.hdrW (13 + x),
    fun j x => (if x < 4 then I.bcl else if x < 8 then I.bls else I.bh) + 2 * (x % 4) + j,
    noPl, 2, by intros; split_ifs <;> omega⟩

def tagWord : UInt64 := 0x32304857696e5553
def parameters : List UInt64 := [0x14160508c2161102, 0x10101415141b0606, 0x2c080c1802021011, 0]

theorem public_bytes :
    RecursionFast.enc64 tagWord.toNat = "SUniWH02".toUTF8.data.toList ∧
    parameters.flatMap (fun n => RecursionFast.enc64 n.toNat) = parameterBytes.data.toList := by
  decide +kernel

/-- PUB[3..6] names the raw fresh root and PUB[7..10] names A.
    The two statement rows follow the WOTS chain and authentication path. -/
def signedHeader (I : SigIn) : BM SigOut := do
  let pre ← gPre I
  let so ← qsigW I pre
  let g := kc I.flag
  assertEqK (hdrLaneC 0) (w64 tagWord) g
  let _ ← forN 4 fun l => do
    assertEqK (hdrLaneC (115+l)) (w64 (parameters.getD l 0)) g
    assertEq (hdrLaneC (9+l)) (kc (I.vk+l)) g
    assertEq (hdrLaneC (1+l)) (kc (I.cL+l)) g
    assertEq (hdrLaneC (21+l)) (kc (pbC+3+l)) g
  assertEqK (kc I.bn) (w64 (2^25)) g
  assertEqK (kc (I.bn+1)) 0 g
  let p ← getPtr
  let _ ← loop [] (twoLanes pre.1.n 0x4E I.bcl I.bls 0)
  let _ ← loop [] (leafStmtLanes I pre.1.n)
  let _ ← forN 34 fun l => assertEq (kc (p.k+l)) (kc (I.xs + 17*447+l)) g
  let _ ← forN 8 fun l => assertEq (hdrLaneC (1+l)) (kc (I.ys + 4*447+l)) g
  pure so

def beforeOpening : BM (TreeOutC × PureOutE × SigOut) := do
  let (t,o) ← reduce
  directLinks
  let so ← signedHeader sigI4
  pure (t,o,so)

def circuit : BM Unit := do
  let (t,o,_) ← beforeOpening
  opening t o layLeaf4 layPure4 ccbC gateC

def program := Lvm.VF.toProgramF nK 0 circuit

def specs (so : SigOut) : List BSpec :=
  sigSpecsW sigI4 so (fun _ => noPl) ++ [digestParts sigI4] ++
    posSpecs4 Emit.plan Emit.openings Cost.layout

def specification : LSpec :=
  let so := (beforeOpening ⟨nK,0⟩).1.2.2
  let powers := powAnsOf Emit.plan
  { inK := inKInner4, aliasOf := fun _ _ => none,
    auxWords := auxWordsOfInner4 powers (specs so),
    auxOf := auxOfInner4 powers (specs so),
    -- QIn4 names the schedule even when all accesses are direct.
    cst := [(zC, [0]), (qtC, qltData6F Emit.plan Cost.layout)],
    inLanes := inLanesInner4 }

end Packed674.Unified.Terminal
end ScopeTerminalTyped

section ScopeTerminalMatrix
namespace Packed674.Unified.Terminal.Matrix
open Lvm Lvm.Loop Lvm.Typed Lvm6 Lvm6.V
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- All auxiliary word vectors receive disjoint 64-word slots. The
    projection into the subfield stack can then share one bit-plane view. -/
def solve (q : Program) (s : LSpec) : Except String LayI.LayI :=
  LayI.mkLayI q s [] (s.auxWords.map fun n => if n == 0 then none else some 0) 19

/-- Group the matrix by its two selector bits and the upper nine row bits.
    The input is untrusted. The table check below recomputes all entries. -/
def gather (entries : Array (FE2 × Nat)) : GK := Id.run do
  -- One index per entry instead of a five-element tuple. The quotient is
  -- the column, with the original entry index as the stable tie-breaker.
  let stride := entries.size + 1
  let mut buckets : Array (Array Nat) := Array.replicate 2048 #[]
  for j in [0:entries.size] do
    let k := (entries.getD j default).2
    let slot := ((k >>> 13) % 512) * 4 + k % 4
    buckets := buckets.modify slot fun xs => xs.push ((k >>> 22) * stride + j)
  let mut rows : Array (Nat × Nat × Nat × Nat) := #[]
  let mut gh : Array Nat := #[]
  let mut go : Array Nat := #[0]
  let mut cw : Array Nat := #[]
  let mut co : Array Nat := #[0]
  let mut lj : Array Nat := Array.mkEmpty entries.size
  let mut lk : Array Nat := Array.mkEmpty entries.size
  let mut cv := ByteArray.empty
  let mut dict : Std.HashMap (UInt64 × UInt64) Nat := {}
  for slot in [0:buckets.size] do
    let row := (buckets.getD slot #[]).qsort (fun x y => decide (x < y))
    if row.size != 0 then
      let g0 := gh.size
      let mut k := 0
      while k < row.size do
        let h := (row.getD k 0 / stride) / 2048
        gh := gh.push h
        while k < row.size && (row.getD k 0 / stride) / 2048 == h do
          let y := row.getD k 0 / stride
          cw := cw.push (y % 2048)
          while k < row.size && row.getD k 0 / stride == y do
            let e := entries.getD (row.getD k 0 % stride) default
            lj := lj.push ((e.2 >>> 2) % 2048)
            let c := e.1
            if c == 1 then lk := lk.push 0
            else
              match dict.get? (c.re.val,c.im.val) with
              | some id => lk := lk.push id
              | none =>
                let id := cv.size / 16 + 1
                for j in [0:8] do cv := cv.push (c.re.val >>> (8 * j).toUInt64).toUInt8
                for j in [0:8] do cv := cv.push (c.im.val >>> (8 * j).toUInt64).toUInt8
                dict := dict.insert (c.re.val,c.im.val) id
                lk := lk.push id
            k := k + 1
          co := co.push lj.size
        go := go.push cw.size
      rows := rows.push (2048*(slot/4),slot%4,g0,gh.size)
  return ⟨11,rows,gh,go,cw,co,lj,lk,cv⟩

structure Cache where
  plain : PT
  plan : GK2L
  even : GK
  evenPlan : GK2L
  odd : GK
  keys : PTKs

def build (entries : Array (FE2 × Nat)) : Cache :=
  let g := gather entries
  let blank := mkGKL 11 #[]
  let base := PT.ofClsF #[] #[] 0
  ⟨{base with gk := #[g]}, buildGK2L g, blank, buildGK2L blank, blank, PT.ksOf base⟩

def Cache.table (m : Cache) := pairedTable m.plain m.even m.odd

def Cache.checked (m : Cache) (q : Program) (lay : Lay) :=
  phiChkG q lay m.table && twinOK false m.even && twinOK true m.odd &&
  m.plain.okB && m.plain.gk.size == 1 && (m.plain.gk.getD 0 default).l == 11 &&
  gk2lOk (m.plain.gk.getD 0 default) m.plan && gk2lOk m.even m.evenPlan

/-- One complete 43-coordinate matrix evaluation. Cache validation is a
    static premise of the verifier, not work repeated for each point. -/
def Cache.eval (m : Cache) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    evalPaired2LSharedWithKs {m.plain with gk := #[]} (m.plain.gk.getD 0 default) m.plan
      m.even m.evenPlan m.odd [] m.keys pt
  else m.table.eval8 pt

theorem Cache.correct {m : Cache} {q : Program} {lay : Lay} (valid : lay.Ok q)
    (ok : m.checked q lay = true) : PhiOk m.eval q lay := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨check,he⟩,ho⟩,hp⟩,hs⟩,hl⟩,hg⟩,ht⟩ := ok
  rw [phiChkG_eq] at check
  have eq : m.eval = m.table.eval := by
    funext pt
    unfold eval
    split
    · rename_i len
      rw [evalPaired2LSharedWithKs_eq m.plain m.plan m.even m.evenPlan m.odd [] m.keys pt
        len hp hs hl hg he ht ho (by simp), evalPaired_eq _ _ _ he ho]
      simp [table]
    · exact PT.eval8_eq _ _
  rw [eq]
  exact phiChk_ok valid check

end Packed674.Unified.Terminal.Matrix
end ScopeTerminalMatrix

section ScopeTerminalPlacement
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters Lvm6 Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- K words. The documented physical layout uses six states per padded
    permutation, leaving pages 24 through 45 for the typed matrix. -/
def page := 16384
def rows := 2560
def states := 6
def stateWords := rows * 25 * states
def streamBase := 29 * 32768
def sigBase := streamBase + 34875
def xBase := 992 * 1024
def bitBase := 127 * 8192

/-- Only move pages touched by non-bit entries. Unused virtual pages decode
    to zero. The low 14 address bits are preserved for both runs. -/
def moved (y : Nat) : Option Nat :=
  if y < 17*page then some (24*page + y)
  else if 48*page ≤ y ∧ y < 53*page then some (41*page + (y-48*page))
  else none

def isBit (y : Nat) : Prop := 32*page ≤ y ∧ y < 45*page
instance (y : Nat) : Decidable (isBit y) := by unfold isBit; infer_instance

/-- These use *unpacked* K-word addresses except for the low-subfield
    bit planes, which index the GF(2^32) stack directly. -/
def bits (q : Stack) (y : Nat) : K :=
  if isBit y then
    let j := y / page - 32
    let a := 2*bitBase + y % page
    if (Subfield32.decode (K.lane (q a)).toNat).testBit j then 1 else 0
  else 0

def committed (q : Stack) (y : Nat) : K :=
  (moved y).elim 0 (unpackStack32 q) + bits q y

/-- Keep the nine Keccak padding lanes separate from the signature.
    The digest input ends at a word boundary. -/
def stream (q : Stack) (i : Nat) : K :=
  if i < 34875 then unpackStack32 q (streamBase+i)
  else if i < 34884 then K.ofLane (Lvm.QLink.padLane 279000 i).toUInt64
  else 0

def signature (q : Stack) (i : Nat) : K :=
  if i < 597 then unpackStack32 q (sigBase+i) else 0

/-- X is lane-major, with 60 initial unused entries in each 512-row window.
    The final state in row 2051 contains the signed digest. -/
def xAddr (r l : Nat) := xBase + 512*l + 60 + r
def yAddr (r l : Nat) := (25*(states-1)+l)*rows + r
def msg (q : Stack) (r l : Nat) : K :=
  if r < 2052 then stream q (17*r+l)
  else if r < 2501 then unpackStack32 q (xAddr (r-2052) l)
  else 0

theorem boundaries :
    stateWords ≤ 24*page ∧ 46*page ≤ streamBase ∧
    streamBase + 34875 = sigBase ∧ sigBase + 597 ≤ xBase ∧
    xBase + 17*512 ≤ bitBase ∧ 2*bitBase + page = 2^21 ∧
    2052*17 = 34884 ∧ 2052+399+32+16+2 = 2501 ∧ 2501 ≤ rows := by decide

theorem moved_range {y i : Nat} (h : moved y = some i) :
    stateWords ≤ i ∧ i < streamBase ∧ i % page = y % page ∧ ¬ isBit y := by
  unfold moved page at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;>
    simp only [stateWords, states, rows, streamBase, isBit, page] <;> omega

theorem moved_injective {x y i : Nat} (hx : moved x = some i) (hy : moved y = some i) : x = y := by
  unfold moved page at hx hy
  split_ifs at hx hy <;> simp only [Option.some.injEq] at hx hy <;> omega

theorem bit_range {y : Nat} (h : isBit y) :
    y / page - 32 < 13 ∧ 2*bitBase + y % page < 2^21 := by
  simp only [isBit, page, bitBase] at *
  omega

theorem bit_injective {x y : Nat} (hx : isBit x) (hy : isBit y)
    (same : x % page = y % page) (plane : x / page - 32 = y / page - 32) : x = y := by
  simp only [isBit, page] at *
  omega

theorem signature_input {r l : Nat} (hr : r < 449) (hl : l < 17) :
    xBase ≤ xAddr r l ∧ xAddr r l < bitBase ∧
    ∀ q, msg q (2052+r) l = unpackStack32 q (xAddr r l) := by
  refine ⟨by unfold xAddr; omega, by unfold xAddr xBase bitBase; omega, ?_⟩
  intro q
  simp [msg, show ¬ 2052+r < 2052 by omega, show 2052+r < 2501 by omega]

theorem state_address {r l : Nat} (hr : r < 2501) (hl : l < 25) :
    yAddr r l < stateWords := by
  unfold yAddr stateWords states rows
  omega

def occupied := stateWords + 22*page + 34875 + 597 + 17*512 + page/2

theorem capacity : occupied = 796816 ∧ occupied ≤ 2^20 ∧
    3*25*rows + 22*page + 34875 + 597 + 17*512 + page/2 > 2^19 := by decide

end Packed674.Unified.Terminal.Placement
end ScopeTerminalPlacement
