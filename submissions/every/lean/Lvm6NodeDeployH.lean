-- Wave 1A (RideH1 + FROB6 + P17 WHIR): deployed node circuit over a Wave 1A child (`famQ6H`, `progQ6H`).
import Lvm6NodeDeploy
import Lvm6NodeQH
import Lvm6QCFrob6
import SmallCapsLayerStaticH

set_option autoImplicit false

namespace Lvm6.Node.Dep

section Consts

open Lvm.Typed

/-- **The `C_main` targets of a Wave 1A node** (`ksT` with the trace digest row `md` at `Bh − 1 = 2,026`). -/
def ksTH : Lvm6.KSP.KSTgt := { ksT with rowMd := Bh - 1 }

/-- **The Wave 1A `KS` alias parameters** (`ksTH` on `ksCD`). -/
def ksPH : Lvm6.KSP.KSParams := ksTH.params ksCD

/-- **The Wave 1A instance meets the interface.** -/
theorem ksPH_ok : ksPH.Ok := by
  have hB : Bh = 2027 := Lvm6.Q.blocks_P17H.2.2
  unfold ksPH ksTH
  rw [hB]
  decide

/-- **The Wave 1A `KS` word map.** -/
def ksWOfH (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksPH lay

/-- **A Wave 1A `KS` region target base.** -/
def ksTgtH (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksPH lay r

/-- **A region target base at Wave 1A** (`regTgt` with `ksTgtH`). -/
def regTgtH (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgtH lay r
  | _ => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC Lvm6.QC.Frob6

/-! ## Stream lanes of `sched6H P17H` -/

/-- **The stream lanes of `sched6H P17H`** (`lanesD` over the Wave 1A schedule and plan). -/
def lanesDH : Array ℕ :=
  (walkA P17H.levs (sched6H P17H) ((Lvm6.Q.lens6 (Lvm6.Q.planOfH P17H)).drop 2)
    (Lvm6.Q.bOff6 (Lvm6.Q.planOfH P17H) 2 / 8 + 5) (Lvm6.Q.bOff6 (Lvm6.Q.planOfH P17H) 2)).toArray

/-! ### Item indices of the parts of `sched6H P17H` -/

/-- Start of `frobEndItems` inside `sched6H P17H`. -/
def iFrobH : ℕ := iT + Lvm6.RideH1.Q.preFrobItems.length
/-- Start of `[.B, .G P17.gRing]` inside `sched6H P17H`. -/
def iBatchH : ℕ := iT + Lvm6.RideH1.midItemsH1.length
/-- Start of `openPart` inside `sched6H P17H`. -/
def iOH : ℕ := iBatchH + 2
/-- Level `j` first item in `sched6H P17H`. -/
def iLevH (j : ℕ) : ℕ := iOH + ((List.range j).map fun i ↦ (P17H.levelPart i).length).sum

/-- **CC inputs for Wave 1A (`FROB6` + 48 stacked claims in `placeCFrob` order).** -/
structure InpH where
  aFrob : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  trPt : List C2
  trOm : List C2
  vT : C2
  spPt : List C2
  spOm : List C2
  vS : C2
  tRho : List C2
  rS : List C2
  rhoM : List C2
  rhoP : List C2
  lamL : List C2
  rY : List C2
  vs : List C2
  sflatB : ℕ
  sigB : ℕ
  comQs : List (ℕ × ℕ × ℕ)
  ksQs : List (ℕ × ℕ × ℕ)

def InpH.aL (I : InpH) (j : ℕ) : ℕ := I.aLev.getD j 0

/-- Project `InpH` to `Inp` for shared WHIR `levCall` and `treeClaimGs`. -/
def InpH.toInp (I : InpH) : Inp :=
  { aRing := I.aFrob
    aLev := I.aLev
    z0 := I.z0
    y0 := I.y0
    svT := []
    svS := []
    treeX := I.trPt
    tRho := I.tRho
    spX := I.spPt
    rS := I.rS
    rhoM := I.rhoM
    rhoP := I.rhoP
    lamL := I.lamL
    rY := I.rY
    vs := I.vs
    sflatB := I.sflatB
    sigB := I.sigB
    comQs := I.comQs
    ksQs := I.ksQs }

/-- The Wave 1A schedule items and lanes. -/
def geoDH : Geo := ⟨lanesDH, (sched6H P17H).toArray⟩

/-- **Representative CC inputs at Wave 1A** (carries the exact derived stream lanes `aFrob`, `aLev`, `z0`, `y0`). -/
def inpDH : InpH :=
  let G := geoDH
  let y0 := scalarsAt G 4
  { aFrob := laneAt G iFrobH
    aLev := (List.range 3).map fun j ↦ laneAt G (iLevH j)
    z0 := drawsIn G 2 4
    y0 := y0
    trPt := []
    trOm := []
    vT := default
    spPt := []
    spOm := []
    vS := default
    tRho := []
    rS := []
    rhoM := []
    rhoP := []
    lamL := []
    rY := []
    vs := y0
    sflatB := 0
    sigB := sigBg
    comQs := [(19, 0, 3 * 2 ^ 20)]
    ksQs := [(18, 2 ^ 20, 2 ^ 21 + 224 * 2 ^ 12)] }

/-- **The 48 level-0 claim weight gadgets in `placeCFrob` order**:
`[eqClaimG z0, frobClaimG]` + 12 tree + 30 sponge + 4 typed. -/
def claimGsFrob (I : InpH) (fp : FrobPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0,
   frobClaimG I.trPt I.trOm I.spPt I.spOm fp.mu (fp.rls.map Prod.snd)] ++
  treeClaimGs I.toInp ++
  [eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (736 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 736 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2848 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]

/-- **The Wave 1A recursive check**: `frobPhaseGen` (`frobEnd6` + `batchOnly6S`) and 3 WHIR opening levels. -/
def ccGIH (I : InpH) (B : ℕ) (gate : Cell) : BM Unit := do
  let fp ← frobPhaseGen P17.gRing I.vT I.vS I.vs I.aFrob gate
  let (r0, c0, p0) ← levCall I.toInp B 0 gate
  let (r1, c1, p1) ← levCall I.toInp B 1 gate
  let s1 ← claimGlueG fp.batchVal r0 c0
  let s2 ← claimGlueG s1 r1 c1
  let w0 := wBatchG (claimGsFrob I fp) fp.lam
  let w1 := glueGW w0 r0 c0 p0
  let w2 := glueGW w1 r1 c1 p1
  let lev := P17.lvl 2
  let _ ← finGen P17.finalLen lev.nOpen (posGen (bOf B 2) lev.ht 5 2 lev.nOpen)
    (fvGen lev.ht lev.fold P17.tail) fpGenHorner9 w2
    lev.gFold 2 P17.tail lev.fold lev 64 (I.aL 2) s2 gate
  pure ()

/-- **CC pre-computation from `RidePreOutC`**: zero, one, and tree claims 0..3 values `D⁰_m + eq(ρ, 0)·δ_m`. -/
def ccPreH (o : Lvm6.RideH1.Q.RidePreOutC) : BM (C2 × C2 × List C2) :=
  g2Zero o.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.δ.getD m z.re, z.re⟩ (o.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

/-- **The layout regions of a source** with their Wave 1A targets. -/
def regsOfH (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgtH lay r)

/-- **CC real inputs at Wave 1A** from `RidePreOutC`, in `placeCFrob` order (47 values before `frobVal` insertion). -/
def inpRealH (o : Lvm6.RideH1.Q.RidePreOutC) (lay : Lvm.Typed.Lay) (z _one : C2) (tv : List C2) : InpH :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpDH with
    sflatB := sflatBgOf lay
    sigB := sigBgOf lay
    comQs := regQs (regsOfH lay .com)
    ksQs := regQs (regsOfH lay .ks)
    trPt := o.trBc.pt
    trOm := o.trBc.om
    vT := o.trBc.v
    spPt := o.spBc.pt
    spOm := o.spBc.om
    vS := o.spBc.v
    tRho := o.ρ
    rS := o.st.spR
    rhoM := o.st.spOmPt
    rhoP := o.st.lkPt
    lamL := o.st.kchal.drop 12
    rY := o.st.ry
    vs := inpDH.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.st.spCout] ++ o.st.spV ++ o.st.lkVals ++
      [o.st.rv.getD 1 z, o.st.rv.getD 2 z, o.st.rv.getD 0 z, o.st.rv.getD 3 z] }

/-- **The deployed CC part at Wave 1A**: `ccPreH`, then `ccGIH` on the real inputs. -/
def ccGoH (o : Lvm6.RideH1.Q.RidePreOutC) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPreH o >>= fun pr ↦ ccGIH (inpRealH o lay pr.1 pr.2.1 pr.2.2) B gate

end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17H qsig6)

/-- **The PoW answers of the Wave 1A plan** (`powAnsOf (planOfH P17H)`). -/
def powAnsH : List (ℕ × ℕ) := powAnsOf (Lvm6.Q.planOfH P17H)

/-- **The Wave 1A typed instance** (`tiOf` with the Wave 1A `KS` word map). -/
def tiOfH (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOfH lay, id, id, fun _ ↦ 0⟩

/-- The `PUB` cells of the Wave 1A typed instance (`pubCOf` over `tiOfH`). -/
def pubCOfH (lay : Lay) (y : ℕ) : Cell :=
  let l := y - pubBase (tiOfH lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC

/-- **`Q_link` over the Wave 1A child**: the Wave 1A physical plan and openings. -/
def layerLinkH : BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlanH opensP17H lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy** over a Wave 1A child. -/
def famRH : BM Unit :=
  layerLinkH >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

/-- **The deployed Wave 1A node circuit**: `node6EH`, then `famRH`, then `ccGoH`. -/
def famQ6H (lay : Lay) : BM Unit :=
  node6EH (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun o ↦ famRH >>= fun _ ↦
    ccGoH o lay ccbC gateC

/-- **The deployed Wave 1A program** on the layout `lay`. -/
def progQ6H (lay : Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6H lay)

/-- **The Wave 1A node static Booleans.** -/
def nodeStaticBH : Bool := nodeStaticG (Lvm6.Q.planOfH P17H) opensP17H

/-- The static Booleans on the Wave 1A literals. -/
theorem nodeStaticGH_lit : nodeStaticG Lvm6.planP17H Lvm6.opensTabP17H = true := by decide +kernel

/-- **The Wave 1A node static Booleans hold.** -/
theorem nodeStaticBH_true : nodeStaticBH = true := by
  rw [nodeStaticBH, Lvm6.planOfH_P17H_eq, Lvm6.Q.opensP17H_eq]
  exact nodeStaticGH_lit

end Cells

end Lvm6.Node.Dep
