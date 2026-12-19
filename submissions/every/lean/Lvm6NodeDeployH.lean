-- New for every H(0) (Δ5 C3): the deployed node circuit over an H(0) child (beside `Lvm6NodeDeploy`): the `KS`
-- alias target over the node's own `Bh` sponge rows, CC's stream lanes in `sched6H P17H`, `Q_link` over the H(0)
-- plan and openings, the PoW answers of the H(0) plan, and the five families in program order (`famQ6H`).
import Lvm6NodeDeploy
import Lvm6NodeQH
import SmallCapsLayerStaticH

/-!
# The deployed node circuit over an H(0) child (`famQ6H`)

`famQ6` (`Lvm6NodeDeploy`) with every input that reads the child's format replaced by its H(0) twin; the cell
bases, `Q_sig`'s walks, CC's level calls (`levCall`, `ccGI`: they read only `I.aRing`, `I.aL j` and `P17`'s levels,
which `P17H` shares) and `bOf` are reused unchanged.

* **`KS` aliases.** The node's own proof is an H(0) proof, its sponge trace `Bh` blocks: `ksTH` is `ksT` with the
  digest row `md` at `Bh − 1` (`ksT`'s `3,020 = 3,021 − 1`). The `xs` alias keeps `ksCD`'s `912` rows: that count
  is **not** re-derived for H(0) here (DESIGN-D5 §1.4, open: derive it from the sponge `X` layout or show it
  independent of `B`). `ksPH`, `ksWOfH`, `ksTgtH`, `regTgtH`, `regsOfH`, `tiOfH`, `pubCOfH` follow.
* **CC's stream lanes.** `lanesDH` is `lanesD` walked over `sched6H P17H` and the H(0) plan; the item indices
  `iSH … iLevH` follow the H(0) tree part; `mkInpH`, `geoDH`, `inpDH`, `inpRealH`, `ccGoH` as the leader's.
* **`Q_link`.** `layerLinkH := linkProgram physicalPlanH opensP17H lay6`; `famRH`.
* **PoW.** `powAnsH := powAnsOf P6H`-shaped (`planOfH P17H`).
* **`famQ6H lay`**: `node6EH`, then `famRH`, then `ccGoH`; `progQ6H lay := toProgramF nK 0 (famQ6H lay)`.
* **`nodeStaticBH := nodeStaticG (planOfH P17H) opensP17H`**, with `nodeStaticGH_lit` (on the literals `planP17H`, `opensTabP17H`) and `nodeStaticBH_true`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

section Consts

open Lvm.Typed

/-- **The `C_main` targets of an H(0) node** (`ksT` with the trace digest row `md` at `Bh − 1 = 2,966`). -/
def ksTH : Lvm6.KSP.KSTgt := { ksT with rowMd := Bh - 1 }

/-- **The H(0) `KS` alias parameters** (`ksTH` on the leader's cells `ksCD`). -/
def ksPH : Lvm6.KSP.KSParams := ksTH.params ksCD

/-- **The H(0) instance meets the interface** (lanes, rows, aligned targets, disjoint windows). -/
theorem ksPH_ok : ksPH.Ok := by
  have hB : Bh = 2967 := Lvm6.Q.blocks_P17H.2.2
  unfold ksPH ksTH
  rw [hB]
  decide

/-- **The H(0) `KS` word map.** -/
def ksWOfH (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksPH lay

/-- **An H(0) `KS` region's target base.** -/
def ksTgtH (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksPH lay r

/-- **A region's target base at H(0)** (`regTgt` with `ksTgtH`). -/
def regTgtH (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgtH lay r
  | _ => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC

/-! ## Stream lanes of `sched6H P17H` -/

/-- **The stream lanes of `sched6H P17H`** (`lanesD` over the H(0) schedule and plan). -/
def lanesDH : Array ℕ :=
  (walkA P17H.levs (sched6H P17H) ((Lvm6.Q.lens6 (Lvm6.Q.planOfH P17H)).drop 2)
    (Lvm6.Q.bOff6 (Lvm6.Q.planOfH P17H) 2 / 8 + 5) (Lvm6.Q.bOff6 (Lvm6.Q.planOfH P17H) 2)).toArray

/-! ### Item indices of the parts of `sched6H P17H` -/

/-- The sponge part's first item (after the H(0) tree part). -/
def iSH : ℕ := iT + P17H.treePartH.length
/-- The sponge caller's core. -/
def iScH : ℕ := iSH + P17H.subT.spCaller.length
/-- The sponge link. -/
def iSlH : ℕ := iScH + P17H.spongeCore.length
/-- The typed phases. -/
def iTyH : ℕ := iSH + P17H.spongePart.length
/-- The bus. -/
def iBusH : ℕ := iTyH + P17H.subT.typed.length
/-- The ring part. -/
def iRH : ℕ := iBusH + P17H.subT.bus.length
/-- The opening part. -/
def iOH : ℕ := iRH + P17H.ringPart.length
/-- Level `j`'s first item. -/
def iLevH (j : ℕ) : ℕ := iOH + ((List.range j).map fun i ↦ (P17H.levelPart i).length).sum

/-- **Representative inputs from the stream lanes of `sched6H P17H`** (`mkInp` at the H(0) item indices). -/
def mkInpH (G : Geo) : Inp :=
  let tyD := drawsIn G iTyH iBusH
  let spc := drawsIn G iScH iSlH
  let lk := drawsIn G iSlH iTyH
  let y0 := scalarsAt G 4
  { aRing := laneAt G iRH
    aLev := (List.range 3).map fun j ↦ laneAt G (iLevH j)
    z0 := drawsIn G 2 4
    y0 := y0
    svT := scalarsAt G (iSH - 1)
    svS := scalarsAt G (iSlH - 1)
    treeX := (drawsIn G iT iSH).reverse.take 22 |>.reverse
    tRho := ((drawsIn G iT iSH).reverse.take 22 |>.reverse).take 17
    spX := spc.reverse.take 22 |>.reverse
    rS := drawsIn G iSH (iSH + 12)
    rhoM := (spc.drop (spc.length - 20)).take 8
    rhoP := lk.take 12
    lamL := (lk.drop 12).take 5
    rY := (tyD.drop 41).take 21
    sflatB := 0
    sigB := sigBg
    comQs := [(19, 0, 3 * 2 ^ 20)]
    ksQs := [(18, 2 ^ 20, 2 ^ 21 + 224 * 2 ^ 12)]
    vs := y0 ++ (scalarsAt G (iT + 5)).take 12 ++ scalarsAt G (iSH + 12) ++ scalarsAt G (iTyH - 1) ++
      scalarsAt G (iTyH + 104) ++ scalarsAt G (iTyH + 105) }

/-- The H(0) schedule's items and lanes. -/
def geoDH : Geo := ⟨lanesDH, (sched6H P17H).toArray⟩

/-- **CC's representative inputs at H(0).** -/
def inpDH : Inp := mkInpH geoDH

/-- **The layout's regions of a source** with their H(0) targets. -/
def regsOfH (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgtH lay r)

/-- **CC's real inputs at H(0)**: `inpReal` with `inpDH` for the stream lanes and `regsOfH` for the regions. -/
def inpRealH (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) : Inp :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpDH with
    sflatB := sflatBgOf lay
    sigB := sigBgOf lay
    comQs := regQs (regsOfH lay .com)
    ksQs := regQs (regsOfH lay .ks)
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
    vs := inpDH.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] }

/-- **The deployed CC part at H(0)**: `ccPre`, then `ccGI` on the H(0) real inputs. -/
def ccGoH (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre o >>= fun pr ↦ ccGI (inpRealH o lay pr.1 pr.2.1 pr.2.2) B gate

end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17H qsig6)

/-- **The PoW answers of the H(0) plan** (`powAnsOf (planOfH P17H)`). -/
def powAnsH : List (ℕ × ℕ) := powAnsOf (Lvm6.Q.planOfH P17H)

/-- **The H(0) typed instance** (`tiOf` with the H(0) `KS` word map). -/
def tiOfH (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOfH lay, id, id, fun _ ↦ 0⟩

/-- The `PUB` cells of the H(0) typed instance (`pubCOf` over `tiOfH`). -/
def pubCOfH (lay : Lay) (y : ℕ) : Cell :=
  let l := y - pubBase (tiOfH lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC

/-- **`Q_link` over the H(0) child**: the H(0) physical plan and openings (Merkle queries grouped by depth). -/
def layerLinkH : BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlanH opensP17H lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy** over an H(0) child. -/
def famRH : BM Unit :=
  layerLinkH >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

/-- **The deployed node circuit over an H(0) child**: `node6EH`, then `famRH`, then CC on `node6EH`'s output
cells (`ccGoH`). -/
def famQ6H (lay : Lay) : BM Unit :=
  node6EH (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun o ↦ famRH >>= fun _ ↦
    ccGoH o lay ccbC gateC

/-- **The deployed H(0) program** on the layout `lay`. -/
def progQ6H (lay : Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6H lay)

/-- **The H(0) node's static Booleans** (`nodeStaticG` on the H(0) plan and openings): every opening's
`0 < per` and every plan grind `≤ 64`. -/
def nodeStaticBH : Bool := nodeStaticG (Lvm6.Q.planOfH P17H) opensP17H

/-- The static Booleans on the H(0) literals. -/
theorem nodeStaticGH_lit : nodeStaticG Lvm6.planP17H Lvm6.opensTabP17H = true := by decide +kernel

/-- **The H(0) node's static Booleans hold.** -/
theorem nodeStaticBH_true : nodeStaticBH = true := by
  rw [nodeStaticBH, Lvm6.planOfH_P17H_eq, Lvm6.Q.opensP17H_eq]
  exact nodeStaticGH_lit

end Cells

end Lvm6.Node.Dep
