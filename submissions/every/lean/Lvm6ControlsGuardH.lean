-- New for every H(0) (Δ5 C4-r1): templates that read
-- the bodies of the H(0) `BITS` classes, the deployed facts `Deployed6H`, the guard and the lane check, with the
-- H(0) definitions as instances (the leader's instances and the dev verifier went with the leader at the Δ6 swap);
-- pins of the H(0) data bindings.
import Lvm6ControlsLayH
import Lvm6VGuardAt
import Lvm6NodeFactsAt
import Lvm6LayP
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge
import Lvm6NodeAsmR
import Lvm6NodeAux
import Lvm6NodeBitsSound
import Lvm6NodeCells
import Lvm6NodeFinC
import Lvm6NodeFinH
import Lvm6NodeFinS
import Lvm6NodeFinZ
import Lvm6NodeLayF
import Lvm6NodeReaders
import Lvm6NodeSignedSlots
import Lvm6NodeTailHP
import Lvm6NodeTiQ
import Lvm6NodeV
import Lvm6P17MemoS
import Lvm6SpPhase
import Lvm6Stmt
import Lvm6TyFollows
import Lvm6TyStmt
import Lvm6VGuard
import Lvm6VGuard6H
import Lvm6VHdr
import Lvm6VM2KH
import Lvm6VPhi2L
import Lvm6VPhiDiagData
import Lvm6VQueries
import Lvm6VS1W
import Lvm6WOnly
import Lvm6WhirBack
import Lvm6WhirCommit
import Lvm6WhirFollow
import Lvm6XCorrect
import LvmXSearch
import Rate3PhiCorrection
import SmallCapsFastReader
import SmallCapsInput
import SmallCapsLayoutH
import SmallCapsReaderL
import SmallCapsResourceFrontSize

/-!
# Controls of the H(0) guard's surface (C4-r1)

Each template abstracts exactly the slots in which the H(0) definition differs from the leader's. The leader's
definition and the H(0) one are each an instance (`…_at`, `…_with`), proved by `unfold; with_reducible rfl` (or
field by field for the structures), so a leader value, a dropped class or a shifted index in an H(0) slot fails one
line. The argument's own `≠ leader` fact is the negative.

* **`bitsSpecsAt os P phys p`** (A-M1; defined in `Lvm6NodeFactsAt` since Δ6 RB-r1): the `BITS` classes over
  openings `os`, plan `P` (answer lanes), physical plan `phys` (projection classes) and `Q_sig`'s pointer `p`.
  Instances `bitsSpecs6_at` (`opensP17`, `P6`, `physicalPlan`, `pS lay ⟨nK, 0⟩`) and `bitsSpecs6H_at`
  (`opensP17H`, `planOfH P17H`, `physicalPlanH`, `pSH lay ⟨nK, 0⟩`); the per-part forms `posSpec6H_at`,
  `posSpecs6H_at`, `sigSpecs6H_at`, `projectionSpecs6H_at` (these and `bitsSpecs6H_at` are in `Lvm6NodeFactsPfH`
  since RB-r1), and `posSpec6H_oc` (the output map). Negatives:
  `opensP17H_ne`, `posSpec6H_wc_shift` (`Lvm6ControlsLayH`), and for the projection classes (B-M1)
  `projectionSpecs6H_wc_shift` (each reads the leader's first cell less 920, with the leader's row count) and
  `projectionSpecs6H_wc_ne`.
* **`Deployed6At powL plan specs regs KSOk`** (A-S2; defined in `Lvm6VGuardAt` since Δ6 R-A): `Deployed6` with its
  five H(0) slots abstracted.
  `deployed6H_at` (iff, field by field, at reducible transparency).
* **`nodeLayB3With pow qlt bits cc`**, **`staticOk6With node ks`** (B-S1): the guard's node conjunct and the guard
  with their H(0)-specific checks abstracted; `nodeLayB3C_with`, `nodeLayB3CH_with`,
  `staticOk6HC_with`, and `guard6H_with` (the deployed guard at the H(0) layout's pointer cache and base).
* **Data bindings** (B-S2): `base6H_P`, `base6H_with` (the base reads `layQ6H`, `progQ6_6H` and `phiP6H`),
  `phiTableAt` with the H(0) tables' pins `phiPlainTable6H_at`, `phiEvenTable6H_at`,
  `phiOddTable6H_at` (the H(0) blocks and sizes; negative `phiTable6H_sizes_ne`), the assembly pins
  `phiEven6H_at`, `phiOdd6H_at`, `phiPair6H_at`, `phiP6H_at` (C4-r2), `layPAt` with `layP6H_at`, and
  `layQ6H_with`. `layR6H` is not pinned (its equation lemma decodes the layout hex): a leader `cstOf6` in
  it is caught only by gate G5. Whether the data is right is gate G5's (run time).
* **`laneChkAt L sched lens off`** (A-S4): `laneChk_at`; negative `laneChkAt_count` (the walk
  accepts but an unused plan entry fails the count conjunct).
-/

set_option autoImplicit false

/-! ## M1: the `BITS` classes -/

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig
open Lvm6.Q (Open6Q PE6 bitBase6 ansLane6 qsig6)

/-- **Positive** (template): the leader's classes are the template at the leader's openings, plan, physical plan
and pointer. -/
theorem bitsSpecs6_at (lay : Lay) :
    bitsSpecs6 lay = bitsSpecsAt Lvm6.Q.opensP17 Lvm6.Node.P6 Multiproof.SmallCaps.physicalPlan (pS lay ⟨nK, 0⟩) := by
  unfold bitsSpecs6 sigSpecs6 posSpecs6 posSpec6 posOut usedBits nDraws projectionSpecs6
    bitsSpecsAt sigSpecsAt posSpecsAt posSpecAt posOutAt usedBitsAt nDrawsAt projectionSpecsAt
  with_reducible rfl

/-- **Positive** (`posSpec6H`'s output map): answer bit `z` of lane `l` goes to `posOutH`'s cell for bit
`64 l + z`. -/
theorem posSpec6H_oc (k l z q : ℕ) : (posSpec6H k l).oc z q = posOutH k q (64 * l + z) := by
  unfold posSpec6H
  with_reducible rfl

/-- **Negative** (the template's openings): the H(0) openings are not the leader's. -/
theorem opensP17H_ne : Lvm6.Q.opensP17H ≠ Lvm6.Q.opensP17 := by
  rw [Lvm6.Q.opensP17H_eq, Lvm6.Q.opensP17_eq]
  decide +kernel

/-- **Positive** (`projectionSpecs6H`): each H(0) projection class reads the leader's first stream
cell less 920 (the lanes the H(0) tree removes before the openings), with the leader's row count. -/
theorem projectionSpecs6H_wc_shift :
    projectionSpecs6H.map (fun S ↦ S.wc 0 + 920) = projectionSpecs6.map (fun S ↦ S.wc 0) ∧
      projectionSpecs6H.map BSpec.n = projectionSpecs6.map BSpec.n := by
  unfold projectionSpecs6H projectionSpecs6 Multiproof.SmallCaps.physicalPlanH Multiproof.SmallCaps.physicalPlan
  rw [Lvm6.Q.opensP17H_eq, Lvm6.Q.opensP17_eq, Lvm6.planOfH_P17H_eq, Lvm6.planOf_P17_eq]
  decide +kernel

/-- **Negative** (`projectionSpecs6H`): it does not read the leader's cells. -/
theorem projectionSpecs6H_wc_ne :
    projectionSpecs6H.map (fun S ↦ S.wc 0) ≠ projectionSpecs6.map (fun S ↦ S.wc 0) := by
  unfold projectionSpecs6H projectionSpecs6 Multiproof.SmallCaps.physicalPlanH Multiproof.SmallCaps.physicalPlan
  rw [Lvm6.Q.opensP17H_eq, Lvm6.Q.opensP17_eq, Lvm6.planOfH_P17H_eq, Lvm6.planOf_P17_eq]
  decide +kernel

end Lvm6.Node.Dep

/-! ## S2: the deployed facts -/

namespace Lvm6.V

open Lvm Lvm.Typed Lvm.BitsTab Lvm.E2V Lvm.Loop Lvm6.Node.Dep
open Lvm6.Q (PE6)

/-- **Positive** (`Deployed6H`): it is the template at the H(0) slots (`powAnsH`, the H(0) plan, `bitsSpecs6H`,
`regsOfH`, `KSAliasOkH`). -/
theorem deployed6H_at (Ti : Ty.TInst6) (bs bg : ℕ) :
    Deployed6H Ti bs bg ↔
      Deployed6At powAnsH (Lvm6.Q.planOfH Lvm6.P17H) bitsSpecs6H regsOfH KSAliasOkH Ti bs bg := by
  with_reducible exact
    ⟨fun h ↦ ⟨h.pow, h.cst, h.pub, h.noPub, h.bits, h.regCom, h.regKs, h.grd, h.ks⟩,
      fun h ↦ ⟨h.pow, h.cst, h.pub, h.noPub, h.bits, h.regCom, h.regKs, h.grd, h.ks⟩⟩

/-- **Positive** (`base6H`, S3): the deployed H(0) base carries the H(0) class table. A leader table here is
caught only at run time (`phiChkG`, gate G5); this pins the slot. -/
theorem base6H_P : base6H.P = phiP6H := by
  unfold base6H Lvm6.Node.Ti.tyBaseOfQMH
  with_reducible rfl

/-! ## The guard -/

/-- **The node conjunct with its four H(0)-specific checks abstracted**: PoW blocks `pow`, the QLT table `qlt`, the
`BITS` blocks `bits` and CC's regions `cc` (`nodeLayB3C`, `nodeLayB3CH`). -/
def nodeLayB3With (pow qlt bits cc : Ty.TInst6 → Bool) (Ti : Ty.TInst6) : Bool :=
  pow Ti && qlt Ti && pubCellsB Ti && noPubB Ti && bits Ti && cc Ti

/-- **Positive** (template): the leader's node conjunct at the leader's checks. -/
theorem nodeLayB3C_with (cl : Lay) (cp : Lvm.Loop.Build.Ptr) (Ti : Ty.TInst6) :
    nodeLayB3C cl cp Ti = nodeLayB3With (fun T ↦ powAuxInB T.lay) (fun T ↦ qltCstBF T.lay)
      (fun T ↦ bitsAuxInBC cl cp T.lay) ccRegsRB Ti := by
  unfold nodeLayB3C nodeLayB3With
  with_reducible rfl

/-- **Positive** (`nodeLayB3CH`): the H(0) node conjunct at the H(0) checks. -/
theorem nodeLayB3CH_with (cl : Lay) (cp : Lvm.Loop.Build.Ptr) (Ti : Ty.TInst6) :
    nodeLayB3CH cl cp Ti = nodeLayB3With (fun T ↦ powAuxInBH T.lay) (fun T ↦ qltCstBFH T.lay)
      (fun T ↦ bitsAuxInBCH cl cp T.lay) ccRegsRBH Ti := by
  unfold nodeLayB3CH nodeLayB3With
  with_reducible rfl

/-- **The start-up guard with its two H(0)-specific conjuncts abstracted**: the node conjunct `node` and the `KS`
alias check `ks`; the other eight conjuncts, in order, are the leader's (`staticOk6`, `staticOk6HC`). -/
def staticOk6With (node ks : Ty.TInst6 → Bool) (B : TyBase6) : Bool :=
  Lvm6.Gsp.okBX B.Ti.lay B.Ti.Q && Lvm6.Gsp.regsOkBH B.Ti && phiChkG B.Ti.Q B.Ti.lay B.P &&
    tyLayOkRB B.Ti B.bs B.bg && oneB B.Ti && mapsFitRB B.Ti Ty.L6 && node B.Ti &&
    Lvm6.Gsp.grdBX B.Ti (cellPar6 B.bs B.bg) && ks B.Ti && Lvm6.Gsp.asmB6H B.Ti

/-- **Positive** (`staticOk6HC`): the H(0) guard at the H(0) node conjunct and alias check. -/
theorem staticOk6HC_with (cl : Lay) (cp : Lvm.Loop.Build.Ptr) (B : TyBase6) :
    staticOk6HC cl cp B = staticOk6With (nodeLayB3CH cl cp) ksAliasHBF B := by
  unfold staticOk6HC staticOk6With
  with_reducible rfl

/-- **Positive** (`guard6H`): the deployed H(0) guard is the template at the H(0) checks, on the H(0) layout's
pointer cache and the H(0) base. -/
theorem guard6H_with :
    guard6H = staticOk6With (nodeLayB3CH Lvm6.Node.LayQ.layR6H Lvm6.Node.LayQ.pS0H) ksAliasHBF base6H := by
  unfold guard6H
  rw [staticOk6HC_with]

/-- **Positive** (`base6H`): the deployed H(0) base is built from the H(0) layout, the H(0) program
and the H(0) class table. -/
theorem base6H_with :
    base6H = Lvm6.Node.Ti.tyBaseOfQMH Lvm6.Node.LayQ.layQ6H Lvm6.Node.Ti.progQ6_6H rfl phiP6H := by
  unfold base6H
  with_reducible rfl

/-! ## The data bindings

`guard6H = true` is a run-time fact (gate G5), so a leader value bound in place of H(0) data builds green unless the
binding itself is pinned. The pins below name the H(0) data each binding reads; the negatives are the expansion
sizes, which differ from the leader's. -/

/-- A class table: the hex blocks `hexes`, joined, decoded, expanded to `n` bytes and read as lines with `g` groups
(`phiPlainTable6`, `phiEvenTable6`, `phiOddTable6` and their H(0) forms). -/
def phiTableAt (hexes : List String) (n g : ℕ) : PT :=
  let packed := hexToBytes (String.join hexes)
  match expandRate3Block packed n with
  | some table => PT.ofLines (phbLines table) g
  | none => PT.ofClsF #[] #[] 0

/-- **Positive** (`phiPlainTable6H`): the H(0) plain table, at the H(0) blocks and the H(0) size. -/
theorem phiPlainTable6H_at : phiPlainTable6H = phiTableAt [pairPlainHexH0, pairPlainHexH1, pairPlainHexH2,
    pairPlainHexH3, pairPlainHexH4, pairPlainHexH5, pairPlainHexH6, pairPlainHexH7, pairPlainHexH8, pairPlainHexH9,
    pairPlainHexH10] 4283679 2 := by
  unfold phiPlainTable6H phiTableAt
  dsimp only
  split <;> rename_i h <;> rw [h]

/-- **Positive** (`phiEvenTable6H`). -/
theorem phiEvenTable6H_at : phiEvenTable6H = phiTableAt [pairEvenHexH0, pairEvenHexH1, pairEvenHexH2,
    pairEvenHexH3, pairEvenHexH4, pairEvenHexH5] 3173382 0 := by
  unfold phiEvenTable6H phiTableAt
  dsimp only
  split <;> rename_i h <;> rw [h]

/-- **Positive** (`phiOddTable6H`). -/
theorem phiOddTable6H_at : phiOddTable6H = phiTableAt [pairOddHexH0] 384057 0 := by
  unfold phiOddTable6H phiTableAt
  dsimp only
  split <;> rename_i h <;> rw [h]

/-- **Positive** (`phiEven6H`): the H(0) even group is the H(0) even table's. -/
theorem phiEven6H_at : phiEven6H = phiEvenTable6H.gk.getD 0 default := by
  unfold phiEven6H
  with_reducible rfl

/-- **Positive** (`phiOdd6H`): the H(0) odd group is the H(0) odd table's. -/
theorem phiOdd6H_at : phiOdd6H = phiOddTable6H.gk.getD 0 default := by
  unfold phiOdd6H
  with_reducible rfl

/-- **Positive** (`phiPair6H`): the H(0) plain table paired with the H(0) twin groups. -/
theorem phiPair6H_at : phiPair6H = pairedTable phiPlainTable6H phiEven6H phiOdd6H := by
  unfold phiPair6H
  with_reducible rfl

/-- **Positive** (`phiP6H`): the H(0) paired table with the diagonal entries of the (shared) diagonal groups. -/
theorem phiP6H_at : phiP6H = addPhiEntries phiPair6H (diagGroups6.flatMap DiagGroup.ents) := by
  unfold phiP6H phiDiagEntries6H
  with_reducible rfl

/-- **Negative** (the sizes): none of the H(0) expansion sizes is the leader's. -/
theorem phiTable6H_sizes_ne : (4283679 : ℕ) ≠ 4318602 ∧ (3173382 : ℕ) ≠ 3380790 ∧ (384057 : ℕ) ≠ 404426 := by
  decide

end Lvm6.V

namespace Lvm6.Node.LayQ

open Lvm Lvm.Loop Lvm.Typed Lvm.QSig Lvm6.Node.Dep Lvm6.LayData

/-- The decoded layout parameters of a hex string (`layP6`, `layP6H`). -/
def layPAt (hex : String) : Option LayP := LayP.ofHex hex

/-- **Positive** (`layP6H`): the H(0) layout parameters, from the H(0) hex. -/
theorem layP6H_at : layP6H = layPAt Lvm6.Data.layHexH := by
  unfold layP6H layPAt
  with_reducible rfl

/-- **Positive** (`layQ6H`): the deployed H(0) layout, from the H(0) layout without aux blocks and the H(0)
parameters. -/
theorem layQ6H_with : layQ6H = layQOfH layR6H layP6H := by
  unfold layQ6H
  with_reducible rfl

end Lvm6.Node.LayQ

/-! ## S4: the lane check -/

namespace Lvm6.Node

/-- The lane check with its levels, schedule, lengths and entry-2 offset abstracted (`laneChk`, `laneChkH`). -/
def laneChkAt (L : List V.Lev) (sched : List V.Item) (lens : List ℕ) (off : ℕ) : Bool :=
  laneWalk L sched lens (off / 8 + 5) off 0 (off / 8 + 5) && (V.queriesOf L sched == lens.length)

/-- **Positive** (template): the leader's check is the template at `P17`. -/
theorem laneChk_at : laneChk = laneChkAt P17.levs (sched6 P17) lens2 off2 := rfl

/-- **Negative** (the count conjunct): an empty schedule walks, but a plan entry left unused fails the check. -/
theorem laneChkAt_count : laneChkAt [] [] [0] 0 = false := by decide

end Lvm6.Node

