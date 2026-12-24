import Lvm6NodeSignedSlots
import Lvm6NodeTailO
import Lvm6NodeSplit
import Lvm6NodeSplitOpen
import Lvm6NodeDeploy
import Lvm6NodeSlots
import Lvm6AsmRing
import Lvm6WhirSum
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge
import Lvm6NodeTail

section
-- Lvm6NodeFin
section
-- Lvm6NodeTailHS
section
-- Lvm6NodeTailHL
-- New for lvm6 (WP N4-tail phase 2, RV4 M4 (c)). CC's stream inputs (`Inp`: the ring phase's lane, the levels'
-- lanes, claim 0's point and value cells) are at the lanes of N4-split's simulation (`partLane`), at `inpD`.

/-!
# CC's lanes are the simulation's (WP N4-tail, RV4 M4 (c))

`Inp`'s lanes come from `lanesD` (`walkA` over `sched6 P17`); N4-split's simulation places each part at
`partLane pre` (`Split.split6`'s last conjunct: the state after `preR` sits at `partLane preR`).
**`CCLanes I`** names the agreement, one field per input: `ring` (CC-5′'s lane), `lev` (level `j`'s first lane,
after the ring part and the levels before it), `z0` (claim 0's point: the answers of §6.1's group `G, D`), `y0`
(claim 0's value: §6.1's `E 1`). **`inpD_lanes : CCLanes Dep.inpD`**, by kernel evaluation of closed numbers
(KDN: one `decide +kernel` of the Boolean `ccLanesB`, which also checks N4-split's opening lanes `aO` for
`TailHS.aO_eq`, so the kernel evaluates `lanesD`, the plan and the schedule once, not once per field).
-/

set_option autoImplicit false

namespace Lvm6.Node.Split

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.E2V Lvm6.QK

/-- §6.1's items (`cap, B, G, D, E`): the OOD group's ground draw `G` and the value `E 1`. -/
def iOodG : ℕ := 2
def iY0 : ℕ := 4

/-- **CC's inputs at the simulation's lanes.** -/
structure CCLanes (I : Dep.Inp) : Prop where
  ring : I.aRing = partLane preR
  lev : ∀ j < P17.levels.length, I.aL j = partLane (preO ++ (List.range j).flatMap P17.levelPart)
  z0 : I.z0 = (List.range P17.M).map (QC.ansAt (partLane (P17.commitPart.take iOodG)))
  y0 : I.y0 = [ld2 (partLane (P17.commitPart.take iY0))]

/-- **`CCLanes inpD` and the opening lanes `aO j = inpD.aL j` (`j ≤ jF`) as one Boolean** (KDN). -/
def ccLanesB : Bool :=
  (Dep.inpD.aRing == partLane preR) &&
    (List.range P17.levels.length).all (fun j ↦
      Dep.inpD.aL j == partLane (preO ++ (List.range j).flatMap P17.levelPart)) &&
    decide (Dep.inpD.z0 = (List.range P17.M).map (QC.ansAt (partLane (P17.commitPart.take iOodG)))) &&
    decide (Dep.inpD.y0 = [ld2 (partLane (P17.commitPart.take iY0))]) &&
    (List.range (jF + 1)).all (fun j ↦ aO j == Dep.inpD.aL j)

/-- The one kernel evaluation. -/
theorem ccLanesB_true : ccLanesB = true := by
  simp only [ccLanesB, Dep.inpD, Dep.geoD, Dep.lanesD, partLane, P6,
    planOf_P17_eq, sched6_P17_eq, Q.eLane6_eq_F, aO, prefixOffsets.2.2.2]
  decide +kernel

theorem ccLanesB_spec : CCLanes Dep.inpD ∧ ∀ j < jF + 1, aO j = Dep.inpD.aL j := by
  have h := ccLanesB_true
  simp only [ccLanesB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, h.2⟩

theorem inpD_lanes : CCLanes Dep.inpD := ccLanesB_spec.1

end Lvm6.Node.Split

end

-- New for lvm6 (WP N4-tail phase 3). `dec_of_split`'s `htail` from the node's CC part: N4-split's opening slots
-- (`open_slots`, at `layO`) are CC's level layouts (`MidP.lay_of`, `FinP.lay_of`; lanes `aO_eq`), so
-- `htail_of_cc`'s slot hypotheses are discharged; what is left is named (`ClaimsOk`, the outputs' values).

/-!
# `htail` from the node's CC part (WP N4-tail, phase 3)

* **`MidP.lay_of`**, **`FinP.lay_of`**: a level's opening slots (`MidP.lay`, `FinP.lay`, N4-split) are CC's
  `layRounds ++ layTail` / `layFin` at any parameters the record's fields equal (`MidIs`, `FinIs`); the `P17`
  instances `midIs0…3`, `finIs` (field by field, `decide`) are PF-4's per-level table.
* **`aO_eq`**: N4-split's opening lanes are `inpD`'s (`∀ j ≤ jF, aO j = inpD.aL j`).
* **`layO_eq`**: `layO` is the concatenation of `ccG_tail`'s level layouts at `inpD`.
* **`htail_split`**: `dec_of_split`'s `htail` (V1c's phases) from the CC part's rows (`OkAt` of `ccG`, gate on),
  the simulation hypotheses (`hw`, `hM`, `hpow`), and, per output tuple, `ClaimsOk` (CC's claim gadgets compute
  the placed claims, `λ₀`'s cell, `MA 24`), the slice points' lengths, `|ty| ≤ 7` and the input cells' values.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters

/-! ## Levels: N4-split's records against CC's layouts -/

/-- A mid level's record has these layout parameters. -/
structure MidIs (q : MidP) (g ℓ ko kq t gO gQ ht wd : ℕ) : Prop where
  g : q.g = g
  ℓ : q.ℓ = ℓ
  ko : q.ko = ko
  kq : q.kq = kq
  t : q.t = t
  gO : q.gO = gO
  gQ : q.gQ = gQ
  ht : q.ht = ht
  wd : q.wd = wd

theorem MidP.lay_of (q : MidP) {g ℓ ko kq t gO gQ ht wd : ℕ} (h : MidIs q g ℓ ko kq t gO gQ ht wd) (a : ℕ) :
    q.lay a = QC.layRounds g ℓ a ++ QC.layTail ℓ ko kq t q.lev q.wdI ht wd q.lvN gO gQ (a + 27 * ℓ) := by
  simp only [MidP.lay, h.g, h.ℓ, h.ko, h.kq, h.t, h.gO, h.gQ, h.ht, h.wd]

/-- The final level's record has these layout parameters. -/
structure FinIs (q : FinP) (nf kq t κ g gq gT ℓ : ℕ) : Prop where
  nf : q.nf = nf
  kq : q.kq = kq
  t : q.t = t
  κ : q.κ = κ
  g : q.g = g
  gq : q.gq = gq
  gT : q.gT = gT
  ℓ : q.ℓ = ℓ

theorem FinP.lay_of (q : FinP) {nf kq t κ g gq gT ℓ : ℕ} (h : FinIs q nf kq t κ g gq gT ℓ) (a : ℕ) :
    q.lay a = QC.layFin nf kq t κ q.lev q.wdI g gq gT ℓ a := by
  simp only [FinP.lay, h.nf, h.kq, h.t, h.κ, h.g, h.gq, h.gT, h.ℓ]

/-! ## The `P17` table (PF-4): `midP j` against W1's `mid_j`, `finPD` against `finD` -/

theorem midIs0 : MidIs (midP 0) Whir.mid0.g 5 Whir.mid0.L.ko Whir.mid0.L.kq Whir.mid0.L.t Whir.mid0.gO
    Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem midIs1 : MidIs (midP 1) Whir.mid1.g 4 Whir.mid1.L.ko Whir.mid1.L.kq Whir.mid1.L.t Whir.mid1.gO
    Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem finIs : FinIs finPD 516 4 29 9 Whir.finD.g Whir.finD.gq 2 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **N4-split's opening lanes are CC's** (`inpD.aL`). -/
theorem aO_eq : ∀ j ≤ jF, aO j = Dep.inpD.aL j :=
  fun j hj ↦ ccLanesB_spec.2 j (Nat.lt_succ_of_le hj)

/-- **`layO` is the CC part's level layouts at `inpD`** (`ccG_tail`'s). -/
theorem layO_eq : layO =
    (QC.layRounds (P17.lvl 0).gFold 5 (Dep.inpD.aL 0) ++ QC.layTail 5 16 12 74 (P17.lvl 0) (QC.wdOf 0) Whir.mid0.ht
        Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (Dep.inpD.aL 0 + 27 * 5)) ++
    ((QC.layRounds (P17.lvl 1).gFold 4 (Dep.inpD.aL 1) ++ QC.layTail 4 12 6 45 (P17.lvl 1) (QC.wdOf 1) Whir.mid1.ht
        Whir.mid1.wd (P17.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (Dep.inpD.aL 1 + 27 * 4)) ++
    QC.layFin 516 4 29 9 (P17.lvl 2) 32 9 16 2 4 (Dep.inpD.aL 2)) := by
  rw [layO, MidP.lay_of _ midIs0, MidP.lay_of _ midIs1,
    FinP.lay_of _ finIs, aO_eq 0 (by decide), aO_eq 1 (by decide),
    aO_eq jF le_rfl]
  rfl

/-! ## `htail` -/

/-- The placed claims of §6.5 at the ring cells' maps (`claimOf6`'s list). -/
def csOf (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) : List StackClaim6 :=
  placeRing (ringOf (sl.getD 0 ⟨[], 0⟩) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)))
    (ringOf (sl.getD 1 ⟨[], 0⟩) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))) st

/-- **CC's level-0 claim gadgets compute the placed claims** (on memories with some `Pre` holding at `M`), the `λ₀`
cell is `λ₀` there, and the batch is affine in its 24 variables (W1's `whirSpecD` hypothesis): NODE3 phase 2's
real lanes, CLG's `ClaimAt`, ASM's `claimOf6_mle`. -/
def ClaimsOk (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) : Prop :=
  ∃ Pre : Mem → Prop, Pre M ∧
    List.Forall₂ (fun G cl ↦ QC.ClaimAt Pre cl G) (Dep.claimGs Dep.inpD rp) (csOf M rp sl st) ∧
    (∀ M', Pre M' → ev2 M' rp.lam = ev2 M rp.lam) ∧
    Whir.MA 22 (fun y ↦ (Ring.batch (ev2 M rp.lam) (csOf M rp sl st)).1 (y.drop 5 ++ y.take 5))

section P18t

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (Multiproof.SmallCaps.logicalMem M).k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6 ws)

local notation "πW" => reassemble6 P6 (decode6 P6 ws)

include hw hM hpow in
/-- **`dec_of_split`'s `htail`** (V1c's phases `ringPhase6`, `whirP`) from the node's CC part: its rows hold
(`OkAt` of `ccG` at its pointer, gate on); per output tuple, `ClaimsOk` for every ring-cell record, the slice
points' lengths, at most 7 typed claims and the input cells (`inpD.svT`, `svS`, `vs`) holding the values. -/
theorem htail_split {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (terminalCc Dep.inpD Dep.ccbC Dep.gateC) pc)
    (hg : Dep.gateC.val M = 1)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ c0 ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      [List.ofFn (K.toS 18 (hdrOf6 πW).h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [Dep.inpD.svT.map (ev2 M), Dep.inpD.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) =
          Dep.inpD.vs.map (ev2 M))
    (hcl : ∀ c0 ot os lk oy, Pt ot → Ps os → Pl lk → Py oy → ∀ rp : QC.RingPhC,
      ClaimsOk M rp [(K.toS 18 (hdrOf6 πW).h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy))) :
    ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6 πW).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Whir.whirP cl) (segO ws) = some (.ret true) := by
  intro c0 _ ot os lk oy hot hos hlk hoy
  obtain ⟨rp, l0, l1, s1, s2, hR, h0, n0, h1, n1, g1, g2, hF⟩ :=
    ccG_tail Dep.inpD Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨pR, nR, eR⟩ := ringSlots_layered hw hM hpow
  obtain ⟨pW, eW⟩ := openingSlots_layered hw hM hpow
  have hring : Dep.inpD.aRing = aRing := inpD_lanes.ring
  rw [← hring] at pR eR
  rw [layO_eq] at pW eW
  refine htail_of_cc hR pR nR eR pW eW (rowsF_segO ws) hsh hty
    (fun ot os lk oy a b c d ↦ hval c0 ot os lk oy a b c d) (fun ot os lk oy a b c d cl hrep ↦ ?_) ot os lk oy
    hot hos hlk hoy
  obtain ⟨Pre, hPre, hGs, hlc, hma⟩ := hcl c0 ot os lk oy a b c d rp
  exact whir_of_ring hrep Pre hPre l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2
    n0 n1 _ _ _ h0 h1 s1 s2 g1 g2
    (hF _ Pre (ev2 M rp.lam) hGs hlc hma)

include hw hM hpow in
/-- **V1's decision from the node** (V1c's phases): `dec_of_split` with `htail_split`. Left: the phase runs
(`node6E_har`: tree, sponge caller, link, typed at `hdrOf6 πW`), the CC part's rows, and per output tuple the
shapes, `|ty| ≤ 7`, the input cells' values and `ClaimsOk`. -/
theorem dec_of_node {tyOf : Hdr → Lvm6.Ty.TyInst6} {vk : Digest} {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hT : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 3021 3471 3936)) Pl)
    (hY : Runs M (layItems Lvm6.QD.tyItems aTy)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6 πW)).Ti L (tyOf (hdrOf6 πW)).pw (tyOf (hdrOf6 πW)).acc) Py)
    {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (terminalCc Dep.inpD Dep.ccbC Dep.gateC) pc)
    (hg : Dep.gateC.val M = 1)
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ c0 ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      [List.ofFn (K.toS 18 (hdrOf6 πW).h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [Dep.inpD.svT.map (ev2 M), Dep.inpD.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) =
          Dep.inpD.vs.map (ev2 M))
    (hcl : ∀ c0 ot os lk oy, Pt ot → Ps os → Pl lk → Py oy → ∀ rp : QC.RingPhC,
      ClaimsOk M rp [(K.toS 18 (hdrOf6 πW).h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy))) :
    F6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ringPhase6 (fun _ cl ↦ Whir.whirP cl)) P17 vk πW
      (accOf P17 πW (decode6 P6 ws)) = true :=
  dec_of_split_layered hw hM hpow hL hT hS hK hY (htail_split hw hM hpow hcc hg hsh hty hval hcl)

end P18t

end Lvm6.Node.Split

end

section
-- Lvm6NodeFinMA
-- New for lvm6 (WP NODE5a). The batch's `MA` hypothesis of CC's final level (`ClaimsOk`'s last field) from
-- weights that are multiaffine at every length: any coordinate, any rotation, the batch, the ring claims.

/-!
# Multiaffine at every length (WP NODE5a)

`ccG_tail` asks `Whir.MA 24 (fun y ↦ (batch λ cs).1 (y.drop 6 ++ y.take 6))`: affine in each of the first 24
coordinates of a point of **any** length. This follows when each weight is `IsMA ν` for every `ν`:
* **`IsMA.coord`**: `IsMA μ f` is affine in the coordinate after any prefix (points of length `μ`).
* **`MA_of_coord`**: `MA n g` from affinity after every prefix shorter than `n`.
* **`MA_rot`**: `∀ ν, IsMA ν f` gives `MA n` of `f` at the rotated point `y.drop k ++ y.take k` (any `n`, `k`).
* **`isMA_batch`**: the batch of claims multiaffine at every length is so.
* **`isMA_ringOf`**: a ring claim (`ringOf`) is multiaffine at every length (`ringWeight_eq`: the weight's folds as
  `idxSum` of zipped products; the same statement as `Lvm6RingMap`'s private `ringWeight_fold`, re-proved here).
-/

set_option autoImplicit false

namespace Lvm6.Node.Fin

open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.Ring

/-- **Affine in any coordinate**: on points of length `μ`, an `IsMA μ` function is affine in the coordinate after
any prefix `P`. -/
theorem IsMA.coord : ∀ (P : List E2) {μ : ℕ} {f : List E2 → E2}, IsMA μ f → ∀ (S : List E2) (X : E2),
    P.length + 1 + S.length = μ → f (P ++ X :: S) = (1 + X) * f (P ++ 0 :: S) + X * f (P ++ 1 :: S)
  | [], μ, f, h, S, X, hl => by
    obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by simp only [List.length_nil] at hl; omega⟩
    exact h.1 X S (by simp only [List.length_nil] at hl; omega)
  | p :: P, μ, f, h, S, X, hl => by
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
    obtain ⟨haff, h0, h1⟩ := h
    have hY : ∀ Y : E2, (P ++ Y :: S).length = m := fun Y ↦ by simp only [List.length_append, List.length_cons]; omega
    have e0 := IsMA.coord P h0 S X (by omega)
    have e1 := IsMA.coord P h1 S X (by omega)
    beta_reduce at e0 e1
    simp only [List.cons_append]
    rw [haff p _ (hY X), haff p _ (hY 0), haff p _ (hY 1), e0, e1]
    ring

/-- **`MA n` coordinate by coordinate**: affine after every prefix shorter than `n`. -/
theorem MA_of_coord : ∀ (n : ℕ) (g : List E2 → E2),
    (∀ (P : List E2) (X : E2) (x : List E2), P.length < n →
      g (P ++ X :: x) = (1 - X) * g (P ++ 0 :: x) + X * g (P ++ 1 :: x)) → Whir.MA n g
  | 0, _, _ => trivial
  | n + 1, g, h => ⟨fun X x ↦ h [] X x (Nat.succ_pos n), fun X ↦ MA_of_coord n (fun x ↦ g (X :: x))
      fun P Y x hP ↦ h (X :: P) Y x (by simp only [List.length_cons]; omega)⟩

/-- A rotation moves a coordinate to another place and keeps the rest. -/
theorem rot_split (k : ℕ) (P x : List E2) : ∃ A B : List E2, A.length + 1 + B.length = P.length + 1 + x.length ∧
    ∀ Y : E2, (P ++ Y :: x).drop k ++ (P ++ Y :: x).take k = A ++ Y :: B := by
  by_cases hk : k ≤ P.length
  · refine ⟨P.drop k, x ++ P.take k, by simp only [List.length_drop, List.length_append, List.length_take]; omega,
      fun Y ↦ ?_⟩
    rw [List.drop_append_of_le_length hk, List.take_append_of_le_length hk]
    simp only [List.append_assoc, List.cons_append]
  · obtain ⟨j, hj⟩ : ∃ j, k = P.length + 1 + j := ⟨k - P.length - 1, by omega⟩
    refine ⟨x.drop j ++ P, x.take j, by
      simp only [List.length_append, List.length_drop, List.length_take]; omega, fun Y ↦ ?_⟩
    rw [List.drop_append, List.take_append, hj,
      List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
      show P.length + 1 + j - P.length = j + 1 by omega]
    simp only [List.nil_append, List.drop_succ_cons, List.take_succ_cons, List.append_assoc]

/-- **`MA` at a rotated point** from multiaffinity at every length. -/
theorem MA_rot {f : List E2 → E2} (hf : ∀ ν, IsMA ν f) (n k : ℕ) :
    Whir.MA n (fun y ↦ f (y.drop k ++ y.take k)) := by
  refine MA_of_coord n _ fun P X x _ ↦ ?_
  obtain ⟨A, B, -, hAB⟩ := rot_split k P x
  simp only [hAB]
  rw [IsMA.coord A (hf (A.length + 1 + B.length)) B X rfl, CharTwo.sub_eq_add]

/-! ## The batch and the ring claims -/

theorem isMA_polyEval (lam : E2) {ν : ℕ} : ∀ (cs : List Claim), (∀ c ∈ cs, IsMA ν c.1) →
    IsMA ν (fun x ↦ polyEvalF (cs.map fun c ↦ c.1 x) lam)
  | [], _ => (isMA_const 0 ν).congr fun p _ ↦ by simp [polyEvalF]
  | c :: cs, h => by
    have ih := isMA_polyEval lam cs fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    refine ((ih.smul lam).add (h c List.mem_cons_self)).congr fun p _ ↦ ?_
    simp only [List.map_cons, polyEvalF, List.foldr_cons]
    ring

/-- **The batch of claims multiaffine at every length is so.** -/
theorem isMA_batch (lam : E2) (cs : List Claim) (h : ∀ c ∈ cs, ∀ ν, IsMA ν c.1) :
    ∀ ν, IsMA ν (batch lam cs).1 := fun ν ↦
  (isMA_polyEval lam cs fun c hc ↦ h c hc ν).congr fun p _ ↦ (batch_fst lam cs p).symm

/-- The weight's inner fold (as `Lvm6RingMap`'s private `foldl_zip_prod`). -/
theorem foldl_zip_prod' (c : E2) : ∀ (r y : List E2),
    (List.zip r y).foldl (fun product (p : E2 × E2) ↦ product * (1 + p.1 + p.2)) c =
      c * (List.zipWith (fun x z ↦ 1 + x + z) r y).prod
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: r, b :: y => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_prod' _ r y, List.zipWith_cons_cons, List.prod_cons]
    ring

/-- **The ring weight's folds** (as `Lvm6RingMap`'s private `ringWeight_fold`), at a point of any length. -/
theorem ringWeight_eq (y : List E2) : ∀ (cs : List E2) (a : E2) (r : List E2),
    (cs.foldl (fun (acc : E2 × List E2) c ↦
      ((acc.1 + (List.zip acc.2 y).foldl (fun product (p : E2 × E2) ↦
        product * (1 + p.1 + p.2)) c), acc.2.map fun value ↦ value * value)) (a, r)).1 =
      a + idxSum cs fun k ↦ (List.zipWith (fun x z ↦ 1 + x + z) (r.map (· ^ 2 ^ k)) y).prod
  | [], a, r => by simp [idxSum]
  | c :: cs, a, r => by
    rw [List.foldl_cons]
    dsimp only
    rw [ringWeight_eq y cs, foldl_zip_prod', idxSum]
    have e : ((fun x : E2 ↦ x ^ 2 ^ 0) = id) := by funext x; simp
    have e' : ∀ k : ℕ, ((fun x : E2 ↦ x ^ 2 ^ k) ∘ fun value ↦ value * value) =
        fun x ↦ x ^ 2 ^ (k + 1) := fun k ↦ by
      funext x
      simp only [Function.comp]
      rw [← sq, ← pow_mul, pow_succ 2 k, mul_comm]
    simp only [List.map_map, e, List.map_id, e']
    ring

theorem isMA_idxSum {ν : ℕ} : ∀ (cs : List E2) (G : ℕ → List E2 → E2), (∀ k, IsMA ν (G k)) →
    IsMA ν (fun x ↦ idxSum cs fun k ↦ G k x)
  | [], _, _ => (isMA_const 0 ν).congr fun p _ ↦ by simp [idxSum]
  | c :: cs, G, h => ((h 0).smul c |>.add (isMA_idxSum cs (fun k ↦ G (k + 1)) fun k ↦ h (k + 1))).congr
      fun p _ ↦ by simp only [idxSum]

/-- **A ring claim is multiaffine at every length.** -/
theorem isMA_ringOf (c : SliceClaim) (f g : List E2) : ∀ ν, IsMA ν (ringOf c f g).1 := by
  intro ν
  have hz : ∀ k ν, IsMA ν (fun y ↦ (List.zipWith (fun x z ↦ 1 + x + z) (c.pt.map (· ^ 2 ^ k)) y).prod) :=
    fun k ν ↦ isMA_zipProd _ (fun r t ↦ by linear_combination (-(t * (r + 1))) * two_eq_zero_E2) ν _
  have hW : ∀ ν, IsMA ν (fun y ↦ 0 + idxSum (ringCoefficients f g) fun k ↦
      (List.zipWith (fun x z ↦ 1 + x + z) (c.pt.map (· ^ 2 ^ k)) y).prod) := fun ν ↦
    (isMA_idxSum _ _ fun k ↦ hz k ν).congr fun p _ ↦ by rw [zero_add]
  refine (isMA_take hW c.pt.length ν).congr fun p _ ↦ ?_
  simp only [ringOf, ringClaim, Lvm6.Ring.ringWeight, ← ringWeight_eq]
  simp [eqEvalF]

end Lvm6.Node.Fin

end

-- New for lvm6 (WP NODE5a). `htail_split`/`dec_of_node` (N4-tail) for any CC input record `I` whose stream lanes
-- are `inpD`'s (the deployed `inpReal` keeps them), with the per-tuple facts asked only at the commitment's claim.

/-!
# V1's decision from the node's CC part at any inputs (WP NODE5a)

N4-tail's `htail_split`/`dec_of_node` are stated at `Dep.inpD` (LAY3's representative claim data), and their
per-tuple hypotheses `hval`, `hcl` quantify over every `c0`. The deployed circuit runs `ccGI` on `inpReal o lay
…` (NODE3 B1, MBT's `mbPre`), and claim 0 is the commitment's output only. Here:
* **`LanesOf I`**: `I`'s ring and level lanes are `inpD`'s; **`lanesOf_inpReal`** (by unfolding `inpReal`, a
  record update of `inpD`).
* **`ClaimsAt I M rp sl st`**: `ClaimsOk` with `I`'s claim gadgets and `Pre := (· = M)`: `gad` (`ClaimAt` per
  claim) and `ma` (the batch's `MA 24`).
* **`htail_fin`**, **`dec_fin`**: `htail_split`, `dec_of_node` at `I`; `hval`, `hcl` under
  `afterV (commit6 P17) (segC ws) = some (.ret c0)` (weaker hypotheses: the statements are stronger).
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters

/-- **CC's stream lanes are `inpD`'s** (the ring phase's lane, every level's lane). -/
structure LanesOf (I : Dep.Inp) : Prop where
  ring : I.aRing = Dep.inpD.aRing
  lev : ∀ j, I.aL j = Dep.inpD.aL j

/-- **The deployed inputs keep `inpD`'s lanes** (`inpReal` is a record update of `inpD`). -/
theorem lanesOf_inpReal (o : NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) :
    LanesOf (Dep.inpReal o lay z one tv) :=
  ⟨by simp only [Dep.inpReal], fun _ ↦ by simp only [Dep.Inp.aL, Dep.inpReal]⟩

/-- **CC's claim gadgets at `I` compute the placed claims at `M`**, and the batch at `M`'s `λ₀` is affine in its 24
variables (`ccG_tail`'s last hypotheses, `Pre := (· = M)`). -/
structure ClaimsAt (I : Dep.Inp) (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) :
    Prop where
  gad : List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (Dep.claimGs I rp) (csOf M rp sl st)
  ma : Whir.MA 22 (fun y ↦ (Ring.batch (ev2 M rp.lam) (csOf M rp sl st)).1 (y.drop 5 ++ y.take 5))

section P18t

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (Multiproof.SmallCaps.logicalMem M).k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6 ws)

local notation "πW" => reassemble6 P6 (decode6 P6 ws)

include hw hM hpow in
/-- **`dec_of_split`'s `htail`** from the CC part at inputs `I` with `inpD`'s lanes: `htail_split` with `I`'s
cells, and the per-tuple facts at the commitment's claim `c0` only. -/
theorem htail_fin {I : Dep.Inp} (hI : LanesOf I) {c : Ctx} {pc : Ptr}
    (hcc : Dep.OkAt c M (terminalCc I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy →
      [List.ofFn (K.toS 18 (hdrOf6 πW).h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) =
          I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy → ∀ rp : QC.RingPhC,
      ClaimsAt I M rp [(K.toS 18 (hdrOf6 πW).h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy))) :
    ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6 πW).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Whir.whirP cl) (segO ws) = some (.ret true) := by
  intro c0 hc0 ot os lk oy hot hos hlk hoy
  obtain ⟨rp, l0, l1, s1, s2, hR, h0, n0, h1, n1, g1, g2, hF⟩ :=
    ccG_tail I Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨pR, nR, eR⟩ := ringSlots_layered hw hM hpow
  obtain ⟨pW, eW⟩ := openingSlots_layered hw hM hpow
  have hring : I.aRing = aRing := hI.ring.trans inpD_lanes.ring
  rw [← hring] at pR eR
  rw [layO_eq, ← hI.lev 0, ← hI.lev 1, ← hI.lev 2] at pW eW
  refine htail_of_cc hR pR nR eR pW eW (rowsF_segO ws) hsh hty
    (fun ot os lk oy a b c d ↦ hval c0 hc0 ot os lk oy a b c d) (fun ot os lk oy a b c d cl hrep ↦ ?_) ot os lk oy
    hot hos hlk hoy
  have hC := hcl c0 hc0 ot os lk oy a b c d rp
  exact whir_of_ring hrep (· = M) rfl l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2
    n0 n1 _ _ _ h0 h1 s1 s2 g1 g2
    (hF _ (· = M) (ev2 M rp.lam) hC.gad (fun _ h ↦ h ▸ rfl) hC.ma)

include hw hM hpow in
/-- **V1's decision from the node at inputs `I`** (V1c's phases): `dec_of_split` with `htail_fin`. -/
theorem dec_fin {I : Dep.Inp} (hI : LanesOf I) {tyOf : Hdr → Lvm6.Ty.TyInst6} {vk : Digest} {L : Lvm.M3.Lay}
    (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hT : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 3021 3471 3936)) Pl)
    (hY : Runs M (layItems Lvm6.QD.tyItems aTy)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6 πW)).Ti L (tyOf (hdrOf6 πW)).pw (tyOf (hdrOf6 πW)).acc) Py)
    {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (terminalCc I Dep.ccbC Dep.gateC) pc)
    (hg : Dep.gateC.val M = 1)
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy →
      [List.ofFn (K.toS 18 (hdrOf6 πW).h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) =
          I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy → ∀ rp : QC.RingPhC,
      ClaimsAt I M rp [(K.toS 18 (hdrOf6 πW).h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 (hdrOf6 πW).h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy))) :
    F6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ringPhase6 (fun _ cl ↦ Whir.whirP cl)) P17 vk πW
      (accOf P17 πW (decode6 P6 ws)) = true :=
  dec_of_split_layered hw hM hpow hL hT hS hK hY (htail_fin hw hM hpow hI hcc hg hsh hty hval hcl)

end P18t

end Lvm6.Node.Fin

end

-- New for lvm6 (WP NODE5a). CC's 53 claim gadgets at the deployed inputs `inpReal` compute the placed claims
-- (`ClaimsAt`), and the input cells hold the slice and stacked values (`hval`), from the families' representations.

/-!
# CC's claims at the deployed inputs (WP NODE5a)

At `I = inpReal o lay z one tv mo` (the cells of `node6E`'s output `o`, CC's `0`/`1` cells, `ccPre`'s tree values
`tv`, `mbPre`'s mini-bus parts and values `mo`):
* **`claimsAt_real`**: `ClaimsAt I M rp sl st` for the placed claims of the represented outputs (`TreeRep`, `SpRep`,
  `LinkRep`, the typed claims of `node6E_har`): claim by claim, CLG's gadget lemmas (`eqClaim_ok`, `ringClaim_ok`,
  `eqBitsClaim_ok`, `cOut_ok`, `cTied_ok`, `cY/cIn/cM/cX_ok`, `relayClaim_ok`, `sigClaim_ok`, `regClaim_ok` with
  the guard's `RegAff`) and MBS's `mbClaimF_ok` with `mbPartsG_pt`; the batch's `MA 24` from `MA_rot`. Inputs
  beyond the representations: claim 0's weight (`Claim0At.w`), the tables (`Ti.mbT = mbTD Ti.lay`), `L.nuMain = 24`.
* **`vals_real`**: `hval`'s two equations (slice values, stacked values), from the cells' lengths (`OutShape`),
  `ccPre`'s values, `mbPre`'s values, claim 0's value (`Claim0At.v`) and the root lanes (`RootLanes`).
* **`hs_ccPre`**: `ccPre`'s HAR (`0`, `1`, `D⁰_m + eq(ρ, 0)·δ_m`). `hsh_real`, `hty_real`: `hsh`, `hty`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters

variable {c : Ctx} {M : Mem}

/-! ## Residual facts, by name -/

/-- **The lengths of `node6E`'s output cells** (the tree's and the sponge core's slice points and slices, the
caller's scalars, the link's values, the wiring's point). -/
structure OutShape (o : NodeOutE) : Prop where
  treePt : o.tree.pt.length = 18 + 4
  treeS : o.tree.s.length = 64
  spPt : o.sp.pt.length = 12 + 8
  spS : o.sp.s.length = 64
  spV : o.sp.v.length = 25
  vals : o.link.vals.length = 4
  ry : o.ty.wire.ry.length = Lvm.Typed.yVars

/-- **Claim 0 at the cells** (`commit6`'s output): its point is `z₀`'s cells, its value `y₀`'s. -/
structure Claim0At (M : Mem) (c0 : StackClaim6) : Prop where
  w : ∀ X, eqPt (Dep.inpD.z0.map (ev2 M)) X = c0.1 X
  v : [c0.2] = Dep.inpD.y0.map (ev2 M)

/-- **The root claims' values** (tree claims 11–14): the child header's root lanes are the cells `hdrLaneC (3 + m)`. -/
def RootLanes (M : Mem) (h : Digest) : Prop :=
  ∀ m < 4, K.ofLane (dLane h m) = kv M (Dep.hdrLaneC (3 + m))

/-! ## Helpers -/

theorem forall₂_app {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) : List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem forall₂_map_map {α β γ : Type} {R : β → γ → Prop} (l : List α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

theorem bitsF_hi (a k n : ℕ) : (E2V.bitsF (a * 2 ^ k) (k + n) : List E2) = E2V.bitsF 0 k ++ E2V.bitsF a n := by
  rw [← List.take_append_drop k (E2V.bitsF (a * 2 ^ k) (k + n) : List E2), Mb.bitsF_take _ _ _ (by omega),
    Mb.bitsF_drop _ _ _ (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by positivity),
    show a * 2 ^ k = 0 + 2 ^ k * a by ring, Ty.bitsF_add_mul]

theorem ofFn_getD {α : Type} {n : ℕ} (l : List α) (d : α) (hl : l.length = n) :
    List.ofFn (fun i : Fin n ↦ l.getD i d) = l := by
  subst hl
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem _ _ h2]

theorem four_getD {α : Type} (l : List α) (d : α) (hl : l.length = 4) :
    [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d] = l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩ <;> simp_all

/-- `placeRing` on the stacked claims: claim 0, the tree's ring claim, the 12 tree claims, the sponge's ring claim,
the rest. -/
theorem csOf_eq (M : Mem) (rp : QC.RingPhC) (sa sb : SliceClaim) (c0 : StackClaim6) (t s : TreeOut)
    (ty : List StackClaim6) (ht : t.claims.length = 12) :
    csOf M rp [sa, sb] (stackedOf c0 t s ty) = c0 :: ringOf sa (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) ::
      (t.claims ++ ringOf sb (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M)) :: (s.claims ++ ty)) := by
  have e1 : (stackedOf c0 t s ty).take 1 = [c0] := rfl
  have e2 : ((stackedOf c0 t s ty).drop 1).take 12 = t.claims := by
    show (t.claims ++ (s.claims ++ ty)).take 12 = _
    exact List.take_left' ht
  have e3 : (stackedOf c0 t s ty).drop 13 = s.claims ++ ty := by
    show (t.claims ++ (s.claims ++ ty)).drop 12 = _
    exact List.drop_left' ht
  simp only [csOf, placeRing, e1, e2, e3, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append,
    List.cons_append, List.nil_append, List.append_assoc]

theorem toS_claims_len (h : Digest) (ot : K.TreeOut) : (K.toS 18 h ot).claims.length = 12 := by
  simp [K.toS, K.treeColsS, K.treeCols]

/-! ## `ccPre` -/

/-- **`ccPre`'s cells**: a zero, a one, and tree claims 3–6's values `D⁰_m + eq(ρ, 0)·δ_m`. -/
theorem hs_ccPre (o : NodeOutE) : Hs c M (Dep.ccPre o) fun pr ↦ ev2 M pr.1 = 0 ∧ ev2 M pr.2.1 = 1 ∧
    pr.2.2.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.δ.getD m pr.1.re, pr.1.re⟩ +
        ev2 M (o.tree.dd.getD m pr.1) := by
  unfold Dep.ccPre
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (QC.hs_eqAtG hz (ev2_one' hone) o.tree.ρ 0) fun e he ↦
      hs_bind (QC.hs_mapB_eq (g := fun m ↦ E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 *
          ev2 M ⟨o.tree.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.dd.getD m z)) (List.range 4)
        fun m _ ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ ?_) fun tv htv ↦
        hs_pure ⟨QC.ev2_of_zero hz, ev2_one' hone, htv⟩
  rw [ev2_mul hr, he]

/-! ## The claims -/

theorem bitsF4_of_lt8 {m : ℕ} (hm : m < 8) : (E2V.bitsF m 4 : List E2) = E2V.bitsF m 3 ++ [0] := by
  rw [← List.take_append_drop 3 (E2V.bitsF m 4 : List E2), Mb.bitsF_take _ _ _ (by omega),
    Mb.bitsF_drop _ _ _ (by omega), show 4 - 3 = 1 by rfl, show m / 2 ^ 3 = 0 by omega]
  rfl

/-- **Tree claims 2–13** (`treeClaimGs`, zero-midstate `D = 24, S = 1`): `ρ ‖ 0 ‖ bits(m, 3) ‖ 0` as
`ρ ‖ bits(2m, 5)`, and the root claims' `bits(0, 18) ‖ bits(4 + m, 3) ‖ 0` as `bits((4 + m)·2^18, 22)`. -/
theorem tree_ok {I : Dep.Inp} {ot : K.TreeOut} (h : Digest) (eR : I.tRho.map (ev2 M) = ot.ρ) :
    List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (Dep.treeClaimGs I) (K.toS 18 h ot).claims := by
  have e8 : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := List.range_add (n := 4) (m := 4)
  simp only [Dep.treeClaimGs, K.toS, K.treeColsS, K.treeCols, e8, List.map_append, List.map_map,
    List.append_assoc]
  refine forall₂_app (forall₂_map_map _ _ _ fun m hm ↦ ?_)
    (forall₂_app (forall₂_map_map _ _ _ fun m hm ↦ ?_) (forall₂_map_map _ _ _ fun m hm ↦ ?_))
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.ρ (2 * m) 5 0 (fun _ hM ↦ by rw [hM]; exact eR)).congr
      fun X ↦ ?_
    show eqPt (ot.ρ ++ E2V.bitsF (2 * m) 5) X = eqPt (ot.ρ ++ ([0] ++ (E2V.bitsF m 3 ++ [0]))) X
    rw [show (5 : ℕ) = 4 + 1 from rfl, E2V.bitsF_two_mul, bitsF4_of_lt8 (by omega)]
    rfl
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.ρ (2 * (4 + m)) 5 0
      (fun _ hM ↦ by rw [hM]; exact eR)).congr fun X ↦ ?_
    show eqPt (ot.ρ ++ E2V.bitsF (2 * (4 + m)) 5) X = eqPt (ot.ρ ++ ([0] ++ (E2V.bitsF (4 + m) 3 ++ [0]))) X
    rw [show (5 : ℕ) = 4 + 1 from rfl, E2V.bitsF_two_mul, bitsF4_of_lt8 (by omega)]
    rfl
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) [] [] ((4 + m) * 2 ^ 18) 22 0 (fun _ _ ↦ rfl)).congr fun X ↦ ?_
    show eqPt ([] ++ E2V.bitsF ((4 + m) * 2 ^ 18) 22) X = eqPt (E2V.bitsF 0 18 ++ E2V.bitsF (4 + m) 3 ++ [0]) X
    rw [List.nil_append, show (22 : ℕ) = 18 + 4 from rfl, bitsF_hi, bitsF4_of_lt8 (by omega), List.append_assoc]

/-- The typed claims of `node6E_har` at the cells `o`. -/
noncomputable abbrev tyClaims (Ti : Ty.TInst6) (M : Mem) (o : NodeOutE) : Ty.OpenClaimsE :=
  Ty.typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M))

/-- **CC's 49 claim gadgets at the deployed inputs compute the placed claims**, and the batch is affine in its 22
variables. -/
theorem claimsAt_real {o : NodeOutE} {Ti : Ty.TInst6} {z one : C2} {tv : List C2}
    {h : Digest} {c0 : StackClaim6} {ot : K.TreeOut} {os : K.SpOut} {lk : SP.LinkOut}
    (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hcom : QC.RegAff Ti .com Ti.comW (Dep.regsOf Ti.lay .com))
    (hks : QC.RegAff Ti .ks Ti.ksW (Dep.regsOf Ti.lay .ks))
    (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (hry : o.ty.wire.ry.length = Lvm.Typed.yVars) (h0 : ∀ X, eqPt (Dep.inpD.z0.map (ev2 M)) X = c0.1 X)
    (hT : TreeRep M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk)
    (hpt : ot.en.pt.length = 18 + 4) (hps : os.2.2.2.pt.length = 12 + 8) (rp : QC.RingPhC) :
    ClaimsAt (Dep.inpReal o Ti.lay z one tv) M rp [(K.toS 18 h ot).slices, (SP.spS os lk).slices]
      (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) (Ty.claimsOnStack (tyClaims Ti M o))) := by
  -- the record's fields
  have eZ0 : (Dep.inpReal o Ti.lay z one tv).z0 = Dep.inpD.z0 := by simp only [Dep.inpReal]
  have eTX : (Dep.inpReal o Ti.lay z one tv).treeX = o.tree.pt := by simp only [Dep.inpReal]
  have eTR : (Dep.inpReal o Ti.lay z one tv).tRho = o.tree.ρ := by simp only [Dep.inpReal]
  have eSX : (Dep.inpReal o Ti.lay z one tv).spX = o.sp.pt ++ QC.bitC z one 2 2 := by simp only [Dep.inpReal]
  have eRS : (Dep.inpReal o Ti.lay z one tv).rS = o.sp.r := by simp only [Dep.inpReal]
  have eRM : (Dep.inpReal o Ti.lay z one tv).rhoM = o.sp.ϱm := by simp only [Dep.inpReal]
  have eRP : (Dep.inpReal o Ti.lay z one tv).rhoP = o.link.shift := by simp only [Dep.inpReal]
  have eLL : (Dep.inpReal o Ti.lay z one tv).lamL = o.link.kchal.drop 12 := by simp only [Dep.inpReal]
  have eRY : (Dep.inpReal o Ti.lay z one tv).rY = o.ty.wire.ry := by simp only [Dep.inpReal]
  have eSF : (Dep.inpReal o Ti.lay z one tv).sflatB = Dep.sflatBgOf Ti.lay := by simp only [Dep.inpReal]
  have eSB : (Dep.inpReal o Ti.lay z one tv).sigB = Dep.sigBgOf Ti.lay := by simp only [Dep.inpReal]
  have eCQ : (Dep.inpReal o Ti.lay z one tv).comQs = QC.regQs (Dep.regsOf Ti.lay .com) := by
    simp only [Dep.inpReal]
  have eKQ : (Dep.inpReal o Ti.lay z one tv).ksQs = QC.regQs (Dep.regsOf Ti.lay .ks) := by
    simp only [Dep.inpReal]
  -- the representations
  obtain ⟨-, hρ, -, -, hpT, -⟩ := hT
  obtain ⟨hr, -, hϱs, -, hpS, -⟩ := hS
  obtain ⟨hkc, hsft, -, -⟩ := hK
  obtain ⟨⟨bs, bg, hfsf, hfσ, hwsf, hwσ⟩, -, -⟩ := hlay
  have hsfB : Dep.sflatBgOf Ti.lay = bs := by simp [Dep.sflatBgOf, hfsf]
  have hσb : Dep.sigBgOf Ti.lay = bg := by simp [Dep.sigBgOf, hfσ]
  have hpt' : ot.en.pt.length = 22 := hpt
  have hps' : (SP.spS os lk).slices.pt.length = 22 := by
    show (os.2.2.2.pt ++ E2V.bitsF 2 2).length = 22
    rw [List.length_append, hps, E2V.bitsF_length]
  have hlog : ∀ s, ∀ p ∈ Dep.regsOf Ti.lay s, p.1.log ≤ (o.ty.wire.ry.map (ev2 M)).length := by
    intro s p hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    rw [List.length_map, hry]
    exact QD.ok_log hok r (List.mem_filter.mp hr').1
  have hTX : (Dep.inpReal o Ti.lay z one tv).treeX.map (ev2 M) = ot.en.pt := by rw [eTX, hpT]
  have hc0w : QC.ClaimAt (· = M) c0 (QC.eqClaimG Dep.inpD.z0) := by
    intro c' M' hP x gate _
    rw [hP]
    refine hsA_of_hs (hs_mono (QC.hs_eqClaimG Dep.inpD.z0 x gate) fun r hr ↦ ?_)
    rw [hr, h0]
  have hcs := csOf_eq M rp (K.toS 18 h ot).slices (SP.spS os lk).slices c0 _ (SP.spS os lk)
    (Ty.claimsOnStack (tyClaims Ti M o)) (toS_claims_len h ot)
  refine ⟨?_, ?_⟩
  · rw [hcs]
    simp only [Dep.claimGs, SP.spS, tyClaims, Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons,
      List.map_nil, List.map_map, List.cons_append, List.nil_append, List.append_assoc]
    refine .cons ?_ (.cons ?_ (forall₂_app (tree_ok h (by rw [eTR, hρ]))
      (.cons ?_ (.cons ?_ (forall₂_app (forall₂_map_map _ _ _ fun l _ ↦ ?_)
        (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))))))))))
    -- claim 0
    · rw [eZ0]
      exact hc0w
    -- the tree's ring claim
    · have hR := QC.ringClaim_ok (· = M) 22 (Dep.inpReal o Ti.lay z one tv).treeX rp.ft rp.gt ot.en.pt
        (List.ofFn (K.toS 18 h ot).slices.s) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hTX, rfl, rfl⟩)
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim ot.en.pt.length ot.en.pt _ [] _ _).1 X
      rw [hpt'] <;> rfl
    -- the sponge's ring claim
    · have hSX : (Dep.inpReal o Ti.lay z one tv).spX.map (ev2 M) = (SP.spS os lk).slices.pt := by
        rw [eSX, List.map_append, hpS, QC.bitC_map hz hone] <;> rfl
      have hR := QC.ringClaim_ok (· = M) 22 (Dep.inpReal o Ti.lay z one tv).spX rp.fs rp.gs
        (SP.spS os lk).slices.pt (List.ofFn (SP.spS os lk).slices.s) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))
        (fun _ hM ↦ by rw [hM]; exact ⟨hSX, rfl, rfl⟩)
      refine hR.congr fun X ↦ ?_
      show _ = (Ring.ringClaim (SP.spS os lk).slices.pt.length (SP.spS os lk).slices.pt _ [] _ _).1 X
      rw [hps'] <;> rfl
    -- claim 16
    · exact QC.cOut_ok (· = M) os _ (fun _ hM ↦ by rw [hM]; rw [eRS, eRM, List.map_append, hr, hϱs])
    -- claims 17–41
    · exact QC.cTied_ok (· = M) os l _ (fun _ hM ↦ by rw [hM]; rw [eRS, hr])
    -- claims 42–45
    · exact QC.cY_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cIn_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cM_ok (· = M) lk _ _ (fun _ hM ↦ by rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, hsft]⟩)
    · exact QC.cX_ok (· = M) lk _ _ (fun _ hM ↦ by
        rw [hM]; exact ⟨by rw [eLL, List.map_drop, hkc], by rw [eRP, List.map_take, hsft]⟩)
    -- claim 46 (`S_flat` on `C_rec`)
    · have hg := QC.sflatClaim_ok (· = M) Ti hok bs hfsf hwsf (Dep.inpReal o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 1 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← hsfB, ← eSF] at hg
      exact hg
    -- claim 47 (`σ` on `C_rec`)
    · have hg := QC.sigClaim_ok (· = M) Ti hok bg hfσ hwσ (Dep.inpReal o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 2 0)
        (by rw [List.length_map, hry]; decide) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← hσb, ← eSB] at hg
      exact hg
    -- claims 48, 49
    · have hg := QC.regClaim_ok (· = M) Ti .com Ti.comW _ hcom (Dep.inpReal o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 0 0) (hlog .com) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← eCQ] at hg
      exact hg
    · have hg := QC.regClaim_ok (· = M) Ti .ks Ti.ksW _ hks (Dep.inpReal o Ti.lay z one tv).rY
        (o.ty.wire.ry.map (ev2 M)) ((o.ty.wire.rv.map (ev2 M)).getD 3 0) (hlog .ks) (fun _ hM ↦ by rw [hM]; rw [eRY])
      rw [← eKQ] at hg
      exact hg
  · rw [hcs]
    refine MA_rot (isMA_batch _ _ fun cl hcl ↦ ?_) 22 5
    simp only [List.mem_cons, List.mem_append] at hcl
    rcases hcl with rfl | rfl | hcl | rfl | hcl | hcl
    · exact (fun ν ↦ (isMA_eqPt _ ν).congr (fun p _ ↦ h0 p))
    · exact isMA_ringOf _ _ _
    · simp only [K.toS, List.mem_map] at hcl
      obtain ⟨c', -, rfl⟩ := hcl
      exact (fun ν ↦ isMA_eqPt _ ν)
    · exact isMA_ringOf _ _ _
    · simp only [SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at hcl
      rcases hcl with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
      · exact (fun ν ↦ isMA_eqPt _ ν)
      · exact (fun ν ↦ isMA_eqPt _ ν)
      all_goals
        intro ν
        dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
        exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
    · simp only [tyClaims, Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with (rfl | rfl) | (rfl | rfl)
      · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
      · exact isMA_above _ (isMA_regClaimE _ _ _ _ _)
      · exact isMA_regClaimE _ _ _ _ _
      · exact isMA_regClaimE _ _ _ _ _

/-! ## The values, the shapes, the typed count -/

/-- **`hval` at the deployed inputs**: the slice values are the cells `o.tree.s`, `o.sp.s`; the stacked claims'
values are `inpReal`'s `vs` (claim 0's `y₀`, the tree's, the sponge's, the typed region values). -/
theorem vals_real {o : NodeOutE} {Ti : Ty.TInst6} {z one : C2} {tv : List C2}
    {h : Digest} {c0 : StackClaim6} {ot : K.TreeOut} {os : K.SpOut} {lk : SP.LinkOut}
    (hsh : OutShape o) (hz : ev2 M z = 0)
    (htv : tv.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.dd.getD m z))
    (h0 : [c0.2] = Dep.inpD.y0.map (ev2 M)) (hroot : RootLanes M h)
    (hT : TreeRep M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk) :
    [List.ofFn (K.toS 18 h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
        [(Dep.inpReal o Ti.lay z one tv).svT.map (ev2 M), (Dep.inpReal o Ti.lay z one tv).svS.map (ev2 M)] ∧
      (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) (Ty.claimsOnStack (tyClaims Ti M o))).map (·.2) =
        (Dep.inpReal o Ti.lay z one tv).vs.map (ev2 M) := by
  obtain ⟨hδ, hρ, hdd, -, -, hsT⟩ := hT
  obtain ⟨-, hv, -, hcs, -, hsS⟩ := hS
  obtain ⟨-, -, -, hvals⟩ := hK
  have hzk : kv M z.re = 0 := QC.kv_re_zero hz
  have eK : ∀ x : Cell, ev2 M ⟨x, z.re⟩ = kF (kv M x) := fun x ↦ by rw [QC.ev2_mk, hzk]; rfl
  have eSV : (Dep.inpReal o Ti.lay z one tv).svT = o.tree.s := by simp only [Dep.inpReal]
  have eSS : (Dep.inpReal o Ti.lay z one tv).svS = o.sp.s := by simp only [Dep.inpReal]
  have eVS : (Dep.inpReal o Ti.lay z one tv).vs = Dep.inpD.y0 ++ tv ++
      ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2)) ++ [o.sp.cout] ++ o.sp.v ++
      o.link.vals ++ [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] := by
    simp only [Dep.inpReal]
  have gE : ∀ (l : List C2) (k : ℕ), (l.map (ev2 M)).getD k 0 = ev2 M (l.getD k z) := fun l k ↦ by
    rw [← hz, List.getD_map]
  refine ⟨?_, ?_⟩
  · rw [eSV, eSS]
    show [List.ofFn fun i : Fin 64 ↦ ot.en.s.getD i 0, List.ofFn fun i : Fin 64 ↦ os.2.2.2.s.getD i 0] = _
    rw [ofFn_getD _ _ (by rw [← hsT, List.length_map, hsh.treeS]), ofFn_getD _ _ (by rw [← hsS, List.length_map,
      hsh.spS]), hsT, hsS]
  -- the tree's values
  have eT : (K.toS 18 h ot).claims.map (·.2) = (tv ++
      ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2))).map (ev2 M) := by
    simp only [K.toS, K.treeColsS, K.treeCols, List.map_map, List.map_append, htv,
      List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, ← hdd, ← hρ, ← hδ, ← hzk, List.getD_map, gE]
      ring
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [← hdd, gE]
    · refine List.map_congr_left fun m hm ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, hroot m (List.mem_range.mp hm)]
  -- the sponge's values
  have eS : (SP.spS os lk).claims.map (·.2) = ([o.sp.cout] ++ o.sp.v ++ o.link.vals).map (ev2 M) := by
    have hv25 : (List.range 25).map (fun l ↦ os.2.1.getD l 0) = os.2.1 := by
      have hl : os.2.1.length = 25 := by rw [← hv, List.length_map, hsh.spV]
      have := QC.map_range_getD id os.2.1 0
      rw [hl] at this
      simpa using this
    have hv4 : [lk.2.2.getD 0 0, lk.2.2.getD 1 0, lk.2.2.getD 2 0, lk.2.2.getD 3 0] = lk.2.2 :=
      four_getD _ _ (by rw [← hvals, List.length_map, hsh.vals])
    simp only [SP.spS, SP.cOut, SP.cTied, SP.cY, SP.cIn, SP.cM, SP.cX, Function.comp_def, List.map_cons,
      List.map_append, List.map_map, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [hv25, hv4, ← hcs, ← hv, ← hvals]
  -- the typed values
  have eY : (Ty.claimsOnStack (tyClaims Ti M o)).map (·.2) = [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z,
      o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z].map (ev2 M) := by
    simp only [tyClaims, Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil,
      List.map_append, List.cons_append, List.nil_append, gE]
    rfl
  rw [eVS]
  simp only [stackedOf, List.map_cons, List.map_append, eT, eS, eY, List.append_assoc, List.singleton_append,
    List.cons_append, List.map_nil, List.nil_append, ← h0]

/-- **`hsh` from the cells' lengths.** -/
theorem hsh_real {o : NodeOutE} (hsh : OutShape o) {ot : K.TreeOut} {os : K.SpOut} (hT : TreeRep M o.tree ot)
    (hS : SpRep M o.sp os) : ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8 := by
  obtain ⟨-, -, -, -, hpT, -⟩ := hT
  obtain ⟨-, -, -, -, hpS, -⟩ := hS
  rw [← hpT, ← hpS, List.length_map, List.length_map]
  exact ⟨hsh.treePt, hsh.spPt⟩

/-- **`hty`**: at most 7 typed claims (the four region claims). -/
theorem hty_real (Ti : Ty.TInst6) (o : NodeOutE) :
    (Ty.claimsOnStack (tyClaims Ti M o)).length ≤ 7 := by
  rw [tyClaims, typed_len]; omega

end Lvm6.Node.Fin
