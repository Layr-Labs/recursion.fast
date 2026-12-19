import Lvm6NodeSignedSlots
-- New for lvm6 (WP N4-tail phase 3). `dec_of_split`'s `htail` from the node's CC part: N4-split's opening slots
-- (`open_slots`, at `layO`) are CC's level layouts (`MidP.lay_of`, `FinP.lay_of`; lanes `aO_eq`), so
-- `htail_of_cc`'s slot hypotheses are discharged; what is left is named (`ClaimsOk`, the outputs' values).
import Lvm6NodeTailO
import Lvm6NodeTailHL
import Lvm6NodeSplitOpen
import Lvm6NodeSlots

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
    (QC.layRounds (P17.lvl 0).gFold 5 (Dep.inpD.aL 0) ++ QC.layTail 5 16 12 75 (P17.lvl 0) (QC.wdOf 0) Whir.mid0.ht
        Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (Dep.inpD.aL 0 + 27 * 5)) ++
    ((QC.layRounds (P17.lvl 1).gFold 4 (Dep.inpD.aL 1) ++ QC.layTail 4 12 6 46 (P17.lvl 1) (QC.wdOf 1) Whir.mid1.ht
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

-- M-c7f: stage 1's `htail_split`/`dec_of_node` (at `Dep.inpD`, four phase outputs; no user) are removed; the
-- stage-2 forms are `Fin.htail_fin`/`Fin.dec_fin` (over the ride's outputs, `Lvm6NodeTailR`).

end Lvm6.Node.Split
