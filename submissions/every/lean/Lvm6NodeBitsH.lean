-- New for every H(0) (Δ5 C4). The H(0) circuit's `BITS` classes (`Lvm6NodeBits` over the H(0) openings
-- `opensP17H`, the H(0) plan and physical plan, and `Q_sig`'s pointer `pSH`), and the guard's Bool that the layout
-- holds them. Additive: no existing definition changes.
import Lvm6NodeBits
import Lvm6NodeMaps
import Lvm6NodeSlotsH
import Lvm6NodeGuardBH
import SmallCapsLayerStaticH

/-!
# `BITS` classes of the H(0) circuit (DESIGN-D5 §1.5)

The leader's classes, at the H(0) child:
* **`posSpec6H k l`**: opening `k` of `opensP17H`, answer lane `l < 2`: one row per draw of the opening's position
  group, reading stream cell `sbC + ansLane6 (planOfH P17H) (pd0 + q) + l`, output bits to `Q_link`'s bit cells
  `bitBase6 opensP17H lay6 k + …` (`posOutH`), unused bits to the leader's scratch regions.
* **`sigSpecs6H lay`**: `Q_sig`'s nine classes at `qsig6`'s outputs at `pSH lay ⟨nK, 0⟩`.
* **`projectionSpecs6H`**: one class per H(0) opening, over `physicalPlanH`.
* **`bitsAuxInBH lay`/`bitsAuxInBH_sound`**: after the H(0) PoW blocks, the aux blocks are the rows of
  `bitsRows6H lay`, two a row, in order.
* **`ccRegsRBH`/`ccRegsRBH_sound`**: CC's region claims over the H(0) targets (`regsOfH`: the `KS` regions map by
  `ksPH`, the leader's `ccRegsRB` reads `regsOf`, whose `KS` targets are `ksP`'s).
* **`nodeLayB3H`**: `nodeLayBH`, `bitsAuxInBH`, `ccRegsRBH` (`nodeLayB3` at H(0)).
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig
open Lvm6.Q (opensP17H bitBase6 ansLane6 qsig6)
open Lvm6.Ty (TInst6)

/-- The draws of H(0) opening `k`'s position group. -/
def nDrawsH (k : ℕ) : ℕ := ((opensP17H.getD k default).t + (opensP17H.getD k default).per - 1) /
  (opensP17H.getD k default).per

/-- Answer bits H(0) opening `k`'s positions use per draw. -/
def usedBitsH (k : ℕ) : ℕ := (opensP17H.getD k default).per * (opensP17H.getD k default).h

/-- The output cell of answer bit `n` of draw `q` of H(0) opening `k`: `Q_link`'s position-bit cell, or scratch. -/
def posOutH (k q n : ℕ) : ℕ :=
  let o := opensP17H.getD k default
  if n < usedBitsH k ∧ q * o.per + n / o.h < o.t then
    bitBase6 opensP17H lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBitsH k then
    lay6.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay6.bb + 5120 + 256 * k + q * (128 - usedBitsH k) + (n - usedBitsH k)

/-- **`Q_link`'s position bits at H(0), opening `k`, answer lane `l`**: one row per draw. -/
def posSpec6H (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDrawsH k) + 1, nDrawsH k, (List.range 64).map BOut.bit, true,
    fun q ↦ sbC + ansLane6 (Lvm6.Q.planOfH P17H) ((opensP17H.getD k default).pd0 + q) + l,
    fun z q ↦ posOutH k q (64 * l + z), noPl, 0, by intros; omega⟩

/-- The H(0) position classes: each opening, lanes `0, 1`. -/
def posSpecs6H : List BSpec := (List.range opensP17H.length).flatMap fun k ↦ [posSpec6H k 0, posSpec6H k 1]

/-- **`Q_sig`'s classes in the H(0) circuit** at its outputs (pointer `pSH lay ⟨nK, 0⟩`). -/
def sigSpecs6H (lay : Lay) : List BSpec :=
  let q := qsig6 sigI sigIl sbC (pSH lay ⟨nK, 0⟩)
  SigBits.sigSpecs sigI q.1.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys q.1.2.pa (fun _ ↦ noPl)

/-- The H(0) projection classes (one per H(0) opening, over the H(0) physical plan). -/
def projectionSpecs6H : List BSpec :=
  opensP17H.map (Multiproof.Plan.projectionSpec Multiproof.SmallCaps.physicalPlanH lay6)

/-- **All `BITS` classes of the H(0) circuit.** -/
def bitsSpecs6H (lay : Lay) : List BSpec := (sigSpecs6H lay ++ posSpecs6H) ++ projectionSpecs6H

/-- The rows of every H(0) class, in order (`S`, `x`). -/
def bitsRows6H (lay : Lay) : List (BSpec × ℕ) :=
  (bitsSpecs6H lay).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

/-- **The H(0) `BITS` rows are in the layout**: after the H(0) PoW blocks, the aux blocks are the rows of
`bitsRows6H`, two a row, in order. -/
def bitsAuxInBH (lay : Lay) : Bool := pairsB (lay.aux.drop powAnsH.length) (bitsRows6H lay)

theorem bitsAuxInBH_sound {lay : Lay} (h : bitsAuxInBH lay = true) :
    ∀ S ∈ bitsSpecs6H lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  have hm : (S, x) ∈ bitsRows6H lay :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨w, hb, ho⟩ := pairsB_sound h S x hm
  exact ⟨w, List.mem_of_mem_drop hb, List.mem_of_mem_drop ho⟩

/-- `regTgtH` is `regTgt` on a region whose source is not `KS`. -/
theorem regTgtH_eq {lay : Lay} {r : YReg} (h : r.src ≠ .ks) : regTgtH lay r = regTgt lay r := by
  unfold regTgtH regTgt
  cases hr : r.src <;> simp_all

theorem regsOfH_fst (lay : Lay) (s : YSrc) :
    (lay.yregs.filter fun r ↦ r.src == s) = (regsOfH lay s).map Prod.fst := by
  simp only [regsOfH, List.map_map]
  exact (List.map_id' _).symm

/-- **CC's region claims at H(0), per region**: the `com` regions aligned, the `KS` regions word by word onto their
H(0) targets (`regsOfH`). -/
def ccRegsRBH (Ti : TInst6) : Bool :=
  yDisjB Ti.lay.yregs &&
    (regsOfH Ti.lay .com).all (fun p ↦ decide (p.1.base % 2 ^ p.1.log = 0) && decide (p.2 % 2 ^ p.1.log = 0)) &&
    regAffB Ti .ks Ti.ksW (regsOfH Ti.lay .ks)

theorem ccRegsRBH_sound {Ti : TInst6} (hM : MapsReg Ti) (h : ccRegsRBH Ti = true) :
    QC.RegAff Ti .com Ti.comW (regsOfH Ti.lay .com) ∧ QC.RegAff Ti .ks Ti.ksW (regsOfH Ti.lay .ks) := by
  simp only [ccRegsRBH, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, ha⟩, hk⟩ := h
  refine ⟨⟨regsOfH_fst Ti.lay .com, fun p hp ↦ ⟨(ha p hp).1, (ha p hp).2, fun i hi ↦ ?_⟩⟩, regAffB_sound hk⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .com), (r, regTgtH Ti.lay r) = p := by
    simpa [regsOfH] using hp
  rw [List.mem_filter] at hr
  have hs : r.src = .com := by simpa using hr.2
  rw [regTgtH_eq (by rw [hs]; decide), hM.1, regW6_affine _ hd hr.1 hs hi]

/-- **The H(0) node layout's facts with the `BITS` classes and CC's regions** (`nodeLayB3` at H(0)). -/
def nodeLayB3H (Ti : TInst6) : Bool := nodeLayBH Ti && bitsAuxInBH Ti.lay && ccRegsRBH Ti

end Lvm6.Node.Dep
