-- New for every H(0) (Δ5 C3): positive and negative controls of the node plumbing over an H(0) child
-- (`Lvm6NodeQH`, `Lvm6NodeDeployH`, `Lvm6NodeBuildFH`).
import Lvm6NodeBuildFH
import Lvm6ControlsQH
import Lvm6StmtH

/-!
# Controls of the H(0) node plumbing

Every H(0) lane and index is checked against an independent derivation, and against the leader's value:

* **Lanes** (`aSpH`, `aLinkH`, `aTyH`; CC's `inpDH.aRing`): each is the leader's lane less
  `23 · (layEnd layerTape − layEnd layerTapeH) = 23 · (492 − 452) = 920`, the lane length of what the 23 H(0)
  layers drop (`layEnd_layerTape_18`, `layEnd_layerTapeH_18`). `aTreeH = aTree` (`aTreeH_eq`, `Lvm6NodeLaneH`).
* **Item indices** (`iSH … iLevH`): the leader's less `23 · (|layerTape| − |layerTapeH|)`.
* **`Bh`**: `= nBlk (hashedLen6 P6H)` (`rfl`), `= 2,967`, `≠ 3,021` (the leader's).
* **`ksTH`, `ksPH`**: the digest row is `Bh − 1`, not the leader's `3,020`; the `md` alias cell's target moves by
  `54 = 3,021 − 2,967`. `ksPH_ok` (`Lvm6NodeDeployH`) is the positive interface check.
* **`nodeStaticG`**: rejects a grind above 64 (`nodeStaticBH_true` is the positive one).
* `progQ6HF_eq`, `tiOfLQH_eq`, `ksWTH_eq` (`Lvm6NodeBuildFH`) are the builder bridges.

What is not evaluated in the kernel, because it exceeds the build's memory limit (DEFENCE-C1 §C3 records the
compiled-evaluation evidence): CC's opening-level lanes `inpDH.aL j` (each the leader's less 920; the walk past the openings),
`powAnsH`'s length (`846`, the leader's `892`) and the size of `progQ6H` against `progQ6`.
-/

set_option autoImplicit false

namespace Lvm6.ControlsNodeH

open Lvm6 Lvm6.Node Lvm6.Node.Dep Lvm6.QK

/-- The lane length the 23 H(0) layers drop: `23 · (layEnd layerTape − layEnd layerTapeH)` at `κ = 18`. -/
theorem lanes_dropped : 23 * (layEnd (P18.layerTape 18) 0 - layEnd (P17H.layerTapeH 18) 0) = 920 := by
  rw [layEnd_layerTape_18, layEnd_layerTapeH_18]

/-! ## Lanes -/

/-- **Positive (`aSpH`)**: the sponge caller starts the dropped lanes before the leader's. -/
theorem aSpH_derived : aSpH + 23 * (layEnd (P18.layerTape 18) 0 - layEnd (P17H.layerTapeH 18) 0) = aSp := by
  rw [lanes_dropped]
  unfold aSpH partLaneH aSp partLane
  rw [Lvm6.planOfH_P17H_eq, P6, Lvm6.planOf_P17_eq]
  decide +kernel

/-- **Positive (`aLinkH`)**: the link starts the dropped lanes before the leader's. -/
theorem aLinkH_derived : aLinkH + 920 = aLink := by
  unfold aLinkH aLink
  rw [layEnd_shift _ aSpH, layEnd_shift _ aSp, ← aSpH_derived, lanes_dropped]
  omega

/-- **Positive (`aTyH`)**: the typed phases start the dropped lanes before the leader's. -/
theorem aTyH_derived : aTyH + 920 = aTy := by
  unfold aTyH partLaneH aTy partLane
  rw [Lvm6.planOfH_P17H_eq, P6, Lvm6.planOf_P17_eq]
  decide +kernel

/-- **Negative**: the H(0) sponge, link and typed lanes are not the leader's. -/
theorem lanesH_ne : aSpH ≠ aSp ∧ aLinkH ≠ aLink ∧ aTyH ≠ aTy := by
  have h1 := aSpH_derived
  have h2 := aLinkH_derived
  have h3 := aTyH_derived
  rw [lanes_dropped] at h1
  omega

/-! ## CC's stream lanes -/

/-- **Positive (`lanesDH`, `inpDH`)**: CC's ring lane is the leader's less the dropped lanes. -/
theorem inpDH_ring : inpDH.aRing + 920 = inpD.aRing := by
  unfold inpD inpDH mkInp mkInpH geoD geoDH lanesD lanesDH
  rw [Lvm6.planOfH_P17H_eq, Lvm6.planOf_P17_eq]
  decide +kernel

/-- **Negative**: CC's H(0) ring lane is not the leader's. -/
theorem inpDH_ne : inpDH.aRing ≠ inpD.aRing := by
  have := inpDH_ring
  omega

/-! ## Item indices -/

/-- The items the 23 H(0) layers drop. -/
theorem items_dropped : 23 * ((P18.layerTape 18).length - (P17H.layerTapeH 18).length) = 92 := by
  decide +kernel

/-- **Positive (`iSH … iLevH`)**: each part of `sched6H P17H` after the tree starts the dropped items before the
leader's. -/
theorem indicesH_derived :
    iSH + 92 = iS ∧ iScH + 92 = iSc ∧ iSlH + 92 = iSl ∧ iTyH + 92 = iTy ∧ iBusH + 92 = iBus ∧
      iRH + 92 = iR ∧ iOH + 92 = iO ∧ ∀ j < 3, iLevH j + 92 = iLev j := by
  decide +kernel

/-- **Negative**: the indices are not the leader's. -/
theorem indicesH_ne : iSH ≠ iS ∧ iTyH ≠ iTy ∧ iRH ≠ iR := by
  have h := indicesH_derived
  omega

/-! ## The H(0) trace's sponge blocks and the `KS` digest row -/

/-- **Positive (`Bh`)**: the H(0) plan's block count, `2,967`. -/
theorem Bh_eq : Bh = Lvm.KSponge.nBlk (Lvm6.Q.hashedLen6 P6H) ∧ Bh = 2967 :=
  ⟨rfl, Lvm6.Q.blocks_P17H.2.2⟩

/-- **Negative (`Bh`)**: not the leader's `3,021`. -/
theorem Bh_ne : Bh ≠ 3021 := by
  rw [Bh_eq.2]
  decide

/-- **Positive (`ksTH`)**: the digest row is `Bh − 1 = 2,966`; the other targets are the leader's. -/
theorem ksTH_md : ksTH.rowMd = Bh - 1 ∧ ksTH.rowMd = 2966 ∧ { ksTH with rowMd := ksT.rowMd } = ksT := by
  refine ⟨rfl, ?_, rfl⟩
  show Bh - 1 = 2966
  rw [Bh_eq.2]

/-- **Negative (`ksTH`, `ksPH`)**: the digest row is not the leader's, and the `md` alias cell's target moves by
`54 = 3,021 − 2,967`. -/
theorem ksPH_md : ksTH.rowMd ≠ ksT.rowMd ∧ ksPH.cellTgt mdC + 54 = ksP.cellTgt mdC := by
  unfold ksPH ksTH
  rw [Bh_eq.2]
  decide

/-! ## Static Booleans -/

/-- **Negative (`nodeStaticG`)**: a plan with a grind of `65` bits is rejected. -/
theorem nodeStaticG_rejects : nodeStaticG [⟨.fs 0 65, 0⟩] [] = false := by decide

end Lvm6.ControlsNodeH
