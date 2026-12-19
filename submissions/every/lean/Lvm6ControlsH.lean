-- New for every H(0) (Δ4): positive and negative controls of the H(0) definitions.
import SmallCapsLayoutH
import Lvm6KS6
import Lvm6VTwLH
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
import SmallCapsReaderL
import SmallCapsResourceFrontSize

/-!
# Controls of the H(0) definitions

Each H(0) specification, format and decoder definition with a positive control (it holds of what it should) and a
negative one (it fails, or differs, where it should); the fast twins (`fLayerH` … `FBH`) are tied to the
specification by their `TwinF` and `_eq` theorems, and the wiring of the decision by the `rfl` statements at the end.
Arithmetic controls are over `ZMod 7`, by kernel evaluation.

* `Lvm6.H.hLaneW`: positive `hLaneW_dot` (the dot form of `h_lane_weights`), `hLaneW_ex` (lane 2 is `5`); negative
  `hLaneW_m0m1`: `m₀`, `m₁` are not interchangeable.
* `Lvm6.H.laneRead`: positive `laneRead_ex` (a lane's 64 weights at `eq(z)`); negative `laneRead_lane`: lane 1 is not
  lane 0.
* `Lvm6.H.coverA`, `coverB`, `laneTerm`: positive `cover_sum`; negative `cover_ne`: not without slot 15.
* `Lvm6.H.nextValueH`, `halfA`, `halfB`: positive `nextValueH_dot` (characteristic 2: the next value is
  `⟨Y', X'⟩`); negative `nextValueH_dot_ne` (not over `ZMod 7`).
* `Lvm6.V.laneFormsC`: positive `laneFormsC_getD` (it is `weightedCF` at a unit lane); negative `laneFormsC_ne`: not
  its lane's own term alone.
* `Lvm6.K.layerTailH`, `layer6ShH`, `layer6H`, `layers6H`, `treeLayersH`: positive `fq_layerTailH`, `fq_layer6H`,
  `fq_layers6H`, `fq_treeLayersH` (their reads and draws) with `treeLayersH_tape` (those are the H(0) schedule's);
  `layerTailH_returns` (the claim it hands on is `tailClaimH` of what it reads and draws: value
  `nextValueH v_L m₀ m₁ β eL`, `μ' = instWeightsF s`, weights `Lᵀ(eq(p_hi) ⊗ hLaneW W' eL m₀ m₁ β Σμ')`),
  `tailClaimH_value` (on honest `m₀ m₁ v_L` the weights are `Lᵀ(eq(p_hi) ⊗ Y')` for a `Y'` with value
  `⟨Y', X'⟩`), `treeLayersH_steps` (the H(0) layers are steps `1 … 23`); negative `layerOpsH_ne`, `layerTape_not_H` (not the leader's layer),
  `nextValueH_m0m1` (`m₀`, `m₁` not interchangeable).
* `Lvm6.Shape.layerTapeH`: positive `layerTapeH_len`, `treeLayersH_tape`, `qS_P17H`, `piLen_P17H`; negative
  `layerTapeH_ne`: not the leader's `layerTape`.
* `Lvm6.sched6H`, `P17H`: positive `fsLenOK_P17H`, `qS_P17H`; negative `sched6H_ne`: not `sched6`; `P17H_ne`: not
  `P17`.
* `layoutH`: positive `layoutH_derived`, `groups_P17H`, `counts_P17H`, `frontTable_P17H`, `noncesCoded_P17H`;
  negative `layoutH_not_P17`, `layoutP17_not_H`, `layoutH_packed_ne`.
* `runSmallCapsFastL` and the `…L` decoder: positive at the leader's layout the `…L_P17` (`SmallCapsH`, removed in the
  swap), at `layoutH` `capHitL_H`, `buildCtxL_H`, `finishFastL_H`, `fallbackAnswerTapeL_H`, `physicalOrderL_H`,
  `fallbackVerifierL_H`, `compactL_H` (the H(0) numbers each reads); negative `capHitL_H_ne`, `capHit_leader_misses`,
  `capRegionP17`, `layoutH_packed_ne`.
* `SP.contRows6H`, `SP.spongePhaseH`: positive `contRows6H_derived` (`SmallCapsLayoutH`), `contRows6H_len`,
  `spongePhaseH_P17H`; negative `contRows6H_ne`: not the leader's rows.
* The decision's wiring: `fKHead6HB_layers` (the H(0) tree layers), `fRest6HB_sponge`, `fSpongePhaseHB_rows` (the
  H(0) sponge rows).
-/

set_option autoImplicit false

namespace Lvm6.ControlsH

open Lvm6 Lvm6.V Lvm6.H Multiproof.SmallCaps

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- A sample `W'` (25 lanes) over `ZMod 7`. -/
def W7 : Array (ZMod 7) := (Array.range 25).map fun i => ((i * 3 + 1 : ℕ) : ZMod 7)

/-- A sample `eq(p_L)` (8 slots) over `ZMod 7`. -/
def eL7 : Array (ZMod 7) := (Array.range 8).map fun i => ((i + 2 : ℕ) : ZMod 7)

/-- **Positive**: `hLaneW` has 25 lanes, and lane 2 at the samples (`m₀ = 3`, `m₁ = 5`, `β = 2`, `κ = 4`) is
`h_lane_weights`' formula `λ(W₂ + W₀) + β·eL₅` with `λ = m₁·eL₇·κ`, which is `5` (not `0`: an empty or zero array
fails it). -/
theorem hLaneW_ex : (hLaneW W7 eL7 3 5 2 4).size = 25 ∧
    (hLaneW W7 eL7 3 5 2 4).getD 2 0 = 5 * eL7.getD 7 0 * 4 * (W7.getD 2 0 + W7.getD 0 0) + 2 * eL7.getD 5 0 ∧
    (hLaneW W7 eL7 3 5 2 4).getD 2 0 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Negative**: `m₀` and `m₁` are not interchangeable in `hLaneW`. -/
theorem hLaneW_m0m1 : hLaneW W7 eL7 3 5 2 4 ≠ hLaneW W7 eL7 5 3 2 4 := by decide +kernel

/-- A sample weight vector (1,600 entries) over `ZMod 7`. -/
def w7 : List (ZMod 7) := (List.range 1600).map fun j => ((j % 5 : ℕ) : ZMod 7)

/-- A sample `eq(z)` (64 entries) over `ZMod 7`. -/
def eZ7 : Array (ZMod 7) := (Array.range 64).map fun z => ((z % 3 : ℕ) : ZMod 7)

/-- **Positive**: lane 1 of `laneRead` is `Σ_z eq(z)·w[64 + z]`. -/
theorem laneRead_ex : (laneRead eZ7 w7).getD 1 0 =
    ∑ z ∈ Finset.range 64, eZ7.getD z 0 * w7.getD (64 + z) 0 := by decide +kernel

/-- **Negative**: lanes 0 and 1 of `laneRead` differ (it reads each lane's own 64 weights). -/
theorem laneRead_lane : (laneRead eZ7 w7).getD 1 0 ≠ (laneRead eZ7 w7).getD 0 0 := by decide +kernel

/-- **Negative**: lane 0 of `laneFormsC` is not its own `P₀ = ℓ_{π 0}·corr(ρ₀)` alone (the column sums count). -/
theorem laneFormsC_ne : (laneFormsC (fun r => ((r + 1 : ℕ) : ZMod 7)) W7).getD 0 0 ≠
    W7.getD (Lvm.keccakPi 0) 0 * ((Lvm.rhoA.getD 0 0 + 1 : ℕ) : ZMod 7) := by decide +kernel

/-- **Positive**: an H(0) layer's tape at `κ = 18` has `14` eq rounds, `6` cubic and `3` quadratic rounds, each an
`E, G` pair, between the product's `E, G` and `m₀ m₁`'s `E(2), G` (`2 + 2·23 + 2 = 50` items). -/
theorem layerTapeH_len : (P17H.layerTapeH 18).length = 50 := by decide +kernel

/-- **Negative**: the H(0) layer tape is not the leader's. -/
theorem layerTapeH_ne : P17H.layerTapeH 18 ≠ P17.layerTape 18 := by decide +kernel

/-- **Negative**: the H(0) schedule is not the leader's. -/
theorem sched6H_ne : sched6H P17 ≠ sched6 P17 := by
  intro h
  have := congrArg List.length h
  revert this
  decide +kernel

/-- **Negative**: `P17H` is not `P17` (the query count differs). -/
theorem P17H_ne : P17H ≠ P17 := fun h => by
  have := congrArg Shape.qS h
  revert this
  decide +kernel

/-- **Negative**: the leader's raw layout is not the H(0) schedule's. -/
theorem layoutP17_not_H :
    layoutP17.rawIs (derivedRaw P17H.levs (sched6H P17H) (hdrLen P17H) (piLenOfH P17H)) = false := by
  decide +kernel

/-- **Negative**: the H(0) raw layout is not the leader's schedule's. -/
theorem layoutH_not_P17 :
    layoutH.rawIs (derivedRaw P17.levs (sched6 P17) (hdrLen P17) (piLenOf P17)) = false := by
  rw [sched6_P17_eq]
  decide +kernel

/-- **Negative**: the H(0) compact proof has another size than the leader's. -/
theorem layoutH_packed_ne : layoutH.packed ≠ layoutP17.packed := by decide +kernel

/-- **Positive**: raw offset `109,400` (region 1, the transcript after opening 0) has a place in the H(0) front,
at `57,896`. -/
theorem capRegionH : readFieldPosL layoutH layoutH.frontBytes 109400 32 = some 57896 := by decide +kernel

/-- **Negative**: the leader's regions (its `readFieldPos`, behind its `capHit`) have no place for it. -/
theorem capRegionP17 : readFieldPos layoutH.frontBytes 109400 32 = none := by decide +kernel

/-- **Positive**: the H(0) sponge rows are `2,966` trace rows and the key leaves' `2 × 31`. -/
theorem contRows6H_len : Lvm6.SP.contRows6H.length = 2966 + 62 := by decide +kernel

/-- **Negative**: the H(0) sponge rows are not the leader's (`3,020` trace rows). -/
theorem contRows6H_ne : Lvm6.SP.contRows6H ≠ Lvm6.SP.contRows6 := by
  intro h
  have := congrArg List.length h
  revert this
  decide +kernel

/-- **Positive**: at `P17H` the H(0) sponge phase is its body (the shape test passes). -/
theorem spongePhaseH_P17H (x : Lvm6.Hdr) : Lvm6.SP.spongePhaseH P17H x = Lvm6.SP.spongeBodyH := by
  unfold Lvm6.SP.spongePhaseH
  exact ite_eq_left_of_eq_true _ _ (eq_true (by decide +kernel))

/-- A sample `X'` (25 lanes) over `ZMod 7`. -/
def X7 : Array (ZMod 7) := (Array.range 25).map fun i => ((i * i + 2 : ℕ) : ZMod 7)

/-- **Negative** (`coverA`, `coverB`): the 15 edge slots alone are not the claim; slot 15 (the terms linear in `X'`)
counts. -/
theorem cover_ne : ∑ S ∈ Finset.range 15, coverA X7 S * coverB W7 X7 4 S ≠
    ∑ l ∈ Finset.range 25, laneTerm W7 X7 4 l := by decide +kernel

/-! ## The H(0) layer program: its operations are the schedule's, its next value the next claim's -/

section Ops

open Lvm6.K LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V

/-- The operations of one H(0) layer whose claim has an `n`-coordinate point: the product (47 reads), `s`, `n`
eq-mode rounds, six cubic rounds over `z` (3 reads and a group each), three quadratic slot rounds (2 reads and a
group each), `m₀ m₁` and `β`. -/
def layerOpsH (n : ℕ) : List Op :=
  List.replicate 47 .rd ++ ([.rd, .smp] ++ (prOps n ++ (scOps 2 6 ++ (scOps 1 3 ++
    (List.replicate 2 .rd ++ [.rd, .smp])))))

theorem fq_layerTailH (claim : KClaim E2) (s : E2) (point pHi : List E2) (lv : List E2 × E2) (n : ℕ)
    (h : point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layerTailH claim s point pHi lv)
      (List.replicate 2 .rd ++ [.rd, .smp]) := by
  unfold layerTailH
  exact (fq_e2Reads 2).bind fun _ _ ↦ (fq_e2Sample _).bind_pure fun _ _ ↦ h

/-- The claim the H(0) layer's end hands on, written out: after reading `m₀ m₁` and drawing `β`, the value
`nextValueH v_L m₀ m₁ β eL`, `μ' = instWeightsF s`, the point, and the weights `Lᵀ(eq(p_hi) ⊗ Y')` for
`Y' = hLaneW W' eL m₀ m₁ β κ`, `W' = laneRead (eq p_hi) w`, `κ = Σ μ'`, `eL = eq(p_L)`. -/
def tailClaimH (claim : KClaim E2) (s : E2) (point pHi : List E2) (lv : List E2 × E2) (m0 m1 beta : E2) :
    KClaim E2 :=
  ⟨nextValueH lv.2 m0 m1 beta (eqKernelAF lv.1), instWeightsF s, point,
    linearTransposeF (outerUGF (eqKernelAF pHi) (hLaneW (laneRead (eqKernelAF pHi) claim.weights)
      (eqKernelAF lv.1) m0 m1 beta (sumF (instWeightsF s))))⟩

/-- **Positive** (`layerTailH`): its result is `tailClaimH` of the values it reads (`m₀ = m[0]`, `m₁ = m[1]`) and the
challenge it draws. -/
theorem layerTailH_returns (claim : KClaim E2) (s : E2) (point pHi : List E2) (lv : List E2 × E2) :
    layerTailH claim s point pHi lv = (e2Reads 2 >>= fun m ↦ e2Sample gC2 >>= fun beta ↦
      pure (tailClaimH claim s point pHi lv (m.getD 0 0) (m.getD 1 0) beta)) := by
  unfold layerTailH tailClaimH
  with_reducible rfl

/-- **Positive** (`layerTailH`'s value and weights): on the honest `m₀ = A₀`, `m₁ = A₁` and `v_L = A₀B₀ + A₁B₁` of a
slot claim `X'` (`halfA`, `halfB` at `eL = eq(p_L)`, `W'`, `κ` of `tailClaimH`), the claim handed on has weights
`Lᵀ(eq(p_hi) ⊗ Y')` for a `Y'` with value `⟨Y', X'⟩`. -/
theorem tailClaimH_value (claim : KClaim E2) (s : E2) (point pHi : List E2) (lv : List E2 × E2) (X : Array E2)
    (beta : E2)
    (hv : lv.2 = halfA (eqKernelAF lv.1) X 0 * halfB (eqKernelAF lv.1) (laneRead (eqKernelAF pHi) claim.weights) X
        (sumF (instWeightsF s)) 0 +
      halfA (eqKernelAF lv.1) X 1 * halfB (eqKernelAF lv.1) (laneRead (eqKernelAF pHi) claim.weights) X
        (sumF (instWeightsF s)) 1) :
    ∃ Y : Array E2,
      (tailClaimH claim s point pHi lv (halfA (eqKernelAF lv.1) X 0) (halfA (eqKernelAF lv.1) X 1) beta).weights =
        linearTransposeF (outerUGF (eqKernelAF pHi) Y) ∧
      (tailClaimH claim s point pHi lv (halfA (eqKernelAF lv.1) X 0) (halfA (eqKernelAF lv.1) X 1) beta).value =
        ∑ l ∈ Finset.range 25, Y.getD l 0 * X.getD l 0 := by
  refine ⟨_, rfl, ?_⟩
  simp only [tailClaimH]
  rw [hv]
  exact nextValueH_dot _ _ _ _ _

/-- **Negative** (`layerTailH`'s value): `m₀` and `m₁` are not interchangeable (`m₀ ≠ m₁`, `β ∉ {0, 1}`). -/
theorem nextValueH_m0m1 {F : Type} [Field F] (vL m0 m1 beta : F) (eL : Array F) (hm : m0 ≠ m1) (hb0 : beta ≠ 0)
    (hb1 : beta ≠ 1) : nextValueH vL m0 m1 beta eL ≠ nextValueH vL m1 m0 beta eL := by
  intro h
  unfold nextValueH at h
  have h' : (m0 - m1) * (beta * (1 - beta)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact hm (sub_eq_zero.mp h1)
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hb0 h2
    · exact hb1 (sub_eq_zero.mp h2).symm

/-- **Positive** (`treeLayersH`): the tree's layers are layer 0 (`layer6K`), then the H(0) layers at the steps
`List.range' 1 23`, which are `1 … 23`. -/
theorem treeLayersH_steps (κ : ℕ) (claim : KClaim E2) :
    treeLayersH κ claim = (layer6K κ 0 claim >>= fun c ↦ layers6H κ (List.range' 1 23) c) ∧
      List.range' 1 23 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
  refine ⟨?_, rfl⟩
  unfold treeLayersH
  with_reducible rfl

/-- **Positive** (`layer6ShH`, `layer6H`, `layerTailH`): an H(0) layer reads and draws `layerOpsH`. -/
theorem fq_layer6H (κ step : ℕ) (claim : KClaim E2) (n : ℕ) (h : claim.point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layer6H κ step claim) (layerOpsH n) := by
  subst h
  unfold layer6H layer6ShH
  exact (fq_e2Reads 47).bind fun _ _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind fun s _ ↦ (fq_packRoundsN _ claim.point _).bind fun vp hvp ↦
      (fq_sumcheckE2 _ 2 6 vp.1).bind fun zv _ ↦ (fq_sumcheckE2 _ 1 3 zv.2).bind fun lv _ ↦
        fq_layerTailH claim s vp.2 zv.1 lv _ hvp

/-- **Positive** (`layers6H`): the H(0) layers `steps` read and draw `layerOpsH` once each. -/
theorem fq_layers6H (κ : ℕ) : ∀ (steps : List ℕ) (claim : KClaim E2) (n : ℕ),
    claim.point.length = n → FollowsQ (fun c : KClaim E2 ↦ c.point.length = n)
      (layers6H κ steps claim) (List.replicate steps.length (layerOpsH n)).flatten
  | [], _, _, h => ⟨rfl, h⟩
  | step :: steps, claim, n, h => by
    simp only [layers6H]
    exact (fq_layer6H κ step claim n h).bind fun c hc ↦ fq_layers6H κ steps c n hc

/-- **Positive** (`treeLayersH`): layer 0 reads and draws the leader's `layerOps`, then 23 H(0) layers. -/
theorem fq_treeLayersH (κ : ℕ) (claim : KClaim E2) (n : ℕ) (h : claim.point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (treeLayersH κ claim)
      (layerOps n ++ (List.replicate 23 (layerOpsH n)).flatten) := by
  have h23 := fq_layers6H κ (List.range' 1 23)
  simp only [List.length_range'] at h23
  unfold treeLayersH
  exact (fq_layer6K κ 0 claim n h).bind fun c hc ↦ h23 c n hc

/-- **Positive**: an H(0) layer's operations are its tape's, `layerTapeH` at `P17H` (`κ = 18`, the claim's point
`κ − 4 = 14`). -/
theorem layerTapeH_ops : opsOf P17H.levs (P17H.layerTapeH P17H.κ) = layerOpsH (P17H.κ - 4) := by decide +kernel

/-- Layer 0's operations are its tape's (`layerTape`, the leader's layer). -/
theorem layerTape_ops : opsOf P17H.levs (P17H.layerTape P17H.κ) = layerOps (P17H.κ - 4) := by decide +kernel

/-- **Positive**: `treeLayersH`'s operations are the H(0) schedule's tree layers (`keccakCoreTapeH`: layer 0's
`layerTape`, then `layers − 1 = 23` times `layerTapeH`). -/
theorem treeLayersH_tape :
    opsOf P17H.levs (P17H.layerTape P17H.κ ++ rep (P17H.layers - 1) (P17H.layerTapeH P17H.κ)) =
      layerOps (P17H.κ - 4) ++ (List.replicate 23 (layerOpsH (P17H.κ - 4))).flatten := by
  rw [opsOf_append, opsOf_rep, layerTapeH_ops, layerTape_ops]
  rfl

/-- **Negative**: an H(0) layer's operations are not the leader's layer's (`11` cubic rounds, `t₀ t₁ t₂`). -/
theorem layerOpsH_ne : layerOpsH 14 ≠ layerOps 14 := by decide +kernel

/-- **Negative**: the leader's layer tape does not give `layerOpsH`. -/
theorem layerTape_not_H : opsOf P17.levs (P17.layerTape P17.κ) ≠ layerOpsH (P17.κ - 4) := by decide +kernel

end Ops

/-- **Negative** (`nextValueH`, `layerTailH`): over `ZMod 7` (characteristic `≠ 2`) the next value is not `⟨Y', X'⟩`
at the samples, so `nextValueH_dot` uses `2 = 0`. -/
theorem nextValueH_dot_ne :
    nextValueH (halfA eL7 W7 0 * halfB eL7 W7 W7 4 0 + halfA eL7 W7 1 * halfB eL7 W7 W7 4 1) (halfA eL7 W7 0)
        (halfA eL7 W7 1) 2 eL7 ≠
      ∑ l ∈ Finset.range 25, (hLaneW W7 eL7 (halfA eL7 W7 0) (halfA eL7 W7 1) 2 4).getD l 0 * W7.getD l 0 := by
  decide +kernel

/-! ## The decoder at `layoutH` -/

section Decoder

open RecursionFast Lvm Lvm.T Lvm6.X Lvm6.Cert Multiproof.Plan

/-- `readFieldL` is `readFieldPosL`'s place, read (as the leader's `readField_eq_pos`). -/
theorem readFieldL_eq_pos (y : Layout) (front : ByteArray) (off size : Nat) :
    readFieldL y front off size =
      (readFieldPosL y front.size off size).map fun pos => front.extract pos (pos+size) := by
  unfold readFieldL readFieldPosL
  dsimp only
  generalize List.find? (fun (start, stop, _) => start ≤ off && off+size ≤ stop) y.regions = res
  cases res with
  | none => rfl
  | some r =>
    split <;> simp [*]

/-- `readFieldPosL` at a raw offset whose region `find?` returns. -/
theorem readFieldPosL_of_find (y : Layout) (n off size start stop dest : Nat)
    (hf : y.regions.find? (fun (start, stop, _) => start ≤ off && off+size ≤ stop) = some (start, stop, dest)) :
    readFieldPosL y n off size = if dest + off - start + size ≤ n then some (dest + off - start) else none := by
  unfold readFieldPosL
  rw [hf]

/-- At `layoutH` raw `109,400` (region 1) is front `57,896`, in a front long enough. -/
theorem readFieldPosL_H_cap (n : Nat) (h : 57928 ≤ n) : readFieldPosL layoutH n 109400 32 = some 57896 := by
  rw [readFieldPosL_of_find layoutH n 109400 32 109400 110040 57896 (by decide +kernel),
    show 57896 + 109400 - 109400 + 32 = 57928 from rfl, show 57896 + 109400 - 109400 = 57896 from rfl]
  simp only [h, ↓reduceIte]

/-- At `layoutH` raw `60,000` (inside opening 0) has no place. -/
theorem readFieldPosL_H_open (n : Nat) : readFieldPosL layoutH n 60000 32 = none := rfl

/-- The leader's regions have no place for raw `109,400`. -/
theorem readFieldPos_cap (n : Nat) : readFieldPos n 109400 32 = none := rfl

/-- `capHitL y` at level 2 of a height-4 path from leaf 0 compares the top with `readFieldL y` at the cap offset. -/
theorem capHitL_loc0 (y : Layout) (front : ByteArray) (co : Nat) (top : Digest) :
    capHitL y front co 4 2 0 top = match readFieldL y front co 32 with
      | none => false
      | some bytes => decide (bytes = digestBytes top) := rfl

/-- **Positive** (`capHitL`): at `layoutH` the cap at raw `109,400` (region 1) is compared with the front's 32 bytes
at `57,896`. -/
theorem capHitL_H (front : ByteArray) (top : Digest) (h : 57928 ≤ front.size) :
    capHitL layoutH front 109400 4 2 0 top = (match readFieldL layoutH front 109400 32 with
      | none => false
      | some bytes => decide (bytes = digestBytes top)) ∧
    readFieldL layoutH front 109400 32 = some (front.extract 57896 (57896 + 32)) := by
  refine ⟨capHitL_loc0 _ _ _ _, ?_⟩
  rw [readFieldL_eq_pos, readFieldPosL_H_cap _ h]
  rfl

/-- **Negative** (`capHitL`): at `layoutH` a cap read inside opening 0 (raw `60,000`, no region) is never a hit. -/
theorem capHitL_H_ne (front : ByteArray) (top : Digest) : capHitL layoutH front 60000 4 2 0 top = false := by
  rw [capHitL_loc0, readFieldL_eq_pos, readFieldPosL_H_open]
  simp only [Option.map_none]

/-- **Negative**: the leader's `capHit` (its regions) never hits the cap at raw `109,400`: why `capHitL` reads at
the layout. -/
theorem capHit_leader_misses (front : ByteArray) (top : Digest) :
    Multiproof.SmallCaps.capHit front 109400 4 2 0 top = false := by
  have e : Multiproof.SmallCaps.capHit front 109400 4 2 0 top = match readField front 109400 32 with
      | none => false
      | some bytes => decide (bytes = digestBytes top) := rfl
  rw [e, readField_eq_pos, readFieldPos_cap]
  rfl

/-- **Positive** (`buildCtxL`): at `layoutH` the final coefficients are read at front `58,824` (the derived
`ctxOff`), not the leader's `62,872`. -/
theorem buildCtxL_H (front : ByteArray) :
    (buildCtxL layoutH front []).coeffsRe =
        Array.ofFn (fun j : Fin 516 => L2Recover.le64At front (58824 + 16 * j.val)) ∧
      (buildCtxL layoutH front []).coeffsIm =
        Array.ofFn (fun j : Fin 516 => L2Recover.le64At front (58824 + 8 + 16 * j.val)) := by
  constructor <;> simp only [buildCtxL, show layoutH.ctxOff = 58824 from rfl, List.drop_nil, L2Recover.takeRound]

/-- **Positive** (`finishFastL`): at `layoutH` the walk ends at raw byte `171,048`. -/
theorem finishFastL_H (F : ByteArray → List NV → Bool) (s : DriverFast) :
    finishFastL layoutH F s =
      if s.openSizes.toList ≠ [51504, 31680, 20416] ∨ s.off ≠ 171048 then .ret false else .ret (F s.view s.fastAcc) :=
  rfl

/-- **Positive** (`fallbackAnswerTapeL`): at `layoutH` the answer tape is `3,294` answers after raw byte `171,048`. -/
theorem fallbackAnswerTapeL_H (proof : Proof) :
    fallbackAnswerTapeL layoutH proof = (List.range 3294).map fun i => digestAt proof (171048 + 32 * i) := rfl

/-- **Positive** (`physicalOrderL`): at `layoutH` the trace is reordered over `3,294` entries. -/
theorem physicalOrderL_H (tr : Trace) : physicalOrderL layoutH tr = toCanonical 3294 (toRawItemL layoutH) tr := rfl

/-- **Positive** (`fallbackVerifierL`): at `layoutH` a fallback proof is `276,456` bytes, its raw part `171,048`. -/
theorem fallbackVerifierL_H (shape : VShape) (d : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof) :
    fallbackVerifierL layoutH shape d vk c proof =
      if proof.size = 276456 then
        match predict (VS6 shape d vk c (proof.extract 0 171048)) (fallbackAnswerTapeL layoutH proof) with
        | some (true, canonical) => compareAnswers (physicalOrderL layoutH canonical)
        | _ => .ret false
      else .ret false := rfl

/-- **Positive** (`expandFrontWL`, `verifyCompactFastL`): at `layoutH` a compact proof is `152,215` bytes, its front
table `frontSegsH`, its opening payload after byte `60,640`. -/
theorem compactL_H (shape : VShape) (d : ByteArray → List NV → Bool) (vk c : Digest) (packed : Proof) :
    expandFrontWL layoutH packed = (if packed.size ≠ 152215 then none else
      some (assembleW packed (codedValuesWL layoutH packed) frontSegsH 0 0 (ByteArray.emptyWithCapacity 53360))) ∧
    verifyCompactFastL layoutH shape d vk c packed = (match expandFrontWL layoutH packed with
      | none => .ret false
      | some front => verifyWithFastL layoutH shape d vk c front (packed.extract 60640 packed.size)) :=
  ⟨rfl, rfl⟩

end Decoder

/-! ## Wiring of the H(0) decision -/

section Wiring

open Lvm Lvm6.V

/-- **Positive** (`fKHead6HB`): the head runs the H(0) tree layers (`fTreeLayersHB`, the twin of `treeLayersH`). -/
theorem fKHead6HB_layers (κ : ℕ) (inst output : List FE2) :
    fKHead6HB κ inst output = VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
      VF.bind (fTreeLayersHB κ (fFirstB inst (lanes.take 2 ++ [0, 0, 0]) output)) fun claim =>
        VF.pure ⟨lanes, claim⟩ := rfl

/-- **Positive** (`fRest6HB`): the decision's sponge phase is `fSpongePhaseHB` (over `contRows6H`), not the leader's
`fSpongePhase6B`. -/
theorem fRest6HB_sponge (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    fRest6HB inst ev sh x c0 =
      VF.bind (fTreePhHB sh x) fun t => VF.bind (fSpongePhaseHB sh) fun s =>
        VF.bind (fTypedPhase6XB sh (inst x) ev) fun ty =>
          VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
            (VF.bind (fRingPhase6B sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhirB cl.f cl.v) := rfl

/-- **Positive** (`fSpongePhaseHB`): the sponge link runs over `contRows6H`. -/
theorem fSpongePhaseHB_rows (sh : Lvm6.Shape) :
    fSpongePhaseHB sh = if SP.SpShapeOK sh then
      VF.bind (fSpCaller6MultiB 12) fun o => VF.bind (fKsLinkB 12 10 SP.contRows6H) fun lk => VF.pure (spSFB o lk)
    else fun _ _ => none := rfl

end Wiring

end Lvm6.ControlsH
