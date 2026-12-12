/-
R9 (CryptoOps RECURSION): an existing theorem retained for the T24 tree program (no new proof work).

PR #46's `layersSpec6` (`Lvm6KLayer.lean`, unchanged in PR #77) is the soundness statement of the normalized
FORMAT6 layers at *any* GKR shape `sh` with `sh.Ok`. Instantiated at upstream's `Shape.tape` (`24 × 1`,
`Shape.tape_ok`), it covers exactly the 24-layer program `treeProg24` runs (`layers24_eq`), from a first claim
of the shape `firstClaim24` produces (`firstClaim24_shape`, by PR #40/#46's `firstClaim_shapeE2`).

What this does NOT cover: the head's lane group `G(3) D(4)` (the parent's `gPoint` at 4 further draws, not
upstream `tapeGkrE2`'s five ground samples), the input end at a claim without a segment coordinate, the gadget
(`treeG24`) re-executing the program (the parent's CB-1 `treeHar` has no T24 counterpart yet), and every
node-level statement. Those are G3 obligations. Model-assisted (claude-opus-5-5).
-/
import T24Core
import LvmE2VSpecTape

set_option autoImplicit false

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

/-- `treeProg24`'s layers at `κ = P + 5` are `layersSpec6`'s program at the tape shape. -/
theorem layers24_eq (P : ℕ) (claim : KClaim E2) :
    layers6Sh Shape.tape (P + 5) (List.range 24) claim =
      layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 0 (23 + 1)) claim := by
  rw [Shape.tape_logSteps, List.range_eq_range']

/-- `treeProg24`'s first claim has `ClaimShapeF P` when `ρ` has `P + 4` coordinates (`κ = P + 5`). -/
theorem firstClaim24_shape {P : ℕ} (v : HeadV24) (hρ : v.2.1.length = P + 4) :
    ClaimShapeF P (firstClaim24 v) := by
  unfold firstClaim24
  exact firstClaim_shapeE2 (by simp [hρ])

/-- **PR #46's shape-generic layer soundness, at the tape shape**: doom of "the claim holds of the states
before round 0" to doom of "the returned claim holds of the inputs' states after 24 rounds"; every group
`≤ εS`; groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layers24Spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ) (hβ : errG gC2 2 + T ≤ εS) (claim : KClaim E2)
    (hs : ClaimShapeF P claim) :
    Spec (layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 0 (23 + 1)) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) 0) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) Shape.tape.depth) P c ∧ R q) h) εS 0 T :=
  layersSpec6 Shape.tape_ok hst hcard R Iq P hβ 23 0 rfl claim hs

end R9T24
