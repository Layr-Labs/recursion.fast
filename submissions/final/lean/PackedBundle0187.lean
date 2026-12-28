import PackedBundle0185
import PackedBundle0178Part1
import LvmKeccakCallerTape
import LvmE2VFastK
import PackedBundle0149
import PackedBundle0156Part1

import LvmFrontMech

section ScopeLvmE2VKec
-- New for lvm2 S1 (E2-F, E2F-V), E2AC-DES §6 statement 7 (`ksSpecE2`): the `KS` Keccak phase's algebra over a
-- field `F` (`LvmKeccakSlotWeights`, `LvmKeccakStart`'s v1 start, `LvmKeccakOpenOut`/`OpenIn`, `LvmKeccakCaller`'s
-- `callDelta`), generic in `F` where the algebra allows, for `LvmE2VKS`.

/-!
# The `KS` Keccak phase's algebra over `F`

* the slot weights in closed form (`slotWeightsF_getD`, `slotWtF`) and the fold (`foldAllF_eq`);
* `multilinearEvalF_eq`: `multilinear_eval` is the equality-weighted sum;
* the v1 start (`12 × 2`): the first claim on a candidate (`firstClaimV_sum`), the mismatch table
  `startDeltaV`, `claims_of_zeroOnV`, `zeroOn_of_firstV`;
* the committed outputs' opening (`FoF`, `FoF_nil`, `final_outF`) and the inputs' (`FlF`, `FsF`,
  `FlF_nil`, `FsF_nil`, `final_inF`);
* the caller's zero test `callDeltaF` (`valid_of_callDeltaF_zero`, `callDeltaF_zeroOn`).
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States stAt sbit laneWord Shape statesOfS segStateS inState
  roundsFrom RegionValid keccakF_eq sbit_lane lane_inState word_eq_sum)
open Finset Polynomial

section Slot

variable {F : Type} [Field F]

/-! ## `multilinear_eval` -/

theorem foldPairsF_length (r : F) : ∀ l : List F, (foldPairsF r l).length = l.length / 2
  | a :: b :: rest => by
    simp only [foldPairsF, List.length_cons, foldPairsF_length r rest]; omega
  | [] => by simp [foldPairsF]
  | [_] => by simp [foldPairsF]

theorem foldPairsF_getD (r : F) : ∀ (l : List F) (w : ℕ), 2 * w + 1 < l.length →
    (foldPairsF r l).getD w 0 = l.getD (2 * w) 0 * (1 + r) + l.getD (2 * w + 1) 0 * r
  | a :: b :: rest, 0, _ => by simp [foldPairsF]
  | a :: b :: rest, w + 1, h => by
    simp only [List.length_cons] at h
    have := foldPairsF_getD r rest w (by omega)
    have e1 : 2 * (w + 1) = 2 * w + 1 + 1 := by ring
    have e2 : 2 * (w + 1) + 1 = 2 * w + 1 + 1 + 1 := by ring
    simp only [foldPairsF, List.getD_cons_succ, e1]
    exact this
  | [], _, h => by simp at h
  | [_], _, h => by simp at h

/-- **`multilinear_eval`** of a table of `2^|pt|` entries is its equality-weighted sum. -/
theorem multilinearEvalF_eq : ∀ (pt mle : List F), mle.length = 2 ^ pt.length →
    multilinearEvalF mle pt = ∑ w ∈ range (2 ^ pt.length), eqAtF pt w * mle.getD w 0
  | [], mle, h => by
    rcases mle with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp [multilinearEvalF]
    · simp at h
  | r :: rs, mle, h => by
    have hl : (foldPairsF r mle).length = 2 ^ rs.length := by
      rw [foldPairsF_length, h, List.length_cons, pow_succ]; omega
    have step : multilinearEvalF mle (r :: rs) = multilinearEvalF (foldPairsF r mle) rs := rfl
    rw [step, multilinearEvalF_eq rs _ hl, List.length_cons, sum_cube_succW]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [foldPairsF_getD r mle w (by rw [h, List.length_cons, pow_succ]; omega), eqAtF_succ,
      eqAtF_succ]
    have h1 : 2 * w % 2 = 0 := by omega
    have h2 : (2 * w + 1) % 2 = 1 := by omega
    have h3 : 2 * w / 2 = w := by omega
    have h4 : (2 * w + 1) / 2 = w := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    ring

end Slot

/-! ## The v1 start (`LvmKeccakStart`, `12 × 2`) -/

section Start

/-- A `K` table's word claim at an `F` point (`LvmE2VSpecTape.stepMleF`, restated here so that this
module does not import the tape's specifications). -/
def stepMleK {F : Type} [Field F] [Algebra K F] (w : ℕ) (pt : List F) (f : ℕ → K) : F :=
  ∑ x ∈ range (2 ^ w), eqAtF pt x * kF (f x)

theorem sum_range_mulK {M : Type*} [AddCommMonoid M] (a b : ℕ) (G : ℕ → M) :
    ∑ p ∈ range (a * b), G p = ∑ i ∈ range a, ∑ k ∈ range b, G (b * i + k) := by
  rw [mul_comm, sum_range_mulW]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

variable {F : Type} [Field F] [Algebra K F] [CharP F 2]

omit [CharP F 2] in
theorem kF_ofLaneK (w : UInt64) :
    (kF (K.ofLane w) : F) = ∑ z ∈ range 64, bitF (w.toBitVec.getLsbD z) * nF (2 ^ z) := by
  rw [K.ofLane, word_eq_sum]
  show algebraMap K F _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  cases w.toBitVec.getLsbD z <;> simp [bitF, nF]

omit [CharP F 2] in
/-- The first claim's weights read a state's lanes as words (`sum_firstWeights`). -/
theorem sum_firstWeightsK {lanesPt : List F} (hl : lanesPt.length = 5) (a : KeccakState) :
    ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (sbit a j) =
      ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord a l) := by
  rw [show 1600 = 25 * 64 from rfl, sum_range_mulK]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [laneWord, kF_ofLaneK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hj : 64 * l + z < 1600 := by omega
  rw [firstWeightsF, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  have e1 : (64 * l + z) / 64 = l := by omega
  have e2 : (64 * l + z) % 64 = z := by omega
  rw [e1, e2, eqKernelF_getD, hl, ite_eq_left (by omega), sbit_lane a l hz']
  ring

variable (h : ℕ)

omit [Algebra K F] in
theorem addF_eq_zero_iff {a b : F} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

end Start

section OpenOut

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

end OpenOut

/-! ## The inputs' opening (`LvmKeccakOpenIn`, `LvmKeccakGkrTail`) -/

section OpenIn

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (P : ℕ)

/-- The instance weights, extended over the four instance bits (`MuT`). -/
def MuTF (mu pt : List F) : F := ∑ i ∈ range (2 ^ 4), eqAtF pt i * mu.getD i 0

omit [Algebra K F] [CharP F 2] in
theorem multilinearEvalF_mu {mu low : List F} (hmu : mu.length = 16) (hlow : low.length = 4) :
    multilinearEvalF mu low = MuTF mu low := by
  rw [multilinearEvalF_eq low mu (by rw [hmu, hlow]; rfl), MuTF, hlow]

end OpenIn

section Caller

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

end Caller

/-! ## The phase at `E2` in the doom calculus -/

section Specs

open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (errE)
open Lvm.ASM (εS)
open scoped ENNReal

theorem errG_c2' : errG gC2 2 + 0 ≤ εS := by
  have := errG_c2
  rwa [Nat.cast_one, one_mul] at this

variable {β : Type} {C : List Ev → Set β} [Finite β]

end Specs

end Lvm.E2V

end ScopeLvmE2VKec

section ScopeLvmE2VSpecTape
-- New for lvm2 S1 (E2-F, E2F-V), E2AC-DES §6 statements 6 and 7 (tape, wire, slots): the `E2` front's tape
-- caller in the doom calculus at `L₀ = 1` (the root pin's `candZ`), every group `≤ εS = 7·2^-131` with
-- S2GF's grinding (`(c, g)` = (1,1) (2,2) (3,2) (46,6)).

/-!
# The tape caller at `E2`, round by round

Candidates `C` with `Stable C` and at most one element (`Lvm.E2F.candZ`); `εmax = εS`. The claims'
meaning at `E2` (`F`-generic, used at `E2`):
* `stepMleE2 w pt f = Σ_{x<2^w} eq(pt, x)·f(x)` (the word claim of a `K` column at an `E2` point);
* `claimSumF`/`ClaimTrueE2`: the GKR's claims on the states (`LvmKeccakLayerAlg.claimSum`);
* `InClaimTrueE2`: the GKR's input claim on the virtual chain inputs (`LvmWireSpec.InClaimTrue`);
* `slotSumE2`: a block's slot sum (`LvmWireSpec.slotSum`).

Statements (each a `Spec` at `εS`; the group bounds are `errG g c ≤ εS`, E2-S's `table_min`):
* **`tapeGkrSpecE2`** (6): the `24 × 1` GKR, lanes `c = 1`, per layer `s` (46), 16 pack and 11
  position rounds (3), `β` (2); lead `0` (every challenge follows its nonce);
* **`slotSpecE2`** (7): `b` slot rounds (2), the slices, the row switch (`rowSwitchSpec`);
* **`wireSpecE2`** (7): the chain wiring's `w` rounds (2), `g_D`, then `D`'s slot reduction;
* **`tapeSpecE2`** (6): the caller: the separator, `r` (`w` coordinates, 1), 25 scalars, the GKR,
  `n`'s range, the wiring; from doom of `TapeOut` to doom of the row claim on `C_main` and the four
  tied lanes' `E2` word claims.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States stAt laneWord tapeStates sbit errE Shape)
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.KG (TapeOut dOf chainIn)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Claims at `E2` -/

section Claims

variable {F : Type} [Field F] [Algebra K F]

/-- A `K` table's word claim at an `F` point: `Σ_{x<2^w} eq(pt, x)·f(x)`. -/
def stepMleF (w : ℕ) (pt : List F) (f : ℕ → K) : F := ∑ x ∈ range (2 ^ w), eqAtF pt x * kF (f x)

-- `claimSumF`, `ClaimTrueF`, `ClaimShapeF` (the GKR's claims on the states) moved verbatim to
-- `LvmE2VGkrLayer` (imported through `LvmE2VGkrSpec`), so the shape-generic layer specifications can
-- state them.

end Claims

section SlotAlg

variable {F : Type} [Field F]

variable [CharP F 2]

end SlotAlg

section WireAlg

variable {F : Type} [Field F]

variable [CharP F 2]

end WireAlg

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

section FirstClaim

end FirstClaim

end Lvm.E2V

end ScopeLvmE2VSpecTape
