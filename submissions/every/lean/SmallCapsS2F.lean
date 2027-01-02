-- New for M-c7e (C7 stage 2, final assembly item C, DESIGN layer 5): the deployed stage-2 compact verifier with
-- the fallback branch at the stage-2 fallback size (268,352 bytes) beside the packed branch (140,660 bytes), its
-- log theorem (`runSmallCaps2_log2` ∪ the fallback case), its query bound, and the layered verifier `layeredVS2`.
import SmallCapsS2Chain
import SmallCapsSignedChild2
import Lvm6RideFrobEV

/-!
# The stage-2 run with the fallback branch

* **`runSmallCaps2F f vk c p`** = `runSF verifyCompact2 f vk c p`: `verifyCompact2` at `packedBytes2`, else
  `fallbackVerifier2 vS2` (accepts only at `answerFallbackBytes2`). On packed proofs it is `runSmallCaps2`
  (`runSmallCaps2F_packed`), so what the prover outputs and what the benchmark measures are unchanged.
* **`runSmallCaps2F_log`**: an accepting run gives a raw proof accepted by `VS6 vS2 f` on the same log; packed:
  `runSmallCaps2_log2`'s facts; otherwise: the fallback form, `raw = proof.extract 0 rawBytes2`.
* **`runSmallCaps2F_cost`**.
* **`layeredVS2 Φ vk c`** = `runSmallCaps2F (F6FT (fun _ ↦ vS2) Φ P17 vk) vk c` (`layeredVSW verifyCompact2 Φ`).
-/

set_option autoImplicit false

namespace Multiproof.SmallCapsS2

open Multiproof.SmallCaps Multiproof.SmallCaps2
open RecursionFast Lvm Lvm6 Lvm6.V
open RecursionFast.Multiproof

/-- **The deployed stage-2 run**: the compact verifier at 140,660 bytes, the fallback form otherwise. -/
def runSmallCaps2F (f : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof) : OProg Bool :=
  runSF verifyCompact2 f vk c proof

theorem runSmallCaps2F_eq (f : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof) :
    runSmallCaps2F f vk c proof =
      if isCompactSize2 proof.size then verifyCompact2 f vk c proof else fallbackVerifier2 vS2 f vk c proof := rfl

/-- On packed proofs the run is M-c3w's `runSmallCaps2`. -/
theorem runSmallCaps2F_packed (f : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof)
    (size : isCompactSize2 proof.size) : runSmallCaps2F f vk c proof = runSmallCaps2 f vk c proof := by
  rw [runSmallCaps2F_eq, runSmallCaps2, if_pos size, if_pos size]

open Lvm6.X Lvm.X in
/-- **What an accepting run of `runSmallCaps2F` gives** (no open hypothesis but the decision's `ValExt`): a raw
stage-2 proof accepted by `VS6 vS2 f` on the same log; for a packed proof, `runSmallCaps2_log2`'s facts; otherwise
the proof is in the fallback form and the raw proof is its first `rawBytes2` bytes. -/
theorem runSmallCaps2F_log (f : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen vS2) f) (vk c : Digest)
    (proof : Proof) (L : Log) (pass : (runSmallCaps2F f vk c proof).runLog L = some true) :
    ∃ raw, (VS6 vS2 f vk c raw).runLog L = some true ∧
      (isCompactSize2 proof.size → ∃ front0 front openings,
        expandFrontW2 proof = some front0 ∧ Filled2 front0 front ∧ Restored front raw openings ∧
        fmAns (fsQS2 Multiproof.SmallCaps2.msg2 raw) zeroDL L ckChain2 = some (ckOf2 proof)) ∧
      (¬ isCompactSize2 proof.size → proof.size = answerFallbackBytes2 ∧ raw = proof.extract 0 rawBytes2) := by
  by_cases size : isCompactSize2 proof.size
  · rw [runSmallCaps2F_packed f vk c proof size] at pass
    obtain ⟨raw, front0, front, openings, accepts, -, he, filled, restored, chain⟩ :=
      runSmallCaps2_log2 f hExt vk c proof L pass
    exact ⟨raw, accepts, fun _ => ⟨front0, front, openings, he, filled, restored, chain⟩,
      fun h => False.elim (h size)⟩
  · obtain ⟨answerSize, accepts⟩ := runSF_log_fallback verifyCompact2 f vk c proof L size pass
    exact ⟨proof.extract 0 rawBytes2, accepts, fun h => False.elim (size h), fun _ => ⟨answerSize, rfl⟩⟩

theorem runSmallCaps2F_cost (f : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof)
    (H : ByteArray → Digest) :
    ((runSmallCaps2F f vk c proof).queries H).length ≤ max (queryCosts.walk vS2.levs vS2.sched + 2) 3481 := by
  by_cases size : isCompactSize2 proof.size
  · rw [runSmallCaps2F_packed f vk c proof size]
    exact (runSmallCaps2_cost f vk c proof H).trans (le_max_left _ _)
  · rw [runSmallCaps2F_eq, if_neg size]
    exact (fallback_cost2 _ _ _ _ _ _).trans (le_max_right _ _)

/-- **The stage-2 layered verifier**: the deployed run with V1's stage-2 decision for `prog6R Φ`. -/
def layeredVS2 (Φ : PhasesF) : Lvm.T.SProg := layeredVSW verifyCompact2 (F6FT (fun _ ↦ vS2) Φ P17)

theorem layeredVS2_eq (Φ : PhasesF) (vk c : Digest) :
    layeredVS2 Φ vk c = runSmallCaps2F (F6FT (fun _ ↦ vS2) Φ P17 vk) vk c := rfl

end Multiproof.SmallCapsS2

#print axioms Multiproof.SmallCapsS2.runSmallCaps2F_log
#print axioms Multiproof.SmallCapsS2.runSmallCaps2F_cost
