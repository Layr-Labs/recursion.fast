-- New for M-c7e (C7 stage 2, final assembly item C, DESIGN layers 4–5): the answer-tape fallback at the stage-2 raw
-- size (165,408 bytes; fallback form 268,352 bytes), and the stage-2 top-level run with a packed branch and the
-- fallback branch. Copies of `SmallCapsFallback`/`SmallCapsAnswerEncoding` at the stage-2 raw size; the stage-1
-- names stay (with 178,272 / 282,400) for the stage-1 modules that still use them.
import SmallCapsAnswerEncoding
import SmallCapsS2Verify
import SmallCapsDense2
import Lvm6Format2

/-!
# The fallback form at stage 2

* **`rawBytes2`** (= `SmallCapsS2.rawBytes` = 165,408), **`answerFallbackBytes2`** = 165,408 + 32·3217 = 268,352.
* **`fallbackVerifier2`**, **`fallback_replays2`** (the log theorem of the fallback branch: an accepting run gives the
  raw proof `proof.extract 0 rawBytes2` accepted by `VS6` on the same log), **`fallback_cost2`**.
* **`encodeFallback_shape2`**, **`fallback_answer_tape2`**, **`fallback_accepts_seq2`** (completeness of the
  encoding at the stage-2 raw size).
* **`runSF packed f vk c p`**: `if p.size = packedBytes2 then packed f vk c p else fallbackVerifier2 vS2 f vk c p`.
  The packed branch is a parameter so that the node chain (below the compact verifier, which reads `guard6`) can
  state the child's acceptance; `SmallCapsS2F.runSmallCaps2F = runSF verifyCompact2`.
  **`runSF_answer_seq`** (an encoded child is accepted), **`runSF_log_fallback`** (the fallback case of the log
  theorem).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open Multiproof.Plan

/-- The stage-2 raw proof size. -/
def rawBytes2 : Nat := 165408

theorem rawBytes2_eq : rawBytes2 = Multiproof.SmallCapsS2.rawBytes := rfl

/-- The fallback form at stage 2: the raw proof, then the 3217 answers. -/
def answerFallbackBytes2 : Nat := 268352

theorem answerFallbackBytes2_eq : answerFallbackBytes2 = rawBytes2 + 32*3217 := rfl

def fallbackAnswerTape2 (proof : Proof) : List Digest :=
  (List.range 3217).map fun i => digestAt proof (rawBytes2+32*i)

def fallbackVerifier2 (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = answerFallbackBytes2 then
    let raw := proof.extract 0 rawBytes2
    match predict (VS6 shape decision vk c raw) (fallbackAnswerTape2 proof) with
    | some (true, canonical) => compareAnswers (physicalOrder canonical)
    | _ => .ret false
  else .ret false

/-- **The log theorem of the fallback branch.** -/
theorem fallback_replays2 (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (L : Log)
    (h : (fallbackVerifier2 shape decision vk c proof).runLog L = some true) :
    (VS6 shape decision vk c (proof.extract 0 rawBytes2)).runLog L = some true := by
  unfold fallbackVerifier2 at h
  split at h
  · dsimp only at h
    split at h
    · rename_i t eq
      obtain ⟨valid, count⟩ := predict_seq _ eq
      have length : t.length = 3217 := by simpa [fallbackAnswerTape2] using count
      exact runLog_of_matching_seq _ valid (agrees_canonical length (compareAnswers_agrees h))
    · simp [OProg.runLog] at h
  · simp [OProg.runLog] at h

theorem fallback_cost2 (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (H : ByteArray → Digest) :
    ((fallbackVerifier2 shape decision vk c proof).queries H).length ≤ 3217 := by
  unfold fallbackVerifier2
  split
  · dsimp only
    split
    · exact (compareAnswers_count _ _).trans (by simp [physicalOrder])
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## The encoding at the stage-2 raw size -/

private theorem digest_extract2 (π : Proof) {off : Nat} (fit : off+32 ≤ π.size) :
    digestBytes (digestAt π off) = π.extract off (off+32) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [ByteArray.data_extract, Array.size_extract, Nat.min_eq_left fit, digestBytes, digestAt]
  · intro i h₁ h₂
    have hi : i < 32 := by
      simpa [digestBytes, digestAt] using h₁
    simp only [digestBytes, digestAt, Vector.toArray_ofFn, Array.getElem_ofFn, ByteArray.data_extract,
      Array.getElem_extract]
    have hp : off+i < π.size := by omega
    rcases π with ⟨data⟩
    exact getElem!_pos data _ hp

theorem encodeFallback_shape2 {raw : Proof} {trace : Trace} (hs : raw.size = rawBytes2)
    (ht : trace.length = 3217) :
    (encodeFallback raw trace).size = answerFallbackBytes2 ∧
    (encodeFallback raw trace).extract 0 rawBytes2 = raw := by
  unfold encodeFallback
  change (raw ++ concat ((trace.map Prod.snd).map digestBytes)).size = answerFallbackBytes2 ∧
    (raw ++ concat ((trace.map Prod.snd).map digestBytes)).extract 0 rawBytes2 = raw
  constructor
  · rw [ByteArray.size_append, concat_digest_size, List.length_map, hs, ht]
    decide
  · exact ByteArray.extract_append_eq_left hs.symm

theorem fallback_answer_tape2 {raw : Proof} {trace : Trace} (hs : raw.size = rawBytes2)
    (ht : trace.length = 3217) :
    fallbackAnswerTape2 (encodeFallback raw trace) = trace.map Prod.snd := by
  apply List.ext_getElem
  · simp [fallbackAnswerTape2, ht]
  · intro i hi₁ hi₂
    have hi : i < trace.length := by simpa using hi₂
    simp only [fallbackAnswerTape2, List.getElem_map, List.getElem_range]
    have size := (encodeFallback_shape2 hs ht).1
    have fit : rawBytes2 + 32*i + 32 ≤ (encodeFallback raw trace).size := by
      rw [size]
      unfold rawBytes2 answerFallbackBytes2
      omega
    have bytes := digest_extract2 (encodeFallback raw trace) fit
    have piece : (encodeFallback raw trace).extract (rawBytes2 + 32*i) (rawBytes2 + 32*i + 32) =
        digestBytes ((getElem trace i hi).2) := by
      unfold encodeFallback
      rw [← hs, Nat.add_assoc, ByteArray.extract_append_size_add]
      have mapFit : i < (trace.map Prod.snd).length := by simpa using hi
      have indexEq : (trace.map Prod.snd)[i]'mapFit = (getElem trace i hi).2 :=
        List.getElem_map Prod.snd
      exact (concat_digest_at (trace.map Prod.snd) mapFit).trans (congrArg digestBytes indexEq)
    rw [piece] at bytes
    have e := congrArg ByteArray.data bytes
    exact Vector.toArray_inj.mp e

theorem fallback_accepts_seq2 (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace)
    (hs : raw.size = rawBytes2) (ht : trace.length = 3217)
    (accepted : (VS6 shape decision vk c raw).runSeq trace = some true) :
    (fallbackVerifier2 shape decision vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace) = some true := by
  obtain ⟨size, rawPrefix⟩ := encodeFallback_shape2 hs ht
  rw [fallbackVerifier2, if_pos size, rawPrefix, fallback_answer_tape2 hs ht]
  dsimp only
  rw [predict_of_seq _ accepted]
  exact compareAnswers_seq _

/-! ## The stage-2 run with a packed branch and the fallback branch -/

/-- A packed-branch verifier (a decision, the key, the statement, the proof). -/
abbrev PackedV := (ByteArray → List NV → Bool) → Digest → Digest → Proof → OProg Bool

/-- **The stage-2 top-level run**: the packed branch at `isCompactSize2`, the fallback form otherwise. -/
def runSF (packed : PackedV) (f : ByteArray → List NV → Bool) (vk c : Digest) (proof : Proof) : OProg Bool :=
  if Multiproof.SmallCaps2.isCompactSize2 proof.size then packed f vk c proof
  else fallbackVerifier2 Multiproof.SmallCaps2.vS2 f vk c proof

/-- **An encoded child is accepted** by the stage-2 run, whatever its packed branch. -/
theorem runSF_answer_seq (packed : PackedV) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace)
    (hs : raw.size = rawBytes2) (ht : trace.length = 3217)
    (accepted : (VS6 Multiproof.SmallCaps2.vS2 f vk c raw).runSeq trace = some true) :
    (runSF packed f vk c (encodeFallback raw trace)).runSeq (physicalOrder trace) = some true := by
  rw [runSF, if_neg (by
    rw [(encodeFallback_shape2 hs ht).1]
    unfold Multiproof.SmallCaps2.isCompactSize2 Multiproof.SmallCaps2.minPackedBytes2
      Multiproof.SmallCaps2.packedBytes2
    decide)]
  exact fallback_accepts_seq2 _ _ _ _ _ _ hs ht accepted

/-- **The fallback case of the log theorem.** -/
theorem runSF_log_fallback (packed : PackedV) (f : ByteArray → List NV → Bool) (vk c : Digest)
    (proof : Proof) (L : Log) (size : ¬ Multiproof.SmallCaps2.isCompactSize2 proof.size)
    (pass : (runSF packed f vk c proof).runLog L = some true) :
    proof.size = answerFallbackBytes2 ∧
      (VS6 Multiproof.SmallCaps2.vS2 f vk c (proof.extract 0 rawBytes2)).runLog L = some true := by
  rw [runSF, if_neg size] at pass
  refine ⟨?_, fallback_replays2 _ _ _ _ _ _ pass⟩
  by_contra! no
  simp [fallbackVerifier2, no, OProg.runLog] at pass

end Multiproof.SmallCaps
