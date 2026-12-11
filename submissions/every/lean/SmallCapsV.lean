import SmallCapsAnswerEncoding
import SmallCapsCosts
import Lvm6NodeChild

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.Node

/-- Compact proofs carry their openings. The answer-tape format authenticates
a canonical verifier run in the signed query order. -/
def runSmallCaps (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = packedBytes then
    (verifyCompact shape f vk c proof).bind fun result => .ret result.isSome
  else fallbackVerifier shape f vk c proof

/-- Weave-free fast entry point, extensionally equal to `runSmallCaps` for value-extensional decisions. -/
def runSmallCapsFast (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = packedBytes then
    verifyCompactFast shape f vk c proof
  else fallbackVerifier shape f vk c proof

theorem runSmallCapsFast_eq (shape : VShape) (hhdr : hdrLen shape ≤ 43912)
    (f : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen shape) f)
    (vk c : Digest) (proof : Proof) :
    runSmallCapsFast shape f vk c proof = runSmallCaps shape f vk c proof := by
  unfold runSmallCapsFast runSmallCaps
  split
  · exact (verifyCompactFast_eq shape hhdr f hExt vk c proof).symm
  · rfl

theorem runSmallCaps_cost (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (H : ByteArray → Digest) :
    ((runSmallCaps (toV P17) f vk c proof).queries H).length ≤ 16384 := by
  unfold runSmallCaps
  split
  · rw [OProg.queries_bind, List.length_append]
    simp only [OProg.queries, List.length_nil, Nat.add_zero]
    exact (compactVerifier_cost _ _ _ _ _ _).trans shape_limit
  · exact (fallback_cost _ _ _ _ _ _).trans (by decide)

theorem runSmallCaps_log (shape : VShape) (f : ByteArray → List NV → Bool)
    (hwidth : hdrLen shape ≤ 43912) (vk c : Digest) (proof : Proof) (L : Log)
    (pass : (runSmallCaps shape f vk c proof).runLog L = some true) :
    ∃ raw, (VS6 shape f vk c raw).runLog L = some true ∧
      (proof.size = packedBytes →
        ∃ front openings, expandFront proof = some front ∧ Restored front raw openings) ∧
      (proof.size ≠ packedBytes → proof.size = answerFallbackBytes ∧ raw = proof.extract 0 rawBytes) := by
  unfold runSmallCaps at pass
  split at pass
  · rename_i size
    rw [RecursionFast.Multiproof.runLog_bind, Option.bind_eq_some_iff] at pass
    obtain ⟨result, success, ok⟩ := pass
    cases result with
    | none => simp [OProg.runLog] at ok
    | some decoded =>
      obtain ⟨raw, openings⟩ := decoded
      refine ⟨raw, verifyCompact_replays _ _ hwidth _ _ _ _ _ _ success, ?_, fun h => False.elim (h size)⟩
      intro _
      unfold verifyCompact at success
      split at success
      · simp [OProg.runLog] at success
      · rename_i front expanded
        refine ⟨front, openings, expanded, ?_⟩
        exact verifyWith_restored success
  · rename_i size
    have answerSize : proof.size = answerFallbackBytes := by
      by_contra! no
      simp [fallbackVerifier, no, OProg.runLog] at pass
    exact ⟨proof.extract 0 rawBytes, fallback_replays _ _ _ _ _ _ pass,
      fun h => False.elim (size h), fun _ => ⟨answerSize, rfl⟩⟩

theorem runSmallCaps_answer_seq (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace)
    (hs : raw.size = rawBytes) (ht : trace.length = 3745)
    (accepted : (VS6 shape f vk c raw).runSeq trace = some true) :
    (runSmallCaps shape f vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace) = some true := by
  rw [runSmallCaps, if_neg (by rw [(encodeFallback_shape hs ht).1]; decide)]
  exact fallback_accepts_seq _ _ _ _ _ _ hs ht accepted

end Multiproof.SmallCaps
