import SmallCapsAnswerEncoding
import SmallCapsCosts
import SmallCapsDerive
import SmallCapsTail
import GkrAdvice
import TailAdvice
import Lvm6NodeChild

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.Node

/-- The schedule after the last derived word of the first region: 68 items up to and including the
last opening, then the nine tail rounds, two items each. -/
def tailLens : List Nat := 68 :: List.replicate 9 2

/-- The cut is the intended one: the 68 items end with the last opening, the nine segments after
them are the tail's rounds, and nothing follows. (A wrong cut would only make the verifier reject:
`verifyFillT_sound` holds for any lengths.) -/
theorem tailLens_cut :
    ((splitLens tailLens (splitLens GkrAdvice.lens (toV P17).sched).2).1.headD []).getLast? =
      some (.open 2) ∧
    (splitLens tailLens (splitLens GkrAdvice.lens (toV P17).sched).2).1.tail =
      List.replicate 9 [Lvm6.V.Item.E 2, .G 2] ∧
    (splitLens tailLens (splitLens GkrAdvice.lens (toV P17).sched).2).2 = [] := by
  decide +kernel

/-- The compact verifier: expand the front, fill its derived words while the transcript is
replayed (`verifyFillT`: the tree-phase advice in front of the openings, the tail advice behind
them), and test the chain checkpoint in the decision. -/
def verifyCompactY (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  match expandFrontFast proof with
  | none => .ret false
  | some front0 =>
    verifyFillT shape GkrAdvice.lens tailLens GkrAdvice.advise GkrAdvice.init
      TailAdvice.advise TailAdvice.init (Fck (ckOf proof) f) vk c front0
      (proof.extract shortFrontBytes proof.size)

/-- Compact proofs carry their openings. The answer-tape format authenticates
a canonical verifier run in the signed query order. -/
def runSmallCaps (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = packedBytes then verifyCompactY shape f vk c proof
  else fallbackVerifier shape f vk c proof

/-- The entry point the badge runs: the same program. -/
def runSmallCapsFast (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = packedBytes then verifyCompactY shape f vk c proof
  else fallbackVerifier shape f vk c proof

theorem runSmallCapsFast_eq (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) :
    runSmallCapsFast shape f vk c proof = runSmallCaps shape f vk c proof := rfl

theorem runSmallCaps_cost (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (H : ByteArray → Digest) :
    ((runSmallCaps (toV P17) f vk c proof).queries H).length ≤ 16384 := by
  unfold runSmallCaps
  split
  · unfold verifyCompactY
    split
    · simp [OProg.queries]
    · exact (verifyFillT_cost _ _ _ _ _ _ _ _ _ _ _ _ _).trans shape_limit
  · exact (fallback_cost _ _ _ _ _ _).trans (by decide)

open Lvm.X Lvm6.X in
theorem runSmallCaps_log (f : ByteArray → List NV → Bool)
    (hExt : ValExt (hdrLen (toV P17)) f) (vk c : Digest) (proof : Proof) (L : Log)
    (pass : (runSmallCaps (toV P17) f vk c proof).runLog L = some true) :
    ∃ raw, (VS6 (toV P17) f vk c raw).runLog L = some true ∧
      (proof.size = packedBytes →
        ∃ front0 front openings, expandFront proof = some front0 ∧ Filled front0 front ∧
          Restored front raw openings ∧
          fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf proof)) ∧
      (proof.size ≠ packedBytes → proof.size = answerFallbackBytes ∧ raw = proof.extract 0 rawBytes) := by
  unfold runSmallCaps at pass
  split at pass
  · rename_i size
    unfold verifyCompactY at pass
    rw [expandFrontFast_eq] at pass
    cases he : expandFront proof with
    | none => simp [he, OProg.runLog] at pass
    | some front0 =>
      simp only [he] at pass
      obtain ⟨ff, raw, opened, filled, restored, accepts, chain⟩ :=
        verifyFillT_sound GkrAdvice.lens tailLens GkrAdvice.advise GkrAdvice.init
          TailAdvice.advise TailAdvice.init f hExt (ckOf proof) vk c front0 _ L pass
      exact ⟨raw, accepts, fun _ => ⟨front0, ff, opened, rfl, filled, restored, chain⟩,
        fun h => False.elim (h size)⟩
  · rename_i size
    have answerSize : proof.size = answerFallbackBytes := by
      by_contra! no
      simp [fallbackVerifier, no, OProg.runLog] at pass
    exact ⟨proof.extract 0 rawBytes, fallback_replays _ _ _ _ _ _ pass,
      fun h => False.elim (size h), fun _ => ⟨answerSize, rfl⟩⟩

theorem runSmallCaps_answer_seq (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace)
    (hs : raw.size = rawBytes) (ht : trace.length = 3217)
    (accepted : (VS6 shape f vk c raw).runSeq trace = some true) :
    (runSmallCaps shape f vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace) = some true := by
  rw [runSmallCaps, if_neg (by rw [(encodeFallback_shape hs ht).1]; decide)]
  exact fallback_accepts_seq _ _ _ _ _ _ hs ht accepted

end Multiproof.SmallCaps
