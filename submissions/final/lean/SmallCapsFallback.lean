import SmallCapsAnswerTape
import SmallCapsTraceOrder

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open Multiproof.Plan

def answerFallbackBytes : Nat := 331736

def fallbackAnswerTape (proof : Proof) : List Digest :=
  (List.range 3836).map fun i => digestAt proof (rawBytes+32*i)

def fallbackVerifier (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = answerFallbackBytes then
    let raw := proof.extract 0 rawBytes
    match predict (VS6 shape decision vk c raw) (fallbackAnswerTape proof) with
    | some (true, canonical) => compareAnswers (physicalOrder canonical)
    | _ => .ret false
  else .ret false

theorem agrees_canonical {L : Log} {tr : Trace}
    (length : tr.length = 3836) (matching : agrees L (physicalOrder tr)) :
    agrees L tr := by
  intro e he
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp he
  have bound : i < 3836 := by rwa [length] at hi
  have hs := (orders_at bound).1
  have inOrder : toSigned i < (physicalOrder tr).length := by simp [physicalOrder, hs]
  have eq' : (physicalOrder tr)[toSigned i] = e := by
    rw [← List.getD_eq_getElem _ default inOrder, physicalOrder_at _ hs, (orders_at bound).2.2.2,
      List.getD_eq_getElem _ default hi]
    exact eq
  exact matching _ (eq' ▸ List.getElem_mem inOrder)

theorem fallback_replays (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (L : Log)
    (h : (fallbackVerifier shape decision vk c proof).runLog L = some true) :
    (VS6 shape decision vk c (proof.extract 0 rawBytes)).runLog L = some true := by
  unfold fallbackVerifier at h
  split at h
  · dsimp only at h
    split at h
    · rename_i t eq
      obtain ⟨valid, count⟩ := predict_seq _ eq
      have length : t.length = 3836 := by simpa [fallbackAnswerTape] using count
      exact runLog_of_matching_seq _ valid (agrees_canonical length (compareAnswers_agrees h))
    · simp [OProg.runLog] at h
  · simp [OProg.runLog] at h

theorem fallback_cost (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (H : ByteArray → Digest) :
    ((fallbackVerifier shape decision vk c proof).queries H).length ≤ 3836 := by
  unfold fallbackVerifier
  split
  · dsimp only
    split
    · exact (compareAnswers_count _ _).trans (by simp [physicalOrder])
    · simp [OProg.queries]
  · simp [OProg.queries]

end Multiproof.SmallCaps
