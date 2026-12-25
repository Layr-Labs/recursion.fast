import UnifiedBridge
import SparsePack000

namespace Packed674.Unified
open RecursionFast RecursionFast.WitnessSending
set_option autoImplicit false

/-- Connect the schedule to the actual contract encoder, including padding
    for each query independently and the lengths checked by SigOk. -/
theorem signed_size (J : Signed) (vk : Digest)
    (sig : SigOk vk (traceDigest J.tr) J.σ = true)
    (hp : J.π.size = proofBytes) (ht : J.tr.map (fun e => e.1.size) = lengths) :
    (RecursionFast.signedWords J).length = signedWords := by
  simp only [SigOk, Bool.and_eq_true, decide_eq_true_eq] at sig
  have ho := sig.1.1.2
  have hs := sig.1.2
  have tr : (logWords J.tr).length =
      1 + (lengths.map (fun q => 5 + (q + 7) / 8)).sum := by
    rw [← ht, List.map_map, logWords, List.length_cons, List.length_flatMap, Nat.add_comm]
    congr 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, List.length_append, bytesWords, List.length_cons,
      Vector.length_toList, packBytes_length, Array.length_toList]
    change (e.1.data.size + 7) / 8 + 1 + 4 = 5 + (e.1.data.size + 7) / 8
    omega
  have sg : (sigWords J.σ).length = 597 := by
    simp [sigWords, List.length_flatMap, packBytes_digest_length,
      ho, hs, wotsLen, sigHeight]
  simp only [RecursionFast.signedWords, List.length_append, tr, sg,
    bytesWords, List.length_cons, packBytes_length, Array.length_toList]
  change J.π.data.size = proofBytes at hp
  rw [hp]
  unfold signedWords
  omega

theorem outer_size (J : Signed) (vk A B : Digest)
    (sig : SigOk vk (traceDigest J.tr) J.σ = true)
    (hp : J.π.size = proofBytes) (ht : J.tr.map (fun e => e.1.size) = lengths) :
    (witWords (.node A B J J)).length = 112559 := by
  rw [duplicate_words ⟨A,B,vk,J.π⟩ J, signed_size J vk sig hp ht]
  exact output_checked.2.2.2.1

/-- Reserve 128-row groups, the padded trace and one signature. Count
    A and B here. The terminal public header already binds F. -/
def digestBlocks := (traceBytes + 1) / 136 + 1
def messageRows := digestBlocks + 133*3 + 32 + 16 + 2
def paddedRows := ((messageRows + 127) / 128) * 128
def freeWords (segments : Nat) :=
  2^19 - (paddedRows * 25 * segments + digestBlocks * 17 + 597)

theorem capacity : digestBlocks = 2052 ∧ messageRows = 2501 ∧ paddedRows = 2560 ∧
    freeWords 6 = 104807 ∧ freeWords 4 = 232807 ∧ freeWords 2 = 360807 := by
  unfold freeWords paddedRows messageRows digestBlocks
  rw [output_checked.2.1]
  decide

end Packed674.Unified
