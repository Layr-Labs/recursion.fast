-- Compact Shape-B v2 verifier: `VSBcompact` on the expansion of the v2 proof (the v1 front rebuilt from the v2
-- front and its nonce table, then the same pruned-multiproof payload).
-- Proves: `VSBcompact2_off`, `queries_VSBcompact2`, and `VSBcompact2_replays` (with `FrontMatches2`).
import CompactB2Layout

set_option autoImplicit false

namespace Lvm6.CompactB2

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB

/-- **The deployed compact Shape-B v2 verifier.** -/
def VSBcompact2 : Lvm.T.SProg := fun vk c π => VSBcompact vk c (expandPi π)

theorem VSBcompact2_off (h : ¬ V.guard6 = true) : VSBcompact2 = W.VSoff := by
  funext vk c π
  rw [VSBcompact2, VSBcompact_off h]
  rfl

theorem queries_VSBcompact2 (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBcompact2 vk c π).queries H).length ≤ qVlvm :=
  queries_VSBcompact H vk c (expandPi π)

theorem expandPi_size {π : Proof} (h : (expandPi π).size = pzBC) : π.size = pzBC2 := by
  by_contra hne
  rw [expandPi, if_neg hne] at h
  exact absurd h (by simp [pzBC, frontBytes, payloadBytes])

theorem expandPi_front {π : Proof} (h : π.size = pzBC2) :
    (expandPi π).extract 0 frontBytes = expandF (π.extract 0 front2Bytes) := by
  have hf : (π.extract 0 front2Bytes).size = front2Bytes := by
    simp only [ByteArray.size_extract, h, pzBC2, front2Bytes, payloadBytes]; omega
  have hs := expandF_size _ hf
  rw [front1Bytes_eq] at hs
  rw [expandPi, if_pos h]
  apply ByteArray.ext
  apply Array.ext'
  rw [extract_toList, ByteArray.data_append, Array.toList_append, Nat.sub_zero, List.drop_zero,
    List.take_append_of_le_length (by rw [Array.length_toList]; exact le_of_eq hs.symm),
    List.take_of_length_le (by rw [Array.length_toList]; exact le_of_eq hs)]

/-- **Replay**: an accepting v2 run is an accepting run of the deployed `P17B` verifier on a `raw` proof that the v2
front matches. -/
theorem VSBcompact2_replays (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSBcompact2 vk c π).runLog L = some true) :
    π.size = pzBC2 ∧
      ∃ raw : Proof,
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches2 (π.extract 0 front2Bytes) raw ∧
        (V.VSBdeployed vk c raw).runLog L = some true := by
  obtain ⟨hsz, raw, h1, h2, h3, hM, h5⟩ := VSBcompact_replays L vk c (expandPi π) hacc
  have hπ := expandPi_size hsz
  rw [expandPi_front hπ] at hM
  have hf : (π.extract 0 front2Bytes).size = front2Bytes := by
    simp only [ByteArray.size_extract, hπ, pzBC2, front2Bytes, payloadBytes]; omega
  exact ⟨hπ, raw, h1, h2, h3, frontMatches2_of _ raw hf hM, h5⟩

end Lvm6.CompactB2
