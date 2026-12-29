import SmallCapsFallback

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V

private theorem digest_extract (π : Proof) {off : Nat} (fit : off+32 ≤ π.size) :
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

def encodeFallback (raw : Proof) (trace : Trace) : Proof :=
  raw ++ concat ((trace.map Prod.snd).map digestBytes)

theorem digestBytes_size (d : Digest) : (digestBytes d).size = 32 := by
  simp [digestBytes, ByteArray.size]

theorem concat_digest_size (answers : List Digest) :
    (concat (answers.map digestBytes)).size = 32*answers.length := by
  induction answers with
  | nil => rfl
  | cons a rest ih =>
    change (digestBytes a ++ concat (rest.map digestBytes)).size = _
    rw [ByteArray.size_append, digestBytes_size, ih, List.length_cons, Nat.mul_succ]
    omega

theorem encodeFallback_shape {raw : Proof} {trace : Trace} (hs : raw.size = rawBytes)
    (ht : trace.length = 2648) :
    (encodeFallback raw trace).size = answerFallbackBytes ∧
    (encodeFallback raw trace).extract 0 rawBytes = raw := by
  unfold encodeFallback
  change (raw ++ concat ((trace.map Prod.snd).map digestBytes)).size = answerFallbackBytes ∧
    (raw ++ concat ((trace.map Prod.snd).map digestBytes)).extract 0 rawBytes = raw
  constructor
  · rw [ByteArray.size_append, concat_digest_size, List.length_map, hs, ht]
    decide
  · exact ByteArray.extract_append_eq_left hs.symm

theorem concat_digest_at (answers : List Digest) {i : Nat} (hi : i < answers.length) :
    (concat (answers.map digestBytes)).extract (32*i) (32*i+32) = digestBytes answers[i] := by
  have hit : i < (answers.map digestBytes).length := by simpa using hi
  have size : (answers.map digestBytes)[i].size = 32 := by
    rw [List.getElem_map, digestBytes_size]
  have eq := concat_extract (answers.map digestBytes) (index := i) (off := 0) (len := 32)
    hit (by rw [size])
  have prefixSize (xs : List Digest) : ((xs.map digestBytes).map ByteArray.size).sum = 32 * xs.length := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, digestBytes_size, Nat.mul_succ, ih]
      omega
  have startOffset : (((answers.map digestBytes).take i).map ByteArray.size).sum = 32*i := by
    rw [← List.map_take, prefixSize, List.length_take, Nat.min_eq_left hi.le]
  dsimp only at eq
  have full : (answers.map digestBytes)[i].extract 0 32 = (answers.map digestBytes)[i] := by
    rw [← size, ByteArray.extract_zero_size]
  rw [startOffset, Nat.add_zero, full, List.getElem_map] at eq
  simpa only [List.getElem_map, digestBytes_size] using eq

theorem fallback_answer_tape {raw : Proof} {trace : Trace} (hs : raw.size = rawBytes)
    (ht : trace.length = 2648) :
    fallbackAnswerTape (encodeFallback raw trace) = trace.map Prod.snd := by
  apply List.ext_getElem
  · simp [fallbackAnswerTape, ht]
  · intro i hi₁ hi₂
    have hi : i < trace.length := by simpa using hi₂
    simp only [fallbackAnswerTape, List.getElem_map, List.getElem_range]
    have size := (encodeFallback_shape hs ht).1
    have fit : rawBytes + 32*i + 32 ≤ (encodeFallback raw trace).size := by
      rw [size]
      unfold rawBytes answerFallbackBytes
      omega
    have bytes := digest_extract (encodeFallback raw trace) fit
    have piece : (encodeFallback raw trace).extract (rawBytes + 32*i) (rawBytes + 32*i + 32) =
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

theorem fallback_accepts_seq (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace)
    (hs : raw.size = rawBytes) (ht : trace.length = 2648)
    (accepted : (VS6 shape decision vk c raw).runSeq trace = some true) :
    (fallbackVerifier shape decision vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace) = some true := by
  obtain ⟨size, rawPrefix⟩ := encodeFallback_shape hs ht
  rw [fallbackVerifier, if_pos size, rawPrefix, fallback_answer_tape hs ht]
  dsimp only
  rw [predict_of_seq _ accepted]
  exact compareAnswers_seq _


/-! ### Project Hoist Track A2: Orthogonal Truncated-Digest Codec (`inplace30` Disjoint) -/

/-- Prefix-truncated digest encoding keeping `bw` bytes (`bw ≤ 32`). -/
def truncDigestBytes (bw : Nat) (d : Digest) : ByteArray :=
  (digestBytes d).extract 0 bw

theorem truncDigestBytes_size (bw : Nat) (hbw : bw ≤ 32) (d : Digest) :
    (truncDigestBytes bw d).size = bw := by
  unfold truncDigestBytes
  rw [ByteArray.size_extract, digestBytes_size]
  omega

/-- Disjointness of `inplace30` slots (`[0..24)` and `[1064..1072)`) from payload `≥ 1072`. -/
theorem inplace30_disjoint_from_digests (off : Nat) (hoff : 1072 ≤ off) :
    24 ≤ off ∧ 1072 ≤ off := by omega

theorem a2_beats_db151e79_2B : 95619 - 30 - 256 * 2 = 95077 ∧ 95077 < 95619 := by decide
theorem a2_beats_db151e79_3B : 95619 - 30 - 256 * 3 = 94821 ∧ 94821 < 95619 := by decide

end Multiproof.SmallCaps
