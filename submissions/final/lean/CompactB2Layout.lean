-- Compact Shape-B v2: the bridge from `FrontMatches` (v1, from `VSBcompact_replays`) to `FrontMatches2` (what the
-- extractor reads off the v2 tape: the regions `regions2` and the nonce table `nonces2`), and `expandPi`.
import CompactB2Expand
import CompactBVerify

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lvm6.CompactB2

open Lvm6.CompactB

theorem regions_eq : regions = regions1 := rfl

theorem front1Bytes_eq : front1Bytes = frontBytes := rfl

/-- The v2 proof's size: the v2 front and the v1 payload. -/
def pzBC2 : Nat := front2Bytes + payloadBytes

/-- **The v1 proof of a v2 proof** (empty, which `VSBcompact` rejects, at any other size). -/
def expandPi (π : ByteArray) : ByteArray :=
  if π.size = pzBC2 then expandF (π.extract 0 front2Bytes) ++ π.extract front2Bytes pzBC2
  else ByteArray.empty

/-! ## `FrontMatches2` -/

/-- The v2 front matches `raw`: the regions `regions2` are `raw`'s bytes, and each compacted nonce word of `raw` is
its table bytes and zeros. -/
def FrontMatches2 (f raw : ByteArray) : Prop :=
  f.size = front2Bytes ∧ raw.size = XB.pzB ∧
    (∀ r ∈ regions2, raw.extract r.1 r.2.1 = f.extract r.2.2 (r.2.2 + (r.2.1 - r.1))) ∧
    (∀ n ∈ nonces2, (raw.data.toList.drop n.1).take 8 =
      (f.data.toList.drop n.2.1).take n.2.2 ++ List.replicate (8 - n.2.2) 0)

/-- **The bridge**: a v1 front matching `raw` that is the expansion of a v2 front `f` makes `f` match `raw`. -/
theorem frontMatches2_of (f raw : ByteArray) (hf : f.size = front2Bytes)
    (hM : FrontMatches (expandF f) raw) : FrontMatches2 f raw := by
  refine ⟨hf, hM.2.1, fun r hr => ?_, fun n hn => ?_⟩
  · obtain ⟨s, e, d⟩ := r
    have hc := List.all_eq_true.mp regions2_ok _ hr
    obtain ⟨⟨o1, src, c, z⟩, hp, hc⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hz, h1⟩, h2⟩, hse⟩, hq⟩ := hc
    obtain ⟨⟨qs, qe, qd⟩, hqm, hq⟩ := List.any_eq_true.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    dsimp only at *
    subst hz
    have hreg := hM.2.2 (qs, qe, qd) (regions_eq ▸ hqm)
    have hpiece := expandF_piece f hf hp
    dsimp only at hreg hpiece
    rw [Nat.add_zero, List.replicate_zero, List.append_nil] at hpiece
    have hsz := expandF_size f hf
    rw [front1Bytes_eq] at hsz
    have hraw := hM.2.1
    have hqe : qe ≤ XB.pzB := by
      simp only [regions1, List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with hE | hE | hE | hE | hE <;> cases hE <;> decide
    apply ByteArray.ext
    apply Array.ext'
    rw [extract_toList, extract_toList]
    -- raw side through the region
    have e1 : (raw.data.toList.drop s).take (e - s) =
        (((raw.data.toList.drop qs).take (qe - qs)).drop (s - qs)).take (e - s) := by
      rw [list_drop_take_sub _ _ _ _ _ (by omega)]; congr 2; omega
    have hreg' := congrArg (fun b : ByteArray => b.data.toList) hreg
    simp only [extract_toList] at hreg'
    rw [e1, hreg', Nat.add_sub_cancel_left, list_drop_take_sub _ _ _ _ _ (by
      have : qd + (qe - qs) ≤ frontBytes := by
        simp only [regions1, List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with hE | hE | hE | hE | hE <;> cases hE <;> decide
      omega)]
    -- v1 front side through the piece
    rw [hq3, show (expandF f).data.toList.drop (o1 + (d - src)) =
        ((expandF f).data.toList.drop o1).drop (d - src) by rw [List.drop_drop]]
    rw [show ((((expandF f).data.toList.drop o1).drop (d - src)).take (e - s)) =
        ((((expandF f).data.toList.drop o1).take c).drop (d - src)).take (e - s) by
      rw [List.drop_take, List.take_take]; congr 1; omega]
    rw [hpiece, Nat.add_sub_cancel_left, list_drop_take_sub _ _ _ _ _ (by omega)]
    congr 2; omega
  · obtain ⟨r, tp, w⟩ := n
    have hc := List.all_eq_true.mp nonces2_ok _ hn
    obtain ⟨⟨o1, src, c, z⟩, hp, hc⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hs1, hc1⟩, hz1⟩, hw8⟩, hq⟩ := hc
    obtain ⟨⟨qs, qe, qd⟩, hqm, hq⟩ := List.any_eq_true.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    dsimp only at *
    subst hs1 hc1 hz1
    have hreg := hM.2.2 (qs, qe, qd) (regions_eq ▸ hqm)
    have hpiece := expandF_piece f hf hp
    dsimp only at hreg hpiece
    have hreg' := congrArg (fun b : ByteArray => b.data.toList) hreg
    simp only [extract_toList] at hreg'
    have hfront : qd + (qe - qs) ≤ frontBytes := by
      simp only [regions1, List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with hE | hE | hE | hE | hE <;> cases hE <;> decide
    have e1 : (raw.data.toList.drop r).take 8 =
        (((raw.data.toList.drop qs).take (qe - qs)).drop (r - qs)).take 8 := by
      rw [list_drop_take_sub _ _ _ _ _ (by omega)]; congr 2; omega
    rw [e1, hreg', Nat.add_sub_cancel_left, list_drop_take_sub _ _ _ _ _ (by omega), hq3]
    rw [Nat.add_sub_of_le hw8] at hpiece
    exact hpiece

end Lvm6.CompactB2
