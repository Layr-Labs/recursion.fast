import ExtractChild76
namespace Packed674.ExtractChild76
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
open Packed674.Unified (headerBytes)
open _root_.Trial.Replay (cfg)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Subfield32.Static
private theorem tape_pL_le_div5 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ((extractorInput c π L).toArray.getD pL 0).toNat ≤ (extractorInput c π L).length / 5 := by
  have hlog : 5 * L.length ≤ (extractorInput c π L).length := by
    have := length_logEntries L
    rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
  have hlen : (extractorInput c π L).toArray.getD pL 0 = toWord L.length := by
    rw [← hs, getD_toArray, tape_eq, logWords]
    have hpre : 5 + (π.size + 7) / 8 = ((packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList).length := by
      simp [packBytes_length, Array.length_toList, ByteArray.size_data]; omega
    rw [hpre]
    exact getD_append_length _ _ _
  rw [hlen, toNat_toWord (by omega)]; omega
theorem front_safe (c : Digest) (π : Proof) (L : Log) (hs : π.size = 161872)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length front :=
  .seq (safe_idxIR4 (bX := logBase) (pL := logWord) (by decide) (tape_pL_le_div5 c π L (hs_posL hs) ht))
    (.seq (safe_chainIR c π L (hs_posL hs) hq ht 1185 (tab4 message 1185)
        (by simp [sd6, NoLoopT]) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)))
      (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
        (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
          (.seq (safe_of_noLoopT (noLoopT_cpsIR _))
            (.seq (safe_of_noLoopT (noLoopT_tcpMemIR ..)) (safe_of_noLoopT (noLoopT_tcpMemIR ..)))))))
open Packed674.JointInner.View.StoreCost
private def frontCost := (info (idxIR4 logBase logWord)).join
  ((chain logWord 1185 sd6).join (info
    (.seq (read4IR logBase logWord 124 rows 22 776)
      (.seq (read4IR logBase logWord 8618 (wB4 1) 20 1024) fill))))
private theorem frontCost_eq : info front = frontCost :=
  front_eq _ _ logWord 1185 message sd6
private def decoderCost := frontCost.join (info
  (.seq descent (.seq (splitCols 256) Unified.Machine.output)))
private theorem decoderCost_eq : info decoder = decoderCost := by
  rw [decoder, Packed674.JointInner.View.StoreCost.seq, frontCost_eq]
  rfl
set_option maxHeartbeats 15000000 in
private theorem decoder_checks :
    (wellFormed decoder = true ∧ fixed descent = true ∧ fixed (splitCols 256) = true) ∧
    (hasOutF front = false ∧ hasOutF descent = false ∧ hasOutF (splitCols 256) = false) ∧
    sizeIR decoder = 135784 ∧
    (JointInner.View.limit decoder).valid = true ∧
    (JointInner.View.limit decoder).fixed = 119637409211582 ∧
    (JointInner.View.limit decoder).slope = 2548 := by
  rw [show wellFormed decoder = decoderCost.wf from congrArg Info.wf decoderCost_eq,
      show hasOutF front = frontCost.emits from congrArg Info.emits frontCost_eq,
      show sizeIR decoder = decoderCost.size from congrArg Info.size decoderCost_eq,
      show JointInner.View.limit decoder = decoderCost.bound from congrArg Info.bound decoderCost_eq]
  decide +kernel
theorem structural : WF decoder ∧ NoLoopT descent ∧ NoLoopT (splitCols 256) := by
  rw [← wellFormed_iff, ← fixed_iff, ← fixed_iff]
  exact decoder_checks.1
theorem no_out : hasOutF front = false ∧ hasOutF descent = false ∧
    hasOutF (splitCols 256) = false := decoder_checks.2.1
theorem size : sizeIR decoder = 135784 := decoder_checks.2.2.1
theorem affine : (JointInner.View.limit decoder).valid = true ∧
    (JointInner.View.limit decoder).fixed = 119637409211582 ∧
    (JointInner.View.limit decoder).slope = 2548 := decoder_checks.2.2.2
end Packed674.ExtractChild76
