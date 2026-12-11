import SmallCapsDispatch
import SmallCapsChainBounds
import SmallCapsResource

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem wf_layeredReads (pos : Nat) (cap : Nat → Nat) : WF (layeredReads pos cap) :=
  ⟨wf_read6IR ..,wf_read6IR ..,wf_read6IR ..⟩

theorem noLoop_layeredReads (pos : Nat) (cap : Nat → Nat) : NoLoopT (layeredReads pos cap) :=
  ⟨noLoopT_read6IR ..,noLoopT_read6IR ..,noLoopT_read6IR ..⟩

theorem wf_layeredFront (pos : Nat) (slots : List ((Nat × Nat) × Nat)) (cap : Nat → Nat) :
    WF (layeredFront pos (recoverList slots) cap) :=
  ⟨wf_idxIR4 ..,ShortFrontAligned.prefix_fold_wf slots,wf_reset,ShortFrontAligned.wf_denseChain ..,
    wf_layeredReads pos cap⟩

theorem wf_parseLayered : WF (parseIR packedBytes) :=
  (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).1

theorem wf_layeredDec : WF (layeredDec descentBody) :=
  ⟨⟨wf_layeredFront ..,wf_layeredFront ..⟩,wf_cpsIR _,descent_ok.wf,wf_layeredOut⟩

theorem wf_layeredIR : WF (layeredIR descentBody) :=
  ⟨wf_parseLayered,⟨wf_checkSize,⟨wf_layeredDec,by simp [WF]⟩⟩,
    (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).2.2⟩

theorem bounds_layeredFront (c : Digest) (p : Proof) (L : Log) (s : St)
    (hLow : 76424 ≤ p.size) (hHigh : p.size ≤ 315936) (inv : Inv s.M)
    (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (slots : List ((Nat × Nat) × Nat)) (cap : Nat → Nat) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (layeredFront (posL p.size) (recoverList slots) cap) s := by
  let I := (extractorInput c p L).toArray
  let t := (extractorInput c p L).length
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I (recoverList slots) indexed
  let ready := semXIR I resetDense recovered
  have v1 : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have v2 : Inv recovered.M := inv_sem I (ShortFrontAligned.prefix_fold_wf slots) v1
  have v3 : Inv ready.M := inv_sem I wf_reset v2
  have size : chEnd ≤ ready.M.size := by
    simp only [ready,recovered,indexed,size_sem]
    exact (show chEnd ≤ mem6 by decide).trans room
  rw [layeredFront]
  refine ⟨?_,boundsOk_of_noLoopT (noLoop_recover slots) _,boundsOk_of_noLoopT (show NoLoopT resetDense from trivial) _,?_,
    boundsOk_of_noLoopT (noLoop_layeredReads _ _) _⟩
  · apply boundsOk_of_safe _ (wf_idxIR4 ..) s inv
    exact safe_idxIR4 _ _ (by unfold posL; omega) (tape_count_le4 c p L rfl ht)
  · exact bounds_layeredChain c p L hLow hq ht ready
      (virtualOf_model c p L ready hLow v3 (resetScratch I recovered v2)) size

theorem bounds_layeredDec (c : Digest) (p : Proof) (L : Log) (s : St)
    (inv : Inv s.M) (room : mem6 ≤ s.M.size) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (packed : rd s.M rIsSz ≠ 0 ↔ p.size = packedBytes)
    (kind : p.size = packedBytes ∨ p.size = answerFallbackBytes) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (layeredDec descentBody) s := by
  rw [layeredDec,boundsOk_seq]
  refine ⟨?_,boundsOk_of_noLoopT (show NoLoopT (.seq layeredFill (.seq descentBody layeredOut)) from
    ⟨noLoopT_cpsIR _,descent_ok.noLoopT,noLoop_layeredOut⟩) _⟩
  rw [boundsOk_ite]
  by_cases pSize : p.size = packedBytes
  · rw [if_neg (packed.mpr pSize),compactFront,← pSize]
    exact bounds_layeredFront c p L s (by rw [pSize]; decide)
      (by rw [pSize]; decide) inv room hq ht _ _
  · have fSize := kind.resolve_left pSize
    have zero : rd s.M rIsSz = 0 := by by_contra hz; exact pSize (packed.mp hz)
    rw [if_pos zero,fallbackFront,← fSize]
    exact bounds_layeredFront c p L s (by rw [fSize]; decide)
      (by rw [fSize]; decide) inv room hq ht _ _

end Multiproof.SmallCaps
