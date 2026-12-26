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

theorem wf_layeredFront (pos : Nat) (R : XIR) (ok : FrontRecover R) (C : XIR) (chain : FrontChain C)
    (cap : Nat → Nat) : WF (layeredFront pos R C cap) :=
  ⟨wf_idxIR4 ..,ok.wf,wf_reset,chain.wf,wf_layeredReads pos cap⟩

theorem wf_parseLayered : WF (parseIR packedBytes) :=
  (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).1

theorem wf_layeredDec : WF (layeredDec descentBody) :=
  ⟨⟨wf_layeredFront _ _ packed_front _ compact_chain _,
    wf_layeredFront _ _ fallback_front _ fallback_chain _⟩,wf_cpsIR _,descent_ok.wf,wf_layeredOut⟩

theorem wf_layeredIR : WF (layeredIR descentBody) :=
  ⟨wf_parseLayered,⟨wf_checkSize,⟨wf_layeredDec,by simp [WF]⟩⟩,
    (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).2.2⟩

theorem bounds_layeredFront (c : Digest) (p : Proof) (L : Log) (s : St)
    (hHigh : p.size ≤ 284368) (inv : Inv s.M)
    (room : mem6 ≤ s.M.size) (ht : (extractorInput c p L).length ≤ 2^64)
    (R : XIR) (ok : FrontRecover R) (C : XIR)
    (chain : ∀ t : St, Inv t.M → ShortFrontAligned.DenseScratchZero t → chEnd ≤ t.M.size →
      BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length C t)
    (cap : Nat → Nat) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length
      (layeredFront (posL p.size) R C cap) s := by
  let I := (extractorInput c p L).toArray
  let t := (extractorInput c p L).length
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I R indexed
  let ready := semXIR I resetDense recovered
  have v1 : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have v2 : Inv recovered.M := inv_sem I ok.wf v1
  have v3 : Inv ready.M := inv_sem I wf_reset v2
  have size : chEnd ≤ ready.M.size := by
    simp only [ready,recovered,indexed,size_sem]
    exact (show chEnd ≤ mem6 by decide).trans room
  rw [layeredFront]
  refine ⟨?_,boundsOk_of_noLoopT ok.noLoop _,boundsOk_of_noLoopT (show NoLoopT resetDense from trivial) _,?_,
    boundsOk_of_noLoopT (noLoop_layeredReads _ _) _⟩
  · apply boundsOk_of_safe _ (wf_idxIR4 ..) s inv
    exact safe_idxIR4 _ _ (by unfold posL; omega) (tape_count_le4 c p L rfl ht)
  · exact chain ready v3 (resetScratch I recovered v2) size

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
    exact bounds_layeredFront c p L s (by rw [pSize]; decide) inv room ht _ packed_front _
      (fun t ti ts tr => bounds_compactChain c p L pSize hq ht t ti ts tr) _
  · have fSize := kind.resolve_left pSize
    have zero : rd s.M rIsSz = 0 := by by_contra hz; exact pSize (packed.mp hz)
    have low : ShortFrontAligned.logicalFront ≤ p.size := by rw [fSize]; decide
    have program : fallbackChain =
        ShortFrontAligned.denseChain (posL p.size) (nCh6 P17) chainTable sd6 := by
      rw [fallbackChain, fSize]
    rw [if_pos zero,fallbackFront,← fSize]
    exact bounds_layeredFront c p L s (by rw [fSize]; decide) inv room ht _ fallback_front _
      (fun t ti ts tr => by
        rw [program]
        exact bounds_layeredChain c p L low hq ht t (virtualOf_model c p L t low ti ts) tr) _

end Multiproof.SmallCaps
