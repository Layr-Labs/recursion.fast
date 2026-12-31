import SmallCapsDispatch
import SmallCapsMachineFacts
import SmallCapsResource

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem boundsOk_of_noLoopT {I : Array Word} {t : Nat} :
    ∀ {P : XIR}, NoLoopT P → ∀ s : St, BoundsOk I t P s
  | .blk _, _, _ => trivial
  | .load .., _, _ => trivial
  | .store .., _, _ => trivial
  | .input .., _, _ => trivial
  | .out _, _, _ => trivial
  | .seq _ _, h, s => ⟨boundsOk_of_noLoopT h.1 s, boundsOk_of_noLoopT h.2 _⟩
  | .ite _ _ _, h, s => by
    rw [boundsOk_ite]
    split
    · exact boundsOk_of_noLoopT h.2 s
    · exact boundsOk_of_noLoopT h.1 s
  | .loopK _ _ _ b, h, _ => fun _ _ => boundsOk_of_noLoopT (P := b) h _
  | .loopT .., h, _ => h.elim

private theorem between_tapes_loop_bound (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) (wf : WF p) :
    BoundsOk I t (.loopT c n cap p) s := by
  refine ⟨loopBound.1, fun j hj => ?_⟩
  exact boundsOk_of_noLoopT h _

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

end Multiproof.SmallCaps
