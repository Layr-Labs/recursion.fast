-- R15 H19 port of CryptoOps #140 G3C24Exec.
import R15Front
import R15Out
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open RecursionFast.WitnessSending (decode)
open Lvm6.X.ScheduleChain

theorem wf_nodeOut24 : WF nodeOutIR24 :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_leftOutIR _ _ _ leftSeg24_facts.2.1,
    wf_rightOutIR _ _ _ _⟩

theorem noLoopT_nodeOut24 : NoLoopT nodeOutIR24 :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _,
    noLoopT_leftOutIR _ _ _, noLoopT_rightOutIR _ _ _ _⟩

theorem wf_outIR24 : WF outIR24 :=
  ⟨by simp +decide [readAt, WF, Prim.dst, rA, rB6], wf_nodeOut24, wf_leafOutIR _ _ _⟩

theorem noLoopT_outIR24 : NoLoopT outIR24 :=
  ⟨by simp [readAt, NoLoopT], noLoopT_nodeOut24, noLoopT_leafOutIR _ _ _⟩

theorem noLoopT_read24IR (i : ℕ) : NoLoopT (read24IR i) := noLoopT_readGIR ..

theorem noLoopT_reads24 : NoLoopT readsIR24 :=
  ⟨noLoopT_read24IR _, noLoopT_read24IR _, noLoopT_read24IR _, noLoopT_read24IR _⟩

theorem leftSeg24_bounds : segCost leftSeg24 ≤ 10000000 ∧ segOuts leftSeg24 ≤ 1000000 ∧
    segSize leftSeg24 ≤ 50000 := by
  decide +kernel

attribute [local irreducible] leftSeg24

theorem cost_nodeOut24 (t : ℕ) : cost nodeOutIR24 t ≤ 100000000 := by
  have h := leftSeg24_bounds.1
  simp only [nodeOutIR24, nodeOutIR24At, cost, emit6IR, tcp6IR, tcp6Body, blkSteps,
    List.length_cons, List.length_nil, cost_leafStmtIR, cost_leftOutIR leftSeg24 tB24 sB24 t leftSeg24_facts.1,
    cost_rightOutIR nD colB6 stride6 sLB24 t (by simp only [nD]; norm_num),
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  norm_num [nD]
  omega

theorem outs_nodeOut24 (t : ℕ) : outs nodeOutIR24 t ≤ 2000000 := by
  have h := (outs_leftOutIR_le leftSeg24 tB24 sB24 t).trans
    (Nat.add_le_add_right leftSeg24_bounds.2.1 597)
  simp only [nodeOutIR24, nodeOutIR24At, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIR,
    outs_rightOutIR nD colB6 stride6 sLB24 t (by simp only [nD]; norm_num),
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  norm_num [nD]
  omega

theorem sizeIR_nodeOut24 : sizeIR nodeOutIR24 ≤ 62000 := by
  have h := leftSeg24_bounds.2.2
  simp only [nodeOutIR24, nodeOutIR24At, sizeIR, emit6IR, tcp6IR, tcp6Body, blkSteps,
    List.length_cons, List.length_nil, sizeIR_leafStmtIR, sizeIR_leftOutIR, rightOutIR,
    sizeIR_leafOutIR, sizeIR_outCpIR]
  norm_num
  omega

theorem cost_reads24 (t : ℕ) : cost readsIR24 t ≤ 2 ^ 38 := by
  have h (i : ℕ) (hi : i < 4) : cost (read24IR i) t =
      14 + 2 ^ htH i * (6572 + 6532 * (htH i - lvH i) + 9 * readPad24 i + 25 * readOcc24 i) := by
    unfold read24IR
    rw [cost_readGIR _ _ _ _ _ _ _ _ t] <;> interval_cases i <;> decide
  simp only [readsIR24, cost, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  decide

theorem cost_outIR24 (t : ℕ) : cost outIR24 t ≤ 100000005 := by
  have h := cost_nodeOut24 t
  simp only [outIR24, outIRG, cost, readAt, blkSteps, List.length_cons, List.length_nil,
    cost_leafOutIR nD colB6 stride6 t (by simp only [nD]; norm_num)]
  norm_num [nD]
  omega

theorem nch24_exact : nch24 = 1347 := ScheduleChain.checkedReplay24.2.2.1
theorem sizeIR_chain24 : sizeIR chain24 ≤ 54203 := by
  rw [chain24, sizeIR_chainIR, tab24_length, nch24_exact]
  have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
  omega

theorem sizeIR_out24 : sizeIR outIR24 ≤ 62100 := by
  have h := sizeIR_nodeOut24
  simp only [outIR24, outIRG, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil, sizeIR_leafOutIR]
  norm_num
  omega

theorem sizeIR_front24 : sizeIR frontIR24 ≤ 56754 := by
  rw [frontIR24, sizeIR_seq, sizeIR_seq, show sizeIR (idxIR4 bX6 pL24) = 294 from sizeIR_idxIR6]
  have h := sizeIR_chain24
  have hr : sizeIR readsIR24 = 2255 := by simp only [readsIR24, sizeIR, read24IR, sizeIR_readGIR]
  omega


theorem safe_front24 (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz24)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length frontIR24 := by
  refine .seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_reads24))
  · exact safe_idxIR4 _ _ (by rw [show pL24 = 30760 from rfl]; norm_num)
      (tape_count_le4 c π L (hs_posL hs) ht)
  · exact safe_chainIR c π L (hs_posL hs) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
      (nw_sd6 _ (by decide) (by decide) (by decide))

#print axioms safe_front24
#print axioms cost_reads24
#print axioms cost_outIR24
#print axioms sizeIR_front24
#print axioms sizeIR_out24
#print axioms outs_nodeOut24
end Lvm6.X
