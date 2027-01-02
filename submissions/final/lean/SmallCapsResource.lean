-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
import SmallCapsResourceOutputSize

set_option autoImplicit false
set_option maxRecDepth 22000


namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem noLoop_cost : ∀ (P : XIR), NoLoopT P → ∀ t, cost P t = cost P 0
  | .blk _, _, _ => rfl
  | .load .., _, _ => rfl
  | .store .., _, _ => rfl
  | .input .., _, _ => rfl
  | .out _, _, _ => rfl
  | .seq p q, h, t => by simp only [cost,noLoop_cost p h.1 t,noLoop_cost q h.2 t]
  | .ite _ p q, h, t => by simp only [cost,noLoop_cost p h.1 t,noLoop_cost q h.2 t]
  | .loopK _ _ _ p, h, t => by simp only [cost,noLoop_cost p h t]
  | .loopT .., h, _ => h.elim

theorem noLoop_outs : ∀ (P : XIR), NoLoopT P → ∀ t, outs P t = outs P 0
  | .blk _, _, _ => rfl
  | .load .., _, _ => rfl
  | .store .., _, _ => rfl
  | .input .., _, _ => rfl
  | .out _, _, _ => rfl
  | .seq p q, h, t => by simp only [outs,noLoop_outs p h.1 t,noLoop_outs q h.2 t]
  | .ite _ p q, h, t => by simp only [outs,noLoop_outs p h.1 t,noLoop_outs q h.2 t]
  | .loopK _ _ _ p, h, t => by simp only [outs,noLoop_outs p h t]
  | .loopT .., h, _ => h.elim

theorem noOut_outs : ∀ (P : XIR) (t : Nat), hasOut P = false → outs P t = 0
  | .blk _, _, _ => rfl
  | .load .., _, _ => rfl
  | .store .., _, _ => rfl
  | .input .., _, _ => rfl
  | .out _, _, h => by contradiction
  | .seq p q, t, h => by
    have e : hasOut p = false ∧ hasOut q = false := Bool.or_eq_false_iff.mp h
    rw [outs,noOut_outs p t e.1,noOut_outs q t e.2]
  | .ite _ p q, t, h => by
    have e : hasOut p = false ∧ hasOut q = false := Bool.or_eq_false_iff.mp h
    simp only [outs,noOut_outs p t e.1,noOut_outs q t e.2,max_self]
  | .loopK _ _ _ p, t, h => by simp only [outs,noOut_outs p t h,Nat.mul_zero]
  | .loopT _ _ _ p, t, h => by simp only [outs,noOut_outs p t h,Nat.mul_zero]

theorem noOut_copySpans (xs : List CopySpan) : hasOut (copySpans xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem cost_copySpans (xs : List CopySpan) (t : Nat) :
    cost (copySpans xs) t ≤ 17*xs.length+13*(xs.map fun c => c.len).sum+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cost (copySpan x) t + cost (copySpans xs) t + 1 ≤ _
    by_cases h : x.len < 2^64
    · rw [copySpan,cost_scpIR _ _ _ _ t h]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
    · have h' : (toWord x.len).toNat ≤ x.len := Nat.mod_le _ _
      have e : cost (copySpan x) t = 16+13*(toWord x.len).toNat := by
        simp only [copySpan,scpIR,scpLoop,scpBody,cost,blkSteps,List.length_cons,List.length_nil]
        norm_num
        ring
      rw [e]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem copySpans_words : (childCopies.map fun c => c.len).sum = 51497 := copySpanChecks.2.2.2

theorem cost_emitLeft_le (t : Nat) : cost emitLeftChild t ≤ 12000000 := by
  have cp := cost_copySpans childCopies t
  rw [copySpans_count,copySpans_words] at cp
  have a := cost_segIR_okX apC t proofSegment 0 signed_segments.1
  have b := cost_segIR_okX apC t traceSegment 0 signed_segments.2.1
  have total : segCost proofSegment+segCost traceSegment ≤ 10000000 := by decide +kernel
  have pre (base : Nat) : cost (leftPre base) t = 5 := rfl
  simp only [emitLeftChild,emitSegment,cost,pre,a,b,cost_outCpIR sB6 597 t (by decide)]
  change _ ≤ 12000000
  change cost reorderChild t ≤ 17 * 2068 + 13 * 51497 + 1 at cp
  omega

theorem outs_emitLeft_le (t : Nat) : outs emitLeftChild t ≤ 102114 := by
  have a := outs_segIR apC proofSegment 0 t
  have b := outs_segIR apC traceSegment 0 t
  have c := signed_segments.2.2.2.2.2.2
  have z : outs reorderChild t = 0 := noOut_outs _ _ (noOut_copySpans _)
  simp only [emitLeftChild,emitSegment,leftPre,outs,z,outs_outCpIR sB6 597 t (by decide)]
  omega

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem front_cost_le (pos : Nat) (slots : List ((Nat × Nat) × Nat)) (cap : Nat → Nat) (t : Nat)
    (hlen : slots.length ≤ 8341) :
    cost (layeredFront pos (recoverList slots) cap) t ≤ 450000000000+2700*t := by
  have c := ShortFrontAligned.cost_denseChain_le pos (nCh6 P17) chainTable t
  rw [chainTable_length] at c
  have hn := chainOK6_P17.nCh
  have r : cost (layeredReads pos cap) t ≤ 449000000000 := by
    simp only [layeredReads,cost,cost_read6IR]
    norm_num [readCost6]
  have recCost : cost (recoverList slots) t ≤ 41*slots.length+1 :=
    ShortFrontAligned.prefix_fold_cost slots t
  have reset : cost resetDense t = 5 := rfl
  simp only [layeredFront,cost,reset,r,cost_idxIR4]
  have chainN : nCh6 P17 < 2048 := hn
  omega

theorem front_outs_zero (pos : Nat) (slots : List ((Nat × Nat) × Nat)) (cap : Nat → Nat) (t : Nat) :
    outs (layeredFront pos (recoverList slots) cap) t = 0 := by
  have z := noOut_outs _ t (recover_noOut slots)
  simp only [layeredFront,layeredReads,outs,z,outs_idxIR4,outs_read6IR,resetDense,
    ShortFrontAligned.outs_denseChain,Nat.zero_add]

/-- `kfix_add_five`: the last step of `layered_out_bounds`, over a variable so that the kernel never
reduces the `max` of the concrete costs. -/
theorem kfix_add_five (X : Nat) (h : X ≤ 24999995) : 3 + (X + 1) + 1 ≤ 25000000 := by omega

theorem layered_out_bounds (t : Nat) :
    cost layeredOut t ≤ 25000000 ∧ outs layeredOut t ≤ 630000 := by
  have ca := cost_emitLeft_le t
  have oa := outs_emitLeft_le t
  have ee : cost (emit6IR (toWord 1)) t = 3 := rfl
  have et : cost (tcp6IR 12 4) t ≤ 100 := by
    rw [noLoop_cost _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]
    decide
  have ea : cost (leafStmtIR 8 7) t ≤ 1000000 := by
    rw [noLoop_cost _ (noLoopT_leafStmtIR ..) t]
    decide
  have er : cost (rightOutIR nD treeColB6 treeStride6 sLB6) t ≤ 6000000 := by
    rw [noLoop_cost _ (noLoopT_rightOutIR ..) t]
    decide
  have el : cost (leafOutIR nD treeColB6 treeStride6) t ≤ 6000000 := by
    rw [noLoop_cost _ (noLoopT_leafOutIR ..) t]
    decide
  have or' : outs (rightOutIR nD treeColB6 treeStride6 sLB6) t ≤ 524900 := by
    rw [noLoop_outs _ (noLoopT_rightOutIR ..) t]
    decide
  have ol : outs (leafOutIR nD treeColB6 treeStride6) t ≤ 524290 := by
    rw [noLoop_outs _ (noLoopT_leafOutIR ..) t]
    decide
  have oe : outs (emit6IR (toWord 1)) t = 1 := rfl
  have ot : outs (tcp6IR 12 4) t = 4 := by
    rw [noLoop_outs _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]
    decide
  have oh : outs (leafStmtIR 8 7) t = 4 := by
    rw [noLoop_outs _ (noLoopT_leafStmtIR ..) t]
    decide
  constructor
  · simp only [layeredOut,layeredNodeOut,cost,readAt,blkSteps,List.length_cons,List.length_nil,ee]
    change 3 + (max
      (3 + (cost (tcp6IR 12 4) t + (cost (leafStmtIR 8 7) t +
        (cost emitLeftChild t + cost (rightOutIR nD treeColB6 treeStride6 sLB6) t + 1) + 1) + 1) + 1)
      (cost (leafOutIR nD treeColB6 treeStride6) t) + 1) + 1 ≤ 25000000
    have m : max
      (3 + (cost (tcp6IR 12 4) t + (cost (leafStmtIR 8 7) t +
        (cost emitLeftChild t + cost (rightOutIR nD treeColB6 treeStride6 sLB6) t + 1) + 1) + 1) + 1)
      (cost (leafOutIR nD treeColB6 treeStride6) t) ≤ 24999995 := max_le (by omega) (by omega)
    exact kfix_add_five _ m
  · simp only [layeredOut,layeredNodeOut,outs,readAt,oe,ot,oh,Nat.zero_add]
    exact max_le (by omega) (ol.trans (by decide))

end Multiproof.SmallCaps
