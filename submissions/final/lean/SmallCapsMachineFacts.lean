import SmallCapsExtractProgram
import SmallCapsRecover
import ShortFrontDenseShape

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList recoverSlot rDensePos rDenseTmp rDenseAux denseChain)

theorem noLoop_recover (slots : List ((Nat × Nat) × Nat)) : NoLoopT (recoverList slots) := by
  induction slots with
  | nil => trivial
  | cons x xs ih => exact ⟨ShortFrontAligned.recoverSlot_noLoop .., ih⟩

theorem recover_noOut (slots : List ((Nat × Nat) × Nat)) : hasOut (recoverList slots) = false := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    have noOne : hasOut (recoverSlot x.2 x.1) = false := by
      unfold recoverSlot ShortFrontAligned.recoverWord ShortFrontAligned.joinedWord
      split <;> (first | split | skip) <;>
        simp [hasOut, ShortFrontAligned.alignPair, ShortFrontAligned.maskWord, readAt]
    change (hasOut (recoverSlot x.2 x.1) || hasOut (recoverList xs)) = false
    rw [noOne, ih]
    rfl

theorem wf_reset : WF resetDense := by
  simp +decide [resetDense, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux]

theorem resetScratch (I : Array Word) (s : St) (inv : Inv s.M) :
    ShortFrontAligned.DenseScratchZero (semXIR I resetDense s) := by
  have fit : regs ≤ s.M.size := inv.1
  change ShortFrontAligned.DenseScratchZero ⟨ShortFrontAligned.setScratch s.M 0 0 0,s.o⟩
  refine ⟨ShortFrontAligned.read_scratch_pos _ 0 0 0 (by change 212 < s.M.size; change 256 ≤ s.M.size at fit; omega),
    ShortFrontAligned.read_scratch_tmp _ 0 0 0 (by change 213 < s.M.size; change 256 ≤ s.M.size at fit; omega), ?_⟩
  change rd (ShortFrontAligned.setScratch s.M 0 0 0) rDenseAux = 0
  unfold ShortFrontAligned.setScratch
  apply rd_set_self
  simp only [size_set, rDenseAux]
  change 256 ≤ s.M.size at fit
  omega

theorem resetHeap (I : Array Word) (s : St) (j : Nat) (hj : regs ≤ j) :
    rd (semXIR I resetDense s).M j = rd s.M j := by
  change rd (ShortFrontAligned.setScratch s.M 0 0 0) j = rd s.M j
  apply ShortFrontAligned.rd_setScratch_other
  simp only [ShortFrontAligned.separate, regs, rDensePos, rDenseTmp, rDenseAux] at *
  omega

theorem wf_emitSegment (base : Nat) (sg : Seg) (depth : depthSeg sg ≤ 9) :
    WF (emitSegment base sg) :=
  ⟨by simp +decide [leftPre, WF, Prim.dst, oR, oBd, oKF], wf_segIR apC _ 0 (by omega)⟩

theorem wf_emitLeft : WF emitLeftChild :=
  ⟨wf_copySpans _, wf_emitSegment _ _ signed_segments.2.2.1,
    wf_emitSegment _ _ signed_segments.2.2.2.1, wf_outCpIR ..⟩

theorem noLoop_emitLeft : NoLoopT emitLeftChild :=
  ⟨noLoopT_copySpans _, ⟨trivial,noLoopT_segIR ..⟩,
    ⟨trivial,noLoopT_segIR ..⟩, noLoopT_outCpIR ..⟩

theorem wf_layeredOut : WF layeredOut :=
  ⟨by simp [readAt, WF, Prim.dst, rB6, rA], ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_emitLeft,
    wf_rightOutIR _ _ _ _⟩, wf_leafOutIR _ _ _⟩

theorem noLoop_layeredOut : NoLoopT layeredOut :=
  ⟨⟨trivial,trivial⟩, ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT],
    noLoopT_leafStmtIR .., noLoop_emitLeft,noLoopT_rightOutIR ..⟩, noLoopT_leafOutIR ..⟩

end Multiproof.SmallCaps
