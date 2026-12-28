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


/-- What the front's restoration program must satisfy for the shared front proofs. -/
structure FrontRecover (R : XIR) : Prop where
  wf : WF R
  noLoop : NoLoopT R
  noOut : hasOut R = false
  cost : ∀ t, cost R t ≤ 483000
  keep : ∀ (I : Array Word) (s : St), Inv s.M → ShortFrontAligned.denseBase+ShortFrontAligned.denseWords ≤ s.M.size →
    ∀ j, regs ≤ j → ShortFrontAligned.denseBase+ShortFrontAligned.denseWords ≤ j → rd (semXIR I R s).M j = rd s.M j

theorem recoverList_front (slots : List ((Nat × Nat) × Nat)) (len : slots.length ≤ 9384)
    (loc : ∀ e ∈ slots, e.2 < 9384)
    (fits : ∀ size, ShortFrontAligned.denseBase+ShortFrontAligned.denseWords ≤ size →
      ∀ e ∈ slots, ShortFrontAligned.SlotFits size e) :
    FrontRecover (recoverList slots) where
  wf := ShortFrontAligned.prefix_fold_wf slots
  noLoop := noLoop_recover slots
  noOut := recover_noOut slots
  cost := fun t => (ShortFrontAligned.prefix_fold_cost slots t).trans (by omega)
  keep := fun I s inv room j heap high =>
    ShortFrontAligned.recoverList_other I slots s inv (fits _ room) j heap (fun e he => by
      have := loc e he
      change ¬ j = 33488896 + e.2
      change 33488896+9553 ≤ j at high
      omega)

theorem fallback_front : FrontRecover recoverFallback :=
  recoverList_front fallbackSlots (by simp [fallbackSlots])
    (fun e he => by
      obtain ⟨j, h, rfl⟩ := List.mem_map.mp he
      exact List.mem_range.mp h)
    fallbackSlots_fits

theorem decodeFront_noOut (base : Nat) (xs : List (NonceCode.Spec × Nat)) :
    hasOut (NonceCode.decodeFront base xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [NonceCode.decodeFront, NonceCode.decodeList, hasOut, Bool.false_or] at ih ⊢
    simp [NonceCode.decodeSlot, NonceCode.decodeIR, hasOut, ih]

theorem staticSlots_length : staticSlots.length ≤ 9384 := by
  have := (List.filter_sublist (p := fun x : (Nat × Nat) × Nat => x.1.2 == 8) (l := frontSlots.zipIdx)).length_le
  rw [List.length_zipIdx, frontSlots_length] at this
  exact this

theorem packed_front : FrontRecover recoverPacked where
  wf := ⟨ShortFrontAligned.prefix_fold_wf _, NonceCode.decodeFront_wf _ _⟩
  noLoop := ⟨noLoop_recover _, NonceCode.decodeFront_noLoop _ _⟩
  noOut := by
    change (hasOut (recoverList staticSlots) || hasOut (NonceCode.decodeFront streamBase codedSlots)) = false
    rw [recover_noOut, decodeFront_noOut]
    rfl
  cost := fun t => by
    have a : cost (recoverList staticSlots) t ≤ 41 * staticSlots.length + 1 :=
      ShortFrontAligned.prefix_fold_cost staticSlots t
    have b := NonceCode.decodeFront_cost streamBase t codedSlots
    have l := staticSlots_length
    rw [codedSlots_length] at b
    change cost (recoverList staticSlots) t + cost (NonceCode.decodeFront streamBase codedSlots) t + 1 ≤ _
    omega
  keep := fun I s inv room j heap high => by
    let mid := semXIR I (recoverList staticSlots) s
    have inv' : Inv mid.M := afterStatic_inv I s inv
    have room' : ShortFrontAligned.denseBase+ShortFrontAligned.denseWords ≤ mid.M.size := by
      simpa only [mid, size_sem] using room
    have run : semXIR I recoverPacked s = semXIR I (NonceCode.decodeFront streamBase codedSlots) mid := by
      unfold recoverPacked
      rw [semXIR_seq]
    rw [run, (NonceCode.decodeFront_sem I streamBase codedSlots mid inv' (codedSlots_fits _ room')
      codedSlots_unique).2 j heap (fun e he => by
        obtain ⟨f, slot, _⟩ := mem_codedSlots he
        have := (slot_kind slot).1
        change ¬ j = 33488896 + e.2
        change 33488896+9553 ≤ j at high
        omega)]
    exact ShortFrontAligned.recoverList_other I staticSlots s inv (staticSlots_fits _ room) j heap
      (fun e he => by
        obtain ⟨slot, _⟩ := mem_staticSlots he
        have := (slot_kind slot).1
        change ¬ j = 33488896 + e.2
        change 33488896+9553 ≤ j at high
        omega)

/-- What the front's chain program must satisfy for the shared shape proofs. -/
structure FrontChain (C : XIR) : Prop where
  wf : WF C
  noOut : hasOut C = false
  cost : ∀ t, cost C t ≤ 216 + 9 * chainTable.length + 240 * t
  size : sizeIR C ≤ 600 + 10 * chainTable.length

theorem fallback_chain : FrontChain fallbackChain where
  wf := ShortFrontAligned.wf_denseChain ..
  noOut := ShortFrontAligned.hasOut_denseChain ..
  cost := fun t => (ShortFrontAligned.cost_denseChain_le _ _ _ t).trans (by omega)
  size := (ShortFrontAligned.size_denseChain_le ..).trans (by omega)

theorem compact_chain : FrontChain compactChain where
  wf := ShortFrontAligned.wf_denseChainK _ _ _ _ _ _ wf_sdCk
  noOut := ShortFrontAligned.hasOut_denseChainK _ _ _ _ _ _ hasOut_sdCk
  cost := fun t => (ShortFrontAligned.cost_denseChainK_le _ _ _ _ _ _ _ t).trans (by
    have := cost_sdCk t
    have := compactTable_le
    omega)
  size := (ShortFrontAligned.size_denseChainK_le ..).trans (by
    have := sizeIR_sdCk
    have := compactTable_le
    omega)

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
