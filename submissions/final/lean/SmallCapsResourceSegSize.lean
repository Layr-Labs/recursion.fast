import SmallCapsResourceFrontSize

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem size_emitLeft_tight : sizeIR emitLeftChild ≤ 83000 := by
  have h := reorderChild_size
  have x : segSize proofSegment + segSize traceSegment ≤ 13950 := by decide +kernel
  simp only [emitLeftChild, emitSegment, sizeIR_seq, sizeIR_segIR, sizeIR_outCpIR]
  have eq (b : Nat) : sizeIR (leftPre b) = 5 := rfl
  simp only [eq]
  omega

theorem size_emitLeft : sizeIR emitLeftChild ≤ 120000 :=
  size_emitLeft_tight.trans (by omega)

end Multiproof.SmallCaps
