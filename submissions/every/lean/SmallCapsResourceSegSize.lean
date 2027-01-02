import SmallCapsResourceFrontSize

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

private theorem size_emitSegment (base : Nat) (seg : Seg) :
    sizeIR (emitSegment base seg) = 5 + segSize seg + 1 := by
  simp only [emitSegment, sizeIR_seq, sizeIR_segIR]
  have eq : sizeIR (leftPre base) = 5 := rfl
  rw [eq]

private theorem size_emitLeft_aux (rc s1 s2 cp : XIR)
    (hrc : sizeIR rc ≤ 80100) (hs : sizeIR s1 + sizeIR s2 ≤ 30012) (hcp : sizeIR cp = 20) :
    sizeIR (.seq rc (.seq s1 (.seq s2 cp))) ≤ 120000 := by
  simp only [sizeIR_seq]
  omega

theorem size_emitLeft : sizeIR emitLeftChild ≤ 120000 := by
  have h := reorderChild_size
  have x : segSize proofSegment + segSize traceSegment ≤ 30000 := by decide +kernel
  have hs : sizeIR (emitSegment canonicalBase proofSegment) +
      sizeIR (emitSegment tB6 traceSegment) ≤ 30012 := by
    rw [size_emitSegment, size_emitSegment]
    omega
  exact size_emitLeft_aux reorderChild (emitSegment canonicalBase proofSegment)
    (emitSegment tB6 traceSegment) (outCpIR sB6 597) h hs (sizeIR_outCpIR sB6 597)

end Multiproof.SmallCaps
