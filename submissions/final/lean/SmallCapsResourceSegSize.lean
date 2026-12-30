import SmallCapsResourceFrontSize

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

/-- `kfix_`: the size of an `emitLeftChild`-shaped program, over variables (the kernel evaluates no size). -/
theorem kfix_size_emitLeft_gen25 (r : XIR) (cb tb : Nat) (ps ts : Seg) (hr : sizeIR r ≤ 71239)
    (hs : segSize ps + segSize ts ≤ 25000) :
    sizeIR (.seq r (.seq (emitSegment cb ps) (.seq (emitSegment tb ts) (outCpIR sB6 597)))) ≤ 120000 := by
  simp only [emitSegment, sizeIR_seq, sizeIR_segIR, sizeIR_outCpIR]
  have eq (b : Nat) : sizeIR (leftPre b) = 5 := rfl
  simp only [eq]
  omega

theorem size_emitLeft : sizeIR emitLeftChild ≤ 120000 :=
  kfix_size_emitLeft_gen25 reorderChild canonicalBase tB6 proofSegment traceSegment reorderChild_size
    (by decide +kernel)

end Multiproof.SmallCaps
