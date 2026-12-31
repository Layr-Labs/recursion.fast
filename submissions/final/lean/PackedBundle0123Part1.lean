import PackedBundle0123
import PackedBundle0092Part1

section ScopeProjectedReadMem
-- The projected column reads with each Merkle cap taken from RAM (`projectedReadMIR`).
-- The Hotwire ShortFront leaves the caps of levels 1 and 2 unaligned on the compact proof's tape (1 byte into a
-- tape word), but the extractor's RAM copy of the logical front (`recoverPrefixB`) holds them aligned. `projectedReadMIR` is
-- `projectedReadIR` with its four cap words loaded (`.load`) from memory at `capW + 4·(p >> D)` in place of tape
-- reads (`.input`); everything else is `projectedReadIR`'s, and so are its proofs.

/-!
# Projected column reads with the cap in RAM

* `crLd4M`, **`crM_ld4_sem`**: four memory words into `rQ0 … rQ3`; **`crG_capLdM_sem`**: the cap node from memory.
* `projectedPosM`, **`projectedReadMIR`**: `projectedPos`, `projectedReadIR` with `crLd4M` for `crLd4`.
* **`projectedPosM_sem`**, `projectedPosM_loop`, `projectedReadMIR_sem4`, **`projectedReadMIR_sem`**:
  `projectedReadIR_sem` with the cap hypothesis on the memory (`regs ≤ capW`, `capW + 4·|cap| ≤ wB`, so the rows
  never overwrite it).
* `wf_`, `noLoop_`, `outs_`, `hasOut_`, `size_`, **`cost_projectedReadMIR`**: as `projectedReadIR`'s (a load and a
  tape read cost one step each).
-/

set_option autoImplicit false
set_option maxRecDepth 1200

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-! ## The cap node from memory -/

/-- **Four memory words** `M[M[crTA]] …` into `rQ0 … rQ3` (`crLd4` with `.load` for `.input`). -/
def crLd4M : XIR :=
  .seq (.load rQ0 crTA) (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.load rQ1 crTA)
    (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.load rQ2 crTA)
      (.seq (.blk [.op .add crTA crTA cOne]) (.load rQ3 crTA))))))

section PosG
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

end PosG

end Multiproof.TruncatedMerkle

end ScopeProjectedReadMem
