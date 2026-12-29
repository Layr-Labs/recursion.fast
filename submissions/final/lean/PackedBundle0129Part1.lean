import LvmQSigSound
import PackedBundle0138Part1
import PackedBundle0090Part2

section ScopeLvmQAcc
-- New for lvm (AC-Q): the gadget Q_acc (BLUEPRINT §12.5, A23) and what its rows and assertions give.

-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmQAccSoundOff`, outside its import closure.)

-- ===== merged from `LvmQAccHdr` (GOLF module merge: `LvmQAccHdr.lean` is now a stub importing `LvmQAcc`) =====
section
-- New for lvm (AC-Q): the child's `PUB` lanes (`Pub.hdrLanes` of `pubOf`, A23) as stream lanes, and
-- phase 3b (`accFold`, AC-V) as a function of the reader position. Searched: LvmNodeSoundIn's
-- `hdrLanes`/`pub_cells` (the parent's header from bytes, not `pubOf`), HAR's `*_run` lemmas (other phases).

/-!
# The child's header and phase 3b

* **`pubOf_hdrLanes`**: `(pubOf vk c Σ).hdrLanes` lane `i < 747` is `Σ`'s lane `11 + i` (the header
  from byte 8 is in the seed query), except the key lanes `1 … 4`, which are `digestLanes vk`.
* **`pubEval_child`**: hence `pubEval` of the child's `PUB` lanes is `qpub`'s sum on streamed cells.
* **`accFold_run`**: phase 3b from position `P`: `κ` at `P + 40 + 72 i`, `h` at `P + 72 dk + 40 + 24 j`,
  `t` after them, the zero scalar in the next entry; the four checks; the position after.
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1 DM

end Lvm.QAcc
end
-- ===== end of `LvmQAccHdr` =====

/-!
# Q_acc

Inputs (`AccIn`): the lane `L` of phase 3b's start position in the child's stream (`P = 8 L`: the
evaluations item is still pending there), the table gadget's cells (the table point `rc`, `PUB`'s
point `ppt` and value-column evaluation `pv`, the `fixCols` evaluations `fx`, all of the child),
the current proof's `PUB` cells from `pb` (lane 0 = the node flag `b`, the gate; lanes `1 … 4` = `vk`;
lanes `615 …` = `acc_in`). The child's `κ'`, `h'`, `t'`, zero scalar and header lanes are stream loads.

**`qacc A`**: (4) `pv = Σ_i eq(ppt, i)·L'_i` over the child's `PUB` lanes; (1) `y' = Σ_k eq(κ', k)·fx_k`;
(2) `h'₀ = acc_in'.y`, `Σ_j h'_j = y'`; `h'(t')` by Horner; the line point `acc_in'.pt_i + t'(acc_in'.pt_i
+ b_i)` with `b = rc ++ κ'`; (3) both equal to the current `acc_in` (`PUB`), the zero scalar is `0`.
Every assertion is gated by `b`. Nothing evaluates a fixed column.

**`qacc_facts`**: with the gate on and the stream bound, the six equations (`AccFacts`).
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1

/-- Q_acc's inputs. -/
structure AccIn where
  /-- The lane of phase 3b's start position (`P = 8 L`). -/
  L : Nat
  /-- The batching challenges `κ'` (`Params.accLog`). -/
  dk : Nat
  /-- The low coordinates of `κ'`'s split `eq` table (`la ≤ dk`). -/
  la : Nat
  /-- `PUB`'s log-height (its point's coordinates). -/
  τp : Nat
  /-- The current proof's `PUB` cell `0`. -/
  pb : Nat
  /-- The child's table point (`tablePoint`'s cells). -/
  rc : List Cell
  /-- The child's `PUB` table point. -/
  ppt : List Cell
  /-- The child's `PUB` value-column evaluation. -/
  pv : Cell
  /-- The child's `fixCols` evaluations, in `fixSent`'s order. -/
  fx : List Cell

namespace AccIn

variable (A : AccIn)

end AccIn

end Lvm.QAcc

end ScopeLvmQAcc
