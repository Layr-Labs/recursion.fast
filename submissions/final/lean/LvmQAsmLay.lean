import PackedBundle0135
-- New for lvm (WP-16a): the input map of the assembled node program (BLUEPRINT A19) and Q_link's
-- position `BITS` classes (WP-11b-QL §2, A20).
import LvmQSigLeaf

/-!
# The input map and the position `BITS` classes

The node program's `K` input cells, in order (every region an input array, the arrays tiling
`[0, nK)`, WP-9b's `inOkB`):

| region | cells | array |
|---|---|---|
| stream `Σ` (lane `j` at `j`) | `17·2^rl` | 17-bundle, stride 17, aliased on `C_rec` columns 0–16 |
| `σ'` (`I.sg`) | `2^10` | aliased on `C_rec` column 17 |
| `KS` messages from the split `ksSplit` (`I.xs`) | `17·2^9` | 17-bundle, aliased on `KS`'s `X` columns |
| `KS` digests from the split (`I.ys`) | `4·2^9` | 4-bundle, aliased on `KS`'s `Y` lanes 0–3 |
| trace digest (`I.md`) | `4` | 4-bundle `τ = 0`, `KS` row `B − 1` |
| `PUB` (`pb`) | `2^10` | public: the header's 615 lanes (`b, vk, c_L, s, n, h, σ_leaf`) |
| `QLT` (`qt`) | `2^aQT` | public: Q_link's static table `qltData` |
| `BITS` outputs (`ob`) | `2^bo` | written: Q_sig's regions, the position bits, fields and spares, `s'`'s bits, the PoW fields, the lane classes' spares (`nsB … spEnd`) |

`Q_sig`'s flag, `vk`, `c_L`, `σ_leaf` are `PUB` lanes `0`, `1`, `5`, `18`; Q_link's flag is `PUB`
lane `0`. The position classes (`posSpecs`; lvm2 EV-DIET B: one class per answer lane, shared by all
openings): an opening's row per positions answer and lane `l` writes the bits of the lane that belong to
positions (`bit`, into Q_link's bit region, the form of `LvmQLinkBits.PosBits`; every padded position of
Q_link's bit region, `nRows`) and the fields of the positions that start or end in the lane (`fld`, A20:
`lo` at `fl + g`, `hi` at `fl + 2^pa + g`; positions past `t` write two spare cells, bits past the padded
region spare cells, `spOf`): its `laneOuts`. Lane `l`'s class has the rows of every opening that uses the
lane (in `opens` order) and the union of their outputs (`lnOuts`); a row's output that is not one of its
opening's goes to a spare cell of its own (`posOc`, the region `nsB` after the PoW fields).
-/

set_option autoImplicit false

namespace Lvm.QAsm

open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab

/-- The configuration of a parameter set's node program. -/
structure QCfg where
  /-- The parameter record. -/
  p : Params
  /-- `log₂` of `C_rec`'s rows (`R = 2^rl`). -/
  rl : Nat
  /-- The child's chain-length bound `n' ≤ 2^ln` (`logN`). -/
  ln : Nat
  /-- Q_link's QLT loop (`2^aQ` entries), step array (`2^K`), `readd` region (`2^m`), positions (`2^pa`). -/
  aQ : Nat
  K : Nat
  m : Nat
  pa : Nat
  /-- The QLT array's log-height (`3·2^aQ ≤ 2^aQT`). -/
  aQT : Nat
  /-- The BITS output region's log-size. -/
  bo : Nat

section Regions

variable (C : QCfg)

/-! Q_sig's output regions (sizes as `SigRegLt`), then the position bits, fields and spares (then `s'`'s
bits `bsB`, the PoW fields `pwB` and the lane classes' spares `nsB`, below). -/
end Regions

/-! ## The lane classes (lvm2 EV-DIET B)

Lane `l`'s class: the rows of every opening whose positions use lane `l` (`lnOps`, in `opens` order;
`nRows o` rows each), the outputs `lnOuts` (bits `0 … nb − 1`, `nb` the most bits any of them has in the
lane, then every field output of theirs once). Output `j` of a row of opening `k` goes to `posCell` of the
opening's output with the same word function (`laneOuts` has no two outputs with one word function), else
to the row's spare cell `sb + j − laneBits` (`posOc`): a row of `o` has `|lnOuts| − laneBits` spare cells
from `sb`, the openings' rows one after the other from `spBase l` (`posRowsAux`), the classes one after
the other from `nsB` (after the PoW fields). -/

section
variable (C : QCfg) (bpl : Nat → Nat → Bool × Nat) (l : Nat)
end

end Lvm.QAsm
