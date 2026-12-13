-- New for L13 (the slack package on shape B, `fs6::params::B_SLACK`): `P17B`'s
-- slack groups against the slack ledger `Params17BS`, and the wire widths of DIET-Wire v2 (`fs6::diet::wire_nonce_bits`)
-- checked against this entry's front constants (`ShortFrontBDef`).
import Lvm6FormatP17B
import Lvm6Params17BS
import ShortFrontBDef

/-!
# Shape B's slack groups and DIET-Wire v2's widths

* `P17B_slackGrinds`: `P17B`'s schedule grinds at the threshold groups are `0`; the thresholds' wire widths.
* `wireNonceBits`, `slackNonceBits`; `shortFrontB_eq`, `frontWords_P17B` (1,818 = 1,812 + 3·2), `nonceBits_P17B`
  (1,591 main stream bits, recomputed from the base's and the slack ladder's grinds).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-! ## The shape against the slack ledger -/

/-- **The schedule's grind-0 groups are the slack groups**: `P17B`'s fold, OOD, query and batch groups carry grind
`0` in the schedule (the driver's `pw 0` passes every draw), their tests are the program's thresholds, and the
thresholds' bit widths (`tBits`, the wire's) are fold `12, 12, 12`, query `24, 21, 20`, batch `14`. -/
theorem P17B_slackGrinds : P17B.levels.map (·.gFold) = [0, 0, 0] ∧ P17B.gRing = 0 ∧
    Params17BS.foldT.map Params17BS.tBits = [12, 12, 12] ∧ Params17BS.queryT.map Params17BS.tBits = [24, 21, 20] ∧
    Params17BS.tBits Params17BS.batchT = 14 := by
  decide +kernel

/-- `qV` still covers `qS · 3/2`. -/
theorem qV_ok_P17BS : Params17B.qV ≤ 2 ^ 16 ∧ qSOfB P17B * 3 / 2 ≤ Params17B.qV := by decide +kernel

/-! ## The wire constants (base-dependent: DIET-Wire v2 on 398b348)

DIET-Wire v2 sends an 8-byte prefix (the magic byte, the last 48 nonce bits, i.e. the eight tail `G(2)` nonces,
and `0x03`), the logical front's data words not derived by V, then the main nonce stream bit-packed: a nonce of a
one-shot group of grind `g` takes `g + 4` bits, of level `i`'s query group `min 34 (g + 13)`, `g + 15`, `g + 24` (`i = 0, 1, 2`),
of a grind-0 group none (its nonce is the constant 0). Only the grinds of shape B's WHIR and batch groups move under
the slack package (none of them is a tail nonce), so the main stream is the base's 1,644 bits plus the difference
over the moved groups (the batch, every fold round, the three OOD groups, the three query groups). The data words
gain the three second OOD answers (2 words each). -/

/-- DIET-Wire v2's bits for a nonce of grind `g` (`fs6::diet::wire_nonce_bits`): `g + 4` one-shot, `min 34 (g + 13)`,
`g + 15`, `g + 24` at level `0`, `1`, `≥ 2`'s query group, `0` at grind 0. -/
def wireNonceBits (g : ℕ) (query : Bool) (lvl : ℕ) : ℕ :=
  if g = 0 then 0 else if query && lvl == 0 then min 34 (g + 13)
  else g + if query then (if lvl = 1 then 15 else 24) else 4

/-- Control: a grind-0 nonce takes no bits; a grind-1 one-shot nonce 5; grind-1 query nonces 14, 16, 25. -/
theorem wireNonceBits_ctl : wireNonceBits 0 false 0 = 0 ∧ wireNonceBits 0 true 2 = 0 ∧
    wireNonceBits 1 false 0 = 5 ∧ wireNonceBits 1 true 0 = 14 ∧ wireNonceBits 1 true 1 = 16 ∧
    wireNonceBits 1 true 2 = 25 := by decide

/-- The nonce bits of shape B's WHIR groups and batch group (the groups the slack package moves) at wire grinds: the
batch nonce (grind `gb`), then per level `i` its `ks[i]` fold-round nonces (`gf[i]`), its OOD nonce (`go[i]`) and
its query nonce (`gq[i]`). -/
def slackNonceBits (ks : List ℕ) (gb : ℕ) (gf go gq : List ℕ) : ℕ :=
  wireNonceBits gb false 0 +
    ((List.range 3).map fun i ↦ ks.getD i 0 * wireNonceBits (gf.getD i 0) false i +
      wireNonceBits (go.getD i 0) false i + wireNonceBits (gq.getD i 0) true i).sum

/-- **The DIET-Wire v2 front of this entry** (`ShortFrontBDef`): the 8-byte prefix carries the last 48 nonce bits,
then the data words and the main nonce stream (1,591 bits in 199 bytes and 1 zero pad bit, `wirePadBitsB`: refv's
`unpack_wire` and `expandFront` both reject a nonzero pad bit). -/
theorem shortFrontB_eq : CompactB.shortFrontBytes = CompactB.wirePrefixBytesB + 8 * CompactB.wireDataWordsB +
    (CompactB.wireMainNonceBitsB + 7) / 8 ∧ CompactB.wireNonceBitsB = CompactB.wireMainNonceBitsB + 48 ∧
    CompactB.wireMainNonceBitsB % 8 + CompactB.wirePadBitsB = 8 := by
  decide

/-- **The data words are the base's (1,812) plus the three second OOD answers** (2 words each), i.e. the `+48 B` of
the logical `|π|` over the single-sample 46-column size of 93,720 (98,280 with 35 level-0 openings on a height-23 tree;
C32's 30 on a height-24 tree carry `4,560` fewer raw bytes), plus (C34) the two words of the level-0 fold's high
coefficient (logical words 1,391 and 1,392), which the transposed stack no longer makes zero. -/
theorem frontWords_P17B : CompactB.wireDataWordsB = 1812 + 2 * 3 + 2 ∧
    8 * (CompactB.wireDataWordsB - 1812 - 2) = piLenOfB P17B - 93720 := by decide +kernel

/-- **The main nonce stream from the grinds**: the base's 1,644 bits (base grinds: batch `19`, fold `10, 10, 11`, OOD
`20, 19, 21`, query `21, 22, 20`; fold rounds `6, 4, 5`, `P17B`'s) plus the moved groups' difference at the slack wire
grinds (`tBits` of the thresholds, OOD `0`): `−53`. -/
theorem nonceBits_P17B : CompactB.wireMainNonceBitsB +
      slackNonceBits (P17B.levels.map (·.fold)) 19 [10, 10, 11] [20, 19, 21] [21, 22, 20] =
    1644 + slackNonceBits (P17B.levels.map (·.fold)) (Params17BS.tBits Params17BS.batchT)
      (Params17BS.foldT.map Params17BS.tBits) [0, 0, 0] (Params17BS.queryT.map Params17BS.tBits) ∧
    P17B.levels.map (·.fold) = [6, 4, 5] := by
  decide +kernel

end Lvm6
