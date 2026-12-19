-- New for M-f4 (fold F4): the number of Keccak blocks of the child's trace, written once.

/-!
# The child's trace blocks `B` (F4)

`nodeB` is the one place the node circuit's modules (the sponge link rows `rowsBK2 B K₁ K₂`, the digest row `B − 1`,
`place17.B`, `contRowsP`) take the child's block count from. It is tied to the schedule by
`Lvm6.KS.nodeB_eq : nodeB = Lvm.KSponge.nBlk (hashedLen6 P6)` (`Lvm6NodeCells`, from stage 2's
`Lvm6.Plan2.blocks_P2`), so a schedule change that moves the count breaks the build there until this literal
follows (today 2,930; H(0)'s `stageH_trace`: 2,884). The module imports nothing, so the dump and every `decide`
see the numeral at no cost.
-/

namespace Lvm6

/-- **The child's trace blocks** (stage 2's `nBlk (hashedLen6 P6)`; see `Lvm6.KS.nodeB_eq`). -/
def nodeB : Nat := 2884

end Lvm6
