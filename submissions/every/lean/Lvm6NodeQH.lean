-- New for every H(0) (Δ5 C3): the node circuit's stream families over an H(0) child (beside `Lvm6NodeQ`): the
-- H(0) tree gadget `treeG6H` at `aTreeH`, the unchanged sponge caller at `aSpH`, the link over the H(0) trace's
-- `Bh` blocks at `aLinkH`, the typed phases at `aTyH`.
import Lvm6NodeLaneH
import Lvm6QKTreeH

/-!
# The node circuit's families over an H(0) child (`node6EH`)

`node6E` (`Lvm6NodeQ`) with the H(0) child's lanes and trace length:

* **Lanes.** `aTreeH = partLaneH commitPart` (`= aTree`, `aTreeH_eq`); `aSpH`, `aTyH` are `partLaneH` after the
  H(0) tree part (`treePartH`, 23 layers of `layerTapeH`); `aLinkH = layEnd (spItemsB 12) aSpH`.
* **`Bh := nBlk (hashedLen6 (planOfH P17H))`**, the H(0) trace's sponge blocks (`2,967`, `blocks_P17H`): the link
  continues the digest over rows `1 … Bh − 1` (`rowsBK2 Bh 3471 3936` = `SP.contRows6H`, `contRows6H_derived`).
  It is never written as a literal here.
* **`node6EH`**: `treeG6H 18 aTreeH`, `spG6Multi 12 aSpH` (the sponge caller is not H(0)-specific),
  `ksLinkG6 12 10 Bh 3471 3936 aLinkH`, `ty6 … aTyH`.

The leader's `node6E`, `aSp`, `aLink`, `aTy` are not touched.
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK
open Lvm6.QD
open Lvm6.Ty (TInst6)
open Lvm6.KB (spItemsB)

/-! ## Lanes -/

/-- **The sponge caller's first lane** after the H(0) tree part. -/
def aSpH : ℕ := partLaneH (P17H.commitPart ++ P17H.treePartH)

/-- The sponge link's first lane (contiguous after the caller and the core). -/
def aLinkH : ℕ := layEnd (spItemsB 12) aSpH

/-- The typed phases' first lane after the H(0) tree part. -/
def aTyH : ℕ := partLaneH (P17H.commitPart ++ P17H.treePartH ++ P17H.spongePart)

/-! ## The H(0) trace's sponge blocks -/

/-- **The H(0) child trace's sponge blocks** (`nBlk` of the hashed length of the H(0) plan; `2,967`). -/
def Bh : ℕ := Lvm.KSponge.nBlk (Lvm6.Q.hashedLen6 (Lvm6.Q.planOfH P17H))

/-! ## The generator -/

/-- **The node circuit's stream families over an H(0) child**, in `prog6H`'s order: `node6E` with `treeG6H`, the
H(0) lanes and the link over `Bh` blocks. -/
def node6EH (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM NodeOutE :=
  treeG6H 18 aTreeH gate >>= fun t ↦ spG6Multi 12 aSpH gate >>= fun s ↦
    ksLinkG6 12 10 Bh 3471 3936 aLinkH gate >>= fun l ↦
      ty6 Ti pubC ain yIn own ownY aTyH gate >>= fun y ↦ pure ⟨t, s, l, y⟩

end Lvm6.Node
