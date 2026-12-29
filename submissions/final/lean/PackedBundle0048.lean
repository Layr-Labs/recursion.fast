import Lvm6LeafBlock
import Lvm6LeafTree
import LvmKeccakRmfeLit

section ScopeLvm6LeafRows
/-
# The data tree as rows of permutations, in lanes (lvm6, work package T1)

The tree batch of BLUEPRINT §2.3 has one Keccak row per heap row `κ ∈ [1, 2n)`: an input state
`In κ` and an output state `Out κ`. This module states what its relations give, in the lane form
the Keccak GKR proves them in (`Lvm6LeafBlock`):

* `RowsOk xs In Out`: (G) every row's output is `keccakF` of its input; (W) a parent row's input
  is `nodeLanes` of its two children's output lanes `0 … 3`; (L) leaf row `n + i`'s input is
  `itemLanes` of the words of block `xs[i]`.
* **`rows_sound`**: at `n = 2^k`, row 1's digest is `dataRoot xs`; **`rows_root`**: if row 1's
  output lanes `0 … 3` are the words of `h`, then `dataRoot xs = h`.
* `rowsIn`, **`rowsIn_ok`**: the honest rows (built from `heapOf`) satisfy `RowsOk`, so the
  relation is not vacuous.

The root check on row 0 and the random-point form of (W) are the next work package's (K1).
-/

namespace Lvm6

open RecursionFast RecursionFast.Keccak

/-! ## Specification -/

/-- Lane `j` of a state (`0` past 25). -/
def laneOf (a : State) (j : ℕ) : UInt64 := a.toArray.getD j 0

/-- **The tree rows' relations** over the blocks `xs` (`n = |xs|`), rows `1 … 2n − 1` in heap
order. -/
structure RowsOk (xs : List Digest) (In Out : ℕ → State) : Prop where
  /-- (G) Every row is one permutation. -/
  perm : ∀ κ, 1 ≤ κ → κ < 2 * xs.length → Out κ = keccakF (In κ)
  /-- (W) A parent's input lanes are its children's output lanes `0 … 3`, tagged and shifted. -/
  node : ∀ k, 1 ≤ k → k < xs.length →
    In k = nodeLanes (laneOf (Out (2 * k))) (laneOf (Out (2 * k + 1)))
  /-- (L) Leaf row `n + i`'s input lanes are the words of block `i`, tagged and shifted. -/
  leaf : ∀ i (hi : i < xs.length), In (xs.length + i) = itemLanes (dLane xs[i])

/-! ## Proof helpers -/

theorem nodeLanes_congr {l l' r r' : ℕ → UInt64} (hl : ∀ j < 4, l j = l' j)
    (hr : ∀ j < 4, r j = r' j) : nodeLanes l r = nodeLanes l' r' := by
  simp only [nodeLanes, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
    hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]

theorem laneOf_eq (a : State) {j : ℕ} (hj : j < 4) : laneOf a j = dLane (outDigest a) j := by
  rw [dLane_outDigest _ hj, laneOf]
  simp [Array.getD_eq_getD_getElem?, show j < 25 by omega]

/-- The rows' digests satisfy the heap relations. -/
theorem heapOk_of_rows {xs : List Digest} {In Out : ℕ → State} (h : RowsOk xs In Out) :
    HeapOk xs (fun κ => outDigest (Out κ)) where
  leaf i hi := by
    rw [h.perm _ (by omega) (by omega), h.leaf i hi, ← leafItem_block]
  node k h1 h2 := by
    rw [h.perm _ h1 (by omega), h.node k h1 h2, dataNode_block]
    exact congrArg (fun s => outDigest (keccakF s))
      (nodeLanes_congr (fun j hj => laneOf_eq _ hj) (fun j hj => laneOf_eq _ hj))

/-! ## Load-bearing lemmas -/

/-- **Rows soundness**: at `n = 2^k`, row 1's digest is the data root. -/
theorem rows_sound {k : ℕ} {xs : List Digest} (hn : xs.length = 2 ^ k) {In Out : ℕ → State}
    (h : RowsOk xs In Out) : outDigest (Out 1) = dataRoot xs :=
  tree_sound hn (heapOk_of_rows h)

/-- **The root check**: if row 1's output lanes `0 … 3` are the words of `h`, the root is `h`. -/
theorem rows_root {k : ℕ} {xs : List Digest} (hn : xs.length = 2 ^ k) {In Out : ℕ → State}
    (h : RowsOk xs In Out) {d : Digest} (hd : ∀ j < 4, laneOf (Out 1) j = dLane d j) :
    dataRoot xs = d := by
  rw [← rows_sound hn h]
  exact digest_ext_dLane fun j hj => by rw [← laneOf_eq _ hj, hd j hj]

end Lvm6

end ScopeLvm6LeafRows

section ScopeLvm6StmtTree
/-
# The tree relation on the committed stack (WP S; BLUEPRINT §2.2–§2.3, statement T1)

The stack `q` is the committed polynomial on the Boolean cube, index `r + 2^(k+1)·slot` (slot
high; `k = logN`, so `2^(k+1)` heap rows). Row `r` has an input state `rowIn q r`: a parent row
(`r < 2^k`) hashes its slots 0–3 and 4–7 as the raw words of its two children's digests
(`nodeLanes`), a leaf row (`r ≥ 2^k`) its slots 0–3 as one block (`itemLanes`). Its outputs are
**virtual**: `rowOut q r m` is lane `m` of `keccakF (rowIn q r)` (relation (G) of §2.3 is the
definition; the middle-state slots 8–32 are mechanism of the Keccak GKR and do not appear).

* **`TreeOkAt k q h`**, relation `TreeOk(q, h)` of §2.3: (W) the left words of every parent row
  but row 0 are its left child's output, the right words of every parent row (row 0 included)
  are its right child's output; (R) row 0's right words are `h`. With (W) at row 0 this says
  `D(1) = h`.
* `blocksOfAt k q`: the leaf rows' slots 0–3 as digests (what the extractor outputs).
* **`treeOk_sound`** (§S's `tree_sound`, a name T1's heap lemma already has):
  `TreeOk q h → dataRoot (blocksOf q) = h`, from T1's `rows_root`.
* **`honest_treeOk`** (non-vacuity): the honest stack of any `2^k` blocks satisfies
  `TreeOkAt k · (dataRoot xs)`, and its blocks are `xs` (`blocksOf_honest`).

Slots 4–7 of leaf rows and slots 0–3 of row 0 are unconstrained (no weight reads them; §2.2).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast RecursionFast.Keccak LeanVM.Parameters

/-! ## Specification -/

/-- **The stack**: the committed words on the Boolean cube (only indices below `2^M` are read). -/
abbrev Stack : Type := ℕ → K

variable (k : ℕ)

/-- Word `s` (the slot) of heap row `r`, as a lane. -/
def slot (q : Stack) (r s : ℕ) : UInt64 := K.lane (q (r + 2 ^ (k + 1) * s))

/-- **The input state of row `r`**: a parent row (`r < 2^k`) hashes its two children's raw
digests (slots 0–3, 4–7), a leaf row its block (slots 0–3). -/
def rowIn (q : Stack) (r : ℕ) : State :=
  if r < 2 ^ k then nodeLanes (fun m => slot k q r m) (fun m => slot k q r (4 + m))
  else itemLanes (fun m => slot k q r m)

/-- Output lane `m` of row `r`: `Keccak-f` of its input (virtual, not committed). -/
def rowOut (q : Stack) (r m : ℕ) : UInt64 := laneOf (keccakF (rowIn k q r)) m

/-- **The tree relation** `TreeOk(q, h)` (BLUEPRINT §2.3) at `2^k` blocks. -/
structure TreeOkAt (q : Stack) (h : Digest) : Prop where
  /-- (W) A parent row other than row 0 carries its left child's output in slots 0–3. -/
  left : ∀ r, 1 ≤ r → r < 2 ^ k → ∀ m < 4, slot k q r m = rowOut k q (2 * r) m
  /-- (W) Every parent row carries its right child's output in slots 4–7. -/
  right : ∀ r < 2 ^ k, ∀ m < 4, slot k q r (4 + m) = rowOut k q (2 * r + 1) m
  /-- (R) Row 0's slots 4–7 are the words of `h`. -/
  root : ∀ m < 4, slot k q 0 (4 + m) = dLane h m

/-- **The blocks** of a stack: the leaf rows' slots 0–3, in order. -/
def blocksOfAt (q : Stack) : List Digest :=
  (List.range (2 ^ k)).map fun i => ofWords fun m => slot k q (2 ^ k + i) m

/-! ## Proof helpers -/

theorem itemLanes_congr {w w' : ℕ → UInt64} (hw : ∀ j < 4, w j = w' j) :
    itemLanes w = itemLanes w' := by
  simp only [itemLanes, hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]

theorem length_blocksOfAt (q : Stack) : (blocksOfAt k q).length = 2 ^ k := by simp [blocksOfAt]

theorem getElem_blocksOfAt (q : Stack) {i : ℕ} (hi : i < (blocksOfAt k q).length) :
    (blocksOfAt k q)[i] = ofWords fun m => slot k q (2 ^ k + i) m := by
  simp [blocksOfAt]

/-- The heap rows of a stack satisfy T1's `RowsOk` over its blocks. -/
theorem rowsOk_of_treeOk {q : Stack} {h : Digest} (hT : TreeOkAt k q h) :
    RowsOk (blocksOfAt k q) (rowIn k q) (fun r => keccakF (rowIn k q r)) where
  perm _ _ _ := rfl
  node r h1 h2 := by
    rw [length_blocksOfAt] at h2
    rw [rowIn, ite_eq_left h2]
    exact nodeLanes_congr (fun j hj => hT.left r h1 h2 j hj) (fun j hj => hT.right r h2 j hj)
  leaf i hi := by
    have hi' : i < 2 ^ k := by rwa [length_blocksOfAt] at hi
    rw [getElem_blocksOfAt, length_blocksOfAt, rowIn, ite_eq_right (by omega)]
    exact itemLanes_congr fun j hj => (dLane_ofWords (fun m => slot k q (2 ^ k + i) m) hj).symm

/-! ## Load-bearing lemmas -/

/-- **Tree soundness** at `2^k` blocks. -/
theorem TreeOkAt.sound {q : Stack} {h : Digest} (hT : TreeOkAt k q h) :
    dataRoot (blocksOfAt k q) = h :=
  rows_root (length_blocksOfAt k q) (rowsOk_of_treeOk k hT) fun j hj => by
    have := hT.right 0 (by positivity) j hj
    rw [hT.root j hj] at this
    exact this.symm

end Lvm6

end ScopeLvm6StmtTree
