import MultiproofPlan
import LvmBitsTab

set_option autoImplicit false

namespace Multiproof.Plan

open Lvm Lvm.Loop Lvm.Bits Lvm.BitsTab Lvm6.Q

/-- The projected fourth word of each Merkle predecessor has a dedicated
committed cell. A range based on the opening's entry index keeps the
three rectangles disjoint. -/
def projectionBase (lay : Layout6) (o : Open6Q) : Nat :=
  lay.sb + 2^19 + 2^12 + o.i0

def projectionCell (lay : Layout6) (o : Open6Q) (row layer : Nat) : Nat :=
  projectionBase lay o + layer * o.t + row

def pathParentLane (P : List PE6) (lay : Layout6) (o : Open6Q) (row level lane : Nat) : Nat :=
  if lane = 3 then projectionCell lay o row level
  else entryAnswer (lay.sb + eLane6 P o.i0) o row level + lane

def projectionInput (P : List PE6) (lay : Layout6) (o : Open6Q) (x : Nat) : Nat :=
  entryAnswer (lay.sb + eLane6 P o.i0) o (x % o.t) (x / o.t) + 3

/-- Bits `trimBits`–63 of the previous answer remain at their original lane offsets (the tag-0 label's fourth word,
`TruncatedMerkle.wordLabel`). -/
def projectedWord (v : FK) : FK :=
  ⟨(BOut.fld Multiproof.TruncatedMerkle.trimBits (64 - Multiproof.TruncatedMerkle.trimBits)
    Multiproof.TruncatedMerkle.trimBits).word v.val⟩

def projectionSpec (P : List PE6) (lay : Layout6) (o : Open6Q) : BSpec :=
  ⟨Nat.log2 (o.t * o.path) + 1, o.t * o.path, [.fld Multiproof.TruncatedMerkle.trimBits (64 - Multiproof.TruncatedMerkle.trimBits)
    Multiproof.TruncatedMerkle.trimBits], true,
    projectionInput P lay o, fun _ x => projectionBase lay o + x,
    fun _ => (false, 0), 0, by intros; omega⟩

def ProjectedLinks (P : List PE6) (lay : Layout6) (os : List Open6Q) (M : Mem) : Prop :=
  ∀ o ∈ os, ∀ row < o.t, ∀ level < o.path,
    M.k (projectionCell lay o row level) =
      projectedWord (M.k (entryAnswer (lay.sb + eLane6 P o.i0) o row level + 3))

theorem projectionInput_index (P : List PE6) (lay : Layout6) (o : Open6Q) {row level : Nat} (hr : row < o.t) :
    projectionInput P lay o (level*o.t + row) =
      entryAnswer (lay.sb + eLane6 P o.i0) o row level + 3 := by
  have h : 0 < o.t := by omega
  simp [projectionInput, Nat.mul_comm level o.t, Nat.mul_add_div h, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

theorem projectedLinks_of_bits {P : List PE6} {lay : Layout6} {os : List Open6Q} {M : Mem}
    (h : ∀ o ∈ os, ∀ x < o.t * o.path,
      M.k ((projectionSpec P lay o).oc 0 x) =
        projectedWord (M.k ((projectionSpec P lay o).wc x))) :
    ProjectedLinks P lay os M := by
  intro o ho row hr level hl
  have bound : level*o.t+row < o.t*o.path := by
    have e := Nat.mul_le_mul_right o.t (show level+1 ≤ o.path by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.path] at e
    omega
  have w := h o ho (level*o.t+row) bound
  change M.k (projectionBase lay o + (level*o.t+row)) =
    projectedWord (M.k (projectionInput P lay o (level*o.t+row))) at w
  simpa [projectionCell, Nat.add_assoc, projectionInput_index P lay o hr] using w

/-- Control: the projection keeps bits `trimBits..63` and clears the low `trimBits` (not the former trim's 28). -/
theorem ctl_projectedWord :
    projectedWord ⟨0xFFFFFFFFFFFFFFFF⟩ = ⟨0xFFFFFFFFFFFFFFF0⟩ ∧
      projectedWord ⟨0xFFFFFFFFFFFFFFFF⟩ ≠ ⟨0xFFFFFFFFF0000000⟩ := by decide

end Multiproof.Plan
