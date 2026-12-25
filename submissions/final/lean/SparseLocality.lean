import Lvm6VPhiInner4

namespace Lvm6.V.Locality
open Lvm

/-- Rebuild the sparse arrays in traversal order. The original arrays are
allocated while sorting, indexing and deduplicating the matrix. Their
contents are already correct, but neighboring accesses are far apart. -/
def fresh {α : Type} (a : Array α) : Array α :=
  Array.ofFn fun i : Fin a.size => a[i]

theorem fresh_eq {α : Type} (a : Array α) : fresh a = a := by
  ext i h k
  · simp [fresh]
  · simp [fresh]

/-- Reconstruct the common real and imaginary coefficients next to their
index arrays. Keeping references into the original sparse matrix loses
much of the locality obtained by copying the indices. -/
def weight (x : FE2) : FE2 :=
  if x.im = 0 then ⟨x.re,0⟩ else if x.re = 0 then ⟨0,x.im⟩ else x

theorem weight_eq (x : FE2) : weight x = x := by
  unfold weight
  split_ifs with h k
  · rw [← h]
  · rw [← k]
  · rfl

def low (p : LoPat2L) : LoPat2L :=
  ⟨fresh p.unitIdx, p.coeffGrps.map fun g => (weight g.1, fresh g.2)⟩

theorem low_eq (p : LoPat2L) : low p = p := by
  simp [low,fresh_eq,weight_eq]

def arrange (p : GK2L) : GK2L :=
  ⟨p.loPats.map low,p.grpMid.map fresh⟩

theorem arrange_eq (p : GK2L) : arrange p = p := by
  have h : low = id := funext low_eq
  have k : @fresh Nat = id := funext fresh_eq
  simp [arrange,h,k]

end Lvm6.V.Locality
