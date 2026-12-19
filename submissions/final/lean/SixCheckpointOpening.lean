import SixCheckpointHead

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Finset

/-- Collect the two pairs of logical segments that read the same physical checkpoint. -/
theorem sum_padded {F : Type} [CommSemiring F] (w v : ℕ → F) :
    ∑ m ∈ range 8, w m * v (segIndexB m) =
      (∑ m ∈ range 4, w m * v m) + (w 4 + w 6) * v 4 + (w 5 + w 7) * v 5 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [segIndexB]
  ring

/-- The expected lane at a physical segment. The last segment reads the output of the permutation. -/
def checkpoint {F : Type} [Field F] [Algebra K F] (h : ℕ)
    (col : ℕ → K) (Y : ℕ → ℕ → K) (inst : List F) (s l : ℕ) : F :=
  if s = 5 then stepMleK h inst (Y l)
  else stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (s + 1) + l)))

def laneMix {F : Type} [Field F] [Algebra K F] (rx ry : List F) (lane : ℕ → F) : F :=
  ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * lane l

/-- Only the five middle states and the output appear in this opening. -/
def midSum {F : Type} [Field F] [Algebra K F] (h : ℕ)
    (col : ℕ → K) (Y : ℕ → ℕ → K) (inst segment rx ry : List F) : F :=
  let v := fun s ↦ laneMix rx ry (checkpoint h col Y inst s)
  let w := eqAtF segment
  (∑ m ∈ range 4, w m * v m) + (w 4 + w 6) * v 4 + (w 5 + w 7) * v 5

theorem openTrue_iff_midSum {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)
    (I : ℕ → ℕ → KeccakState) (col : ℕ → K) (Y : ℕ → ℕ → K)
    (inst segment rx ry output : List F) (committed : F)
    (hI : ∀ s < 5, ∀ x < 2 ^ h, ∀ l < 25,
      laneWord (I (s + 1) x) l = col (x + 2 ^ h * (25 * (s + 1) + l)))
    (hY : ∀ l < 25, output.getD l 0 = stepMleK h inst (Y l)) :
    OpenTrueB h I inst segment rx ry output committed ↔
      committed = midSum h col Y inst segment rx ry := by
  have lane (m l : ℕ) (hl : l < 25) :
      expected h I inst output m l = checkpoint h col Y inst (segIndexB m) l := by
    unfold expected checkpoint
    split
    · exact hY l hl
    · have hlt : segIndexB m < 5 := by have := segIndexB_lt m; omega
      exact Finset.sum_congr rfl fun x hx ↦ by beta_reduce; rw [hI _ hlt x (Finset.mem_range.mp hx) l hl]
  have lanes (m : ℕ) :
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l =
        laneMix rx ry (checkpoint h col Y inst (segIndexB m)) :=
    Finset.sum_congr rfl fun l hl ↦ congrArg (_ * ·) (lane m l (Finset.mem_range.mp hl))
  unfold OpenTrueB midSum
  simp_rw [lanes]
  rw [sum_padded (eqAtF segment) (fun s ↦ laneMix rx ry (checkpoint h col Y inst s))]

/-- Instantiate both data obligations with the physical middle columns and the caller's output vector. -/
theorem openTrue_physical {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)
    (col : ℕ → K) (Y : ℕ → ℕ → K) (inst segment rx ry : List F) (committed : F) :
    OpenTrueB h (LeanVM.Protocol.KeccakGkr.inState h col) inst segment rx ry
      ((List.range 25).map (fun l ↦ stepMleK h inst (Y l))) committed ↔
      committed = midSum h col Y inst segment rx ry := by
  apply openTrue_iff_midSum
  · intro s _ x _ l hl
    exact LeanVM.Protocol.KeccakGkr.laneWord_inState h col (s + 1) x hl
  · intro l hl
    rw [List.getD_eq_getElem _ _ (by simp [hl])]
    simp

end Lvm6.KBB.Six
