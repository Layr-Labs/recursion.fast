/-
The position and tail-mask argument for ExactSlabs in the R16 NTT code.
One word is one field element. This only models indexing and the effect of
a lane-local transformation. The field operations and the butterfly order
are inherited from the published implementation.
-/
import Std

namespace SlabLayout

/-- Number of valid lanes of vector j, with W words per slab. -/
def valid (W j : Nat) : Nat := if j < W / 8 then 8 else W % 8

/-- The loop and mask select precisely the positions of one slab. -/
theorem selected (W j k : Nat) :
    (j < (W + 7) / 8 ∧ k < valid W j) ↔ k < 8 ∧ 8 * j + k < W := by
  unfold valid
  split <;> omega

/-- Every valid position is read once from the same numbered vector and lane. -/
theorem unique_read (W i : Nat) (hi : i < W) :
    (i / 8 < (W + 7) / 8 ∧ i % 8 < valid W (i / 8)) ∧
    ∀ j k, j < (W + 7) / 8 → k < valid W j →
        8 * j + k = i → j = i / 8 ∧ k = i % 8 := by
  constructor
  · rw [selected]
    omega
  · intro j k hj hk h
    have := (selected W j k).mp ⟨hj, hk⟩
    omega

/-- A selected store stays entirely inside the block of N slabs. -/
theorem within (W N r j k : Nat) (hr : r < N)
    (hj : j < (W + 7) / 8) (hk : k < valid W j) :
    r * W + (8 * j + k) < N * W := by
  have h := (selected W j k).mp ⟨hj, hk⟩
  have hbound := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at hbound
  omega

/-- Different slabs have disjoint stores even in an in-place transform. -/
theorem distinct (W a b i j : Nat) (hab : a < b) (hi : i < W) :
    a * W + i < b * W + j := by
  have h := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at h
  omega

/-- Zero padding cannot affect a stored position of a lane-local transform. -/
theorem padding {α β : Type} (W N j k : Nat)
    (hj : j < (W + 7) / 8) (hk : k < valid W j)
    (read : Fin N → Nat → α) (pad : α) (transform : (Fin N → α) → β) :
    transform (fun r => if 8 * j + k < W then read r (8 * j + k) else pad)
      = transform (fun r => read r (8 * j + k)) := by
  have h := ((selected W j k).mp ⟨hj, hk⟩).2
  simp [h]

#print axioms selected
#print axioms unique_read
#print axioms within
#print axioms distinct
#print axioms padding

end SlabLayout
