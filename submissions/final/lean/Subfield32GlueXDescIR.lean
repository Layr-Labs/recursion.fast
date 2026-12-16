import Lvm6XDescIR
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

theorem lamOk_of_frame' {N ℓ B : ℕ} {S : List ℕ} {M M' : Mem} (hN64 : N ≤ 64) (hL : Lvm6.Subfield32.FD.LamOk N ℓ B S M)
    (hf : ∀ x, regs ≤ x → x < fdEnd B ℓ → (x < yA B ℓ ∨ Lvm6.FD.tA B ℓ ≤ x) → rd M' x = rd M x)
    (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ) : Lvm6.Subfield32.FD.LamOk N ℓ B S M' := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  simp only [regs] at hB
  have hNN : N * N ≤ 4096 := by have := Nat.mul_le_mul hN64 hN64; simpa using this
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  refine ⟨fun v hv i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have : N * v + i < 4096 := by
      have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
    rw [← l1 v hv i hi]
    exact rdK_eq (hf _ (by simp only [regs, tbA]; omega) (by simp only [tbA, fdEnd]; omega)
      (Or.inl (by simp only [tbA, yA]; omega)))
  · rw [← l2 i hi]
    exact hf _ (by simp only [regs, sA]; omega) (by simp only [sA, fdEnd]; omega)
      (Or.inl (by simp only [sA, yA]; omega))
  · rw [← l3 i hi]
    exact rdK_eq (hf _ (by simp only [regs, Lvm6.FD.tA]; omega) (by simp only [Lvm6.FD.tA, fdEnd]; omega)
      (Or.inr (by simp only [Lvm6.FD.tA]; omega)))
  · rw [← l4 j hj]
    exact rdK_eq (hf _ (by simp only [regs, iA]; omega) (by simp only [iA, fdEnd]; omega)
      (Or.inr (by simp only [Lvm6.FD.tA, iA]; omega)))

end Lvm6.Subfield32.X
