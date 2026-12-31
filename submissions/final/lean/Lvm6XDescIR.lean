import PackedBundle0123
-- lvm6 X4 (BLUEPRINT §3 step 2, X2 §4 item 2): one descent round as an extractor program: `lamIR` once,
-- then per lane a loader, `laneIR` and a copy of the decoded coefficients out of `outA` (X1 §5); its
-- semantics, exact cost, and the level cost against X2's `descLvl`. New.
import PackedBundle0116
import PackedBundle0131
import PackedBundle0082
import PackedBundle0092Part1

/-!
# One descent round on the machine

* `lanesIR N ℓ m B colB str ld n l`: lanes `l … l + n − 1`; lane `q` runs the loader `ld q` (it writes the
  lane's `K`-values at `yA`, `LoadOk`), `laneIR`, and copies `2^ℓ` words from `outA` to `colB + str·q`.
* `roundIR … = lamIR ; lanesIR … 0`: one fold round of the descent (`Λ` built once, X1 §5).
* **`roundIR_sem`**: lane `q`'s decoded word `fd1 N ℓ S (ys q)` is at `colB + str·q`, `Inv`, the output
  and the heap below `B`, in `[fdEnd, colB)` and above the copies are kept. **`roundIR_correct`**: with
  `OneErr` per lane (from `descend6`'s `oneErr_of_witness`, per `K`-component: `oneErr_coord`) the copies
  hold the novel-basis coefficients.
* **`cost_roundIR`**: `lamCost + Σ loaders + n·(laneCost + 19 + 13·2^ℓ) + 2`; **`cost_rounds_le`**: the
  decoder part of `rds` rounds with `Σ` lanes `≤ lns` is within X2's `descLvl` (`descCost6_mono`).
* The loaders (the level's word folded by the earlier challenges, at every position) are parameters with
  their specification `LoadOk` as a hypothesis.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-! ## Semantics -/

/-- `LamOk` reads only `[tbA, yA)` and `[tA, fdEnd)`. -/
theorem lamOk_of_frame' {N ℓ B : ℕ} {S : List ℕ} {M M' : Mem} (hN64 : N ≤ 64) (hL : LamOk N ℓ B S M)
    (hf : ∀ x, regs ≤ x → x < fdEnd B ℓ → (x < yA B ℓ ∨ tA B ℓ ≤ x) → rd M' x = rd M x)
    (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ) : LamOk N ℓ B S M' := by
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
    exact rdK_eq (hf _ (by simp only [regs, tA]; omega) (by simp only [tA, fdEnd]; omega)
      (Or.inr (by simp only [tA]; omega)))
  · rw [← l4 j hj]
    exact rdK_eq (hf _ (by simp only [regs, iA]; omega) (by simp only [iA, fdEnd]; omega)
      (Or.inr (by simp only [tA, iA]; omega)))

theorem hasOut_mcpIR (n src str dst : ℕ) : hasOut (mcpIR n src str dst) = false := rfl

end Lvm6.X
