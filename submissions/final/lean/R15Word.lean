-- H19 expansion and transition. Port of #140 Lvm6XDescExp, L0 and Tr0.
-- lvm6 X9 (X8a §3 item 3): level 0's expansion `expIR` writes W1's level-0 word position-major (`HoldsW`, the
-- `foldIR` input), lane `s` = `laneVal true (replicate 100 0 ++ row) s` (IDX's `getD_pad_shift`). New.
import R15Expand
import R15Lanes

/-!
# Level 0's word on the machine

* **`expIR_holds`**: if the heap holds X2's level-0 rows (28 `K` words per position, word `t` of row `p` at
  `base + 28 p + t`), then after `expIR h base buf` the buffer holds, position-major over `7` lane variables, the word
  `u, p ↦ laneVal true (replicate 100 0 ++ row p) ⟨u⟩` (`HoldsW … buf h 7`).
* **`expIR_holds_wordE`**: the same for W1's `wordE true 0 7 h cs` when commitment `0` has height `h` and its row `p`
  is V1's padded row `replicate 100 0 ++ row p`.
-/

set_option autoImplicit false

namespace Lvm6.X.Wide

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

theorem getD_replicate_lt {α : Type} (r : List α) (z : α) {k : ℕ} (hk : k < 100) :
    (List.replicate 100 z ++ r).getD k z = z := by
  interval_cases k <;> rfl

/-- **Level 0's expansion is W1's word, position-major.** -/
theorem expIR_holds (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 28 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 256 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 256 * 2 ^ h ≤ s.M.size) (hdis : base + 28 * 2 ^ h ≤ buf ∨ buf + 256 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hw : ∀ p < 2 ^ h, (row p).length = 28)
    (hrow : ∀ p < 2 ^ h, ∀ t < 28, rdK s.M (base + 28 * p + t) = (row p).getD t 0) :
    HoldsW (semXIR I (expIR h base buf) s).M buf h 7
      (fun u p ↦ Lvm6.Whir.H19.laneVal true (List.replicate 100 0 ++ row p) (bitsToNat u)) := by
  obtain ⟨-, -, hv, -⟩ := expIR_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  dsimp only
  have hu : bitsToNat u < 128 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  have ea : buf + 2 * ((p : ℕ) * 2 ^ 7 + bitsToNat u) = buf + 2 * (128 * p + bitsToNat u) := by ring
  rw [rdE2, ea, Lvm6.Whir.H19.laneVal, if_pos rfl, QuadraticAlgebra.algebraMap_eq]
  by_cases hk : bitsToNat u < 28
  · rw [getD_pad_shift _ _ hk, ← hrow p p.2 (27 - bitsToNat u) (by omega)]
    rw [if_pos hk, show base + 28 * (p : ℕ) + 27 - bitsToNat u = base + 28 * p + (27 - bitsToNat u) by omega]
      at e0
    simp only [rdK, e0, e1]
    rfl
  · rw [getD_replicate_lt _ _ (by omega)]
    rw [if_neg hk] at e0
    simp only [rdK, e0, e1]
    rfl

/-- **W1's level-0 word** (`wordE true 0 7 h cs`), position-major after `expIR`, when commitment `0` has height `h`
and row `p` is V1's padded row of X2's 28 words. -/
theorem expIR_holds_wordE (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 28 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 256 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 256 * 2 ^ h ≤ s.M.size) (hdis : base + 28 * 2 ^ h ≤ buf ∨ buf + 256 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hw : ∀ p < 2 ^ h, (row p).length = 28)
    (hrow : ∀ p < 2 ^ h, ∀ t < 28, rdK s.M (base + 28 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 100 0 ++ row p) :
    HoldsW (semXIR I (expIR h base buf) s).M buf h 7 (Lvm6.Whir.H19.wordE true 0 7 h cs) := by
  have H := expIR_holds I s hM hb hb2 hbuf hbuf2 hsz hdis row hw hrow
  intro p u
  rw [H p u, Lvm6.Whir.H19.wordE, hc]
  dsimp only
  rw [hc1, Nat.mod_eq_of_lt p.2, hcr p p.2, Lvm6.Whir.H19.laneRow_eq _
    (by simp [hw p p.2]) (bitsToNat_lt u)]


#print axioms expIR_holds
#print axioms expIR_holds_wordE
end Lvm6.X.Wide
