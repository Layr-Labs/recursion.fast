-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): level 0's transition: the 32-u64 -> 64-u32-lane `Subfield32`
-- expansion (`Lvm6XBExp`), then X9's fold chain with six folds (`trIR h 0 6`) and its tables;
-- with the glue of level 1's columns (`tr0MB`).
import Lvm6XBExp
import Lvm6XGlue
import Lvm6XDescProg

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X

/-- **Level 0's transition at shape B**: the expansion into buffer `0`, then `trIR` with `m = 0`, `j = 6`. -/
def tr0IRB (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRB h base (bf 0)) (trIR h 0 6 bf ch tb tS)

theorem sizeIR_tr0IRB_le (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : sizeIR (tr0IRB h base bf ch tb tS) ≤ trSz := by
  simp only [tr0IRB, sizeIR, sizeIR_expIRB h base (bf 0), trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  have : (2 : ℕ) ^ 13 = 8192 := by norm_num
  omega

/-- **Level 0's transition at shape B, with the glue**. -/
def tr0MB (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRB h base bf ch tb tS)

/-- **Level 0's transition at height `22` within `2^39`**. -/
theorem tr0MB_part22 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 22 base bf ch tb tS) (2 ^ 39) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 22 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 22 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `26` within `2^43`** (`A3b` level 0). -/
theorem tr0MB_part26 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 26 base bf ch tb tS) (2 ^ 43) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 26 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 26 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `23` within `2^40`**. -/
theorem tr0MB_part23 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 23 base bf ch tb tS) (2 ^ 40) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 23 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 23 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `24` within `2^41`**. -/
theorem tr0MB_part24 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 24 base bf ch tb tS) (2 ^ 41) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 24 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 24 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

theorem sizeIR_tr0MB_le (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hℓ' : ℓ' ≤ 6) :
    sizeIR (tr0MB κ' ℓ' colB' str' hA colB str h base bf ch tb tS) ≤ trSz := by
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  simp only [tr0MB, tr0IRB, sizeIR, sizeIR_glueIR, sizeIR_expIRB, trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  norm_num at hS ⊢
  omega

end Lvm6.XB
