-- New for H6 (L2, shape B): level 0's transition at shape B: the 18-word expansion (`Lvm6XBExp`), then X9's fold
-- chain with five folds (`trIR h 0 5`) and its tables; with the glue of level 1's columns (`tr0MB`). Twins of
-- `Lvm6XDescTr0`/`Lvm6XGlue.tr0M`/`Lvm6FXGParts.tr0M_part22` at fold 5.
import Lvm6XBExp
import Lvm6FXGParts

/-!
# Level 0's transition at shape B

* **`tr0IRB h base bf ch tb tS`** `= expIRB h base (bf 0) ; trIR h 0 5 bf ch tb tS`; `sizeIR_tr0IRB_le`;
  **`tr0IRB_sem`** (W1's `wordE true 0 5 h cs` from the 64-word padded rows `replicate 46 0 ++ row`).
* **`tr0MB`** `= glueIR κ' ℓ' 5 … ; tr0IRB …`; **`tr0MB_part22`** (`PartOk … trCap` at height `22`),
  `sizeIR_tr0MB_le`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X

/-- **Level 0's transition at shape B**: the expansion into buffer `0`, then `trIR` with `m = 0`, `j = 6`. -/
def tr0IRB (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRB h base (bf 0)) (trIR h 0 6 bf ch tb tS)

theorem noLoopT_expIRB (h base buf : ℕ) : NoLoopT (expIRB h base buf) :=
  ⟨noLoopT_zeroIR .., noLoopT_sIR _, by simp [expOutB, expInB, NoLoopT, noLoopT_sIR]⟩

theorem outs_expIRB (h base buf t : ℕ) : outs (expIRB h base buf) t = 0 := by
  simp [expIRB, expOutB, expInB, outs, outs_sIR, outs_zeroIR]

theorem sizeIR_expIRB (h base buf : ℕ) : sizeIR (expIRB h base buf) = 86 := rfl

theorem sizeIR_tr0IRB_le (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : sizeIR (tr0IRB h base bf ch tb tS) ≤ trSz := by
  simp only [tr0IRB, sizeIR, sizeIR_expIRB h base (bf 0), trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  have : (2 : ℕ) ^ 13 = 8192 := by norm_num
  omega

/-- **Level 0's transition at shape B, with the glue**. -/
def tr0MB (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRB h base bf ch tb tS)

/-- **Level 0's transition at height `21` within `2^39`**: the glue, the expansion, six folds and the tables. -/
theorem tr0MB_part21 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 21 base bf ch tb tS) (2 ^ 39) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 21 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 21 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `22` within `trCap`**: the glue, the expansion, six folds and the tables. -/
theorem tr0MB_part22 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 22 base bf ch tb tS) trCap := by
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
    simp only [tr0MB, tr0IRB, trIR, cost, trCap]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `23` (rate 1/64, fold 6) within `2^39`**: the glue, the expansion, six folds
(`≤ 6 · (43 + 152 · 2^29)`) and the tables. -/
theorem tr0MB_part23 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 23 base bf ch tb tS) (2 ^ 39) := by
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

/-- **Level 0's transition at height `24` (rate 1/64, B1) within `2^40`**. -/
theorem tr0MB_part24 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 24 base bf ch tb tS) (2 ^ 40) := by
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

/-- **Level 0's transition on the machine**: from the committed rows (word `t` of row `p` at `base + 50p + t`, W1's
`wordE true 0 6 h cs` when commitment `0` has height `h` and padded rows), the chain's words from buffer `0`, the
tables, `Inv`, no output, the size, and the heap outside buffers `0..6` and the tables. -/
theorem tr0IRB_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {base : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (s : St) (hM : Inv s.M)
    (hb : regs ≤ base) (hb2 : base + 46 * 2 ^ h < 2 ^ 64)
    (hdis0 : base + 46 * 2 ^ h ≤ bf 0 ∨ bf 0 + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 46, rdK s.M (base + 46 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 18 0 ++ row p)
    (hB : ∀ k ≤ 6, regs ≤ bf k ∧ bf k + bsz h 0 6 k < 2 ^ 64 ∧ bf k + bsz h 0 6 k ≤ s.M.size)
    (hC : ∀ k < 6, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → bf k + bsz h 0 6 k ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ bf k)
    (hDC : ∀ k < 6, ∀ k' ≤ 6, ch k + 4 ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * 6 ≤ tS ∨ tS + 2 * 6 ≤ tb) (h64 : tb + 2 * 6 < 2 ^ 64)
    (h64' : tS + 2 * 6 < 2 ^ 64) (hs1 : tb + 2 * 6 ≤ s.M.size) (hs2 : tS + 2 * 6 ≤ s.M.size)
    (hDT : ∀ k ≤ 6, (tb + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tb) ∧ (tS + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tS))
    (hch : ∀ k < 6, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (tr0IRB h base bf ch tb tS) s
    ChainW s'.M h hh 0 6 bf l (Lvm6.Whir.wordE true 0 (0 + 6) h cs) ∧ TabW s'.M 6 0 tb tS bf 6 ∧ Inv s'.M ∧
      s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k ≤ 6, x < bf k ∨ bf k + bsz h 0 6 k ≤ x) →
        (x < tb ∨ tb + 2 * 6 ≤ x) → (x < tS ∨ tS + 2 * 6 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have e0 : bsz h 0 6 0 = 128 * 2 ^ h := by
    rw [bsz, show h + (0 + 6 - 0) = h + 6 by omega, pow_add]; ring
  obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
  rw [e0] at b0' b0s
  obtain ⟨x1, x2, x3, x4⟩ := expIRB_sem I s hM hb hb2 b0 b0' b0s hdis0
  have hW := expIR_holds_wordEB I s hM hb hb2 b0 b0' b0s hdis0 row hrow hc hc1 hcr
  have z1 := size_sem I (expIRB h base (bf 0)) s
  simp only [s', tr0IRB, semXIR_seq]
  generalize semXIR I (expIRB h base (bf 0)) s = s1 at x1 x2 x3 x4 hW z1
  have hch1 : ∀ k < 6, rdE2 s1.M (ch k) = (l.getD k (0, 0)).1 ∧
      rdE2 s1.M (ch k + 2) = (l.getD k (0, 0)).2 := by
    intro k hk
    obtain ⟨c0, -⟩ := hC k hk
    have hd0 := hDC k hk 0 (by omega)
    rw [e0] at hd0
    simp only [regs] at c0
    have fr : ∀ i < 4, rd s1.M (ch k + i) = rd s.M (ch k + i) := fun i hi ↦
      x4 _ (by simp only [regs]; omega) (by omega)
    obtain ⟨e1, e2⟩ := hch k hk
    refine ⟨(rdE2_of_frame (by simpa using fr 0 (by omega)) (fr 1 (by omega))).trans e1, ?_⟩
    exact (rdE2_of_frame (fr 2 (by omega)) (by rw [Nat.add_assoc]; exact fr 3 (by omega))).trans e2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := trIR_sem I hh (m := 0) (j := 6) (bf := bf) (ch := ch) l
    (Lvm6.Whir.wordE true 0 (0 + 6) h cs) s1 x1 (by omega)
    (fun k hk ↦ by obtain ⟨y1, y2, y3⟩ := hB k hk; exact ⟨y1, y2, by rw [z1]; exact y3⟩) hC hD
    (fun k hk k' _ hk' ↦ hDC k hk k' hk') htb htS hd h64 h64' (by rw [z1]; exact hs1) (by rw [z1]; exact hs2)
    hDT hW hch1
  refine ⟨a1, a2, a3, a4.trans x2, a5.trans z1, fun x hx hk h1 h2 ↦ ?_⟩
  rw [a6 x hx (fun k hk1 hk2 ↦ hk k hk2) h1 h2]
  have := hk 0 (by omega)
  rw [e0] at this
  exact x4 x hx this



end Lvm6.XB
