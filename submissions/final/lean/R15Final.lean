-- H19 physical stack finalization. Adapted from #140 Lvm6XDescDec.
import R15Transition
import R15Out
import Lvm6XGlue
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Polynomial Finset Lvm.Nb Lvm.X LeanVM.Parameters LeanVM.Protocol.Whir
def strideH : ℕ := 131072
def finIR (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIR src k) (mcpIR strideH (src k) 1 (colB6 + k * strideH))

theorem finIR_part (src : ℕ → ℕ) : ∀ k, k ≤ 28 → PartOk (finIR src k) (k * (17 + 13 * strideH) + 1)
  | 0, _ => ⟨by simp [finIR, WF], by simp [finIR, NoLoopT], fun _ ↦ by simp [finIR, outs],
      fun _ ↦ by simp [finIR, cost, blkSteps]⟩
  | k + 1, hk => by
    have ih := finIR_part src k (by omega)
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIR, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIR, cost, cost_mcpIR _ _ _ _ t (show strideH < 2 ^ 64 by simp only [strideH]; norm_num)]
      nlinarith

/-- **`fin` within `finCap`.** -/
theorem finIR_part28 (src : ℕ → ℕ) : PartOk (finIR src 28) finCap := by
  obtain ⟨a, b, c, d⟩ := finIR_part src 28 le_rfl
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [strideH, finCap]; norm_num)⟩

/-- **The slot copies on the machine**: the sources lie outside the stack and stay below `2^64`. -/
theorem finIR_sem (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 28, regs ≤ src m ∧ src m + strideH < 2 ^ 64 ∧
      (src m + strideH ≤ colB6 ∨ colB6 + 28 * strideH ≤ src m)) :
    ∀ k ≤ 28, ∀ s : St, Inv s.M → colB6 + 28 * strideH ≤ s.M.size →
      (∀ m < k, ∀ r < strideH, rd (semXIR I (finIR src k) s).M (colB6 + m * strideH + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 ∨ colB6 + k * strideH ≤ x) → rd (semXIR I (finIR src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIR src k) s).M ∧ (semXIR I (finIR src k) s).o = s.o
  | 0, _, s, hM, _ => by
    have e : semXIR I (finIR src 0) s = s := by simp [finIR, semXIR, runPrims]
    rw [e]
    exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz => by
    obtain ⟨a1, a2, a3, a4⟩ := finIR_sem I src hsrc k (by omega) s hM hsz
    obtain ⟨r1, r2, r3⟩ := hsrc k (by omega)
    have z1 := size_sem I (finIR src k) s
    have eS : strideH = 131072 := rfl
    have eC : colB6 = 67108864 := rfl
    have hk1 : k * strideH + strideH ≤ 28 * strideH := by
      have := Nat.mul_le_mul_right strideH hk; rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [finIR, semXIR_seq]
    generalize semXIR I (finIR src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := strideH) (src := src k) (str := 1)
      (dst := colB6 + k * strideH) (by rw [eS]; norm_num) (by omega) (by norm_num) (by simp only [regs]; omega)
      (by omega) (by omega) (fun i hi ↦ by omega) (fun i _ ↦ by omega)
    have c4 := sem_o I (mcpIR strideH (src k) 1 (colB6 + k * strideH)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm r hr ↦ ?_, fun x hx hx' ↦ ?_, c3, c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · have hmk : (m + 1) * strideH ≤ k * strideH := Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hmk
        rw [c2 _ (by simp only [regs]; omega) (Or.inl (by omega)), a1 m hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by omega) (by omega)]
    · rw [c2 x hx (by rw [Nat.add_mul, Nat.one_mul] at hx'; omega),
        a2 x hx (by rw [Nat.add_mul, Nat.one_mul] at hx'; omega)]

/-- **`fin` puts the stack `q` at `colB6`** when slot `m`'s source holds `q`'s slot `m`. -/
theorem finIR_heapHolds (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 28, regs ≤ src m ∧ src m + strideH < 2 ^ 64 ∧
      (src m + strideH ≤ colB6 ∨ colB6 + 28 * strideH ≤ src m))
    (s : St) (hM : Inv s.M) (hsz : colB6 + 28 * strideH ≤ s.M.size) (q : Stack)
    (hq : ∀ m < 28, ∀ r < strideH, rd s.M (src m + r) = stW q (m * strideH + r)) :
    HeapHoldsH (semXIR I (finIR src 28) s).M q := by
  obtain ⟨a1, -, -, -⟩ := finIR_sem I src hsrc 28 le_rfl s hM hsz
  intro w hw
  have hs : 0 < strideH := by simp only [strideH]; norm_num
  have hm : w / strideH < 28 := (Nat.div_lt_iff_lt_mul hs).2 hw
  have hw' : w = w / strideH * strideH + w % strideH := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w strideH).symm
  rw [hw', ← Nat.add_assoc, a1 _ hm _ (Nat.mod_lt _ hs), hq _ hm _ (Nat.mod_lt _ hs)]


#print axioms finIR_part28
#print axioms finIR_sem
#print axioms finIR_heapHolds
end Lvm6.X.Wide
