-- Actual four-level H19 group sizes, arithmetic and representation.
-- Adapted from #140 Lvm6XLv18 and Lvm6XInd18.
import R15History
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
def nc (_i r : ℕ) := 2 * 2 ^ r
def bDep : ℕ := 331350016
theorem layoutD {i : ℕ} (hi : i < 3) :
    htH i + 1 ≤ 64 ∧ regs ≤ scratch i ∧ fdEnd (scratch i) (htH i) < 2 ^ 64 ∧
      (htH i + 1) * (htH i + 1) ≤ 8 * 2 ^ htH i ∧ deg i + 3 ≤ 2 ^ htH i ∧ fdEnd (scratch i) (htH i) ≤ cols i ∧
      2 ^ htH i ≤ pitch i ∧ regs ≤ tb i ∧ regs ≤ ts i ∧ tb i + 2 * rndH i ≤ ts i ∧
      ts i + 2 * rndH i + 1 < scratch i ∧ cols i + pitch i * 256 ≤ 2 ^ 30 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–1 (from level `i + 1`'s columns): `κ_i = 5 + κ_{i+1}`, the start
columns' two rows hold `2^κ + ℓ` coefficients, the regions are disjoint and inside `2^30`. -/
theorem glueLay {i : ℕ} (hi : i < 2) :
    kap i = 5 + kap (i + 1) ∧ regs ≤ cols i ∧ regs ≤ cols (i + 1) ∧
      2 ^ (5 + kap (i + 1)) + rndH i ≤ pitch i ∧ 2 ^ kap (i + 1) ≤ pitch (i + 1) ∧
      cols i + 3 * pitch i < 2 ^ 64 ∧ cols (i + 1) + pitch (i + 1) * (2 * 2 ^ 5) < 2 ^ 64 ∧
      cols i + 2 * pitch i ≤ 2 ^ 30 ∧
      (cols i + 2 * pitch i ≤ cols (i + 1) ∨ cols (i + 1) + pitch (i + 1) * (2 * 2 ^ 5) ≤ cols i) := by
  interval_cases i <;> decide +kernel

theorem grpsOK {i : ℕ} (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 30 ≤ sz)
    (hT : TabW M₀ (rndH i) 0 (tb i) (ts i) (bf i) (rndH i))
    (hL : ∀ r < rndH i, (sbList M₀ (htH i + 1) (htH i) (deg i) (ts i) r
      (colsL M₀ (htH i + 1) (htH i) (deg i) (tb i) (ts i) C₀ r)).length = deg i + 3) :
    GrpsOK M₀ (htH i + 1) (htH i) (scratch i) (cols i) (pitch i) (deg i) (tb i) (ts i) C₀ (nc i) sz
      (gs i) 0 := by
  have hbf : ∀ k ≤ rndH i, bf i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rndH] at hk <;> interval_cases k <;> decide +kernel
  have hR : rndH i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < rndH i → (sbList M₀ (htH i + 1) (htH i) (deg i) (ts i) (r + j)
      (colsL M₀ (htH i + 1) (htH i) (deg i) (tb i) (ts i) C₀ (r + j))).length = deg i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [gs, GrpsOK]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grp, rndH] at hj ⊢; omega)) <;>
      simp only [grp] at hj <;> interval_cases j <;> decide +kernel
  all_goals
    simp only [gs, GrpsOK]
    refine ⟨grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grp, rndH] at hj ⊢; omega)), trivial⟩
    simp only [grp] at hj
    interval_cases j <;> decide +kernel

theorem num {i : ℕ} (h1 : 1 ≤ i) (h5 : i < 3) :
    rndH i = 5 ∧ ((gs i).map GroupX.nr).sum = 5 ∧ 2 * 2 ^ 5 ≤ nc i 5 ∧ 1 ≤ deg i ∧
    (∀ k ≤ 5, regs ≤ bf i k ∧ bf i k + bsz (htH i) 0 5 k ≤ 2 ^ 30 ∧ wB6 0 ≤ bf i k) ∧
    (∀ k ≤ 5, ∀ k' ≤ 5, k ≠ k' → bf i k + bsz (htH i) 0 5 k ≤ bf i k' ∨
      bf i k' + bsz (htH i) 0 5 k' ≤ bf i k) ∧
    (∀ k ≤ 5, 1 ≤ k → bDep ≤ bf i k ∧ bf i k + bsz (htH i) 0 5 k ≤ cols i) ∧
    (∀ k ≤ 5, (tb i + 2 * 5 ≤ bf i k ∨ bf i k + bsz (htH i) 0 5 k ≤ tb i) ∧
      (ts i + 2 * 5 ≤ bf i k ∨ bf i k + bsz (htH i) 0 5 k ≤ ts i)) ∧
    bDep ≤ tb i ∧ tb i + 2 * 5 ≤ ts i ∧ ts i + 2 * 5 ≤ cols i ∧ bDep ≤ scratch i ∧
    cols i + 2 * pitch i ≤ 2 ^ 30 ∧ bf i 0 = wB6 i ∧ wB6 i + 2 * 2 ^ (htH i + (0 + 5)) ≤ bDep ∧
    wB6 0 ≤ wB6 i := by
  interval_cases i <;> decide +kernel

theorem num_0 :
    (∀ k ≤ 7, regs ≤ bf 0 k ∧ bf 0 k + bsz 18 0 7 k ≤ 2 ^ 30 ∧ wB6 0 + 7340032 ≤ bf 0 k ∧
      bf 0 k + bsz 18 0 7 k ≤ cols 0) ∧
    (∀ k ≤ 7, ∀ k' ≤ 7, k ≠ k' → bf 0 k + bsz 18 0 7 k ≤ bf 0 k' ∨ bf 0 k' + bsz 18 0 7 k' ≤ bf 0 k) ∧
    (∀ k ≤ 7, (tb 0 + 2 * 7 ≤ bf 0 k ∨ bf 0 k + bsz 18 0 7 k ≤ tb 0) ∧
      (ts 0 + 2 * 7 ≤ bf 0 k ∨ bf 0 k + bsz 18 0 7 k ≤ ts 0)) ∧
    wB6 0 + 7340032 ≤ tb 0 ∧ tb 0 + 2 * 7 ≤ ts 0 ∧ ts 0 + 2 * 7 ≤ cols 0 ∧ regs ≤ wB6 0 ∧
    ((gs 0).map GroupX.nr).sum = 7 ∧ 256 ≤ nc 0 7 ∧ wB6 0 + 7340032 ≤ bDep := by
  decide +kernel

open LeanVM.Parameters LeanVM.Protocol.Whir

theorem rep_start_0 {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 12 - 1 + 5) Tc U)
    (hi : List E2) : RepT (deg 0) (candC (kap 0) Tc hi) (Lvm6.Whir.H19.mid0.L.cand hi U) :=
  rep_cand (ko := 16) (ℓ := 7) (h := 18) (κ' := 12) (ℓ' := 5) (h' := 15) (kq := 33) (t := 233) (c := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem rep_start_1 {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 7 - 1 + 5) Tc U)
    (hi : List E2) : RepT (deg 1) (candC (kap 1) Tc hi) (Lvm6.Whir.H19.mid1.L.cand hi U) :=
  rep_cand (ko := 11) (ℓ := 5) (h := 15) (κ' := 7) (ℓ' := 5) (h' := 13) (kq := 9) (t := 80) (c := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem rep_start_2 (s : List E2) : RepT (deg 2) (fun _ x ↦ s.getD x 0) (Lvm6.Whir.H19.finD.Fv.fpoly s) :=
  rep_fpoly (κ := 7) (ℓ := 5) (by norm_num) (by norm_num) s

#print axioms num_0
#print axioms glueLay
#print axioms grpsOK
#print axioms rep_start_0
#print axioms rep_start_1
#print axioms rep_start_2
end Lvm6.X.Wide
