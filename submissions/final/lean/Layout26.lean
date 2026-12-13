import GroupSem26
import Subfield32GlueXBInd
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
open Lvm6.X Lvm6.XB Lvm6.Subfield32.X Lvm6
theorem grpOK_of {M₀ : Mem} {N ℓ B colB str d tb tS J : ℕ} {bf : ℕ → ℕ} {C₀ : ℕ → ℕ → BF64} {nc : ℕ → ℕ}
    {sz : ℕ} {g : GroupX} {r K : ℕ} (hT : TabW M₀ J 0 tb tS bf J) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ : J < 63)
    (hsb : g.sb = sbIR N ℓ B colB str d tS K) (hld : g.ld = ldF tb B ℓ) (hm : g.m = d + 3) (hK : K < 2 ^ 64)
    (h64 : colB + str * g.n < 2 ^ 64) (hsz : colB + str * g.n ≤ sz) (hr : r + g.nr ≤ J)
    (hR : ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ 2 * 2 ^ (r + j) ≤ K ∧
      2 * 2 ^ (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧ 2 * 2 ^ (1 + (r + j)) ≤ 4096 ∧
      regs ≤ bf (J - (r + j)) ∧ bf (J - (r + j)) + 2 * 2 ^ (r + j) * 2 ^ ℓ ≤ B ∧
      regs ≤ bf (J - 1 - (r + j)) ∧ bf (J - 1 - (r + j)) + g.n + 2 * 2 ^ (1 + (r + j)) * (2 ^ ℓ - 1) ≤ B)
    (hL : ∀ j < g.nr, (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS (r + j) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3) :
    GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r := by
  refine ⟨K, hsb, hld, hm, hK, h64, hsz, by omega, fun j hj ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := TabW.entries hT hbf (by omega) (r := r + j) (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hR j hj
  rw [a1, a2, a3, a4]
  simp only [Nat.zero_add]
  refine ⟨b1, b2, b3, b4, b5, b6, b7, fun q hq p hp ↦ ?_, fun q hq ↦ ⟨by omega, fun p hp ↦ ?_⟩, hL j hj⟩
  · have := Nat.mul_le_mul_left (2 * 2 ^ (r + j)) (show p + 1 ≤ 2 ^ ℓ by omega)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left (2 * 2 ^ (1 + (r + j))) (show p ≤ 2 ^ ℓ - 1 by omega)
    omega

theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 35 ≤ sz)
    (hT : TabW M₀ 6 0 (tabA 0) (statA 0) (buff 0) 6)
    (hL : ∀ r < 6, (Lvm6.Subfield32.X.sbList M₀ (ht 0 + 1) (ht 0) (dB 0) (statA 0) r
      (Lvm6.Subfield32.X.colsL M₀ (ht 0 + 1) (ht 0) (dB 0) (tabA 0) (statA 0) C₀ r)).length = dB 0 + 3) :
    GrpsOK M₀ (ht 0 + 1) (ht 0) (scratch 0) (cols 0) ((2^26)) (dB 0) (tabA 0) (statA 0) C₀ ncB0 sz
      (groupsAt 0) 0 := by
  have hbf : ∀ k ≤ 6, buff 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (Lvm6.Subfield32.X.sbList M₀ (ht 0 + 1) (ht 0) (dB 0) (statA 0) (r + j)
      (Lvm6.Subfield32.X.colsL M₀ (ht 0 + 1) (ht 0) (dB 0) (tabA 0) (statA 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [groupsAt, GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [groupAt] at hj ⊢; omega)) <;>
    simp only [groupAt] at hj <;> interval_cases j <;> decide +kernel

theorem grpsOK {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 35 ≤ sz)
    (hT : TabW M₀ (Lvm6.XGB.rndD i) 0 (tabA i) (statA i) (buff i) (Lvm6.XGB.rndD i))
    (hL : ∀ r < Lvm6.XGB.rndD i, (Lvm6.Subfield32.X.sbList M₀ (ht i + 1) (ht i) (dB i) (statA i) r
      (Lvm6.Subfield32.X.colsL M₀ (ht i + 1) (ht i) (dB i) (tabA i) (statA i) C₀ r)).length = dB i + 3) :
    GrpsOK M₀ (ht i + 1) (ht i) (scratch i) (cols i) ((2^ht i)) (dB i) (tabA i) (statA i) C₀ (Lvm6.XGB.ncD i) sz
      (groupsAt i) 0 := by
  have hbf : ∀ k ≤ Lvm6.XGB.rndD i, buff i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [Lvm6.XGB.rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : Lvm6.XGB.rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < Lvm6.XGB.rndD i → (Lvm6.Subfield32.X.sbList M₀ (ht i + 1) (ht i) (dB i) (statA i) (r + j)
      (Lvm6.Subfield32.X.colsL M₀ (ht i + 1) (ht i) (dB i) (tabA i) (statA i) C₀ (r + j))).length = dB i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  all_goals
    simp only [groupsAt, GrpsOK]
    refine ⟨?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [groupAt, Lvm6.XGB.rndD] at hj ⊢; omega)) <;>
      simp only [groupAt] at hj <;> interval_cases j <;> decide +kernel

end Wide.Priced
