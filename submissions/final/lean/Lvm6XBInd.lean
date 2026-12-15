-- Shape B (`M = 22`, `CONV-CROWN-25`): level 0's column counts, layout, buffer bounds, and glue (`ncB0`,
-- `grpsOKB0`, `layB0`, `numB0`, `glueDB0`). Used by `Subfield32GlueXBInd`.
import Lvm6XBDesc
import Lvm6XBOut

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.X

/-! ## Level 0's groups (`CONV-CROWN-25`, 58 lanes = 116 columns) -/

/-- The columns of level 0's round `r` (`2, 4, 8, 16, 32, 64, 116`). -/
def ncB0 (r : ℕ) : ℕ := if r = 6 then 116 else 2 * 2 ^ r

/-- **`GrpsOK` at shape B's level 0** inside a `≥ 30064771072` heap. -/
theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 30064771072 ≤ sz)
    (hT : TabW M₀ 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6)
    (hL : ∀ r < 6, (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      gsB0 0 := by
  have hbf : ∀ k ≤ 6, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [gsB0, GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpB0] at hj ⊢; omega)) <;>
    simp only [grpB0] at hj <;> interval_cases j <;> decide +kernel

/-- **Level 0's layout facts** (`30064771072` heap, height 26, 6 rounds, 116 columns). -/
theorem layB0 :
    XGB.ht6 0 + 1 ≤ 64 ∧ regs ≤ XGB.BD 0 ∧ fdEnd (XGB.BD 0) (XGB.ht6 0) < 2 ^ 64 ∧
      (XGB.ht6 0 + 1) * (XGB.ht6 0 + 1) ≤ 8 * 2 ^ XGB.ht6 0 ∧ dB 0 + 3 ≤ 2 ^ XGB.ht6 0 ∧
      fdEnd (XGB.BD 0) (XGB.ht6 0) ≤ XGB.colBD 0 ∧ 2 ^ XGB.ht6 0 ≤ XGB.strD 0 ∧ regs ≤ XGB.tbD 0 ∧ regs ≤ XGB.tSD 0 ∧
      XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 + 1 < XGB.BD 0 ∧ XGB.colBD 0 + XGB.strD 0 * 116 ≤ 30064771072 := by
  decide +kernel

/-- **Level 0's buffers and tables** (`58 * 2^26 = 973,078,528` row words, `30064771072` heap). -/
theorem numB0 :
    (∀ k ≤ 6, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 26 0 6 k ≤ 30064771072 ∧ XGB.wB6 0 + 3892314112 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 26 0 6 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → XGB.bfD 0 k + bsz 26 0 6 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 26 0 6 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 6, (XGB.tbD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 26 0 6 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 26 0 6 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + 3892314112 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (gsB0.map GroupX.nr).sum = 6 ∧ 116 ≤ ncB0 6 := by
  decide +kernel

/-! ## The glue at level 0 -/

/-- **The glue at level 0**: from level 1's first 32 columns (`κ' = 12, ℓ' = 4`) and `F.hi 0` (6 scalars). -/
theorem glueDB0 (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s : St) (hM : Inv s.M)
    (hsz : 30064771072 ≤ s.M.size) {Tc' : CT E2 4} {hv : List E2}
    (hsrc : ColsRepN (2 ^ XGB.kapD 1 - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (XGB.colBD 1 + XGB.strD 1 * q + x)) Tc')
    (hhi : SclOK s.M (F.hi 0) 6 hv) :
    ColsRep (dB 0) (fun q x ↦ rdK (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1)
        (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M (XGB.colBD 0 + XGB.strD 0 * q + x)) (candC (XGB.kapD 0) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) →
        rd (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0)
          (XGB.strD 0)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M ∧
      (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := XGB.glueLay (i := 0) (by norm_num)
  have hw0 : XGB.wB6 0 = 268435456 := rfl
  have e32 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e4 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hcw : XGB.wB6 0 ≤ XGB.colBD 0 := by decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 0 (by norm_num)
  simp only [Nat.zero_add, XGB.rndD] at g0 g1 g2 g3 g4 g5 g6 g7 g8 hA2
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := XGB.kapD 1) (ℓ' := 4) (ℓ := 6)
    (colB' := XGB.colBD 1) (str' := XGB.strD 1) (hA := F.hi 0) (colB := XGB.colBD 0) (str := XGB.strD 0)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := XGB.kapD 1); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (4 + XGB.kapD 1) + 6 := by
    have := Nat.one_le_two_pow (n := XGB.kapD 0)
    simp only [dB, rndB] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

end Lvm6.XB
