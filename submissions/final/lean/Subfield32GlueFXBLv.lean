import Lvm6FXBLv
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescLv
import Subfield32GlueXGlueRep
import Subfield32GlueXLv18
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X

theorem grpsOK {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (Lvm6.XGB.rndD i) 0 (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) (Lvm6.XGB.bfD i) (Lvm6.XGB.rndD i))
    (hL : ∀ r < Lvm6.XGB.rndD i, (Lvm6.Subfield32.X.sbList M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) r
      (Lvm6.Subfield32.X.colsL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) C₀ r)).length = Lvm6.XGB.dD i + 3) :
    Lvm6.Subfield32.X.GrpsOK M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.BD i) (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i) (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) C₀ (Lvm6.XGB.ncD i) sz
      (Lvm6.Subfield32.Desc.gsD i) 0 := by
  have hbf : ∀ k ≤ Lvm6.XGB.rndD i, Lvm6.XGB.bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [Lvm6.XGB.rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : Lvm6.XGB.rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < Lvm6.XGB.rndD i → (Lvm6.Subfield32.X.sbList M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) (r + j)
      (Lvm6.Subfield32.X.colsL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) C₀ (r + j))).length = Lvm6.XGB.dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [Lvm6.Subfield32.Desc.gsD, Lvm6.Subfield32.X.GrpsOK]
    refine ⟨?_, ?_, ?_, trivial⟩ <;>
      refine Lvm6.Subfield32.X.grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [Lvm6.Subfield32.Desc.grpD, Lvm6.XGB.rndD] at hj ⊢; omega)) <;>
      simp only [Lvm6.Subfield32.Desc.grpD] at hj <;> interval_cases j <;> decide +kernel
  · simp only [Lvm6.Subfield32.Desc.gsD, Lvm6.Subfield32.X.GrpsOK]
    refine ⟨?_, ?_, trivial⟩ <;>
      refine Lvm6.Subfield32.X.grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [Lvm6.Subfield32.Desc.grpD, Lvm6.XGB.rndD] at hj ⊢; omega)) <;>
      simp only [Lvm6.Subfield32.Desc.grpD] at hj <;> interval_cases j <;> decide +kernel

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

theorem rep_start_1 {Tc : Lvm6.Subfield32.X.CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : Lvm6.Subfield32.X.RepT (2 ^ 8 - 1 + 4) Tc U)
    (hi : List E2) : Lvm6.Subfield32.X.RepT (Lvm6.XGB.dD 1) (candC (Lvm6.XGB.kapD 1) Tc hi) (Lvm6.Subfield32.Deployed.midB1.L.cand hi U) :=
  Lvm6.Subfield32.X.rep_cand (ko := 11) (ℓ := 4) (h := 25) (κ' := 8) (ℓ' := 4) (h' := 24) (kq := 3) (t := 17) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem rep_start_2 (s : List E2) : Lvm6.Subfield32.X.RepT (Lvm6.XGB.dD 2) (fun _ x ↦ s.getD x 0) (Lvm6.Subfield32.Deployed.finB.Fv.fpoly s) := by
  have e : Lvm6.XGB.dD 2 = 2 ^ 8 - 1 + 4 := by decide
  rw [e]
  exact Lvm6.Subfield32.X.rep_fpoly (κ := 8) (ℓ := 4) (by norm_num) (by norm_num) s

end W1

end Lvm6.Subfield32.XGB
