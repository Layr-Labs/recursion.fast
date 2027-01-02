import PackedBundle0176
import PackedBundle0116Part1
import PackedBundle0043
import PackedBundle0171Part1
import PackedBundle0145
import BipartiteMerkle
import PackedBundle0037
import PackedBundle0172Part1
import Lvm6LeafBlock
import Lvm6LeafTree
section
section BroadPackedBundle0178
section ScopeLvm6WhirNumT
set_option autoImplicit false
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal
noncomputable def thrP (T : ℕ) : ℝ≥0∞ := (T : ℝ≥0∞) / 2 ^ 64
theorem thrP_eq (T : ℕ) : thrP T = (T : ℝ≥0∞) * 2⁻¹ ^ 64 := by
  rw [thrP, div_eq_mul_inv, ENNReal.inv_pow]
def parOfB (b : ℕ) (pl : PLv) (i s : ℕ) : RoundPar :=
  ⟨roundA (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 s, (wOf pl i s).1, (wOf pl i s).2.1, (wOf pl i s).2.2,
    b * 2 ^ 128⟩
noncomputable def eRoundT (F : Type) [Fintype F] (T : ℕ) (p : RoundPar) : ℝ≥0∞ :=
  thrP T * (p.N : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2
def levelCheckB (pl : PLv) (i b : ℕ) : Bool :=
  decide (1 ≤ (lvOf pl i).2.2.1) && decide ((lvOf pl i).2.2.1 ≤ (lvOf pl i).2.2.2.1) &&
    (List.range (lvOf pl i).2.2.1).all fun j ↦
      Lvm6.Params.foldRoundOK (lvOf pl i).1 (lvOf pl i).2.1 (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 (j + 1)
        (wOf pl i (j + 1)).1 (wOf pl i (j + 1)).2.1 (wOf pl i (j + 1)).2.2 b
section Tail
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m' : ℕ} (L : TailIface F n n' m')
noncomputable def eOod2T (T Lst : ℕ) : ℝ≥0∞ :=
  thrP T * ((Lst.choose 2 * L.δ ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2
theorem card_pos_ne (F : Type) [Field F] [Fintype F] : (Fintype.card F : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero
open Classical in
theorem ood2_escape_le (T : ℕ) (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    thrP T * (((univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1))) ≤ eOod2T L T (jl n' A' L.d') := by
  rw [eOod2T, mul_div_assoc]
  refine mul_le_mul' le_rfl ?_
  have hq := card_pos_ne F
  have hc := card_ood2BadG_le L g A' hgap
  set C := (jl n' A' L.d').choose 2
  have e : ((C * (L.δ * Fintype.card F ^ L.ko) ^ 2 : ℕ) : ℝ≥0∞) =
      (Fintype.card F : ℝ≥0∞) ^ (L.ko + L.ko) * ((C * L.δ ^ 2 : ℕ) : ℝ≥0∞) := by
    push_cast; ring
  have e2 : (Fintype.card F : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)) =
      (Fintype.card F : ℝ≥0∞) ^ (L.ko + L.ko) * (Fintype.card F : ℝ≥0∞) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ ((C * (L.δ * Fintype.card F ^ L.ko) ^ 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)) := by gcongr
    _ = _ := by
      rw [e, e2]
      exact ENNReal.mul_div_mul_left _ _ (pow_ne_zero _ hq) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
end Tail
noncomputable def eFinT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (Fv : FinIface F n)
    (T A : ℕ) : ℝ≥0∞ :=
  thrP T * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t
noncomputable def ePosT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Aeff : ℕ) : ℝ≥0∞ :=
  thrP T * (((Aeff - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t
noncomputable def eLamT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Lst : ℕ) : ℝ≥0∞ :=
  thrP T * ((((L.t + 2) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
section Deployed
open Params17BS
end Deployed
end Lvm6.Whir
end ScopeLvm6WhirNumT
section ScopeLvm6WhirWok
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir Polynomial Finset
open scoped ENNReal
theorem MA_wFolds {m : ℕ} : ∀ (j n : ℕ) (rs : List (Rnd E2)) (w : WtE.Wt (m + j)),
    MA (j + n) w.2 → MA n (wFolds (m := m) WtE j rs w).2
  | 0, n, _, _, h => by rw [Nat.zero_add] at h; exact h
  | j + 1, n, rs, w, h => MA_wFolds (m := m) j n rs.tail _
      (MA.fold (by rwa [show j + 1 + n = j + n + 1 by omega] at h) _)
theorem vanNF_eq (κ : ℕ) :
    vanNF κ = C (algebraMap K E2 (vanishingAt κ (basisVec κ))⁻¹) * vanF κ := by
  simp [vanNF, normVanishing, vanF, Polynomial.map_mul]
theorem lowMsgF_highF {κ ℓ : ℕ} (hκ : κ ≤ 64) (hi : List E2) : lowMsgF κ (highF κ ℓ hi) = 0 := by
  rw [highF, vanNF_eq, mul_assoc, mul_left_comm, lowMsgF_vanF_mul hκ]
theorem hWH_E {ko ℓ : ℕ} (hko : ko + 1 ≤ 64) (w : WtE.Wt (0 + ℓ)) (hw : wokE (ko + 1) ℓ w)
    (rs : List (Rnd E2)) (hi : List E2) :
    WtE.den (wFolds WtE ℓ rs w) (fun _ ↦ highF (ko + 1) ℓ hi) = 0 := by
  show denE _ _ _ = 0
  rw [wFolds_fst, hw.1]
  simp [denE, lowMsgF_highF hko]
theorem cubeSum_eq_sum : ∀ (n : ℕ) (f : List E2 → E2), cubeSum n f = ∑ c : Fin n → Bool, f (bl c)
  | 0, f => by simp [cubeSum, bl_zero]
  | n + 1, f => by
    rw [cubeSum, cubeSum_eq_sum n, cubeSum_eq_sum n, sum_cube_succ]
    simp [bl_cons]
noncomputable def mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) (y : List E2) : E2 :=
  ∑ c, g c * prodL (fun i X ↦ if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y
theorem mleL_bl {κ : ℕ} (g : (Fin κ → Bool) → E2) (c' : Fin κ → Bool) : mleL g (bl c') = g c' := by
  classical
  simp only [mleL, prodL_bl]
  rw [Finset.sum_eq_single c']
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    by_cases h : c' i <;> simp [h]
  · intro c _ hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ c' i := by
      by_contra hn
      exact hc (funext fun i ↦ not_not.mp ((not_exists.mp hn) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    cases h1 : c i <;> cases h2 : c' i <;> simp_all
  · simp
theorem MA_mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) : MA κ (mleL g) :=
  MA_sum _ _ fun c _ ↦ MA_mul_const _ (MA_prodL κ _ fun i X ↦ by split_ifs <;> ring)
def msgOf (κ : ℕ) (s : List E2) : (Fin κ → Bool) → E2 := fun u ↦ s.getD (bitsToNat u) 0
noncomputable def chkE (g κ : ℕ) (w : WtE.Wt 0) (σ : E2) (s : List E2) : VerifierProgram Bool :=
  sumP chalE2 g w.2 (mleL (msgOf κ s)) κ [] σ
theorem den_fpolyE {κ ℓ : ℕ} (hκ : κ ≤ 64) (w : WtE.Wt 0) (hw : w.1 = κ) (s : List E2) :
    WtE.den w (fpolyE κ ℓ s) = cubeSum κ fun x ↦ w.2 ([] ++ x) * mleL (msgOf κ s) ([] ++ x) := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  show denE _ _ _ = _
  rw [cubeSum_eq_sum]
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero, List.nil_append,
    fpolyE, map_add, lowMsgF_msgPolyF hκ, lowMsgF_highF hκ, add_zero, mleL_bl, msgOf]
theorem hchk_E {κ ℓ gT : ℕ} {εmax : ℝ≥0∞} (hκ : κ ≤ 64) (hg : gT ≤ 64) (he : eSum E2 gT < 1)
    (heT : eSum E2 gT ≤ εmax) (w : WtE.Wt (0 + ℓ)) (hw : wokE κ ℓ w) (σ : E2)
    (rs : List (Rnd E2)) (s : List E2) :
    Nonempty (Spec (chkE gT κ (wFolds WtE ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WtE.den (wFolds WtE ℓ rs w) (fpolyE κ ℓ s) ≠ foldsC ℓ rs σ)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(sumSpec chalE2 gT hg he heT _ _ κ [] _
      (MA_wFolds (m := 0) ℓ κ rs w hw.2) (MA_mleL _)).mono
    (fun _ h ↦ by rwa [den_fpolyE hκ _ (by rw [wFolds_fst]; exact hw.1)] at h)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
end Lvm6.Whir
end ScopeLvm6WhirWok
section ScopeSubfield32Wok
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Subfield32.Whir Polynomial Finset
open scoped ENNReal
theorem MA_wFolds {m : ℕ} : ∀ (j n : ℕ) (rs : List (Rnd E2)) (w : WtE.Wt (m + j)),
    MA (j + n) w.2 → MA n (wFolds (m := m) WtE j rs w).2
  | 0, n, _, _, h => by rw [Nat.zero_add] at h; exact h
  | j + 1, n, rs, w, h => MA_wFolds (m := m) j n rs.tail _
      (MA.fold (by rwa [show j + 1 + n = j + n + 1 by omega] at h) _)
theorem vanNF_eq (κ : ℕ) :
    vanNF κ = C (algebraMap K E2 (vanishingAt κ (basisVec κ))⁻¹) * vanF κ := by
  simp [vanNF, normVanishing, vanF, Polynomial.map_mul]
theorem lowMsgF_highF {κ ℓ : ℕ} (hκ : κ ≤ 64) (hi : List E2) : lowMsgF κ (highF κ ℓ hi) = 0 := by
  rw [highF, vanNF_eq, mul_assoc, mul_left_comm, lowMsgF_vanF_mul hκ]
theorem hWH_E {ko ℓ : ℕ} (hko : ko + 1 ≤ 64) (w : WtE.Wt (0 + ℓ)) (hw : wokE (ko + 1) ℓ w)
    (rs : List (Rnd E2)) (hi : List E2) :
    WtE.den (wFolds WtE ℓ rs w) (fun _ ↦ highF (ko + 1) ℓ hi) = 0 := by
  show denE _ _ _ = 0
  rw [wFolds_fst, hw.1]
  simp [denE, lowMsgF_highF hko]
theorem cubeSum_eq_sum : ∀ (n : ℕ) (f : List E2 → E2), cubeSum n f = ∑ c : Fin n → Bool, f (bl c)
  | 0, f => by simp [cubeSum, bl_zero]
  | n + 1, f => by
    rw [cubeSum, cubeSum_eq_sum n, cubeSum_eq_sum n, sum_cube_succ]
    simp [bl_cons]
noncomputable def mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) (y : List E2) : E2 :=
  ∑ c, g c * prodL (fun i X ↦ if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y
theorem mleL_bl {κ : ℕ} (g : (Fin κ → Bool) → E2) (c' : Fin κ → Bool) : mleL g (bl c') = g c' := by
  classical
  simp only [mleL, prodL_bl]
  rw [Finset.sum_eq_single c']
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    by_cases h : c' i <;> simp [h]
  · intro c _ hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ c' i := by
      by_contra hn
      exact hc (funext fun i ↦ not_not.mp ((not_exists.mp hn) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    cases h1 : c i <;> cases h2 : c' i <;> simp_all
  · simp
theorem MA_mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) : MA κ (mleL g) :=
  MA_sum _ _ fun c _ ↦ MA_mul_const _ (MA_prodL κ _ fun i X ↦ by split_ifs <;> ring)
def msgOf (κ : ℕ) (s : List E2) : (Fin κ → Bool) → E2 := fun u ↦ s.getD (bitsToNat u) 0
noncomputable def chkE (g κ : ℕ) (w : WtE.Wt 0) (σ : E2) (s : List E2) : VerifierProgram Bool :=
  sumP chalE2 g w.2 (mleL (msgOf κ s)) κ [] σ
theorem den_fpolyE {κ ℓ : ℕ} (hκ : κ ≤ 64) (w : WtE.Wt 0) (hw : w.1 = κ) (s : List E2) :
    WtE.den w (fpolyE κ ℓ s) = cubeSum κ fun x ↦ w.2 ([] ++ x) * mleL (msgOf κ s) ([] ++ x) := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  show denE _ _ _ = _
  rw [cubeSum_eq_sum]
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero, List.nil_append,
    fpolyE, map_add, lowMsgF_msgPolyF hκ, lowMsgF_highF hκ, add_zero, mleL_bl, msgOf]
theorem hchk_E {κ ℓ gT : ℕ} {εmax : ℝ≥0∞} (hκ : κ ≤ 64) (hg : gT ≤ 64) (he : eSum E2 gT < 1)
    (heT : eSum E2 gT ≤ εmax) (w : WtE.Wt (0 + ℓ)) (hw : wokE κ ℓ w) (σ : E2)
    (rs : List (Rnd E2)) (s : List E2) :
    Nonempty (Spec (chkE gT κ (wFolds WtE ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WtE.den (wFolds WtE ℓ rs w) (fpolyE κ ℓ s) ≠ foldsC ℓ rs σ)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(sumSpec chalE2 gT hg he heT _ _ κ [] _
      (MA_wFolds (m := 0) ℓ κ rs w hw.2) (MA_mleL _)).mono
    (fun _ h ↦ by rwa [den_fpolyE hκ _ (by rw [wFolds_fst]; exact hw.1)] at h)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
noncomputable def chkDirect (κ : ℕ) (w : WtE.Wt 0) (σ : E2) (s : List E2) : VerifierProgram Bool :=
  VerifierProgram.ret (decide (cubeSum κ (fun x ↦ w.2 ([] ++ x) * mleL (msgOf κ s) ([] ++ x)) = σ))
theorem hchk_direct {κ ℓ : ℕ} {εmax : ℝ≥0∞} (hκ : κ ≤ 64) (w : WtE.Wt (0 + ℓ)) (hw : wokE κ ℓ w) (σ : E2)
    (rs : List (Rnd E2)) (s : List E2) :
    Nonempty (Spec (chkDirect κ (wFolds WtE ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WtE.den (wFolds WtE ℓ rs w) (fpolyE κ ℓ s) ≠ foldsC ℓ rs σ)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(Spec.ret (Post := fun b _ ↦ b = false) _).mono
    (fun _ h ↦ decide_eq_false (by rwa [den_fpolyE hκ _ (by rw [wFolds_fst]; exact hw.1)] at h))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
end Lvm6.Subfield32.Deployed
end ScopeSubfield32Wok
section ScopeLvm6TwoLevelIface
set_option autoImplicit false
namespace Lvm6.TwoLevel
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile Lvm.Bip Lvm6.Subfield32.Deployed
open scoped NNReal ENNReal
structure LogCapProfile where
  logCapBits   : Nat
  topBytes     : Nat
  innerBytes   : Nat
  kRefFull     : Nat
  fullBadUnits : Nat
  epsIBNum     : Nat
namespace LogCapProfile
noncomputable def εIB (p : LogCapProfile) : ℝ≥0 := (p.epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139
noncomputable def εIB_enn (p : LogCapProfile) : ℝ≥0∞ := (p.epsIBNum : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139
theorem εIB_coe (p : LogCapProfile) : ((p.εIB : ℝ≥0) : ℝ≥0∞) = p.εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.inv_pow]
def ledgerOK (p : LogCapProfile) : Bool :=
  decide (p.logCapBits = 96 ∨ p.logCapBits = 120) &&
  decide (p.epsIBNum + p.fullBadUnits + 1 ≤ 2048) &&
  decide (p.kRefFull ≤ 256)
theorem εIB_lt_one_of_ledger {p : LogCapProfile} (h : p.ledgerOK = true) : p.εIB_enn < 1 := by
  unfold ledgerOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← p.εIB_coe, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  unfold εIB
  have heNat : p.epsIBNum ≤ 2 ^ 11 := by omega
  have he : (p.epsIBNum : ℝ≥0) ≤ (2 : ℝ≥0) ^ 11 := by
    have hcast : ((p.epsIBNum : ℕ) : ℝ≥0) ≤ (((2 ^ 11 : ℕ) : ℝ≥0)) := Nat.cast_le.mpr heNat
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact hcast
  have h2ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have h1 : (2 : ℝ≥0)⁻¹ < 1 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  have h127 : (2 : ℝ≥0)⁻¹ ^ 127 ≤ 1 := pow_le_one₀ zero_le h1.le
  have hsplit : (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 11 * ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127) := by
    rw [← pow_succ', ← pow_add]
  calc (p.epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139
      ≤ (2 : ℝ≥0) ^ 11 * (2 : ℝ≥0)⁻¹ ^ 139 := mul_le_mul_of_nonneg_right he zero_le
    _ = ((2 : ℝ≥0) ^ 11 * (2 : ℝ≥0)⁻¹ ^ 11) * ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127) := by
          rw [hsplit, mul_assoc]
    _ = (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127 := by
          rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow, one_mul]
    _ ≤ (2 : ℝ≥0)⁻¹ * 1 := mul_le_mul_of_nonneg_left h127 zero_le
    _ = (2 : ℝ≥0)⁻¹ := mul_one _
    _ < 1 := h1
end LogCapProfile
namespace LeafWidthProfile
end LeafWidthProfile
namespace StackCommitIface
end StackCommitIface
end Lvm6.TwoLevel
end ScopeLvm6TwoLevelIface
end BroadPackedBundle0178
section BroadLvm6WhirProg
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
noncomputable abbrev εW : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133
end Lvm6.Whir
end BroadLvm6WhirProg
end
section
section BroadPackedBundle0183
section ScopeLvm6WhirOpen
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal
noncomputable def imPoly (P : E2[X]) : K[X] := ∑ j ∈ range (P.natDegree + 1), C (P.coeff j).im * X ^ j
theorem im_eval_algebraMap (P : E2[X]) (x : K) :
    (P.eval (algebraMap K E2 x)).im = (imPoly P).eval x := by
  rw [eval_eq_sum_range, imPoly, eval_finsetSum]
  rw [show (∑ i ∈ range (P.natDegree + 1), P.coeff i * (algebraMap K E2 x) ^ i).im =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i * (algebraMap K E2 x) ^ i).im from
    map_sum (QuadraticAlgebra.imₗ _ _ : E2 →ₗ[K] K) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  simp
theorem natDegree_imPoly_le (P : E2[X]) : (imPoly P).natDegree ≤ P.natDegree := by
  unfold imPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
theorem coeff_mem_range_of_agree {n d : ℕ} (P : E2[X]) (hP : P.natDegree ≤ d) (pts : Fin n → K)
    (hinj : Function.Injective pts) (S : Finset (Fin n)) (hS : d < S.card)
    (hval : ∀ x ∈ S, (P.eval (algebraMap K E2 (pts x))).im = 0) (j : ℕ) :
    P.coeff j ∈ Set.range (algebraMap K E2) := by
  have h0 : imPoly P = 0 := by
    by_contra hne
    have hroots : S.card ≤ (imPoly P).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn pts (fun x hx ↦ ?_) hinj.injOn
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, ← im_eval_algebraMap]
      exact hval x hx
    have := (hroots.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    have := this.trans ((natDegree_imPoly_le P).trans hP)
    omega
  refine ⟨(P.coeff j).re, QuadraticAlgebra.ext rfl ?_⟩
  rw [QuadraticAlgebra.algebraMap_im]
  by_cases hj : j ≤ P.natDegree
  · have := congrArg (fun Q ↦ Q.coeff j) h0
    simp only [imPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)] at this
    simpa using this.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl
theorem msgPolyF_map {κ : ℕ} (g : (Fin κ → Bool) → K) :
    msgPolyF (F := E2) κ (fun u ↦ algebraMap K E2 (g u)) = (msgPolyF (F := K) κ g).map (algebraMap K E2) := by
  simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
    Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, novelF, Polynomial.map_map,
    Algebra.algebraMap_self, RingHom.comp_id]
theorem lowMsgF_map {κ : ℕ} (hκ : κ ≤ 64) (P : K[X]) :
    lowMsgF (F := E2) κ (P.map (algebraMap K E2)) = fun u ↦ algebraMap K E2 (lowMsgF (F := K) κ P u) := by
  apply msgPolyF_injective (F := E2) hκ
  rw [msgPolyF_lowMsgF hκ, msgPolyF_map, msgPolyF_lowMsgF hκ, vanF, vanF, Algebra.algebraMap_self,
    Polynomial.map_id]
  exact (map_modByMonic (algebraMap K E2)
    (show (vanishing κ).Monic from monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)).symm
theorem boolPt_eq (μ x : ℕ) :
    boolPt μ x = List.ofFn fun i : Fin μ ↦ (if x.testBit i then (1 : E2) else 0) :=
  List.ext_getElem (by simp [boolPt]) fun i h1 h2 ↦ by simp [boolPt]
end Lvm6.Whir
end ScopeLvm6WhirOpen
section ScopeLvm6WhirIface
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Finset
def evVal : Ev → E2
  | .sample c => e2OfE c
  | .read x => e2OfE x
  | _ => 0
def firstCommit : List Ev → ℕ
  | [] => 0
  | Ev.commit _ _ _ :: _ => 0
  | _ :: es => firstCommit es + 1
theorem firstCommit_append : ∀ {h : List Ev} (l : List Ev), commits h ≠ [] →
    firstCommit (h ++ l) = firstCommit h
  | [], _, hc => absurd rfl hc
  | Ev.commit _ _ _ :: _, _, _ => rfl
  | Ev.read _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.sample _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.grind _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.query _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
def padN (n : ℕ) (y : List E2) : List E2 := List.ofFn fun i : Fin n ↦ y.getD i 0
theorem padN_cons (n : ℕ) (X : E2) (x : List E2) : padN (n + 1) (X :: x) = X :: padN n x := by
  simp [padN, List.ofFn_succ]
theorem eqPt_cons (a₀ X : E2) (a x : List E2) :
    eqPt (a₀ :: a) (X :: x) = (a₀ * X + (1 + a₀) * (1 + X)) * eqPt a x := by
  simp [eqPt]
theorem MA_eqPt_padN : ∀ (a : List E2), MA a.length fun y ↦ eqPt a (padN a.length y)
  | [] => trivial
  | a₀ :: a => by
    refine ⟨fun X x ↦ ?_, fun X ↦ ?_⟩
    · simp only [List.length_cons, padN_cons, eqPt_cons]
      ring
    · simp only [List.length_cons, padN_cons, eqPt_cons]
      exact MA_mul_const _ (MA_eqPt_padN a)
end Lvm6.Whir
end ScopeLvm6WhirIface
section ScopeSubfield32Open
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal
end Lvm6.Subfield32.Deployed
end ScopeSubfield32Open
end BroadPackedBundle0183
section BroadPackedBundle0187Part1
end BroadPackedBundle0187Part1
end
