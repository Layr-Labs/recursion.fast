import DPackBGeometry
import Mathlib.Tactic.LinearCombination

set_option maxRecDepth 3000

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner Polynomial Finset

noncomputable abbrev conjE : E2 ≃+* E2 := starRingAut
noncomputable abbrev δ : E2 := Y-conjE Y

theorem conj_invol (x : E2) : conjE (conjE x) = x := star_star x

theorem delta_ne : δ ≠ 0 := by
  intro h
  have hy := sub_eq_zero.mp h
  have hre := congrArg QuadraticAlgebra.re hy
  change (0 : K) = 0 + LeanVM.Parameters.g * 1 at hre
  have hg : LeanVM.Parameters.g ≠ 0 := by decide +kernel
  exact hg (by simpa using hre.symm)

theorem conj_base (x : K) : conjE (algebraMap K E2 x) = algebraMap K E2 x := by
  apply QuadraticAlgebra.ext
  · simp [conjE, starRingAut_apply, QuadraticAlgebra.re_star]
  · simp [conjE, starRingAut_apply, QuadraticAlgebra.im_star]

theorem re_coeff (P : E2[X]) (i : ℕ) : (rePoly P).coeff i = (P.coeff i).re := by
  rw [rePoly,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  classical
  by_cases h : i ≤ P.natDegree
  · simp [Nat.lt_succ_of_le h]
  · have hzero : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Nat.not_lt.mpr (show P.natDegree + 1 ≤ i by omega), hzero]

theorem im_coeff (P : E2[X]) (i : ℕ) : (Lvm6.Subfield32.Deployed.imPoly P).coeff i = (P.coeff i).im := by
  rw [Lvm6.Subfield32.Deployed.imPoly,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  classical
  by_cases h : i ≤ P.natDegree
  · simp [Nat.lt_succ_of_le h]
  · have hzero : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Nat.not_lt.mpr (show P.natDegree + 1 ≤ i by omega), hzero]

theorem reconstruct (P : E2[X]) : P =
    (rePoly P).map (algebraMap K E2) + Y • (Lvm6.Subfield32.Deployed.imPoly P).map (algebraMap K E2) := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.smul_eq_C_mul,coeff_add, coeff_C_mul, coeff_map, coeff_map, re_coeff, im_coeff]
  apply QuadraticAlgebra.ext <;> simp [Y,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

/-- The additive polynomial-basis message map commutes with coordinate projection. -/
theorem low_parts (P : E2[X]) {κ : ℕ} (hk : κ ≤ 64) (u : Fin κ → Bool) :
    Lvm6.Subfield32.Deployed.lowMsgF κ P u = algebraMap K E2 (Lvm6.Subfield32.Deployed.lowMsgF κ (rePoly P) u) +
      Y * algebraMap K E2 (Lvm6.Subfield32.Deployed.lowMsgF κ (Lvm6.Subfield32.Deployed.imPoly P) u) := by
  conv_lhs => rw [reconstruct P, map_add, map_smul, Lvm6.Subfield32.Deployed.lowMsgF_map hk,Lvm6.Subfield32.Deployed.lowMsgF_map hk]
  rfl

noncomputable def U (Φ : List E2 → E2) (x : List E2) : E2 :=
  δ⁻¹ * (Φ (0::x) - conjE Y * Φ (1::x))
noncomputable def V (Φ : List E2 → E2) (x : List E2) : E2 := Φ (1::x)-U Φ x
noncomputable def packedWeight (Φ : List E2 → E2) (ρ : E2) (x : List E2) : E2 :=
  U Φ x + ρ*conjE (V Φ (x.map conjE))

theorem ma_sub {a b : List E2 → E2} {n : ℕ} (ha : MA n a) (hb : MA n b) :
    MA n (fun x ↦ a x-b x) := by
  simpa [sub_eq_add_neg] using Lvm6.Subfield32.Deployed.MA_add ha (Lvm6.Subfield32.Deployed.MA_mul_const (-1) hb)

theorem ma_conj {n : ℕ} {a : List E2 → E2} (ha : MA n a) :
    MA n (fun x ↦ conjE (a (x.map conjE))) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,fun X ↦ ih (ha.2 (conjE X))⟩
    intro X x
    simp only [List.map_cons, map_zero,map_one]
    rw [ha.1]
    simp

theorem ma_packed {n : ℕ} {Φ : List E2 → E2} (h : MA (n+1) Φ) (ρ : E2) :
    MA n (packedWeight Φ ρ) := by
  have hU : MA n (U Φ) := by
    exact Lvm6.Subfield32.Deployed.MA_mul_const δ⁻¹ (ma_sub (h.2 0) (Lvm6.Subfield32.Deployed.MA_mul_const (conjE Y) (h.2 1)))
  have hV : MA n (V Φ) := ma_sub (h.2 1) hU
  exact Lvm6.Subfield32.Deployed.MA_add hU (Lvm6.Subfield32.Deployed.MA_mul_const ρ (ma_conj hV))

end Lvm6.Subfield32.Deployed.PackB
