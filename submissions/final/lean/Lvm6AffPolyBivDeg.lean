/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import Mathlib.Algebra.Polynomial.Bivariate
/-!
# Mathlib-Facing Bivariate Degree Helpers
This file collects degree- and evaluation-oriented helpers for Mathlib's bivariate
polynomial surface `R[X][Y]` that are useful as a bridge layer between CompPoly and
downstream developments such as ArkLib.
-/
section
open Polynomial
open scoped Polynomial.Bivariate
namespace Polynomial.Bivariate
noncomputable section
variable {F : Type*}
section Semiring
variable [Semiring F]
/-- The `X`-degree of a bivariate polynomial. -/
def degreeX (f : F[X][Y]) : ℕ :=
  f.support.sup (fun n => (f.coeff n).natDegree)
theorem coeff_natDegree_le_degreeX (f : F[X][Y]) (n : ℕ) : (f.coeff n).natDegree ≤ degreeX f := by
  classical
  unfold degreeX
  by_cases hn : n ∈ f.support
  · exact Finset.le_sup (s := f.support) (f := fun m => (f.coeff m).natDegree) hn
  · have hcoeff : f.coeff n = 0 := by
      exact Polynomial.notMem_support_iff.mp hn
    simp [hcoeff]
end Semiring
end
end Polynomial.Bivariate
end
