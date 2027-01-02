import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
namespace Lvm
abbrev Quad (R : Type*) [One R] (t : R) : Type _ := QuadraticAlgebra R 1 t
namespace Quad
open scoped QuadraticAlgebra
section Ring
variable {R : Type*} [CommRing R] {t : R}
theorem re_mul (z w : Quad R t) : (z * w).re = z.re * w.re + z.im * w.im := by
  simp only [QuadraticAlgebra.re_mul, one_mul]
theorem im_mul (z w : Quad R t) : (z * w).im = z.re * w.im + z.im * w.re + t * z.im * w.im :=
  QuadraticAlgebra.im_mul z w
theorem karatsuba [CharP R 2] (z w : Quad R t) :
    z * w = ⟨z.re * w.re + z.im * w.im,
      (z.re + z.im) * (w.re + w.im) + z.re * w.re + z.im * w.im + t * (z.im * w.im)⟩ := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  ext
  · exact re_mul z w
  · rw [im_mul]
    linear_combination (-(z.re * w.re) - z.im * w.im) * h2
abbrev C (r : R) : Quad R t := QuadraticAlgebra.C r
theorem C_eq_algebraMap (r : R) : (C r : Quad R t) = algebraMap R (Quad R t) r := rfl
theorem re_mul_C (z : Quad R t) (s : R) : (z * C s).re = z.re * s := by
  simp [QuadraticAlgebra.re_C, QuadraticAlgebra.im_C]
theorem im_mul_C (z : Quad R t) (s : R) : (z * C s).im = z.im * s := by
  simp [QuadraticAlgebra.re_C, QuadraticAlgebra.im_C]
end Ring
instance instDecidableEq {R : Type*} [One R] [DecidableEq R] {t : R} : DecidableEq (Quad R t) :=
  fun z w ↦ decidable_of_iff (z.re = w.re ∧ z.im = w.im) (QuadraticAlgebra.ext_iff (x := z) (y := w)).symm
instance instFintype {R : Type*} [One R] [Fintype R] {t : R} : Fintype (Quad R t) :=
  Fintype.ofEquiv (R × R) (QuadraticAlgebra.equivProd 1 t).symm
theorem card_quad {R : Type*} [One R] [Fintype R] {t : R} :
    Fintype.card (Quad R t) = Fintype.card R ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 1 t), Fintype.card_prod, sq]
end Quad
end Lvm
