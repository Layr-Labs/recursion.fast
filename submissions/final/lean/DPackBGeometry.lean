import Lvm6WOBOpen
import Subfield32Opening

/-!
The first shape-B word consists entirely of K symbols on a K domain.
Packing its two adjacent lanes is a bijection onto E, coordinatewise and on
polynomial coefficients at every degree cap.
-/
namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner Polynomial Finset

noncomputable abbrev Y : E2 := ⟨0,1⟩

noncomputable def rePoly (P : E2[X]) : K[X] :=
  ∑ j ∈ range (P.natDegree+1), C (P.coeff j).re * X^j

theorem re_eval (P : E2[X]) (x : K) :
    (P.eval (algebraMap K E2 x)).re = (rePoly P).eval x := by
  rw [eval_eq_sum_range, rePoly, eval_finsetSum]
  rw [show (∑ i ∈ range (P.natDegree+1), P.coeff i * (algebraMap K E2 x)^i).re =
    ∑ i ∈ range (P.natDegree+1), (P.coeff i * (algebraMap K E2 x)^i).re from
      map_sum (QuadraticAlgebra.reₗ _ _ : E2 →ₗ[K] K) _ _]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_pow, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  simp

theorem deg_re (P : E2[X]) : (rePoly P).natDegree ≤ P.natDegree := by
  unfold rePoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- The first, even, underlying lane is the imaginary part; the odd lane is real. -/
noncomputable def unpack {m : ℕ} (P : Tup E2 m) : Tup E2 (m+1) :=
  joinT (fun u ↦ (Lvm6.Subfield32.Deployed.imPoly (P u)).map (algebraMap K E2))
    fun u ↦ (rePoly (P u)).map (algebraMap K E2)

theorem deg_unpack {m d : ℕ} {P : Tup E2 m} (h : DegLE d P) : DegLE d (unpack P) := by
  apply degLE_joinT
  · intro u
    rw [natDegree_map]
    exact (Lvm6.Subfield32.Deployed.natDegree_imPoly_le _).trans (h u)
  · intro u
    rw [natDegree_map]
    exact (deg_re _).trans (h u)

private theorem pack_components {a b : E2} (ha : a.im=0) (hb : b.im=0) :
    (b+Y*a).re=b.re ∧ (b+Y*a).im=a.re := by
  simp [Y, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ha,hb]

noncomputable def dom := Lvm6.Subfield32.Deployed.domE 23 (by norm_num)
noncomputable def raw (cs : List (ℕ × ℕ × Word)) := Lvm6.Subfield32.Deployed.wordE true 0 (0+6) 23 cs
noncomputable def packed (cs : List (ℕ × ℕ × Word)) := foldQ dom Y 0 (raw cs)

theorem agree_unpack (cs : List (ℕ × ℕ × Word)) (P : Tup E2 5) :
    agree dom (unpack P) (raw cs) = agree dom P (packed cs) := by
  ext x
  rw [mem_agree, mem_agree, forall_cube_succ]
  constructor
  · rintro ⟨hf,hg⟩ u
    have hf := hf u
    have hg := hg u
    simp only [unpack,joinT_false,joinT_true] at hf hg
    change (Polynomial.map (algebraMap K E2) _).eval (algebraMap K E2 (Lvm6.Subfield32.point x)) = _ at hf hg
    rw [eval_map_apply, ← Lvm6.Subfield32.Deployed.im_eval_algebraMap] at hf
    rw [eval_map_apply, ← re_eval] at hg
    have ec := pack_components (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons false u) x) (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons true u) x)
    change (P u).eval (algebraMap K E2 (Lvm6.Subfield32.point x)) = _
    apply QuadraticAlgebra.ext
    · simpa [packed,foldQ,raw,ec.1] using congrArg QuadraticAlgebra.re hg
    · simpa [packed,foldQ,raw,ec.2] using congrArg QuadraticAlgebra.re hf
  · intro h
    constructor
    · intro u
      have eq := congrArg QuadraticAlgebra.im (h u)
      have ec := pack_components (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons false u) x) (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons true u) x)
      simp only [packed,foldQ,zero_mul,add_zero,raw,ec.2] at eq
      rw [unpack,joinT_false]
      change (Polynomial.map (algebraMap K E2) _).eval (algebraMap K E2 (Lvm6.Subfield32.point x)) = _
      rw [eval_map_apply, ← Lvm6.Subfield32.Deployed.im_eval_algebraMap]
      apply QuadraticAlgebra.ext
      · exact eq
      · exact (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons false u) x).symm
    · intro u
      have eq := congrArg QuadraticAlgebra.re (h u)
      have ec := pack_components (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons false u) x) (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons true u) x)
      simp only [packed,foldQ,zero_mul,add_zero,raw,ec.1] at eq
      rw [unpack,joinT_true]
      change (Polynomial.map (algebraMap K E2) _).eval (algebraMap K E2 (Lvm6.Subfield32.point x)) = _
      rw [eval_map_apply, ← re_eval]
      apply QuadraticAlgebra.ext
      · exact eq
      · exact (Lvm6.Subfield32.Deployed.wordE_im22B cs (Fin.cons true u) x).symm

end Lvm6.Subfield32.Deployed.PackB
