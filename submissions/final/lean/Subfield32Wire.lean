import PackedBundle0120Part2
import PackedBundle0078
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32
open LeanVM.Parameters Polynomial

private theorem range_fixed {q : Nat} (hq : 1 < q) (f : Fin q → K) (hinj : Function.Injective f)
    (hf : ∀ x, f x ^ q = f x) {y : K} (hy : y ^ q = y) : ∃ x, f x = y := by
  classical
  let pol : K[X] := X ^ q - X
  have hd : pol.natDegree = q := by
    unfold pol
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_X,natDegree_X_pow] using hq), natDegree_X_pow]
  have hne : pol ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hd
    omega
  let pts := Finset.univ.image f
  have hcard : pts.card = q := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hroots (x : K) (hx : x ^ q = x) : x ∈ pol.roots := by
    rw [Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, pol, hx]
  have hle := Polynomial.card_le_degree_of_subset_roots (p := pol) (Z := insert y pts) (by
    intro z hz
    change z ∈ insert y pts at hz
    rcases Finset.mem_insert.mp hz with e | h
    · exact e ▸ hroots y hy
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
      exact hroots _ (hf x))
  by_contra h
  have hy' : y ∉ pts := by
    intro hm
    obtain ⟨x, _, e⟩ := Finset.mem_image.mp hm
    exact h ⟨x,e⟩
  rw [Finset.card_insert_of_notMem hy',hcard,hd] at hle
  omega

theorem index_of_low {x : K} (hx : x ∈ low) : ∃ i : Fin (2^32), point i = x := by
  have fixed {y : K} (hy : y ∈ low) : y ^ (2^32) = y := by
    simpa only [low,RingHom.mem_eqLocusField,iterateFrobenius_def,RingHom.id_apply] using hy
  exact range_fixed (by decide) (fun i : Fin (2^32) => point i)
    (fun i j h => Fin.ext (point_injOn_N (by decide : 32 ≤ 64) i.isLt j.isLt h))
    (fun i => fixed (point_mem i.isLt)) (fixed hx)

theorem decode_low {x : K} (hx : x ∈ low) :
    decode x.toBitVec.toNat < 2^32 ∧ point (decode x.toBitVec.toNat) = x := by
  obtain ⟨i,rfl⟩ := index_of_low hx
  rw [decode_point ((lt_of_lt_of_le i.isLt (by decide : 2^32 ≤ 2^64)))]
  exact ⟨i.isLt,rfl⟩

theorem binary_symbol_roundtrip {κ R : Nat} (hin : κ+R ≤ 32) (g : (Fin κ → Bool) → Bool)
    (v : Fin (2^(κ+R))) :
    let x := Whir.encK κ R (fun u => if g u then 1 else 0) v
    decode x.toBitVec.toNat < 2^32 ∧ point (decode x.toBitVec.toNat) = x :=
  decode_low (boolean_encK_mem hin g v)

end Lvm6.Subfield32
