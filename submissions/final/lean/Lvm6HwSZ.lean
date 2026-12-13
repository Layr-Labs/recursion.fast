-- C12 (V1): Mathlib-only stand-in for the counting Schwartz-Zippel that leanEthereum/leanVM's Hotwire core
-- (branch `hotwire` @ 2640392e, `formal/lean_vm/LeanVM/Protocol/Hotwire/Mirror.lean`) imports from VCVio
-- (`ToMathlib.Algebra.MvPolynomial.SchwartzZippel`, `MvPolynomial.card_zeros_le_of_totalDegree_le`), which an
-- entry may not import. Statements copied from this entry's `LvmBus` (section `ZeroCount`, in `LeanVM.Protocol`),
-- there restated from Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`, with shortened proofs; here in namespace
-- `LeanVM.Protocol.Hotwire`, so that `Lvm6HwMirror`'s unqualified `card_zeros_le_of_totalDegree_le` resolves to it
-- without importing `LvmBus`. VCVio's statement is over `[CommRing F] [IsDomain F]`; this one is over `[Field F]`,
-- which is every use in `Lvm6HwMirror`.
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Counting Schwartz-Zippel over a finite field

* `card_zeros_mul_card_le_fin`: a nonzero polynomial in `s` variables of total degree at most `D`
  has (zeros) · |F| ≤ D · |F| ^ s;
* `card_zeros_le_of_totalDegree_le_fin`: at most `D · |F| ^ (s − 1)` zeros in `Fin s → F`;
* `card_zeros_le_of_totalDegree_le`: the same over any finite type `ι` of variables.
-/

namespace LeanVM.Protocol.Hotwire

open Finset

/-- Counting Schwartz-Zippel over all of a finite field, in the cleared-denominator form: a nonzero
polynomial in `s` variables of total degree at most `D` has (zeros) · |F| ≤ D · |F| ^ s (from
Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`). -/
theorem card_zeros_mul_card_le_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    (f : MvPolynomial (Fin s) F) (hf : f ≠ 0) {D : ℕ} (hd : f.totalDegree ≤ D) :
    #{x : Fin s → F | MvPolynomial.eval x f = 0} * Fintype.card F ≤
      D * Fintype.card F ^ s := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hf (Finset.univ : Finset F)
  simp only [Fintype.piFinset_univ, Finset.card_univ] at h
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Fintype.card_pos)] at h
  exact le_trans (by exact_mod_cast h) (Nat.mul_le_mul_right _ hd)

/-- Counting Schwartz-Zippel over all of a finite field: a nonzero polynomial in `s` variables of
total degree at most `D` has at most `D * |F| ^ (s - 1)` zeros in `Fin s → F`. -/
theorem card_zeros_le_of_totalDegree_le_fin
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    (f : MvPolynomial (Fin s) F) (hf : f ≠ 0) {D : ℕ} (hd : f.totalDegree ≤ D) :
    #{x : Fin s → F | MvPolynomial.eval x f = 0} ≤ D * Fintype.card F ^ (s - 1) := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have key := card_zeros_mul_card_le_fin f hf hd
  rcases s with _ | t
  · simp only [pow_zero, mul_one, Nat.zero_sub] at key ⊢
    exact le_trans (Nat.le_mul_of_pos_right _ hq) key
  · refine Nat.le_of_mul_le_mul_right ?_ hq
    simpa [pow_succ, mul_assoc] using key

/-- Counting Schwartz-Zippel over all of a finite field, for an arbitrary finite index type of
variables: a nonzero polynomial in the variables `ι` of total degree at most `D` has at most
`D * |F| ^ (|ι| - 1)` zeros in `ι → F` (VCVio's `MvPolynomial.card_zeros_le_of_totalDegree_le`,
over a field). -/
theorem card_zeros_le_of_totalDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι F) (hf : f ≠ 0) {D : ℕ} (hd : f.totalDegree ≤ D) :
    #{x : ι → F | MvPolynomial.eval x f = 0} ≤ D * Fintype.card F ^ (Fintype.card ι - 1) := by
  set e := Fintype.equivFin ι
  have hg : MvPolynomial.rename (e : ι → Fin (Fintype.card ι)) f ≠ 0 := fun h =>
    hf (MvPolynomial.rename_injective _ e.injective (by simpa using h))
  have hgd : (MvPolynomial.rename (e : ι → Fin (Fintype.card ι)) f).totalDegree ≤ D :=
    le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
  refine le_trans (le_of_eq ?_) (card_zeros_le_of_totalDegree_le_fin _ hg hgd)
  refine Finset.card_nbij' (fun x => x ∘ e.symm) (fun y => y ∘ e) ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp_all [MvPolynomial.eval_rename, Function.comp_assoc]

end LeanVM.Protocol.Hotwire
