import Lvm6KMultiShapeB
import LvmE2VSample
import LvmMcaUd

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Ud
open Lvm.E2V Polynomial Finset
open scoped ENNReal

private theorem along_add (j a b : ℕ) :
    keccakAlong (keccakAlong j a) b = keccakAlong j ((a+b)%5) := by
  unfold keccakAlong
  dsimp only
  have hd : (64 * ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5) := by omega
  have hz : (64 * ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  rw [hd, hz]
  congr 2
  omega

private theorem along_zero (j : ℕ) : keccakAlong j 0 = j := by
  unfold keccakAlong
  dsimp only
  omega

/-- The first backward layer consumes two independently weighted five-column tables. -/
def crossBit (y z : ℕ → Bool) (j : ℕ) : Bool :=
  y j ^^ (!(y (keccakAlong j 1)) && z (keccakAlong j 2))

private theorem undo_row (a b c d e : Bool) :
    let p := a ^^ (!b && c)
    let q := b ^^ (!c && d)
    let r := c ^^ (!d && e)
    let s := d ^^ (!e && a)
    let t := e ^^ (!a && b)
    (p ^^ (!q && (r ^^ (!s && t)))) = a := by
  decide +revert

/-- At Boolean rows the second table is another forward chi of the output. -/
theorem cross_chi (b : ℕ → Bool) (j : ℕ) :
    crossBit (chiB b) (chiB (chiB b)) j = b j := by
  unfold crossBit chiB
  simp only [along_add, Nat.reduceAdd, Nat.reduceMod, along_zero]
  exact undo_row _ _ _ _ _

private theorem redo_row (a b c d e : Bool) :
    let p := a ^^ (!b && (c ^^ (!d && e)))
    let q := b ^^ (!c && (d ^^ (!e && a)))
    let r := c ^^ (!d && (e ^^ (!a && b)))
    (p ^^ (!q && r)) = a := by
  decide +revert

theorem chi_cross (b : ℕ → Bool) (j : ℕ) :
    chiB (crossBit b (chiB b)) j = b j := by
  unfold crossBit chiB
  simp only [along_add, Nat.reduceAdd, Nat.reduceMod, along_zero]
  exact redo_row _ _ _ _ _

section Tables
variable {F : Type} [Field F]

/-- Row weights absorbed into the 1,600 products of the cross layer. -/
def crossA (y : ℕ → F) (s : ℕ) : F :=
  if s < 1600 then y (keccakAlong s 1) else if s = 1600 then 1 else 0

def crossB (w y z : ℕ → F) (s : ℕ) : F :=
  if s < 1600 then w s * z (keccakAlong s 2)
  else if s = 1600 then ∑ j ∈ range 1600, w j * (y j + z (keccakAlong j 2))
  else 0

theorem cross_sum (w y z : ℕ → F) :
    ∑ s ∈ range 2048, crossA y s * crossB w y z s =
    ∑ j ∈ range 1600, w j * (y j + (1+y (keccakAlong j 1))*z (keccakAlong j 2)) := by
  rw [show 2048 = 1601 + 447 by decide, sum_range_add, sum_range_succ]
  have pad (i : ℕ) : crossA y (1601+i) = 0 := by
    simp [crossA, show ¬1601+i < 1600 by omega, show 1601+i ≠ 1600 by omega]
  simp only [pad, zero_mul, sum_const_zero, add_zero]
  simp only [crossA, crossB, lt_irrefl, ite_false, ite_true, one_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [ite_eq_left (mem_range.mp hj)]
  ring

/-- The cross table on Boolean sources agrees with the backward layer over the deployed binary field. -/
theorem cross_sum_bits [CharP F 2] (w : ℕ → F) (y z : ℕ → Bool) :
    ∑ s ∈ range 2048, crossA (fun j ↦ bitF (y j)) s *
        crossB w (fun j ↦ bitF (y j)) (fun j ↦ bitF (z j)) s =
    ∑ j ∈ range 1600, w j * bitF (crossBit y z j) := by
  rw [cross_sum]
  simp only [crossBit, bitF_xor, bitF_and, bitF_not]

/-- Coefficients are indexed by a fixed length, including any trailing zero pivots. -/
noncomputable def pivotPoly {n : ℕ} (h : F) (a : Fin n → F) : F[X] :=
  polyOf (Fin.cons h a)

private theorem pivot_degree {n : ℕ} (h : F) (a : Fin n → F) : (pivotPoly h a).natDegree ≤ n := by
  unfold pivotPoly polyOf
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem pivot_eval {n : ℕ} (h : F) (a : Fin n → F) (x : F) :
    (pivotPoly h a).eval x = h + ∑ i, a i * x ^ (i.val + 1) := by
  rw [pivotPoly, eval_polyOf, Fin.sum_univ_succ]
  simp

/-- If the residual agrees, a false combined value gives distinct pivot polynomials. -/
theorem pivot_ne {n : ℕ} (a b m : Fin n → F) (h total residual : F)
    (bad : total ≠ (∑ i, a i * b i) + residual) (carry : total - h = residual) :
    pivotPoly h m ≠ pivotPoly (∑ i, m i * b i) a := by
  intro eq
  have coeff (i : Fin (n+1)) := congrArg (fun p : F[X] ↦ p.coeff i) eq
  simp only [pivotPoly, coeff_polyOf] at coeff
  have same : m = a := funext fun i ↦ coeff i.succ
  have host : h = ∑ i, m i * b i := coeff 0
  rw [same] at host
  apply bad
  rw [← host, ← carry]
  ring

end Tables

theorem pivot_escape {g n : ℕ} (hg : g ≤ 64) (a b m : Fin n → E2) (h total residual : E2)
    (bad : total ≠ (∑ i, a i * b i) + residual) (carry : total - h = residual) :
    avgE (fun c ↦ indE (powOK g c ∧
      h + ∑ i, m i * (e2OfE c) ^ (i.val+1) =
      (∑ i, m i*b i) + ∑ i, a i * (e2OfE c) ^ (i.val+1))) ≤ errG g n := by
  simpa only [pivot_eval] using sampleG_escape hg (pivot_ne a b m h total residual bad carry)
    (pivot_degree h m) (pivot_degree _ a)

/-- The transition keeps a split rider as an obligation. If its claimed residual is
false, both exit conditions cannot hold; if it is true, the pivot bounds escape. -/
theorem pivot_transfer {g n : ℕ} (hg : g ≤ 64) (a b m : Fin n → E2)
    (h total residual : E2) (bad : total ≠ (∑ i, a i * b i) + residual) :
    avgE (fun c ↦ indE (powOK g c ∧ total - h = residual ∧
      h + ∑ i, m i * (e2OfE c) ^ (i.val+1) =
      (∑ i, m i*b i) + ∑ i, a i * (e2OfE c) ^ (i.val+1))) ≤ errG g n := by
  by_cases carry : total - h = residual
  · simpa only [carry, true_and] using pivot_escape hg a b m h total residual bad carry
  · simp [carry, indE, avgE]

/-- A continuing rider can remain in the constant term of the next aggregate. Its true
value and the two tables are fixed for the candidate witness before sampling. -/
theorem pivot_aggregate {g n : ℕ} (hg : g ≤ 64) (a b m : Fin n → E2)
    (total rider : E2) (bad : total ≠ (∑ i, a i*b i) + rider) :
    avgE (fun c ↦ indE (powOK g c ∧
      total + ∑ i, m i * (e2OfE c) ^ (i.val+1) =
      ((∑ i, m i*b i) + rider) + ∑ i, a i * (e2OfE c) ^ (i.val+1))) ≤ errG g n := by
  have mismatch : total - rider ≠ (∑ i, a i*b i) + 0 := by
    intro eq
    apply bad
    exact sub_eq_iff_eq_add.mp (by simpa using eq)
  have carry : total - rider - (total - rider) = 0 := sub_self _
  have bound := pivot_escape hg a b m (total-rider) (total-rider) 0 mismatch carry
  convert bound using 3
  apply congrArg indE
  apply propext
  apply and_congr_right
  intro _
  constructor <;> intro eq <;> linear_combination eq

/-- At the next layer each source contributes its part of one aggregate claim.
The verifier already fixed the messages when it sampled the pivot challenge. -/
theorem regroup_sources {F : Type} [Field F] {n : ℕ} (m : Fin n → F)
    (a₀ a₁ b₀ b₁ : Fin n → F) (x : F) :
    (∑ i, m i * (b₀ i + b₁ i)) + (∑ i, (a₀ i + a₁ i) * x ^ (i.val+1)) =
      (∑ i, (m i * b₀ i + a₀ i * x ^ (i.val+1))) +
      (∑ i, (m i * b₁ i + a₁ i * x ^ (i.val+1))) := by
  simp only [mul_add, add_mul, sum_add_distrib]
  ring

end Lvm6.KBB.Four
