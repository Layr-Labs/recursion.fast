-- Hunt 27 (RF6): the logarithmic Frobenius switch at `K = GF(2^64)`, `E2 = GF(2^128)`.
-- Frobenius on `E2`, the trace-dual basis `tau64` of the polynomial basis of `K`, the master identity
-- (a bit-linear functional of the stack as 64 conjugate stack functionals), Frobenius bundles with their
-- merge and halving steps (one challenge each), and the scalar functions the verifier computes.
import Lvm6DupB
import Lvm6VTwR
import LvmE2VSample

/-!
# The Frobenius bundle at `K = GF(2^64)`

`φ(v) = v²` on `E2`, `ψ = φ⁻¹`. For `a : K`, `bit_z(a) = Σ_{k<64} φ^k(τ_z·a) = Σ_{k<64} ψ^k(τ_z·a)` with `τ` the
trace-dual basis of `1, x, …, x^63` (`bitE_eq_tr64`, `bitE_eq_trInv64`).

* `frobE2`, `invFrobE2` and their ring-hom lemmas; `frobFE2`, `invFrobFE2` (the compiled twins).
* `tau64FK`, `tau64E2`, `tr64_tau_ringW` (duality), `bitE_eq_tr64`.
* `master64`: `Σ_x Σ_z u(x, z)·bit_z(q x) = Σ_{k<64} ψ^k(⟨C_k, q⟩)`, `C_k(x) = Σ_z τ_z·φ^k(u(x, z))`.
* `FrobB` (a bundle: `n` weights and a value; `Holds`: `Σ_{k<n} ψ^k(⟨C_k, q⟩) = c`), `FrobB.merge`,
  `FrobB.halve`, `FrobB.halves`, `FrobB.push` (through `Dup.pushR`), `FrobB.claim`; completeness
  (`merge_holds`, `halve_holds`), the escapes of one challenge (`merge_escape`, `halve_escape`: `errG g 1`),
  multi-affinity, and the closed form of six halvings (`halves_C0`: `C_fin = Σ_k cfL λ k · C_k`).
* `sliceB`: the bundle of a weighted slice claim `Σ_z w_z·s_z = v` at a point (`sliceB_holds_iff`).
* Compiled scalars: `frobPowsF`, `dotKF`, `upsTF`/`upsF`, `cfListF`, `valFoldF`, each with its `toE2` lemma.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm6.FrobK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm Lvm.E2V Lvm6 Lvm6.Ring Lvm6.V
open Polynomial Finset
open scoped ENNReal

/-! ## Frobenius on `E2` -/

/-- Frobenius `x ↦ x^(2^k)` on `E2` (`φ^k`). -/
def frobE2 (k : ℕ) (x : E2) : E2 := x ^ 2 ^ k

/-- Inverse Frobenius `x ↦ x^(2^((128 - k % 128) % 128))` on `E2` (`ψ^k`). -/
def invFrobE2 (k : ℕ) (x : E2) : E2 := x ^ 2 ^ ((128 - k % 128) % 128)

/-- Repeated squaring `x^(2^k)` in `FE2`. -/
def frobFE2 : ℕ → FE2 → FE2
  | 0, x => x
  | k + 1, x => frobFE2 k (FE2.sq x)

/-- Inverse Frobenius in `FE2`. -/
@[inline] def invFrobFE2 (k : ℕ) (x : FE2) : FE2 :=
  frobFE2 ((128 - k % 128) % 128) x

theorem toE2_frobFE2 : ∀ (k : ℕ) (x : FE2), FE2.toE2 (frobFE2 k x) = frobE2 k (FE2.toE2 x)
  | 0, x => by simp [frobFE2, frobE2]
  | k + 1, x => by
    rw [frobFE2, toE2_frobFE2 k (FE2.sq x), FE2.toE2_sq, frobE2, frobE2, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]

theorem toE2_invFrobFE2 (k : ℕ) (x : FE2) : FE2.toE2 (invFrobFE2 k x) = invFrobE2 k (FE2.toE2 x) :=
  toE2_frobFE2 _ x

theorem frobE2_zero_idx (x : E2) : frobE2 0 x = x := by simp [frobE2]
theorem invFrobE2_zero_idx (x : E2) : invFrobE2 0 x = x := by simp [invFrobE2]

theorem frobE2_zero (k : ℕ) : frobE2 k 0 = 0 := zero_pow (Nat.ne_of_gt (Nat.two_pow_pos k))
theorem frobE2_one (k : ℕ) : frobE2 k 1 = 1 := one_pow _
theorem frobE2_add (k : ℕ) (a b : E2) : frobE2 k (a + b) = frobE2 k a + frobE2 k b := by
  unfold frobE2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sq, sq, sq]
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    linear_combination (a ^ 2 ^ k * b ^ 2 ^ k) * h2
theorem frobE2_mul (k : ℕ) (a b : E2) : frobE2 k (a * b) = frobE2 k a * frobE2 k b := mul_pow _ _ _
theorem frobE2_sum {ι : Type*} (s : Finset ι) (f : ι → E2) (k : ℕ) :
    frobE2 k (∑ i ∈ s, f i) = ∑ i ∈ s, frobE2 k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobE2_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, frobE2_add, ih, Finset.sum_insert ha]

theorem invFrobE2_zero (k : ℕ) : invFrobE2 k 0 = 0 := frobE2_zero _
theorem invFrobE2_one (k : ℕ) : invFrobE2 k 1 = 1 := frobE2_one _
theorem invFrobE2_add (k : ℕ) (a b : E2) : invFrobE2 k (a + b) = invFrobE2 k a + invFrobE2 k b := frobE2_add _ _ _
theorem invFrobE2_mul (k : ℕ) (a b : E2) : invFrobE2 k (a * b) = invFrobE2 k a * invFrobE2 k b := frobE2_mul _ _ _
theorem invFrobE2_sum {ι : Type*} (s : Finset ι) (f : ι → E2) (k : ℕ) :
    invFrobE2 k (∑ i ∈ s, f i) = ∑ i ∈ s, invFrobE2 k (f i) := frobE2_sum s f _

/-- `φ^128 = id` on `E2`. -/
theorem frobE2_128 (x : E2) : x ^ 2 ^ 128 = x := by
  have h := FiniteField.pow_card x
  rwa [card_E2] at h

private theorem pow_two_pow_128_mul (m : ℕ) (x : E2) : x ^ 2 ^ (128 * m) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, frobE2_128]

theorem frobE2_invFrobE2 (k : ℕ) (x : E2) : frobE2 k (invFrobE2 k x) = x := by
  unfold frobE2 invFrobE2
  rw [← pow_mul, ← pow_add]
  have hd : 128 ∣ ((128 - k % 128) % 128 + k) := by omega
  obtain ⟨m, hm⟩ := hd
  rw [hm]
  exact pow_two_pow_128_mul m x

theorem invFrobE2_frobE2 (k : ℕ) (x : E2) : invFrobE2 k (frobE2 k x) = x := by
  unfold frobE2 invFrobE2
  rw [← pow_mul, ← pow_add, add_comm]
  have hd : 128 ∣ ((128 - k % 128) % 128 + k) := by omega
  obtain ⟨m, hm⟩ := hd
  rw [hm]
  exact pow_two_pow_128_mul m x

theorem frobE2_injective (k : ℕ) : Function.Injective (frobE2 k) :=
  Function.LeftInverse.injective (invFrobE2_frobE2 k)

/-- `φ^j ∘ φ^k = φ^(k + j)`. -/
theorem frobE2_frobE2 (j k : ℕ) (x : E2) : frobE2 j (frobE2 k x) = frobE2 (k + j) x := by
  unfold frobE2
  rw [← pow_mul, ← pow_add]

/-- `φ^(k+1)(x) = φ^k(x²)`. -/
theorem frobE2_succ_sq (k : ℕ) (x : E2) : frobE2 (k + 1) x = frobE2 k (x * x) := by
  unfold frobE2
  rw [← sq, ← pow_mul, ← pow_succ']

/-- `ψ^(j + k) = ψ^j ∘ ψ^k`. -/
theorem invFrobE2_add_idx (j k : ℕ) (x : E2) : invFrobE2 (j + k) x = invFrobE2 j (invFrobE2 k x) := by
  apply frobE2_injective (j + k)
  rw [frobE2_invFrobE2, ← frobE2_frobE2 k j, frobE2_invFrobE2, frobE2_invFrobE2]

/-- **`ψ^k(φ^k(λ)·x) = λ·ψ^k(x)`**: the identity behind `merge` and `halve`. -/
theorem invFrobE2_frob_mul (k : ℕ) (lam x : E2) : invFrobE2 k (frobE2 k lam * x) = lam * invFrobE2 k x := by
  rw [invFrobE2_mul, invFrobE2_frobE2]

theorem frobE2_bit (k : ℕ) (b : Prop) [Decidable b] : frobE2 k (if b then (1 : E2) else 0) = if b then 1 else 0 := by
  split_ifs <;> simp [frobE2_zero, frobE2_one]

theorem invFrobE2_bit (k : ℕ) (b : Prop) [Decidable b] :
    invFrobE2 k (if b then (1 : E2) else 0) = if b then 1 else 0 := frobE2_bit _ b

theorem frobE2_def (k : ℕ) (x : E2) : frobE2 k x = x ^ 2 ^ k := rfl
theorem invFrobE2_def (k : ℕ) (x : E2) : invFrobE2 k x = x ^ 2 ^ ((128 - k % 128) % 128) := rfl

-- In the rest of this module `frobE2` and `invFrobE2` are not unfolded by unification (use the lemmas above,
-- `frobE2_def`, or `unfold`): a failed unification of two conjugates otherwise unfolds `E2`'s powers and words.
attribute [local irreducible] frobE2 invFrobE2

/-- `φ^64 = id` on `K ⊂ E2`. -/
theorem frobE2_64_ofK2 (a : K) : frobE2 64 (ofK2 a) = ofK2 a := by
  unfold frobE2
  rw [← ofK2_pow, K.pow_two_pow_sixtyFour]

/-- Frobenius commutes with `eqPt`. -/
theorem frobE2_eqPt (k : ℕ) : ∀ (a b : List E2),
    frobE2 k (Lvm6.eqPt a b) = Lvm6.eqPt (a.map (frobE2 k)) (b.map (frobE2 k))
  | [], _ => by simp [Lvm6.eqPt, frobE2_one]
  | _ :: _, [] => by simp [Lvm6.eqPt, frobE2_one]
  | r :: a, t :: b => by
    rw [List.map_cons, List.map_cons, Lvm6.eqPt_cons, Lvm6.eqPt_cons, frobE2_mul, frobE2_eqPt k a b,
      frobE2_add, frobE2_mul, frobE2_mul, frobE2_add, frobE2_add, frobE2_one]

/-- A cube point is fixed by Frobenius. -/
theorem map_frobE2_boolPt (k M x : ℕ) : (Lvm6.boolPt M x).map (frobE2 k) = Lvm6.boolPt M x := by
  unfold Lvm6.boolPt
  rw [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  exact frobE2_bit k _

/-- On `K ⊂ E2`, `ψ^k = φ^(64 - k)` (`k ≤ 64`). -/
theorem invFrobE2_ofK2 (a : K) {k : ℕ} (hk : k ≤ 64) : invFrobE2 k (ofK2 a) = frobE2 (64 - k) (ofK2 a) := by
  apply frobE2_injective k
  rw [frobE2_invFrobE2, frobE2_frobE2, Nat.sub_add_cancel hk, frobE2_64_ofK2]

/-- On `K`, `Σ_{k<64} ψ^k = Σ_{k<64} φ^k` (the trace of `K` over `F_2`). -/
theorem sum_invFrob_ofK2 (a : K) :
    ∑ k ∈ range 64, invFrobE2 k (ofK2 a) = ∑ k ∈ range 64, frobE2 k (ofK2 a) := by
  have e1 : ∑ k ∈ range 64, invFrobE2 k (ofK2 a) =
      ∑ k ∈ range 63, invFrobE2 (k + 1) (ofK2 a) + invFrobE2 0 (ofK2 a) :=
    Finset.sum_range_succ' (fun k ↦ invFrobE2 k (ofK2 a)) 63
  have e2 : ∑ k ∈ range 64, frobE2 k (ofK2 a) =
      ∑ k ∈ range 63, frobE2 (k + 1) (ofK2 a) + frobE2 0 (ofK2 a) :=
    Finset.sum_range_succ' (fun k ↦ frobE2 k (ofK2 a)) 63
  have e3 : ∑ k ∈ range 63, invFrobE2 (k + 1) (ofK2 a) = ∑ k ∈ range 63, frobE2 (63 - 1 - k + 1) (ofK2 a) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have h64 : 64 - (j + 1) = 63 - 1 - j + 1 := by omega
      exact (invFrobE2_ofK2 a (by omega)).trans (congrArg (fun n ↦ frobE2 n (ofK2 a)) h64)
  have e4 : ∑ k ∈ range 63, frobE2 (63 - 1 - k + 1) (ofK2 a) = ∑ k ∈ range 63, frobE2 (k + 1) (ofK2 a) :=
    Finset.sum_range_reflect (fun j ↦ frobE2 (j + 1) (ofK2 a)) 63
  have e5 : invFrobE2 0 (ofK2 a) = frobE2 0 (ofK2 a) := (invFrobE2_zero_idx _).trans (frobE2_zero_idx _).symm
  exact e1.trans ((congrArg₂ (· + ·) (e3.trans e4) e5).trans e2.symm)

/-! ## The trace-dual basis `tau64` of `1, x, …, x^63` in `K` -/

/-- Trace-dual basis of the polynomial basis of `K`: `Tr_{K/F_2}(tau64FK[z] · x^{z'}) = δ_{z, z'}`. -/
def tau64FK : Array FK := #[
  ⟨0x2aaaaaaaaaaaaaa9⟩, ⟨0xbffffffffffffff0⟩, ⟨0x5ffffffffffffff8⟩, ⟨0x0555555555555555⟩,
  ⟨0xa80000000000000e⟩, ⟨0x5400000000000007⟩, ⟨0xaa0000000000000e⟩, ⟨0x5500000000000007⟩,
  ⟨0xaa8000000000000e⟩, ⟨0x5540000000000007⟩, ⟨0xaaa000000000000e⟩, ⟨0x5550000000000007⟩,
  ⟨0xaaa800000000000e⟩, ⟨0x5554000000000007⟩, ⟨0xaaaa00000000000e⟩, ⟨0x5555000000000007⟩,
  ⟨0xaaaa80000000000e⟩, ⟨0x5555400000000007⟩, ⟨0xaaaaa0000000000e⟩, ⟨0x5555500000000007⟩,
  ⟨0xaaaaa8000000000e⟩, ⟨0x5555540000000007⟩, ⟨0xaaaaaa000000000e⟩, ⟨0x5555550000000007⟩,
  ⟨0xaaaaaa800000000e⟩, ⟨0x5555554000000007⟩, ⟨0xaaaaaaa00000000e⟩, ⟨0x5555555000000007⟩,
  ⟨0xaaaaaaa80000000e⟩, ⟨0x5555555400000007⟩, ⟨0xaaaaaaaa0000000e⟩, ⟨0x5555555500000007⟩,
  ⟨0xaaaaaaaa8000000e⟩, ⟨0x5555555540000007⟩, ⟨0xaaaaaaaaa000000e⟩, ⟨0x5555555550000007⟩,
  ⟨0xaaaaaaaaa800000e⟩, ⟨0x5555555554000007⟩, ⟨0xaaaaaaaaaa00000e⟩, ⟨0x5555555555000007⟩,
  ⟨0xaaaaaaaaaa80000e⟩, ⟨0x5555555555400007⟩, ⟨0xaaaaaaaaaaa0000e⟩, ⟨0x5555555555500007⟩,
  ⟨0xaaaaaaaaaaa8000e⟩, ⟨0x5555555555540007⟩, ⟨0xaaaaaaaaaaaa000e⟩, ⟨0x5555555555550007⟩,
  ⟨0xaaaaaaaaaaaa800e⟩, ⟨0x5555555555554007⟩, ⟨0xaaaaaaaaaaaaa00e⟩, ⟨0x5555555555555007⟩,
  ⟨0xaaaaaaaaaaaaa80e⟩, ⟨0x5555555555555407⟩, ⟨0xaaaaaaaaaaaaaa0e⟩, ⟨0x5555555555555507⟩,
  ⟨0xaaaaaaaaaaaaaa8e⟩, ⟨0x5555555555555547⟩, ⟨0xaaaaaaaaaaaaaaae⟩, ⟨0x5555555555555557⟩,
  ⟨0xaaaaaaaaaaaaaaa6⟩, ⟨0x5555555555555553⟩, ⟨0xaaaaaaaaaaaaaaa4⟩, ⟨0x5555555555555552⟩
]

/-- `x^m`, `m < 64`. -/
private def gPows64FK : Array FK := #[
  ⟨0x0000000000000001⟩, ⟨0x0000000000000002⟩, ⟨0x0000000000000004⟩, ⟨0x0000000000000008⟩,
  ⟨0x0000000000000010⟩, ⟨0x0000000000000020⟩, ⟨0x0000000000000040⟩, ⟨0x0000000000000080⟩,
  ⟨0x0000000000000100⟩, ⟨0x0000000000000200⟩, ⟨0x0000000000000400⟩, ⟨0x0000000000000800⟩,
  ⟨0x0000000000001000⟩, ⟨0x0000000000002000⟩, ⟨0x0000000000004000⟩, ⟨0x0000000000008000⟩,
  ⟨0x0000000000010000⟩, ⟨0x0000000000020000⟩, ⟨0x0000000000040000⟩, ⟨0x0000000000080000⟩,
  ⟨0x0000000000100000⟩, ⟨0x0000000000200000⟩, ⟨0x0000000000400000⟩, ⟨0x0000000000800000⟩,
  ⟨0x0000000001000000⟩, ⟨0x0000000002000000⟩, ⟨0x0000000004000000⟩, ⟨0x0000000008000000⟩,
  ⟨0x0000000010000000⟩, ⟨0x0000000020000000⟩, ⟨0x0000000040000000⟩, ⟨0x0000000080000000⟩,
  ⟨0x0000000100000000⟩, ⟨0x0000000200000000⟩, ⟨0x0000000400000000⟩, ⟨0x0000000800000000⟩,
  ⟨0x0000001000000000⟩, ⟨0x0000002000000000⟩, ⟨0x0000004000000000⟩, ⟨0x0000008000000000⟩,
  ⟨0x0000010000000000⟩, ⟨0x0000020000000000⟩, ⟨0x0000040000000000⟩, ⟨0x0000080000000000⟩,
  ⟨0x0000100000000000⟩, ⟨0x0000200000000000⟩, ⟨0x0000400000000000⟩, ⟨0x0000800000000000⟩,
  ⟨0x0001000000000000⟩, ⟨0x0002000000000000⟩, ⟨0x0004000000000000⟩, ⟨0x0008000000000000⟩,
  ⟨0x0010000000000000⟩, ⟨0x0020000000000000⟩, ⟨0x0040000000000000⟩, ⟨0x0080000000000000⟩,
  ⟨0x0100000000000000⟩, ⟨0x0200000000000000⟩, ⟨0x0400000000000000⟩, ⟨0x0800000000000000⟩,
  ⟨0x1000000000000000⟩, ⟨0x2000000000000000⟩, ⟨0x4000000000000000⟩, ⟨0x8000000000000000⟩
]

/-- Artin–Schreier witnesses: `w_m² + w_m = x^m + Tr(x^m)·x^61`. -/
private def asW64FK : Array FK := #[
  ⟨0x19c9369f278adc02⟩, ⟨0x84b2b22ab2383ee4⟩, ⟨0x84b2b22ab2383ee6⟩, ⟨0x9d7b84b495b3e3f6⟩,
  ⟨0x84b2b22ab2383ee2⟩, ⟨0x37c470b49213f790⟩, ⟨0x9d7b84b495b3e3fe⟩, ⟨0x0001000a0105137c⟩,
  ⟨0x84b2b22ab2383ef2⟩, ⟨0x368e964a8edce1fc⟩, ⟨0x37c470b49213f7b0⟩, ⟨0x19c9368e278fdf4c⟩,
  ⟨0x9d7b84b495b3e3be⟩, ⟨0x2e4da23cbc7d4570⟩, ⟨0x0001000a010513fc⟩, ⟨0x84f35772bac24232⟩,
  ⟨0x84b2b22ab2383ff2⟩, ⟨0x37c570ba9314e4fc⟩, ⟨0x368e964a8edce3fc⟩, ⟨0xb377c390213cdb0e⟩,
  ⟨0x37c470b49213f3b0⟩, ⟨0x85ed5a3aa99c24f2⟩, ⟨0x19c9368e278fd74c⟩, ⟨0xaabff0000780000e⟩,
  ⟨0x9d7b84b495b3f3be⟩, ⟨0x84b6b3dab03038f2⟩, ⟨0x2e4da23cbc7d6570⟩, ⟨0x000511ea03494ffc⟩,
  ⟨0x0001000a010553fc⟩, ⟨0xae0c0220343c6c0e⟩, ⟨0x84f35772bac2c232⟩, ⟨0x800000008000000e⟩,
  ⟨0x84b2b22ab2393ff2⟩, ⟨0xb376c29c202bc97e⟩, ⟨0x37c570ba9316e4fc⟩, ⟨0x9c3062488879e6ce⟩,
  ⟨0x368e964a8ed8e3fc⟩, ⟨0x0041e42c08e47e70⟩, ⟨0xb377c3902134db0e⟩, ⟨0x85b9b108a60f56ce⟩,
  ⟨0x37c470b49203f3b0⟩, ⟨0x19dd3b6e21f3cb4c⟩, ⟨0x85ed5a3aa9bc24f2⟩, ⟨0x198ddf682c428ac0⟩,
  ⟨0x19c9368e27cfd74c⟩, ⟨0x04b7c68431ca84b0⟩, ⟨0xaabff0000700000e⟩, ⟨0x8040655489ffefbe⟩,
  ⟨0x9d7b84b494b3f3be⟩, ⟨0x18c1354e32bfa74c⟩, ⟨0x84b6b3dab23038f2⟩, ⟨0xaaf613cc0f74627e⟩,
  ⟨0x2e4da23cb87d6570⟩, ⟨0x3248b3d6b3342a8c⟩, ⟨0x000511ea0b494ffc⟩, ⟨0xb60813c00e70700e⟩,
  ⟨0x0001000a110553fc⟩, ⟨0x1e0d022a05393ffc⟩, ⟨0xae0c0220143c6c0e⟩, ⟨0x0e0c0220143c6c00⟩,
  ⟨0x84f35772fac2c232⟩, ⟨0x0000000000000000⟩, ⟨0x800000000000000e⟩, ⟨0xc041e55948fbfdce⟩
]

/-- Bit `n` is `Tr(x^n)`, `n < 127`: the traces of the powers of `x` (`{61, 63, 121, 122, 123, 125, 126}`). -/
private def tr127Mask : ℕ := 0x6e00000000000000a000000000000000

/-- `x^61`, an element of trace 1. -/
private def uTrFK : FK := ⟨0x2000000000000000⟩

/-- `tau64` in `FE2`. -/
@[inline] def tau64FE2 (z : ℕ) : FE2 := FE2.ofK (tau64FK.getD z 0)

/-- `tau64` in `E2`. -/
noncomputable def tau64E2 (z : ℕ) : E2 := ofK2 (tau64FK.getD z 0).toBF64

theorem toE2_tau64FE2 (z : ℕ) : FE2.toE2 (tau64FE2 z) = tau64E2 z := by
  apply QuadraticAlgebra.ext <;> rfl

/-! ### The checks (pure words; `decide +kernel`) -/

private def tr64Pair (x : FK) : FK × FK :=
  (List.range 64).foldl (fun (acc : FK × FK) _ ↦ (acc.1 + acc.2, FK.sq acc.2)) (0, x)

/-- `Tr(x^61) = 1` (64 squarings). -/
private theorem tr64Pair_u_ok : tr64Pair uTrFK = (1, uTrFK) := by decide +kernel

private def gPowsCheck : Bool :=
  (gPows64FK.getD 0 0 == 1) &&
  (List.range 63).all fun j ↦ gPows64FK.getD (j + 1) 0 == gPows64FK.getD j 0 * FK.x

private theorem gPowsCheck_ok : gPowsCheck = true := by decide +kernel

/-- `w_m² + w_m = x^m + Tr(x^m)·x^61`, `m < 64`. -/
private def asCheck : Bool :=
  (List.range 64).all fun m ↦
    FK.sq (asW64FK.getD m 0) + asW64FK.getD m 0 ==
      gPows64FK.getD m 0 + (if tr127Mask.testBit m then uTrFK else 0)

private theorem asCheck_ok : asCheck = true := by decide +kernel

/-- `x^64 = 1 + x + x^3 + x^4`. -/
private def x64Check : Bool :=
  gPows64FK.getD 63 0 * FK.x ==
    gPows64FK.getD 0 0 + gPows64FK.getD 1 0 + gPows64FK.getD 3 0 + gPows64FK.getD 4 0

private theorem x64Check_ok : x64Check = true := by decide +kernel

/-- The traces of `x^(64+t)` from the reduction polynomial, `t < 63`. -/
private def trRecCheck : Bool :=
  (List.range 63).all fun t ↦
    Bool.xor (Bool.xor (Bool.xor (tr127Mask.testBit t) (tr127Mask.testBit (t + 1))) (tr127Mask.testBit (t + 3)))
      (tr127Mask.testBit (t + 4)) == tr127Mask.testBit (64 + t)

private theorem trRecCheck_ok : trRecCheck = true := by decide +kernel

/-- Row `a` of `tau · Gram`: the XOR of the Gram rows `tr127Mask >>> m` over the bits `m` of `a`. -/
private def rowFold (a : ℕ) : ℕ :=
  (List.range 64).foldl (fun acc m ↦ if a.testBit m then acc ^^^ (tr127Mask >>> m) else acc) 0

/-- `tau · Gram = I` (64 rows of 64 word XORs). -/
private def dualCheck : Bool :=
  (List.range 64).all fun b ↦ rowFold (tau64FK.getD b 0).val.toNat % 2 ^ 64 == 2 ^ b

private theorem dualCheck_ok : dualCheck = true := by decide +kernel

/-! ### From the checks to the duality -/

private theorem gPows64FK_toBF64 : ∀ j < 64, (gPows64FK.getD j 0).toBF64 = g ^ j
  | 0, _ => by
    have h0 := (Bool.and_eq_true _ _).mp gPowsCheck_ok |>.1
    rw [beq_iff_eq.mp h0, FK.toBF64_one, pow_zero]
  | j + 1, hj => by
    have hrec := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp gPowsCheck_ok).2 j (List.mem_range.mpr (by omega))
    rw [beq_iff_eq.mp hrec, FK.toBF64_mul, gPows64FK_toBF64 j (by omega), pow_succ]
    rfl

private theorem tr64Pair_toBF64 (x : FK) :
    (tr64Pair x).1.toBF64 = ∑ k ∈ range 64, x.toBF64 ^ 2 ^ k ∧
    (tr64Pair x).2.toBF64 = x.toBF64 ^ 2 ^ 64 := by
  have hgo : ∀ (n : ℕ) (a w : FK),
      let r := (List.range n).foldl (fun (acc : FK × FK) _ ↦ (acc.1 + acc.2, FK.sq acc.2)) (a, w)
      r.1.toBF64 = a.toBF64 + ∑ k ∈ range n, w.toBF64 ^ 2 ^ k ∧
      r.2.toBF64 = w.toBF64 ^ 2 ^ n := by
    intro n
    induction n with
    | zero => intro a w; simp
    | succ n ih =>
      intro a w
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      obtain ⟨h1, h2⟩ := ih (a + w) (FK.sq w)
      refine ⟨?_, ?_⟩
      · rw [h1, FK.toBF64_add, FK.toBF64_sq, Finset.sum_range_succ']
        simp only [pow_zero, pow_one, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]
        ring
      · rw [h2, FK.toBF64_sq, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]
  obtain ⟨h1, h2⟩ := hgo 64 0 x
  rw [FK.toBF64_zero, zero_add] at h1
  exact ⟨h1, h2⟩

private theorem tr64_u_eq_one : ∑ k ∈ range 64, frobE2 k (ofK2 uTrFK.toBF64) = 1 := by
  have h1 := congrArg (fun p : FK × FK ↦ ofK2 p.1.toBF64) tr64Pair_u_ok
  dsimp only at h1
  rw [(tr64Pair_toBF64 uTrFK).1, FK.toBF64_one] at h1
  simp only [ofK2, map_one, map_sum, map_pow] at h1
  simpa only [frobE2, ofK2] using h1

private theorem tr64_sq_add_self {w : E2} (hw : frobE2 64 w = w) :
    ∑ k ∈ range 64, frobE2 k (w ^ 2 + w) = 0 := by
  have hterm : ∀ k : ℕ, frobE2 k (w ^ 2 + w) = frobE2 (k + 1) w + frobE2 k w := by
    intro k
    rw [frobE2_add]
    congr 1
    unfold frobE2
    rw [← pow_mul, mul_comm 2, ← pow_succ]
  have hsum : ∀ n : ℕ, ∑ k ∈ range n, frobE2 k (w ^ 2 + w) = frobE2 n w + w := by
    intro n
    induction n with
    | zero => simp [frobE2, CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm n]
      have h2 : frobE2 n w + frobE2 n w = 0 := CharTwo.add_self_eq_zero _
      linear_combination h2
  rw [hsum 64, hw, CharTwo.add_self_eq_zero]

/-- `Tr(x^m)`, `m < 64`, from the Artin–Schreier witnesses. -/
private theorem tr64_g_pow_lt64 {m : ℕ} (hm : m < 64) :
    ∑ k ∈ range 64, frobE2 k (ofK2 (g ^ m)) = if tr127Mask.testBit m then 1 else 0 := by
  have hck := beq_iff_eq.mp (List.all_eq_true.mp asCheck_ok m (List.mem_range.mpr hm))
  set wFK := asW64FK.getD m 0
  have hE := congrArg (fun a : FK ↦ ofK2 a.toBF64) hck
  rw [FK.toBF64_add, FK.toBF64_sq, ← sq, FK.toBF64_add, gPows64FK_toBF64 m hm] at hE
  simp only [ofK2, map_add] at hE
  rw [map_pow (algebraMap K E2) wFK.toBF64 2] at hE
  have hbit : (algebraMap K E2) (if tr127Mask.testBit m then uTrFK else 0).toBF64 =
      if tr127Mask.testBit m then ofK2 uTrFK.toBF64 else 0 := by
    split_ifs <;> simp [FK.toBF64_zero, ofK2]
  rw [hbit] at hE
  change ofK2 wFK.toBF64 ^ 2 + ofK2 wFK.toBF64 =
      ofK2 (g ^ m) + (if tr127Mask.testBit m then ofK2 uTrFK.toBF64 else 0) at hE
  have hzero : ∑ k ∈ range 64, frobE2 k (ofK2 wFK.toBF64 ^ 2 + ofK2 wFK.toBF64) = 0 :=
    tr64_sq_add_self (frobE2_64_ofK2 _)
  rw [hE] at hzero
  simp only [frobE2_add, Finset.sum_add_distrib] at hzero
  have hrhs : ∑ k ∈ range 64, frobE2 k (if tr127Mask.testBit m then ofK2 uTrFK.toBF64 else 0) =
      if tr127Mask.testBit m then 1 else 0 := by
    split_ifs
    · exact tr64_u_eq_one
    · simp [frobE2_zero]
  rw [hrhs] at hzero
  have h2 : (if tr127Mask.testBit m then (1 : E2) else 0) + (if tr127Mask.testBit m then (1 : E2) else 0) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination hzero - h2

private theorem g_pow64_eq :
    ofK2 (g ^ 64) = ofK2 (g ^ 0) + ofK2 (g ^ 1) + ofK2 (g ^ 3) + ofK2 (g ^ 4) := by
  have hx : FK.toBF64 FK.x = g := rfl
  have h := congrArg FK.toBF64 (beq_iff_eq.mp x64Check_ok)
  rw [FK.toBF64_mul, FK.toBF64_add, FK.toBF64_add, FK.toBF64_add, gPows64FK_toBF64 63 (by norm_num),
    gPows64FK_toBF64 0 (by norm_num), gPows64FK_toBF64 1 (by norm_num), gPows64FK_toBF64 3 (by norm_num),
    gPows64FK_toBF64 4 (by norm_num), hx, ← pow_succ] at h
  rw [show (64 : ℕ) = 63 + 1 from rfl, h]
  simp only [ofK2, map_add]

private theorem bit_xor4 (a b c d : Bool) :
    (if a then (1 : E2) else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) =
      if Bool.xor (Bool.xor (Bool.xor a b) c) d then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [CharTwo.add_self_eq_zero]

/-- `Tr(x^n)`, `n < 127`. -/
private theorem tr64_g_pow : ∀ n < 127,
    ∑ k ∈ range 64, frobE2 k (ofK2 (g ^ n)) = if tr127Mask.testBit n then 1 else 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h64 : n < 64
    · exact tr64_g_pow_lt64 h64
    · obtain ⟨t, rfl⟩ : ∃ t, n = 64 + t := ⟨n - 64, by omega⟩
      have ht : t < 63 := by omega
      have hpow : ofK2 (g ^ (64 + t)) =
          ofK2 (g ^ t) + ofK2 (g ^ (t + 1)) + ofK2 (g ^ (t + 3)) + ofK2 (g ^ (t + 4)) := by
        rw [pow_add, ofK2_mul, g_pow64_eq]
        simp only [add_mul, ← ofK2_mul, ← pow_add]
        simp only [Nat.zero_add, Nat.add_comm 1 t, Nat.add_comm 3 t, Nat.add_comm 4 t]
      rw [hpow]
      simp only [frobE2_add, Finset.sum_add_distrib]
      rw [ih t (by omega) (by omega), ih (t + 1) (by omega) (by omega), ih (t + 3) (by omega) (by omega),
        ih (t + 4) (by omega) (by omega), bit_xor4]
      have hrec := beq_iff_eq.mp (List.all_eq_true.mp trRecCheck_ok t (List.mem_range.mpr ht))
      rw [hrec]

private theorem rowFold_toE2 (a j : ℕ) :
    (if (rowFold a).testBit j then (1 : E2) else 0) =
      ∑ m ∈ range 64, if a.testBit m then (if tr127Mask.testBit (m + j) then (1 : E2) else 0) else 0 := by
  have hgo : ∀ (n : ℕ) (acc : ℕ),
      (if ((List.range n).foldl (fun s m ↦ if a.testBit m then s ^^^ (tr127Mask >>> m) else s) acc).testBit j
          then (1 : E2) else 0) =
        (if acc.testBit j then (1 : E2) else 0) +
          ∑ m ∈ range n, if a.testBit m then (if tr127Mask.testBit (m + j) then (1 : E2) else 0) else 0 := by
    intro n
    induction n with
    | zero => intro acc; rw [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, add_zero]
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
        ← add_assoc, ← ih acc]
      generalize (List.range n).foldl (fun s m ↦ if a.testBit m then s ^^^ (tr127Mask >>> m) else s) acc = s
      by_cases ha : a.testBit n
      · rw [ite_eq_left ha, ite_eq_left ha, Nat.testBit_xor, Nat.testBit_shiftRight]
        generalize s.testBit j = p
        generalize tr127Mask.testBit (n + j) = r
        cases p <;> cases r <;> simp [CharTwo.add_self_eq_zero]
      · rw [ite_eq_right ha, ite_eq_right ha, add_zero]
  have h := hgo 64 0
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h
  exact h

/-- **Duality**: `Tr_{K/F_2}(τ_b · x^j) = δ_{b,j}`. -/
theorem tr64_tau_ringW (b j : Fin 64) :
    ∑ k ∈ range 64, frobE2 k (tau64E2 b.1 * Ring.ringW j) = if b = j then 1 else 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (tau64FK.getD b.1 0).val.toNat := ⟨_, rfl⟩
  have htau : tau64E2 b.1 = ∑ m : Fin 64, Ring.ringW m * (if a.testBit m.1 then (1 : E2) else 0) := by
    unfold tau64E2
    rw [ofK2_eq_sum_bitOf, ha]
    rfl
  have hmul : tau64E2 b.1 * Ring.ringW j =
      ∑ m ∈ range 64, if a.testBit m then ofK2 (g ^ (m + j.1)) else 0 := by
    rw [htau, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun m ↦ if a.testBit m then ofK2 (g ^ (m + j.1)) else 0) 64]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    unfold Ring.ringW
    split_ifs
    · rw [mul_one, ← ofK2_mul, ← pow_add]
    · rw [mul_zero, zero_mul]
  rw [hmul]
  simp only [frobE2_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ range 64,
      ∑ k ∈ range 64, frobE2 k (if a.testBit m then ofK2 (g ^ (m + j.1)) else 0) =
        if a.testBit m then (if tr127Mask.testBit (m + j.1) then (1 : E2) else 0) else 0 := by
    intro m hm
    have hm64 : m < 64 := Finset.mem_range.mp hm
    by_cases hbit : a.testBit m
    · rw [ite_eq_left hbit, ite_eq_left hbit, tr64_g_pow (m + j.1) (by omega)]
    · rw [ite_eq_right hbit, ite_eq_right hbit]; simp [frobE2_zero]
  rw [Finset.sum_congr rfl hterm, ← rowFold_toE2]
  have hck : rowFold a % 2 ^ 64 = 2 ^ b.1 := by
    rw [ha]
    exact beq_iff_eq.mp (List.all_eq_true.mp dualCheck_ok b.1 (List.mem_range.mpr b.2))
  have hbitj : (rowFold a).testBit j.1 = decide (b.1 = j.1) := by
    have h1 : (rowFold a % 2 ^ 64).testBit j.1 = (rowFold a).testBit j.1 := by
      rw [Nat.testBit_mod_two_pow]; simp [j.2]
    rw [← h1, hck, Nat.testBit_two_pow]
  rw [hbitj]
  by_cases hbj : b = j
  · subst hbj; simp
  · have hne : b.1 ≠ j.1 := fun h ↦ hbj (Fin.ext h)
    simp [hbj, hne]

/-- **Exact dual-trace bit extraction** on `K`: `bit_z(a) = Σ_{k<64} φ^k(τ_z · a)`. -/
theorem bitE_eq_tr64 (a : K) {z : ℕ} (hz : z < 64) :
    Lvm6.bitE a z = ∑ k ∈ range 64, frobE2 k (tau64E2 z * ofK2 a) := by
  have hb : Lvm6.bitE a z = Ring.bitOf a ⟨z, hz⟩ := rfl
  rw [hb, ofK2_eq_sum_bitOf a]
  simp only [Finset.mul_sum, frobE2_sum, frobE2_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin 64,
      ∑ k ∈ range 64, frobE2 k (tau64E2 z) * (frobE2 k (Ring.ringW j) * frobE2 k (Ring.bitOf a j)) =
        (if (⟨z, hz⟩ : Fin 64) = j then 1 else 0) * Ring.bitOf a j := by
    intro j
    have hbit : ∀ k, frobE2 k (Ring.bitOf a j) = Ring.bitOf a j := fun k ↦ by
      unfold Ring.bitOf; exact frobE2_bit k _
    rw [← tr64_tau_ringW ⟨z, hz⟩ j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbit, frobE2_mul]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_eq_single ⟨z, hz⟩]
  · simp
  · intro j _ hj; rw [ite_eq_right (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The same with `ψ`: `bit_z(a) = Σ_{k<64} ψ^k(τ_z · a)`. -/
theorem bitE_eq_trInv64 (a : K) {z : ℕ} (hz : z < 64) :
    Lvm6.bitE a z = ∑ k ∈ range 64, invFrobE2 k (tau64E2 z * ofK2 a) := by
  rw [bitE_eq_tr64 a hz]
  unfold tau64E2
  rw [← ofK2_mul]
  exact (sum_invFrob_ofK2 _).symm

/-! ## The master identity -/

/-- **Master identity**: a bit-linear functional of a stack, with arbitrary weights `u x z`, is the sum of the
`ψ^k` of 64 conjugate stack functionals with weights `C_k(x) = Σ_z τ_z · φ^k(u x z)`. -/
theorem master64 (M : ℕ) (q : Stack) (u : ℕ → ℕ → E2) :
    ∑ k ∈ range 64, invFrobE2 k
        (∑ x : Fin (2 ^ M), (∑ z ∈ range 64, tau64E2 z * frobE2 k (u x z)) * algebraMap K E2 (q x)) =
      ∑ x : Fin (2 ^ M), ∑ z ∈ range 64, u x z * Lvm6.bitE (q x) z := by
  simp only [invFrobE2_sum, Finset.sum_mul, invFrobE2_mul, invFrobE2_frobE2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [bitE_eq_trInv64 (q x) (Finset.mem_range.mp hz), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [invFrobE2_mul]
  ring

/-! ## Frobenius bundles -/

/-- A weight against a stack on the cube of `M` variables. -/
noncomputable def dotM (M : ℕ) (W : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ M), W (Lvm6.boolPt M x) * algebraMap K E2 (q x)

theorem holds_iff_dotM (M : ℕ) (c : StackClaim6) (q : Stack) : c.Holds M q ↔ dotM M c.1 q = c.2 := Iff.rfl

theorem dotM_add (M : ℕ) (A B : List E2 → E2) (q : Stack) :
    dotM M (fun pt ↦ A pt + B pt) q = dotM M A q + dotM M B q := by
  unfold dotM
  simp only [add_mul, Finset.sum_add_distrib]

theorem dotM_smul (M : ℕ) (c : E2) (A : List E2 → E2) (q : Stack) :
    dotM M (fun pt ↦ c * A pt) q = c * dotM M A q := by
  unfold dotM
  simp only [mul_assoc, ← Finset.mul_sum]

theorem dotM_sum (M : ℕ) {ι : Type} (s : Finset ι) (F : ι → List E2 → E2) (q : Stack) :
    dotM M (fun pt ↦ ∑ i ∈ s, F i pt) q = ∑ i ∈ s, dotM M (F i) q := by
  unfold dotM
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- `dotM 22` through `Dup.pushR` is the weight against the logical stack. -/
theorem dotM_pushR (W : List E2 → E2) (q : Stack) : dotM 22 (Dup.pushR W) q = dotM 22 W (Dup.dupS q) :=
  Dup.sum_pushR W q

/-- **A Frobenius bundle**: `n` conjugate weights and one value. -/
structure FrobB where
  /-- The number of conjugates (a power of two, at most 64). -/
  n : ℕ
  /-- The weight of conjugate `k` (`k < n`). -/
  C : ℕ → List E2 → E2
  /-- The value. -/
  c : E2

/-- **A bundle holds of a stack**: `Σ_{k<n} ψ^k(⟨C_k, q⟩) = c`. -/
def FrobB.Holds (M : ℕ) (b : FrobB) (q : Stack) : Prop :=
  ∑ k ∈ range b.n, invFrobE2 k (dotM M (b.C k) q) = b.c

/-- The bundle's true sum on a stack. -/
noncomputable def FrobB.sumOn (M : ℕ) (b : FrobB) (q : Stack) : E2 :=
  ∑ k ∈ range b.n, invFrobE2 k (dotM M (b.C k) q)

theorem FrobB.holds_iff_sumOn (M : ℕ) (b : FrobB) (q : Stack) : b.Holds M q ↔ b.sumOn M q = b.c := Iff.rfl

/-- Every weight of the bundle is multiaffine on `M` coordinates. -/
def FrobB.MA (M : ℕ) (b : FrobB) : Prop := ∀ k, IsMA M (b.C k)

/-- **Merge** two bundles of one size by `μ`: `C_k := C¹_k + φ^k(μ)·C²_k`, `c := c¹ + μ·c²`. -/
def FrobB.merge (μ : E2) (a b : FrobB) : FrobB :=
  ⟨a.n, fun k pt ↦ a.C k pt + frobE2 k μ * b.C k pt, a.c + μ * b.c⟩

/-- **Halve** a bundle of size `n = 2h` with the prover's `R` and the challenge `λ`:
`C'_k := C_k + φ^k(λ)·C_{k+h}` (`k < h`), `c' := (c + ψ^h(R)) + λ·R`. -/
def FrobB.halve (R lam : E2) (b : FrobB) : FrobB :=
  ⟨b.n / 2, fun k pt ↦ b.C k pt + frobE2 k lam * b.C (k + b.n / 2) pt, (b.c + invFrobE2 (b.n / 2) R) + lam * R⟩

/-- The honest `R` of a halving: `Σ_{k<h} ψ^k(⟨C_{k+h}, q⟩)`. -/
noncomputable def FrobB.honestR (M : ℕ) (b : FrobB) (q : Stack) : E2 :=
  ∑ k ∈ range (b.n / 2), invFrobE2 k (dotM M (b.C (k + b.n / 2)) q)

/-- Successive halvings by `(R_i, λ_i)`. -/
def FrobB.halves : List (E2 × E2) → FrobB → FrobB
  | [], b => b
  | rl :: rls, b => FrobB.halves rls (b.halve rl.1 rl.2)

/-- The stack claim of a bundle of size 1. -/
def FrobB.claim (b : FrobB) : StackClaim6 := (b.C 0, b.c)

/-- A bundle on the logical stack as a bundle on the committed stack (`Dup.pushR` on every weight). -/
def FrobB.push (b : FrobB) : FrobB := ⟨b.n, fun k ↦ Dup.pushR (b.C k), b.c⟩

/-- The value after successive halvings of a bundle of size `n`. -/
def valFold : ℕ → List (E2 × E2) → E2 → E2
  | _, [], c => c
  | n, rl :: rls, c => valFold (n / 2) rls ((c + invFrobE2 (n / 2) rl.1) + rl.2 * rl.1)

/-- The coefficient of `C_k` in the claim left by halvings with challenges `λ_1, λ_2, …`
(sizes `2^|λ|, …, 2`): `Π_i (if bit (|λ| − i) of k then φ^(k mod 2^(|λ| − i))(λ_i) else 1)`. -/
def cfL : List E2 → ℕ → E2
  | [], _ => 1
  | lam :: ls, k =>
    (if k < 2 ^ ls.length then 1 else frobE2 (k - 2 ^ ls.length) lam) * cfL ls (k % 2 ^ ls.length)

@[simp] theorem FrobB.merge_n (μ : E2) (a b : FrobB) : (FrobB.merge μ a b).n = a.n := rfl
@[simp] theorem FrobB.halve_n (R lam : E2) (b : FrobB) : (b.halve R lam).n = b.n / 2 := rfl
@[simp] theorem FrobB.push_n (b : FrobB) : b.push.n = b.n := rfl
@[simp] theorem FrobB.push_c (b : FrobB) : b.push.c = b.c := rfl

theorem FrobB.halves_n : ∀ (rl : List (E2 × E2)) (b : FrobB), (b.halves rl).n = b.n / 2 ^ rl.length
  | [], b => by simp [FrobB.halves]
  | r :: rl, b => by
    rw [FrobB.halves, FrobB.halves_n rl, FrobB.halve_n, List.length_cons, pow_succ', Nat.div_div_eq_div_mul]

theorem FrobB.halves_c : ∀ (rl : List (E2 × E2)) (b : FrobB), (b.halves rl).c = valFold b.n rl b.c
  | [], _ => rfl
  | r :: rl, b => by
    rw [FrobB.halves, FrobB.halves_c rl]
    rfl

/-- **A bundle of size 1 is its stack claim.** -/
theorem FrobB.holds_one {M : ℕ} {b : FrobB} (hn : b.n = 1) (q : Stack) : b.Holds M q ↔ b.claim.Holds M q := by
  unfold FrobB.Holds
  rw [hn, Finset.sum_range_one, invFrobE2_zero_idx]
  exact Iff.rfl

/-- The merged bundle's sum: `S¹ + μ·S²`. -/
theorem FrobB.merge_sumOn (M : ℕ) (μ : E2) (a b : FrobB) (hn : a.n = b.n) (q : Stack) :
    (FrobB.merge μ a b).sumOn M q = a.sumOn M q + μ * b.sumOn M q := by
  show ∑ k ∈ range a.n, invFrobE2 k (dotM M (fun pt ↦ a.C k pt + frobE2 k μ * b.C k pt) q) =
    ∑ k ∈ range a.n, invFrobE2 k (dotM M (a.C k) q) + μ * ∑ k ∈ range b.n, invFrobE2 k (dotM M (b.C k) q)
  rw [← hn, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotM_add, dotM_smul, invFrobE2_add, invFrobE2_frob_mul]

/-- **Merge, completeness.** -/
theorem FrobB.merge_holds {M : ℕ} {a b : FrobB} (hn : a.n = b.n) {q : Stack} (ha : a.Holds M q)
    (hb : b.Holds M q) (μ : E2) : (FrobB.merge μ a b).Holds M q := by
  rw [FrobB.holds_iff_sumOn] at ha hb ⊢
  rw [FrobB.merge_sumOn M μ a b hn q, ha, hb]
  rfl

/-- The halved bundle's sum: `S_lo + λ·S_hi`, where the bundle's own sum is `S_lo + ψ^h(S_hi)`. -/
theorem FrobB.halve_sumOn (M : ℕ) (R lam : E2) (b : FrobB) (q : Stack) :
    (b.halve R lam).sumOn M q =
      (∑ k ∈ range (b.n / 2), invFrobE2 k (dotM M (b.C k) q)) + lam * b.honestR M q := by
  show ∑ k ∈ range (b.n / 2),
      invFrobE2 k (dotM M (fun pt ↦ b.C k pt + frobE2 k lam * b.C (k + b.n / 2) pt) q) =
    (∑ k ∈ range (b.n / 2), invFrobE2 k (dotM M (b.C k) q)) +
      lam * ∑ k ∈ range (b.n / 2), invFrobE2 k (dotM M (b.C (k + b.n / 2)) q)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotM_add, dotM_smul, invFrobE2_add, invFrobE2_frob_mul]

/-- A bundle of even size: `S = S_lo + ψ^h(S_hi)`. -/
theorem FrobB.sumOn_split (M : ℕ) (b : FrobB) (hn : b.n = 2 * (b.n / 2)) (q : Stack) :
    b.sumOn M q = (∑ k ∈ range (b.n / 2), invFrobE2 k (dotM M (b.C k) q)) +
      invFrobE2 (b.n / 2) (b.honestR M q) := by
  unfold FrobB.sumOn FrobB.honestR
  generalize b.n / 2 = h at hn ⊢
  rw [hn, two_mul, Finset.sum_range_add, invFrobE2_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [invFrobE2_add_idx, add_comm h k]

/-- **Halving, completeness**: with the honest `R`, a bundle that holds stays one that holds, for every `λ`. -/
theorem FrobB.halve_holds {M : ℕ} {b : FrobB} (hn : b.n = 2 * (b.n / 2)) {q : Stack} (h : b.Holds M q)
    (lam : E2) : (b.halve (b.honestR M q) lam).Holds M q := by
  rw [FrobB.holds_iff_sumOn] at h ⊢
  have hs := FrobB.sumOn_split M b hn q
  rw [h] at hs
  show (b.halve (b.honestR M q) lam).sumOn M q =
    (b.c + invFrobE2 (b.n / 2) (b.honestR M q)) + lam * b.honestR M q
  rw [FrobB.halve_sumOn, hs]
  have h2 := CharTwo.add_self_eq_zero (invFrobE2 (b.n / 2) (b.honestR M q))
  linear_combination -h2

/-- **One linear challenge**: if `(a₀, a₁) ≠ (b₀, b₁)`, an accepted challenge `c` with `a₀ + c·a₁ = b₀ + c·b₁`
has probability at most `errG g 1`. -/
theorem lin_escape {g : ℕ} (hg : g ≤ 64) (a0 a1 b0 b1 : E2) (hne : ¬ (a0 = b0 ∧ a1 = b1)) :
    avgE (fun c ↦ indE (powOK g c ∧ a0 + e2OfE c * a1 = b0 + e2OfE c * b1)) ≤ errG g 1 := by
  let P : E2[X] := Polynomial.C a0 + Polynomial.C a1 * Polynomial.X
  let Q : E2[X] := Polynomial.C b0 + Polynomial.C b1 * Polynomial.X
  have hPQ : P ≠ Q := by
    intro heq
    apply hne
    have h0 : P.coeff 0 = Q.coeff 0 := congrArg (fun f : E2[X] ↦ f.coeff 0) heq
    have h1 : P.coeff 1 = Q.coeff 1 := congrArg (fun f : E2[X] ↦ f.coeff 1) heq
    simp [P, Q] at h0 h1
    exact ⟨h0, h1⟩
  have hPdeg : P.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]; omega
    · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
  have hQdeg : Q.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]; omega
    · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans (sampleG_escape (g := g) hg hPQ hPdeg hQdeg)
  simp only [P, Q, eval_add, eval_mul, eval_C, eval_X]
  rw [mul_comm a1, mul_comm b1]
  exact hc.2

/-- An escape bound carries a side condition `R` (the form `doomE2SampleSpec` takes). -/
theorem esc_and {g : ℕ} {A R : Prop} {A' : E2 → Prop} {e : ℝ≥0∞}
    (h : ¬ A → avgE (fun c ↦ indE (powOK g c ∧ A' (e2OfE c))) ≤ e) (hne : ¬ (A ∧ R)) :
    avgE (fun c ↦ indE (powOK g c ∧ (A' (e2OfE c) ∧ R))) ≤ e := by
  by_cases hR : R
  · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.1⟩).trans (h fun hA ↦ hne ⟨hA, hR⟩)
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ hR hc.2.2).trans ?_
    have hz : indE False = 0 := by unfold indE; simp
    simp only [hz, avgE, Finset.sum_const_zero, mul_zero, zero_le]

/-- **Merge, soundness**: if one of two bundles of one size does not hold of `q`, the merge by an accepted
challenge holds of `q` with probability at most `errG g 1`. -/
theorem FrobB.merge_escape {g : ℕ} (hg : g ≤ 64) (M : ℕ) (a b : FrobB) (hn : a.n = b.n) (q : Stack)
    (hbad : ¬ (a.Holds M q ∧ b.Holds M q)) :
    avgE (fun c ↦ indE (powOK g c ∧ (FrobB.merge (e2OfE c) a b).Holds M q)) ≤ errG g 1 := by
  have hsum : ∀ μ, (FrobB.merge μ a b).Holds M q ↔ a.sumOn M q + μ * b.sumOn M q = a.c + μ * b.c :=
    fun μ ↦ by
      rw [FrobB.holds_iff_sumOn, FrobB.merge_sumOn M μ a b hn q]
      exact Iff.rfl
  simp only [hsum]
  exact lin_escape hg _ _ _ _ hbad

/-- **Halving, soundness**: if a bundle of even size does not hold of `q`, then for every `R` the halving by an
accepted challenge holds of `q` with probability at most `errG g 1`. -/
theorem FrobB.halve_escape {g : ℕ} (hg : g ≤ 64) (M : ℕ) (b : FrobB) (hn : b.n = 2 * (b.n / 2)) (q : Stack)
    (R : E2) (hbad : ¬ b.Holds M q) :
    avgE (fun c ↦ indE (powOK g c ∧ (b.halve R (e2OfE c)).Holds M q)) ≤ errG g 1 := by
  have hsum : ∀ lam, (b.halve R lam).Holds M q ↔
      (∑ k ∈ range (b.n / 2), invFrobE2 k (dotM M (b.C k) q)) + lam * b.honestR M q =
        (b.c + invFrobE2 (b.n / 2) R) + lam * R := fun lam ↦ by
    rw [FrobB.holds_iff_sumOn, FrobB.halve_sumOn]
    exact Iff.rfl
  simp only [hsum]
  refine lin_escape hg _ _ _ _ fun h01 ↦ hbad ?_
  obtain ⟨h0, h1⟩ := h01
  have hs := FrobB.sumOn_split M b hn q
  rw [FrobB.holds_iff_sumOn, hs, h1]
  have h2 := CharTwo.add_self_eq_zero (invFrobE2 (b.n / 2) R)
  linear_combination h0 + h2

/-- **The pushed bundle holds of the committed stack iff the bundle holds of the logical stack.** -/
theorem FrobB.push_holds (b : FrobB) (q : Stack) : b.push.Holds 22 q ↔ b.Holds 22 (Dup.dupS q) := by
  show ∑ k ∈ range b.n, invFrobE2 k (dotM 22 (Dup.pushR (b.C k)) q) = b.c ↔
    ∑ k ∈ range b.n, invFrobE2 k (dotM 22 (b.C k) (Dup.dupS q)) = b.c
  simp only [dotM_pushR]

theorem FrobB.MA.merge {M : ℕ} {a b : FrobB} (ha : a.MA M) (hb : b.MA M) (μ : E2) :
    (FrobB.merge μ a b).MA M :=
  fun k ↦ (ha k).add ((hb k).smul (frobE2 k μ))

theorem FrobB.MA.halve {M : ℕ} {b : FrobB} (hb : b.MA M) (R lam : E2) : (b.halve R lam).MA M :=
  fun k ↦ (hb k).add ((hb (k + b.n / 2)).smul (frobE2 k lam))

theorem FrobB.MA.halves {M : ℕ} : ∀ (rl : List (E2 × E2)) {b : FrobB}, b.MA M → (b.halves rl).MA M
  | [], _, hb => hb
  | r :: rl, _, hb => FrobB.MA.halves rl (hb.halve r.1 r.2)

theorem FrobB.MA.push {b : FrobB} (hb : b.MA 22) : b.push.MA 22 :=
  fun k ↦ Dup.isMA_pushR (hb k)

theorem FrobB.MA.claim {M : ℕ} {b : FrobB} (hb : b.MA M) : b.claim.Multiaffine M :=
  IsMA.multiaffine (c := b.claim) (hb 0)

/-- **The claim left by the halvings**: `C_fin = Σ_k cfL λ k · C_k`. -/
theorem FrobB.halves_C0 : ∀ (rl : List (E2 × E2)) (b : FrobB), b.n = 2 ^ rl.length → ∀ pt : List E2,
    (b.halves rl).C 0 pt = ∑ k ∈ range b.n, cfL (rl.map Prod.snd) k * b.C k pt
  | [], b, hn, pt => by
    rw [List.length_nil, pow_zero] at hn
    rw [hn, Finset.sum_range_one]
    simp [FrobB.halves, cfL]
  | r :: rl, b, hn, pt => by
    rw [List.length_cons, pow_succ] at hn
    have hh : b.n / 2 = 2 ^ rl.length := by omega
    have hlen : (rl.map Prod.snd).length = rl.length := List.length_map _
    have hlo : ∀ k < 2 ^ rl.length, cfL (r.2 :: rl.map Prod.snd) k = cfL (rl.map Prod.snd) k := fun k hk ↦ by
      rw [cfL, hlen, ite_eq_left hk, one_mul, Nat.mod_eq_of_lt hk]
    have hhi : ∀ k < 2 ^ rl.length, cfL (r.2 :: rl.map Prod.snd) (2 ^ rl.length + k) =
        frobE2 k r.2 * cfL (rl.map Prod.snd) k := fun k hk ↦ by
      rw [cfL, hlen, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    show ((b.halve r.1 r.2).halves rl).C 0 pt = ∑ k ∈ range b.n, cfL (r.2 :: rl.map Prod.snd) k * b.C k pt
    rw [FrobB.halves_C0 rl (b.halve r.1 r.2) (by rw [FrobB.halve_n, hh]) pt, FrobB.halve_n, hh, hn, mul_two,
      Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [hlo k hk', hhi k hk']
    show cfL (rl.map Prod.snd) k * (b.C k pt + frobE2 k r.2 * b.C (k + b.n / 2) pt) = _
    rw [hh, add_comm k (2 ^ rl.length)]
    ring

/-- The stack claim after halving a bundle of size `2^|rl|` down to size 1, in closed form. -/
theorem FrobB.halves_claim (rl : List (E2 × E2)) (b : FrobB) (hn : b.n = 2 ^ rl.length) :
    (b.halves rl).claim =
      (fun pt ↦ ∑ k ∈ range b.n, cfL (rl.map Prod.snd) k * b.C k pt, valFold b.n rl b.c) :=
  Prod.ext (funext fun pt ↦ FrobB.halves_C0 rl b hn pt) (FrobB.halves_c rl b)

/-! ## The bundle of a weighted slice claim -/

/-- `Σ_{z<m} tab_z · φ^k(w_z)`: conjugate `k` of a weight vector against a table. -/
noncomputable def upsT (tab : ℕ → E2) (m : ℕ) (w : ℕ → E2) (k : ℕ) : E2 :=
  ∑ z ∈ range m, tab z * frobE2 k (w z)

/-- `υ_k = Σ_{z<64} τ_z · φ^k(w_z)`. -/
noncomputable def ups (w : ℕ → E2) (k : ℕ) : E2 := upsT tau64E2 64 w k

/-- **The bundle of a weighted slice claim** `Σ_z w_z · s_z(pt) = v`, `s_z(pt) = Σ_x eq(pt, x)·bit_z(q x)`:
`C_k = υ_k · eq(φ^k(pt), ·)`. -/
noncomputable def sliceB (pt : List E2) (w : ℕ → E2) (v : E2) : FrobB :=
  ⟨64, fun k X ↦ ups w k * Lvm6.eqPt (pt.map (frobE2 k)) X, v⟩

@[simp] theorem sliceB_n (pt : List E2) (w : ℕ → E2) (v : E2) : (sliceB pt w v).n = 64 := rfl

/-- **The slice bundle's sum is the weighted sum of the true slices** (the master identity at a point). -/
theorem sliceB_sumOn (M : ℕ) (pt : List E2) (w : ℕ → E2) (v : E2) (q : Stack) :
    (sliceB pt w v).sumOn M q =
      ∑ z ∈ range 64, w z * (∑ x : Fin (2 ^ M), Lvm6.eqPt pt (Lvm6.boolPt M x) * Lvm6.bitE (q x) z) := by
  have hk : ∀ k, dotM M (fun X ↦ ups w k * Lvm6.eqPt (pt.map (frobE2 k)) X) q =
      ∑ x : Fin (2 ^ M), (∑ z ∈ range 64, tau64E2 z * frobE2 k (w z * Lvm6.eqPt pt (Lvm6.boolPt M x))) *
        algebraMap K E2 (q x) := fun k ↦ by
    unfold dotM
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hw : ups w k * Lvm6.eqPt (pt.map (frobE2 k)) (Lvm6.boolPt M x) =
        ∑ z ∈ range 64, tau64E2 z * frobE2 k (w z * Lvm6.eqPt pt (Lvm6.boolPt M x)) := by
      unfold ups upsT
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [frobE2_mul, frobE2_eqPt, map_frobE2_boolPt]
      ring
    exact congrArg (· * algebraMap K E2 (q x)) hw
  have hm := master64 M q (fun x z ↦ w z * Lvm6.eqPt pt (Lvm6.boolPt M x))
  have e : ∑ x : Fin (2 ^ M), ∑ z ∈ range 64, w z * Lvm6.eqPt pt (Lvm6.boolPt M x) * Lvm6.bitE (q x) z =
      ∑ z ∈ range 64, w z * (∑ x : Fin (2 ^ M), Lvm6.eqPt pt (Lvm6.boolPt M x) * Lvm6.bitE (q x) z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
  show ∑ k ∈ range 64, invFrobE2 k (dotM M (fun X ↦ ups w k * Lvm6.eqPt (pt.map (frobE2 k)) X) q) = _
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (invFrobE2 k) (hk k), ← e]
  exact hm

/-- **The slice bundle holds iff the weighted sum of the true slices is the value.** -/
theorem sliceB_holds_iff (M : ℕ) (pt : List E2) (w : ℕ → E2) (v : E2) (q : Stack) :
    (sliceB pt w v).Holds M q ↔
      ∑ z ∈ range 64, w z * (∑ x : Fin (2 ^ M), Lvm6.eqPt pt (Lvm6.boolPt M x) * Lvm6.bitE (q x) z) = v := by
  rw [FrobB.holds_iff_sumOn, sliceB_sumOn]
  exact Iff.rfl

/-- A slice claim that holds gives a slice bundle that holds, for every weight vector. -/
theorem sliceB_of_slices {M : ℕ} {c : SliceClaim} {q : Stack} (h : c.Holds M q) (w : ℕ → E2) :
    (sliceB c.pt w (∑ z : Fin 64, w z * c.s z)).Holds M q := by
  rw [sliceB_holds_iff,
    ← Fin.sum_univ_eq_sum_range
      (fun z ↦ w z * ∑ x : Fin (2 ^ M), Lvm6.eqPt c.pt (Lvm6.boolPt M x) * Lvm6.bitE (q x) z) 64]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [h z]

theorem sliceB_ma (M : ℕ) (pt : List E2) (w : ℕ → E2) (v : E2) : (sliceB pt w v).MA M :=
  fun k ↦ (isMA_eqPt (pt.map (frobE2 k)) M).smul (ups w k)

/-- `upsT` of an `F_2`-combination of scalars: `Σ_z tab_z · φ^k(Σ_j [D j z]·κ_j) = Σ_j (Σ_z [D j z]·tab_z)·φ^k(κ_j)`. -/
theorem upsT_comb (tab : ℕ → E2) (m n : ℕ) (D : ℕ → ℕ → Bool) (κ : ℕ → E2) (k : ℕ) :
    upsT tab m (fun z ↦ ∑ j ∈ range n, if D j z then κ j else 0) k =
      ∑ j ∈ range n, (∑ z ∈ range m, if D j z then tab z else 0) * frobE2 k (κ j) := by
  unfold upsT
  simp only [frobE2_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp [frobE2_zero]

/-! ## Compiled scalars -/

/-- `[x, x², x⁴, …]`, `n` entries. -/
def frobPowsF : ℕ → FE2 → List FE2
  | 0, _ => []
  | n + 1, x => x :: frobPowsF n (FE2.sq x)

theorem frobPowsF_length : ∀ (n : ℕ) (x : FE2), (frobPowsF n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [frobPowsF, List.length_cons, frobPowsF_length n]

theorem toE2_frobPowsF : ∀ (n : ℕ) (x : FE2),
    (frobPowsF n x).map FE2.toE2 = (List.range n).map fun k ↦ frobE2 k (FE2.toE2 x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [frobPowsF, List.map_cons, toE2_frobPowsF n, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · exact (frobE2_zero_idx _).symm
    · refine List.map_congr_left fun k _ ↦ ?_
      simp only [Function.comp_apply, FE2.toE2_sq]
      exact (frobE2_succ_sq k _).symm

private theorem quadC_eq (k : K) : Lvm.Quad.C k = ofK2 k := by
  apply QuadraticAlgebra.ext <;> rfl

/-- `Σ_z ws_z · tab_z` (`K × E2` products), over the shorter list. -/
def dotKF : List FK → List FE2 → FE2
  | t :: ts, w :: ws => FE2.mulK w t + dotKF ts ws
  | _, _ => 0

theorem toE2_dotKF : ∀ (tab : List FK) (ws : List FE2),
    FE2.toE2 (dotKF tab ws) =
      ∑ z ∈ range tab.length, ofK2 (tab.getD z 0).toBF64 * FE2.toE2 (ws.getD z 0)
  | [], _ => by simp [dotKF]
  | _ :: _, [] => by simp [dotKF]
  | t :: ts, w :: ws => by
    rw [dotKF, FE2.toE2_add, FE2.toE2_mulK, quadC_eq, toE2_dotKF ts ws, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem toE2_getD_map_sq (ws : List FE2) (z : ℕ) :
    FE2.toE2 ((ws.map FE2.sq).getD z 0) = FE2.toE2 (ws.getD z 0) * FE2.toE2 (ws.getD z 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[z]? <;> simp

/-- `[Σ_z tab_z·φ^k(ws_z)]` for `k = 0 … n − 1`. -/
def upsGoF (tab : List FK) : ℕ → List FE2 → List FE2
  | 0, _ => []
  | n + 1, ws => dotKF tab ws :: upsGoF tab n (ws.map FE2.sq)

theorem upsGoF_length (tab : List FK) : ∀ (n : ℕ) (ws : List FE2), (upsGoF tab n ws).length = n
  | 0, _ => rfl
  | n + 1, ws => by rw [upsGoF, List.length_cons, upsGoF_length tab n]

theorem toE2_upsGoF (tab : List FK) : ∀ (n : ℕ) (ws : List FE2),
    (upsGoF tab n ws).map FE2.toE2 = (List.range n).map fun k ↦
      upsT (fun z ↦ ofK2 (tab.getD z 0).toBF64) tab.length (fun z ↦ FE2.toE2 (ws.getD z 0)) k
  | 0, _ => rfl
  | n + 1, ws => by
    rw [upsGoF, List.map_cons, toE2_upsGoF tab n, List.range_succ_eq_map, List.map_cons, List.map_map,
      toE2_dotKF]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [upsT, frobE2_zero_idx]
    · refine List.map_congr_left fun k _ ↦ ?_
      simp only [Function.comp_apply, upsT]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [toE2_getD_map_sq, ← frobE2_succ_sq]

/-- `tau64` as a list. -/
def tau64L : List FK := tau64FK.toList

private theorem tau64L_getD : ∀ z < 64, tau64L.getD z 0 = tau64FK.getD z 0 := by decide +kernel

/-- **`υ_0 … υ_63`** of the weights `ws` (64 entries). -/
def upsF (ws : List FE2) : List FE2 := upsGoF tau64L 64 ws

theorem toE2_upsF (ws : List FE2) :
    (upsF ws).map FE2.toE2 = (List.range 64).map fun k ↦ ups (fun z ↦ FE2.toE2 (ws.getD z 0)) k := by
  unfold upsF
  rw [toE2_upsGoF]
  refine List.map_congr_left fun k _ ↦ ?_
  have hlen : tau64L.length = 64 := rfl
  simp only [ups, upsT, hlen]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [tau64L_getD z (Finset.mem_range.mp hz)]
  rfl

/-- `[x·l₀, x²·l₁, x⁴·l₂, …]`. -/
def mulPowsF : FE2 → List FE2 → List FE2
  | _, [] => []
  | x, l :: ls => x * l :: mulPowsF (FE2.sq x) ls

theorem mulPowsF_length : ∀ (x : FE2) (L : List FE2), (mulPowsF x L).length = L.length
  | _, [] => rfl
  | x, l :: ls => by rw [mulPowsF, List.length_cons, List.length_cons, mulPowsF_length]

theorem toE2_mulPowsF : ∀ (n : ℕ) (x : FE2) (F : ℕ → E2) (L : List FE2),
    L.map FE2.toE2 = (List.range n).map F →
      (mulPowsF x L).map FE2.toE2 = (List.range n).map fun k ↦ frobE2 k (FE2.toE2 x) * F k
  | 0, x, F, L, h => by
    have hL : L = [] := by simpa using h
    rw [hL]
    rfl
  | n + 1, x, F, L, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at h
    obtain ⟨l, L', rfl⟩ : ∃ l L', L = l :: L' := by
      cases L with
      | nil => simp at h
      | cons l L' => exact ⟨l, L', rfl⟩
    rw [List.map_cons, List.cons.injEq] at h
    rw [mulPowsF, List.map_cons, toE2_mulPowsF n (FE2.sq x) (F ∘ Nat.succ) L' h.2, List.range_succ_eq_map,
      List.map_cons, List.map_map, toE2_mul', h.1, frobE2_zero_idx]
    refine congrArg (List.cons _) ?_
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, FE2.toE2_sq]
    rw [← frobE2_succ_sq]

theorem zipWith_frobPowsF : ∀ (x : FE2) (L : List FE2),
    List.zipWith (· * ·) (frobPowsF L.length x) L = mulPowsF x L
  | _, [] => rfl
  | x, l :: ls => by
    rw [List.length_cons, frobPowsF, List.zipWith_cons_cons, zipWith_frobPowsF (FE2.sq x) ls, mulPowsF]

/-- **The coefficients `cfL λ k`**, `k < 2^|λ|`, in order. -/
def cfListF : List FE2 → List FE2
  | [] => [1]
  | lam :: ls =>
    let L := cfListF ls
    L ++ List.zipWith (· * ·) (frobPowsF L.length lam) L

theorem cfListF_cons (lam : FE2) (ls : List FE2) :
    cfListF (lam :: ls) = cfListF ls ++ mulPowsF lam (cfListF ls) := by
  rw [← zipWith_frobPowsF]
  rfl

theorem cfListF_length : ∀ ls : List FE2, (cfListF ls).length = 2 ^ ls.length
  | [] => rfl
  | lam :: ls => by
    rw [cfListF_cons, List.length_append, mulPowsF_length, cfListF_length ls, List.length_cons, pow_succ]
    omega

theorem toE2_cfListF : ∀ ls : List FE2,
    (cfListF ls).map FE2.toE2 = (List.range (2 ^ ls.length)).map (cfL (ls.map FE2.toE2))
  | [] => by simp [cfListF, cfL]
  | lam :: ls => by
    have hlen : (ls.map FE2.toE2).length = ls.length := List.length_map _
    have ih := toE2_cfListF ls
    rw [cfListF_cons, List.map_append, toE2_mulPowsF _ lam _ _ ih, ih, List.length_cons, pow_succ, mul_two,
      List.range_add, List.map_append, List.map_map, List.map_cons]
    refine congrArg₂ HAppend.hAppend ?_ ?_
    · refine List.map_congr_left fun k hk ↦ ?_
      have hk' := List.mem_range.mp hk
      rw [cfL, hlen, ite_eq_left hk', one_mul, Nat.mod_eq_of_lt hk']
    · refine List.map_congr_left fun k hk ↦ ?_
      have hk' := List.mem_range.mp hk
      simp only [Function.comp_apply]
      rw [cfL, hlen, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_mod_left, Nat.mod_eq_of_lt hk']

/-- **The value fold** of the halvings, compiled. -/
def valFoldF : ℕ → List (FE2 × FE2) → FE2 → FE2
  | _, [], c => c
  | n, rl :: rls, c => valFoldF (n / 2) rls ((c + invFrobFE2 (n / 2) rl.1) + rl.2 * rl.1)

theorem toE2_valFoldF : ∀ (rl : List (FE2 × FE2)) (n : ℕ) (c : FE2),
    FE2.toE2 (valFoldF n rl c) =
      valFold n (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)) (FE2.toE2 c)
  | [], _, _ => rfl
  | r :: rl, n, c => by
    rw [valFoldF, List.map_cons, valFold, toE2_valFoldF rl]
    simp only [FE2.toE2_add, toE2_mul', toE2_invFrobFE2]

end Lvm6.FrobK
