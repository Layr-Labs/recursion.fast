/-
  EV-HPQ2 Submodule 2E: `HPQ2Rep` — ported cleanly to `every` (`M = 22`) Level 2 `H-PQ2`:
  * `BFmt` (`bFmt = (1, x, y, x·y)` over `B32`) + pure-forward `B32` unpack (`unpackLoK`, `unpackHiK`)
    algebraically identical to `2B` (`w = unpackLoK w + xK * unpackHiK w`, `g_511 = 0`).
  * `TermP1` (`N2`, `V2`, `smpCount_V2`, `hread_V2`, `finOK_V2`) at `every` L2:
    `m = 9`, `COEFS = 512`, `d = 511` (`d_read = 514 ≤ 515`), `R = 8`, `ht = 17`, `n = 2^17 = 131,072`,
    `lanes = 16` (`Row64`), `A = Θ = 1024`, `r = 170`, `r₀ = 3`, `ℓ = 80` (`ks = 159`, `g_smp = 1`),
    `γ = 96` (`kg = 95`, `g_gamma = 4`), `g = 256` `K`-words (`kReads 256`, `g_511 = 0`),
    `w2 = 17` (`cc = 7`, `kq = 2`, `g_query = 17`), `εW = 25·2^-133`.
  * 3-level `every` ladder `ladPQ2_17 := .mid mid0 (.last2 mid1PQ_17 (V2 b))`,
    `mid1PQ_17_ok`, `ladPQ2_17_ok`, `whirPPQ2`.
-/
import HPQ2Core
import Lvm6WhirProg
import Lvm6WhirBack
import Lvm6WhirOpen

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

-- ===== module BFmt (verbatim) + pure-forward B32 unpack bridge =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
-- ===== module BFmt =====
section

/-!
# CN-BLD: FORMAT-HPQ2's basis `b = (1, x, y, x·y)` of `E2` over `B32`

FORMAT-HPQ2 §0: `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `E2 = K[y]/(y^2 + x·y + 1)` (`y = ω`), and
`B32 = GF(2^32) ⊂ K`. The basis of `E2` over `B32` is `b = (b_0, b_1, b_2, b_3) = (1, x, y, x·y)`; the
coordinates of `e = k0 + y·k1` with `k0 = a0 + x·b0`, `k1 = a1 + x·b1` (`a_i, b_i ∈ B32`) are `(a0, b0, a1, b1)`,
and `τ(e) = a0` is coordinate `0`.

* `xK`, `xE`: the generator `x` of `K` (the word `2`), in `K` and in `E2`.
* `bFmt`: the basis, `bFmt_apply` (its four vectors), `bFmt_repr` (the coordinates of
  `a0 + b0·x + a1·y + b1·x·y`), `bFmt_coord0` (`τ`).
* Control: `xE_not_mem` (`x ∉ B32`, the fact that makes `1, x` independent).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open LeanVM.Parameters Module Lvm6.PQFields

/-- The generator `x` of `K = GF(2^64)` (the word `2`). -/
noncomputable def xK : K := Lvm.FK.toBF64 Lvm.FK.x

/-- `x` in `E2`. -/
noncomputable def xE : E2 := algebraMap K E2 xK

/-- `x^(2^32) ≠ x` in `K`: `x` does not lie in `GF(2^32)` (the 64 conjugates of `x` are distinct). -/
theorem xK_pow32_ne : xK ^ 2 ^ 32 ≠ xK := by
  intro h
  have hn := Lvm.FK.conj_distinct
  have hinj := List.inj_on_of_nodup_map hn
  have e : Lvm.FK.x ^ 2 ^ 32 = Lvm.FK.x ^ 2 ^ 0 := by
    apply Lvm.FK.toBF64_injective
    rw [Lvm.FK.toBF64_npow, Lvm.FK.toBF64_npow, pow_zero, pow_one]
    exact h
  have := hinj (List.mem_range.2 (by norm_num : 32 < 64)) (List.mem_range.2 (by norm_num : 0 < 64)) e
  omega

/-- An element of `B32` is the image of its real part, and that part is fixed by `2^32`-Frobenius. -/
theorem mem_B32_re {e : E2} (he : e ∈ B32) : e = algebraMap K E2 e.re ∧ e.re ^ 2 ^ 32 = e.re := by
  have h1 : e = algebraMap K E2 e.re := eq_algebraMap_of_im (im_of_mem_B32 he)
  refine ⟨h1, ?_⟩
  have h2 := mem_B32.1 he
  rw [h1, ← map_pow] at h2
  exact (algebraMap K E2).injective h2

/-- `a + b·x = 0` with `a, b` fixed by `2^32`-Frobenius forces `a = b = 0`. -/
theorem eq_zero_of_add_mul_x {a b : K} (ha : a ^ 2 ^ 32 = a) (hb : b ^ 2 ^ 32 = b)
    (h : a + b * xK = 0) : a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hx : xK = -(a / b) := by
      field_simp
      linear_combination h
    apply xK_pow32_ne
    rw [hx, Even.neg_pow ⟨2 ^ 31, by norm_num⟩, div_pow, ha, hb]
    exact (CharTwo.neg_eq _).symm

/-- The four vectors `(1, x, y, x·y)`. -/
noncomputable def bvec : Fin 4 → E2 := ![1, xE, omega, xE * omega]

theorem re_im_alg_mul_omega (k : K) : (algebraMap K E2 k * omega).re = 0 ∧
    (algebraMap K E2 k * omega).im = k := by
  have e : algebraMap K E2 k * omega = k • omega := (Algebra.smul_def k omega).symm
  rw [e, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul]
  simp [omega]

theorem linIndep_bvec : LinearIndependent B32 bvec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨h0, f0⟩ := mem_B32_re (g 0).2
  obtain ⟨h1, f1⟩ := mem_B32_re (g 1).2
  obtain ⟨h2, f2⟩ := mem_B32_re (g 2).2
  obtain ⟨h3, f3⟩ := mem_B32_re (g 3).2
  rw [Fin.sum_univ_four] at hg
  simp only [bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Subfield.smul_def, smul_eq_mul] at hg
  rw [h0, h1, h2, h3] at hg
  set a0 := ((g 0 : E2)).re
  set a1 := ((g 1 : E2)).re
  set a2 := ((g 2 : E2)).re
  set a3 := ((g 3 : E2)).re
  have e : algebraMap K E2 a0 * 1 + algebraMap K E2 a1 * xE + algebraMap K E2 a2 * omega +
      algebraMap K E2 a3 * (xE * omega) =
      algebraMap K E2 (a0 + a1 * xK) + algebraMap K E2 (a2 + a3 * xK) * omega := by
    simp only [xE, map_add, map_mul]; ring
  rw [e] at hg
  have hre := congrArg QuadraticAlgebra.re hg
  have him := congrArg QuadraticAlgebra.im hg
  rw [QuadraticAlgebra.re_add, (re_im_alg_mul_omega _).1] at hre
  rw [QuadraticAlgebra.im_add, (re_im_alg_mul_omega _).2] at him
  simp only [add_zero, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
  have hre' : a0 + a1 * xK = 0 := by simpa using hre
  have him' : a2 + a3 * xK = 0 := by simpa using him
  obtain ⟨z0, z1⟩ := eq_zero_of_add_mul_x f0 f1 hre'
  obtain ⟨z2, z3⟩ := eq_zero_of_add_mul_x f2 f3 him'
  have key : ∀ i : Fin 4, ((g i : E2)).re = 0 → g i = 0 := fun i hi ↦ by
    obtain ⟨hi', -⟩ := mem_B32_re (g i).2
    apply Subtype.ext
    rw [hi', hi, map_zero]; rfl
  intro i
  fin_cases i
  · exact key 0 z0
  · exact key 1 z1
  · exact key 2 z2
  · exact key 3 z3

/-- **FORMAT-HPQ2's basis** `b = (1, x, y, x·y)` of `E2` over `B32`. -/
noncomputable def bFmt : Basis (Fin 4) B32 E2 :=
  basisOfLinearIndependentOfCardEqFinrank linIndep_bvec (by rw [finrank_B32]; rfl)

/-- The four vectors of `bFmt`. -/
theorem bFmt_apply (i : Fin 4) : bFmt i = bvec i := by
  rw [bFmt, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **The coordinates** of `a0 + b0·x + a1·y + b1·x·y` are `(a0, b0, a1, b1)`. -/
theorem bFmt_repr (c : Fin 4 → B32) :
    bFmt.repr ((c 0 : E2) + (c 1 : E2) * xE + (c 2 : E2) * omega + (c 3 : E2) * (xE * omega)) =
      Finsupp.equivFunOnFinite.symm c := by
  have e : (c 0 : E2) + (c 1 : E2) * xE + (c 2 : E2) * omega + (c 3 : E2) * (xE * omega) =
      ∑ i, c i • bFmt i := by
    rw [Fin.sum_univ_four]
    simp only [bFmt_apply, bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Subfield.smul_def, smul_eq_mul, mul_one]
  refine Finsupp.ext fun i ↦ ?_
  rw [e, Basis.repr_sum_self]
  simp

/-- **`τ = bFmt.coord 0`** reads `a0`. -/
theorem bFmt_coord0 (c : Fin 4 → B32) :
    bFmt.coord 0 ((c 0 : E2) + (c 1 : E2) * xE + (c 2 : E2) * omega + (c 3 : E2) * (xE * omega)) = c 0 := by
  rw [Basis.coord_apply, bFmt_repr]; rfl

/-- Control: `x ∉ B32` (the vectors `1, x` are independent over `B32`). -/
theorem xE_not_mem : xE ∉ B32 := fun h ↦ xK_pow32_ne (by
  have := (mem_B32_re h).2
  simpa [xE] using this)

end Lvm6.Whir.PQ.BLD
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Lvm6.Whir.PQ.BLD
open LeanVM.Parameters Module Lvm6.PQFields

/-- `c_x = (x^(2^32) + x)⁻¹` in `Lvm.FK` (matches `2B`'s `Lvm6.QC.PQ2.cXFK`). -/
def cXFK : Lvm.FK := ⟨0x53cad161bf5a89c7⟩

/-- `c_x` in `K = BF64`. -/
noncomputable def cXK : K := Lvm.FK.toBF64 cXFK

private theorem toBF64_sq_aux (a : Lvm.FK) : Lvm.FK.toBF64 (Lvm.FK.sq a) = (Lvm.FK.toBF64 a) ^ 2 := by
  rw [sq, ← Lvm.FK.toBF64_mul]
  congr 1
  exact Lvm.FK.sq_eq_mul a

private theorem toBF64_frob_aux : ∀ (k : ℕ) (a : Lvm.FK),
    Lvm.FK.toBF64 (Lvm.FK.frob k a) = (Lvm.FK.toBF64 a) ^ 2 ^ k
  | 0, a => by simp [Lvm.FK.frob]
  | k + 1, a => by
    rw [Lvm.FK.frob, toBF64_frob_aux k (Lvm.FK.sq a), toBF64_sq_aux, ← pow_mul, pow_succ']

theorem cXFK_mul : cXFK * (Lvm.FK.frob 32 Lvm.FK.x + Lvm.FK.x) = 1 := by
  rw [Lvm.FK.eq_iff_toNat, Lvm.FK.mul_toNat, Lvm.FK.add_toNat, Lvm.FK.frob_toNat]
  decide +kernel

theorem cXFK_b32 : Lvm.FK.frob 32 cXFK = cXFK := by
  rw [Lvm.FK.eq_iff_toNat, Lvm.FK.frob_toNat]
  decide +kernel

theorem cXK_mul : cXK * (xK ^ 2 ^ 32 + xK) = 1 := by
  have h := congrArg Lvm.FK.toBF64 cXFK_mul
  rw [Lvm.FK.toBF64_mul, Lvm.FK.toBF64_add, toBF64_frob_aux, Lvm.FK.toBF64_one] at h
  exact h

theorem cXK_b32 : cXK ^ 2 ^ 32 = cXK := by
  have h := congrArg Lvm.FK.toBF64 cXFK_b32
  rw [toBF64_frob_aux] at h
  exact h

private theorem K_pow_2_64 (a : K) : a ^ 2 ^ 64 = a := by
  have hcard : Fintype.card K = 2 ^ 64 := card_K
  rw [← hcard]
  exact FiniteField.pow_card a

private theorem K_add_pow_2 : ∀ (k : ℕ) (a b : K), (a + b) ^ 2 ^ k = a ^ 2 ^ k + b ^ 2 ^ k
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, K_add_pow_2 k a b]
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination (a ^ 2 ^ k * b ^ 2 ^ k) * h2

private theorem K_add_self (a : K) : a + a = 0 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination a * h2

/-- Pure-forward `B32` high unpack (`w = unpackLoK w + xK * unpackHiK w`). -/
noncomputable def unpackHiK (w : K) : K := cXK * (w ^ 2 ^ 32 + w)

/-- Pure-forward `B32` low unpack (`w = unpackLoK w + xK * unpackHiK w`). -/
noncomputable def unpackLoK (w : K) : K := w + xK * unpackHiK w

theorem unpackHiK_frob (w : K) : (unpackHiK w) ^ 2 ^ 32 = unpackHiK w := by
  rw [unpackHiK, mul_pow, cXK_b32, K_add_pow_2, ← pow_mul,
    show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by norm_num, K_pow_2_64, add_comm]

theorem unpackLoK_frob (w : K) : (unpackLoK w) ^ 2 ^ 32 = unpackLoK w := by
  rw [unpackLoK, K_add_pow_2, mul_pow, unpackHiK_frob]
  have h1 : xK ^ 2 ^ 32 * unpackHiK w = xK * unpackHiK w + (w ^ 2 ^ 32 + w) := by
    have hcx : (xK ^ 2 ^ 32 + xK) * unpackHiK w = w ^ 2 ^ 32 + w := by
      rw [unpackHiK, ← mul_assoc, mul_comm (xK ^ 2 ^ 32 + xK) cXK, cXK_mul, one_mul]
    have : xK ^ 2 ^ 32 * unpackHiK w + xK * unpackHiK w = w ^ 2 ^ 32 + w := by
      simpa [add_mul] using hcx
    have hadd := congrArg (· + xK * unpackHiK w) this
    rw [add_assoc, K_add_self, add_zero] at hadd
    rw [hadd, add_comm]
  rw [h1]
  calc w ^ 2 ^ 32 + (xK * unpackHiK w + (w ^ 2 ^ 32 + w))
      = (w ^ 2 ^ 32 + w ^ 2 ^ 32) + (w + xK * unpackHiK w) := by ring
    _ = w + xK * unpackHiK w := by rw [K_add_self, zero_add]

theorem unpackHiK_mem_B32 (w : K) : algebraMap K E2 (unpackHiK w) ∈ B32 := by
  rw [mem_B32, ← map_pow, unpackHiK_frob]

theorem unpackLoK_mem_B32 (w : K) : algebraMap K E2 (unpackLoK w) ∈ B32 := by
  rw [mem_B32, ← map_pow, unpackLoK_frob]

theorem unpackK_recomp (w : K) : unpackLoK w + xK * unpackHiK w = w := by
  rw [unpackLoK, add_assoc, K_add_self, add_zero]

theorem unpackK_unique {a b : K} (ha : a ^ 2 ^ 32 = a) (hb : b ^ 2 ^ 32 = b) :
    unpackLoK (a + xK * b) = a ∧ unpackHiK (a + xK * b) = b := by
  have hhi : unpackHiK (a + xK * b) = b := by
    rw [unpackHiK, K_add_pow_2, mul_pow, ha, hb]
    have hsum : a + xK ^ 2 ^ 32 * b + (a + xK * b) = (xK ^ 2 ^ 32 + xK) * b := by
      calc a + xK ^ 2 ^ 32 * b + (a + xK * b)
          = (a + a) + (xK ^ 2 ^ 32 + xK) * b := by ring
        _ = (xK ^ 2 ^ 32 + xK) * b := by rw [K_add_self, zero_add]
    rw [hsum, ← mul_assoc, cXK_mul, one_mul]
  refine ⟨?_, hhi⟩
  rw [unpackLoK, hhi, add_assoc, K_add_self, add_zero]

/-- Exact equivalence with `bFmt`: coordinate `0` of `e` is `unpackLoK e.re` (`τ(e)`),
coordinate `1` is `unpackHiK e.re`, coordinate `2` is `unpackLoK e.im`, coordinate `3` is `unpackHiK e.im`. -/
theorem bFmt_coord_unpack (e : E2) :
    ((bFmt.coord 0 e : B32) : E2) = algebraMap K E2 (unpackLoK e.re) ∧
    ((bFmt.coord 1 e : B32) : E2) = algebraMap K E2 (unpackHiK e.re) ∧
    ((bFmt.coord 2 e : B32) : E2) = algebraMap K E2 (unpackLoK e.im) ∧
    ((bFmt.coord 3 e : B32) : E2) = algebraMap K E2 (unpackHiK e.im) := by
  let c : Fin 4 → B32 :=
    ![⟨algebraMap K E2 (unpackLoK e.re), unpackLoK_mem_B32 e.re⟩,
      ⟨algebraMap K E2 (unpackHiK e.re), unpackHiK_mem_B32 e.re⟩,
      ⟨algebraMap K E2 (unpackLoK e.im), unpackLoK_mem_B32 e.im⟩,
      ⟨algebraMap K E2 (unpackHiK e.im), unpackHiK_mem_B32 e.im⟩]
  have he : e = ((c 0 : B32) : E2) + ((c 1 : B32) : E2) * xE +
      ((c 2 : B32) : E2) * omega + ((c 3 : B32) : E2) * (xE * omega) := by
    conv_lhs => rw [eq_re_add_im e, ← unpackK_recomp e.re, ← unpackK_recomp e.im]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, xE, map_add, map_mul]
    ring
  have hrep := bFmt_repr c
  rw [← he] at hrep
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi := congrArg (fun f ↦ f 0) hrep; simp [Module.Basis.coord_apply, hi, c]
  · have hi := congrArg (fun f ↦ f 1) hrep; simp [Module.Basis.coord_apply, hi, c]
  · have hi := congrArg (fun f ↦ f 2) hrep; simp [Module.Basis.coord_apply, hi, c]
  · have hi := congrArg (fun f ↦ f 3) hrep; simp [Module.Basis.coord_apply, hi, c]

end Lvm6.Whir.PQ.BLD
end

-- ===== module TermP1 (ported to every L2: m=9, n=2^17, 16 lanes = Row64, ℓ=80, γ=96, g=256 K-words, w2=17) =====
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.TermP1
open Polynomial Finset ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD
open Lvm6.Whir.PQ.BLD (xK xE unpackLoK unpackHiK unpackLoK_mem_B32 unpackHiK_mem_B32 unpackK_unique bFmt)
open LeanVM.Protocol.Compile
open scoped ENNReal

variable (b : Module.Basis (Fin 4) B32 E2)

def ixi (l : Fin 80) : Fin (159 + 1) := ⟨2 * l, by omega⟩
def ixa (l : Fin 80) : Fin (159 + 1) := ⟨2 * l + 1, by omega⟩

@[irreducible] def smpOKD (s : Fin (159 + 1) → E2) : Bool := decide (∀ l : Fin 80, (s (ixi l)).im ≠ 0)

noncomputable def gen0 : (GensD : Finset E2) := ⟨omega, mem_GensD.2 (by rw [omega_im]; exact one_ne_zero)⟩

noncomputable def coinD (s : Fin (159 + 1) → E2) : (shortD b).Coins := fun l ↦
  (if h : (s (ixi l)).im ≠ 0 then ⟨s (ixi l), mem_GensD.2 h⟩ else gen0, s (ixa l))

noncomputable def ansD (s : Fin (159 + 1) → E2) (v : List E2) : (shortD b).Mod (coinD b s) :=
  Module.AEval.of B32 (Fin 80 → E2) _ fun t ↦ v.getD t 0

theorem zeta'_im {o : OutD} (h : admD o) : (zeta' o).im ≠ 0 := by
  have hc : cE ≠ 0 := by
    rw [cE]; exact (_root_.map_ne_zero (algebraMap B32 E2)).2 (cB_ne_zero (le_refl 4))
  have hre : cE = algebraMap K E2 cE.re := eq_algebraMap_of_im (im_of_mem_B32 (cB 4).2)
  have hre0 : cE.re ≠ 0 := by
    intro h0; rw [h0, map_zero] at hre; exact hc hre
  rw [zeta', hre, ← Algebra.smul_def, QuadraticAlgebra.im_smul, smul_eq_mul]
  exact mul_ne_zero hre0 h

noncomputable def fcD (bo : OutD) (ha : admD bo) : FClaim rowPQ2_17.c' where
  R := FoldMod splitD (zeta' bo)
  gap := P18.bf_gap splitD (zeta'_im ha)
  ψ' i := Ideal.Quotient.mk _ (MuD b bo i)
  v' := vD bo

noncomputable def tau : E2 →ₗ[B32] B32 := b.coord 0
noncomputable def Nz (z : E2) : E2[X] := W4B.map (algebraMap B32 E2) - C z

theorem natDegree_W4map : (W4B.map (algebraMap B32 E2)).natDegree = 16 := by
  rw [natDegree_map, W4B, natDegree_vanB]; norm_num

theorem W4B_monic : W4B.Monic := vanB_monic 4

theorem Nz_monic (z : E2) : (Nz z).Monic := by
  refine Monic.sub_of_left (W4B_monic.map _) (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (W4B_monic.map _).ne_zero, natDegree_W4map]; norm_num

theorem natDegree_Nz (z : E2) : (Nz z).natDegree = 16 := by
  rw [Nz, natDegree_sub_C, natDegree_W4map]

theorem Nz_dvd (z : E2) (G : B32[X]) :
    Nz z ∣ (aeval W4B G).map (algebraMap B32 E2) - C (aeval z G) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := G.map (algebraMap B32 E2))
  refine ⟨q.comp (W4B.map (algebraMap B32 E2)), ?_⟩
  rw [← comp_eq_aeval, Polynomial.map_comp, ← eval_map_algebraMap]
  calc (G.map (algebraMap B32 E2)).comp (W4B.map (algebraMap B32 E2)) -
        C ((G.map (algebraMap B32 E2)).eval z)
      = (G.map (algebraMap B32 E2) - C ((G.map (algebraMap B32 E2)).eval z)).comp
          (W4B.map (algebraMap B32 E2)) := by rw [sub_comp, C_comp]
    _ = Nz z * q.comp (W4B.map (algebraMap B32 E2)) := by
        rw [hq, mul_comp, sub_comp, X_comp, C_comp]; rfl

noncomputable def lamT (z : E2) (g0 : E2[X]) : B32[X] →ₗ[B32] E2 where
  toFun p := cE * ((g0 * p.map (algebraMap B32 E2)) %ₘ Nz z).coeff 15
  map_add' p q := by rw [Polynomial.map_add, mul_add, add_modByMonic, coeff_add, mul_add]
  map_smul' c p := by
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C, RingHom.id_apply, Algebra.smul_def,
      show g0 * (C (algebraMap B32 E2 c) * p.map (algebraMap B32 E2)) =
        algebraMap B32 E2 c • (g0 * p.map (algebraMap B32 E2)) by rw [smul_eq_C_mul]; ring,
      smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    ring

theorem lamT_eq_zero (z : E2) (g0 : E2[X]) {p : B32[X]} (h : Nz z ∣ p.map (algebraMap B32 E2)) :
    lamT z g0 p = 0 := by
  show cE * _ = 0
  rw [(modByMonic_eq_zero_iff_dvd (Nz_monic z)).2 (dvd_mul_of_dvd_right h _), coeff_zero, mul_zero]

theorem lamT_ideal (z : E2) (g0 : E2[X]) {p : B32[X]}
    (hp : p ∈ Ideal.span {aeval splitD.sg (minpoly B32 z)}) : lamT z g0 p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨r, rfl⟩ := hp
  refine lamT_eq_zero z g0 ?_
  rw [Polynomial.map_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

theorem lamT_congr {z : E2} {g0 : E2[X]} {p q : B32[X]}
    (h : (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 z)}) p) = Ideal.Quotient.mk _ q) :
    lamT z g0 p = lamT z g0 q := by
  rw [Ideal.Quotient.eq] at h
  have := lamT_ideal z g0 h
  rwa [map_sub, sub_eq_zero] at this

noncomputable def lamQ (z : E2) (g0 : E2[X]) : FoldMod splitD z →ₗ[B32] E2 where
  toFun m := lamT z g0 (Quotient.out m)
  map_add' m m' := by
    rw [← map_add]
    exact lamT_congr (by rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out])
  map_smul' c m := by
    rw [RingHom.id_apply, ← map_smul]
    refine lamT_congr ?_
    rw [Ideal.Quotient.mk_out, ← Ideal.Quotient.mkₐ_eq_mk B32, map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mk_out]

theorem lamQ_mk (z : E2) (g0 : E2[X]) (p : B32[X]) :
    lamQ z g0 (Ideal.Quotient.mk _ p) = lamT z g0 p :=
  lamT_congr (Ideal.Quotient.mk_out _)

noncomputable def rfun (γ : Fin (95 + 1) → E2) : (Fin 80 → E2) →ₗ[B32] E2 where
  toFun m := ∑ t : Fin 80, γ ⟨t, by omega⟩ * m t
  map_add' m m' := by simp [mul_add, sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply, Subfield.smul_def, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun t _ ↦ by ring

noncomputable def gam0 (γ : Fin (95 + 1) → E2) : E2[X] :=
  ∑ u : Fin 16, C (γ ⟨80 + u, by omega⟩) * (novelB u).map (algebraMap B32 E2)

noncomputable def genc (o : (shortD b).Coins) (bo : OutD) (γ : Fin (95 + 1) → E2) :
    ((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row64) → B32) →ₗ[B32]
      Fin 1 → B32 :=
  LinearMap.pi fun _ ↦ tau b ∘ₗ
    (rfun γ ∘ₗ (Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (o l).1.1).symm.toLinearMap ∘ₗ
        LinearMap.fst B32 _ _ + lamQ (zeta' bo) (gam0 γ) ∘ₗ LinearMap.snd B32 _ _) ∘ₗ
      LinearMap.fst B32 _ _

/-! ## Pure-forward `K`-word `g` wire encoding (`256` `K`-words, `w_k = g_{2k} + x·g_{2k+1}`, `g_511 = 0`) -/

theorem sum_testBit : ∀ (k c : ℕ), c < 2 ^ k → ∑ i ∈ range k, (if c.testBit i then 2 ^ i else 0) = c
  | 0, c, hc => by simp at hc; simp [hc]
  | k + 1, c, hc => by
    rw [sum_range_succ']
    have ih := sum_testBit k (c / 2) (by rw [pow_succ] at hc; omega)
    have e : ∀ i ∈ range k, (if c.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (if (c / 2).testBit i then 2 ^ i else 0) := fun i _ ↦ by
      rw [Nat.testBit_succ]; split_ifs <;> ring
    rw [sum_congr rfl e, ← mul_sum, ih]
    have := Nat.div_add_mod c 2
    split_ifs with h <;> simp at h <;> omega

/-- Novel basis polynomials `novel9 c` for `c < 512 = 2^9`. -/
noncomputable def novel9 (c : ℕ) : B32[X] := ∏ i ∈ range 9, if c.testBit i then WhB i else 1

theorem natDegree_novel9_le {c : ℕ} (hc : c < 2 ^ 9) : (novel9 c).natDegree ≤ c := by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ range 9, (if c.testBit i then WhB i else 1).natDegree ≤
      if c.testBit i then 2 ^ i else 0 := fun i _ ↦ by
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (natDegree_vanB i).le
    · simp
  exact (sum_le_sum this).trans (sum_testBit 9 c hc).le

/-- Pure-forward `B32` coefficient `c` unpacked from `K`-word list `rv` (`w_k = g_{2k} + x·g_{2k+1}`). -/
noncomputable def b32At (rv : List K) (c : ℕ) : B32 :=
  if c % 2 = 0 then ⟨algebraMap K E2 (unpackLoK (rv.getD (c / 2) 0)), unpackLoK_mem_B32 _⟩
  else ⟨algebraMap K E2 (unpackHiK (rv.getD (c / 2) 0)), unpackHiK_mem_B32 _⟩

/-- Response guard: top `B32` slot `g_511 = unpackHiK (rv[255]) = 0`. -/
noncomputable def respOKD (rv : List K) : Bool := decide (unpackHiK (rv.getD 255 0) = 0)

/-- Response polynomial over `B32` of degree `< 511 = rowPQ2_17.d`. -/
noncomputable def respB (rv : List K) : B32[X] := ∑ c ∈ range 511, C (b32At rv c) * novel9 c

theorem respB_degree (rv : List K) : (respB rv).degree < 511 := by
  have : (respB rv).natDegree ≤ 510 := natDegree_sum_le_of_forall_le _ _ fun c hc ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novel9_le (by simp at hc; omega)).trans (by simp at hc; omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (510 : ℕ) < 511))

noncomputable def respG (rv : List K) : Fin 1 → degreeLT B32 511 :=
  fun _ ↦ ⟨respB rv, mem_degreeLT.2 (respB_degree rv)⟩

noncomputable def RespD (rv : List K) : E2[X] := (respB rv).map (algebraMap B32 E2)

/-- Pack `g : ℕ → B32` into `256` `K`-words via `w_k = g_{2k} + x·g_{2k+1}`. -/
noncomputable def wordsOf (g : ℕ → B32) : List K :=
  List.ofFn fun k : Fin 256 ↦ (g (2 * k) : E2).re + xK * (g (2 * k + 1) : E2).re

private theorem getD_ofFn_gen {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

theorem b32At_wordsOf (g : ℕ → B32) {c : ℕ} (hc : c < 512) : b32At (wordsOf g) c = g c := by
  have hk : c / 2 < 256 := by omega
  have hw : (wordsOf g).getD (c / 2) 0 =
      (g (2 * (c / 2)) : E2).re + xK * (g (2 * (c / 2) + 1) : E2).re :=
    getD_ofFn_gen (fun k : Fin 256 ↦ (g (2 * k) : E2).re + xK * (g (2 * k + 1) : E2).re) 0 hk
  have h0 := Lvm6.Whir.PQ.BLD.mem_B32_re (g (2 * (c / 2))).2
  have h1 := Lvm6.Whir.PQ.BLD.mem_B32_re (g (2 * (c / 2) + 1)).2
  have hu := unpackK_unique h0.2 h1.2
  unfold b32At
  split_ifs with h
  · apply Subtype.ext
    change algebraMap K E2 (unpackLoK ((wordsOf g).getD (c / 2) 0)) = (g c : E2)
    rw [hw, hu.1, ← h0.1, show 2 * (c / 2) = c by omega]
  · apply Subtype.ext
    change algebraMap K E2 (unpackHiK ((wordsOf g).getD (c / 2) 0)) = (g c : E2)
    rw [hw, hu.2, ← h1.1, show 2 * (c / 2) + 1 = c by omega]

theorem respOKD_wordsOf (g : ℕ → B32) (h511 : g 511 = 0) : respOKD (wordsOf g) = true := by
  have h := b32At_wordsOf g (c := 511) (by omega)
  rw [b32At] at h
  simp only [show ¬ (511 % 2 = 0) by decide, ↓reduceIte, show 511 / 2 = 255 by decide] at h
  have hval : algebraMap K E2 (unpackHiK ((wordsOf g).getD 255 0)) = 0 := by
    have := congrArg Subtype.val h
    simpa [h511] using this
  have h0 : unpackHiK ((wordsOf g).getD 255 0) = 0 :=
    (algebraMap K E2).injective (by simpa using hval)
  rw [respOKD, decide_eq_true_iff]
  exact h0

theorem respD_wordsOf (g : ℕ → B32) :
    RespD (wordsOf g) = (∑ c ∈ range 511, C (g c) * novel9 c).map (algebraMap B32 E2) := by
  rw [RespD, respB]
  refine congrArg (Polynomial.map _) (sum_congr rfl fun c hc ↦ ?_)
  rw [b32At_wordsOf g (by have := mem_range.1 hc; omega)]

/-! ## Named array `N2 b` and terminal `V2 b` at `every` L2 -/

noncomputable def psD (bo : OutD) : Row64 → FoldMod splitD (zeta' bo) :=
  fun i ↦ Ideal.Quotient.mk _ (MuD b bo i)

noncomputable def qwD (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (x : Fin (2 ^ 17)) : E2 :=
  ((genc b (coinD b s) bo γ (ProjQuotientTest.word (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) x) 0 : B32) : E2)

theorem qwD_col (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (x : Fin (2 ^ 17)) :
    qwD b g s v bo γ x = qwD b (fun u _ ↦ g u x) s v bo γ x := by
  unfold qwD
  have e : rereadU b g x = rereadU b (fun u _ ↦ g u x) x := rfl
  simp only [ProjQuotientTest.word, e]

open Classical in
def GoodPhi (g : Wd E2 (2 ^ 17) (0 + 4)) (o : (shortD b).Coins) (v : (shortD b).Mod o)
    (φs : Option (Vec B32 Row64)) : Prop :=
  (∀ φ ∈ φs, Cand rowPQ2_17.d (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) rowPQ2_17.A rowPQ2_17.r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B32 R'] [Module B32[X] R'] [IsScalarTower B32 B32[X] R']
      [Finite R'], Gap B32 R' rowPQ2_17.c' → ∀ (ψ' : Row64 → R') (v' : R'),
      PolyMultLevels.Pr (fun γ : ((shortD b).Mod o × R') × ((∅ : Finset Row64) → B32) →ₗ[B32]
          Fin rowPQ2_17.s → B32 ↦
        ¬ Found rowPQ2_17.d (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) rowPQ2_17.A rowPQ2_17.r
          rowPQ2_17.r₀ ∅ ((shortD b).psi o) v ψ' v' φs γ) ≤ dy rowPQ2_17.tγ

open Classical in
noncomputable def nmD (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) :
    Option (E2[X] × Tup E2 (0 + 4)) :=
  if h : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs then
    (h.choose.filter fun φ ↦ decide (nrm rowPQ2_17.d φ ≤ rowPQ2_17.r₀)).map (liftV b)
  else none

noncomputable def kerD (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (_γ : Fin (95 + 1) → E2) (S : Finset (Fin (2 ^ 17))) : Set (E2[X] × Tup E2 (0 + 4)) :=
  liftV b '' (NS rowPQ2_17.d (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) S : Set (Vec B32 Row64))

theorem nmD_some {g : Wd E2 (2 ^ 17) (0 + 4)} {s : Fin (159 + 1) → E2} {v : List E2} {D : E2[X]}
    {P : Tup E2 (0 + 4)} (h : nmD b g s v = some (D, P)) :
    ∃ φs φ, GoodPhi b g (coinD b s) (ansD b s v) φs ∧ φs = some φ ∧
      nrm rowPQ2_17.d φ ≤ rowPQ2_17.r₀ ∧ liftV b φ = (D, P) := by
  unfold nmD at h
  split_ifs at h with hφ
  refine ⟨hφ.choose, ?_⟩
  rcases e : hφ.choose with _ | φ
  · rw [e] at h; simp at h
  · rw [e] at h
    simp only [Option.filter, Option.map_eq_some_iff] at h
    obtain ⟨φ', h1, h2⟩ := h
    split_ifs at h1 with hn
    cases h1
    exact ⟨φ, by rw [← e]; exact hφ.choose_spec, rfl, of_decide_eq_true hn, h2⟩

theorem nmD_bd (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (D : E2[X])
    (P : Tup E2 (0 + 4)) (h : nmD b g s v = some (D, P)) :
    D.Monic ∧ PinBounds 511 3 D P := by
  obtain ⟨φs, φ, hg, rfl, hn, hl⟩ := nmD_some b h
  have hcand := hg.1 φ rfl
  have hmon : φ.1.Monic := hcand.1.1
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 511) ≤ 3 := hn
  have hD : D = φ.1.map (algebraMap B32 E2) := (Prod.mk.inj hl).1.symm
  have hP : P = liftT b φ.2 := (Prod.mk.inj hl).2.symm
  rw [hD, hP]
  refine ⟨hmon.map _, natDegree_map_le.trans ((le_max_left _ _).trans hn'), fun u ↦ ?_⟩
  exact natDegree_sum_le_of_forall_le _ _ fun t _ ↦ (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 511) (mem_univ (u, t))).trans
      ((le_max_right _ _).trans hn')
    omega))

theorem natDegree_divByMonic_le' (p q : E2[X]) : (p /ₘ q).natDegree ≤ p.natDegree := by
  by_cases hq : q.Monic
  · rw [Polynomial.natDegree_divByMonic p hq]; exact Nat.sub_le _ _
  · rw [divByMonic_eq_of_not_monic p hq, natDegree_zero]; exact Nat.zero_le _

/-- **Deployed `every` L2 named array `N2 b`** (`n = 2^17`, `16` lanes, `dc = 511`, `r₀ = 3`,
`d = 514 ≤ 515 = mid1.L.d'`, `ks = 159`, `kg = 95`, `nr = 256`). -/
noncomputable def N2 : NamedIface E2 (2 ^ 17) (0 + 4) 159 OutD where
  dom := Lvm6.Subfield32.Deployed.domE 17 (by norm_num)
  dc := 511
  r₀ := 3
  ms := 170
  Θ := 1024
  d := 514
  na := 80
  kg := 95
  nr := 256
  post := id
  rd_deg D P hPB u := (natDegree_divByMonic_le' (P u) D).trans (hPB.2 u)
  smpOK := smpOKD
  adm := admD
  ClF := ClFD b
  nm := nmD b
  nm_bd := nmD_bd b
  respOK := respOKD
  Resp := RespD
  qw := qwD b
  ker := kerD b
  N₁ := ENNReal.ofReal (dy rowPQ2_17.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (159 + 1)
  Nγ := ENNReal.ofReal (dy rowPQ2_17.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (95 + 1)

/-- Verifier evaluation of the projected quotient word at an opened row of commitment `2`. -/
noncomputable def pvD (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (95 + 1) → E2)
    (ps : Fin 17 → Fin (2 ^ 17)) (rows : List (List K)) (r : Fin 17) : E2 :=
  qwD b (fun u _ ↦ Lvm6.Whir.laneVal false (Lvm6.Whir.rowAt rows r) (LeanVM.Protocol.Whir.bitsToNat u))
    s v bo γ (ps r)

/-- **Deployed `every` L2 terminal `V2 b`** (`n = 2^17`, `4` lane bits, `ks = 159`, `gγ = 4`, `gq = 17`,
`i = 2`, `kq = 2`, `t = 17`, `cc = 7` positions/draw). -/
noncomputable def V2 : FinPQ Lvm6.Subfield32.Deployed.WtEB32 (2 ^ 17) 4 159 where
  β := OutD
  N := N2 b
  gγ := 4
  gq := 17
  i := 2
  kq := 2
  t := 17
  pos := posE2 17 7 3 17 (by decide) (by decide)
  card_pos := card_posE2 (h := 17) (c := 7) (d := 3) (t := 17) (by decide) (by decide) (by decide)
  inner := CNPD.innerD
  pv := pvD b
  word := Lvm6.Whir.wordE false 2 (0 + 4) 17
  WOK := Lvm6.Subfield32.Deployed.wokEB32 9 4

/-! ## Injectivity of `genc`, `gammaGood_of_found`, `smpCount_V2`, and `hread_V2` -/

theorem tau_nondeg {δ : E2} (h : ∀ e, tau b (δ * e) = 0) : δ = 0 := by
  by_contra hδ
  have := h (δ⁻¹ * b 0)
  rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, tau, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  exact one_ne_zero this

theorem genc_r (o : (shortD b).Coins) (bo : OutD) (γ : Fin (95 + 1) → E2) (m : Fin 80 → E2) :
    genc b o bo γ ((Module.AEval.of B32 (Fin 80 → E2) (fun l ↦ (o l).1.1) m, 0), 0) 0 =
      tau b (rfun γ m) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem genc_q (o : (shortD b).Coins) (bo : OutD) (γ : Fin (95 + 1) → E2) (q : FoldMod splitD (zeta' bo)) :
    genc b o bo γ ((0, q), 0) 0 = tau b (lamQ (zeta' bo) (gam0 γ) q) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, zero_add]

theorem rfun_single (γ : Fin (95 + 1) → E2) (t : Fin 80) (e : E2) :
    rfun γ (Pi.single t e) = γ ⟨t, by omega⟩ * e := by
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t (fun t' _ h ↦ by rw [Pi.single_eq_of_ne h, mul_zero])
    (fun h ↦ (h (mem_univ t)).elim), Pi.single_eq_same]

theorem lamT_sub (z : E2) (g0 g0' : E2[X]) (p : B32[X]) :
    lamT z g0 p - lamT z g0' p = lamT z (g0 - g0') p := by
  show cE * _ - cE * _ = cE * _
  rw [sub_mul, sub_modByMonic, coeff_sub, mul_sub]

theorem modByMonic_congr {N a c : E2[X]} (hN : N.Monic) (h : N ∣ a - c) : a %ₘ N = c %ₘ N := by
  rw [← sub_eq_zero, ← sub_modByMonic]
  exact (modByMonic_eq_zero_iff_dvd hN).2 h

theorem eq_zero_of_top {N δ : E2[X]} (hN : N.Monic) (hd : N.natDegree = 16) (hδ : δ.degree < 16)
    (h : ∀ k, ((δ * X ^ k) %ₘ N).coeff 15 = 0) : δ = 0 := by
  by_contra h0
  have hn : δ.natDegree ≤ 15 := by
    have := (degree_eq_natDegree h0) ▸ hδ
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hk := h (15 - δ.natDegree)
  have hdeg : (δ * X ^ (15 - δ.natDegree)).degree < N.degree := by
    rw [degree_eq_natDegree hN.ne_zero, hd, degree_mul, degree_X_pow, degree_eq_natDegree h0]
    exact_mod_cast (by omega : δ.natDegree + (15 - δ.natDegree) < 16)
  rw [(modByMonic_eq_self_iff hN).2 hdeg, coeff_mul_X_pow'] at hk
  simp only [show 15 - δ.natDegree ≤ 15 from by omega, ite_true,
    show 15 - (15 - δ.natDegree) = δ.natDegree from by omega, coeff_natDegree] at hk
  exact h0 (leadingCoeff_eq_zero.1 hk)

theorem natDegree_novelB_map {u : ℕ} (hu : u < 16) : ((novelB u).map (algebraMap B32 E2)).natDegree = u := by
  rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective, natDegree_novelB hu]

theorem degree_gam0_sub (γ γ' : Fin (95 + 1) → E2) : (gam0 γ - gam0 γ').degree < 16 := by
  have : (gam0 γ - gam0 γ').natDegree ≤ 15 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (15 : ℕ) < 16))

theorem gam0_inj {γ γ' : Fin (95 + 1) → E2} (h : gam0 γ = gam0 γ') (u : Fin 16) :
    γ ⟨80 + u, by omega⟩ = γ' ⟨80 + u, by omega⟩ := by
  have hli := linIndep_of_natDegree (R := E2) (fun u : Fin 16 ↦ (novelB u).map (algebraMap B32 E2))
    (fun u ↦ by
      intro h0
      have := natDegree_novelB_map (u := u) u.isLt
      rw [h0, natDegree_zero] at this
      exact novelB_ne_zero u (by
        have h1 : (novelB u).map (algebraMap B32 E2) = 0 := h0
        exact (Polynomial.map_eq_zero_iff (algebraMap B32 E2).injective).1 h1))
    (fun u ↦ natDegree_novelB_map u.isLt)
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun u ↦ γ ⟨80 + u, by omega⟩ - γ' ⟨80 + u, by omega⟩) (by
    rw [← sub_eq_zero] at h
    rw [← h, gam0, gam0, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_C_mul, C_sub, sub_mul])
  exact sub_eq_zero.1 (this u)

theorem lamT_aeval_mul (z : E2) (δ : E2[X]) (G : B32[X]) (k : ℕ) :
    lamT z δ (aeval W4B G * X ^ k) = cE * (aeval z G * ((δ * X ^ k) %ₘ Nz z).coeff 15) := by
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have hd : Nz z ∣ δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) -
      C (aeval z G) * (δ * X ^ k) := by
    rw [show δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) - C (aeval z G) * (δ * X ^ k) =
      ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * (δ * X ^ k) by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd z G) _
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, modByMonic_congr (Nz_monic z) hd,
    ← smul_eq_C_mul, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem mem_range_aeval {z e : E2} (hz : z.im ≠ 0) : ∃ G : B32[X], aeval z G = e := by
  have hgen : IntermediateField.adjoin B32 {z} = ⊤ := (isGen_B32_iff _).2 hz
  have he : e ∈ Algebra.adjoin B32 {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨G, rfl⟩ := he
  exact ⟨G, rfl⟩

theorem cE_ne_zero : cE ≠ 0 := by rw [cE]; exact (_root_.map_ne_zero (algebraMap B32 E2)).2 (cB_ne_zero (le_refl 4))

theorem genc_inj (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) : Function.Injective (genc b o bo) := by
  intro γ γ' h
  have h1 : ∀ t : Fin 80, γ ⟨t, by omega⟩ = γ' ⟨t, by omega⟩ := fun t ↦ by
    apply sub_eq_zero.1
    apply tau_nondeg b
    intro e
    have h0 := congrArg (fun f ↦ f ((Module.AEval.of B32 (Fin 80 → E2) (fun l ↦ (o l).1.1) (Pi.single t e), 0), 0) 0) h
    rw [genc_r, genc_r, rfun_single, rfun_single, ← sub_eq_zero, ← map_sub, ← sub_mul] at h0
    exact h0
  have h2 : gam0 γ = gam0 γ' := by
    apply sub_eq_zero.1
    refine eq_zero_of_top (Nz_monic (zeta' bo)) (natDegree_Nz _) (degree_gam0_sub γ γ') fun k ↦ ?_
    have hz := zeta'_im ha
    have hmul : cE * ((gam0 γ - gam0 γ') * X ^ k %ₘ Nz (zeta' bo)).coeff 15 = 0 := by
      apply tau_nondeg b
      intro e
      obtain ⟨G, hG⟩ := mem_range_aeval (e := e) hz
      have h0 := congrArg (fun f ↦ f ((0, Ideal.Quotient.mk _ (aeval W4B G * X ^ k)), 0) 0) h
      rw [genc_q, genc_q, lamQ_mk, lamQ_mk, ← sub_eq_zero, ← map_sub, lamT_sub, lamT_aeval_mul, hG] at h0
      convert h0 using 2; ring
    exact (mul_eq_zero.1 hmul).resolve_left cE_ne_zero
  funext j
  by_cases hj : (j : ℕ) < 80
  · exact h1 ⟨j, hj⟩
  · have := gam0_inj h2 ⟨j - 80, by omega⟩
    have e : (⟨80 + ((j : ℕ) - 80), by omega⟩ : Fin (95 + 1)) = j := Fin.ext (by simp; omega)
    simpa only [e] using this

theorem foldMod_monic (bo : OutD) (_ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).Monic := by
  rw [← comp_eq_aeval]
  exact (minpoly.monic (IsIntegral.of_finite B32 _)).comp W4B_monic
    (by rw [show splitD.sg = W4B from rfl, W4B, natDegree_vanB]; norm_num)

theorem foldMod_natDegree (bo : OutD) (ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).natDegree = 64 := by
  rw [← comp_eq_aeval, natDegree_comp, P17a.natDegree_minpoly_of_gen ((isGen_B32_iff _).2 (zeta'_im ha)),
    show splitD.sg = W4B from rfl, W4B, natDegree_vanB]
  norm_num

theorem finrank_foldMod (bo : OutD) (ha : admD bo) :
    Module.finrank B32 (FoldMod splitD (zeta' bo)) = 64 := by
  show Module.finrank B32 (AdjoinRoot (aeval splitD.sg (minpoly B32 (zeta' bo)))) = 64
  rw [(AdjoinRoot.powerBasis' (foldMod_monic bo ha)).finrank, AdjoinRoot.powerBasis'_dim,
    foldMod_natDegree bo ha]

theorem finrank_mod (o : (shortD b).Coins) : Module.finrank B32 ((shortD b).Mod o) = 320 := by
  rw [← (Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (o l).1.1).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_B32]

theorem card_hom_le (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) :
    Fintype.card (((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row64) → B32) →ₗ[B32]
      Fin 1 → B32) ≤ Fintype.card (Fin (95 + 1) → E2) := by
  have : Module.Finite B32 ((shortD b).Mod o) := Module.Finite.of_finite
  have : Module.Finite B32 (FoldMod splitD (zeta' bo)) := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := B32), Module.finrank_linearMap, Module.finrank_prod,
    Module.finrank_prod, finrank_mod, finrank_foldMod bo ha, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, card_B32, Fintype.card_fun, card_E2]
  have e0 : Fintype.card (∅ : Finset Row64) = 0 := by simp
  rw [e0, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]

theorem liftV_injective : Function.Injective (liftV b) := by
  intro χ χ' h
  simp only [liftV, Prod.mk.injEq] at h
  have h1 := Polynomial.map_injective _ (algebraMap B32 E2).injective h.1
  have h2 : χ.2 = χ'.2 := by
    rw [← coordTuple_liftT b χ.2, ← coordTuple_liftT b χ'.2, h.2]
  exact Prod.ext h1 h2

theorem liftV_zero : liftV b 0 = (0, 0) := by
  simp only [liftV, Prod.fst_zero, Prod.snd_zero, Polynomial.map_zero, Prod.mk.injEq, true_and]
  funext r
  simp [liftT]

theorem liftV_smul (f : B32[X]) (φ : Vec B32 Row64) :
    liftV b (f • φ) = (f.map (algebraMap B32 E2) * (liftV b φ).1,
      fun u ↦ f.map (algebraMap B32 E2) * (liftV b φ).2 u) := by
  simp only [liftV, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Polynomial.map_mul, Prod.mk.injEq,
    true_and]
  funext r
  simp only [liftT, Pi.smul_apply, smul_eq_mul, Polynomial.map_mul, mul_sum]
  exact sum_congr rfl fun t _ ↦ by ring

theorem fitsAt_of_fits (g : Wd E2 (2 ^ 17) (0 + 4)) (φ : Vec B32 Row64) (hm : φ.1.Monic)
    (hn : nrm 511 φ ≤ 3) (x : Fin (2 ^ 17)) (hx : Fits (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) φ x) :
    FitsAt (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) g (liftV b φ).1 (liftV b φ).2 x := by
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 511) ≤ 3 := hn
  have hb : φ.1.natDegree ≤ 3 ∧ ∀ u, (φ.2 u).natDegree ≤ 511 + 3 := ⟨(le_max_left _ _).trans hn', fun u ↦ by
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 511) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  exact (Lvm6.Whir.PQ.p16 b g {x} φ.1 φ.2 511 3 hm (fun y hy u ↦ by
    rw [Finset.mem_singleton] at hy; subst hy; exact hx u) hb).1.2 x (Finset.mem_singleton_self x)

set_option maxRecDepth 8000 in
theorem agrees_of_agreeSet (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (rv : List K) (p : Fin (2 ^ 17))
    (hp : p ∈ agreeSet (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) (RespD rv) (qwD b g s v bo γ)) :
    Agrees rowPQ2_17.d (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) ∅
      (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo)
      (genc b (coinD b s) bo γ) (respG rv) p := by
  rw [agreeSet, mem_filter] at hp
  have h := hp.2
  rw [qwD, RespD, domE_eq_domB 17 (by norm_num), eval_map, eval₂_at_apply] at h
  intro a
  have ha0 : a = 0 := Subsingleton.elim _ _
  subst ha0
  apply Subtype.val_injective
  have e1 : (respG rv 0 : B32[X]) = respB rv := rfl
  rw [e1]
  exact h

attribute [local instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin

open Classical in
set_option maxRecDepth 8000 in
theorem gammaGood_of_found (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2)
    (hg : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs)
    (hF : Found rowPQ2_17.d (fun p ↦ domB 17 (by norm_num) p) (rereadU b g) rowPQ2_17.A rowPQ2_17.r
      rowPQ2_17.r₀ ∅ ((shortD b).psi (coinD b s)) (ansD b s v) (psD b bo) (vD bo) hg.choose
      (genc b (coinD b s) bo γ)) :
    GammaGood (N2 b) g s v bo γ := by
  intro rv _ S hS hc
  have hS' : S ⊆ agreeSet (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) (RespD rv) (qwD b g s v bo γ) := hS
  obtain ⟨φ, hφ, ⟨hn, hm⟩, hd, hne, hmul⟩ := hF (respG rv) S
    (fun p _ q _ h ↦ domB_injective 17 (by norm_num) h) hc
    (fun p hp ↦ agrees_of_agreeSet b g s v bo γ rv p (hS' hp))
  have hcand := hg.choose_spec.1 φ hφ
  have hnm : nmD b g s v = some (liftV b φ) := by
    unfold nmD
    rw [dif_pos hg, hφ]
    simp [Option.filter, hn]
  refine ⟨(liftV b φ).1, (liftV b φ).2, hnm, ⟨φ, rfl, hd⟩, ?_, ?_, ?_⟩
  · have hmis : (S.filter fun x ↦ ¬ FitsAt (N2 b).dom g (liftV b φ).1 (liftV b φ).2 x).card ≤ (N2 b).ms := by
      refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (le_trans (Nat.le_add_left _ _) hm)
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, fun hfit ↦ hx.2 (fitsAt_of_fits b g φ hcand.1.1 hn x hfit)⟩
    have hsum : (S.filter (FitsAt (N2 b).dom g (liftV b φ).1 (liftV b φ).2)).card +
        (S.filter fun x ↦ ¬ FitsAt (N2 b).dom g (liftV b φ).1 (liftV b φ).2 x).card = S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    omega
  · obtain ⟨χ, hχ, hχ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨liftV b χ, ⟨χ, hχ, rfl⟩, ?_⟩
    intro heq
    change liftV b χ = (0, 0) at heq
    rw [← liftV_zero b] at heq
    exact hχ0 (liftV_injective b heq)
  · rintro χ ⟨χ', hχ', rfl⟩
    obtain ⟨f, rfl⟩ := hmul χ' hχ'
    exact ⟨f.map (algebraMap B32 E2), liftV_smul b f φ⟩

theorem coinD_fst {s : Fin (159 + 1) → E2} (hs : smpOKD s = true) (l : Fin 80) :
    ((coinD b s l).1 : E2) = s (ixi l) := by
  have hall : ∀ l : Fin 80, (s (ixi l)).im ≠ 0 := by
    unfold smpOKD at hs; exact of_decide_eq_true hs
  show ((if h : (s (ixi l)).im ≠ 0 then (⟨s (ixi l), mem_GensD.2 h⟩ : (GensD : Finset E2)) else gen0 :
    (GensD : Finset E2)) : E2) = s (ixi l)
  rw [dif_pos (hall l)]

theorem coinD_injOn : Set.InjOn (coinD b) {s | smpOKD s = true} := by
  intro s hs s' hs' h
  funext k
  have hl : (k : ℕ) / 2 < 80 := by omega
  have h1 := congrArg (fun c ↦ ((c ⟨k / 2, hl⟩).1 : E2)) h
  have h2 := congrArg (fun c ↦ (c ⟨k / 2, hl⟩).2) h
  rw [coinD_fst b hs, coinD_fst b hs'] at h1
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have e : ixi ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixi]; omega)
    rwa [e] at h1
  · have e : ixa ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixa]; omega)
    rw [← e]; exact h2

theorem card_coins_le : Fintype.card (shortD b).Coins ≤ Fintype.card E2 ^ (159 + 1) := by
  rw [Fintype.card_pi]
  have : ∀ l : Fin 80, Fintype.card (((shortD b).A l : Finset E2) × E2) ≤ Fintype.card E2 ^ 2 :=
    fun l ↦ by
      rw [Fintype.card_prod, Fintype.card_coe, sq]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  calc ∏ l : Fin 80, Fintype.card (((shortD b).A l : Finset E2) × E2)
      ≤ ∏ _l : Fin 80, Fintype.card E2 ^ 2 := Finset.prod_le_prod' fun l _ ↦ this l
    _ = Fintype.card E2 ^ (159 + 1) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

theorem card_le_of_injOn' {A C : Type} [Fintype A] [Fintype C] (T : Finset A) (enc : A → C)
    (hinj : Set.InjOn enc T) (bad : C → Prop) (hbad : ∀ a ∈ T, bad (enc a)) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ} (hc : Fintype.card C ≤ M) :
    (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  classical
  have h1 : T.card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp; exact hbad a ha) hinj
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show T.card = 0 by omega, Nat.cast_zero]
    exact bot_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : (T.card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key

theorem of_mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst s) : p a :=
  ((@Finset.mem_filter α p inst s a).1 h).2

open Classical in
theorem smpGood_of (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2)
    (hgood : ∀ v : (shortD b).Mod (coinD b s), ∃ φs, GoodPhi b g (coinD b s) v φs) :
    SmpGood (N2 b) g s := by
  intro v bo ha
  have hg := hgood (ansD b s v)
  have hP := hg.choose_spec.2 (FoldMod splitD (zeta' bo)) (P18.bf_gap splitD (zeta'_im ha)) (psD b bo) (vD bo)
  have hc : Fintype.card (((shortD b).Mod (coinD b s) × FoldMod splitD (zeta' bo)) ×
      ((∅ : Finset Row64) → B32) →ₗ[B32] Fin 1 → B32) ≤ Fintype.card E2 ^ (95 + 1) :=
    (card_hom_le b (coinD b s) bo ha).trans (by rw [Fintype.card_fun, Fintype.card_fin])
  refine (card_le_of_injOn' _ (fun γ ↦ genc b (coinD b s) bo γ) (fun γ _ γ' _ h ↦ genc_inj b _ bo ha h) _
    (fun γ hγ hF ↦ (of_mem_filter' hγ) (gammaGood_of_found b g s v bo γ hg hF)) hP hc).trans
    (le_of_eq ?_)
  push_cast
  rfl

open Classical in
theorem names_D (g : Wd E2 (2 ^ 17) (0 + 4)) :
    PolyMultLevels.Pr (fun o : (shortD b).Coins ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs) ≤
      dy rowPQ2_17.t₁ :=
  p17a_PQ2_17 b ∅ g

theorem smpOK_N2 : (N2 b).smpOK = smpOKD := rfl

/-- **PROVED**: `SmpCount (N2 b)` at `every` L2 (`n = 2^17`, `ℓ = 80`, `Row64`). -/
theorem smpCount_V2 : SmpCount (N2 b) := by
  intro g
  refine (card_le_of_injOn' _ (coinD b) (fun s hs s' hs' h ↦
    coinD_injOn b (of_mem_filter' hs).1 (of_mem_filter' hs').1 h) _
    (fun s hs hgood ↦ (of_mem_filter' hs).2 (smpGood_of b g s hgood))
    (names_D b g) (card_coins_le b)).trans (le_of_eq ?_)
  push_cast
  rfl

/-- **PROVED**: `FinOKPQ.hread` for `V2 b` via `Lvm6.Whir.rowAt_of_answer`. -/
theorem hread_V2 : ∀ h, (commits h).length = (V2 b).i + 1 → ∀ s v bo γ ps rows,
    answer h (V2 b).i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      (V2 b).pv s v bo γ ps rows = fun k ↦ (V2 b).N.qw ((V2 b).word (commits h)) s v bo γ (ps k) := by
  intro h _ s v bo γ ps rows hans
  funext k
  obtain ⟨c, hc, hrow⟩ := Lvm6.Whir.rowAt_of_answer hans k
  refine Eq.trans ?_ (qwD_col b ((V2 b).word (commits h)) s v bo γ (ps k)).symm
  unfold V2 pvD
  refine congrArg (fun g ↦ qwD b g s v bo γ (ps k)) ?_
  funext u _
  dsimp only [V2] at hc hrow
  simp only [Lvm6.Whir.wordE, hc]
  exact congrArg (fun r ↦ Lvm6.Whir.laneVal false r _) hrow

/-- **PROVED**: `FinOKPQ εW (V2 b)` from `InnerSpec` and `InnerSpecU` (discharged in `HPQ2VS`). -/
theorem finOK_V2 (hinner : InnerSpec εW (V2 b)) (hinnerU : InnerSpecU εW (V2 b)) :
    FinOKPQ εW (V2 b) where
  hgγ := by show 4 ≤ 64; decide
  hgq := by show 17 ≤ 64; decide
  hsmp := smpCount_V2 b
  heγ := lt_of_le_of_lt gam_esc_le εW_lt_one
  heγT := gam_esc_le
  hinner := hinner
  hinnerU := hinnerU
  heq := lt_of_le_of_lt query_esc_le εW_lt_one
  heqT := query_esc_le
  hread := hread_V2 b

/-! ## 3-level `every` (`M = 22`) H-PQ2 ladder: `mid0 -> mid1PQ_17 -> V2 b` -/

/-- Level 1 (`ht = 18`, `4` folds, `t = 46`, `gQ = 16`, `gs = 1`) bridging `WtE` (`ptK`) to `WtEB32` (`B32`). -/
noncomputable def mid1PQ_17 : MidLvPQ WtE Lvm6.Subfield32.Deployed.WtEB32 (2 ^ 18) 4 (2 ^ 17) 4 159 where
  L := Lvm6.Subfield32.Deployed.tailE2_L1toL2 12 4 18 9 4 17 6 46 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  g := mid1.g
  gs := 1
  gQ := 16
  ht := 17
  wd := 32
  i := 1
  t₀ := 1
  par := mid1.par
  vals := mid1.vals
  wGlue := fun w o ↦ (9, fun y ↦ w.2 y + ∑ k : Fin 46, o.lam ^ ((k : ℕ) + 1) * colL 13 (o.ps k) y)
  word := mid1.word
  WOK := mid1.WOK

/-- **PROVED**: Level 1 `MidOKPQ εW mid1PQ_17 (V2 b) (47749 - 4)` reusing `Lvm6.Whir.ladD_ok.2.1`! -/
theorem mid1PQ_17_ok : MidOKPQ εW mid1PQ_17 (V2 b) (47749 - 4) := by
  have h1 := ladD_ok.2.1
  have haOut : aOut (fun s ↦ (mid1.par s).A) (47749 - 4) 1 4 = 47749 := by
    have h4 : (mid1.par (1 + 4 - 1)).A = 47749 := by
      rw [mid1_eq]; decide +kernel
    simpa [aOut] using h4
  have hqry : eQry mid1PQ_17.L 16 1 (aOut (fun s ↦ (mid1.par s).A) (47749 - 4) 1 4) ≤ εW := by
    rw [haOut]
    exact l1_qry_esc_le
  exact {
    hg := h1.hg
    hgs := by decide
    hgQ := by decide
    hpar := h1.hpar
    he := h1.he
    heT := h1.heT
    hchain := h1.hchain
    ha := h1.ha
    hread := fun h hl rs hi ps rows hans ↦ h1.hread rs h hl ps rows hans hi
    hstab := fun cs c hl ↦ h1.hstab cs c hl
    hes := lt_of_le_of_lt smp_esc_le εW_lt_one
    hesT := smp_esc_le
    heQ := lt_of_le_of_lt hqry εW_lt_one
    heQT := hqry
    hi' := rfl
    hdom' := rfl
    hd' := by show (514 : ℕ) ≤ 2 ^ 9 - 1 + 4; norm_num
    hWH := h1.hWH
    hglue := fun w hw rs o ↦
      Lvm6.Subfield32.Deployed.hglue0_L1toL2 (ko := 12) (ℓ := 4) (κ' := 9) (ℓ' := 4) (t := 46) (h := 18)
        rfl w hw rs o.lam o.ps
    den_wGlue := fun w hw rs o ↦ LinearMap.ext fun U ↦ by
      have hw1 : (wFolds WtE 4 rs w).1 = 12 + 1 := by rw [wFolds_fst]; exact hw.1
      have hden := Lvm6.Subfield32.Deployed.den_wGlue0_L1toL2 (ko := 12) (ℓ' := 4) (κ' := 9) (t := 46) (h := 18)
        rfl (by norm_num) (by norm_num) (wFolds WtE 4 rs w) hw1 o.lam o.ps U
      exact hden
  }

/-- **Deployed 3-level `every` (`M = 22`) H-PQ2 ladder**: `L0 (mid0, untouched)` -> `L1 (mid1PQ_17)` -> `L2 (V2 b)`. -/
noncomputable def ladPQ2_17 : LadPQ E2 WtE Lvm6.Subfield32.Deployed.WtEB32 (2 ^ 20) 5 :=
  .mid mid0 (.last2 mid1PQ_17 (V2 b))

/-- **PROVED**: `LadOKPQ εW (ladPQ2_17 b) (374305 - 5)` given L2 inner-protocol specs (discharged in `HPQ2VS`). -/
theorem ladPQ2_17_ok (hinner : InnerSpec εW (V2 b)) (hinnerU : InnerSpecU εW (V2 b)) :
    LadOKPQ εW (ladPQ2_17 b) (374305 - 5) :=
  ⟨ladD_ok.1, mid1PQ_17_ok b, finOK_V2 b hinner hinnerU⟩

/-- **Deployed `every` H-PQ2 opening program** (`Stage 2D` drop-in replacement for `Lvm6.Whir.whirP`). -/
noncomputable def whirPPQ2 (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladPQP chalE2 (ladPQ2_17 bFmt) (w₀ cl) cl.2

theorem ladPQ2_17_i : (ladPQ2_17 b).i = 0 := rfl
theorem ladPQ2_17_dom : (ladPQ2_17 b).dom = domE 20 (by norm_num) := rfl
theorem ladPQ2_17_d : (ladPQ2_17 b).d = 2 ^ 17 - 1 + 5 := rfl
theorem ladPQ2_17_word : (ladPQ2_17 b).word = wordE true 0 (0 + 5) 20 := rfl

end Lvm6.Whir.PQ.TermP1
end
