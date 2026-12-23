import HPQ2Core
import Subfield32Inverse

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

/-! # H-PQ2, part Rep: concatenation of 13 modules (each in its own section). -/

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

-- ===== module BFmtTau =====
section

/-!
# CN-BLD: `bFmt.coord 0` is FORMAT's (and `pq2.rs`'s) `τ`

`pq2.rs:56`: `tau(e) = bk(coords(e.c0).0)`, i.e. `expand(lo32(contract(e.c0)))`. In Lean `contract` is the
leader's `decode` on the word's bits (`decode_point`), `expand` is `point`. **`tau_fmt`**:
`bFmt.coord 0 e = point (decode (e.re's bits) mod 2^32)`.

The fact behind it is FORMAT §0's `BASIS[32 + i] = x·BASIS[i]` (`coordinates_x`, kernel-checked on the words),
which gives `point (2^32·h + l) = point l + x·point h` (`point_split`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open LeanVM.Parameters Module Lvm6.PQFields Lvm6.Subfield32

/-- **FORMAT §0's `BASIS[32 + i] = x·BASIS[i]`** on the machine words. -/
theorem coordinates_x : ∀ i : Fin 32, Lvm.FK.x * (⟨(coordinates[i.val]!).toUInt64⟩ : Lvm.FK) =
    ⟨(coordinates[32 + i.val]!).toUInt64⟩ := by
  decide +kernel

theorem ofBits_eq_toBF64 (c : ℕ) : K.ofBits c = Lvm.FK.toBF64 ⟨c.toUInt64⟩ := rfl

/-- `point (2^(32+i)) = x·point (2^i)`. -/
theorem point_two_pow_32 (i : ℕ) (hi : i < 32) : point (2 ^ (32 + i)) = xK * point (2 ^ i) := by
  have e1 : point (2 ^ i) = K.ofBits (coordinates[i]!) := by
    rw [point, coordinates_exact ⟨i, by omega⟩]
  have e2 : point (2 ^ (32 + i)) = K.ofBits (coordinates[32 + i]!) := by
    rw [point, coordinates_exact ⟨32 + i, by omega⟩]
  rw [e1, e2, ofBits_eq_toBF64, ofBits_eq_toBF64, xK, ← Lvm.FK.toBF64_mul]
  exact congrArg Lvm.FK.toBF64 (coordinates_x ⟨i, hi⟩).symm

/-- **`point (2^32·h + l) = point l + x·point h`** for `l < 2^32`, `h < 2^32`. -/
theorem point_split : ∀ n ≤ 32, ∀ h < 2 ^ n, ∀ l < 2 ^ 32, point (2 ^ 32 * h + l) = point l + xK * point h := by
  intro n
  induction n with
  | zero =>
    intro _ h hh l _
    obtain rfl : h = 0 := by simpa using hh
    simp
  | succ n ih =>
    intro hn h hh l hl
    by_cases hlt : h < 2 ^ n
    · exact ih (by omega) h hlt l hl
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have hu : u < 2 ^ n := by rw [pow_succ] at hh; omega
    have hb : 2 ^ 32 * u + l < 2 ^ (32 + n) := by
      rw [pow_add]
      have : 2 ^ 32 * (u + 1) ≤ 2 ^ 32 * 2 ^ n := Nat.mul_le_mul_left _ hu
      rw [mul_add, mul_one] at this
      omega
    have e : 2 ^ 32 * (2 ^ n + u) + l = 2 ^ (32 + n) + (2 ^ 32 * u + l) := by rw [pow_add]; ring
    rw [e, LeanVM.Protocol.Whir.two_pow_add_eq_xor hb, point_xor, ih (by omega) u hu l hl,
      LeanVM.Protocol.Whir.two_pow_add_eq_xor hu, point_xor, point_two_pow_32 n (by omega)]
    ring

/-- `point ∘ decode` is the identity on words: every `k ∈ K` is `point` of its code. -/
theorem point_decode (k : K) : point (decode k.toBitVec.toNat) = k := by
  rw [point, encode_decode]
  show BF64.ofBitVec (BitVec.ofNat 64 k.toBitVec.toNat) = k
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem decode_lt (k : K) : decode k.toBitVec.toNat < 2 ^ 64 :=
  change_bounded (fun s hs ↦ gates_good s (List.mem_reverse.mp hs)) k.toBitVec.isLt

/-- `point v ∈ B32` for `v < 2^32`, as an element of `B32`. -/
noncomputable def ptK (v : ℕ) (hv : v < 2 ^ 32) : B32 := ⟨algebraMap K E2 (point v), point_mem_B32 hv⟩

/-- The four raw halves of `e`: `lo32, hi32` of `contract(re)`, then of `contract(im)`. -/
def codeHalf (e : E2) (t : Fin 4) : ℕ :=
  (if (t : ℕ) < 2 then decode e.re.toBitVec.toNat else decode e.im.toBitVec.toNat) / 2 ^ (32 * ((t : ℕ) % 2)) %
    2 ^ 32

theorem codeHalf_lt (e : E2) (t : Fin 4) : codeHalf e t < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

/-- **All four `bFmt` coordinates are expanded raw halves** (FORMAT §0): coordinate `t` of `e` is
`point (codeHalf e t)`. -/
theorem bFmt_coord_code (e : E2) (t : Fin 4) :
    ((bFmt.coord t e : B32) : E2) = algebraMap K E2 (point (codeHalf e t)) := by
  set c := decode e.re.toBitVec.toNat
  set c' := decode e.im.toBitVec.toNat
  have hc := decode_lt e.re
  have hc' := decode_lt e.im
  have hre : point (2 ^ 32 * (c / 2 ^ 32) + c % 2 ^ 32) = e.re := by
    rw [Nat.div_add_mod]; exact point_decode e.re
  have him : point (2 ^ 32 * (c' / 2 ^ 32) + c' % 2 ^ 32) = e.im := by
    rw [Nat.div_add_mod]; exact point_decode e.im
  have l1 : c % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h1 : c / 2 ^ 32 < 2 ^ 32 := by omega
  have l2 : c' % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : c' / 2 ^ 32 < 2 ^ 32 := by omega
  rw [point_split 32 le_rfl _ h1 _ l1] at hre
  rw [point_split 32 le_rfl _ h2 _ l2] at him
  have key : e = ((ptK _ l1 : B32) : E2) + ((ptK _ h1 : B32) : E2) * xE + ((ptK _ l2 : B32) : E2) * omega +
      ((ptK _ h2 : B32) : E2) * (xE * omega) := by
    conv_lhs => rw [eq_re_add_im e, ← hre, ← him]
    simp only [ptK, xE, map_add, map_mul]
    ring
  have := bFmt_repr ![ptK _ l1, ptK _ h1, ptK _ l2, ptK _ h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at this
  rw [Basis.coord_apply]
  conv_lhs => rw [key, this]
  have hm : c / 2 ^ 32 % 2 ^ 32 = c / 2 ^ 32 := Nat.mod_eq_of_lt h1
  have hm' : c' / 2 ^ 32 % 2 ^ 32 = c' / 2 ^ 32 := Nat.mod_eq_of_lt h2
  have q0 : codeHalf e 0 = c % 2 ^ 32 := by simp [codeHalf, c]
  have q1 : codeHalf e 1 = c / 2 ^ 32 := by
    show (if ((1 : Fin 4) : ℕ) < 2 then c else c') / 2 ^ (32 * (((1 : Fin 4) : ℕ) % 2)) % 2 ^ 32 = _
    rw [if_pos (by decide), show 32 * (((1 : Fin 4) : ℕ) % 2) = 32 from rfl]
    exact hm
  have q2 : codeHalf e 2 = c' % 2 ^ 32 := by simp [codeHalf, c']
  have q3 : codeHalf e 3 = c' / 2 ^ 32 := by
    show (if ((3 : Fin 4) : ℕ) < 2 then c else c') / 2 ^ (32 * (((3 : Fin 4) : ℕ) % 2)) % 2 ^ 32 = _
    rw [if_neg (by decide), show 32 * (((3 : Fin 4) : ℕ) % 2) = 32 from rfl]
    exact hm'
  fin_cases t
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q0).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q1).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q2).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q3).symm

/-- **`τ = bFmt.coord 0` is `pq2.rs`'s `tau`**: `expand(lo32(contract(e.c0)))`. -/
theorem tau_fmt (e : E2) :
    ((bFmt.coord 0 e : B32) : E2) = algebraMap K E2 (point (decode e.re.toBitVec.toNat % 2 ^ 32)) := by
  rw [bFmt_coord_code]
  simp [codeHalf]

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDSpec =====
section

/-!
# CN-BLD: the statements of the builder's machine-independent pieces

The builder `bld` (`descPQB bld = fill ; bld ; descPQ x2PD …`, CN-REP's `BuildOK bFmt bld`) reads its inputs from
memory and lays out the level-2 system. It computes from explicit closed forms; this file states that those
closed forms are the deployed named array's objects. **Definitions and `Prop`s only**: each `Prop` is a target for
one helper.

* **(a) `QwClosed`** (CN-BLDa): `qwD bFmt g s v bo γ x = τ(G_E(x))`, the FORMAT §3 closed form `GE`:
  `G_E(x) = Σ_t γ_t (S_t(x) + v_t)/(x + ξ_t) + (γ_0(x)·Lr(x) + W(x))/N̂(x)`, with `S_t = Σ_u α_t^ℓ(u) g_u`,
  `Lr = Σ_u eq(r_1..4; ℓ(u)) g_u`, `W = (γ_0·V) mod N`, `N̂ = Ŵ_4 + ζ`, `ξ_t` replaced by `ω` when refused
  (`coinD`).
* **(b) `DecodeL2`** (CN-BLDb): a level-2 run's inner output, `γ` and response are read off the first `342` events
  of the log at fixed indices (`decBo`, `decGam`, `decRv`); these events are reads or samples; the output is
  admissible.
* **(c) `RespCoord`** (CN-BLDa): the response's `B32` coefficient `ptB (codeAt rv c)` is `point` of the low (even
  `c`) or high (odd `c`) 32 raw bits of word `⌊c/2⌋` (FORMAT §4.1; CN-CRIT4 FATAL-1: raw bits, not `contract`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.CNPD2
open LeanVM.Protocol.Compile (Ev)

/-! ## (b) The level-2 log -/

/-- **The value of event `k`** of a log: `e2OfE x` for a read `x` or a sample `x`, `0` otherwise (the value
CN-REP's `EvCell` puts at `bL2 + 2k`). -/
def l2Val (l : List Ev) (k : ℕ) : E2 :=
  match l[k]? with
  | some (.read x) => e2OfE x
  | some (.sample x) => e2OfE x
  | _ => 0

/-- **The event indices of the level-2 run** (FORMAT §1 `[E(2) G(2)]x12 E(16) G(5) E(15) G(4) D(131) K(128)`; a
group is its nonce read, then its draws): round `r < 12` reads `c0, c2` at `4r, 4r+1`, its nonce at `4r+2`, its
challenge `r_{r+1}` at `4r+3`; `h_c` at `48 + c`; `ζ`'s nonce at `64`, `ζ` at `65`; `V_u` at `66 + u` (`u < 15`);
`γ`'s nonce at `81`, `γ_k` at `82 + k` (`k < 132`); the response word `k` at `214 + k` (`k < 128`). -/
noncomputable def decBo (e : ℕ → E2) : OutD :=
  let rs := List.ofFn fun r : Fin 12 ↦ e (4 * r + 3)
  let h := List.ofFn fun c : Fin 16 ↦ e (48 + c)
  let V := List.ofFn fun u : Fin 15 ↦ e (66 + u)
  ⟨rs, h, e 65, V ++ [v15 rs h V (e 65)]⟩

/-- The `132` projection draws. -/
def decGam (e : ℕ → E2) : List E2 := List.ofFn fun k : Fin 132 ↦ e (82 + k)

/-- The `128` response words. -/
def decRv (e : ℕ → E2) : List E2 := List.ofFn fun k : Fin 128 ↦ e (214 + k)

/-- **(b) The level-2 run is read off its log**: for every run of `V2 b`, the first `342` events are reads or
samples, and the inner output, the projection draws and the response are `decBo`, `decGam`, `decRv` of the
events' values; the inner output is admissible (`innerD` refuses `ζ.im = 0`). -/
def DecodeL2 (b : Module.Basis (Fin 4) B32 E2) : Prop :=
  ∀ (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) (s : Fin (231 + 1) → E2) (v : List E2) (l : List Ev)
    (bo : OutD) (γv rv : List E2), RunFinPQ (V2 b) w σ s v l bo γv rv →
    (∀ k < 342, (∃ x, l[k]? = some (.read x)) ∨ (∃ x, l[k]? = some (.sample x))) ∧
    bo = decBo (l2Val l) ∧ admD bo ∧ γv = decGam (l2Val l) ∧ rv = decRv (l2Val l)

/-! ## (a) The projected quotient word in closed form -/

/-- `ξ_t` as `coinD` uses it: the draw `d_{2t}`, or `ω` when it is refused (`ξ.im = 0`). -/
noncomputable def xiC (s : Fin (231 + 1) → E2) (t : Fin 116) : E2 :=
  if (s (ixi t)).im ≠ 0 then s (ixi t) else omega

/-- `α_t = d_{2t+1}`. -/
def alC (s : Fin (231 + 1) → E2) (t : Fin 116) : E2 := s (ixa t)

/-- `S_t(x) = Σ_u α^ℓ(u) g_u(x)` on a column `G` (lane `u`, lane number `ℓ(u) = laneN u`). -/
def SE (G : (Fin (0 + 4) → Bool) → E2) (α : E2) : E2 := ∑ u, α ^ laneN u * G u

/-- `Lr(x) = Σ_u eq(r_1..4; ℓ(u)) g_u(x)`. -/
def LrE (bo : OutD) (G : (Fin (0 + 4) → Bool) → E2) : E2 := ∑ u, eqAt (bo.rs.take 4) (laneN u) * G u

/-- `V(X) = Σ_{u<16} V_u X_u` over `E2`. -/
noncomputable def VpolE (bo : OutD) : E2[X] :=
  ∑ u : Fin 16, C (bo.V.getD u 0) * (novelB u).map (algebraMap B32 E2)

/-- `W = (γ_0·V) mod N`, `N = W_4 − ζ'` (`= c·N̂`, the same remainder as FORMAT's `mod N̂`). -/
noncomputable def WpolE (bo : OutD) (γ : Fin (131 + 1) → E2) : E2[X] := (gam0 γ * VpolE bo) %ₘ Nz (zeta' bo)

/-- `N̂(x) = Ŵ_4(x) + ζ`. -/
noncomputable def NhatE (bo : OutD) (x : E2) : E2 := ((WhB 4).map (algebraMap B32 E2)).eval x + bo.ζ

/-- **FORMAT §3's `G_E(x)`** on a column `G` at the point `x`:
`Σ_t γ_t (S_t(x) + v_t)/(x + ξ_t) + (γ_0(x)·Lr(x) + W(x))/N̂(x)`. -/
noncomputable def GE (G : (Fin (0 + 4) → Bool) → E2) (s : Fin (231 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (131 + 1) → E2) (x : E2) : E2 :=
  (∑ t : Fin 116, γ ⟨t, by omega⟩ * (SE G (alC s t) + v.getD t 0) / (x + xiC s t)) +
    ((gam0 γ).eval x * LrE bo G + (WpolE bo γ).eval x) / NhatE bo x

/-- **(a) `qw` in closed form**: at an admissible inner output, `qwD bFmt` at column `x` is `τ(G_E(x))` of the
word's column at the point `point x`. -/
def QwClosed : Prop :=
  ∀ (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (231 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (131 + 1) → E2)
    (x : Fin (2 ^ 22)), admD bo →
    qwD bFmt g s v bo γ x =
      ((bFmt.coord 0 (GE (fun u ↦ g u x) s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x))) : B32) : E2)

/-! ## (c) The response's coefficients -/

/-- **(c) The response's `B32` coefficients are the expanded raw halves** (FORMAT §4.1, `pq2.rs`): `ptB (codeAt rv c)`
is `point` of the low (even `c`) or high (odd `c`) 32 bits of the raw word `⌊c/2⌋`. -/
def RespCoord : Prop :=
  ∀ (rv : List E2) (c : ℕ), c < 256 →
    ((ptB (codeAt rv c) : B32) : E2) =
      algebraMap K E2 (Lvm6.Subfield32.point
        ((rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ (32 * (c % 2)) % 2 ^ 32))

end Lvm6.Whir.PQ.BLD

end

-- ===== module BLDa =====
section

/-!
# CN-BLDa: proofs of `QwClosed` and `RespCoord` (CN-BLD's statements in `BLDSpec.lean`)

* **`qwClosed : QwClosed`**: `qwD bFmt` at column `x` is `τ(G_E(x))`, FORMAT §3's closed form. In fact
  `qwD_closed` holds for every basis `b`, with `τ = b.coord 0`. The proof runs as follows.
  - The quotient word splits over `ℛ × ℛ'` by P1's `quo_pair`. Both parts have gap `≥ 2`: `gap_pi` for the
    sample module, and `bf_gap` for `FoldMod`.
  - **Sample part** (`sample_val`, by P1's `quo_alg`): factor `t` is `(S_t(x) − v_t)/(x − ξ_t)`.
  - **`ℛ'` part** (`fold_val`): a representative `p` satisfies `(x − X)·p ≡ D (mod N)`, where `N = W_4 − cζ`
    (`quo_fold_rep`, through `smul_inv`). Also `D ≡ Lr(x) − V(X)`, because `Mu_i ≡ y1_i` and `vD ≡ V`
    (`D_cong`, via `Nz_dvd`).
  - The top coefficient of `(γ_0·p) mod N` is `A(x)/N(x)`, where `A = (γ_0·D) mod N = Lr(x)·γ_0 − W`
    (`top_eq`, `A_eq`). Finally `N(x) = c·N̂(x)`, in characteristic 2.
* **`respCoord : RespCoord`**: `ptB (codeAt rv c) = point(raw half)` (`codeAt_eq`).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.CNPD2 ProjQuotientTest

/-- The top coefficient of `(g0·p) mod N` when `(x − X)·p ≡ D (mod N)`. -/
theorem top_eq {N p D : E2[X]} {x : E2} (hN : N.Monic) (hd : N.natDegree = 16) (hx : N.eval x ≠ 0)
    (hpd : N ∣ (C x - X) * p - D) (g0 : E2[X]) :
    ((g0 * p) %ₘ N).coeff 15 = ((g0 * D) %ₘ N).eval x / N.eval x := by
  set R := (g0 * p) %ₘ N with hR
  set A := (g0 * D) %ₘ N with hA
  have e1 := modByMonic_add_div (g0 * p) N
  have e2 := modByMonic_add_div (g0 * D) N
  have hdvd : N ∣ (C x - X) * R - A := by
    have : (C x - X) * R - A = g0 * ((C x - X) * p - D) - N * ((C x - X) * ((g0 * p) /ₘ N) - (g0 * D) /ₘ N) := by
      linear_combination (C x - X) * e1 - e2
    rw [this]
    exact (dvd_mul_of_dvd_right hpd g0).sub (dvd_mul_right N _)
  obtain ⟨c, hc⟩ := hdvd
  have hRd : R.natDegree ≤ 15 := by
    have := degree_modByMonic_lt (g0 * p) hN
    rw [degree_eq_natDegree hN.ne_zero, hd] at this
    by_cases h0 : R = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hAd : A.natDegree ≤ 15 := by
    have := degree_modByMonic_lt (g0 * D) hN
    rw [degree_eq_natDegree hN.ne_zero, hd] at this
    by_cases h0 : A = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hL : ((C x - X) * R - A).natDegree ≤ 16 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by omega))
    have : (C x - X : E2[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega
  have hcC : c = C (c.coeff 0) := by
    by_cases hc0 : c = 0
    · rw [hc0]; simp
    · have := natDegree_mul hN.ne_zero hc0
      rw [← hc, hd] at this
      exact eq_C_of_natDegree_eq_zero (by omega)
  have h16 : ((C x - X) * R - A).coeff 16 = (N * c).coeff 16 := by rw [hc]
  have hev : ((C x - X) * R - A).eval x = (N * c).eval x := by rw [hc]
  rw [hcC, coeff_mul_C, show (16 : ℕ) = N.natDegree from hd.symm, hN.coeff_natDegree, one_mul] at h16
  rw [hcC, eval_mul, eval_C] at hev
  rw [eval_sub, eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul, zero_sub] at hev
  have hR16 : R.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hA16 : A.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hd, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, hR16, hA16] at h16
  rw [eq_div_iff hx]
  rw [← h16] at hev
  linear_combination hev


theorem gPre_spec {z : E2} (hz : z.im ≠ 0) (t : E2) : aeval z (gPre z t) = t := by
  unfold gPre
  rw [dif_pos (mem_range_aeval hz)]
  exact (mem_range_aeval hz).choose_spec

/-- `N = W_4 − ζ'` divides the image of the ideal's generator. -/
theorem Nz_dvd_gen (z : E2) : Nz z ∣ (aeval splitD.sg (minpoly B32 z)).map (algebraMap B32 E2) := by
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

/-- A representative of `vD`. -/
noncomputable def Vrep (o : OutD) : B32[X] :=
  ∑ u : Fin 16, ((basisNovel u : degreeLT B32 16) : B32[X]) * aeval W4B (gPre (zeta' o) (o.V.getD u 0))

theorem basisNovel_coe (u : Fin 16) : ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u := by
  rw [basisNovel, Module.Basis.mk_apply]

variable (b : Module.Basis (Fin 4) B32 E2)

/-- The defect of the `ℛ'` part at the column `(a, u)`. -/
theorem defect_fold (bo : OutD) (u : Row64 → B32) :
    defect (psD b bo) (vD bo) (1, fun i ↦ C (u i)) =
      Ideal.Quotient.mk _ (∑ i, C (u i) * MuD b bo i - Vrep bo) := by
  simp only [defect, LinearMap.coe_mk, AddHom.coe_mk, one_smul, psD, vD, Vrep, map_sum, map_sub, map_mul]
  congr 1


/-- `(C a − X)·p ≡ D` in `ℛ'` for a representative `p` of the quotient word. -/
theorem quo_fold_rep (bo : OutD) (ha : admD bo) (a : B32) (u : Row64 → B32) (p : B32[X])
    (hp : Ideal.Quotient.mk _ p = quo (psD b bo) (vD bo) a u) :
    Nz (zeta' bo) ∣ (C (algebraMap B32 E2 a) - X) * p.map (algebraMap B32 E2) -
      (∑ i, C (u i) * MuD b bo i - Vrep bo).map (algebraMap B32 E2) := by
  have hg : ∀ v : FoldMod splitD (zeta' bo), (C a - X : B32[X]) • v = 0 → v = 0 :=
    ((P18.bf_gap splitD (zeta'_im ha)).mono (by norm_num)).lin' a
  have hsm := smul_inv hg (defect (psD b bo) (vD bo) (1, fun i ↦ C (u i)))
  change (C a - X : B32[X]) • quo (psD b bo) (vD bo) a u = _ at hsm
  have e : (C a - X : B32[X]) • (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) p) =
      Ideal.Quotient.mk _ ((C a - X) * p) := rfl
  rw [← hp, e, defect_fold, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hsm
  have h2 := (Nz_dvd_gen (zeta' bo)).trans (Polynomial.map_dvd (algebraMap B32 E2) hsm)
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X] at h2


theorem Nz_eval (z : E2) (a : B32) :
    (Nz z).eval (algebraMap B32 E2 a) = algebraMap B32 E2 (W4B.eval a) - z := by
  rw [Nz, eval_sub, eval_C, eval_map, eval₂_at_apply]

theorem Nz_eval_ne {bo : OutD} (ha : admD bo) (a : B32) : (Nz (zeta' bo)).eval (algebraMap B32 E2 a) ≠ 0 := by
  rw [Nz_eval]
  intro h
  have him := congrArg QuadraticAlgebra.im h
  have h0 : (algebraMap B32 E2 (W4B.eval a)).im = 0 := im_of_mem_B32 (W4B.eval a).2
  rw [QuadraticAlgebra.im_sub, h0, QuadraticAlgebra.im_zero, zero_sub,
    neg_eq_zero] at him
  exact zeta'_im ha him

theorem MuD_cong (bo : OutD) (ha : admD bo) (i : Row64) :
    Nz (zeta' bo) ∣ (MuD b bo i).map (algebraMap B32 E2) - C (y1 b bo i) := by
  have := Nz_dvd (zeta' bo) (gPre (zeta' bo) (y1 b bo i))
  rwa [gPre_spec (zeta'_im ha)] at this

theorem D_cong (bo : OutD) (ha : admD bo) (u : Row64 → B32) :
    Nz (zeta' bo) ∣ (∑ i, C (u i) * MuD b bo i - Vrep bo).map (algebraMap B32 E2) -
      (C (∑ i, (u i : E2) * y1 b bo i) - VpolE bo) := by
  have key : (∑ i, C (u i) * MuD b bo i - Vrep bo).map (algebraMap B32 E2) -
      (C (∑ i, (u i : E2) * y1 b bo i) - VpolE bo) =
      ∑ i, C (u i : E2) * ((MuD b bo i).map (algebraMap B32 E2) - C (y1 b bo i)) -
        ∑ w : Fin 16, (novelB w).map (algebraMap B32 E2) *
          ((aeval W4B (gPre (zeta' bo) (bo.V.getD w 0))).map (algebraMap B32 E2) - C (bo.V.getD w 0)) := by
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Vrep,
      basisNovel_coe, VpolE, map_sum, C_mul, mul_sub, sum_sub_distrib]
    have e : ∀ w : Fin 16, (novelB w).map (algebraMap B32 E2) * C (bo.V.getD w 0) =
        C (bo.V.getD w 0) * (novelB w).map (algebraMap B32 E2) := fun w ↦ mul_comm _ _
    have e2 : ∀ i, algebraMap B32 E2 (u i) = (u i : E2) := fun _ ↦ rfl
    simp only [e, e2]
    abel
  rw [key]
  refine (dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (MuD_cong b bo ha i) _).sub
    (dvd_sum fun w _ ↦ dvd_mul_of_dvd_right ?_ _)
  have := Nz_dvd (zeta' bo) (gPre (zeta' bo) (bo.V.getD w 0))
  rwa [gPre_spec (zeta'_im ha)] at this


theorem degree_gam0 (γ : Fin (131 + 1) → E2) : (gam0 γ).degree < 16 := by
  have h := degree_gam0_sub γ 0
  have h0 : gam0 0 = 0 := by simp [gam0]
  rwa [h0, sub_zero] at h

theorem A_eq (bo : OutD) (γ : Fin (131 + 1) → E2) (Lr : E2) (Dm : E2[X])
    (h : Nz (zeta' bo) ∣ Dm - (C Lr - VpolE bo)) :
    (gam0 γ * Dm) %ₘ Nz (zeta' bo) = C Lr * gam0 γ - WpolE bo γ := by
  have h' : Nz (zeta' bo) ∣ gam0 γ * Dm - (C Lr * gam0 γ - gam0 γ * VpolE bo) := by
    have e : gam0 γ * Dm - (C Lr * gam0 γ - gam0 γ * VpolE bo) = gam0 γ * (Dm - (C Lr - VpolE bo)) := by ring
    rw [e]; exact dvd_mul_of_dvd_right h _
  rw [modByMonic_congr (Nz_monic _) h', sub_modByMonic, WpolE]
  congr 1
  refine (modByMonic_eq_self_iff (Nz_monic _)).2 ?_
  rw [degree_eq_natDegree (Nz_monic _).ne_zero, natDegree_Nz]
  exact (degree_mul_le _ _).trans_lt (by
    have := degree_gam0 γ
    refine (add_le_add_left (degree_C_le (a := Lr)) _).trans_lt ?_
    rw [add_comm, add_zero]; exact_mod_cast this)

/-- **The `ℛ'` part of `qw`** at the column `(a, u)`. -/
theorem fold_val (bo : OutD) (ha : admD bo) (γ : Fin (131 + 1) → E2) (a : B32) (u : Row64 → B32) :
    lamQ (zeta' bo) (gam0 γ) (quo (psD b bo) (vD bo) a u) =
      cE * ((C (∑ i, (u i : E2) * y1 b bo i) * gam0 γ - WpolE bo γ).eval (algebraMap B32 E2 a) /
        (Nz (zeta' bo)).eval (algebraMap B32 E2 a)) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (quo (psD b bo) (vD bo) a u)
  rw [← hp, lamQ_mk]
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [top_eq (Nz_monic _) (natDegree_Nz _) (Nz_eval_ne ha a) (quo_fold_rep b bo ha a u p hp),
    A_eq bo γ _ _ (D_cong b bo ha u)]


theorem coinD_xi (s : Fin (231 + 1) → E2) (t : Fin 116) : ((coinD b s t).1 : E2) = xiC s t := by
  by_cases h : (s (ixi t)).im ≠ 0 <;> simp [coinD, xiC, h, gen0]

theorem xiC_im (s : Fin (231 + 1) → E2) (t : Fin 116) : (xiC s t).im ≠ 0 := by
  unfold xiC
  split_ifs with h
  · exact h
  · rw [omega_im]; exact one_ne_zero

theorem ring_inverse_pi {n : ℕ} (h : Fin n → E2) (hh : ∀ t, h t ≠ 0) (t : Fin n) :
    Ring.inverse h t = (h t)⁻¹ := by
  have hu : IsUnit h := Pi.isUnit_iff.2 fun t ↦ (hh t).isUnit
  have := congrFun (Ring.inverse_mul_cancel h hu) t
  simp only [Pi.mul_apply, Pi.one_apply] at this
  exact eq_inv_of_mul_eq_one_left this

theorem sub_xiC_ne (s : Fin (231 + 1) → E2) (a : B32) (t : Fin 116) : algebraMap B32 E2 a - xiC s t ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  have h0 : (algebraMap B32 E2 a).im = 0 := im_of_mem_B32 a.2
  rw [QuadraticAlgebra.im_sub, h0, QuadraticAlgebra.im_zero, zero_sub, neg_eq_zero] at him
  exact xiC_im s t him

/-- **The sample part of `qw`** at the column `(a, u)`. -/
theorem sample_val (s : Fin (231 + 1) → E2) (v : List E2) (γ : Fin (131 + 1) → E2) (a : B32) (u : Row64 → B32) :
    rfun γ ((Module.AEval.of B32 (Fin 116 → E2) fun l ↦ (coinD b s l).1.1).symm
      (quo ((shortD b).psi (coinD b s)) (ansD b s v) a u)) =
    ∑ t : Fin 116, γ ⟨t, by omega⟩ *
      ((∑ i, (u i : E2) * (b i.2 * alC s t ^ laneN i.1) - v.getD t 0) / (algebraMap B32 E2 a - xiC s t)) := by
  have hg : Gap B32 (Module.AEval B32 (Fin 116 → E2) fun l ↦ (coinD b s l).1.1) 2 :=
    gap_pi fun t ↦ by
      rw [P17a.natDegree_minpoly_of_gen ((shortD b).gen t _ (coinD b s t).1.2)]; norm_num
  rw [show (shortD b).psi (coinD b s) = fun i ↦ Module.AEval.of B32 (Fin 116 → E2) (fun l ↦ (coinD b s l).1.1)
      (fun l ↦ b i.2 * (coinD b s l).2 ^ laneN i.1) from rfl, ansD, quo_alg hg, LinearEquiv.symm_apply_apply]
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun t _ ↦ congrArg (γ _ * ·) ?_
  have hne : ∀ t, ((algebraMap B32 (Fin 116 → E2) a) - fun l ↦ ((coinD b s l).1 : E2)) t ≠ 0 := fun t ↦ by
    rw [Pi.sub_apply, Pi.algebraMap_apply, coinD_xi]; exact sub_xiC_ne s a t
  rw [Pi.mul_apply, ring_inverse_pi _ hne t, div_eq_mul_inv, Pi.sub_apply,
    show ((algebraMap B32 (Fin 116 → E2) a) - fun l ↦ ((coinD b s l).1 : E2)) t = algebraMap B32 E2 a - xiC s t by
      rw [Pi.sub_apply, Pi.algebraMap_apply, coinD_xi], Finset.sum_apply]
  refine congrArg (· * _) (congrArg (· - _) (sum_congr rfl fun i _ ↦ ?_))
  rw [Pi.smul_apply]; rfl


theorem S_eq (g : Wd E2 (2 ^ 22) (0 + 4)) (x : Fin (2 ^ 22)) (α : E2) :
    ∑ i : Row64, ((rereadU b g x i : B32) : E2) * (b i.2 * α ^ laneN i.1) = SE (fun u ↦ g u x) α := by
  rw [SE, Fintype.sum_prod_type]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  conv_rhs => rw [leaf_eq_sum b g ℓ x, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Subfield.smul_def, smul_eq_mul, show rereadU b g x (ℓ, j) = rereadW b g (ℓ, j) x from rfl]
  generalize ((rereadW b g (ℓ, j) x : B32) : E2) = c
  generalize b j = d
  generalize α ^ laneN ℓ = e
  ring

theorem Lr_eq (g : Wd E2 (2 ^ 22) (0 + 4)) (x : Fin (2 ^ 22)) (bo : OutD) :
    ∑ i : Row64, ((rereadU b g x i : B32) : E2) * y1 b bo i = LrE bo (fun u ↦ g u x) := by
  rw [LrE, Fintype.sum_prod_type]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  conv_rhs => rw [leaf_eq_sum b g ℓ x, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Subfield.smul_def, smul_eq_mul, show rereadU b g x (ℓ, j) = rereadW b g (ℓ, j) x from rfl, y1]
  generalize ((rereadW b g (ℓ, j) x : B32) : E2) = c
  generalize b j = d
  generalize eqAt (bo.rs.take 4) (laneN ℓ) = e
  ring

/-- **`qw` in closed form** for any basis `b` (`τ = b.coord 0`). -/
theorem qwD_closed (g : Wd E2 (2 ^ 22) (0 + 4)) (s : Fin (231 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (131 + 1) → E2) (x : Fin (2 ^ 22)) (ha : admD bo) :
    qwD b g s v bo γ x =
      ((b.coord 0 (GE (fun u ↦ g u x) s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x))) : B32) : E2) := by
  have hg1 : Gap B32 (Module.AEval B32 (Fin 116 → E2) fun l ↦ (coinD b s l).1.1) 2 :=
    gap_pi fun t ↦ by
      rw [P17a.natDegree_minpoly_of_gen ((shortD b).gen t _ (coinD b s t).1.2)]; norm_num
  have hg2 : Gap B32 (FoldMod splitD (zeta' bo)) 2 := (P18.bf_gap splitD (zeta'_im ha)).mono (by norm_num)
  unfold qwD
  refine congrArg (fun e : B32 ↦ (e : E2)) ?_
  rw [ProjQuotientTest.word, quo_pair hg1 hg2]
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearEquiv.coe_coe]
  rw [sample_val, fold_val b bo ha]
  refine congrArg (b.coord 0) ?_
  set xB := domB 22 (by norm_num) x with hxB
  rw [GE, show algebraMap K E2 (Lvm6.Subfield32.point x) = algebraMap B32 E2 xB from rfl]
  simp only [S_eq b g x]
  rw [Lr_eq b g x bo]
  have hN := Nz_eval_ne ha xB
  rw [Nz_eval, zeta'] at hN ⊢
  have hc : algebraMap B32 E2 (cB 4) = cE := rfl
  have hc0 := cE_ne_zero
  rw [NhatE, eval_map, eval₂_at_apply, WhB, eval_mul, eval_C, map_mul, map_inv₀, hc, eval_sub, eval_mul, eval_C]
  simp only [CharTwo.sub_eq_add] at hN ⊢
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ ↦ (mul_div_assoc _ _ _).symm) ?_
  have hN' : cE⁻¹ * algebraMap B32 E2 (eval xB (vanB 4)) + bo.ζ ≠ 0 := by
    intro h0
    apply hN
    have : algebraMap B32 E2 (eval xB W4B) + cE * bo.ζ = cE * (cE⁻¹ * algebraMap B32 E2 (eval xB (vanB 4)) + bo.ζ) := by
      rw [W4B]; field_simp
    rw [this, h0, mul_zero]
  rw [W4B] at hN ⊢
  field_simp


/-- **(a) `qw` in closed form** (CN-BLD's `QwClosed`, at FORMAT's basis `bFmt`). -/
theorem qwClosed : QwClosed := fun g s v bo γ x ha ↦ qwD_closed bFmt g s v bo γ x ha

theorem codeAt_eq (rv : List E2) (c : ℕ) :
    codeAt rv c = (rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ (32 * (c % 2)) % 2 ^ 32 := by
  unfold codeAt
  split_ifs with h
  · rw [h, mul_zero, pow_zero, Nat.div_one]
  · rw [Nat.mod_two_ne_zero.1 h]

/-- **(c)** The response's `B32` coefficient is `expand` of the raw 32-bit half. -/
theorem respCoord : RespCoord := fun rv c _ ↦ by
  rw [ptB_coe (by rw [codeAt_eq]; exact Nat.mod_lt _ (by positivity)), codeAt_eq]

end Lvm6.Whir.PQ.BLD


end

-- ===== module PQMach =====
section

/-!
# H-PQ2 replay (CN-REP): `MachOfPQ` at the deployed level 1

`mach_ofPQ`: the PQ front heap gives the machine facts of the PQ descent (`mach_ofB` with level 2 replaced by the
laid-out system `SysOKPQ` and the 2 → 1 glue `GlueInPQ` from `x2`'s output layout `LvB F 2`), at the deployed
level 1 `Lvm6.PQM1.M1` (the leader's `midB1` interface), for every level 2 `V2`, solver `x2` and layout `lay`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir

theorem lvRunPQ_size (I : Array RecursionFast.Word) (x2 : XIR) (Lv : ℕ → LevelX) (s₀ : St) :
    ∀ j, (lvRunPQ I x2 Lv s₀ j).M.size = s₀.M.size
  | 0 => rfl
  | 1 => size_sem I x2 s₀
  | j + 2 => (size_sem I _ _).trans (lvRunPQ_size I x2 Lv s₀ (j + 1))

/-- **`MachOfPQ` at the deployed level 1** (`mach_ofB`'s proof for the levels 1 and 0, with the system from the
heap's `sys`). -/
theorem mach_ofPQ (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 231) (x2 : XIR) (lay : X2Lay)
    (F : FrontA) : MachOfPQ Lvm6.PQM1.M1 V2 x2 lay F := by
  intro hF hL2 hlo I s₀ hM hsz cs l hH
  refine ⟨hlo, fun rs0 o0 l1 rs1 o1 l2 r0 r1 ↦ ?_⟩
  have H := hH rs0 o0 l1 rs1 o1 l2 r0 r1
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : XGB.bDep = 3800000000 := rfl
  have hS : ∀ j, 2 ^ 34 ≤ (lvRunPQ I x2 (Lvm6.Subfield32.Desc.LvB F) s₀ j).M.size := fun j ↦ by
    rw [lvRunPQ_size]; exact hsz
  refine ⟨H.sys, ?_, ?_⟩
  · intro U hR hA hI
    rw [hL2] at hR
    obtain ⟨Tc', hR', hcols⟩ := hR
    exact ⟨XGB.tbD 1, XGB.tSD 1, XGB.ncD 1, candC (XGB.kapD 1) Tc' o1.hi, Lvm6.Subfield32.XGB.rep_start_1 hR' o1.hi,
      Lvm6.Subfield32.XGB.glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols
        H.hi1 H.w1 H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhb := (hF.2.1 0 (by norm_num)).2
    simp only [XGB.rndD] at hhb
    have hhi : SclOK (lvRunPQ I x2 (Lvm6.Subfield32.Desc.LvB F) s₀ 2).M (F.hi 0) 6 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := Lvm6.XB.glueDB0 I F hF _ hI (hS 2) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨XGB.tbD 0, XGB.tSD 0, Lvm6.XB.ncB0, candC (XGB.kapD 0) Tc' o0.hi,
      Lvm6.Subfield32.XB.rep_start_0B hR' o0.hi, ?_⟩
    exact Lvm6.Subfield32.XB.lvRunD_0B I F hF (Lvm6.Subfield32.Desc.LvB F 0) rfl _ _ (hS 2) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQBuild =====
section

/-!
# H-PQ2 replay (CN-REP): the level-2 system builder's obligation `BuildOK`

The extractor's back half is `descPQB bld = fill ; bld ; descPQ x2PD (LvB FDep) finXB`. The fill (CN-REP) leaves
the builder's inputs in the state (`BldIn`); the builder `bld` (CN-BLD) must then lay out the level-2 system
(`SysOKPQ` at `layD`) for the solver `x2PD`, keeping `Inv`, the output and every cell of `[regs, bDep)` outside
`layD`'s three input windows (the matrix at `mA`, the points at `mX`, the lane coordinates at `mY`); the front heap
(level 0's rows, level 1's and level 2's words, the challenges and high parts) lies there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

/-- Cells of the level-1 sample `o.s` (`232` `E2` values, two words each). -/
def bS : ℕ := 33600000
/-- Cells of the level-1 answers `o.v` (`116` `E2` values). -/
def bV : ℕ := 33601000
/-- Cells of the level-2 run's first `nL2` events (one `E2` value, two words, per event). -/
def bL2 : ℕ := 33602000
/-- The level-2 run's events before the bind: the inner protocol (`12·4 + 16 + 2 + 15 = 81`), the projection group
(`1 + 132 = 133`) and the response (`128`): `342`. -/
def nL2 : ℕ := 342

/-- **An event's value in a cell**: a read `x` or a sample `c` holds `e2OfE x` (resp. `e2OfE c`) at `a, a + 1`;
other events constrain nothing. -/
def EvCell (M : Mem) (a : ℕ) : Ev → Prop
  | .read x => rdE2 M a = e2OfE x
  | .sample c => rdE2 M a = e2OfE c
  | _ => True

/-- **The builder's inputs** in memory `M`, for the commitments `cs`, the level-1 tail output `o` and the level-2
log `l2`: level 2's word (tree 2, `V2.word`) position-major at `wB6 2`; the sample `o.s` at `bS`; the answers `o.v`
at `bV`; the values of the first `nL2` events of `l2` at `bL2`. -/
structure BldIn (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 231) (M : Mem)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (o : TailOutPQ E2 231 Lvm6.PQM1.M1.L.t (2 ^ 22))
    (l2 : List Ev) : Prop where
  word : HoldsW M (XGB.wB6 2) 22 (0 + 4) (V2.word (cs.take (V2.i + 1)))
  smp : ∀ k : Fin (231 + 1), rdE2 M (bS + 2 * (k : ℕ)) = o.s k
  ans : ∀ k < 116, rdE2 M (bV + 2 * k) = o.v.getD k 0
  evs : ∀ k < nL2, ∀ e, l2[k]? = some e → EvCell M (bL2 + 2 * k) e

/-- **The builder's obligation** (CN-BLD): from any state with `Inv`, the extractor's memory size and the
builder's inputs for `(cs, o, l2)`, the builder `bld` lays out the level-2 system of `V2 b` at `layD` for the
level-1 sample and answer `o.s, o.v` and the log `l2` (`SysOKPQ`), keeps `Inv` and the output, and leaves every
cell of `[regs, bDep)` outside `layD`'s windows `[mA, mA + (dD + 1)·nr)`, `[mX, mX + Θ)`, `[mY, mY + Θ·32)`
(`Θ = 512`) unchanged. -/
def BuildOK (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (bld : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o : TailOutPQ E2 231 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2 : List Ev),
    Inv s.M → 2 ^ 34 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.CNPD2.V2 b) s.M cs o l2 →
      SysOKPQ (Lvm6.Whir.PQ.CNPD2.V2 b) Lvm6.Whir.PQ.Int.layD (semXIR I bld s) cs o.s o.v l2 ∧
      Inv (semXIR I bld s).M ∧ (semXIR I bld s).o = s.o ∧
      ∀ x, regs ≤ x → x < XGB.bDep →
        ¬ (Lvm6.Whir.PQ.Int.layD.mA ≤ x ∧
          x < Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mX ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mX + 512) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mY ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mY + 512 * 32) →
        rd (semXIR I bld s).M x = rd s.M x

/-- The input cells lie in the fill block's range `[2^25, 2^26)`, above the leader's `FDep` cells, below
`layD`'s matrix window; level 1's and level 2's words lie between the point window and the coordinate window. -/
theorem cells_ok : FDep.s + 2 * 260 ≤ bS ∧ bS + 2 * 232 ≤ bV ∧ bV + 2 * 116 ≤ bL2 ∧ bL2 + 2 * nL2 ≤ 2 ^ 26 ∧
    XGB.wB6 0 + 43 * 2 ^ 23 ≤ Lvm6.Whir.PQ.Int.layD.mA ∧
    Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr ≤ Lvm6.Whir.PQ.Int.layD.mX ∧
    Lvm6.Whir.PQ.Int.layD.mX + 512 ≤ XGB.wB6 1 ∧ XGB.wB6 1 + 2 * (2 ^ 22 * 2 ^ 4) ≤ XGB.wB6 2 ∧
    XGB.wB6 2 + 2 * (2 ^ 22 * 2 ^ 4) ≤ Lvm6.Whir.PQ.Int.layD.mY ∧
    Lvm6.Whir.PQ.Int.layD.mY + 512 * 32 ≤ XGB.bDep := by
  decide +kernel

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQFill =====
section

/-!
# H-PQ2 replay (CN-REP): the PQ fill block `fillPQ`

The fill in front of the level-2 builder copies, from the compact front's dense block and the challenge table:
levels 0 and 1's challenge pairs and high parts (the leader's cells `FDep.ch`, `FDep.hi`), level 1's sample `o.s`
(`232` draws, at `bS`), its answers `o.v` (`116` reads, at `bV`) and the first `nL2 = 342` events of the level-2
run (at `bL2`). A width-8 read (a base-field scalar: the grinding nonces, the response) fills one word; a zero
block first clears the upper word, so the cell holds `e2OfE x` (`x`'s upper limbs are `0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.FD Lvm6.X Lvm6.XB Lvm6.CompactB
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

/-- Level 1's tail's first event (`764`). -/
def T1 : ℕ := NDB + baseDB 1 + 7 * rndB 1

/-- **The PQ requests** `(event, cell)`: levels 0 and 1's challenge pairs and high parts (as the leader's
`reqsB`), level 1's sample, its answers, the level-2 run's first `nL2` events. -/
def reqsPQ : List (ℕ × ℕ) :=
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 232).map fun k ↦ (T1 + 7 + k, bS + 2 * k)) ++
  ((List.range 116).map fun k ↦ (T1 + 239 + k, bV + 2 * k)) ++
  ((List.range nL2).map fun k ↦ (T1 + 365 + k, bL2 + 2 * k))

/-- A request's copies (compact form): a draw's two answer words; a read's dense words (two at width 16, one at
width 8). -/
def cpPQ : Src → ℕ → List (Bool × ℕ × ℕ)
  | .smp p, dst => [(true, ansB + 4 * p, dst), (true, ansB + 4 * p + 1, dst + 1)]
  | .rd off w, dst => if w = 16 then
      [(true, denseBase + mapRawOff off / 8, dst), (true, denseBase + mapRawOff off / 8 + 1, dst + 1)]
    else [(true, denseBase + mapRawOff off / 8, dst)]
  | _, _ => []

/-- A request's cleared cells: the upper word of a width-8 read. -/
def zPQ : Src → ℕ → List ℕ
  | .rd _ w, dst => if w = 16 then [] else [dst + 1]
  | _, _ => []

/-- A request's source is fillable: a draw of the chain, or a width-16 or width-8 read inside one region. -/
def okPQ : Src → Bool
  | .smp p => decide (p < nChB)
  | .rd off w => (decide (w = 16) || decide (w = 8)) && inRegion8 off w
  | _ => false

/-- **The copies.** -/
def fillTabPQ : List (Bool × ℕ × ℕ) := reqsPQ.flatMap fun r ↦ cpPQ (srcsB.getD r.1 default) r.2

/-- **The cleared cells.** -/
def zerosPQ : List ℕ := reqsPQ.flatMap fun r ↦ zPQ (srcsB.getD r.1 default) r.2

/-- The zero block. -/
def zeroIR : XIR := .blk (zerosPQ.map fun z ↦ Prim.const z 0)

/-- **The PQ fill block**: clear, then copy. -/
def fillPQ : XIR := .seq zeroIR (cpsIR fillTabPQ)

/-- `kfix_neHd z l`: the head of `l`, if any, is not `z`. -/
def kfix_neHd (z : ℕ) : List ℕ → Bool
  | [] => true
  | d :: _ => !(d == z)

/-- **A linear disjointness check** of two increasing lists (`kfix_disj_spec`): for each `z` of `zs`, drop the
entries of `ds` below `z`; the first one left is not `z`. -/
def kfix_disj : List ℕ → List ℕ → Bool
  | [], _ => true
  | z :: zs, ds => kfix_neHd z (ds.dropWhile fun d ↦ decide (d < z)) &&
      kfix_disj zs (ds.dropWhile fun d ↦ decide (d < z))

/-- After the drop, an increasing rest whose head is not below `z` and is not `z` lies above `z`. -/
theorem kfix_ge_of_neHd {z : Nat} : ∀ {D : List ℕ}, D.Pairwise (· < ·) → kfix_neHd z D = true →
    (∀ (w : D ≠ []), (fun d ↦ decide (d < z)) (D.head w) = false) → ∀ d ∈ D, z < d
  | [], _, _, _, d, hd => absurd hd List.not_mem_nil
  | e :: es, hD, h1, he, d, hd => by
    have he' : ¬ e < z := fun hlt ↦ by
      have := he (List.cons_ne_nil e es)
      simp [hlt] at this
    have hne : e ≠ z := by simpa [kfix_neHd] using h1
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · have := List.rel_of_pairwise_cons hD hd; omega

/-- **`kfix_disj` is sound**: on increasing lists it implies that no entry of `zs` lies in `ds`. -/
theorem kfix_disj_spec : ∀ (zs ds : List ℕ), zs.Pairwise (· < ·) → ds.Pairwise (· < ·) →
    kfix_disj zs ds = true → ∀ z ∈ zs, z ∉ ds
  | [], _, _, _, _, z, hz => absurd hz List.not_mem_nil
  | z :: zs, ds, hzs, hds, h, y, hy => by
    simp only [kfix_disj, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsp := List.takeWhile_append_dropWhile (p := fun d ↦ decide (d < z)) (l := ds)
    have hds' : (ds.dropWhile fun d ↦ decide (d < z)).Pairwise (· < ·) :=
      hds.sublist (List.dropWhile_sublist _)
    have hpre : ∀ d ∈ ds.takeWhile (fun d ↦ decide (d < z)), d < z := fun d hd ↦ by
      simpa using List.all_eq_true.1 List.all_takeWhile d hd
    have hge := kfix_ge_of_neHd hds' h1 (fun w ↦ List.head_dropWhile_not _ w)
    rcases List.mem_cons.1 hy with rfl | hy
    · intro hm
      rw [← hsp] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact Nat.lt_irrefl _ (hpre _ hm)
      · exact Nat.lt_irrefl _ (hge _ hm)
    · have hzy : z < y := List.rel_of_pairwise_cons hzs hy
      intro hm
      rw [← hsp] at hm
      rcases List.mem_append.1 hm with hm | hm
      · have := hpre _ hm; omega
      · exact kfix_disj_spec zs _ (List.pairwise_cons.1 hzs).2 hds' h2 y hy hm

/-- `sortedLt` is `Pairwise (· < ·)`. -/
theorem kfix_pairwise_of_sortedLt : ∀ {l : List ℕ}, sortedLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.pairwise_cons.2 ⟨lt_of_sortedLt h, kfix_pairwise_of_sortedLt (sortedLt_tail h)⟩

/-- **A per-entry check plus disjointness, from `kfix_disj`** (linear, for increasing lists). -/
theorem kfix_all_not_contains (a : ℕ → Bool) (zs ds : List ℕ) (hz : sortedLt zs = true)
    (hd : sortedLt ds = true) (hj : kfix_disj zs ds = true) (ha : zs.all a = true) :
    zs.all (fun z ↦ a z && !(ds.contains z)) = true := by
  rw [List.all_eq_true] at ha ⊢
  intro z hm
  have := kfix_disj_spec zs ds (kfix_pairwise_of_sortedLt hz) (kfix_pairwise_of_sortedLt hd) hj z hm
  simp [ha z hm, this]

/-- **The fill's static facts** (kernel, the lookups by one walk each). -/
theorem fillPQ_facts :
    fillTabPQ.all (cpOK 33554432 67108864) = true ∧ sortedLt (fillTabPQ.map fun e ↦ e.2.2) = true ∧
    reqsPQ.all (fun r ↦ okPQ (srcsB.getD r.1 default)) = true ∧
    zerosPQ.all (fun z ↦ decide (33554432 ≤ z) && decide (z < 67108864) &&
      !((fillTabPQ.map fun e ↦ e.2.2).contains z)) = true ∧
    fillTabPQ.length ≤ 1300 ∧ zerosPQ.length ≤ 150 := by
  have ht : fillTabPQ = ((Multiproof.Walk.walkD srcsB default srcsB 0 (reqsPQ.map fun r ↦ r.1)).zip reqsPQ).flatMap
      (fun p ↦ cpPQ p.1 p.2.2) :=
    Multiproof.Walk.flatMap_getD_walk srcsB default (fun r : ℕ × ℕ ↦ r.1) (fun s r ↦ cpPQ s r.2) reqsPQ
  have hz : zerosPQ = ((Multiproof.Walk.walkD srcsB default srcsB 0 (reqsPQ.map fun r ↦ r.1)).zip reqsPQ).flatMap
      (fun p ↦ zPQ p.1 p.2.2) :=
    Multiproof.Walk.flatMap_getD_walk srcsB default (fun r : ℕ × ℕ ↦ r.1) (fun s r ↦ zPQ s r.2) reqsPQ
  have h : fillTabPQ.all (cpOK 33554432 67108864) = true ∧ sortedLt (fillTabPQ.map fun e ↦ e.2.2) = true ∧
      reqsPQ.all (fun r ↦ okPQ (srcsB.getD r.1 default)) = true ∧ sortedLt zerosPQ = true ∧
      kfix_disj zerosPQ (fillTabPQ.map fun e ↦ e.2.2) = true ∧
      zerosPQ.all (fun z ↦ decide (33554432 ≤ z) && decide (z < 67108864)) = true ∧
      fillTabPQ.length ≤ 1300 ∧ zerosPQ.length ≤ 150 := by
    rw [Multiproof.Walk.all_getD_walk srcsB default (fun r : ℕ × ℕ ↦ r.1) (fun s _ ↦ okPQ s) reqsPQ, ht, hz]
    decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, kfix_all_not_contains _ _ _ h4 h2 h5 h6, h7⟩

/-- A block of zero writes clears its cells and keeps the rest. -/
theorem rd_zeros (zs : List ℕ) (M : Mem) (y : ℕ) :
    rd (runPrims (zs.map fun z ↦ Prim.const z 0) M) y = if y ∈ zs ∧ y < M.size then 0 else rd M y := by
  induction zs generalizing M with
  | nil => simp [runPrims]
  | cons z zs ih =>
    change rd (runPrims (zs.map fun z ↦ Prim.const z 0) (M.setIfInBounds z 0)) y = _
    rw [ih, size_set, rd_set]
    by_cases hy : y ∈ zs ∧ y < M.size
    · rw [if_pos hy, if_pos ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩]
    · rw [if_neg hy]
      by_cases hz : z = y ∧ z < M.size
      · rw [if_pos hz, if_pos ⟨by rw [hz.1]; exact List.mem_cons_self .., hz.1 ▸ hz.2⟩]
      · rw [if_neg hz, if_neg]
        rintro ⟨hm, hl⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hz ⟨rfl, hl⟩
        · exact hy ⟨hm, hl⟩

theorem wf_zeroIR : WF zeroIR := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
  have := List.all_eq_true.1 fillPQ_facts.2.2.2.1 z hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [Prim.dst]; omega

/-- **A clear-then-copy block's semantics** (generic in the table): every copy holds its source's value in the
state before the block, every cleared cell `0`; outside `[2^25, 2^26)` the heap is kept. -/
theorem fill_sem_gen (tab : List (Bool × ℕ × ℕ)) (zs : List ℕ) (F1 : tab.all (cpOK 33554432 67108864) = true)
    (F2 : sortedLt (tab.map fun e ↦ e.2.2) = true)
    (F4 : zs.all (fun z ↦ decide (33554432 ≤ z) && decide (z < 67108864) &&
      !((tab.map fun e ↦ e.2.2).contains z)) = true)
    (I : Array RecursionFast.Word) (s : St) (hM : Inv s.M) (hsz : 67108864 ≤ s.M.size) :
    (∀ e ∈ tab, rd (semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s).M e.2.2 = cpV I s.M e) ∧
    (∀ z ∈ zs, rd (semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s).M z = 0) ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s).M y = rd s.M y) ∧
    Inv (semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s).M ∧
    (semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s).o = s.o ∧
    (semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s).M.size = s.M.size := by
  have hz : ∀ z ∈ zs, 33554432 ≤ z ∧ z < 67108864 ∧ z ∉ tab.map fun e ↦ e.2.2 := fun z h ↦ by
    have := List.all_eq_true.1 F4 z h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    refine ⟨this.1.1, this.1.2, fun hm ↦ ?_⟩
    have hc := this.2
    simp [hm] at hc
  have hwf : WF (.blk (zs.map fun z ↦ Prim.const z 0)) := by
    intro p hp
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hp
    simp only [Prim.dst]; have := (hz z hz').1; omega
  have h1 : ∀ y, rd (semXIR I (.blk (zs.map fun z ↦ Prim.const z 0)) s).M y =
      if y ∈ zs ∧ y < s.M.size then 0 else rd s.M y := rd_zeros zs s.M
  have hI1 := inv_sem I hwf hM
  have hz1 := size_sem I (.blk (zs.map fun z ↦ Prim.const z 0)) s
  have ho1 : (semXIR I (.blk (zs.map fun z ↦ Prim.const z 0)) s).o = s.o := rfl
  have e : semXIR I (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab)) s =
      semXIR I (cpsIR tab) (semXIR I (.blk (zs.map fun z ↦ Prim.const z 0)) s) := rfl
  rw [e]
  generalize semXIR I (.blk (zs.map fun z ↦ Prim.const z 0)) s = s1 at h1 hI1 hz1 ho1
  obtain ⟨c1, c2, c3, c4, c5⟩ := cpsIR_sem I 33554432 67108864 tab s1 hI1 (by omega) F1 (nodup_of_sortedLt F2)
  refine ⟨fun e he ↦ ?_, fun z hzm ↦ ?_, fun y hy hy' ↦ ?_, c3, c4.trans ho1, c5.trans hz1⟩
  · rw [c1 e he]
    have hok := List.all_eq_true.1 F1 e he
    unfold cpV
    split
    · rename_i hb
      simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hok
      have hsrc : e.2.1 < 33554432 := by
        rcases hok.2 with h | h
        · rw [hb] at h; cases h
        · exact h.2
      rw [h1, if_neg fun h ↦ by have := (hz _ h.1).1; omega]
    · rfl
  · rw [c2 z (by unfold regs; have := (hz z hzm).1; omega) (hz z hzm).2.2, h1, if_pos ⟨hzm, by
      have := (hz z hzm).2.1; omega⟩]
  · have hn : y ∉ tab.map fun e ↦ e.2.2 := fun hm ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      have hok := List.all_eq_true.1 F1 e he
      simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      omega
    rw [c2 y hy hn, h1, if_neg fun h ↦ by have := hz _ h.1; omega]

/-- **The PQ fill's semantics.** -/
theorem fillPQ_sem (I : Array RecursionFast.Word) (s : St) (hM : Inv s.M) (hsz : 67108864 ≤ s.M.size) :
    (∀ e ∈ fillTabPQ, rd (semXIR I fillPQ s).M e.2.2 = cpV I s.M e) ∧
    (∀ z ∈ zerosPQ, rd (semXIR I fillPQ s).M z = 0) ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd (semXIR I fillPQ s).M y = rd s.M y) ∧
    Inv (semXIR I fillPQ s).M ∧ (semXIR I fillPQ s).o = s.o ∧ (semXIR I fillPQ s).M.size = s.M.size :=
  fill_sem_gen fillTabPQ zerosPQ fillPQ_facts.1 fillPQ_facts.2.1 fillPQ_facts.2.2.2.1 I s hM hsz

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQVal =====
section

/-!
# H-PQ2 replay (CN-REP): the values the PQ fill leaves

`req_smpPQ`, `req_rdPQ`: after the fill, a request's cell holds its event's `E2` value (a draw's challenge, a read's
scalar), from the history's sources (`EvSrcB`), the challenge table and the compact front's dense block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB nChB srcsB EvSrcB fsQB ev_atB)

theorem okPQ_of_mem {n dst : ℕ} (hr : (n, dst) ∈ reqsPQ) : okPQ (srcsB.getD n default) = true :=
  List.all_eq_true.1 fillPQ_facts.2.2.1 _ hr

theorem mem_tab {n dst : ℕ} (hr : (n, dst) ∈ reqsPQ) {e : Bool × ℕ × ℕ}
    (he : e ∈ cpPQ (srcsB.getD n default) dst) : e ∈ fillTabPQ :=
  List.mem_flatMap.2 ⟨(n, dst), hr, he⟩

theorem mem_zeros {n dst : ℕ} (hr : (n, dst) ∈ reqsPQ) {z : ℕ}
    (hz : z ∈ zPQ (srcsB.getD n default) dst) : z ∈ zerosPQ :=
  List.mem_flatMap.2 ⟨(n, dst), hr, hz⟩

theorem kOfBytes_nil : Lvm.FS.kOfBytes [] = 0 := by decide +kernel

theorem wK_zero : wK 0 = 0 := by decide +kernel

theorem req_smpPQ {I : Array Word} {Mf M : Mem} {S : Scheme} {raw : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcB S raw L) srcsB h)
    (hfill : ∀ e ∈ fillTabPQ, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChB, ∀ a, fmAns (fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsPQ) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_atB hf he
  have hok := okPQ_of_mem hr
  have hmem : ∀ e ∈ cpPQ (srcsB.getD n default) dst, e ∈ fillTabPQ := fun e he' ↦ mem_tab hr he'
  revert hev hok hmem
  cases srcsB.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [okPQ, decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpPQ]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpPQ]))
    simp only [cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rdPQ {I : Array Word} {Mf M : Mem} {S : Scheme} {front raw : Proof} {L : Log} {h : List Ev}
    (hS : S.decE = Lvm.FS.eOfBytes) (hM : FrontMatches front raw)
    (hf : List.Forall₂ (EvSrcB S raw L) srcsB h)
    (hfill : ∀ e ∈ fillTabPQ, rd M e.2.2 = cpV I Mf e) (hzero : ∀ z ∈ zerosPQ, rd M z = 0)
    (hdense : ∀ j < denseWordsB, rd Mf (denseBase + j) = (packBytes front.data.toList).getD j 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsPQ) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_atB hf he
  have hok := okPQ_of_mem hr
  have hmem : ∀ e ∈ cpPQ (srcsB.getD n default) dst, e ∈ fillTabPQ := fun e he' ↦ mem_tab hr he'
  have hzm : ∀ z ∈ zPQ (srcsB.getD n default) dst, z ∈ zerosPQ := fun z hz ↦ mem_zeros hr hz
  revert hev hok hmem hzm
  cases srcsB.getD n default with
  | rd off w =>
    intro hev hok hmem hzm
    simp only [okPQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hw, hregA⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((raw.data.toList.drop off).take w) := by rw [← hS]; exact hev
    subst hx
    obtain ⟨⟨start, stop, dest⟩, hmemR, h1, h2, ho8, -, hmap, hm8, hfb⟩ :=
      mapRawOff_spec_pos hregA (by rcases hw with rfl | rfl <;> decide)
    dsimp only at h1 h2 hmap
    have hszR : raw.size = pzB := hM.2.1
    have hrl : raw.data.toList.length = 72360 := by
      rw [Array.length_toList, ByteArray.size_data]; exact hszR
    have hpl : (packBytes raw.data.toList).length = (72360 + 7) / 8 := by
      rw [packBytes_length, hrl]
    have hstop : stop ≤ 72360 := by
      simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmemR
      rcases hmemR with hE | hE | hE | hE <;> cases hE <;> omega
    have hj0 : mapRawOff off / 8 < denseWordsB := by
      unfold frontBytes logicalFrontB denseWordsB at *; rcases hw with rfl | rfl <;> omega
    have tw0 := front_word_eq_raw hM hregA (by rcases hw with rfl | rfl <;> decide) (k := 0)
      (by rcases hw with rfl | rfl <;> decide)
    simp only [Nat.add_zero] at tw0
    have w0 := hfill _ (hmem (true, denseBase + mapRawOff off / 8, dst) (by
      simp only [cpPQ]; split_ifs <;> simp))
    simp only [cpV, if_true] at w0
    rw [hdense _ hj0, tw0] at w0
    have k0 : Lvm.FS.kOfBytes ((raw.data.toList.drop off).take w) = Lvm.FS.kOfBytes (raw.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]
      rcases hw with rfl | rfl <;> rfl
    rcases hw with rfl | rfl
    · have hj1 : mapRawOff off / 8 + 1 < denseWordsB := by
        unfold frontBytes logicalFrontB denseWordsB at *; omega
      have tw1 := front_word_eq_raw hM hregA (by decide) (k := 1) (by decide)
      have w1 := hfill _ (hmem (true, denseBase + mapRawOff off / 8 + 1, dst + 1) (by simp [cpPQ]))
      simp only [cpV, if_true] at w1
      rw [show denseBase + mapRawOff off / 8 + 1 = denseBase + (mapRawOff off / 8 + 1) by omega,
        hdense _ hj1, tw1] at w1
      have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop off).take 16).drop 8) =
          Lvm.FS.kOfBytes (raw.data.toList.drop (off + 8)) := by
        rw [kOfBytes_decLE, kOfBytes_decLE]
        congr 1
        simp [List.drop_take, List.take_take, List.drop_drop]
      unfold Lvm6.X.rdE2 rdK e2OfE
      rw [w0, w1, wK_packBytes6 _ (by rw [hpl]; omega), wK_packBytes6 _ (by rw [hpl]; omega), eOfBytes_limb0,
        eOfBytes_limb1, k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
    · have z1 := hzero _ (hzm (dst + 1) (by simp [zPQ]))
      have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop off).take 8).drop 8) = 0 := by
        rw [show ((raw.data.toList.drop off).take 8).drop 8 = [] by simp, kOfBytes_nil]
      unfold Lvm6.X.rdE2 rdK e2OfE
      rw [w0, z1, wK_packBytes6 _ (by rw [hpl]; omega), eOfBytes_limb0, eOfBytes_limb1, k0, k1, wK_zero,
        show 8 * (off / 8) = off by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQSeg =====
section

/-!
# H-PQ2 replay (CN-REP): level 1's run in the history

`tailPQ_run`: a run of level 1's tail reads the high part, then (after the commitment, the bind and the group's
nonce) draws the sample `o.s`, then reads the answers `o.v`. `mid_segPQ`: a level-1 run (`RunMidPQ`) starting at
event `N` of `h` places its challenges, high part, sample and answers at fixed events, and ends at `N + 7·ℓ + 365`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir LeanVM.Parameters Lvm6.Whir.PQ.Int.Fmt
open LeanVM.Protocol.Compile (Ev VerifierProgram)

theorem tailPQ_run {n n' m' : ℕ} (L : TailIface E2 n n' m') (ks na ht wd i Ts TQ : ℕ)
    (ok : (Fin (ks + 1) → E2) → Bool) (vals) {l : List Ev} {o : TailOutPQ E2 ks L.t n}
    (h : (tailPQ L chalE2T ks na ht wd i Ts TQ ok vals).after l = some (.ret o)) :
    l.length = (tailOpsPQ L.nh ht wd ks na L.kq i).length ∧
    (∀ k < L.nh, ∃ x, l[k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) ∧
    (∀ k : Fin (ks + 1), ∃ c, l[L.nh + 3 + (k : ℕ)]? = some (Ev.sample c) ∧ o.s k = e2OfE c) ∧
    (∀ k < na, ∃ x, l[L.nh + 3 + (ks + 1) + k]? = some (Ev.read x) ∧ o.v.getD k 0 = e2OfE x) := by
  have hlen := Lvm6.X.after_length _ (follows_tailPQ L ks na ht wd i Ts TQ ok vals) h
  refine ⟨hlen, ?_⟩
  obtain ⟨hi, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨hl1, hv1⟩ := Lvm6.X.readFs_run L.nh h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  have hl2 := Lvm6.X.after_length (VerifierProgram.readCommitment ht wd) (os := [.cap ht wd]) ⟨rfl, rfl⟩ h2
  obtain ⟨_, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  have hl3 := Lvm6.X.after_length chalE2T.sep (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ h3
  obtain ⟨sv, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨x, c, cs, rfl, hcs, hsv⟩ := Lvm6.X.grpT_run h4
  obtain ⟨_, l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  have hl5 := Lvm6.X.after_length _ (os := []) (Lvm6.follows_require _) h5
  obtain ⟨v, l₆, r₆, rfl, h6, hF⟩ := after_bind_ret hE
  obtain ⟨hl6, hv6⟩ := Lvm6.X.readFs_run na h6
  have ho : o.hi = hi ∧ o.s = gv sv ∧ o.v = v := by
    obtain ⟨_, _, l₆', rfl, -, hF'⟩ := after_bind_ret hF
    obtain ⟨_, _, l₇, rfl, -, hG⟩ := after_bind_ret hF'
    obtain ⟨_, _, l₈, rfl, -, hH⟩ := after_bind_ret hG
    obtain ⟨_, _, l₉, rfl, -, hI⟩ := after_bind_ret hH
    obtain ⟨-, hJ⟩ := after_ret_eq hI
    rw [VerifierProgram.ret.inj hJ]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ho1, ho2, ho3⟩ := ho
  have hl5' : l₅ = [] := List.eq_nil_of_length_eq_zero hl5
  subst hl5'
  simp only [List.length_cons, List.length_nil] at hl2 hl3
  have hl4 : (Ev.read x :: Ev.sample c :: cs.map Ev.sample).length = ks + 2 := by simp [hcs]
  refine ⟨fun k hk ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨x, b1, b2⟩ := hv1 k hk
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact b1, by rw [ho1]; exact b2⟩
  · have hk : (k : ℕ) < (c :: cs).length := by simp [hcs]; omega
    refine ⟨(c :: cs)[(k : ℕ)], ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hl1, List.getElem?_append_right (by omega), hl2,
        List.getElem?_append_right (by omega), hl3, List.getElem?_append_left (by rw [hl4]; omega),
        show L.nh + 3 + (k : ℕ) - L.nh - 1 - 1 = (k : ℕ) + 1 by omega, List.getElem?_cons_succ]
      show ((c :: cs).map Ev.sample)[(k : ℕ)]? = _
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    · rw [ho2, hsv]
      show ((c :: cs).map e2OfE).getD k 0 = _
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  · obtain ⟨y, b1, b2⟩ := hv6 k hk
    refine ⟨y, ?_, by rw [ho3]; exact b2⟩
    rw [List.getElem?_append_right (by omega), hl1, List.getElem?_append_right (by omega), hl2,
      List.getElem?_append_right (by omega), hl3, List.getElem?_append_right (by rw [hl4]; omega), hl4,
      List.nil_append, List.getElem?_append_left (by omega),
      show L.nh + 3 + (ks + 1) + k - L.nh - 1 - 1 - (ks + 2) = k by omega]
    exact b1


/-- **A level-1 run in the history**: from event `N`, its `ℓ` rounds' challenges, its high part, sample and
answers, and the rest `l'` after its tail. -/
theorem mid_segPQ {n ℓ n' ℓ' ks : ℕ} (M : MidLvPQ Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ' ks)
    (V : FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOutPQ E2 ks M.L.t n} {l' : List Ev} (hR : RunMidPQ M V (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (tailOpsPQ M.L.nh M.ht M.wd ks V.N.na M.L.kq M.i).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) ∧
    (∀ k : Fin (ks + 1), ∃ c, h[N + 7 * ℓ + (M.L.nh + 3 + (k : ℕ))]? = some (Ev.sample c) ∧ o.s k = e2OfE c) ∧
    (∀ k < V.N.na, ∃ x, h[N + 7 * ℓ + (M.L.nh + 3 + (ks + 1) + k)]? = some (Ev.read x) ∧
      o.v.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 7 * ℓ :=
    (Lvm6.X.after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) h1).trans (Lvm6.X.length_rounds ℓ)
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run ℓ h1
  obtain ⟨a3, t1, t2, t3⟩ := tailPQ_run M.L ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs) h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l'))[j]? := fun j ↦ by rw [← hl, List.getElem?_drop]
  have hg3 : ∀ j < l₃.length, h[N + 7 * ℓ + j]? = l₃[j]? := fun j hj ↦ by
    rw [show N + 7 * ℓ + j = N + (7 * ℓ + j) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left, List.getElem?_append_left hj]
  refine ⟨?_, hlen, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · have e : l' = (h.drop N).drop (l₁.length + l₃.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop, a1, a3]
    congr 1
    omega
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := t1 k hk
    refine ⟨x, ?_, b2⟩
    rw [hg3 k (by rw [a3]; simp [tailOpsPQ]; omega)]; exact b1
  · obtain ⟨c, b1, b2⟩ := t2 k
    refine ⟨c, ?_, b2⟩
    rw [hg3 _ (by rw [a3]; simp [tailOpsPQ]; omega)]; exact b1
  · obtain ⟨x, b1, b2⟩ := t3 k hk
    refine ⟨x, ?_, b2⟩
    rw [hg3 _ (by rw [a3]; simp [tailOpsPQ]; omega)]; exact b1

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQHeap =====
section

/-!
# H-PQ2 replay (CN-REP): the fill state holds levels 0 and 1's values and the builder's event inputs

`frontSeg_ofPQ`: if every request's cell holds its event's value (`req_smpPQ`, `req_rdPQ`), then for every run of
levels 0 and 1 in the history's opening, the challenges and high parts are at the leader's `FDep` cells, level 1's
sample and answers at `bS`, `bV`, and the level-2 run's first `nL2` events at `bL2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir Lvm6.X Lvm6.XB LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram)

theorem mem_chPQ {i k : ℕ} (hi : i < 2) (hk : k < rndB i) :
    (NDB + baseDB i + 7 * k + 5, FDep.ch i k) ∈ reqsPQ ∧ (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2) ∈ reqsPQ := by
  unfold reqsPQ
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))))))

theorem mem_hiPQ {i k : ℕ} (hi : i < 2) (hk : k < rndB i) :
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k) ∈ reqsPQ := by
  unfold reqsPQ
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))))))

theorem mem_sPQ {k : ℕ} (hk : k < 232) : (T1 + 7 + k, bS + 2 * k) ∈ reqsPQ := by
  unfold reqsPQ
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))))))

theorem mem_vPQ {k : ℕ} (hk : k < 116) : (T1 + 239 + k, bV + 2 * k) ∈ reqsPQ := by
  unfold reqsPQ
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))))

theorem mem_l2PQ {k : ℕ} (hk : k < nL2) : (T1 + 365 + k, bL2 + 2 * k) ∈ reqsPQ := by
  unfold reqsPQ
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

/-- **The fill's level facts** in memory `M` for the history `h` (the leader's `FrontSegB` for the PQ ladder):
levels 0 and 1's challenges and high parts, level 1's sample and answers, the level-2 run's first `nL2` events. -/
def FrontSegPQ (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 231) (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2, Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 →
    RunMidPQ Lvm6.PQM1.M1 V2 l1 rs1 o1 l2 →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧
      (∀ k : Fin (231 + 1), rdE2 M (bS + 2 * (k : ℕ)) = o1.s k) ∧
      (∀ k < 116, rdE2 M (bV + 2 * k) = o1.v.getD k 0) ∧
      (∀ k < nL2, ∀ e, l2[k]? = some e → EvCell M (bL2 + 2 * k) e)

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqsPQ → ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqsPQ → ∀ x, h[n]? = some (Ev.read x) → rdE2 M dst = e2OfE x)

include hS in
theorem chF_ofPQ {i : ℕ} (hi : i < 2) {rs : List (Rnd E2)}
    (hr : ∀ k < rndB i, ∃ c c' : E, h[NDB + baseDB i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[NDB + baseDB i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChFB M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := mem_chPQ hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

include hR in
theorem hiF_ofPQ {i : ℕ} (hi : i < 2) {hs : List E2}
    (hh : ∀ k < rndB i, ∃ x, h[NDB + baseDB i + 7 * rndB i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiFB M i hs := fun k hk ↦ by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (mem_hiPQ hi hk) x b1, b2]

include hS hR in
theorem frontSeg_ofPQ (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 231) (hna : V2.N.na = 116) :
    FrontSegPQ V2 M h := by
  intro rs0 o0 l1 rs1 o1 l2 r0 r1
  have hN0 : NDB + baseDB 0 = NDB := rfl
  rw [← hN0] at r0
  obtain ⟨e1, -, e3, e4⟩ := Lvm6.Subfield32.X.mid_segS Lvm6.Subfield32.XB.midB0 r0
  have hb1 : NDB + baseDB 0 + 7 * 6 + (Lvm6.Subfield32.Deployed.tailOps2 Lvm6.Subfield32.XB.midB0.L.nh
      Lvm6.Subfield32.XB.midB0.ht Lvm6.Subfield32.XB.midB0.wd Lvm6.Subfield32.XB.midB0.L.ko
      Lvm6.Subfield32.XB.midB0.L.kq Lvm6.Subfield32.XB.midB0.i).length = NDB + baseDB 1 := by decide +kernel
  rw [e1, hb1] at r1
  obtain ⟨f1, -, f3, f4, f5, f6⟩ := mid_segPQ Lvm6.PQM1.M1 V2 r1
  have hT : NDB + baseDB 1 + 7 * 4 = T1 := rfl
  have hnh : Lvm6.PQM1.M1.L.nh = 4 := rfl
  have hl : NDB + baseDB 1 + 7 * 4 + (Lvm6.Whir.PQ.Int.Fmt.tailOpsPQ Lvm6.PQM1.M1.L.nh Lvm6.PQM1.M1.ht
      Lvm6.PQM1.M1.wd 231 V2.N.na Lvm6.PQM1.M1.L.kq Lvm6.PQM1.M1.i).length = T1 + 365 := by
    rw [hna]; decide +kernel
  rw [hl] at f1
  rw [hT, hnh] at f4 f5 f6
  refine ⟨chF_ofPQ hS (by norm_num) fun k hk ↦ e3 k hk, chF_ofPQ hS (by norm_num) fun k hk ↦ f3 k hk,
    hiF_ofPQ hR (by norm_num) fun k hk ↦ e4 k hk, hiF_ofPQ hR (by norm_num) fun k hk ↦ ?_, fun k ↦ ?_,
    fun k hk ↦ ?_, fun k hk e he ↦ ?_⟩
  · obtain ⟨x, b1, b2⟩ := f4 k hk
    exact ⟨x, by rw [show NDB + baseDB 1 + 7 * rndB 1 = T1 from rfl]; exact b1, b2⟩
  · obtain ⟨c, b1, b2⟩ := f5 k
    rw [show T1 + (4 + 3 + (k : ℕ)) = T1 + 7 + k by ring] at b1
    rw [hS _ _ (mem_sPQ k.isLt) c b1, b2]
  · obtain ⟨x, b1, b2⟩ := f6 k (by rw [hna]; exact hk)
    rw [show T1 + (4 + 3 + (231 + 1) + k) = T1 + 239 + k by ring] at b1
    rw [hR _ _ (mem_vPQ hk) x b1, b2]
  · rw [f1, List.getElem?_drop] at he
    cases e with
    | read x => exact hR _ _ (mem_l2PQ hk) x he
    | sample c => exact hS _ _ (mem_l2PQ hk) c he
    | _ => trivial

end Levels

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQQLen =====
section

/-!
# H-PQ2 replay (CN-REP): the PQ shape-B program opens `tPB i` positions (`QLen`)

`qlen_P₂PQ`: `QLen tPB (P₂PQ M1 V2 x)` for the deployed level 1 `M1` (21 positions) and any level 2 with `t = 9`
(`tPB = [30, 21, 9]`, FORMAT-HPQ2 §1) whose inner protocol follows `innerOpsD`; the hypothesis `hQ` of
`front_histB_mchg` (the leader's `qlen` with `LadBtB`, which FORMAT-HPQ2 retired).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.Rep

open Lvm6 Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Subfield32.Deployed
open Lvm6.Whir.PQ.Int.Top Lvm6.Whir.PQ.Int.Fmt
open Lvm6.XB (tPB)

theorem tPB_eq : tPB 0 = 30 ∧ tPB 1 = 21 ∧ tPB 2 = 9 := by decide +kernel

theorem qlen_tailPQ {t : ℕ → ℕ} {n n' m' : ℕ} (L : TailIface E2 n n' m') (ks na ht wd i Ts TQ : ℕ)
    (ok : (Fin (ks + 1) → E2) → Bool) (vals) (hL : L.t = t i) :
    QLen t (tailPQ L chalE2T ks na ht wd i Ts TQ ok vals) := by
  unfold tailPQ
  exact QLen.bind' (qlen_of_follows (follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.cap ht wd]) ⟨rfl, rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_grpT _ _) (noOpn_grp _))
    fun _ ↦ QLen.bind' (by unfold VerifierProgram.require; split <;> trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (QLen.bind' (qlen_of_follows (follows_grpT _ _) (noOpn_grp _))
      fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
        ⟨List.length_ofFn.trans hL, fun _ ↦ trivial⟩) fun _ ↦ trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (by unfold VerifierProgram.require; split <;> trivial)
    fun _ ↦ trivial

theorem qlen_termPQ {t : ℕ → ℕ} {n ℓ ks : ℕ} (V : FinPQ Lvm6.Subfield32.Deployed.WtE n ℓ ks) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : V.β) (hV : V.t = t V.i) : QLen t (termPQ chalE2T V s v b) := by
  unfold termPQ
  exact QLen.bind' (qlen_of_follows (follows_grpT _ _) (noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_grpT _ _) (noOpn_grp _))
    fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings V.i _) from
      ⟨List.length_ofFn.trans hV, fun _ ↦ trivial⟩)
    fun _ ↦ qlen_ite (fun _ ↦ trivial) fun _ ↦ trivial

theorem noOpn_innerOpsD : NoOpn innerOpsD := noOpn_of _ (by decide +kernel)

/-- **The PQ opening opens `tPB i` positions**, for the deployed `M1` and a level 2 with `t = 9`, index 2 and an
inner protocol following `innerOpsD`. -/
theorem qlen_whirPQ (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 231)
    (hin : ∀ w σ s v, Follows (V2.inner w σ s v) innerOpsD) (ht : V2.t = 9) (hi : V2.i = 2)
    (cl : StackClaim6) : QLen tPB (whirPQ (Int.ladPQD Lvm6.PQM1.M1 V2) cl) := by
  obtain ⟨h0, h1, h2⟩ := tPB_eq
  unfold whirPQ Int.ladPQD
  rw [ladPQP]
  refine QLen.bind' (qlen_of_follows (follows_roundsPT Lvm6.Subfield32.XB.midB0.Tf 6) (noOpn_rounds 6))
    fun _ ↦ QLen.bind' (Lvm6.KBB.Four.qlen_tailP2 _ _ _ _ _ _ _ (by rw [show Lvm6.Subfield32.XB.midB0.i = 0 from rfl, h0]; rfl)) fun _ ↦ ?_
  rw [ladPQP]
  exact QLen.bind' (qlen_of_follows (follows_roundsPT _ 4) (noOpn_rounds 4))
    fun _ ↦ QLen.bind' (qlen_tailPQ _ _ _ _ _ _ _ _ _ _ (by rw [show Lvm6.PQM1.M1.i = 1 from rfl, h1]; rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (hin _ _ _ _) noOpn_innerOpsD)
    fun _ ↦ qlen_termPQ V2 _ _ _ (by rw [ht, hi, h2])

/-- **`hQ` at the H-PQ2 shape-B program.** -/
theorem qlen_P₂PQ (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 231)
    (hin : ∀ w σ s v, Follows (V2.inner w σ s v) innerOpsD) (ht : V2.t = 9) (hi : V2.i = 2) (x : List UInt8) :
    QLen tPB (P₂PQ Lvm6.PQM1.M1 V2 x) := by
  unfold P₂PQ Lvm6.KBB.Four.progW Lvm6.KBB.Four.restW
  exact QLen.bind' (show QLen tPB Lvm.E2V.e2Read from QLen.bind' (fun _ ↦ trivial) (fun _ ↦ trivial))
    fun _ ↦ QLen.bind' Lvm6.KBB.Four.qlen_commitB fun _ ↦ QLen.bind' (Lvm6.KBB.Four.qlenPhase _ _ _)
    fun _ ↦ QLen.bind' (Lvm6.KBB.Four.qlen_ringB _ _) fun cl ↦ qlen_whirPQ V2 hin ht hi cl

/-- At CN-PD2's `V2 b`. -/
theorem qlen_P₂PQ_H (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (x : List UInt8) :
    QLen tPB (P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b) x) :=
  qlen_P₂PQ _ (fun w σ s v ↦ follows_innerD w σ s v) rfl rfl x

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQDesc =====
section

/-!
# H-PQ2 replay (CN-REP): the PQ extractor's descent (`descendsPQ`)

The decoder's back half `descPQB bld = fillPQ ; bld ; descPQ x2PD (LvB FDep) finXB` (the fill, CN-BLD's level-2
system builder `bld`, the PQ descent with the solver `x2PD`). `descendsPQ`: on every accepted, in-domain,
non-fully-bad replay with a good history (`GPQ`), it ends with `Inv`, no output, and the heap holding the picked
claim (`HeapHoldsB … (pick6 IDB h)`), from the builder's obligation `BuildOK b bld` and P18's inner specs.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Rep

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (ExBip VBip nodup_snd_of_not_fullBad SameNQ)
open Lvm6.BipBridge (rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg)
open Lvm6.XB (pzB htB occB zpB wBB nChB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (schemeBU)
open Lvm6.Subfield32.Snd (ok₂)
open Lvm6.Whir.PQ.Int.Top (P₂PQ GPQ)

/-- **The PQ decoder's back half**: the fill, the level-2 system builder `bld`, the PQ descent. -/
def descPQB (bld : XIR) : XIR :=
  .seq fillPQ (.seq bld (descPQ Lvm6.Whir.PQ.Int.x2PD (Lvm6.Subfield32.Desc.LvB FDep) Lvm6.XB.finXB))

/-- **The descent obligation of `ReplayB`** (`descendsBC`'s conclusion, for a back half `descB`, a good history
`G` and a shape-B program `P`). -/
def DescendsPQ (descB : XIR) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ (Φ : Phases) (vk : Digest) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h h_rep : List Ev},
    ExBip (schemeBU Φ vk P (ok₂ vk)) (fun _ => .mchg) (fun _ x h => (x, h)) c raw L = some (x, h) →
    SameNQ h h_rep → (Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_rep ∧ G h_rep) →
    SizeBC π.size → expandFront π = some front → FrontMatches front raw → W.InDomW c π L → ¬ FullBad L →
    Inv (preOutBC frontAllBC descB (extractorInput c π L)).M ∧
      (preOutBC frontAllBC descB (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC descB (extractorInput c π L)).M (pick6 Lvm6.Subfield32.Deployed.IDB h)


theorem lens_PQ : (opsOf (levsB P17B) (sched6B P17B)).length = 1476 ∧
    (opsOf (levsB P17B) (openPartB P17B)).length = 835 := by
  rw [Lvm6.Whir.PQ.Int.Fmt.opsOpenPQ_eq]; decide +kernel

/-- **The opening starts at event `NDB`**: the PQ opening's run is the history's last `835` events. -/
theorem n0_eqPQ {n'' ℓ'' ks : ℕ} (M1 : MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2 : FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) (hf : Lvm6.Whir.PQ.Int.Fmt.FmtPQ M1 V2)
    {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hs : List.Forall₂ (Lvm6.XB.EvSrcB S π L) Lvm6.XB.srcsB h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool}
    (hN : (whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDB := by
  have h1 := Lvm6.X.after_length _ (Lvm6.Whir.PQ.Int.Fmt.follows_whirPQ M1 V2 hf cl) hN
  have h2 := hs.length_eq
  rw [show Lvm6.XB.srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length from Lvm6.X.length_srcsOp _ _ _ _ _ _ _ _] at h2
  obtain ⟨e1, e2⟩ := lens_PQ
  rw [List.length_drop, e2] at h1
  rw [e1] at h2
  unfold NDB
  omega


theorem rdE2_congr {M M' : Mem} {a : ℕ} (h0 : rd M a = rd M' a) (h1 : rd M (a + 1) = rd M' (a + 1)) :
    Lvm6.X.rdE2 M a = Lvm6.X.rdE2 M' a := by
  unfold Lvm6.X.rdE2 rdK; rw [h0, h1]

/-- **The front heap after the builder** (`FrontHeapPQ` at `layD`): the fill state's rows, level-1 word,
challenges and high parts survive the builder (they lie below `bDep`, outside `layD`'s windows); the builder lays
out the system (`BuildOK`) from the fill state's inputs (`BldIn`: level 2's word from the rows, the sample, answers
and events from `FrontSegPQ`). -/
theorem frontHeap_PQ (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) {bld : XIR} (hB : BuildOK b bld)
    (I : Array RecursionFast.Word) (s₁ : St) (hI : Inv s₁.M) (hsz : 2 ^ 34 ≤ s₁.M.size) (h : List Ev)
    (hRows : RowsDB s₁.M h) (hSeg : FrontSegPQ (Lvm6.Whir.PQ.CNPD2.V2 b) s₁.M h) :
    ∀ rs0 o0 l1 rs1 o1 l2, Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 →
      RunMidPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b) l1 rs1 o1 l2 →
      FrontHeapPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b) Lvm6.Whir.PQ.Int.layD FDep (semXIR I bld s₁)
        (commits h) rs0 o0 rs1 o1 l2 := by
  intro rs0 o0 l1 rs1 o1 l2 r0 r1
  obtain ⟨c0, c1, i0, i1, sS, sV, sE⟩ := hSeg rs0 o0 l1 rs1 o1 l2 r0 r1
  obtain ⟨hlen, hrows⟩ := hRows
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  have w1 := Lvm6.Subfield32.XB.holdsW_rowsB (i := 1) (h := 22) (ℓ := 4) (by omega) b1 rfl rfl b4
  have w2 := Lvm6.Subfield32.XB.holdsW_rowsB (i := 2) (h := 22) (ℓ := 4) (by omega) d1 rfl rfl d4
  have hin : BldIn (Lvm6.Whir.PQ.CNPD2.V2 b) s₁.M (commits h) o1 l2 := ⟨w2, sS, sV, sE⟩
  obtain ⟨hsys, -, -, hfr⟩ := hB I s₁ (commits h) o1 l2 hI hsz hin
  have hmA : Lvm6.Whir.PQ.Int.layD.mA = 1000000000 := rfl
  have hmX : Lvm6.Whir.PQ.Int.layD.mX = 2000000000 := rfl
  have hmY : Lvm6.Whir.PQ.Int.layD.mY = 3000000000 := rfl
  have hdD : Lvm6.Whir.PQ.Int.layD.dD = 256 := rfl
  have hnr : Lvm6.Whir.PQ.Int.layD.nr = 2 ^ 19 := rfl
  have hbD : Lvm6.XGB.bDep = 3800000000 := rfl
  have hw : Lvm6.XGB.wB6 0 = 134217728 ∧ Lvm6.XGB.wB6 1 = 2080374784 ∧ Lvm6.XGB.wB6 2 = 2617245696 :=
    ⟨rfl, rfl, rfl⟩
  have hreg : regs = 256 := rfl
  have lowF : ∀ y, regs ≤ y → y < 1000000000 → rd (semXIR I bld s₁).M y = rd s₁.M y := fun y hy hy' ↦
    hfr y hy (by omega) (by rw [hmA]; omega) (by rw [hmX]; omega) (by rw [hmY]; omega)
  have midF : ∀ y, 2000000512 ≤ y → y < 3000000000 → rd (semXIR I bld s₁).M y = rd s₁.M y := fun y hy hy' ↦
    hfr y (by omega) (by omega) (by rw [hmA, hdD, hnr]; omega) (by rw [hmX]; omega) (by rw [hmY]; omega)
  have hFD : ∀ i < 2, ∀ k < 6, 33554432 ≤ FDep.ch i k ∧ FDep.ch i k + 3 < 33600000 ∧
      33554432 ≤ FDep.hi i + 2 * k ∧ FDep.hi i + 2 * k + 1 < 33600000 := by
    intro i hi k hk
    show 33554432 ≤ 33554432 + 32 * i + 4 * k ∧ 33554432 + 32 * i + 4 * k + 3 < 33600000 ∧
      33554432 ≤ 33554688 + 16 * i + 2 * k ∧ 33554688 + 16 * i + 2 * k + 1 < 33600000
    omega
  refine ⟨?_, fun p u ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, hsys⟩
  · obtain ⟨row, c, e1, e2, e3, e4⟩ := Lvm6.Subfield32.XB.rows0_bridgeB (by omega) a1 a3 a4
    refine ⟨row, c, e1, e2, e3, fun p hp t ht ↦ ?_⟩
    rw [← e4 p hp t ht]
    have hp' : p < 8388608 := by simpa using hp
    have a := lowF (Lvm6.XGB.wB6 0 + 43 * p + t) (by rw [hw.1, hreg]; omega) (by rw [hw.1]; omega)
    unfold rdK
    rw [a]
  · have hp' : (p : ℕ) < 4194304 := by simpa using p.isLt
    have hu' : LeanVM.Protocol.Whir.bitsToNat u < 16 := by simpa using LeanVM.Protocol.Whir.bitsToNat_lt u
    have e16 : (2 : ℕ) ^ (0 + 4) = 16 := rfl
    have hb : (p : ℕ) * 2 ^ (0 + 4) + LeanVM.Protocol.Whir.bitsToNat u < 67108864 := by rw [e16]; omega
    refine (rdE2_congr ?_ ?_).trans (w1 p u)
    · generalize (p : ℕ) * 2 ^ (0 + 4) + LeanVM.Protocol.Whir.bitsToNat u = X at hb ⊢
      exact midF _ (by rw [hw.2.1]; omega) (by rw [hw.2.1]; omega)
    · generalize (p : ℕ) * 2 ^ (0 + 4) + LeanVM.Protocol.Whir.bitsToNat u = X at hb ⊢
      exact midF _ (by rw [hw.2.1]; omega) (by rw [hw.2.1]; omega)
  · obtain ⟨x1, x2⟩ := c0 k hk
    obtain ⟨y1, y2, -, -⟩ := hFD 0 (by norm_num) k hk
    exact ⟨(rdE2_congr (lowF _ (by omega) (by omega)) (lowF _ (by omega) (by omega))).trans x1,
      (rdE2_congr (lowF _ (by omega) (by omega)) (lowF _ (by omega) (by omega))).trans x2⟩
  · obtain ⟨x1, x2⟩ := c1 k hk
    obtain ⟨y1, y2, -, -⟩ := hFD 1 (by norm_num) k (by omega)
    exact ⟨(rdE2_congr (lowF _ (by omega) (by omega)) (lowF _ (by omega) (by omega))).trans x1,
      (rdE2_congr (lowF _ (by omega) (by omega)) (lowF _ (by omega) (by omega))).trans x2⟩
  · obtain ⟨-, -, y1, y2⟩ := hFD 0 (by norm_num) k hk
    exact (rdE2_congr (lowF _ (by omega) (by omega)) (lowF _ (by omega) (by omega))).trans (i0 k hk)
  · obtain ⟨-, -, y1, y2⟩ := hFD 1 (by norm_num) k (by omega)
    exact (rdE2_congr (lowF _ (by omega) (by omega)) (lowF _ (by omega) (by omega))).trans (i1 k hk)


/-- FORMAT-HPQ2's chain messages and fill sources lie in the compact front's regions (kernel). -/
theorem regionsB_PQ : RegionsB := by
  refine ⟨?_, ?_⟩
  · unfold Lvm6.XB.msgsB inRegion8; decide +kernel
  · decide +kernel

/-- **The builder keeps `Inv` and the output**: `BuildOK` at a canonical input (the cells' own values, an empty
level-2 log). -/
theorem bld_inv (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) {bld : XIR} (hB : BuildOK b bld)
    (I : Array RecursionFast.Word) (s : St) (hI : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (hw : HoldsW s.M (Lvm6.XGB.wB6 2) 22 (0 + 4)
      ((Lvm6.Whir.PQ.CNPD2.V2 b).word (cs.take ((Lvm6.Whir.PQ.CNPD2.V2 b).i + 1)))) :
    Inv (semXIR I bld s).M ∧ (semXIR I bld s).o = s.o := by
  let o : TailOutPQ E2 231 Lvm6.PQM1.M1.L.t (2 ^ 22) :=
    ⟨[], fun k ↦ Lvm6.X.rdE2 s.M (bS + 2 * (k : ℕ)), (List.range 116).map fun k ↦ Lvm6.X.rdE2 s.M (bV + 2 * k),
      fun _ ↦ 0, 0, 0⟩
  have hin : BldIn (Lvm6.Whir.PQ.CNPD2.V2 b) s.M cs o [] :=
    ⟨hw, fun _ ↦ rfl, fun k hk ↦ by simp [o, List.getD_eq_getElem?_getD, hk], fun k _ e he ↦ by simp at he⟩
  obtain ⟨-, h1, h2, -⟩ := hB I s cs o [] hI hsz hin
  exact ⟨h1, h2⟩

/-- `preOutBC` behind the full compact front is the back half run on `frontStBC` (generic in the back half). -/
theorem kfix_preOutBC_eq (d : XIR) (inp : List RecursionFast.Word) :
    preOutBC frontAllBC d inp = semXIR inp.toArray d (frontStBC inp) := rfl

/-- The PQ back half's run, by equation lemmas (generic in the fill, the builder, the solver, the levels and the
final block, so the kernel never unfolds a concrete program). -/
theorem kfix_semDescPQB (I : Array RecursionFast.Word) (fill bld x2 fin : XIR) (Lv : ℕ → LevelX) (s : St) :
    semXIR I (.seq fill (.seq bld (descPQ x2 Lv fin))) s =
      semXIR I fin (lvRunPQ I x2 Lv (semXIR I bld (semXIR I fill s)) 3) := by
  rw [descPQ, semXIR, semXIR, semXIR, semXIR, semXIR, lvRunPQ, lvRunPQ, lvRunPQ]

set_option maxRecDepth 100000 in
/-- **The PQ descent** (`descendsBC` for H-PQ2): from the builder's obligation and P18's inner specs, the decoder's
back half `descPQB bld` descends every good replay to the picked claim. -/
theorem descendsPQ (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) {bld : XIR} (hB : BuildOK b bld)
    (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    DescendsPQ (descPQB bld) (GPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))
      (P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) := by
  intro Φ vk c π front raw L x h h_rep hE hsnq hpost hπ hexp hM hDom hFB
  obtain ⟨⟨hp, -⟩, cl, hma, ht, N₀, -, h2, hsem⟩ := hpost
  have hfmt := Lvm6.PQM1.Inst.fmt_H b
  have hF := Lvm6.Whir.PQ.Int.Fmt.follows_P₂PQ _ _ hfmt x
  have hQ := qlen_P₂PQ_H b x
  obtain ⟨hSep, -, hcm, hfor⟩ := front_histB_mchg Φ vk (P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) (ok₂ vk)
    (nodup_snd_of_not_fullBad hFB) hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC regionsB_PQ (c := c) hπ hexp hM hDom.2.1 hDom.2.2
    (notStateHit_of_notFullBad hFB) hSep
  have hfor' := Lvm6.BipBridge.SameNQ.evSrcB hfor hsnq
  have hcm' : commits h_rep = (List.range 3).map (fun i =>
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++
        rowsBMchg i (L.take (sepIdxOf L ((fmAns (Lvm6.XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
          (Lvm6.XB.capB raw i) p)) :=
    (Lvm.Bip.SameNQ.commits_eq hsnq).symm.trans hcm
  have hszF : 67108864 ≤ (frontStBC (extractorInput c π L)).M.size := by
    rw [frontStBC, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [Lvm6.XB.mem6B]; omega
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fillPQ_sem (extractorInput c π L).toArray _ m1 hszF
  generalize hs₁ : semXIR (extractorInput c π L).toArray fillPQ (frontStBC (extractorInput c π L)) = s₁
    at f1 f2 f3 f4 f5 f6
  have hRows : RowsDB s₁.M h_rep := by
    refine ⟨by rw [hcm']; simp, fun i hi => ?_⟩
    have hg : (commits h_rep).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++
          rowsBMchg i (L.take (sepIdxOf L ((fmAns (Lvm6.XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
            (Lvm6.XB.capB raw i) p) := by
      rw [hcm', List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBB i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [wBB]
      rw [f3 _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : FrontSegPQ (Lvm6.Whir.PQ.CNPD2.V2 b) s₁.M h_rep :=
    frontSeg_ofPQ (fun n dst hr cc he => req_smpPQ hfor' f1 m4 hr he)
      (fun n dst hr x he => req_rdPQ rfl hM hfor' f1 f2 m5 hr he) _ rfl
  have hN := n0_eqPQ _ _ hfmt hfor' h2
  rw [hN] at hsem
  have hsz : 2 ^ 34 ≤ s₁.M.size := by
    rw [f6]
    simp only [frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, Lvm6.XB.mem6B]
    omega
  have hw2 : HoldsW s₁.M (Lvm6.XGB.wB6 2) 22 (0 + 4)
      ((Lvm6.Whir.PQ.CNPD2.V2 b).word ((commits h_rep).take ((Lvm6.Whir.PQ.CNPD2.V2 b).i + 1))) := by
    obtain ⟨hlen, hrows⟩ := hRows
    obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
    exact Lvm6.Subfield32.XB.holdsW_rowsB (i := 2) (h := 22) (ℓ := 4) (by omega) d1 rfl rfl d4
  obtain ⟨hI₀, hO₀⟩ := bld_inv b hB (extractorInput c π L).toArray s₁ f4 hsz _ hw2
  have hsz₀ : 2 ^ 34 ≤ (semXIR (extractorInput c π L).toArray bld s₁).M.size := by rw [size_sem]; exact hsz
  have hMach := mach_ofPQ (Lvm6.Whir.PQ.CNPD2.V2 b) Lvm6.Whir.PQ.Int.x2PD Lvm6.Whir.PQ.Int.layD FDep
    Lvm6.XGB.cellsOK rfl le_rfl (extractorInput c π L).toArray _ hI₀ hsz₀ (commits h_rep) (h_rep.drop NDB)
    (frontHeap_PQ b hB (extractorInput c π L).toArray s₁ f4 hsz h_rep hRows hSeg)
  have hchain := Lvm6.Whir.PQ.Int.chain_D_x2P Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)
    (Lvm6.PQM1.ladOK_ladH b hinner hinnerU Lvm6.PQM1.midHX_holds Lvm6.PQM1.finHX_holds) Lvm6.PQM1.M1_dom1
    (by rw [Lvm6.PQM1.M1_d]; norm_num) rfl (by show 255 + 3 ≤ 259; norm_num) rfl
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := hchain (extractorInput c π L).toArray (Lvm6.Subfield32.Desc.LvB FDep) 86
    Lvm6.XGB.bDep _ cl hma (commits h_rep) (h_rep.drop NDB) hsem hMach
  have hO₁ : (semXIR (extractorInput c π L).toArray bld s₁).o = #[] := by rw [hO₀, f5, m2]
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI'
    (hO'.trans hO₁) (by rw [lvRunPQ_size]; exact hsz₀)
  rw [Lvm6.BipBridge.SameNQ.pick6_IDB hsnq, Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontAllBC (descPQB bld) (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray Lvm6.XB.finXB
        (lvRunPQ (extractorInput c π L).toArray Lvm6.Whir.PQ.Int.x2PD (Lvm6.Subfield32.Desc.LvB FDep)
          (semXIR (extractorInput c π L).toArray bld s₁) 3) := by
    rw [← hs₁, kfix_preOutBC_eq, descPQB, kfix_semDescPQB]
  rw [hpre]
  exact ⟨y1, y2, y3⟩

end Lvm6.Whir.PQ.Rep


end

-- ===== module PQRep =====
section

/-!
# H-PQ2 replay (CN-REP): `ReplayB` from a twin replay and a descent

`repB_of`: `ReplayB VS (decBOfC frontAllBC descB) G P` from the twin replay of `VS` (`TwinPQ VS P`, CN-VS's
`VSPQWith_replays` shape: an accepted compact proof expands to a raw proof the shape-B program accepts) and the
descent (`DescendsPQ descB G P`), with the leader's header, tape and output bridges (`hdrKey6C_eq_of_front`,
`hdrTapeBC`, `extEqBC_tape`; the compact codec keeps the key at bytes `72 … 104`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Rep

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (ExBip VBip SameNQ)
open Lvm6.Cert (VScU3 schemeBU DD)
open Lvm6.Subfield32.Snd (ok₂)

/-- **The twin replay of a compact shape-B verifier `VS`** for the shape-B program `P`: an accepted proof has a
compact size, expands to a front, and matches a raw proof of size `pzB` that the MCHG replay of `P` accepts. -/
def TwinPQ (VS : SProg) (P : List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof), (VS vk c π).runLog L = some true →
    SizeBC π.size ∧ ∃ front raw : Proof, expandFront π = some front ∧ isS raw = true ∧ Cert.isB raw = true ∧
      raw.size = Lvm6.XB.pzB ∧ FrontMatches front raw ∧
      (VBip (schemeBU Φ vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true

/-- **`ReplayB` from the twin replay and the descent.** -/
theorem repB_of {VS : SProg} {descB : XIR} {G : List Ev → Prop} {P : List UInt8 → VerifierProgram Bool}
    (hT : TwinPQ VS P) (hD : DescendsPQ descB G P) :
    Lvm6.Whir.PQ.Int.Top.ReplayB VS (decBOfC frontAllBC descB) G P := by
  intro hB vk L c π hS hacc hfb
  obtain ⟨hπsz, front, raw, hexp, -, hBraw, -, hFM, haccBU⟩ := hT (V.Φ6 V.base6 hB) L vk c π hacc
  refine ⟨raw, hBraw, haccBU, fun _ ↦ hdrKey6C_eq_of_front hπsz hexp hFM, fun x h h_rep hp hsnq hpost hDom ↦ ?_⟩
  obtain ⟨hI, hO, hH⟩ := hD (V.Φ6 V.base6 hB) vk hp hsnq hpost hπsz hexp hFM hDom hfb
  have hTape := hdrTapeBC (c := c) (L := L) hπsz hexp hFM (Lvm6.BipBridge.exBip_runB _ _ _ _ hp).1
  exact extEqBC_tape (accV (VScU3 VS)) DD (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz
    hDom hI hO hH

/-- Control: the leader's compact verifier meets `TwinPQ` at the leader's program. -/
theorem twin_leader : TwinPQ Lvm6.CombinedWire.VSBcompact Lvm6.Subfield32.Snd.P₂ :=
  fun Φ L vk c π hacc ↦ Lvm6.CombinedWire.VSBcompact_replays Φ L vk c π hacc

/-- **`ReplayB` at H-PQ2** for any compact verifier with the twin replay of `P₂PQ M1 (V2 b)`, the decoder
`decBOfC frontAllBC (descPQB bld)`, from the builder's obligation and P18's inner specs. -/
theorem repB_PQ_of (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) {VS : SProg} {bld : XIR}
    (hT : TwinPQ VS (Lvm6.Whir.PQ.Int.Top.P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))) (hB : BuildOK b bld)
    (hinner : InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU : InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    Lvm6.Whir.PQ.Int.Top.ReplayB VS (decBOfC frontAllBC (descPQB bld))
      (Lvm6.Whir.PQ.Int.Top.GPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))
      (Lvm6.Whir.PQ.Int.Top.P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) :=
  repB_of hT (descendsPQ b hB hinner hinnerU)

end Lvm6.Whir.PQ.Rep


end

