/-
  Submodule 2B (Part 1 — Algebraic Core & Pure-Forward LoopIR Gadgets for `EV-HPQ2`):
  Pure `BM` LoopIR gadgets and `Hs` / `HsA` proofs for `every` (`M = 22`) Level-2 `H-PQ2`
  (`m = 9`, `COEFS = 512`, `R = 8`, `ht = 17`, `w2 = 17`, `SAMPLES = 80`, `sc = 13` split `4+4+5`).

  100% forward-deterministic LoopIR (`mulAdd`, `lin`, `assert0`, `g2Mul`, `g2Lin`) — ZERO witness
  hints, 100% solvable by `r3typed/src/witness.rs`:
  * Pure-forward `B32` unpack (`unpackB32G`, 35 K-rows/word) using `c_x = (x^(2^32) + x)⁻¹`:
    `g_hi = c_x * (w^(2^32) + w)`, `g_lo = w + x * g_hi`, with automatic algebraic theorems
    `unpackLo_isB32`, `unpackHi_isB32`, `unpack_recomp`, `unpack_unique` (ZERO separate B32 check
    rows needed; `b32CheckG` also provided as reusable helper).
  * Pure-forward `tauCheckG` (36 K-rows/query): `tau(ge) = ge.re + (x * c_x) * (ge.re^(2^32) + ge.re)`.
  * Pure-forward `allImNonZeroG` (`151` K-rows total for all `80` `ξ_t` + `ζ`): batch product of
    imaginary parts `P_im` checked via `P_im^(2^64 - 1) = 1`.
  * Pure-forward norm-conjugate `e2InvG` (`78` K-rows) + single cross-query Montgomery batch
    inversion `montBatchInvG` (`3*(N-1)` `g2Mul`s + `82` K-rows) inverting `eq_mid[15]` and all
    `17 * 81 = 1,377` query denominators `(x_p + ξ_t)` and `(Ŵ_4(x_p) + ζ)` in ONE batch.
  * `Subfield32` `B32` domain basis `b32Basis`, `posGenB32`, `whatKG` (25 K-rows/query),
    `novelKG` (511 K-rows/query), `xPrimeG` (88 K-rows once), 5-layer additive NTT `wModNG`
    (`W = γ₀ · V mod (Ŵ_4 + ζ)`), Horner-folded `gEAtG` (no `apow` table).
-/
import Lvm6QCPos
import Lvm6QKLayKit
import Lvm6QCVals

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Lvm6.QC.PQ2

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QC
open Finset

variable {c : Ctx} {M : Mem}

/-! ## 1. Field basics (`K = GF(2^64)`, `B32 = GF(2^32)`, `E2 = K[y]/(y² + xy + 1)`) -/
theorem K_two : (2 : K) = 0 := CharP.cast_eq_zero K 2
theorem E2_two : (2 : E2) = 0 := CharTwo.two_eq_zero

theorem K_add_self (a : K) : a + a = 0 := by
  rw [← two_mul, K_two, zero_mul]

theorem K_pow_card (a : K) : a ^ 2 ^ 64 = a := by
  have h := FiniteField.pow_card a
  rwa [card_K6] at h

theorem K_add_pow_two_pow : ∀ (k : ℕ) (a b : K), (a + b) ^ 2 ^ k = a ^ 2 ^ k + b ^ 2 ^ k
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, K_add_pow_two_pow k a b]
    have h2 : (a ^ 2 ^ k + b ^ 2 ^ k) ^ 2 = (a ^ 2 ^ k) ^ 2 + (b ^ 2 ^ k) ^ 2 := by
      linear_combination (a ^ 2 ^ k * b ^ 2 ^ k) * K_two
    exact h2

theorem toBF64_sq (a : FK) : FK.toBF64 (FK.sq a) = (FK.toBF64 a) ^ 2 := by
  rw [sq, ← FK.toBF64_mul]
  congr 1
  exact FK.sq_eq_mul a

theorem toBF64_frob : ∀ (k : ℕ) (a : FK), FK.toBF64 (FK.frob k a) = (FK.toBF64 a) ^ 2 ^ k
  | 0, a => by simp [FK.frob]
  | k + 1, a => by
    rw [FK.frob, toBF64_frob k (FK.sq a), toBF64_sq, ← pow_mul, pow_succ']

/-- `x` in `FK` and `K`. -/
def xFK : FK := FK.x
noncomputable def xK : K := FK.toBF64 xFK

theorem xK_eq_g : xK = g := rfl

/-- `c_x = (x^(2^32) + x)⁻¹` in `FK`, and `x * c_x` for `tau(ge)` (literal constants, kernel-checked via `ℕ`). -/
def cXFK : FK := ⟨0x53cad161bf5a89c7⟩
def xcXFK : FK := ⟨0xa795a2c37eb5138e⟩

theorem cXFK_mul : cXFK * (FK.frob 32 FK.x + FK.x) = 1 := by
  rw [FK.eq_iff_toNat, FK.mul_toNat, FK.add_toNat, FK.frob_toNat]
  decide +kernel

theorem cXFK_b32 : FK.frob 32 cXFK = cXFK := by
  rw [FK.eq_iff_toNat, FK.frob_toNat]
  decide +kernel

theorem xcXFK_eq : xcXFK = FK.x * cXFK := by
  rw [FK.eq_iff_toNat, FK.mul_toNat]
  decide +kernel

theorem xFK_frob32_ne : FK.frob 32 FK.x ≠ FK.x := by
  rw [ne_eq, FK.eq_iff_toNat, FK.frob_toNat]
  decide +kernel

theorem cXK_mul : FK.toBF64 cXFK * (xK ^ 2 ^ 32 + xK) = 1 := by
  have h := congrArg FK.toBF64 cXFK_mul
  rw [FK.toBF64_mul, FK.toBF64_add, toBF64_frob, FK.toBF64_one] at h
  exact h

theorem cXK_b32 : (FK.toBF64 cXFK) ^ 2 ^ 32 = FK.toBF64 cXFK := by
  have h := congrArg FK.toBF64 cXFK_b32
  rw [toBF64_frob] at h
  exact h

/-- Membership in `B32 = GF(2^32) ⊂ K`. -/
def isB32 (a : K) : Prop := a ^ 2 ^ 32 = a

/-- Algebraic `B32` high coordinate of `w = a + x·b`: `b = c_x · (w^(2^32) + w)`. -/
noncomputable def unpackHi (w : K) : K := FK.toBF64 cXFK * (w ^ 2 ^ 32 + w)

/-- Algebraic `B32` low coordinate of `w = a + x·b`: `a = w + x·b`. -/
noncomputable def unpackLo (w : K) : K := w + xK * unpackHi w

/-- The `B32`-linear projection `τ(e) = a₀` for `e = (a₀ + x·b₀) + y·(a₁ + x·b₁)`. -/
noncomputable def tauE2 (e : E2) : K := unpackLo e.re

theorem unpackHi_isB32 (w : K) : isB32 (unpackHi w) := by
  unfold isB32 unpackHi
  rw [mul_pow, cXK_b32, K_add_pow_two_pow, ← pow_mul, show (2 ^ 32 : ℕ) * 2 ^ 32 = 2 ^ 64 by decide,
    K_pow_card, add_comm]

theorem unpackLo_isB32 (w : K) : isB32 (unpackLo w) := by
  unfold isB32 unpackLo
  rw [K_add_pow_two_pow, mul_pow, unpackHi_isB32 w]
  have h1 : xK ^ 2 ^ 32 * unpackHi w = xK * unpackHi w + (w ^ 2 ^ 32 + w) := by
    have hm : (xK ^ 2 ^ 32 + xK) * unpackHi w = w ^ 2 ^ 32 + w := by
      unfold unpackHi
      rw [← mul_assoc, mul_comm (xK ^ 2 ^ 32 + xK), cXK_mul, one_mul]
    linear_combination hm - (xK * unpackHi w) * K_two
  rw [h1]
  linear_combination (w ^ 2 ^ 32) * K_two

theorem unpack_recomp (w : K) : unpackLo w + xK * unpackHi w = w := by
  unfold unpackLo
  linear_combination (xK * unpackHi w) * K_two

theorem unpack_unique {a b : K} (ha : isB32 a) (hb : isB32 b) :
    unpackLo (a + xK * b) = a ∧ unpackHi (a + xK * b) = b := by
  have hhi : unpackHi (a + xK * b) = b := by
    unfold unpackHi
    rw [K_add_pow_two_pow, mul_pow, ha, hb]
    have e : a + xK ^ 2 ^ 32 * b + (a + xK * b) = (xK ^ 2 ^ 32 + xK) * b := by
      linear_combination a * K_two
    rw [e, ← mul_assoc, cXK_mul, one_mul]
  refine ⟨?_, hhi⟩
  unfold unpackLo
  rw [hhi]
  linear_combination (xK * b) * K_two

theorem tauE2_b32 {a0 b0 a1 b1 : K} (ha0 : isB32 a0) (hb0 : isB32 b0) :
    tauE2 (⟨a0 + xK * b0, a1 + xK * b1⟩ : E2) = a0 :=
  (unpack_unique ha0 hb0).1

/-! ## 2. `Subfield32` `B32` basis, subspace normalizers, novel basis, `xPrime`, and 5-layer NTT -/

/-- The 32 basis vectors of `B32 = GF(2^32) ⊂ K` (`Subfield32Domain.coordinates[0..31]`). -/
def b32Basis : List FK := [
  ⟨0x0000000000000001⟩, ⟨0xb8c446ceee050a0a⟩, ⟨0xe59371a0b19f7702⟩, ⟨0x5c79d7311f0ac950⟩,
  ⟨0x58ac9a23d208ac45⟩, ⟨0x507db9592f84844d⟩, ⟨0xad24c1983a866600⟩, ⟨0x5e15840fbae936c3⟩,
  ⟨0xfcc2ab3699fc7c7d⟩, ⟨0x199a05ca03006052⟩, ⟨0xaf54807df1cabd91⟩, ⟨0x5eb72afd85025c89⟩,
  ⟨0xae2f2da36409dd9a⟩, ⟨0xfb20ee9b22f7def3⟩, ⟨0xe9584eecc4a45719⟩, ⟨0x1e04433d5888d53b⟩,
  ⟨0x4136253abfe763cc⟩, ⟨0xa00c96c8f614b0f7⟩, ⟨0x1dd8ddac15ac67a8⟩, ⟨0x405b386955231e9e⟩,
  ⟨0xfe07faf285508130⟩, ⟨0x0bf4d53553e22d10⟩, ⟨0xec0bb6c37bfb4031⟩, ⟨0xb398486973503bc7⟩,
  ⟨0xbf0c6b463a3ced69⟩, ⟨0x1f51dad88c98fb65⟩, ⟨0x05b339124a4e88f3⟩, ⟨0x42ecedebb5f2ae41⟩,
  ⟨0x4acae9d1a60e1a70⟩, ⟨0xa125d8e2afb19a15⟩, ⟨0x0d5c41f1e166752e⟩, ⟨0x0b297761883bf096⟩
]

theorem b32Basis_in_B32 : ∀ b ∈ b32Basis, FK.frob 32 b = b := by
  have h : b32Basis.all (fun b => FK.frobN 32 b.val.toNat == b.val.toNat) = true := by decide +kernel
  intro b hb
  rw [FK.eq_iff_toNat, FK.frob_toNat]
  exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)

/-- Point in `B32` from `h` low bits of `p` (`Subfield32.point p` for `p < 2^h`). -/
def pointB32FK (h p : ℕ) : FK :=
  ((List.range h).map fun z => if p.testBit z then b32Basis.getD z 0 else 0).sum

noncomputable def pointB32 (h p : ℕ) : K :=
  ∑ z ∈ range h, if p.testBit z then FK.toBF64 (b32Basis.getD z 0) else 0

/-- Domain normalizers `W_k(β_k)` for `k < 9` (`b32Basis[0..8]`) and their inverses (literal tables). -/
def domRootsFK : List FK := [
  ⟨0x0000000000000001⟩, ⟨0x5d57376e5f9a7d08⟩, ⟨0x5de204c693f45760⟩, ⟨0xee05d455856c58a6⟩,
  ⟨0x42ce19e1636efc4a⟩, ⟨0x11b3831d0c9aed88⟩, ⟨0xaf271db45482960b⟩, ⟨0x55fcb900a94fe5a9⟩,
  ⟨0xae0c95525252101b⟩
]

def domRootsInvFK : List FK := [
  ⟨0x0000000000000001⟩, ⟨0x07580a2c50a25052⟩, ⟨0x5eac2bf32a6ea8e0⟩, ⟨0xa9d44ed1d10b7866⟩,
  ⟨0xf7aefc57c539606c⟩, ⟨0xad765a18545d7390⟩, ⟨0xf437d2cbb76142e1⟩, ⟨0xaf48f66b9bfcc71a⟩,
  ⟨0xb3180035ec2fd383⟩
]

/-- `X'_{c'}(Y)` normalizers (`5` levels for `m = 9`, `4 + 4 + 5` split: `Ŵ_4(β_{4+j})`, `j < 5`). -/
def xPrimeRootsFK : List FK := [
  ⟨0x0000000000000001⟩, ⟨0x4d8a640797ab2bed⟩, ⟨0x1f4c63f904b3fca9⟩, ⟨0x02085cd1ad8cec38⟩,
  ⟨0xe844aa530829c148⟩
]

def xPrimeRootsInvFK : List FK := [
  ⟨0x0000000000000001⟩, ⟨0xf472b4eef20655bc⟩, ⟨0xb1d63b6154fcf601⟩, ⟨0xead486690b123eff⟩,
  ⟨0x078986b6ffec49f2⟩
]

theorem domRoots_inv_ok : ∀ p ∈ domRootsFK.zip domRootsInvFK, p.1 * p.2 = 1 := by
  have h : (domRootsFK.zip domRootsInvFK).all (fun p => FK.mulN p.1.val.toNat p.2.val.toNat == 1) = true := by
    decide +kernel
  intro p hp
  rw [FK.eq_iff_toNat, FK.mul_toNat]
  exact beq_iff_eq.mp (List.all_eq_true.mp h p hp)

theorem xPrimeRoots_inv_ok : ∀ p ∈ xPrimeRootsFK.zip xPrimeRootsInvFK, p.1 * p.2 = 1 := by
  have h : (xPrimeRootsFK.zip xPrimeRootsInvFK).all (fun p => FK.mulN p.1.val.toNat p.2.val.toNat == 1) = true := by
    decide +kernel
  intro p hp
  rw [FK.eq_iff_toNat, FK.mul_toNat]
  exact beq_iff_eq.mp (List.all_eq_true.mp h p hp)

/-- Subspace evaluation `Q̂_k(x)` in `FK` using precomputed inverse normalizers. -/
def whatKFKGo : List FK → List FK → FK → ℕ → List FK
  | _, _, _, 0 => []
  | r :: rs, ri :: ris, w, n + 1 => (w * ri) :: whatKFKGo rs ris (FK.sq w + r * w) n
  | _, _, _, _ + 1 => []

/-- Pure `K` reference `whatK` (`Q̂_k(x)` for `k < n`). -/
noncomputable def whatK : List K → K → ℕ → List K
  | _, _, 0 => []
  | [], _, _ + 1 => []
  | r :: rs, w, n + 1 => (w * r⁻¹) :: whatK rs (w * w + r * w) n

/-- Pure `K` reference `novelK` (`X_c` binary expansion). -/
noncomputable def novelKGo : List K → List K → List K
  | b, [] => b
  | b, v :: vs => novelKGo (b ++ b.map (· * v)) vs

noncomputable def novelK (what : List K) : List K := novelKGo [1] what

/-- Pure `E2` reference `whatE` and `novelE`. -/
noncomputable def whatE : List K → E2 → ℕ → List E2
  | _, _, 0 => []
  | [], _, _ + 1 => []
  | r :: rs, w, n + 1 =>
    (w * algebraMap K E2 r⁻¹) :: whatE rs (w * w + algebraMap K E2 r * w) n

noncomputable def novelEGo : List E2 → List E2 → List E2
  | b, [] => b
  | b, v :: vs => novelEGo (b ++ b.map (· * v)) vs

noncomputable def novelE (what : List E2) : List E2 := novelEGo [1] what

/-- `X'_{c'}(ζ)` for `c' < 32` (`5` levels over `xPrimeRootsFK`). -/
noncomputable def xPrimeE (zeta : E2) : List E2 :=
  novelE (whatE (xPrimeRootsFK.map FK.toBF64) zeta 5)

/-- Twiddle factor `Ŵ_{4-layer}(pointB32(block * 2^(5 - layer)))` for 5-layer additive NTT. -/
def ntt5TwFK (layer block : ℕ) : FK :=
  let i := 4 - layer
  let pt := pointB32FK 5 (block * 2 ^ (5 - layer))
  (whatKFKGo domRootsFK domRootsInvFK pt (i + 1)).getD i 0

/-- Recursive 5-layer forward additive NTT on a `2^depth`-element `E2` list. -/
noncomputable def nttFwdE : ℕ → ℕ → ℕ → List E2 → List E2
  | 0, _, _, l => l
  | d + 1, layer, blk, l =>
    let half := 2 ^ d
    let lo := l.take half
    let hi := l.drop half
    let t := algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk))
    let lo' := List.zipWith (fun a b => a + t * b) lo hi
    let hi' := List.zipWith (fun u b => u + b) lo' hi
    nttFwdE d (layer + 1) (2 * blk) lo' ++ nttFwdE d (layer + 1) (2 * blk + 1) hi'

/-- Recursive 5-layer inverse additive NTT on a `2^depth`-element `E2` list. -/
noncomputable def nttInvE : ℕ → ℕ → ℕ → List E2 → List E2
  | 0, _, _, l => l
  | d + 1, layer, blk, l =>
    let half := 2 ^ d
    let lo1 := nttInvE d (layer + 1) (2 * blk) (l.take half)
    let hi1 := nttInvE d (layer + 1) (2 * blk + 1) (l.drop half)
    let t := algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk))
    let hi' := List.zipWith (fun a b => a + b) lo1 hi1
    let lo' := List.zipWith (fun a b => a + t * b) lo1 hi'
    lo' ++ hi'

/-- `W = γ₀ · V mod (Ŵ_4 + ζ)` via 5-layer additive NTT on `V_5`. -/
noncomputable def wModNE (gamma0 v : List E2) (zeta : E2) : List E2 :=
  let g32 := nttFwdE 4 1 0 gamma0 ++ nttFwdE 4 1 1 gamma0
  let v32 := nttFwdE 4 1 0 v ++ nttFwdE 4 1 1 v
  let prod := List.zipWith (· * ·) g32 v32
  let dd := nttInvE 5 0 0 prod
  List.zipWith (fun lo hi => lo + zeta * hi) (dd.take 16) (dd.drop 16)

/-- Reference `G_E(x)` at one domain point `x` (`w4 = Ŵ_4(x)`), using Horner in `α_t`. -/
noncomputable def gEAtEN (nsmp : ℕ) (lanes : List E2) (x w4 : K) (s_v s_alpha s_xi gamma_t eq4 : List E2)
    (g0x wx zeta : E2) : E2 :=
  let smpSum := ((List.range nsmp).map fun t =>
    let st := s_v.getD t 0 + polyEvalF lanes (s_alpha.getD t 0)
    gamma_t.getD t 0 * st * (algebraMap K E2 x + s_xi.getD t 0)⁻¹).sum
  let lr := (List.zipWith (· * ·) lanes eq4).sum
  smpSum + (g0x * lr + wx) * (algebraMap K E2 w4 + zeta)⁻¹

noncomputable def gEAtE (lanes : List E2) (x w4 : K) (s_v s_alpha s_xi gamma_t eq4 : List E2)
    (g0x wx zeta : E2) : E2 :=
  gEAtEN 80 lanes x w4 s_v s_alpha s_xi gamma_t eq4 g0x wx zeta

/-! ## 3. Pure-forward `K`-level `BM` primitives -/

/-- Both halves of a `C2` pair are `.K` cells. -/
def isKC2 (a : C2) : Prop := a.re.ty = .K ∧ a.im.ty = .K

theorem isK_ld2 (a : ℕ) : isKC2 (ld2 a) := ⟨rfl, rfl⟩

private theorem ev2_z {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by
  show FE2.toE2 (z.val M) = 0; rw [hz, FE2.toE2_zero]

private theorem ofK_mul_c0 (k : FK) (y : FE) : (FE.ofK k * y).c₀ = k * y.c₀ := by
  change (FE.mul (FE.ofK k) y).c₀ = k * y.c₀
  simp [FE.mul, FE.ofK]

private theorem fe_add_c0 (x y : FE) : (x + y).c₀ = x.c₀ + y.c₀ := rfl

private theorem cell_val_of_isK {a : Cell} (ha : a.ty = .K) : a.val M = FE.ofK (a.val M).c₀ := by
  cases a with
  | mk ty n =>
    cases ha
    rfl

private theorem ty_lin (τ : Ty) (k k' : FK) (a b : Cell) : Hs c M (lin τ k k' a b) fun r => r.ty = τ :=
  fun _ _ => rfl

private theorem ty_mulAdd (τ : Ty) (a b d : Cell) : Hs c M (mulAdd τ a b d) fun r => r.ty = τ :=
  fun _ _ => rfl

theorem isK_gE2 (f : E2Fn) (xs : List C2) : Hs c M (gE2 f xs) fun r => isKC2 r :=
  fun _ _ => ⟨rfl, rfl⟩

theorem isK_g2Mul (a b d : C2) : Hs c M (g2Mul a b d) fun r => isKC2 r := isK_gE2 .mul [a, b, d]
theorem isK_g2Lin (k : FK) (k' : FE2) (a b : C2) : Hs c M (g2Lin k k' a b) fun r => isKC2 r :=
  isK_gE2 (.lin k k'.re k'.im) [a, b]
theorem isK_g2Add (a b : C2) : Hs c M (g2Add a b) fun r => isKC2 r := isK_g2Lin 1 0 a b
theorem isK_g2Zero (a : C2) : Hs c M (g2Zero a) fun r => isKC2 r := isK_g2Lin 1 0 a a
theorem isK_g2One (a : C2) : Hs c M (g2One a) fun r => isKC2 r := fun _ _ => ⟨rfl, rfl⟩

private theorem hs_and {α : Type} {m : BM α} {P Q : α → Prop}
    (h1 : Hs c M m P) (h2 : Hs c M m Q) : Hs c M m fun r => P r ∧ Q r :=
  fun p hp => ⟨h1 p hp, h2 p hp⟩

def kZero (x : Cell) : BM Cell := lin .K 1 0 x x
def kAdd (a b : Cell) : BM Cell := lin .K 1 0 a b
def kScale (k : FK) (a : Cell) : BM Cell := lin .K (k + 1) 0 a a
def kLin (k k' : FK) (a b : Cell) : BM Cell := lin .K k k' a b
def kMul (z a b : Cell) : BM Cell := mulAdd .K a b z
def kMulAdd (a b d : Cell) : BM Cell := mulAdd .K a b d

theorem hs_kLin (k k' : FK) (a b : Cell) :
    Hs c M (kLin k k' a b) fun r =>
      r.ty = .K ∧ kv M r = kv M a + FK.toBF64 k * kv M b + FK.toBF64 k' :=
  hs_mono (hs_and (ty_lin .K k k' a b) (hs_lin .K k k' a b)) fun r ⟨hty, hr⟩ => by
    refine ⟨hty, ?_⟩
    have h0 : (r.val M).c₀ = (a.val M).c₀ + k * (b.val M).c₀ + k' := by
      have hc := congrArg FE.c₀ hr
      rw [fe_add_c0, fe_add_c0, ofK_mul_c0] at hc
      exact hc
    simp only [kv, h0, FK.toBF64_add, FK.toBF64_mul]

theorem hs_kZero (x : Cell) : Hs c M (kZero x) fun r => r.ty = .K ∧ kv M r = 0 :=
  hs_mono (hs_kLin 1 0 x x) fun r ⟨hty, hr⟩ =>
    ⟨hty, by rw [hr, FK.toBF64_one, FK.toBF64_zero, one_mul, add_zero, K_add_self]⟩

theorem hs_kAdd (a b : Cell) : Hs c M (kAdd a b) fun r => r.ty = .K ∧ kv M r = kv M a + kv M b :=
  hs_mono (hs_kLin 1 0 a b) fun r ⟨hty, hr⟩ =>
    ⟨hty, by rw [hr, FK.toBF64_one, FK.toBF64_zero, one_mul, add_zero]⟩

theorem hs_kScale (k : FK) (a : Cell) :
    Hs c M (kScale k a) fun r => r.ty = .K ∧ kv M r = FK.toBF64 k * kv M a :=
  hs_mono (hs_kLin (k + 1) 0 a a) fun r ⟨hty, hr⟩ => ⟨hty, by
    rw [hr, FK.toBF64_add, FK.toBF64_one, FK.toBF64_zero, add_zero]
    linear_combination (kv M a) * K_two⟩

theorem hs_kMulAdd {a : Cell} (ha : a.ty = .K) (b d : Cell) :
    Hs c M (kMulAdd a b d) fun r => r.ty = .K ∧ kv M r = kv M a * kv M b + kv M d :=
  hs_mono (hs_and (ty_mulAdd .K a b d) (hs_mulAdd .K a b d)) fun r ⟨hty, hr⟩ => by
    refine ⟨hty, ?_⟩
    have h0 : (r.val M).c₀ = (a.val M).c₀ * (b.val M).c₀ + (d.val M).c₀ := by
      have hc := congrArg FE.c₀ hr
      rw [fe_add_c0, cell_val_of_isK ha, ofK_mul_c0] at hc
      exact hc
    simp only [kv, h0, FK.toBF64_add, FK.toBF64_mul]

theorem hs_kMul {z a : Cell} (hz : kv M z = 0) (ha : a.ty = .K) (b : Cell) :
    Hs c M (kMul z a b) fun r => r.ty = .K ∧ kv M r = kv M a * kv M b :=
  hs_mono (hs_kMulAdd ha b z) fun r ⟨hty, hr⟩ => ⟨hty, by rw [hr, hz, add_zero]⟩

/-- Repeated squaring `x^(2^n)` in `K` (`n` K-rows). -/
def kSqN (z : Cell) : ℕ → Cell → BM Cell
  | 0, x => pure x
  | n + 1, x => kMul z x x >>= fun x2 => kSqN z n x2

theorem hs_kSqN {z : Cell} (hz : kv M z = 0) : ∀ (n : ℕ) (x : Cell), x.ty = .K →
    Hs c M (kSqN z n x) fun r => r.ty = .K ∧ kv M r = (kv M x) ^ 2 ^ n
  | 0, x, hx => hs_pure ⟨hx, by simp⟩
  | n + 1, x, hx =>
    hs_bind (hs_kMul hz hx x) fun x2 ⟨hx2ty, hx2⟩ =>
    hs_mono (hs_kSqN hz n x2 hx2ty) fun r ⟨hrty, hr⟩ =>
      ⟨hrty, by rw [hr, hx2, ← sq, ← pow_mul, pow_succ']⟩

/-- Product of `K` cells `acc * Π xs`. -/
def kProd (z : Cell) : Cell → List Cell → BM Cell
  | acc, [] => pure acc
  | acc, x :: xs => kMul z acc x >>= fun acc' => kProd z acc' xs

theorem hs_kProd {z : Cell} (hz : kv M z = 0) : ∀ (acc : Cell) (xs : List Cell), acc.ty = .K →
    Hs c M (kProd z acc xs) fun r => r.ty = .K ∧ kv M r = kv M acc * (xs.map (kv M)).prod
  | acc, [], hacc => hs_pure ⟨hacc, by simp⟩
  | acc, x :: xs, hacc =>
    hs_bind (hs_kMul hz hacc x) fun acc' ⟨hacc'ty, hacc'⟩ =>
    hs_mono (hs_kProd hz acc' xs hacc'ty) fun r ⟨hrty, hr⟩ =>
      ⟨hrty, by rw [hr, hacc', List.map_cons, List.prod_cons, mul_assoc]⟩

/-! ## 4. Non-zero check (`P_im^(2^64 - 1) = 1`), `kInvG`, `e2InvG`, and `montBatchInvG` -/

/-- Pure-forward `a ≠ 0` assertion in `K`: computes `a^(2^64 - 1)` in `69` K-rows (`63` sq + `6` mul)
and asserts `a^(2^64 - 1) + 1 = 0` (`71` K-rows total). -/
def kNonZeroG (z a gate : Cell) : BM Unit :=
  kSqN z 1 a >>= fun a2 => kMul z a2 a >>= fun u2 =>
  kSqN z 2 u2 >>= fun t4 => kMul z t4 u2 >>= fun u4 =>
  kSqN z 4 u4 >>= fun t8 => kMul z t8 u4 >>= fun u8 =>
  kSqN z 8 u8 >>= fun t16 => kMul z t16 u8 >>= fun u16 =>
  kSqN z 16 u16 >>= fun t32 => kMul z t32 u16 >>= fun u32 =>
  kSqN z 32 u32 >>= fun t64 => kMul z t64 u32 >>= fun u64 =>
  kLin 0 1 u64 u64 >>= fun d => assert0 d gate

theorem hsA_kNonZeroG {z a gate : Cell} (hz : kv M z = 0) (ha : a.ty = .K) (hg : gate.val M = 1) :
    HsA c M (kNonZeroG z a gate) fun _ => kv M a ≠ 0 := by
  unfold kNonZeroG
  refine hsA_bind (hsA_of_hs (hs_kSqN hz 1 a ha)) fun a2 ⟨ha2ty, ha2⟩ =>
    hsA_bind (hsA_of_hs (hs_kMul hz ha2ty a)) fun u2 ⟨hu2ty, hu2⟩ =>
    hsA_bind (hsA_of_hs (hs_kSqN hz 2 u2 hu2ty)) fun t4 ⟨ht4ty, ht4⟩ =>
    hsA_bind (hsA_of_hs (hs_kMul hz ht4ty u2)) fun u4 ⟨hu4ty, hu4⟩ =>
    hsA_bind (hsA_of_hs (hs_kSqN hz 4 u4 hu4ty)) fun t8 ⟨ht8ty, ht8⟩ =>
    hsA_bind (hsA_of_hs (hs_kMul hz ht8ty u4)) fun u8 ⟨hu8ty, hu8⟩ =>
    hsA_bind (hsA_of_hs (hs_kSqN hz 8 u8 hu8ty)) fun t16 ⟨ht16ty, ht16⟩ =>
    hsA_bind (hsA_of_hs (hs_kMul hz ht16ty u8)) fun u16 ⟨hu16ty, hu16⟩ =>
    hsA_bind (hsA_of_hs (hs_kSqN hz 16 u16 hu16ty)) fun t32 ⟨ht32ty, ht32⟩ =>
    hsA_bind (hsA_of_hs (hs_kMul hz ht32ty u16)) fun u32 ⟨hu32ty, hu32⟩ =>
    hsA_bind (hsA_of_hs (hs_kSqN hz 32 u32 hu32ty)) fun t64 ⟨ht64ty, ht64⟩ =>
    hsA_bind (hsA_of_hs (hs_kMul hz ht64ty u32)) fun u64 ⟨_, hu64⟩ =>
    hsA_bind (hsA_of_hs (hs_kLin 0 1 u64 u64)) fun d ⟨_, hd⟩ =>
    hsA_mono (hsA_assert0 hg) fun _ hd0 => ?_
  intro h0
  have hd_kv : kv M d = 0 := by rw [kv, hd0]; rfl
  have hzpow : ∀ {n : ℕ} {x : K}, x = 0 → x ^ 2 ^ n = 0 := fun hx => by
    rw [hx]; exact zero_pow (Nat.ne_of_gt (Nat.two_pow_pos _))
  have ha20 : kv M a2 = 0 := by rw [ha2]; exact hzpow h0
  have hu20 : kv M u2 = 0 := by rw [hu2, ha20, zero_mul]
  have ht40 : kv M t4 = 0 := by rw [ht4]; exact hzpow hu20
  have hu40 : kv M u4 = 0 := by rw [hu4, ht40, zero_mul]
  have ht80 : kv M t8 = 0 := by rw [ht8]; exact hzpow hu40
  have hu80 : kv M u8 = 0 := by rw [hu8, ht80, zero_mul]
  have ht160 : kv M t16 = 0 := by rw [ht16]; exact hzpow hu80
  have hu160 : kv M u16 = 0 := by rw [hu16, ht160, zero_mul]
  have ht320 : kv M t32 = 0 := by rw [ht32]; exact hzpow hu160
  have hu320 : kv M u32 = 0 := by rw [hu32, ht320, zero_mul]
  have ht640 : kv M t64 = 0 := by rw [ht64]; exact hzpow hu320
  have h1 : kv M u64 = 0 := by rw [hu64, ht640, zero_mul]
  rw [hd_kv, h1, FK.toBF64_zero, FK.toBF64_one, zero_mul, zero_add, zero_add] at hd
  exact zero_ne_one hd

/-- Batch assertion that every `x ∈ xs` satisfies `x ∉ K` (`x.im ≠ 0`): multiplies all `im` parts
into one product and checks `P_im ≠ 0` (`|xs| - 1 + 71` K-rows; for 81 elements = `151` K-rows!). -/
def allImNonZeroG (z : Cell) : List C2 → Cell → BM Unit
  | [], _ => pure ()
  | x :: xs, gate => kProd z x.im (xs.map (·.im)) >>= fun p => kNonZeroG z p gate

theorem hsA_allImNonZeroG {z : Cell} (hz : kv M z = 0) {gate : Cell} (hg : gate.val M = 1) :
    ∀ xs : List C2, (∀ x ∈ xs, x.im.ty = .K) →
      HsA c M (allImNonZeroG z xs gate) fun _ => ∀ x ∈ xs, (ev2 M x).im ≠ 0
  | [], _ => hsA_pure fun _ h => absurd h List.not_mem_nil
  | x :: xs, hty =>
    hsA_bind (hsA_of_hs (hs_kProd hz x.im (xs.map (·.im)) (hty x (by simp)))) fun p ⟨hpty, hp⟩ =>
    hsA_mono (hsA_kNonZeroG hz hpty hg) fun _ hp0 y hy => by
      rw [hp] at hp0
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact left_ne_zero_of_mul hp0
      · have hprod : ((xs.map (·.im)).map (kv M)).prod ≠ 0 := right_ne_zero_of_mul hp0
        intro hzero
        apply hprod
        exact List.prod_eq_zero (List.mem_map.mpr ⟨y.im, List.mem_map.mpr ⟨y, hy', rfl⟩, hzero⟩)

/-- Pure-forward `K` inversion `a⁻¹ = a^(2^64 - 2)` via Itoh-Tsujii chain (`73` K-rows). -/
def kInvG (z a : Cell) : BM Cell :=
  kSqN z 1 a >>= fun a2 => kMul z a2 a >>= fun u2 =>
  kSqN z 1 u2 >>= fun t3 => kMul z t3 a >>= fun u3 =>
  kSqN z 3 u3 >>= fun t6 => kMul z t6 u3 >>= fun u6 =>
  kSqN z 1 u6 >>= fun t7 => kMul z t7 a >>= fun u7 =>
  kSqN z 7 u7 >>= fun t14 => kMul z t14 u7 >>= fun u14 =>
  kSqN z 1 u14 >>= fun t15 => kMul z t15 a >>= fun u15 =>
  kSqN z 15 u15 >>= fun t30 => kMul z t30 u15 >>= fun u30 =>
  kSqN z 1 u30 >>= fun t31 => kMul z t31 a >>= fun u31 =>
  kSqN z 31 u31 >>= fun t62 => kMul z t62 u31 >>= fun u62 =>
  kSqN z 1 u62 >>= fun t63 => kMul z t63 a >>= fun u63 =>
  kSqN z 1 u63

theorem hs_kInvG {z : Cell} (hz : kv M z = 0) {a : Cell} (ha : a.ty = .K) :
    Hs c M (kInvG z a) fun r => r.ty = .K ∧ kv M r = (kv M a)⁻¹ := by
  unfold kInvG
  refine hs_bind (hs_kSqN hz 1 a ha) fun a2 ⟨ha2ty, ha2⟩ =>
    hs_bind (hs_kMul hz ha2ty a) fun u2 ⟨hu2ty, hu2⟩ =>
    hs_bind (hs_kSqN hz 1 u2 hu2ty) fun t3 ⟨ht3ty, ht3⟩ =>
    hs_bind (hs_kMul hz ht3ty a) fun u3 ⟨hu3ty, hu3⟩ =>
    hs_bind (hs_kSqN hz 3 u3 hu3ty) fun t6 ⟨ht6ty, ht6⟩ =>
    hs_bind (hs_kMul hz ht6ty u3) fun u6 ⟨hu6ty, hu6⟩ =>
    hs_bind (hs_kSqN hz 1 u6 hu6ty) fun t7 ⟨ht7ty, ht7⟩ =>
    hs_bind (hs_kMul hz ht7ty a) fun u7 ⟨hu7ty, hu7⟩ =>
    hs_bind (hs_kSqN hz 7 u7 hu7ty) fun t14 ⟨ht14ty, ht14⟩ =>
    hs_bind (hs_kMul hz ht14ty u7) fun u14 ⟨hu14ty, hu14⟩ =>
    hs_bind (hs_kSqN hz 1 u14 hu14ty) fun t15 ⟨ht15ty, ht15⟩ =>
    hs_bind (hs_kMul hz ht15ty a) fun u15 ⟨hu15ty, hu15⟩ =>
    hs_bind (hs_kSqN hz 15 u15 hu15ty) fun t30 ⟨ht30ty, ht30⟩ =>
    hs_bind (hs_kMul hz ht30ty u15) fun u30 ⟨hu30ty, hu30⟩ =>
    hs_bind (hs_kSqN hz 1 u30 hu30ty) fun t31 ⟨ht31ty, ht31⟩ =>
    hs_bind (hs_kMul hz ht31ty a) fun u31 ⟨hu31ty, hu31⟩ =>
    hs_bind (hs_kSqN hz 31 u31 hu31ty) fun t62 ⟨ht62ty, ht62⟩ =>
    hs_bind (hs_kMul hz ht62ty u31) fun u62 ⟨hu62ty, hu62⟩ =>
    hs_bind (hs_kSqN hz 1 u62 hu62ty) fun t63 ⟨ht63ty, ht63⟩ =>
    hs_bind (hs_kMul hz ht63ty a) fun u63 ⟨hu63ty, hu63⟩ =>
    hs_mono (hs_kSqN hz 1 u63 hu63ty) fun r ⟨hrty, hr⟩ => ⟨hrty, ?_⟩
  set v := kv M a
  have step : ∀ (k m : ℕ) (x : K), (x ^ m) ^ 2 ^ k * x ^ m = x ^ (m * (2 ^ k + 1)) := fun k m x => by
    rw [← pow_mul, ← pow_add, mul_add, mul_one]
  have step1 : ∀ (m : ℕ) (x : K), (x ^ m) ^ 2 ^ 1 * x = x ^ (2 * m + 1) := fun m x => by
    rw [pow_one, ← pow_mul, ← pow_succ]; congr 1; ring
  have h2 : kv M u2 = v ^ 3 := by rw [hu2, ha2]; ring
  have h3 : kv M u3 = v ^ 7 := by
    calc kv M u3 = (v ^ 3) ^ 2 ^ 1 * v := by rw [hu3, ht3, h2]
      _ = v ^ (2 * 3 + 1) := step1 3 v
      _ = v ^ 7 := congrArg (v ^ ·) (by decide)
  have h6 : kv M u6 = v ^ 63 := by
    calc kv M u6 = (v ^ 7) ^ 2 ^ 3 * v ^ 7 := by rw [hu6, ht6, h3]
      _ = v ^ (7 * (2 ^ 3 + 1)) := step 3 7 v
      _ = v ^ 63 := congrArg (v ^ ·) (by decide)
  have h7 : kv M u7 = v ^ 127 := by
    calc kv M u7 = (v ^ 63) ^ 2 ^ 1 * v := by rw [hu7, ht7, h6]
      _ = v ^ (2 * 63 + 1) := step1 63 v
      _ = v ^ 127 := congrArg (v ^ ·) (by decide)
  have h14 : kv M u14 = v ^ 16383 := by
    calc kv M u14 = (v ^ 127) ^ 2 ^ 7 * v ^ 127 := by rw [hu14, ht14, h7]
      _ = v ^ (127 * (2 ^ 7 + 1)) := step 7 127 v
      _ = v ^ 16383 := congrArg (v ^ ·) (by decide)
  have h15 : kv M u15 = v ^ 32767 := by
    calc kv M u15 = (v ^ 16383) ^ 2 ^ 1 * v := by rw [hu15, ht15, h14]
      _ = v ^ (2 * 16383 + 1) := step1 16383 v
      _ = v ^ 32767 := congrArg (v ^ ·) (by decide)
  have h30 : kv M u30 = v ^ 1073741823 := by
    calc kv M u30 = (v ^ 32767) ^ 2 ^ 15 * v ^ 32767 := by rw [hu30, ht30, h15]
      _ = v ^ (32767 * (2 ^ 15 + 1)) := step 15 32767 v
      _ = v ^ 1073741823 := congrArg (v ^ ·) (by decide)
  have h31 : kv M u31 = v ^ 2147483647 := by
    calc kv M u31 = (v ^ 1073741823) ^ 2 ^ 1 * v := by rw [hu31, ht31, h30]
      _ = v ^ (2 * 1073741823 + 1) := step1 1073741823 v
      _ = v ^ 2147483647 := congrArg (v ^ ·) (by decide)
  have h62 : kv M u62 = v ^ 4611686018427387903 := by
    calc kv M u62 = (v ^ 2147483647) ^ 2 ^ 31 * v ^ 2147483647 := by rw [hu62, ht62, h31]
      _ = v ^ (2147483647 * (2 ^ 31 + 1)) := step 31 2147483647 v
      _ = v ^ 4611686018427387903 := congrArg (v ^ ·) (by decide)
  have h63 : kv M u63 = v ^ 9223372036854775807 := by
    calc kv M u63 = (v ^ 4611686018427387903) ^ 2 ^ 1 * v := by rw [hu63, ht63, h62]
      _ = v ^ (2 * 4611686018427387903 + 1) := step1 4611686018427387903 v
      _ = v ^ 9223372036854775807 := congrArg (v ^ ·) (by decide)
  have hfin : kv M r = v ^ (2 ^ 64 - 2) := by
    calc kv M r = (v ^ 9223372036854775807) ^ 2 ^ 1 := by rw [hr, h63]
      _ = v ^ (9223372036854775807 * 2 ^ 1) := by rw [← pow_mul]
      _ = v ^ (2 ^ 64 - 2) := congrArg (v ^ ·) (by decide)
  rw [hfin]
  by_cases hv : v = 0
  · rw [hv, inv_zero, zero_pow (by decide)]
  · apply mul_left_cancel₀ hv
    rw [mul_inv_cancel₀ hv, ← pow_succ', show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 by decide]
    have hc := FiniteField.pow_card_sub_one_eq_one v hv
    rwa [card_K6] at hc

/-- Pure-forward `E2` inversion via norm-conjugate (`z⁻¹ = z^(2^64) / N(z)`, `78` K-rows!):
for `z = a + b·y`, conjugate is `(a + x·b) + b·y`, norm is `a·(a + x·b) + b² ∈ K`. -/
def e2InvG (z : Cell) (a : C2) : BM C2 :=
  kLin FK.x 0 a.re a.im >>= fun c0 =>
  kMul z c0 a.re >>= fun n1 =>
  kMulAdd a.im a.im n1 >>= fun nm =>
  kInvG z nm >>= fun ni =>
  kMul z ni c0 >>= fun r0 =>
  kMul z ni a.im >>= fun r1 =>
  pure ⟨r0, r1⟩

theorem hs_e2InvG {z : Cell} (hz : kv M z = 0) {a : C2} (ha_im : a.im.ty = .K) :
    Hs c M (e2InvG z a) fun r => isKC2 r ∧ ev2 M r = (ev2 M a)⁻¹ := by
  unfold e2InvG
  refine hs_bind (hs_kLin FK.x 0 a.re a.im) fun c0 ⟨hc0ty, hc0⟩ =>
    hs_bind (hs_kMul hz hc0ty a.re) fun n1 ⟨_, hn1⟩ =>
    hs_bind (hs_kMulAdd ha_im a.im n1) fun nm ⟨hnmty, hnm⟩ =>
    hs_bind (hs_kInvG hz hnmty) fun ni ⟨hnity, hni⟩ =>
    hs_bind (hs_kMul hz hnity c0) fun r0 ⟨hr0ty, hr0⟩ =>
    hs_bind (hs_kMul hz hnity a.im) fun r1 ⟨hr1ty, hr1⟩ => hs_pure ⟨⟨hr0ty, hr1ty⟩, ?_⟩
  set u := kv M a.re
  set v := kv M a.im
  have hc0' : kv M c0 = u + g * v := by
    rw [hc0, FK.toBF64_zero, add_zero]; rfl
  have hnm' : kv M nm = u * u + g * u * v + v * v := by
    rw [hnm, hn1, hc0']; ring
  have ha_re : (ev2 M a).re = u := rfl
  have ha_im : (ev2 M a).im = v := rfl
  have hN : kv M nm = QuadraticAlgebra.norm (ev2 M a) := by
    rw [QuadraticAlgebra.norm_def, ha_re, ha_im, hnm']
    linear_combination (v * v) * K_two
  by_cases ha : ev2 M a = 0
  · have hu : u = 0 := by rw [← ha_re, ha]; rfl
    have hv : v = 0 := by rw [← ha_im, ha]; rfl
    have hnm0 : kv M nm = 0 := by rw [hnm', hu, hv]; simp
    have hni0 : kv M ni = 0 := by rw [hni, hnm0, inv_zero]
    rw [ha, inv_zero]
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [ev2_mk, hr0, hni0, zero_mul]; rfl
    · rw [ev2_mk, hr1, hni0, zero_mul]; rfl
  · have hnm0 : kv M nm ≠ 0 := by
      rw [hN]
      exact fun h => ha (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h)
    have hc := mul_inv_cancel₀ hnm0
    refine eq_inv_of_mul_eq_one_right ?_
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [Quad.re_mul, ha_re, ha_im, ev2_mk, QuadraticAlgebra.re_one]
      dsimp only
      rw [hr0, hr1, hc0', hni]
      linear_combination hc + (kv M nm)⁻¹ * hnm'.symm
    · rw [Quad.im_mul, ha_re, ha_im, ev2_mk, QuadraticAlgebra.im_one]
      dsimp only
      rw [hr0, hr1, hc0']
      linear_combination (kv M ni * (u * v + g * v * v)) * K_two

/-- Montgomery batch inversion helper: given prefix products `ps` (in reverse order), `ds` (in reverse),
and current inverse `curInv = (∏ remaining)⁻¹`, unwinds all inverses (`2` `g2Mul`s per element). -/
def montUnwindG (z : C2) : List C2 → List C2 → C2 → BM (List C2)
  | [], _, curInv => pure [curInv]
  | p :: ps, d :: ds, curInv =>
    g2Mul curInv p z >>= fun invD =>
    g2Mul curInv d z >>= fun nextInv =>
    montUnwindG z ps ds nextInv >>= fun rest => pure (invD :: rest)
  | _ :: _, [], _ => pure []

/-- Prefix products `[d_0, d_0*d_1, ...]` in reverse order, along with the total product. -/
def montPrefixG (z : C2) : C2 → List C2 → List C2 → BM (C2 × List C2)
  | acc, [], ps => pure (acc, ps)
  | acc, d :: ds, ps => g2Mul acc d z >>= fun acc' => montPrefixG z acc' ds (acc :: ps)

/-- **Pure-forward Montgomery batch inversion + nonzero assertion** for a list `ds` of `E2` cells:
computes prefix products, inverts the single total product via `e2InvG` (`78` K-rows), asserts
`P * P⁻¹ + 1 = 0` (proving every `d ∈ ds` is nonzero!), and unwinds all `d⁻¹` in `3*(|ds|-1)` `g2Mul`s. -/
def montBatchInvG (z one : C2) : List C2 → Cell → BM (List C2)
  | [], _ => pure []
  | d0 :: ds, gate =>
    montPrefixG z d0 ds [] >>= fun pr =>
    e2InvG z.re pr.1 >>= fun invP =>
    g2Mul pr.1 invP one >>= fun chk =>
    g2Assert chk gate >>= fun _ =>
    montUnwindG z pr.2 ds.reverse invP >>= fun revInvs =>
    pure revInvs.reverse

private theorem hs_montPrefix_spec {z : C2} (hz : z.val M = 0) :
    ∀ (ds : List C2) (acc : C2) (ps : List C2), isKC2 acc →
      Hs c M (montPrefixG z acc ds ps) fun pr =>
        isKC2 pr.1 ∧
        ev2 M pr.1 = ev2 M acc * (ds.map (ev2 M)).prod ∧
        (∃ pfx : List C2, pr.2 = pfx ++ ps ∧ pfx.length = ds.length ∧
          (∀ k < ds.length,
            ev2 M (pfx.getD (ds.length - 1 - k) z) = ev2 M acc * ((ds.take k).map (ev2 M)).prod)) := by
  intro ds
  induction ds with
  | nil =>
    intro acc ps hacc
    exact hs_pure ⟨hacc, by simp, [], rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons d ds ih =>
    intro acc ps _
    refine hs_bind (hs_and (isK_g2Mul acc d z) (hs2_mul acc d z)) fun acc' ⟨hacc'k, hacc'⟩ =>
      hs_mono (ih acc' (acc :: ps) hacc'k) fun pr ⟨hpr1k, hpr1, pfx, hpfx, hlen, hget⟩ => ?_
    have hacc'' : ev2 M acc' = ev2 M acc * ev2 M d := by rw [hacc', ev2_z hz, add_zero]
    refine ⟨hpr1k, by rw [hpr1, hacc'', List.map_cons, List.prod_cons, mul_assoc],
      pfx ++ [acc], by rw [hpfx, List.append_assoc]; rfl, by simp [hlen], fun k hk => ?_⟩
    rcases k with _ | k
    · have hidx : ds.length + 1 - 1 - 0 = pfx.length := by omega
      simp only [List.length_cons, hidx, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
        List.take_zero, List.map_nil, List.prod_nil, mul_one]
    · have hk' : k < ds.length := by simp at hk; omega
      have hidx : (d :: ds).length - 1 - (k + 1) = ds.length - 1 - k := by simp; omega
      have hlt : ds.length - 1 - k < pfx.length := by omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
        hget k hk', hacc'', List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc]

private theorem hs_montUnwind_spec {z : C2} (hz : z.val M = 0) :
    ∀ (ps ds : List C2) (d0 : E2) (curInv : C2),
      ps.length = ds.length →
      d0 ≠ 0 →
      (∀ x ∈ ds, ev2 M x ≠ 0) →
      (∀ k < ds.length,
        ev2 M (ps.getD k z) = d0 * (((ds.reverse).take (ds.length - 1 - k)).map (ev2 M)).prod) →
      ev2 M curInv = (d0 * (ds.map (ev2 M)).prod)⁻¹ →
      Hs c M (montUnwindG z ps ds curInv) fun out =>
        out.reverse.map (ev2 M) = d0⁻¹ :: (ds.reverse.map (fun x => (ev2 M x)⁻¹)) := by
  intro ps
  induction ps with
  | nil =>
    intro ds d0 curInv hlen _ _ _ hci
    cases ds with
    | nil =>
      refine hs_pure ?_
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
      rw [hci]
      simp
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ds d0 curInv hlen hd0 hds hps hci
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      have hlen' : ps.length = ds.length := by simpa using hlen
      have hd_ne : ev2 M d ≠ 0 := hds d (by simp)
      have hds_ne : ∀ x ∈ ds, ev2 M x ≠ 0 := fun x hx => hds x (List.mem_cons_of_mem _ hx)
      have hprod_ne : (ds.map (ev2 M)).prod ≠ 0 := by
        intro h0
        obtain ⟨x, hx, hx0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
        exact hds_ne x hx hx0
      have hp0 : ev2 M p = d0 * (ds.map (ev2 M)).prod := by
        have h := hps 0 (by simp)
        have htake : ((d :: ds).reverse.take ((d :: ds).length - 1 - 0)) = ds.reverse := by
          simp only [List.reverse_cons, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          rw [List.take_left' (by simp)]
        rw [List.getD_cons_zero, htake, List.map_reverse, List.prod_reverse] at h
        exact h
      refine hs_bind (hs2_mul curInv p z) fun invD hinvD =>
        hs_bind (hs2_mul curInv d z) fun nextInv hnextInv => ?_
      have hinvD' : ev2 M invD = (ev2 M d)⁻¹ := by
        rw [hinvD, ev2_z hz, add_zero, hci, hp0, List.map_cons, List.prod_cons]
        have hne : d0 * (ds.map (ev2 M)).prod ≠ 0 := mul_ne_zero hd0 hprod_ne
        rw [show d0 * (ev2 M d * (ds.map (ev2 M)).prod) = ev2 M d * (d0 * (ds.map (ev2 M)).prod) by ring,
          mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
      have hnextInv' : ev2 M nextInv = (d0 * (ds.map (ev2 M)).prod)⁻¹ := by
        rw [hnextInv, ev2_z hz, add_zero, hci, List.map_cons, List.prod_cons]
        rw [show d0 * (ev2 M d * (ds.map (ev2 M)).prod) = (d0 * (ds.map (ev2 M)).prod) * ev2 M d by ring,
          mul_inv, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
      refine hs_bind (ih ds d0 nextInv hlen' hd0 hds_ne (fun k hk => ?_) hnextInv') fun rest hrest => hs_pure ?_
      · have h := hps (k + 1) (by simp; omega)
        rw [List.getD_cons_succ] at h
        have htake : (d :: ds).reverse.take ((d :: ds).length - 1 - (k + 1)) =
            ds.reverse.take (ds.length - 1 - k) := by
          simp only [List.reverse_cons, List.length_cons]
          have hsub : ds.length + 1 - 1 - (k + 1) = ds.length - 1 - k := by omega
          rw [hsub, List.take_append_of_le_length (by simp; omega)]
        rwa [htake] at h
      · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hrest, hinvD']
        simp

/-- **HAR of `montBatchInvG`**: every `d ∈ ds` is nonzero and every output equals `(ev2 M d)⁻¹`. -/
theorem hsA_montBatchInvG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1)
    {gate : Cell} (hg : gate.val M = 1) (ds : List C2) (hdsK : ∀ d ∈ ds, isKC2 d) :
    HsA c M (montBatchInvG z one ds gate) fun invs =>
      (∀ d ∈ ds, ev2 M d ≠ 0) ∧ invs.map (ev2 M) = ds.map (fun d => (ev2 M d)⁻¹) := by
  cases ds with
  | nil => exact hsA_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons d0 ds =>
    dsimp only [montBatchInvG]
    have hzK : kv M z.re = 0 := kv_re_zero (ev2_z hz)
    refine hsA_bind (hsA_of_hs (hs_montPrefix_spec hz ds d0 [] (hdsK d0 (by simp))))
      fun pr ⟨hpr1k, hpr1, pfx, hpfx, hlen, hget⟩ =>
      hsA_bind (hsA_of_hs (hs_e2InvG hzK hpr1k.2)) fun invP ⟨_, hinvP⟩ =>
      hsA_bind (hsA_of_hs (hs2_mul pr.1 invP one)) fun chk hchk =>
      hsA_bind (hsA_g2Assert chk gate hg) fun _ hchk0 => ?_
    have hP_ne : ev2 M pr.1 ≠ 0 := by
      intro h0
      have hchkE : ev2 M chk = 0 := ev2_z hchk0
      rw [hchkE, h0, zero_mul, zero_add, hone] at hchk
      exact zero_ne_one hchk
    have hd0_ne : ev2 M d0 ≠ 0 := by
      rw [hpr1] at hP_ne; exact left_ne_zero_of_mul hP_ne
    have hds_ne : ∀ x ∈ ds, ev2 M x ≠ 0 := fun x hx h0 => by
      rw [hpr1] at hP_ne
      apply right_ne_zero_of_mul hP_ne
      exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, h0⟩)
    rw [List.append_nil] at hpfx
    have hdsrev_ne : ∀ x ∈ ds.reverse, ev2 M x ≠ 0 := fun x hx => hds_ne x (List.mem_reverse.mp hx)
    have hci : ev2 M invP = (ev2 M d0 * (ds.reverse.map (ev2 M)).prod)⁻¹ := by
      rw [hinvP, hpr1, List.map_reverse, List.prod_reverse]
    have hgetRev : ∀ k < ds.reverse.length,
        ev2 M (pr.2.getD k z) =
          ev2 M d0 * (((ds.reverse.reverse).take (ds.reverse.length - 1 - k)).map (ev2 M)).prod := by
      intro k hk
      rw [List.length_reverse] at hk ⊢
      rw [hpfx, List.reverse_reverse]
      have hk' : ds.length - 1 - k < ds.length := by omega
      have hidx : ds.length - 1 - (ds.length - 1 - k) = k := by omega
      have h := hget (ds.length - 1 - k) hk'
      rwa [hidx] at h
    have hunw := hs_montUnwind_spec (c := c) hz pr.2 ds.reverse (ev2 M d0) invP
      (by rw [hpfx, hlen, List.length_reverse]) hd0_ne hdsrev_ne hgetRev hci
    refine hsA_bind (hsA_of_hs hunw) fun revInvs hrev => hsA_pure ?_
    refine ⟨fun d hd => ?_, ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact hd0_ne
      · exact hds_ne d hd'
    · rw [List.reverse_reverse] at hrev
      exact hrev

/-! ## 5. Pure-forward `unpackB32G`, `b32CheckG`, and `tauCheckG` -/

/-- Pure-forward unpack of one `K`-word `w = g_lo + x·g_hi` into two `B32` cells (`35` K-rows). -/
def unpackB32WordG (z w : Cell) : BM (Cell × Cell) :=
  kSqN z 32 w >>= fun w32 =>
  kAdd w32 w >>= fun d =>
  kScale cXFK d >>= fun hi =>
  kLin FK.x 0 w hi >>= fun lo =>
  pure (lo, hi)

theorem hs_unpackB32WordG {z w : Cell} (hz : kv M z = 0) (hw : w.ty = .K) :
    Hs c M (unpackB32WordG z w) fun p =>
      p.1.ty = .K ∧ p.2.ty = .K ∧
      kv M p.1 = unpackLo (kv M w) ∧ kv M p.2 = unpackHi (kv M w) ∧
      isB32 (kv M p.1) ∧ isB32 (kv M p.2) := by
  unfold unpackB32WordG
  refine hs_bind (hs_kSqN hz 32 w hw) fun w32 ⟨_, hw32⟩ =>
    hs_bind (hs_kAdd w32 w) fun d ⟨_, hd⟩ =>
    hs_bind (hs_kScale cXFK d) fun hi ⟨hhity, hhi⟩ =>
    hs_bind (hs_kLin FK.x 0 w hi) fun lo ⟨hloty, hlo⟩ => hs_pure ?_
  have hhi' : kv M hi = unpackHi (kv M w) := by rw [hhi, hd, hw32]; rfl
  have hlo' : kv M lo = unpackLo (kv M w) := by
    rw [hlo, hhi', FK.toBF64_zero, add_zero]; rfl
  exact ⟨hloty, hhity, hlo', hhi', hlo' ▸ unpackLo_isB32 _, hhi' ▸ unpackHi_isB32 _⟩

/-- Unpack `ws` (`256` K-words) into `2 * ws.length` (`512`) `B32` cells (`8,960` K-rows). -/
def unpackB32G (z : Cell) : List Cell → BM (List Cell)
  | [] => pure []
  | w :: ws =>
    unpackB32WordG z w >>= fun p =>
    unpackB32G z ws >>= fun rest =>
    pure (p.1 :: p.2 :: rest)

/-- Pure reference unpack of `K` words to `2 * ws.length` `B32` elements. -/
noncomputable def unpackB32K : List K → List K
  | [] => []
  | w :: ws => unpackLo w :: unpackHi w :: unpackB32K ws

theorem hs_unpackB32G {z : Cell} (hz : kv M z = 0) : ∀ ws : List Cell, (∀ w ∈ ws, w.ty = .K) →
    Hs c M (unpackB32G z ws) fun gs =>
      (∀ g ∈ gs, g.ty = .K) ∧
      gs.map (kv M) = unpackB32K (ws.map (kv M)) ∧ ∀ g ∈ gs, isB32 (kv M g)
  | [], _ => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | w :: ws, hws =>
    hs_bind (hs_unpackB32WordG hz (hws w (by simp))) fun p ⟨hloty, hhity, hlo, hhi, hbl, hbh⟩ =>
    hs_bind (hs_unpackB32G hz ws (fun u hu => hws u (List.mem_cons_of_mem _ hu)))
      fun rest ⟨hrestty, hrest, hbrest⟩ => hs_pure ⟨
      fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg1
        · exact hloty
        · rcases List.mem_cons.mp hg1 with rfl | hg2
          · exact hhity
          · exact hrestty g hg2,
      by simp only [List.map_cons, unpackB32K, hlo, hhi, hrest],
      fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg1
        · exact hbl
        · rcases List.mem_cons.mp hg1 with rfl | hg2
          · exact hbh
          · exact hbrest g hg2⟩

/-- Explicit `B32` membership check `c^(2^32) = c` (`34` K-rows/cell; reusable helper). -/
def b32CheckG (z : Cell) : List Cell → Cell → BM Unit
  | [], _ => pure ()
  | x :: xs, gate =>
    kSqN z 32 x >>= fun x32 =>
    kAdd x32 x >>= fun d =>
    assert0 d gate >>= fun _ =>
    b32CheckG z xs gate

theorem hsA_b32CheckG {z : Cell} (hz : kv M z = 0) {gate : Cell} (hg : gate.val M = 1) :
    ∀ xs : List Cell, (∀ x ∈ xs, x.ty = .K) →
      HsA c M (b32CheckG z xs gate) fun _ => ∀ x ∈ xs, isB32 (kv M x)
  | [], _ => hsA_pure fun _ h => absurd h List.not_mem_nil
  | x :: xs, hxsK =>
    hsA_bind (hsA_of_hs (hs_kSqN hz 32 x (hxsK x (by simp)))) fun x32 ⟨_, hx32⟩ =>
    hsA_bind (hsA_of_hs (hs_kAdd x32 x)) fun d ⟨_, hd⟩ =>
    hsA_bind (hsA_assert0 hg) fun _ hd0 =>
    hsA_mono (hsA_b32CheckG hz hg xs (fun u hu => hxsK u (List.mem_cons_of_mem _ hu))) fun _ hxs y hy => by
      rcases List.mem_cons.mp hy with hxy | hy'
      · rw [hxy]
        unfold isB32
        have hdk : kv M d = 0 := by rw [kv, hd0]; rfl
        rw [hdk, hx32] at hd
        linear_combination -hd - (kv M x) * K_two
      · exact hxs y hy'

/-- Pure-forward `tau(ge) = gp` check (`36` K-rows/query, ZERO bit decomposition!):
computes `tau(ge) = ge.re + (x * c_x) * (ge.re^(2^32) + ge.re)` and asserts equality with `gp`. -/
def tauCheckG (z : Cell) (ge : C2) (gp gate : Cell) : BM Unit :=
  kSqN z 32 ge.re >>= fun r32 =>
  kAdd r32 ge.re >>= fun d =>
  kLin xcXFK 0 ge.re d >>= fun t =>
  kAdd t gp >>= fun diff =>
  assert0 diff gate

theorem hsA_tauCheckG {z : Cell} (hz : kv M z = 0) {ge : C2} (hge : ge.re.ty = .K) (gp : Cell)
    {gate : Cell} (hg : gate.val M = 1) :
    HsA c M (tauCheckG z ge gp gate) fun _ => tauE2 (ev2 M ge) = kv M gp := by
  unfold tauCheckG
  refine hsA_bind (hsA_of_hs (hs_kSqN hz 32 ge.re hge)) fun r32 ⟨_, hr32⟩ =>
    hsA_bind (hsA_of_hs (hs_kAdd r32 ge.re)) fun d ⟨_, hd⟩ =>
    hsA_bind (hsA_of_hs (hs_kLin xcXFK 0 ge.re d)) fun t ⟨_, ht⟩ =>
    hsA_bind (hsA_of_hs (hs_kAdd t gp)) fun diff ⟨_, hdiff⟩ =>
    hsA_mono (hsA_assert0 hg) fun _ hd0 => ?_
  have hdk : kv M diff = 0 := by rw [kv, hd0]; rfl
  have ht_eq : kv M t = tauE2 (ev2 M ge) := by
    rw [ht, hd, hr32, xcXFK_eq, FK.toBF64_mul, FK.toBF64_zero, add_zero]
    simp only [tauE2, unpackLo, unpackHi, xK, xFK, mul_assoc]
    rfl
  rw [hdk, ht_eq] at hdiff
  linear_combination -hdiff - kv M gp * K_two

/-! ## 6. `B32` Position gadget (`posGenB32`), `whatKG`, `novelKG`, `xPrimeG`, `wModNG`, `gEAtG` -/

/-- `acc + Σ_{z<m} b32Basis[z] · b_{base+z}`. -/
def sumB32G (B base : ℕ) (acc : Cell) : ℕ → BM Cell
  | 0 => pure acc
  | m + 1 => sumB32G B base acc m >>= fun a =>
      lin .K (b32Basis.getD m 0) 0 a (kc (B + base + m))

private theorem hs_sumB32G (B base : ℕ) (acc : Cell) (hacc : acc.ty = .K) : ∀ m,
    Hs c M (sumB32G B base acc m) fun r =>
      r.ty = .K ∧ kv M r = kv M acc + ∑ z ∈ range m, FK.toBF64 (b32Basis.getD z 0) * FK.toBF64 (M.k (B + base + z))
  | 0 => hs_pure ⟨hacc, by simp⟩
  | m + 1 =>
    hs_bind (hs_sumB32G B base acc hacc m) fun a ⟨_, ha⟩ =>
    hs_mono (hs_kLin (b32Basis.getD m 0) 0 a (kc (B + base + m))) fun r ⟨hrty, hr⟩ =>
      ⟨hrty, by rw [hr, ha, FK.toBF64_zero, add_zero, Finset.sum_range_succ, add_assoc]; rfl⟩

/-- One `B32` domain point cell `pointB32 h p` from `h` position bit cells. -/
def posCellB32 (B base h : ℕ) : BM Cell :=
  lin .K 1 0 (kc B) (kc B) >>= fun z => sumB32G B base z h

private theorem hs_posCellB32 (B base h : ℕ) :
    Hs c M (posCellB32 B base h) fun r =>
      r.ty = .K ∧ kv M r = ∑ z ∈ range h, FK.toBF64 (b32Basis.getD z 0) * FK.toBF64 (M.k (B + base + z)) :=
  hs_bind (hs_kZero (kc B)) fun z ⟨hzty, hz⟩ =>
  hs_mono (hs_sumB32G B base z hzty h) fun r ⟨hrty, hr⟩ => ⟨hrty, by rw [hr, hz, zero_add]⟩

def posCellsB32 (B h cc : ℕ) : ℕ → BM (List Cell)
  | 0 => pure []
  | t + 1 => posCellsB32 B h cc t >>= fun ps =>
      posCellB32 B (128 * (t / cc) + h * (t % cc)) h >>= fun p => pure (ps ++ [p])

private theorem hs_posCellsB32 (B h cc : ℕ) : ∀ t,
    Hs c M (posCellsB32 B h cc t) fun ps =>
      (∀ p ∈ ps, p.ty = .K) ∧
      ps.map (kv M) = (List.range t).map fun k =>
        ∑ z ∈ range h, FK.toBF64 (b32Basis.getD z 0) *
          FK.toBF64 (M.k (B + (128 * (k / cc) + h * (k % cc)) + z))
  | 0 => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | t + 1 =>
    hs_bind (hs_posCellsB32 B h cc t) fun ps ⟨hpsty, hps⟩ =>
    hs_bind (hs_posCellB32 B _ h) fun p ⟨hpty, hp⟩ =>
    hs_pure ⟨
      fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hpsty q h1
        · rw [List.mem_singleton.mp h2]; exact hpty,
      by rw [List.map_append, hps, List.range_succ, List.map_append]; simp [hp]⟩

/-- **`B32` position gadget** (`posGenB32`): identical draw bit-checks to `Lvm6.QC.posGen`, emitting
`B32` domain points `pointB32 h (pos_k)` directly in `K` cells (`1,464` rows for `h=17, cc=7, kq=2, t=17`). -/
def posGenB32 (B h cc kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) : BM (List Cell) :=
  boolsG B gate (128 * (kq + 1)) >>= fun _ =>
  lanesG B gate (dsAt ds) (kq + 1) >>= fun _ =>
  posCellsB32 B h cc t

/-- Specification of a `B32` domain position gadget: returns `t` `.K` cells holding `pointB32 h (pos k)`. -/
def PosB32OK {kq t : ℕ} (h : ℕ) (pos : (Fin (kq + 1) → E2) → Fin t → ℕ)
    (G : (Fin (kq + 1) → C2) → Cell → BM (List Cell)) : Prop :=
  ∀ (c : Ctx) (M : Mem) (ds : Fin (kq + 1) → C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G ds gate) fun ps =>
      (∀ p ∈ ps, p.ty = .K) ∧
      ps.map (kv M) = List.ofFn fun k : Fin t => pointB32 h (pos (fun j => ev2 M (ds j)) k)

/-- Deployed `pos` function for `h` bits, `cc` positions per draw (`⌊128/h⌋`). -/
def pq2Pos {kq t : ℕ} (h cc : ℕ) (ds : Fin (kq + 1) → E2) (k : Fin t) : ℕ :=
  let j := k.val / cc
  let e := if hj : j < kq + 1 then ds ⟨j, hj⟩ else 0
  let N := kToNat e.re + 2 ^ 64 * kToNat e.im
  (N / 2 ^ (h * (k.val % cc))) % 2 ^ h

theorem posGenB32_ok (B h cc kq t : ℕ) (_hh : h ≤ 64) (hc : cc * h ≤ 128) (hcc : 0 < cc)
    (ht : t ≤ (kq + 1) * cc) :
    PosB32OK h (pq2Pos (kq := kq) (t := t) h cc) (posGenB32 B h cc kq t) := by
  intro c M ds gate hgate
  unfold posGenB32
  refine hsA_bind (hsA_boolsG hgate (128 * (kq + 1))) fun _ hbool =>
    hsA_bind (hsA_lanesG hgate (dsAt ds) (kq + 1)) fun _ hlanes =>
    hsA_mono (hsA_of_hs (hs_posCellsB32 B h cc t)) fun ps ⟨hpsty, hps⟩ => ⟨hpsty, ?_⟩
  rw [hps, List.ofFn_eq_map]
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  have hkt : k < t := by simpa using hk1
  set j := k / cc
  set m := k % cc
  have hj : j < kq + 1 := (Nat.div_lt_iff_lt_mul hcc).mpr (by omega)
  have hm : m < cc := Nat.mod_lt k hcc
  have hlane := hlanes j hj
  have hdsj : dsAt ds j = ds ⟨j, hj⟩ := by simp [dsAt, hj]
  rw [hdsj] at hlane
  have hT : ∀ z < 128, FK.toBF64 (M.k (B + (128 * j + z))) = 0 ∨ FK.toBF64 (M.k (B + (128 * j + z))) = 1 :=
    fun z hz => fk_bool (hbool (128 * j + z) (by omega))
  have hre : kv M (ds ⟨j, hj⟩).re = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + (128 * j + z))) :=
    hlane.1.trans (Finset.sum_congr rfl fun z _ => by congr 3; omega)
  have him : kv M (ds ⟨j, hj⟩).im = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + (128 * j + (64 + z)))) :=
    hlane.2.trans (Finset.sum_congr rfl fun z _ => by congr 3; omega)
  set reK := kv M (ds ⟨j, hj⟩).re
  set imK := kv M (ds ⟨j, hj⟩).im
  have hre_ev : (ev2 M (ds ⟨j, hj⟩)).re = reK := rfl
  have him_ev : (ev2 M (ds ⟨j, hj⟩)).im = imK := rfl
  have hbits : ∀ n < 128,
      (kToNat reK + 2 ^ 64 * kToNat imK).testBit n =
        decide (FK.toBF64 (M.k (B + (128 * j + n))) = 1) := by
    intro n hn
    have hre' := lane_bits (T := fun z => FK.toBF64 (M.k (B + (128 * j + z))))
      (fun z hz => hT z (by omega)) hre
    have him' := lane_bits (T := fun z => FK.toBF64 (M.k (B + (128 * j + (64 + z)))))
      (fun z hz => hT (64 + z) (by omega)) him
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (show kToNat reK < 2 ^ 64 from reK.toBitVec.isLt)]
    split_ifs with h64
    · exact hre' n h64
    · rw [him' (n - 64) (by omega), show 64 + (n - 64) = n by omega]
  have hmc : h * m + h ≤ 128 := by
    calc h * m + h = h * (m + 1) := by ring
      _ ≤ h * cc := Nat.mul_le_mul_left h hm
      _ ≤ 128 := by rw [Nat.mul_comm]; exact hc
  unfold pointB32 pq2Pos
  change ∑ z ∈ range h, FK.toBF64 (b32Basis.getD z 0) * FK.toBF64 (M.k (B + (128 * j + h * m) + z)) =
    ∑ z ∈ range h, if (((kToNat (if hj' : j < kq + 1 then ev2 M (ds ⟨j, hj'⟩) else 0).re +
        2 ^ 64 * kToNat (if hj' : j < kq + 1 then ev2 M (ds ⟨j, hj'⟩) else 0).im) / 2 ^ (h * m)) % 2 ^ h).testBit z
      then FK.toBF64 (b32Basis.getD z 0) else 0
  simp only [hj, ↓reduceDIte, hre_ev, him_ev]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : z < h := Finset.mem_range.mp hz
  have hoff : h * m + z < 128 := by omega
  have htb : (((kToNat reK + 2 ^ 64 * kToNat imK) / 2 ^ (h * m)) % 2 ^ h).testBit z =
      decide (FK.toBF64 (M.k (B + (128 * j + (h * m + z)))) = 1) := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hz', Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm z (h * m), hbits (h * m + z) hoff]
  have hidx : B + (128 * j + h * m) + z = B + (128 * j + (h * m + z)) := by omega
  rw [htb, hidx]
  rcases hT (h * m + z) hoff with h0 | h1
  · rw [h0, mul_zero]; simp
  · rw [h1, mul_one]; simp

/-- Pure `K`-level `whatKG`: computes `Q̂_k(x)` for `k < n` (`25` K-rows for `n = 9`). -/
def whatKGGo (z : Cell) : ℕ → List FK → List FK → Cell → BM (List Cell)
  | 0, _, _, _ => pure []
  | 1, _, ri :: _, w => kScale ri w >>= fun out => pure [out]
  | n + 2, r :: rs, ri :: ris, w =>
    kScale ri w >>= fun out =>
    kMul z w w >>= fun wsq =>
    kLin r 0 wsq w >>= fun w' =>
    whatKGGo z (n + 1) rs ris w' >>= fun rest => pure (out :: rest)
  | _, _, _, _ => pure []

def whatKG (z x : Cell) (n : ℕ) : BM (List Cell) :=
  whatKGGo z n domRootsFK domRootsInvFK x

private theorem fk_inv_toBF64 {r ri : FK} (h : r * ri = 1) :
    FK.toBF64 ri = (FK.toBF64 r)⁻¹ := by
  have h' := congrArg FK.toBF64 h
  rw [FK.toBF64_mul, FK.toBF64_one] at h'
  exact (inv_eq_of_mul_eq_one_right h').symm

private theorem hs_whatKGGo {z : Cell} (hz : kv M z = 0) :
    ∀ (n : ℕ) (rs ris : List FK) (w : Cell),
      w.ty = .K → n ≤ rs.length → rs.length = ris.length →
      (∀ p ∈ rs.zip ris, p.1 * p.2 = 1) →
      Hs c M (whatKGGo z n rs ris w) fun out =>
        (∀ u ∈ out, u.ty = .K) ∧
        out.map (kv M) = whatK (rs.map FK.toBF64) (kv M w) n
  | 0, _, _, _, _, _, _, _ => by
    exact hs_pure ⟨fun _ h => absurd h List.not_mem_nil, by simp [whatK]⟩
  | 1, [], _, _, _, hn, _, _ => absurd hn (by simp)
  | 1, _ :: _, [], _, _, _, hlen, _ => absurd hlen (by simp)
  | 1, r :: _, ri :: _, w, _, _, _, hinv => by
    refine hs_bind (hs_kScale ri w) fun out ⟨houtty, hout⟩ => hs_pure ⟨?_, ?_⟩
    · intro u hu; rw [List.mem_singleton.mp hu]; exact houtty
    · have hri := fk_inv_toBF64 (hinv (r, ri) (by simp))
      simp only [List.map_cons, List.map_nil, whatK, hout, hri, mul_comm]
  | n + 2, [], _, _, _, hn, _, _ => absurd hn (by simp)
  | n + 2, _ :: _, [], _, _, _, hlen, _ => absurd hlen (by simp)
  | n + 2, r :: rs, ri :: ris, w, hwty, hn, hlen, hinv => by
    have hri := fk_inv_toBF64 (hinv (r, ri) (by simp))
    refine hs_bind (hs_kScale ri w) fun out ⟨houtty, hout⟩ =>
      hs_bind (hs_kMul hz hwty w) fun wsq ⟨_, hwsq⟩ =>
      hs_bind (hs_kLin r 0 wsq w) fun w' ⟨hw'ty, hw'⟩ =>
      hs_bind (hs_whatKGGo hz (n + 1) rs ris w' hw'ty
        (by simp only [List.length_cons] at hn; omega)
        (by simp only [List.length_cons] at hlen; omega)
        (fun p hp => hinv p (List.mem_cons_of_mem _ hp))) fun rest ⟨hrestty, hrest⟩ =>
      hs_pure ⟨?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact houtty
      · exact hrestty u hu'
    · simp only [List.map_cons, whatK, hout, hri, mul_comm (FK.toBF64 r)⁻¹, hrest, hw', hwsq,
        FK.toBF64_zero, add_zero]

theorem hs_whatKG {z x : Cell} (hz : kv M z = 0) (hx : x.ty = .K) (n : ℕ) (hn : n ≤ 9) :
    Hs c M (whatKG z x n) fun out =>
      (∀ u ∈ out, u.ty = .K) ∧
      out.map (kv M) = whatK (domRootsFK.map FK.toBF64) (kv M x) n :=
  hs_whatKGGo hz n domRootsFK domRootsInvFK x hx hn rfl domRoots_inv_ok

/-- Pure `K`-level `novelKG`: binary expansion of `X_c` (`511` K-rows for 9 levels). -/
def novelKGGo (z : Cell) : List Cell → List Cell → BM (List Cell)
  | b, [] => pure b
  | b, v :: vs => mapB (fun x => kMul z x v) b >>= fun hi => novelKGGo z (b ++ hi) vs

def novelKG (z oneK : Cell) (what : List Cell) : BM (List Cell) :=
  novelKGGo z [oneK] what

private theorem hs_mapK {α : Type} (f : α → BM Cell) (g : α → K) : ∀ l : List α,
    (∀ a ∈ l, Hs c M (f a) fun r => r.ty = .K ∧ kv M r = g a) →
    Hs c M (mapB f l) fun rs => (∀ r ∈ rs, r.ty = .K) ∧ rs.map (kv M) = l.map g
  | [], _ => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | a :: l, hf =>
    hs_bind (hf a (by simp)) fun r ⟨hrty, hr⟩ =>
    hs_bind (hs_mapK f g l fun b hb => hf b (List.mem_cons_of_mem _ hb)) fun rs ⟨hrsty, hrs⟩ =>
    hs_pure ⟨fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'; exacts [hrty, hrsty u hu'],
      by simp [hr, hrs]⟩

private theorem hs_novelKGGo {z : Cell} (hz : kv M z = 0) :
    ∀ (vs b : List Cell), (∀ u ∈ b, u.ty = .K) → Hs c M (novelKGGo z b vs) fun out =>
      (∀ u ∈ out, u.ty = .K) ∧
      out.map (kv M) = novelKGo (b.map (kv M)) (vs.map (kv M))
  | [], b, hb => hs_pure ⟨hb, rfl⟩
  | v :: vs, b, hb =>
    hs_bind (hs_mapK (fun x => kMul z x v) (fun x => kv M x * kv M v) b fun x hx =>
      hs_kMul hz (hb x hx) v) fun hi ⟨hhity, hhi⟩ =>
    hs_mono (hs_novelKGGo hz vs (b ++ hi) fun u hu => by
      rcases List.mem_append.mp hu with h1 | h2; exacts [hb u h1, hhity u h2]) fun out ⟨houtty, hout⟩ =>
      ⟨houtty, by rw [hout, List.map_append, hhi, List.map_cons, novelKGo, List.map_map]; rfl⟩

theorem hs_novelKG {z oneK : Cell} (hz : kv M z = 0) (honeTy : oneK.ty = .K) (hone : kv M oneK = 1)
    (what : List Cell) :
    Hs c M (novelKG z oneK what) fun out =>
      (∀ u ∈ out, u.ty = .K) ∧ out.map (kv M) = novelK (what.map (kv M)) :=
  hs_mono (hs_novelKGGo hz what [oneK] fun u hu => by rw [List.mem_singleton.mp hu]; exact honeTy)
    fun out ⟨houtty, hout⟩ => ⟨houtty, by rw [hout, List.map_cons, List.map_nil, hone]; rfl⟩

/-- Pure `K`-level dot product `acc + Σ c_i · x_i` (`1` K-row per term). -/
def dotKCellG : Cell → List Cell → List Cell → BM Cell
  | acc, c :: cs, x :: xs => kMulAdd c x acc >>= fun acc' => dotKCellG acc' cs xs
  | acc, _, _ => pure acc

theorem hs_dotKCellG : ∀ (acc : Cell) (cs xs : List Cell), (∀ u ∈ cs, u.ty = .K) →
    Hs c M (dotKCellG acc cs xs) fun r =>
      kv M r = kv M acc + (List.zipWith (· * ·) (cs.map (kv M)) (xs.map (kv M))).sum
  | acc, [], _, _ => hs_pure (by simp)
  | acc, _ :: _, [], _ => hs_pure (by simp)
  | acc, c :: cs, x :: xs, hcs =>
    hs_bind (hs_kMulAdd (hcs c (by simp)) x acc) fun acc' ⟨_, hacc'⟩ =>
    hs_mono (hs_dotKCellG acc' cs xs fun u hu => hcs u (List.mem_cons_of_mem _ hu)) fun r hr => by
      rw [hr, hacc', List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      ring

/-- Mixed `E2 × K` dot product `acc + Σ c_i · algebraMap(x_i)` (`2` K-rows per term; `x` on left!). -/
def dotE2KG : C2 → List C2 → List Cell → BM C2
  | acc, c :: cs, x :: xs =>
    kMulAdd x c.re acc.re >>= fun r0 =>
    kMulAdd x c.im acc.im >>= fun r1 =>
    dotE2KG ⟨r0, r1⟩ cs xs
  | acc, _, _ => pure acc

theorem hs_dotE2KG : ∀ (acc : C2) (cs : List C2) (xs : List Cell),
    isKC2 acc → (∀ x ∈ xs, x.ty = .K) →
    Hs c M (dotE2KG acc cs xs) fun r =>
      isKC2 r ∧
      ev2 M r = ev2 M acc +
        (List.zipWith (fun e k => e * algebraMap K E2 k) (cs.map (ev2 M)) (xs.map (kv M))).sum
  | acc, [], _, hacc, _ => hs_pure ⟨hacc, by simp⟩
  | acc, _ :: _, [], hacc, _ => hs_pure ⟨hacc, by simp⟩
  | acc, c :: cs, x :: xs, _, hxs =>
    hs_bind (hs_kMulAdd (hxs x (by simp)) c.re acc.re) fun r0 ⟨hr0ty, hr0⟩ =>
    hs_bind (hs_kMulAdd (hxs x (by simp)) c.im acc.im) fun r1 ⟨hr1ty, hr1⟩ =>
    hs_mono (hs_dotE2KG ⟨r0, r1⟩ cs xs ⟨hr0ty, hr1ty⟩ fun u hu => hxs u (List.mem_cons_of_mem _ hu))
      fun r ⟨hrk, hr⟩ => ⟨hrk, by
        have hstep : ev2 M ⟨r0, r1⟩ = ev2 M acc + ev2 M c * algebraMap K E2 (kv M x) := by
          have ha0 : (ev2 M acc).re = kv M acc.re := rfl
          have ha1 : (ev2 M acc).im = kv M acc.im := rfl
          have hc0 : (ev2 M c).re = kv M c.re := rfl
          have hc1 : (ev2 M c).im = kv M c.im := rfl
          refine QuadraticAlgebra.ext ?_ ?_
          · rw [ev2_mk, QuadraticAlgebra.re_add, Quad.re_mul, algebraMap_E2, ha0, hc0, hc1]
            dsimp only
            rw [hr0]; ring
          · rw [ev2_mk, QuadraticAlgebra.im_add, Quad.im_mul, algebraMap_E2, ha1, hc0, hc1]
            dsimp only
            rw [hr1]; ring
        rw [hr, hstep, List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons, add_assoc]⟩

/-- `E2`-level `whatEG` and `novelEG` for `xPrimeG` (`32` values `X'_{c'}(ζ)`). -/
def whatEGGo (z : C2) : ℕ → List FK → List FK → C2 → BM (List C2)
  | 0, _, _, _ => pure []
  | 1, _, ri :: _, w => g2Lin ri 0 z w >>= fun out => pure [out]
  | n + 2, r :: rs, ri :: ris, w =>
    g2Lin ri 0 z w >>= fun out =>
    g2Mul w w z >>= fun wsq =>
    g2Lin r 0 wsq w >>= fun w' =>
    whatEGGo z (n + 1) rs ris w' >>= fun rest => pure (out :: rest)
  | _, _, _, _ => pure []

def novelEGGo (z : C2) : List C2 → List C2 → BM (List C2)
  | b, [] => pure b
  | b, v :: vs => mapB (fun x => g2Mul x v z) b >>= fun hi => novelEGGo z (b ++ hi) vs

/-- **`xPrimeG`**: evaluates `X'_{c'}(ζ)` for `c' < 32` (`88` K-rows once). -/
def xPrimeG (z one zeta : C2) : BM (List C2) :=
  whatEGGo z 5 xPrimeRootsFK xPrimeRootsInvFK zeta >>= fun wh =>
  novelEGGo z [one] wh

private theorem hs2_g2Lin (k : FK) (a b : C2) :
    Hs c M (g2Lin k 0 a b) fun r => ev2 M r = ev2 M a + algebraMap K E2 (FK.toBF64 k) * ev2 M b :=
  hs_mono (hs_g2Lin k 0 a b) fun r hr => by
    show FE2.toE2 (r.val M) = _
    rw [hr, FE2.toE2_add, FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_ofK, FE2.toE2_zero, add_zero]
    rfl

private theorem hs_whatEGGo {z : C2} (hz : z.val M = 0) :
    ∀ (n : ℕ) (rs ris : List FK) (w : C2),
      n ≤ rs.length → rs.length = ris.length →
      (∀ p ∈ rs.zip ris, p.1 * p.2 = 1) →
      Hs c M (whatEGGo z n rs ris w) fun out =>
        out.map (ev2 M) = whatE (rs.map FK.toBF64) (ev2 M w) n
  | 0, _, _, _, _, _, _ => by exact hs_pure (by simp [whatE])
  | 1, [], _, _, hn, _, _ => absurd hn (by simp)
  | 1, _ :: _, [], _, _, hlen, _ => absurd hlen (by simp)
  | 1, r :: _, ri :: _, w, _, _, hinv => by
    have hri := fk_inv_toBF64 (hinv (r, ri) (by simp))
    refine hs_bind (hs2_g2Lin ri z w) fun out hout => hs_pure ?_
    simp only [List.map_cons, List.map_nil, whatE, hout, ev2_z hz, zero_add, hri, mul_comm]
  | n + 2, [], _, _, hn, _, _ => absurd hn (by simp)
  | n + 2, _ :: _, [], _, _, hlen, _ => absurd hlen (by simp)
  | n + 2, r :: rs, ri :: ris, w, hn, hlen, hinv => by
    have hri := fk_inv_toBF64 (hinv (r, ri) (by simp))
    refine hs_bind (hs2_g2Lin ri z w) fun out hout =>
      hs_bind (hs2_mul w w z) fun wsq hwsq =>
      hs_bind (hs2_g2Lin r wsq w) fun w' hw' =>
      hs_bind (hs_whatEGGo hz (n + 1) rs ris w'
        (by simp only [List.length_cons] at hn; omega)
        (by simp only [List.length_cons] at hlen; omega)
        (fun p hp => hinv p (List.mem_cons_of_mem _ hp))) fun rest hrest =>
      hs_pure ?_
    simp only [List.map_cons, whatE, hout, ev2_z hz, zero_add, hri,
      mul_comm (algebraMap K E2 (FK.toBF64 r)⁻¹), hrest, hw', hwsq, add_zero]

private theorem hs_novelEGGo {z : C2} (hz : z.val M = 0) :
    ∀ (vs b : List C2), Hs c M (novelEGGo z b vs) fun out =>
      out.map (ev2 M) = novelEGo (b.map (ev2 M)) (vs.map (ev2 M))
  | [], b => hs_pure rfl
  | v :: vs, b =>
    hs_bind (hs2_mapB (fun x => g2Mul x v z) (fun x => ev2 M x * ev2 M v) b fun x _ =>
      hs_mono (hs2_mul x v z) fun r hr => by rw [hr, ev2_z hz, add_zero]) fun hi hhi =>
    hs_mono (hs_novelEGGo hz vs (b ++ hi)) fun out hout => by
      rw [hout, List.map_append, hhi, List.map_cons, novelEGo, List.map_map]; rfl

theorem hs_xPrimeG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (zeta : C2) :
    Hs c M (xPrimeG z one zeta) fun out => out.map (ev2 M) = xPrimeE (ev2 M zeta) :=
  hs_bind (hs_whatEGGo hz 5 xPrimeRootsFK xPrimeRootsInvFK zeta (by decide) rfl xPrimeRoots_inv_ok)
    fun wh hwh =>
    hs_mono (hs_novelEGGo hz wh [one]) fun out hout => by
      unfold xPrimeE novelE
      rw [hout, hwh, List.map_cons, List.map_nil, hone]

/-- Zip-map helper in `BM`. -/
def zipWithBM {α β γ : Type} (f : α → β → BM γ) : List α → List β → BM (List γ)
  | a :: as, b :: bs => f a b >>= fun r => zipWithBM f as bs >>= fun rs => pure (r :: rs)
  | _, _ => pure []

private theorem hs_zipWithBM {α β : Type} (f : α → β → BM C2) (g : E2 → E2 → E2)
    (va : α → E2) (vb : β → E2)
    (hf : ∀ a b, Hs c M (f a b) fun r => ev2 M r = g (va a) (vb b)) :
    ∀ (la : List α) (lb : List β),
      Hs c M (zipWithBM f la lb) fun rs => rs.map (ev2 M) = List.zipWith g (la.map va) (lb.map vb)
  | [], _ => hs_pure rfl
  | _ :: _, [] => hs_pure rfl
  | a :: la, b :: lb =>
    hs_bind (hf a b) fun r hr =>
    hs_bind (hs_zipWithBM f g va vb hf la lb) fun rs hrs =>
    hs_pure (by simp [hr, hrs])

/-- Recursive 5-layer forward additive NTT in `BM` (`g2Lin` + `g2Add` ONLY). -/
def nttFwdG : ℕ → ℕ → ℕ → List C2 → BM (List C2)
  | 0, _, _, l => pure l
  | d + 1, layer, blk, l =>
    let half := 2 ^ d
    let lo := l.take half
    let hi := l.drop half
    let t := ntt5TwFK layer blk
    zipWithBM (fun a b => g2Lin t 0 a b) lo hi >>= fun lo' =>
    zipWithBM g2Add lo' hi >>= fun hi' =>
    nttFwdG d (layer + 1) (2 * blk) lo' >>= fun l1 =>
    nttFwdG d (layer + 1) (2 * blk + 1) hi' >>= fun l2 =>
    pure (l1 ++ l2)

/-- Recursive 5-layer inverse additive NTT in `BM` (`g2Add` + `g2Lin` ONLY). -/
def nttInvG : ℕ → ℕ → ℕ → List C2 → BM (List C2)
  | 0, _, _, l => pure l
  | d + 1, layer, blk, l =>
    let half := 2 ^ d
    nttInvG d (layer + 1) (2 * blk) (l.take half) >>= fun lo1 =>
    nttInvG d (layer + 1) (2 * blk + 1) (l.drop half) >>= fun hi1 =>
    let t := ntt5TwFK layer blk
    zipWithBM g2Add lo1 hi1 >>= fun hi' =>
    zipWithBM (fun a b => g2Lin t 0 a b) lo1 hi' >>= fun lo' =>
    pure (lo' ++ hi')

/-- **`wModNG`**: computes `W = γ₀ · V mod (Ŵ_4 + ζ)` (`16` `E2` coeffs, `~640` K-rows once). -/
def wModNG (z : C2) (gamma0 v : List C2) (zeta : C2) : BM (List C2) :=
  nttFwdG 4 1 0 gamma0 >>= fun g0 =>
  nttFwdG 4 1 1 gamma0 >>= fun g1 =>
  nttFwdG 4 1 0 v >>= fun v0 =>
  nttFwdG 4 1 1 v >>= fun v1 =>
  zipWithBM (fun a b => g2Mul a b z) (g0 ++ g1) (v0 ++ v1) >>= fun prod =>
  nttInvG 5 0 0 prod >>= fun dd =>
  zipWithBM (fun lo hi => g2Mul zeta hi lo) (dd.take 16) (dd.drop 16)

private theorem hs_nttFwdG : ∀ (d layer blk : ℕ) (l : List C2),
    Hs c M (nttFwdG d layer blk l) fun out => out.map (ev2 M) = nttFwdE d layer blk (l.map (ev2 M))
  | 0, _, _, _ => hs_pure rfl
  | d + 1, layer, blk, l =>
    hs_bind (hs_zipWithBM (fun a b => g2Lin (ntt5TwFK layer blk) 0 a b)
      (fun a b => a + algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) * b) (ev2 M) (ev2 M)
      (fun a b => hs2_g2Lin _ a b) (l.take (2 ^ d)) (l.drop (2 ^ d))) fun lo' hlo' =>
    hs_bind (hs_zipWithBM g2Add (· + ·) (ev2 M) (ev2 M) hs2_add lo' (l.drop (2 ^ d))) fun hi' hhi' =>
    hs_bind (hs_nttFwdG d (layer + 1) (2 * blk) lo') fun l1 hl1 =>
    hs_bind (hs_nttFwdG d (layer + 1) (2 * blk + 1) hi') fun l2 hl2 =>
    hs_pure (by
      rw [List.map_append, hl1, hl2, hhi', hlo', List.map_take, List.map_drop]; rfl)

private theorem hs_nttInvG : ∀ (d layer blk : ℕ) (l : List C2),
    Hs c M (nttInvG d layer blk l) fun out => out.map (ev2 M) = nttInvE d layer blk (l.map (ev2 M))
  | 0, _, _, _ => hs_pure rfl
  | d + 1, layer, blk, l =>
    hs_bind (hs_nttInvG d (layer + 1) (2 * blk) (l.take (2 ^ d))) fun lo1 hlo1 =>
    hs_bind (hs_nttInvG d (layer + 1) (2 * blk + 1) (l.drop (2 ^ d))) fun hi1 hhi1 =>
    hs_bind (hs_zipWithBM g2Add (· + ·) (ev2 M) (ev2 M) hs2_add lo1 hi1) fun hi' hhi' =>
    hs_bind (hs_zipWithBM (fun a b => g2Lin (ntt5TwFK layer blk) 0 a b)
      (fun a b => a + algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) * b) (ev2 M) (ev2 M)
      (fun a b => hs2_g2Lin _ a b) lo1 hi') fun lo' hlo' =>
    hs_pure (by
      rw [List.map_append, hlo', hhi', hlo1, hhi1, List.map_take, List.map_drop]; rfl)

theorem hs_wModNG {z : C2} (hz : z.val M = 0) (gamma0 v : List C2) (zeta : C2) :
    Hs c M (wModNG z gamma0 v zeta) fun out =>
      out.map (ev2 M) = wModNE (gamma0.map (ev2 M)) (v.map (ev2 M)) (ev2 M zeta) := by
  unfold wModNG
  refine hs_bind (hs_nttFwdG 4 1 0 gamma0) fun g0 hg0 =>
    hs_bind (hs_nttFwdG 4 1 1 gamma0) fun g1 hg1 =>
    hs_bind (hs_nttFwdG 4 1 0 v) fun v0 hv0 =>
    hs_bind (hs_nttFwdG 4 1 1 v) fun v1 hv1 =>
    hs_bind (hs_zipWithBM (fun a b => g2Mul a b z) (· * ·) (ev2 M) (ev2 M)
      (fun a b => hs_mono (hs2_mul a b z) fun r hr => by rw [hr, ev2_z hz, add_zero])
      (g0 ++ g1) (v0 ++ v1)) fun prod hprod =>
    hs_bind (hs_nttInvG 5 0 0 prod) fun dd hdd =>
    hs_mono (hs_zipWithBM (fun lo hi => g2Mul zeta hi lo) (fun lo hi => lo + ev2 M zeta * hi)
      (ev2 M) (ev2 M)
      (fun lo hi => hs_mono (hs2_mul zeta hi lo) fun r hr => by rw [hr, add_comm])
      (dd.take 16) (dd.drop 16)) fun out hout => ?_
  unfold wModNE
  rw [hout, List.map_take, List.map_drop, hdd, hprod, List.map_append, List.map_append,
    hg0, hg1, hv0, hv1]

/-- Fast Horner (`polyEvalF cs x` without trailing `0*x + a`, saving `1` `g2Mul` per evaluation). -/
def hornerFastG (z x : C2) : List C2 → BM C2
  | [] => pure z
  | [a] => pure a
  | a :: b :: cs => hornerFastG z x (b :: cs) >>= fun acc => g2Mul acc x a

theorem hs_hornerFastG {z : C2} (hz : z.val M = 0) (x : C2) : ∀ cs : List C2,
    Hs c M (hornerFastG z x cs) fun r => ev2 M r = polyEvalF (cs.map (ev2 M)) (ev2 M x)
  | [] => hs_pure (by simp [polyEvalF, ev2_z hz])
  | [a] => hs_pure (by simp [polyEvalF])
  | a :: b :: cs =>
    hs_bind (hs_hornerFastG hz x (b :: cs)) fun acc hacc =>
    hs_mono (hs2_mul acc x a) fun r hr => by
      rw [hr, hacc]; simp [polyEvalF]

/-- Single sample term `γ_t · (v_t + polyEvalF lanes α_t) · invXi_t`, accumulated into `acc`. -/
def gESmpLoopG (z : C2) (lanes s_v s_alpha gamma_t invXi : List C2) : ℕ → C2 → BM C2
  | 0, acc => pure acc
  | k + 1, acc =>
    gESmpLoopG z lanes s_v s_alpha gamma_t invXi k acc >>= fun acc' =>
    hornerFastG z (s_alpha.getD k z) lanes >>= fun hl =>
    g2Add (s_v.getD k z) hl >>= fun st =>
    g2Mul (gamma_t.getD k z) st z >>= fun gs =>
    g2Mul gs (invXi.getD k z) acc'

private theorem hs_gESmpLoopG {z : C2} (hz : z.val M = 0) (lanes s_v s_alpha gamma_t invXi : List C2) :
    ∀ (k : ℕ) (acc : C2),
      Hs c M (gESmpLoopG z lanes s_v s_alpha gamma_t invXi k acc) fun r =>
        ev2 M r = ev2 M acc + ((List.range k).map fun t =>
          (gamma_t.map (ev2 M)).getD t 0 *
            ((s_v.map (ev2 M)).getD t 0 + polyEvalF (lanes.map (ev2 M)) ((s_alpha.map (ev2 M)).getD t 0)) *
            (invXi.map (ev2 M)).getD t 0).sum
  | 0, acc => hs_pure (by simp)
  | k + 1, acc =>
    hs_bind (hs_gESmpLoopG hz lanes s_v s_alpha gamma_t invXi k acc) fun acc' hacc' =>
    hs_bind (hs_hornerFastG hz (s_alpha.getD k z) lanes) fun hl hhl =>
    hs_bind (hs2_add (s_v.getD k z) hl) fun st hst =>
    hs_bind (hs2_mul (gamma_t.getD k z) st z) fun gs hgs =>
    hs_mono (hs2_mul gs (invXi.getD k z) acc') fun r hr => by
      have hz0 := ev2_z hz
      rw [hr, hgs, hz0, add_zero, hst, hhl, hacc', List.range_succ, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [ev2_getDz rfl hz0]
      ring

/-- **`gEAtG`**: evaluates `G_E(x)` at one query point using pre-inverted `(x + ξ_t)⁻¹` (`invXi`)
and `(Ŵ_4(x) + ζ)⁻¹` (`invN`) from the cross-query `montBatchInvG`. -/
def gEAtGN (nsmp : ℕ) (z : C2) (lanes s_v s_alpha gamma_t eq4 invXi : List C2)
    (g0x wx invN : C2) : BM C2 :=
  gESmpLoopG z lanes s_v s_alpha gamma_t invXi nsmp z >>= fun smpSum =>
  g2Dot z (lanes.zip eq4) >>= fun lr =>
  g2Mul g0x lr wx >>= fun num =>
  g2Mul num invN smpSum

def gEAtG (z : C2) (lanes s_v s_alpha gamma_t eq4 invXi : List C2)
    (g0x wx invN : C2) : BM C2 :=
  gEAtGN 80 z lanes s_v s_alpha gamma_t eq4 invXi g0x wx invN

private theorem map_zip_mul_ev2 : ∀ (xs ys : List C2),
    ((xs.zip ys).map fun e => ev2 M e.1 * ev2 M e.2) =
      List.zipWith (· * ·) (xs.map (ev2 M)) (ys.map (ev2 M))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => congrArg (List.cons _) (map_zip_mul_ev2 xs ys)

theorem hs_gEAtGN (nsmp : ℕ) {z : C2} (hz : z.val M = 0) (lanes s_v s_alpha gamma_t eq4 invXi : List C2)
    (g0x wx invN : C2) (x w4 : K) (s_xi : List E2) (zeta : E2)
    (hinvXi : ∀ t < nsmp, (invXi.map (ev2 M)).getD t 0 = (algebraMap K E2 x + s_xi.getD t 0)⁻¹)
    (hinvN : ev2 M invN = (algebraMap K E2 w4 + zeta)⁻¹) :
    Hs c M (gEAtGN nsmp z lanes s_v s_alpha gamma_t eq4 invXi g0x wx invN) fun r =>
      isKC2 r ∧
      ev2 M r = gEAtEN nsmp (lanes.map (ev2 M)) x w4 (s_v.map (ev2 M)) (s_alpha.map (ev2 M)) s_xi
        (gamma_t.map (ev2 M)) (eq4.map (ev2 M)) (ev2 M g0x) (ev2 M wx) zeta := by
  unfold gEAtGN gEAtEN
  have hz0 := ev2_z hz
  refine hs_bind (hs_gESmpLoopG hz lanes s_v s_alpha gamma_t invXi nsmp z) fun smpSum hsmp =>
    hs_bind (hs2_dot z (lanes.zip eq4)) fun lr hlr =>
    hs_bind (hs2_mul g0x lr wx) fun num hnum =>
    hs_mono (hs_and (isK_g2Mul num invN smpSum) (hs2_mul num invN smpSum)) fun r ⟨hrk, hr⟩ => ⟨hrk, ?_⟩
  have h1 : ev2 M r = ev2 M smpSum +
      (ev2 M g0x * (List.zipWith (· * ·) (lanes.map (ev2 M)) (eq4.map (ev2 M))).sum + ev2 M wx) *
        (algebraMap K E2 w4 + zeta)⁻¹ := by
    rw [hr, hnum, hinvN, hlr, hz0, zero_add, map_zip_mul_ev2, add_comm]
  have h2 : ev2 M smpSum = ((List.range nsmp).map fun t =>
      (gamma_t.map (ev2 M)).getD t 0 *
        ((s_v.map (ev2 M)).getD t 0 + polyEvalF (lanes.map (ev2 M)) ((s_alpha.map (ev2 M)).getD t 0)) *
        (algebraMap K E2 x + s_xi.getD t 0)⁻¹).sum := by
    rw [hsmp, hz0, zero_add]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [hinvXi t (List.mem_range.mp ht)]
  rw [h1, h2]

theorem hs_gEAtG {z : C2} (hz : z.val M = 0) (lanes s_v s_alpha gamma_t eq4 invXi : List C2)
    (g0x wx invN : C2) (x w4 : K) (s_xi : List E2) (zeta : E2)
    (hinvXi : ∀ t < 80, (invXi.map (ev2 M)).getD t 0 = (algebraMap K E2 x + s_xi.getD t 0)⁻¹)
    (hinvN : ev2 M invN = (algebraMap K E2 w4 + zeta)⁻¹) :
    Hs c M (gEAtG z lanes s_v s_alpha gamma_t eq4 invXi g0x wx invN) fun r =>
      isKC2 r ∧
      ev2 M r = gEAtE (lanes.map (ev2 M)) x w4 (s_v.map (ev2 M)) (s_alpha.map (ev2 M)) s_xi
        (gamma_t.map (ev2 M)) (eq4.map (ev2 M)) (ev2 M g0x) (ev2 M wx) zeta :=
  hs_gEAtGN 80 hz lanes s_v s_alpha gamma_t eq4 invXi g0x wx invN x w4 s_xi zeta hinvXi hinvN

#print axioms unpackHi_isB32
#print axioms unpackLo_isB32
#print axioms unpack_unique
#print axioms hsA_allImNonZeroG
#print axioms hs_e2InvG
#print axioms hsA_montBatchInvG
#print axioms hs_unpackB32G
#print axioms hsA_b32CheckG
#print axioms hsA_tauCheckG
#print axioms posGenB32_ok
#print axioms hs_whatKG
#print axioms hs_novelKG
#print axioms hs_xPrimeG
#print axioms hs_wModNG
#print axioms hs_gEAtG

end Lvm6.QC.PQ2
