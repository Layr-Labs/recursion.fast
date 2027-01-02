/-
  Submodule 2C (`EV-HPQ2 + FROB6`): Exact soundness certificate and schedule verification for
  `every` (`M = 22`) Level 2 `H-PQ2` (`m = 9`, `COEFS = 512`, `R = 8`, `ht = 17`, `w2 = 17`,
  `SAMPLES = 80`, `g_query = 17`: `17 * 7 + 17 = 136 >= 131` bits) combined with `FROB6`.

  * `Row` / `Row.check` reproduce verbatim the kernel rational checker of `stage_cand2_ship`'s
    `HPQ2P1.lean` (`ProjQuotientTest.Row` / `Row.check`, lines 1154-1242 and 2025-2156) so that
    `rowPQ2_17` and `rowPQ2_17_check` are definitionally compatible with `HPQ2P1.Row.sound` and
    `HPQ2Core`'s `row_one_set`, while compiling standalone against `every`'s Lean closure.
  * `pq2_query_bits`, `pq2_query_le_2_131`, `pq2_query_le_εI`, `pq2_smp_gamma_le_εI`,
    `pq2_groups_and_L01_ok`, and `ledger_total_pq2` certify every round group against
    `Lvm6.Params17`'s `εI = 25 * 2^-133` with `Trim228` 252-bit Merkle labels untouched.
  * `planPQ2`, `planPQ2_ok` certify the updated `P17` stage-2 schedule (`FROB6` + `H-PQ2 R=8`):
    - `s65Frob6` places `.B` AFTER the 6 halvings and right before `.G 13` (so `μ` and `λ_i`
      run under `DoomSpec` at `ncard <= 1` where `admits 1 1 = true`, while `λ₀` runs under
      `ringSpecU` at `L0 = 95` with `gRing = 13`);
    - `patchFrobSlices` drops `tendE`'s `E(64)` (`[]`) and replaces `spEnd`'s `E(64)` with
      `[.e (zs 1)]` (`v_sp`, 16 B);
    - `walkOK = true`, `refsOK = true`, `fsLenOK = true`, `len % 8 = 0` on every post-`q0` entry,
      every Merkle node `len = 64` (`Trim228` 252-bit untouched), `qS = 3,481 <= qV = 16,384`,
      `hashedLen6 = 403,112`, `nBlk = 2,965 < SPLIT = 3,072` (`107` blocks margin),
      raw proof size `156,920 B` (`-15,400 B` vs `172,320 B`).
-/
import Lvm6Params17
import Lvm6QFormat
import Lvm6QLink
import Lvm6RideSound

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 65536
set_option exponentiation.threshold 65536

namespace Lvm6.PQ2Params17

open Finset
open scoped NNReal

/-! ## 1. Frozen `every` (`M = 22`) Level 2 `H-PQ2` parameters -/

/-- Novel-basis log-coefficients per lane (`m = 9`, `COEFS = 2^9 = 512`). -/
def mPQ2 : ℕ := 9
/-- Coefficients per lane (`COEFS = 512`). -/
def coefsPQ2 : ℕ := 512
/-- Polynomial degree bound `d = COEFS - 1 = 511`. -/
def degPQ2 : ℕ := 511
/-- Inverse-rate log (`R = 8`, rate `1/256`). -/
def ratePQ2 : ℕ := 8
/-- Level-2 Merkle tree height `ht = m + R = 17` (`n = 2^17 = 131,072` points in `B32`). -/
def htPQ2 : ℕ := 17
/-- Level-2 evaluation domain size `n = 2^17 = 131,072`. -/
def domPQ2 : ℕ := 2 ^ htPQ2
/-- Level-2 `E2` lanes (`16` lanes = `4` lane bits, `64` `B32` rows). -/
def lanesPQ2 : ℕ := 16
/-- Number of `B32` rows (`16 * 4 = 64`). -/
def rowsB32PQ2 : ℕ := 64
/-- Number of short samples `ℓ = 80`. -/
def samplesPQ2 : ℕ := 80
/-- Number of Level-2 sumcheck rounds (`4` lane + `4` mid + `5` hi = `13`). -/
def scRoundsPQ2 : ℕ := 13
/-- Number of `h` scalars (`2^5 = 32`, after `4 + 4 = 8` sumcheck rounds). -/
def hLenPQ2 : ℕ := 32
/-- Degree of `N(x) = Ŵ_4(x) + ζ` (`2^4 = 16`, `V` has `15` sent + `1` derived scalar). -/
def vLenPQ2 : ℕ := 16
/-- Number of `γ` draws: `80` sample multipliers + `16` novel coeffs of `γ₀`. -/
def gammaDrawsPQ2 : ℕ := samplesPQ2 + vLenPQ2
/-- Number of `K`-words for response `g` (`256` `K`-words = `512` `B32` slots, `g_511 = 0`). -/
def gWordsPQ2 : ℕ := 256
/-- Level-2 query count `w2 = 17`. -/
def w2PQ2 : ℕ := 17
/-- Level-2 cap log-size `lv = 1` (`2` digests = `64 B`). -/
def lv2PQ2 : ℕ := 1
/-- Level-2 agreement threshold `A = 1024` (`(A - 1)/n < 2^-7`). -/
def APQ2 : ℕ := 1024
/-- Proximity parameter `r = 170`. -/
def rPQ2 : ℕ := 170
/-- Grinds for the `H-PQ2` groups: sample (`1`), sumcheck (`2`), `ζ` (`6`), `γ` (`4`), query (`17`). -/
def gSmpPQ2 : ℕ := 1
def gScPQ2 : ℕ := 2
def gZetaPQ2 : ℕ := 6
def gGammaPQ2 : ℕ := 4
def gQueryPQ2 : ℕ := 17
/-- Child-trace sponge split cap (`SPLIT = 3,072` blocks). -/
def splitCap : ℕ := 3072

/-! ## 2. Verbatim `HPQ2P1` (`ProjQuotientTest.Row`) kernel rational checker -/

def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f m.succ) n
def lin (a l : ℕ) : ℕ := Nat.rec 1 (fun i acc => Nat.mul (Nat.add a i) acc) l
def asc (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec lin (fun _ ih a l => Bool.rec
    (force (Nat.div l 2) fun h => force (Nat.add a h) fun b => force (Nat.sub l h) fun m =>
      Nat.mul (ih a h) (ih b m)) (lin a l) (Nat.ble l 24)) f
def ch (n k : ℕ) : ℕ :=
  if k ≤ n then force (min k (n - k)) fun j => force (n - j + 1) fun a =>
    asc 20 a j / asc 20 1 j else 0
def dF (N m : ℕ) : ℕ := if m ≤ N then force (N - m + 1) fun a => asc 20 a m else 0
def dy (t : ℕ × ℕ) : ℚ := t.1 / (2 ^ t.2 : ℕ)

inductive Points
  | independent (n t : ℕ)

def Points.fr (Θ : ℕ) : Points → ℕ × ℕ
  | independent n t => (Θ ^ t, n ^ t)

inductive Law
  | one (ℓ w' a₀ : ℕ)

structure Row where
  (n d L s A c r₀ c' r : ℕ)
  law : Law
  pts : Points
  (t₁ tγ tq e₁ e₂ : ℕ × ℕ)
  (m₀ m₁ J₁ J₂ : ℕ)

namespace Row
variable (x : Row)
def Q : ℕ := 2 ^ x.L
def N : ℕ := x.A - x.d - 1
def h : ℕ := 2 ^ (x.L * x.s / 2)
def p (m : ℕ) : ℚ := (2 ^ (x.L * m) : ℕ)
def wb : ℚ := (x.Q ^ x.s : ℕ) / (x.Q ^ x.s - x.n : ℕ)
def q1 : ℚ := x.Q / (x.Q - 1)
def capb : ℚ := if x.s = 1 then x.wb else dy x.e₁
def om : ℚ := (if x.s = 1 then 1 else x.wb / dy x.e₁) / x.p (x.s * x.c)
def cell (i u : ℕ) : ℚ := (x.n ^ (2 * i) * x.A ^ u : ℕ) / dF x.N (2 * i + u) *
  min x.capb (x.wb * (x.n ^ u : ℕ) / dF u u / x.p (x.s * (i + u)))
def f (m : ℕ) : ℚ := (x.n ^ m : ℕ) / (x.h ^ m * dF x.N m : ℕ)
def far : ℚ := x.f (min (2 * x.r) x.N) +
  if x.N < 2 * x.r then x.p ((2 - x.s) * x.r) * (x.n ^ x.N : ℕ) / (x.p x.N * dF x.N x.N) else 0
def tail (m : ℕ) : ℚ := if 2 * x.r < m then 0 else ((x.r + 1) ^ 2 : ℕ) * (x.q1 * x.wb * (x.f m + x.far))
def B0 : ℚ := ch x.n (x.d + 1) / ch x.A (x.d + 1)
def La : ℚ := x.B0 * (∑ i ∈ range x.m₀, ∑ u ∈ range (x.m₀ - 2 * i), x.cell i u + x.tail x.m₀)
def ν : ℕ := min x.r (x.A - x.d - 2)
def bin (ν J : ℕ) : ℚ := ch x.n (x.d + J) / ch (x.A - ν - 2) (x.A - x.d - J)
def all (col : ℕ → ℚ) (sp : ℕ → ℕ → ℚ) : ℚ :=
  (x.La * x.La * col (x.d + x.m₁ - 1) + 2 * x.La * (x.B0 * x.tail x.m₁) * col (x.d + 2 * x.r)) / dy x.e₁ ^ 2 +
    (sp x.J₁ x.ν / (dy x.e₂ * x.p (x.s * x.ν)) * x.bin x.ν x.J₁ +
      x.ν * (sp x.J₂ (x.ν - 1) / (dy x.e₂ * x.p (x.s * (x.ν - 1))) * x.bin (x.ν - 1) x.J₂))
def eone (ℓ a db : ℕ) (t : ℚ) : ℚ :=
  (∏ l ∈ range ℓ, ((db + x.c * l) * t.den + t.num.natAbs * a) : ℕ) / ((a * t.den) ^ ℓ : ℕ)
def sFine (ℓ κ j ν : ℕ) (E : ℚ) : ℚ :=
  (ℓ + 1) * (ν + 2) * x.q1 ^ (ℓ + 2) * x.p (max ν (3 * ν + κ + 1 - j)) * E
def first : Law → Bool
  | .one ℓ w' a => decide (0 < a ∧ x.s = 1) &&
      decide (x.all (fun db => x.eone ℓ a db ((w' - 1 : ℕ) / x.p x.c + x.om))
        (fun j ν => x.sFine ℓ (2 * x.c ^ 2 - 2 * x.c) j ν (x.eone ℓ a j (w' / x.p x.c))) ≤ dy x.t₁)
def check : Bool :=
  decide (x.d + 1 + x.r ≤ x.A ∧ x.d + 2 ≤ x.A ∧ 2 ≤ x.c ∧ 2 ≤ x.c' ∧ x.n < x.Q ^ x.s ∧ 1 ≤ x.L ∧ x.s ≤ 2 ∧
    x.h * x.h ≤ x.Q ^ x.s ∧ x.A * x.h ≤ x.Q ^ x.s ∧ x.A ≤ x.Q ∧ x.d + x.m₀ ≤ x.A ∧ 1 ≤ x.ν ∧
    x.ν + 2 ≤ x.J₁ ∧ x.d + x.J₁ ≤ x.A ∧ x.ν + 1 ≤ x.J₂ ∧ x.d + x.J₂ ≤ x.A) &&
  decide (0 < dy x.e₁ ∧ dy x.e₁ ≤ 1 ∧ 0 < dy x.e₂ ∧ x.om ≤ 1) && x.first x.law &&
  decide (ch x.n (x.d + (x.r + 1)) / ch (x.A - (x.r + 1)) x.d / x.p (x.s * (x.r + 1)) + dy x.e₁ + dy x.e₂ +
    x.wb / x.p (x.s * min (x.r₀ + 1) x.c') ≤ dy x.tγ) &&
  decide (((x.pts.fr (x.A - 1)).1 : ℚ) / (x.pts.fr (x.A - 1)).2 ≤ dy x.tq)
end Row

/-- **Deployed `every` Level-2 `H-PQ2` soundness row** (`n = 2^17 = 131,072`, `d = 511`, `Q = 2^32`,
`s = 1`, `A = 1024`, `c = 4`, `r₀ = 3`, `c' = 4`, `r = 170`, `ℓ = 80`, `w' = 16`, `w2 = 17`,
targets `ε₁ ≤ 25·2^-133`, `εγ ≤ 2^-125`, `εq ≤ 2^-119`). -/
def rowPQ2_17 : Row :=
  ⟨domPQ2, degPQ2, 32, 1, APQ2, 4, 3, 4, rPQ2,
   .one samplesPQ2 lanesPQ2 (2 ^ 128 - 2 ^ 65),
   .independent domPQ2 w2PQ2,
   (25, 133), (1, 125), (1, 119), (1, 140), (1, 127), 1, 2 * rPQ2 + 1, 513, 513⟩

/-- **Kernel-certified `H-PQ2` soundness row** for `every` L2 (`decide +kernel`). -/
theorem rowPQ2_17_check : rowPQ2_17.check = true := by decide +kernel

/-- Negative control 1: `SAMPLES = 75` is rejected by `Row.check`. -/
theorem rowPQ2_17_ell75_rejected :
    ({ rowPQ2_17 with law := .one 75 lanesPQ2 (2 ^ 128 - 2 ^ 65) }).check = false := by
  decide +kernel

/-- Negative control 2: `w2 = 16` queries fails the `2^-119` (`119 + 17 = 136 ≥ 131`) target. -/
theorem rowPQ2_17_w16_rejected :
    ({ rowPQ2_17 with pts := .independent domPQ2 16 }).check = false := by
  decide +kernel

/-! ## 3. Exact `ℝ≥0` soundness ledger (`εI = 25·2^-133`, `17*7 + 17 = 136 >= 131` bits) -/

/-- Exact query soundness bit-count: `17 * 7 + 17 = 136 >= 131`. -/
theorem pq2_query_bits : w2PQ2 * 7 + gQueryPQ2 = 136 ∧ w2PQ2 * 7 + gQueryPQ2 ≥ 131 := by decide

private theorem inv_two_mul_two (e : ℕ) : (2 : ℝ≥0)⁻¹ ^ e * (2 : ℝ≥0) ^ e = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

/-- Query soundness bound: `((A - 1) / n)^17 * 2^-17 ≤ 2^-136 ≤ 2^-131`. -/
theorem pq2_query_le_2_131 :
    ((APQ2 - 1 : ℕ) : ℝ≥0) ^ w2PQ2 / (domPQ2 : ℝ≥0) ^ w2PQ2 * (2 : ℝ≥0)⁻¹ ^ gQueryPQ2 ≤
      (2 : ℝ≥0)⁻¹ ^ 131 := by
  have h1 : ((APQ2 - 1 : ℕ) : ℝ≥0) / (domPQ2 : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹ ^ 7 := by
    rw [div_le_iff₀ (by norm_num [domPQ2, htPQ2])]
    calc ((APQ2 - 1 : ℕ) : ℝ≥0) ≤ (1024 : ℝ≥0) := by norm_num [APQ2]
      _ = (2 : ℝ≥0)⁻¹ ^ 7 * (domPQ2 : ℝ≥0) := by norm_num [domPQ2, htPQ2]
  have h2 : (((APQ2 - 1 : ℕ) : ℝ≥0) / (domPQ2 : ℝ≥0)) ^ 17 ≤ ((2 : ℝ≥0)⁻¹ ^ 7) ^ 17 :=
    pow_le_pow_left₀ zero_le h1 17
  rw [div_pow, ← pow_mul] at h2
  calc ((APQ2 - 1 : ℕ) : ℝ≥0) ^ w2PQ2 / (domPQ2 : ℝ≥0) ^ w2PQ2 * (2 : ℝ≥0)⁻¹ ^ gQueryPQ2
      ≤ (2 : ℝ≥0)⁻¹ ^ 119 * (2 : ℝ≥0)⁻¹ ^ 17 :=
        mul_le_mul_of_nonneg_right h2 zero_le
    _ = (2 : ℝ≥0)⁻¹ ^ 136 := by rw [← pow_add]
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 131 := pow_le_pow_of_le_one zero_le (by norm_num) (by decide)

/-- Query soundness fits `Lvm6.Params17`'s `εI = 25·2^-133` with `200×` margin. -/
theorem pq2_query_le_εI :
    ((APQ2 - 1 : ℕ) : ℝ≥0) ^ w2PQ2 / (domPQ2 : ℝ≥0) ^ w2PQ2 * (2 : ℝ≥0)⁻¹ ^ gQueryPQ2 ≤
      25 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  refine pq2_query_le_2_131.trans ?_
  have hp : (0 : ℝ≥0) < (2 : ℝ≥0) ^ 133 := pow_pos (by norm_num) _
  rw [← mul_le_mul_iff_of_pos_right hp]
  calc (2 : ℝ≥0)⁻¹ ^ 131 * (2 : ℝ≥0) ^ 133
      = ((2 : ℝ≥0)⁻¹ ^ 131 * (2 : ℝ≥0) ^ 131) * (2 : ℝ≥0) ^ 2 := by
        rw [show (133 : ℕ) = 131 + 2 by decide, pow_add]; ring
    _ = 4 := by rw [inv_two_mul_two]; norm_num
    _ ≤ 25 := by norm_num
    _ = 25 * (2 : ℝ≥0)⁻¹ ^ 133 * (2 : ℝ≥0) ^ 133 := by
        rw [mul_assoc, inv_two_mul_two, mul_one]

/-- Sample group (`ε₁ ≤ 25·2^-133`, `g = 1`) and projection group (`εγ ≤ 2^-125`, `g = 4`) fit `εI`. -/
theorem pq2_smp_gamma_le_εI :
    (25 * (2 : ℝ≥0)⁻¹ ^ 133) * (2 : ℝ≥0)⁻¹ ^ gSmpPQ2 ≤ 25 * (2 : ℝ≥0)⁻¹ ^ 133 ∧
    ((2 : ℝ≥0)⁻¹ ^ 125) * (2 : ℝ≥0)⁻¹ ^ gGammaPQ2 ≤ 25 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  constructor
  · exact mul_le_of_le_one_right zero_le (by norm_num [gSmpPQ2])
  · have hp : (0 : ℝ≥0) < (2 : ℝ≥0) ^ 133 := pow_pos (by norm_num) _
    rw [← mul_le_mul_iff_of_pos_right hp, ← pow_add]
    calc (2 : ℝ≥0)⁻¹ ^ (125 + gGammaPQ2) * (2 : ℝ≥0) ^ 133
        = ((2 : ℝ≥0)⁻¹ ^ 129 * (2 : ℝ≥0) ^ 129) * (2 : ℝ≥0) ^ 4 := by
          rw [show 125 + gGammaPQ2 = 129 by decide, show (133 : ℕ) = 129 + 4 by decide, pow_add]; ring
      _ = 16 := by rw [inv_two_mul_two]; norm_num
      _ ≤ 25 := by norm_num
      _ = 25 * (2 : ℝ≥0)⁻¹ ^ 133 * (2 : ℝ≥0) ^ 133 := by
          rw [mul_assoc, inv_two_mul_two, mul_one]

/-- All scalar `H-PQ2` + `FROB6` round groups (`sc`, `ζ`, `FROB6` merge/halvings) fit `εI`,
and WHIR L0/L1 remain admissible (with L1 list-free `ℓ' = 0` under `H-PQ2`). -/
theorem pq2_groups_and_L01_ok :
    Lvm6.Params17.admits 2 gScPQ2 = true ∧
    Lvm6.Params17.admits 32 gZetaPQ2 = true ∧
    Lvm6.Params17.admits 39 gZetaPQ2 = true ∧
    Lvm6.Params17.admits 1 1 = true ∧
    Lvm6.Params17.admits 64 Lvm6.Params17.batchGrind = true ∧
    (let l0 := Lvm6.Params17.levels.getD 0 (0, 0, 0, 0, [])
     let l1 := Lvm6.Params17.levels.getD 1 (0, 0, 0, 0, [])
     Lvm6.Params17.levelRoundsOK l0 9 && Lvm6.Params17.listOK true l0 17 &&
     Lvm6.Params17.queryOK l0 75 (Lvm6.Params17.listOf l1) 17 &&
     Lvm6.Params17.levelRoundsOK l1 9 && Lvm6.Params17.listOK false l1 16 &&
     Lvm6.Params17.queryMsgOK l1.1 l1.2.1 l1.2.2.2.1 46 0 16) = true := by
  decide +kernel

/-- Total ledger with `Trim228` 252-bit Merkle labels untouched: `≤ 2^-128`. -/
theorem ledger_total_pq2 :
    (0 : ℝ≥0) + (25 * (2 : ℝ≥0)⁻¹ ^ 133 + 0) + 3 * (2 : ℝ≥0)⁻¹ ^ 132 ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Lvm6.Params17.ledger_total

/-! ## 4. Updated `P17` stage-2 schedule (`FROB6` + `H-PQ2 R=8`) & `nBlk < SPLIT = 3,072` -/

open Lvm6 Lvm6.Q Lvm6.V Lvm6.Ride

/-- Updated level geometries for `EV-HPQ2`: L0 and L1 untouched; L2 has `w2 = 17`, `gap = 0`. -/
def lvPQ2 : ℕ → Lv
  | 0 => ⟨20, 3, 192, 75, 1⟩
  | 1 => ⟨18, 3, 256, 46, 1⟩
  | _ => ⟨htPQ2, lv2PQ2, 256, w2PQ2, 0⟩

/-- Updated `Lvm6.V.Lev` table for `EV-HPQ2`. -/
def levsPQ2 : List V.Lev :=
  [⟨20, 3, 32, 24, 75⟩, ⟨18, 3, 32, 32, 46⟩, ⟨htPQ2, lv2PQ2, 32, 32, w2PQ2⟩]

/-- `P17` shape with Level 2 updated to `H-PQ2` (`ht=17, lv=1, lb=256, w2=17, fold=4, gFold=9, gOod=1, gQuery=17`).
`P17EV.levs = levsPQ2` and `Lvm6.Q.lvOf P17EV = lvPQ2` by `rfl`. -/
def P17EV : Lvm6.Shape :=
  { Lvm6.P17 with
    levels := [⟨20, 3, 192, 75, 5, 9, 17, 17⟩, ⟨18, 3, 256, 46, 4, 9, 16, 16⟩,
      ⟨htPQ2, lv2PQ2, 256, w2PQ2, 4, 9, gSmpPQ2, gQueryPQ2⟩] }

theorem P17EV_levs : P17EV.levs = levsPQ2 := rfl
theorem P17EV_lvOf (i : ℕ) (hi : i < 3) : Lvm6.Q.lvOf P17EV i = lvPQ2 i := by interval_cases i <;> rfl

/-- §6.5 under `FROB6`: merge `μ` (`G 1`) and `6` halvings (`E 1, G 1`) BEFORE `.B` (`DoomSpec`,
`ncard <= 1`), then `.B` and batch `λ₀` (`G 13`, `ringSpecU`, `L0 = 95`). -/
def s65Frob6 : List Ent :=
  [.i (.G 1)] ++ repE 6 [.e (zs 1), .i (.G 1)] ++ [.i .B, .i (.G 13)]

/-- §6.6 under `H-PQ2 R=8` (`m = 9, COEFS = 512, SAMPLES = 80, sc = 13 (4+4+5), w2 = 17, g_query = 17`). -/
def s66PQ2 : List Ent :=
  repE 5 foldE ++
    [.e (zs 5), .i .B, .i (.cap 1), .i .B, .i (.G 16), .i (.D 16), .e (zs 1), .i (.pos 0 17), .i (.D 1),
      .i (.open 0)] ++
    repE 4 foldE ++
    [.e (zs 4), .i .B, .i (.cap 2), .i .B, .i (.G gSmpPQ2), .i (.D (2 * samplesPQ2 - 1)),
      .e (zs samplesPQ2), .i .B, .i (.pos 1 16), .i (.D 1), .i (.open 1)] ++
    repE scRoundsPQ2 [.e (zs 2), .i (.G gScPQ2)] ++
    [.e (zs hLenPQ2), .i (.G gZetaPQ2), .e (zs (vLenPQ2 - 1)), .i (.G gGammaPQ2),
      .i (.D (gammaDrawsPQ2 - 1)), .i (.K gWordsPQ2), .i .B, .i (.pos 2 gQueryPQ2), .i (.open 2)]

/-- Patch the two `E(64)` slice openings for `FROB6`: drop `tendE`'s `E(64)` (`[]`) and replace
`Rider.ends .spEnd`'s `E(64)` with `[.e (zs 1)]` (`v_sp`, 16 B). -/
def patchFrobSlices (S : List Ent) : List Ent :=
  S.flatMap fun e => match e with
    | .e (3 :: ks) => if ks.length == 63 then [] else [e]
    | .e (0 :: ks) => if ks.length == 63 then [.e (zs 1)] else [e]
    | _ => [e]

/-- Complete updated `P17` stage-2 schedule (`FROB6` + `H-PQ2 R=8`). -/
private def stage2PQ2_c0 : List (Ent) := [
    .i (.cap 0),
    .i (.B),
    .i (.G 17),
    .i (.D 21),
    .e [0],
    .i (.K 4),
    .i (.G 5),
    .i (.D 16),
    .e [0, 0, 0, 0, 0, 0, 0, 0],
    .i (.G 1),
    .e [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
    .i (.G 3),
    .i (.D 4),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    .i (.G 4),
    .i (.D 6),
    .e [0],
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1)
  ]

private def stage2PQ2_c1 : List (Ent) := [
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .i (.G 1),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0],
    .e [3, 3, 3],
    .i (.G 2),
    .e [3, 3, 3],
    .i (.G 2),
    .e [3, 3, 3],
    .i (.G 2)
  ]

private def stage2PQ2_c2 : List (Ent) := [
    .e [3, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c3 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0],
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0]
  ]

private def stage2PQ2_c4 : List (Ent) := [
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c5 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1)
  ]

private def stage2PQ2_c6 : List (Ent) := [
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c7 : List (Ent) := [
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0]
  ]

private def stage2PQ2_c8 : List (Ent) := [
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c9 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c10 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0]
  ]

private def stage2PQ2_c11 : List (Ent) := [
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c12 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c13 : List (Ent) := [
    .e [0, 0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c14 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0]
  ]

private def stage2PQ2_c15 : List (Ent) := [
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c16 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c17 : List (Ent) := [
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0]
  ]

private def stage2PQ2_c18 : List (Ent) := [
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0]
  ]

private def stage2PQ2_c19 : List (Ent) := [
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2)
  ]

private def stage2PQ2_c20 : List (Ent) := [
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0]
  ]

private def stage2PQ2_c21 : List (Ent) := [
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .i (.G 1),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0],
    .e [0, 0, 0, 0],
    .i (.G 1),
    .i (.G 1),
    .e [2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0, 0]
  ]

private def stage2PQ2_c22 : List (Ent) := [
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0],
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .i (.G 1),
    .e [0],
    .i (.G 1),
    .e [0],
    .i (.G 1),
    .e [0],
    .i (.G 1),
    .e [0],
    .i (.G 1),
    .e [0],
    .i (.G 1),
    .e [0],
    .i (.G 1),
    .i (.B),
    .i (.G 13),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0, 0],
    .i (.B),
    .i (.cap 1),
    .i (.B)
  ]

private def stage2PQ2_c23 : List (Ent) := [
    .i (.G 16),
    .i (.D 16),
    .e [0],
    .i (.pos 0 17),
    .i (.D 1),
    .i (.open 0),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.G 9),
    .i (.D 1),
    .e [0, 0, 0, 0],
    .i (.B),
    .i (.cap 2),
    .i (.B),
    .i (.G 1),
    .i (.D 159),
    .e [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    .i (.B),
    .i (.pos 1 16),
    .i (.D 1),
    .i (.open 1),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0],
    .i (.G 2),
    .e [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    .i (.G 6),
    .e [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    .i (.G 4),
    .i (.D 95)
  ]

private def stage2PQ2_c24 : List (Ent) := [
    .i (.K 256),
    .i (.B),
    .i (.pos 2 17),
    .i (.open 2)
  ]

def stage2PQ2 : List Ent :=
  ((((stage2PQ2_c0 ++ (stage2PQ2_c1 ++ stage2PQ2_c2)) ++ (stage2PQ2_c3 ++ (stage2PQ2_c4 ++ stage2PQ2_c5))) ++ ((stage2PQ2_c6 ++ (stage2PQ2_c7 ++ stage2PQ2_c8)) ++ (stage2PQ2_c9 ++ (stage2PQ2_c10 ++ stage2PQ2_c11)))) ++ (((stage2PQ2_c12 ++ (stage2PQ2_c13 ++ stage2PQ2_c14)) ++ (stage2PQ2_c15 ++ (stage2PQ2_c16 ++ stage2PQ2_c17))) ++ ((stage2PQ2_c18 ++ (stage2PQ2_c19 ++ stage2PQ2_c20)) ++ ((stage2PQ2_c21 ++ stage2PQ2_c22) ++ (stage2PQ2_c23 ++ stage2PQ2_c24)))))

def itsPQ2 : List V.Item := itemsOf stage2PQ2
def qItsPQ2 : List Lvm6.Q.It := itsPQ2.flatMap (itOfs lvPQ2)
def planPQ2 : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen P17⟩ :: (walk lvPQ2 w06 qItsPQ2).1

/-- **Complete kernel verification of the updated `P17` schedule (`EV-HPQ2 + FROB6`)**:
`walkOK`, `refsOK`, `fsLenOK`, `len % 8 = 0` after `q0`, `Trim228` 252-bit Merkle nodes `len = 64`,
`qS = 3,481 ≤ qV = 16,384`, `hashedLen6 = 403,112`, `nBlk = 2,965 < SPLIT = 3,072`, and
`-15,400 B` raw proof cut (`172,320 -> 156,920 B`). -/
theorem planPQ2_ok :
    walkOK lvPQ2 qItsPQ2 = true ∧
    refsOK planPQ2 = true ∧
    V.fsLenOK levsPQ2 itsPQ2 = true ∧
    (planPQ2.drop 1).all (fun e => e.len % 8 == 0) = true ∧
    (planPQ2.filter fun e => match e.k with | .node .. => true | _ => false).all
      (fun e => e.len == 64) = true ∧
    planPQ2.length = 3481 ∧
    planPQ2.length ≤ 2 ^ 16 ∧
    planPQ2.length * 3 / 2 ≤ Lvm6.Params17.qV ∧
    hashedLen6 planPQ2 = 403112 ∧
    Lvm.KSponge.nBlk (hashedLen6 planPQ2) = 2965 ∧
    Lvm.KSponge.nBlk (hashedLen6 planPQ2) < splitCap ∧
    hdrLen P17 + V.bytesOf levsPQ2 itsPQ2 = 156920 := by
  decide +kernel


end Lvm6.PQ2Params17
