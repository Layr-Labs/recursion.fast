import PackedBundle0002
import Mathlib.Basic.ENNReal.Inv
import RecursionFast.Library.Security

section ScopeLvm6Params17BS
-- Shape B slack ledger at `M = 21` / `M_32 = 22` (Wave 5B `A3b-MCHG-262625`, exact `εIB = 2046·2^-139`):
-- `fold = [6, 4, 4]`, `R = [10, 14, 17]`, `ht = [26, 26, 25]`, `queries = [21, 15, 13]`, `J₀ = 8`, `RSN = 2`, `s = 2`.

/-!
# The slack ledger of shape B (`Params17BS`, Wave 5B `A3b-MCHG`, `M_32 = 22`, `εIB = 2046·2^-139`)

Every group whose challenges are bad with probability `c/|E|` (`|E| = 2^128`) with PoW lane `< T`
(probability `T/2^64`) is admitted iff `2048·c·T ≤ 2046·2^64` (`admitsT`, escape `≤ 2046·2^-139 = εIB`).
The remaining `2·2^-139` splits across `BadOff` (`≤ 2^-150 < 1·2^-139`, Chernoff bin-load tail)
and `fullBadCount/2^256` (`≤ 1·2^-139`); `BadMchg` sits inside `μMchg` via the supporting-tangent potential `H_C`
(`41` truncated depths across the 3 WHIR trees, coupled `(d, d + 1)` budget `δ(d) + δ(d+1) + retro(d) ≤ 2045·2^-139`).

* **B_J0**: `J₀ = 8` stacked claims (2 OOD + 3 sponge + 1 typed region total + 2 ring slice claims),
  1 ring-switch map (`RSN = 2`), batch threshold `batchT = 880325292595780`.
* **B_OOD2**: two independent OOD points per level (`s = 2`), `2048·C(ℓ, 2)·μ²·T ≤ 2046·2^192` at `T = 2^64`.
* **B_FRAC**: fractional PoW thresholds `foldT`, `queryT`, `batchT` (tight: `T + 1` fails on every row).
* **B_FOLDG**: fold needs `[12799, 12798, 12799]` (`≤ foldBudget 14 = 12,800`).
* **MCHG-Merkle (`H_C` + `L_rat` + Coupled `(d, d+1)`)**: byte-aligned `{28, 26, 25, 24}` B per-depth truncation
  with `C = {28: 1, 26: 2, 25: 4, 24: 11}`, `L_2 = 11/10`, `A_eff = A_end + ΔA`
  (`ΔA = [48118, 19446, 10678]`, `A_eff = [2159375, 554459, 112506]`, `2·(w + s)·ℓ'` multi-valued opening bound).
-/

set_option autoImplicit false

namespace Lvm6.Params17BS

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)

/-! ## Parameterized `logCap` profile (`96` for current `Contract/Security.lean`, `120` for PR #417) -/

/-- Active `logCap` exponent (`96` today; flip to `120` together with PR #417 `logCap := 2 ^ 120`). -/
def logCapBits : ℕ := 120

/-- Top-band MCHG byte width (`28 B` `PTop28` at `2^96`, `31 B` `PTop31` at `2^120`; both have `1024·2^-139` step drift). -/
def mchgTopBytes : ℕ := if logCapBits = 96 then 28 else 31

/-- Units of `2^-139` charged to `fullBadCount / 2^256` (`1` at `2^96`, `152` at `2^120` matching `K_ref = 18`). -/
def fullBadUnits : ℕ := if logCapBits = 96 then 1 else 152

/-- Interactive escape numerator `epsIBNum` in `εIB = epsIBNum · 2^-139` (`2046` at `2^96`, `1983` at `2^120`). -/
def epsIBNum : ℕ := 2047 - fullBadUnits

/-- `PHI-DISJ-E1` exponent multiplier `2 * logCapBits + 1` (`193` at `2^96`, `241` at `2^120`). -/
def mchgExpMul : ℕ := 2 * logCapBits + 1

/-- `PHI-DISJ-E1` drift shift `139 - logCapBits` (`43` at `2^96`, `19` at `2^120`). -/
def mchgDriftShift : ℕ := 139 - logCapBits

/-- Compact width code `0..5` parameterized by `logCapBits` (`32/28/26/25/24/23` at `96`; `32/31/30/29` at `120`). -/
def mchgWidthCode (bw : ℕ) : ℕ :=
  if logCapBits = 96 then
    match bw with | 32 => 0 | 28 => 1 | 26 => 2 | 25 => 3 | 24 => 4 | 23 => 5 | _ => 0
  else
    match bw with | 32 => 0 | 31 => 1 | 30 => 2 | 29 => 3 | _ => 0

/-- Inverse of `mchgWidthCode`. -/
def mchgBytesOfCode (c : ℕ) : ℕ :=
  if logCapBits = 96 then
    match c with | 0 => 32 | 1 => 28 | 2 => 26 | 3 => 25 | 4 => 24 | 5 => 23 | _ => 32
  else
    match c with | 0 => 32 | 1 => 31 | 2 => 30 | 3 => 29 | _ => 32

/-- Predicate: `bw` is an allowed MCHG width for the active `logCapBits` profile. -/
def mchgWidthValid (bw : ℕ) : Prop :=
  if logCapBits = 96 then
    bw = 32 ∨ bw = 28 ∨ bw = 26 ∨ bw = 25 ∨ bw = 24 ∨ bw = 23
  else
    bw = 32 ∨ bw = 31 ∨ bw = 30 ∨ bw = 29

/-! ## The Shape-B interactive error ceiling (`epsIBNum · 2^-139`) -/

open scoped NNReal in
/-- Tight Shape-B per-group interactive escape bound (`2046·2^-139` at `2^96`, `1983·2^-139` at `2^120`). -/
noncomputable abbrev εIB : ℝ≥0 := (epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139

open scoped ENNReal in
/-- `εIB` lifted to `ℝ≥0∞`. -/
noncomputable abbrev εIB_enn : ℝ≥0∞ := (epsIBNum : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139

open scoped ENNReal NNReal in
theorem εIB_coe : ((εIB : ℝ≥0) : ℝ≥0∞) = εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow]

open scoped ENNReal NNReal in
theorem eps25_le_εIB : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 ≤ εIB_enn := by
  rw [← εIB_coe]
  have h : (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 ≤ εIB := by
    rw [← NNReal.coe_le_coe]; push_cast [εIB, epsIBNum, fullBadUnits, logCapBits]; norm_num
  have h' := ENNReal.coe_le_coe.mpr h
  simpa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow] using h'

/-! ## The admission rule at a threshold -/

/-- **A group admitted at threshold `T`**: admitted iff `(c/2^128)·(T/2^64) ≤ epsIBNum·2^-139`,
i.e. `2048·c·T ≤ epsIBNum·2^64`. -/
def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ epsIBNum * 2 ^ 64)

/-! ## The frozen numbers (`M_32 = 21`, Step-16 `1-SP` `T0-3L-S6D4-Mid`, folds `[6, 4, 4]`, `R = [10, 13, 17]`) -/

/-- **The fold thresholds**: largest `T` with `2048·b·T ≤ epsIBNum·2^64`. -/
def foldT : List ℕ :=
  if logCapBits = 96 then [360859419123148, 365236333416573, 378188135919063]
  else                    [334227076851596, 338280963746044, 350276890306268]

/-- **The query thresholds** (verified for both `logCap = 2^96` and `logCap = 2^120`). -/
def queryT : List ℕ :=
  if logCapBits = 96 then [3844540489950, 7296648435604, 11312189057057]
  else                    [5231904586962, 10002351665951, 12206935358370]

/-- **The post-opening `λ` batching thresholds** (`open-before-lam`). -/
def lamT : List ℕ :=
  if logCapBits = 96 then [319410872074321, 393003703727716]
  else                    [295837537918299, 363999031556218]

/-- **The batch threshold**: largest `T` with `2048·(J₀ + RSN − 1)·ℓ₀·T ≤ epsIBNum·2^64` (`5·2527 = 12,635`). -/
def batchT : ℕ :=
  if logCapBits = 96 then 1458546076390982 else 1350901668993603

/-! ## MCHG-Merkle byte-aligned height-graded truncation schedule (`28/26/25/24/23 B` at `96`, `31/30/29 B` at `120`) -/

/-- Per-tree, per-depth (`d = 1..H`, 1-indexed) wire byte width for `PHI-DISJ-E1` `MCHG-Merkle` (`≤ 64` truncated depths). -/
def mchgBytesList : List (List ℕ) :=
  if logCapBits = 96 then
    [ [28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23],
      [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23],
      [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23] ]
  else
    [ [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
      [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29],
      [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29] ]

/-- Digest byte width at `(tree, d)` (`d = 0` is untrimmed `32 B` root; `d ∈ 1..H` reads `mchgBytesList`). -/
def mchgBytes (tree d : ℕ) : ℕ :=
  if d = 0 then 32 else (mchgBytesList.getD tree []).getD (d - 1) mchgTopBytes

/-- Collision cap `C(b)` of distinct `hdr5` node IDs under `PHI-DISJ-E1`
(`2^96`: `28:1, 26:2, 25:4, 24:9, 23:43`; `2^120`: `31:1, 30:8, 29:39`). -/
def mchgCapOfBytes : ℕ → ℕ
  | 31 => 1
  | 30 => 8
  | 29 => 39
  | 28 => 1
  | 26 => 2
  | 25 => 4
  | 24 => 9
  | 23 => 43
  | _ => 1

/-- Integer ceiling `⌈δ_scaled(b) · 2^139⌉` of per-step `PHI-DISJ-E1` drift in units of `2^-139`. -/
def mchgDeltaU : ℕ → ℕ
  | 31 => 0
  | 30 => 1
  | 29 => 1
  | 28 => 0
  | 26 => 683
  | 25 => 4
  | 24 => 7
  | 23 => 5
  | _ => 0

/-- Collision cap `C(tree, d)` at depth `d` of WHIR tree `tree`. -/
def mchgCap (tree d : ℕ) : ℕ := mchgCapOfBytes (mchgBytes tree d)

/-- Compact factorial for kernel evaluation of `MCHG` supermartingale caps. -/
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Exact integer check for Theorem II `PHI-DISJ-E1` supporting tangent (`g_0(r) = 2^(mchgExpMul·r) / ((2r)! · 2^(8·b·r))`):
`g_0(C) ≤ 2^-30`, `8 · g_0(C) ≤ g_0(r)` for all `r < C`, and `C · g_0(C) / (1 - g_0(C)) ≤ mchgDeltaU b · 2^-mchgDriftShift`. -/
def mchgDepthOK (b C : ℕ) : Bool :=
  (b == mchgTopBytes && C == 1) ||
    (let den := factNat (2 * C) * 2 ^ (8 * b * C)
     let num := 2 ^ (mchgExpMul * C)
     let du := mchgDeltaU b
     decide (2 ≤ C) &&
       decide (num * 2 ^ 30 ≤ den) &&
       (List.range C).all (fun r =>
         decide (8 * num * factNat (2 * r) * 2 ^ (8 * b * r) ≤ den * 2 ^ (mchgExpMul * r))) &&
       decide (C * num * 2 ^ mchgDriftShift ≤ du * (den - num)))

/-- Positions extracted per `E2` draw for WHIR tree `tree` (`[5, 5, 5]` on `H = [25, 24, 24]`). -/
def mchgDrawC : ℕ → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | _ => 0

/-- Number of continuation draws after the ground PoW draw for WHIR tree `tree` (`kq = [4, 3, 2]`). -/
def mchgDrawKq : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | _ => 0

/-- Additive tail margin `K = 24 · 185 = 4440` giving `(32/33)^K ≤ 2^-185` via `2 · 32^24 ≤ 33^24`. -/
def mchgTailK : ℕ := 4440

/-- Global PoW-passing query cap `P_max(tree) = 33 · 2^(logCapBits - 69) · T_q + 4440`. -/
def mchgPMax (tree : ℕ) : ℕ :=
  33 * 2 ^ (logCapBits - 69) * queryT.getD tree 0 + mchgTailK

/-- Ground-draw (`m = 0`) node load cap `L_0(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`). -/
def mchgL0Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawC tree * 2 ^ (logCapBits - 64) * queryT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Continuation-draw (`m = 1..kq`) node load cap `L_1(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`). -/
def mchgL1Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-! ## The rows' numbers and their controls -/

end Lvm6.Params17BS

end ScopeLvm6Params17BS

section ScopeTruncatedDigest

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- Bit shift cleared on word 3 of legacy P17/Leaf digests (`28` at `logCap = 2^96`, `0` = full 256-bit at `2^120`). -/
def trimShift : Nat := if Lvm6.Params17BS.logCapBits = 96 then 28 else 0

/-- Clear bytes 24–26 and the low nibble of byte 27: the least-significant 28 bits of the last
packed word. Clearing a trailing prefix of the fourth 64-bit word preserves lexicographic word
order on the log's sorted answer index. -/
def trimByte27 (b : UInt8) : UInt8 := b &&& 0xF0

theorem trimByte27_toNat (b : UInt8) : (trimByte27 b).toNat = b.toNat / 16 * 16 := by
  revert b; decide

theorem trimByte27_idempotent (b : UInt8) : trimByte27 (trimByte27 b) = trimByte27 b := by
  revert b; decide

theorem trimByte27_inj {a b : UInt8} (h1 : trimByte27 a = trimByte27 b)
    (h2 : a.toNat % 16 = b.toNat % 16) : a = b := by
  have ha := trimByte27_toNat a
  have hb := trimByte27_toNat b
  have hnat : (trimByte27 a).toNat = (trimByte27 b).toNat := congrArg UInt8.toNat h1
  exact UInt8.toFin_inj.mp (Fin.ext (by change a.toNat = b.toNat; omega))

def kept (i : Fin 32) : Prop := i.val < 24 ∨ 28 ≤ i.val

instance (i : Fin 32) : Decidable (kept i) := by
  unfold kept
  infer_instance

/-- Legacy 228-bit digest truncation (clears bytes 24–26 and low nibble of byte 27). -/
def trimDigest228 (d : Digest) : Digest :=
  (((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set 27
    (trimByte27 (d[27]'(by decide))) (by decide)

/-- Profile-parameterized inner digest projection (`trimDigest228` at `logCap = 2^96`, `id` at `2^120`). -/
def trimDigest (d : Digest) : Digest :=
  if Lvm6.Params17BS.logCapBits = 96 then trimDigest228 d else d

def trailingBits (d : Digest) : (Fin 3 → Fin 256) × Fin 16 :=
  (fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩,
   ⟨(d[27]'(by decide)).toNat % 16, Nat.mod_lt _ (by decide)⟩)

theorem trimDigest228_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest228 d) i =
      if i.val = 27 then (trimByte27 (d[27]'(by decide))).toFin
      else if kept i then digestEquiv d i else 0 := by
  rcases i with ⟨j, hj⟩
  rcases (show j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j < 24 ∨ 28 ≤ j by omega) with
    h | h | h | h | h | h
  · subst j; simp [trimDigest228, digestEquiv, kept]
  · subst j; simp [trimDigest228, digestEquiv, kept]
  · subst j; simp [trimDigest228, digestEquiv, kept]
  · subst j; simp [trimDigest228, digestEquiv]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have n27 : j ≠ 27 := by omega
    simp [trimDigest228, digestEquiv, kept, h, x24, x25, x26, x27, n27]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have n27 : j ≠ 27 := by omega
    simp [trimDigest228, digestEquiv, kept, h, x24, x25, x26, x27, n27]

theorem trimDigest228_get27 (d : Digest) :
    (trimDigest228 d)[27]'(by decide) = trimByte27 (d[27]'(by decide)) := by
  simp [trimDigest228]

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  unfold trimDigest
  split_ifs with h96
  · apply digestEquiv.injective
    funext i
    by_cases h27 : i.val = 27
    · simp only [trimDigest228_byte, h27, ite_true, trimDigest228_get27, trimByte27_idempotent]
    · by_cases low : kept i <;> simp [trimDigest228_byte, h27, low]
  · rfl

theorem restore228_injective {a b : Digest} (front : trimDigest228 a = trimDigest228 b)
    (back : trailingBits a = trailingBits b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases h27 : i.val = 27
  · have hfront := congrArg (fun d => digestEquiv d ⟨27, by decide⟩) front
    simp only [trimDigest228_byte, ite_true] at hfront
    have ht : trimByte27 (a[27]'(by decide)) = trimByte27 (b[27]'(by decide)) :=
      UInt8.toFin_inj.mp hfront
    have hrem : (a[27]'(by decide)).toNat % 16 = (b[27]'(by decide)).toNat % 16 :=
      congrArg (fun x => x.2.val) back
    have heq : a[27]'(by decide) = b[27]'(by decide) := trimByte27_inj ht hrem
    have hi : i = ⟨27, by decide⟩ := Fin.ext h27
    subst hi
    exact congrArg UInt8.toFin heq
  · by_cases low : kept i
    · have hfront := congrArg (fun d => digestEquiv d i) front
      simpa only [trimDigest228_byte, ite_eq_right h27, ite_eq_left low] using hfront
    · have range : 24 ≤ i.val ∧ i.val < 27 := by
        unfold kept at low
        omega
      let j : Fin 3 := ⟨i.val - 24, by omega⟩
      have index : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
        apply Fin.ext
        change 24 + (i.val - 24) = i.val
        omega
      have hbytes := congrFun (congrArg Prod.fst back) j
      simpa only [trailingBits, index] using hbytes

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> trimShift) <<< trimShift

end Multiproof.TruncatedMerkle

end ScopeTruncatedDigest
