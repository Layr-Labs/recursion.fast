import PackedBundle0041
import Mathlib.Basic.ENNReal.Inv
import RecursionFast.Library.Security
section ScopeLvm6Params17BS
set_option autoImplicit false
namespace Lvm6.Params17BS
open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)
def logCapBits : ℕ := 120
def mchgTopBytes : ℕ := if logCapBits = 96 then 28 else 31
def fullBadUnits : ℕ := if logCapBits = 96 then 1 else 152
def epsIBNum : ℕ := 2047 - fullBadUnits
def mchgExpMul : ℕ := 2 * logCapBits + 1
def mchgDriftShift : ℕ := 139 - logCapBits
def mchgWidthCode (bw : ℕ) : ℕ :=
  if logCapBits = 96 then
    match bw with | 32 => 0 | 28 => 1 | 26 => 2 | 25 => 3 | 24 => 4 | 23 => 5 | _ => 0
  else
    match bw with | 32 => 0 | 31 => 1 | 30 => 2 | 29 => 3 | _ => 0
def mchgBytesOfCode (c : ℕ) : ℕ :=
  if logCapBits = 96 then
    match c with | 0 => 32 | 1 => 28 | 2 => 26 | 3 => 25 | 4 => 24 | 5 => 23 | _ => 32
  else
    match c with | 0 => 32 | 1 => 31 | 2 => 30 | 3 => 29 | _ => 32
def mchgWidthValid (bw : ℕ) : Prop :=
  if logCapBits = 96 then
    bw = 32 ∨ bw = 28 ∨ bw = 26 ∨ bw = 25 ∨ bw = 24 ∨ bw = 23
  else
    bw = 32 ∨ bw = 31 ∨ bw = 30 ∨ bw = 29
open scoped NNReal in
noncomputable abbrev εIB : ℝ≥0 := (epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139
open scoped ENNReal in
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
def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ epsIBNum * 2 ^ 64)
def foldT : List ℕ :=
  if logCapBits = 96 then [360859419123148, 365236333416573, 378188135919063]
  else                    [334227076851596, 338280963746044, 350276890306268]
def queryT : List ℕ :=
  if logCapBits = 96 then [3844540489950, 7296648435604, 11312189057057]
  else                    [5231904586962, 10002351665951, 12206935358370]
def lamT : List ℕ :=
  if logCapBits = 96 then [319410872074321, 393003703727716]
  else                    [295837537918299, 363999031556218]
def batchT : ℕ :=
  if logCapBits = 96 then 1458546076390982 else 1350901668993603
def mchgBytesList : List (List ℕ) :=
  if logCapBits = 96 then
    [ [28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23],
      [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23],
      [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23] ]
  else
    [ [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
      [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29],
      [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29] ]
def mchgBytes (tree d : ℕ) : ℕ :=
  if d = 0 then 32 else (mchgBytesList.getD tree []).getD (d - 1) mchgTopBytes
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
def mchgCap (tree d : ℕ) : ℕ := mchgCapOfBytes (mchgBytes tree d)
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n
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
def mchgDrawC : ℕ → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | _ => 0
def mchgDrawKq : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | _ => 0
def mchgTailK : ℕ := 4440
def mchgPMax (tree : ℕ) : ℕ :=
  33 * 2 ^ (logCapBits - 69) * queryT.getD tree 0 + mchgTailK
def mchgL0Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawC tree * 2 ^ (logCapBits - 64) * queryT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK
def mchgL1Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK
end Lvm6.Params17BS
end ScopeLvm6Params17BS
section ScopeTruncatedDigest
set_option autoImplicit false
namespace Multiproof.TruncatedMerkle
open RecursionFast
def trimShift : Nat := if Lvm6.Params17BS.logCapBits = 96 then 28 else 0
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
def trimDigest228 (d : Digest) : Digest :=
  (((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set 27
    (trimByte27 (d[27]'(by decide))) (by decide)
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
