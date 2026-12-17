-- Lightweight zero-legacy Step-16 `1-SP` constants (`magicB`, `isB`, `isBH`, `pzB = 74728`, `mem6B`,
-- `fuel6B`, `declared6B`, `submissionOfB`). Replaces legacy `Lvm6UnionBV` / `Lvm6UnionBExt` imports so
-- `CompactBVerify` and `Solution` stay 100% free of legacy 3L modules.
import Lvm6FormatP17B
import Lvm6Stmt

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast

/-- Step-16 `1-SP` (Shape B) magic (version 3). -/
def magicB : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x03]

/-- **A version-3 proof**: byte 7 is `3`. -/
def isB (π : Proof) : Bool := π.data.getD 7 0 == 0x03

/-- **A version-3 statement** (header bytes): byte 7 is `3`. -/
def isBH (x : List UInt8) : Bool := x.getD 7 0 == 0x03

/-- **The statement's version byte is the proof's.** -/
theorem isBH_take (π : Proof) (n : ℕ) (hn : 8 ≤ n) : isBH (π.data.toList.take n) = isB π := by
  simp only [isBH, isB, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_take,
    show 7 < n by omega, if_true, Array.getElem?_toList]

end Lvm6.Cert

namespace Lvm6.XB

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X
open scoped NNReal

/-- The canonical unpacked `S` proof size of Step-16 `1-SP` (`P17B.piLen = 74,728 B`). -/
def pzB : ℕ := 74728

/-- Base heap size for the 3-level Step-16 extractor (`2^36` words). -/
def mem6B : ℕ := 68719476736

/-- Declared extractor fuel (`2^48 + 8192 * t`). -/
def fuel6B (t : ℕ) : ℕ := 281474976710656 + 8192 * t

/-- Declared claim with `fuel_base = 2^48` and `fuel_per_word = 8192`. -/
noncomputable def declared6B : Declared where
  ε := (1 : ℝ≥0) / 340282366920938463463374607431768211456
  δ := (0 : ℝ≥0) / 1
  qV := qVlvm
  fuel t := 281474976710656 + 8192 * t

/-- Submission wrapper with `fuel := fuel6B`. -/
def submissionOfB (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Submission :=
  { submissionOf VS EX extX with fuel := fuel6B }

end Lvm6.XB
