import Lvm6VGuard6
import Lvm6VM2F
import Lvm6VPhiE8

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T LeanVM.Parameters
open Lvm6.V (TyBase6 staticOk6 inst6)

/-- **The verifier's shape at `P17`**, a top-level constant. -/
def shV6 : V.VShape := toV P17

/-! ### VFIX: the public words off an array

`inst6`'s public words `QD.pwOf Ti H y` read the header bytes `H` as a list (`Q.le8`, eight `List.getD` each), so
`virtF`'s 2^10 words walk the list 8 · 2^10 times: ≈ 30 ms of every check. The twins below read the same bytes off
an array; `inst6F = inst6`, so the deployed verifier is extensionally unchanged (`VSc6_eq`). -/

/-- `Q.le8` off an array: the little-endian number of the 8 bytes at `o` (zero beyond the end). -/
def le8A (a : Array UInt8) (o : ℕ) : ℕ := ((List.range 8).map fun t => (a.getD (o + t) 0).toNat * 2 ^ (8 * t)).sum

theorem le8A_toArray (l : List UInt8) (o : ℕ) : le8A l.toArray o = Q.le8 l o := by
  simp only [le8A, Q.le8, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- `QD.pwOf` off an array. -/
def pwOfA (Ti : Ty.TInst6) (a : Array UInt8) (y : ℕ) : Lvm.FK :=
  Lvm.QSig.w64 (le8A a (8 * (y - QD.pubBase Ti))).toUInt64

theorem pwOfA_toArray (Ti : Ty.TInst6) (H : List UInt8) : pwOfA Ti H.toArray = QD.pwOf Ti H := by
  funext y
  simp only [pwOfA, QD.pwOf, le8A_toArray]

/-! ### VS1: the public words in machine words, `pubBase` once

`le8A` builds each word as a `Nat` through `2 ^ (8 t)` (GMP's `lean_nat_pow`, eight a word), and `pwOfA` recomputes
`QD.pubBase` (a `find?` over the layout's regions) for every word. `le8W` assembles the word in `UInt64` arithmetic
(`le8W_eq`: it is `le8A`'s word), and `pwOfW` takes the base as an argument, computed once per instance. -/

/-- `le8A`'s word in `UInt64` arithmetic. -/
def le8W (a : Array UInt8) (o : ℕ) : UInt64 :=
  (a.getD o 0).toUInt64 + (a.getD (o + 1) 0).toUInt64 * 0x100 + (a.getD (o + 2) 0).toUInt64 * 0x10000 +
    (a.getD (o + 3) 0).toUInt64 * 0x1000000 + (a.getD (o + 4) 0).toUInt64 * 0x100000000 +
    (a.getD (o + 5) 0).toUInt64 * 0x10000000000 + (a.getD (o + 6) 0).toUInt64 * 0x1000000000000 +
    (a.getD (o + 7) 0).toUInt64 * 0x100000000000000

theorem u8_toNat_ofNat64 (x : UInt8) : UInt64.ofNat x.toNat = x.toUInt64 :=
  UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_ofNat', UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by have := x.toNat_lt; omega))

theorem le8W_eq (a : Array UInt8) (o : ℕ) : (le8A a o).toUInt64 = le8W a o := by
  simp only [le8A, le8W, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.toUInt64_eq, UInt64.ofNat_add,
    UInt64.ofNat_mul, u8_toNat_ofNat64]
  simp only [Nat.reducePow, Nat.reduceMul]
  rw [show UInt64.ofNat 1 = 1 from rfl, UInt64.mul_one]
  rfl

/-- `pwOfA` at the base `pb`, in machine words. -/
def pwOfW (pb : ℕ) (a : Array UInt8) (y : ℕ) : Lvm.FK := Lvm.QSig.w64 (le8W a (8 * (y - pb)))

theorem pwOfW_eq (Ti : Ty.TInst6) (a : Array UInt8) : pwOfW (QD.pubBase Ti) a = pwOfA Ti a := by
  funext y
  simp only [pwOfW, pwOfA, le8W_eq]

/-- **`inst6` with the public words off an array** (the header's bytes built once per instance; VS1: in machine
words, the base `QD.pubBase` once per instance). -/
def inst6F (B : TyBase6) (h : staticOk6 B = true) (x : Hdr) : Ty.TyInst6 :=
  let pb := QD.pubBase B.Ti
  { inst6 B h x with pw := pwOfW pb (Lvm6.hdrBytes x).toArray }

theorem inst6F_eq (B : TyBase6) (h : staticOk6 B = true) : inst6F B h = inst6 B h := by
  funext x
  simp only [inst6F, pwOfW_eq, pwOfA_toArray]
  rfl

end Lvm6.Cert
