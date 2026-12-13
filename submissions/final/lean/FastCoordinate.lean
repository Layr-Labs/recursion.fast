import Subfield32Domain
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false
namespace Lvm6.Subfield32.FastCoordinate
private def piece (x : BitVec 32) (s : Nat) : BitVec 8 := x.extractLsb' s 8
private def spread (b : BitVec 8) (s : Nat) : BitVec 32 := b.zeroExtend 32 <<< s
private theorem parts (x : BitVec 32) : x =
    spread (piece x 0) 0 ^^^ spread (piece x 8) 8 ^^^ spread (piece x 16) 16 ^^^ spread (piece x 24) 24 := by
  unfold spread piece
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp
private def table (s : Nat) : Array Nat := Array.ofFn fun i : Fin 256 => encode (spread (BitVec.ofNat 8 i.val) s).toNat
private def table0 := table 0
private def table8 := table 8
private def table16 := table 16
private def table24 := table 24
private def get (a : Array Nat) (b : BitVec 8) := a[b.toNat]?.getD 0
private theorem get_table (s : Nat) (b : BitVec 8) : get (table s) b = encode (spread b s).toNat := by
  simp [get, table,b.isLt]
private def lookup32 (x : BitVec 32) : Nat :=
  get table0 (piece x 0) ^^^ get table8 (piece x 8) ^^^ get table16 (piece x 16) ^^^ get table24 (piece x 24)
private theorem encode_xor (a b : Nat) : encode (a ^^^ b) = encode a ^^^ encode b := change_xor gates a b
private theorem lookup32_eq (x : BitVec 32) : lookup32 x = encode x.toNat := by
  simp only [lookup32,table0,table8,table16,table24,get_table,← encode_xor]
  have h := congrArg BitVec.toNat (parts x)
  simp only [BitVec.toNat_xor] at h
  exact congrArg encode h.symm

def fast (n : Nat) : Nat := if n < 2^32 then lookup32 (BitVec.ofNat 32 n) else encode n

theorem fast_eq (n : Nat) : fast n = encode n := by
  unfold fast
  split
  next h => simp only [lookup32_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  next => rfl
end Lvm6.Subfield32.FastCoordinate
