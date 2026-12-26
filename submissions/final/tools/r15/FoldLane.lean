/-
A supplemental identity for the last shifts of a row fold. Treat the
existing lane multiplier as an arbitrary function of the complete word.
The proof only concerns reassociating XOR and a logical right shift on
independent 128-bit lanes. No property of the multiplier is required.
-/
import Std
namespace FoldLane
abbrev Lane := BitVec 128

def high (x : Lane) : Lane := x >>> 64

def original (mul : Lane → Lane) (a mid c r3 : Lane) : Lane × Lane :=
  let w2 := high mid ^^^ c ^^^ high r3
  let r2 := mul w2
  (a ^^^ r2, (high a ^^^ mid ^^^ r3) ^^^ high r2)

def fused (mul : Lane → Lane) (a mid c r3 : Lane) : Lane × Lane :=
  let t := mid ^^^ r3
  let r2 := mul (high t ^^^ c)
  let out0 := a ^^^ r2
  (out0, high out0 ^^^ t)

/-- The full-word outputs agree, so extracting either half also agrees. -/
theorem shift_after_xor (mul : Lane → Lane) (a mid c r3 : Lane) :
    fused mul a mid c r3 = original mul a mid c r3 := by
  have ex (x y z : Lane) : (x ^^^ y) ^^^ z = (x ^^^ z) ^^^ y := by
    rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm y z]
  simp only [fused, original, high, BitVec.ushiftRight_xor_distrib]
  rw [ex (mid >>> 64) (r3 >>> 64) c]
  congr 1
  rw [ex (a >>> 64) _ (mid ^^^ r3), ← BitVec.xor_assoc]
#print axioms shift_after_xor
end FoldLane
