import Subfield32Domain
import Mathlib.Tactic

/- Projection on the coordinate span used by the compact row decoder.
   Columns below are checked against the actual Subfield32 basis. -/
namespace Projection180
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
def project (x : BitVec 64) : BitVec 32 := (x ^^^ (x >>> 32)).setWidth 32
def cols : Array (BitVec 64) := #[
  0x0000000000000001, 0xa9913b44a9913b46, 0xa7e56c5ca7e56c58, 0x53c8d36353c8d36b,
  0xebd8eec5ebd8eed5, 0xe5e4443fe5e4441f, 0x12bb80cb12bb808b, 0xfe1fc5eafe1fc56a,
  0xa2dd1802a2dd1902, 0xada37896ada37a96, 0x51b83deb51b839eb, 0x1ca55a961ca55296,
  0xb162f3e3b162e3e3, 0xffc07bf1ffc05bf1, 0xf608774df608374d, 0x09e1ef0f09e16f0f,
  0xeba9f5f3eba8f5f3, 0xb6b6a7e3b6b4a7e3, 0xeda6a193eda2a193, 0x0550d9dd0558d9dd,
  0xf8de953ef8ce953e, 0xaffcc992afdcc992, 0xe7f6f5f9e7b6f5f9, 0x4916b5af4996b5af,
  0xf7f2aa2af6f2aa2a, 0x4ecd3c244ccd3c24, 0x15cb2ef711cb2ef7, 0x110afc2b190afc2b,
  0xf8d14a73e8d14a73, 0x4138605e6138605e, 0xae0e9286ee0e9286, 0x47b5d901c7b5d901]
def coord (i : ℕ) : BitVec 64 := BitVec.ofNat 64 (Lvm6.Subfield32.coordinates.getD i 0)
def combine (c : ℕ → BitVec 64) (x : BitVec 32) : ℕ → BitVec 64
  | 0 => 0
  | k+1 => let y := combine c x k
           if x.getLsbD k then y ^^^ c k else y
def inverse (x : BitVec 32) := combine (fun i => cols.getD i 0) x 32
def expand (x : BitVec 32) := combine coord x 32

lemma linear (c : ℕ → BitVec 64) (x y : BitVec 32) (n : ℕ) :
    combine c (x ^^^ y) n = combine c x n ^^^ combine c y n := by
  induction n with
  | zero => simp [combine]
  | succ k ih =>
    rw [combine,combine,combine,ih,BitVec.getLsbD_xor]
    cases hx : x.getLsbD k <;> cases hy : y.getLsbD k <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp only [BitVec.getLsbD_xor] <;> generalize (combine c x k).getLsbD i = a <;> generalize (combine c y k).getLsbD i = b <;> generalize (c k).getLsbD i = d <;> cases a <;> cases b <;> cases d <;> rfl

lemma proj_add (x y : BitVec 64) : project (x ^^^ y) = project x ^^^ project y := by
  have hs : (x ^^^ y) >>> 32 = (x >>> 32) ^^^ (y >>> 32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp
  unfold project
  rw [hs]
  simp only [BitVec.setWidth_xor]
  ac_rfl

theorem columns (i : Fin 32) : inverse (project (coord i)) = coord i := by
  have hh : ∀ j : Fin 32, inverse (project (coord j)) = coord j := by decide +kernel
  exact hh i

theorem recover (x : BitVec 32) : inverse (project (expand x)) = expand x := by
  suffices hh : ∀ k ≤ 32, inverse (project (combine coord x k)) = combine coord x k from hh 32 le_rfl
  intro k
  induction k with
  | zero => intro _; change inverse (project 0) = 0; decide +kernel
  | succ k ih =>
    intro h
    rw [combine]
    split
    · rw [proj_add]
      have hadd (a b : BitVec 32) : inverse (a ^^^ b) = inverse a ^^^ inverse b := linear _ _ _ _
      rw [hadd,ih (by omega)]
      exact congrArg (fun w => combine coord x k ^^^ w) (columns ⟨k,by omega⟩)
    · exact ih (by omega)

theorem injective (x y : BitVec 32) (h : project (expand x) = project (expand y)) :
    expand x = expand y := by
  rw [←recover x,←recover y,h]

theorem rateBlocks : (32+7+368)/136 + 1 = 3 ∧ (32+7+464)/136 + 1 = 4 := by decide
#print axioms recover
#print axioms injective
end Projection180
