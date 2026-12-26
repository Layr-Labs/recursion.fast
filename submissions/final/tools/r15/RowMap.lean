/-
Supplemental algebra for the two-half map implementation. Bits in a byte
are numbered from least to most significant, as are bytes in a qword.
Models a single VGF2P8AFFINEQB qword with immediate zero. This is an
identity of functions on bits, independent of any choice of basis. It
does not certify instruction selection, memory safety, or the Rust code.
-/
import Std
namespace RowMap
abbrev I := Fin 8
abbrev Bits := I → Bool
abbrev Word := I → Bits
def rev (j : I) : I := ⟨7 - j.val, by omega⟩

@[simp] theorem rev_rev (j : I) : rev (rev j) = j := by
  apply Fin.ext
  simp only [rev]
  omega

def dot (a b : Bits) : Bool :=
  (a 0 && b 0) ^^ (a 1 && b 1) ^^ (a 2 && b 2) ^^ (a 3 && b 3) ^^
  (a 4 && b 4) ^^ (a 5 && b 5) ^^ (a 6 && b 6) ^^ (a 7 && b 7)

theorem dot_comm (a b : Bits) : dot a b = dot b a := by
  simp only [dot, Bool.and_comm]

def unit (j : I) : Bits := fun i => decide (i = j)
theorem dot_unit (a : Bits) (j : I) : dot a (unit j) = a j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
            j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [dot, unit]

def gfni (x m : Word) : Word := fun j b => dot (m (rev b)) (x j)
def flip (x : Word) : Word := fun j b => x (rev b) (rev j)
-- Little-endian bytes 80,40,20,10,08,04,02,01.
def fixup : Word := fun j => unit (rev j)

theorem recover (x : Word) : gfni fixup x = flip x := by
  funext j b
  exact dot_unit (x (rev b)) (rev j)

theorem exchange (x m : Word) : flip (gfni m x) = gfni x m := by
  funext j b
  simp only [flip, gfni, rev_rev]
  exact dot_comm _ _

def accumulate (f : Word → Word → Word) : List (Word × Word) → Word
  | [] => fun _ _ => false
  | (x,m) :: xs => fun j b => f x m j b ^^ accumulate f xs j b

/-- One final fixup per qword suffices for an arbitrary number of summands. -/
theorem paired_transpose (xs : List (Word × Word)) :
    gfni fixup (accumulate (fun x m => gfni m x) xs) = accumulate gfni xs := by
  rw [recover]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,m⟩ := p
    funext j b
    change (flip (gfni m x) j b ^^ flip (accumulate (fun x m => gfni m x) xs) j b) = _
    rw [exchange, ih]
    rfl
#print axioms paired_transpose
end RowMap
