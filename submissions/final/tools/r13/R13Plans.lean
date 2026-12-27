/-
  Algebra and indexing of the four-block R13 plans. These auxiliary facts
  are independent of the protocol certificate. They model byte matrices
  and integer addresses. They do not certify machine instructions.
-/
import Std
namespace R13Plans

abbrev Bit := Fin 8
abbrev Byte := Bit → Bool
abbrev Matrix := Bit → Byte

def rev (i : Bit) : Bit := ⟨7 - i.val, by omega⟩
theorem twice (i : Bit) : rev (rev i) = i := by
  apply Fin.ext
  simp [rev]
  omega

local infixl:60 " ⊕ᵇ " => Bool.xor

def dot (x y : Byte) : Bool :=
  (x 0 && y 0) ⊕ᵇ (x 1 && y 1) ⊕ᵇ (x 2 && y 2) ⊕ᵇ (x 3 && y 3) ⊕ᵇ
  (x 4 && y 4) ⊕ᵇ (x 5 && y 5) ⊕ᵇ (x 6 && y 6) ⊕ᵇ (x 7 && y 7)

theorem dot_comm (x y : Byte) : dot x y = dot y x := by
  unfold dot
  simp only [Bool.and_comm]

def unit (k : Bit) : Byte := fun j => decide (j = k)

theorem dot_unit (x : Byte) (k : Bit) : dot (unit k) x = x k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    decide +revert
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [dot, unit]

/-- Low byte first. The bytes in 0x0102040810204080 are descending basis vectors. -/
def columns : Matrix := fun r => unit (rev r)

/-- Zero-bias GFNI affine operation on one quadword. -/
def affine (x m : Matrix) : Matrix := fun r j => dot (x r) (m (rev j))

/-- Apply a fixed linear map to each byte. This includes multiplication
    by a fixed GF(256) scalar in the polynomial basis. -/
def applyLinear (scale x : Matrix) : Matrix := fun r j => dot (x r) (scale j)

theorem transpose (x : Matrix) (r j : Bit) :
    affine columns x r j = x (rev j) (rev r) := dot_unit _ _

theorem row (s : Matrix) (r : Bit) :
    affine columns (applyLinear s columns) r = s (rev r) := by
  funext j
  rw [transpose]
  simp only [applyLinear, columns, twice, dot_unit]

/-- Store one multiplication matrix and combine it with either of the
    fixed image tables at use time. Both resulting maps equal the old ones. -/
theorem compact (s images : Matrix) :
    affine (affine columns (applyLinear s columns)) images =
      affine columns (applyLinear s images) := by
  funext r j
  rw [transpose]
  change dot (affine columns (applyLinear s columns) r) (images (rev j)) = _
  rw [row]
  exact dot_comm _ _

/-- For each row, tile t has eight forward and three reverse-pass plans. -/
def slot (t g : Nat) : Nat :=
  if g < 8 then t * 8 + g else 128 + 3 * (15 - t) + (g - 8)

def tile (i : Nat) : Nat := if i < 128 then i / 8 else 15 - (i - 128) / 3
def which (i : Nat) : Nat := if i < 128 then i % 8 else 8 + (i - 128) % 3

theorem forward (t g : Nat) (ht : t < 16) (hg : g < 11) :
    slot t g < 176 ∧ tile (slot t g) = t ∧ which (slot t g) = g := by
  unfold tile which slot
  split <;> split <;> omega

theorem inverse (i : Nat) (hi : i < 176) :
    tile i < 16 ∧ which i < 11 ∧ slot (tile i) (which i) = i := by
  unfold slot tile which
  split <;> split <;> omega

theorem offset (r z : Nat) (hr : r < 5) (hz : z < 64) :
    176*r + slot (z/4) (2*(z%4)) = 176*r + 2*z ∧
    176*r + 2*z + 1 < 880 := by
  unfold slot
  split <;> omega

theorem stripes (strip lane : Nat) (hs : strip < 55) (hl : lane < 16) :
    let r := strip / 11
    let i := (strip % 11) * 16 + lane
    r < 5 ∧ i < 176 ∧ 176 * r + i = 16 * strip + lane ∧ 16 * strip + lane < 880 := by
  dsimp
  omega

def point (m k : Nat) := if m < 2 then 8 * m + k else 16 + 2 * (m - 2) + k / 4
def plane (g : Nat) := if g < 8 then g % 2 else g - 6
def depth (t g k : Nat) := 4 * (t % 2) + if plane g < 2 then g / 2 else k % 4

theorem pick (t g k : Nat) (_ht : t < 16) (hg : g < 11) (hk : k < 8) :
    let m := plane g
    let j := point m k
    j < 22 ∧ j / 8 = min m 2 ∧ 8 * (j % 8) + depth t g k < 64 := by
  dsimp only [plane, point, depth]
  split <;> split <;> omega

#print axioms compact
#print axioms forward
#print axioms inverse
#print axioms pick
end R13Plans
