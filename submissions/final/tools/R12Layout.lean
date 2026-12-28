/-
  Independent address and bit identities used by the R12 microkernels.
  The competition certificate is the unchanged RecursionFast.Challenge.certified.
  These lemmas cover index arithmetic and selected XOR identities only.
-/
import Std

namespace R12Layout

/-- Address in 64-byte vectors of a staged column and lane byte. -/
def line (c a : Nat) : Nat :=
  1600 * (c / 8) + 800 * (c % 2) + 50 * (4 * (a / 50) + (c % 8) / 2) + a % 50

def column (l : Nat) : Nat := 8 * (l / 1600) + 2 * ((l / 50) % 4) + (l / 800) % 2
def lane (l : Nat) : Nat := 50 * ((l / 200) % 4) + l % 50

theorem forward (c a : Nat) (hc : c < 24) (ha : a < 200) :
    line c a < 4800 ∧ column (line c a) = c ∧ lane (line c a) = a := by
  have q₁ : line c a / 1600 = c / 8 := by unfold line; omega
  have q₂ : line c a / 800 = 2*(c/8) + c%2 := by unfold line; omega
  have q₃ : line c a / 200 = 8*(c/8) + 4*(c%2) + a/50 := by unfold line; omega
  have q₄ : line c a / 50 = 32*(c/8) + 16*(c%2) + 4*(a/50) + (c%8)/2 := by unfold line; omega
  have r : line c a % 50 = a % 50 := by unfold line; omega
  have h : line c a < 4800 := by omega
  refine ⟨h, ?_, ?_⟩
  · unfold column
    have hx : (c%8)/2 = c/2 - 4*(c/8) := by omega
    have hrem : (32*(c/8) + 16*(c%2) + 4*(a/50) + (c%8)/2) % 4 = (c%8)/2 := by omega
    have hp : (2*(c/8)+c%2)%2 = c%2 := by omega
    rw [q₁, q₂, q₄, hrem, hp]
    omega
  · unfold lane
    rw [q₃, r]
    omega

theorem backward (l : Nat) (h : l < 4800) :
    column l < 24 ∧ lane l < 200 ∧ line (column l) (lane l) = l := by
  have c₁ : column l / 8 = l / 1600 := by unfold column; omega
  have c₂ : column l % 2 = (l / 800) % 2 := by unfold column; omega
  have c₃ : (column l % 8) / 2 = (l / 50) % 4 := by
    unfold column at c₁ ⊢
    omega
  have a₁ : lane l / 50 = (l / 200) % 4 := by unfold lane; omega
  have a₂ : lane l % 50 = l % 50 := by unfold lane; omega
  have d : l / 800 / 2 = l / 1600 := by omega
  have e : l / 200 / 4 = l / 800 := by omega
  have f : l / 50 / 4 = l / 200 := by omega
  refine ⟨by omega, by omega, ?_⟩
  unfold line
  rw [c₁, c₂, c₃, a₁, a₂]
  omega

theorem unique (c a d b : Nat) (hc : c < 24) (ha : a < 200) (hd : d < 24) (hb : b < 200)
    (h : line c a = line d b) : c = d ∧ a = b := by
  obtain ⟨_, h₁, h₂⟩ := forward c a hc ha
  obtain ⟨_, h₃, h₄⟩ := forward d b hd hb
  rw [h] at h₁ h₂
  exact ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩

theorem strip (c y x : Nat) (hc : c < 24) (hy : y < 40) (hx : x < 5) :
    line c (5*y) + x = line c (5*y+x) ∧ line c (5*y) + x < 4800 := by
  have h : line c (5*y) + x = line c (5*y+x) := by
    unfold line
    omega
  exact ⟨h, h.symm ▸ (forward c (5*y+x) hc (by omega)).1⟩

/-- One strip issues four groups of ten hints, each for one eight-word vector. -/
def hint (y j x k : Nat) : Nat :=
  320*((y+2)/8) + 8*((y+2)%8) + 64*x + 2*j+k

theorem hintBounds (y j x k : Nat)
    (hy : y+2 < 40) (hj : j < 4) (hx : x < 5) (hk : k < 2) :
    8 * hint y j x k + 8 ≤ 1600 * 8 := by
  unfold hint
  omega

theorem skipBounds (r z x : Nat) (hr : r < 5) (hz : z+1 < 64) (hx : x < 5) :
    8 * (64*(5*r+x) + z + 1) + 8 ≤ 1600 * 8 := by omega

/-- Recover the original (pack, coefficient bit) from the early transpose. -/
def pack (p k m : Nat) : Nat := 8*m + 2*(p%4) + k/8
def coeff (p k : Nat) : Nat := 8*(p/4) + k%8
def slotP (q i : Nat) : Nat := 4*(i/8) + (q%8)/2
def slotK (q i : Nat) : Nat := 8*(q%2) + i%8

theorem unstage (p k m : Nat) (hp : p < 24) (hk : k < 16) (hm : m < 4) :
    let q := pack p k m
    let i := coeff p k
    q < 32 ∧ i < 48 ∧ slotP q i = p ∧ slotK q i = k ∧ q/8 = m := by
  dsimp [pack, coeff, slotP, slotK]
  omega

theorem restage (q i : Nat) (hq : q < 32) (hi : i < 48) :
    slotP q i < 24 ∧ slotK q i < 16 ∧ q/8 < 4 ∧
    pack (slotP q i) (slotK q i) (q/8) = q ∧ coeff (slotP q i) (slotK q i) = i := by
  unfold pack coeff slotP slotK
  omega

/-- Applied independently to each bit of the factor vectors. -/
theorem fourFactor : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) ^^ (b ^^ d) = (a ^^ c) := by decide

theorem theta : ∀ x a b : Bool, (x ^^ (a ^^ b)) = ((x ^^ a) ^^ b) := by decide

/-- After clearing an input bit, XOR of the nonce bit overwrites it. -/
theorem replaceLane : ∀ old value : Bool, (old ^^ old) ^^ value = value := by decide

#print axioms replaceLane
#print axioms unique
#print axioms backward
#print axioms strip
#print axioms hintBounds
#print axioms skipBounds
#print axioms unstage
#print axioms restage
#print axioms fourFactor
#print axioms theta

end R12Layout
