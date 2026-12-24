import Init

/- Standalone arithmetic facts for the 256-page terminal experiment. -/
namespace SparsePages

def packed (p : Nat) : Nat :=
  if p < 94 then p else
  if p < 96 then p + 98 else
  if p < 169 then p else
  if p < 170 then 194 else
  if p < 181 then p - 1 else
  if p < 232 then p + 14 else
  if p < 241 then p - 52 else
  if p < 248 then p + 5 else
  if p < 251 then p - 59 else
  if p < 254 then p + 2 else p - 160

def unpacked (p : Nat) : Nat :=
  if p < 94 then p else
  if p < 96 then p + 160 else
  if p < 169 then p else
  if p < 180 then p + 1 else
  if p < 189 then p + 52 else
  if p < 192 then p + 59 else
  if p < 194 then p - 98 else
  if p < 195 then 169 else
  if p < 246 then p - 14 else
  if p < 253 then p - 5 else p - 2

def transpose (p : Nat) : Nat :=
  p % 16 + (p / 64 % 4) * 16 + (p / 16 % 4) * 64

def dst (p : Nat) := transpose (packed p)
def src (p : Nat) := unpacked (transpose p)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem pages : ∀ i : Fin 256,
    dst i.val < 256 ∧ src i.val < 256 ∧
    src (dst i.val) = i.val ∧ dst (src i.val) = i.val ∧
    (dst i.val % 64 ≥ 48 ↔ packed i.val ≥ 192) := by
  decide +kernel

/-- All offsets inside a page stay unchanged, including subfield limbs. -/
def move (m : Nat → Nat) (stride i : Nat) := m (i / stride) * stride + i % stride

theorem restore (s i : Nat) (hs : 0 < s) (hi : i < 256 * s) :
    move src s (move dst s i) = i := by
  have hp := (pages ⟨i / s, (Nat.div_lt_iff_lt_mul hs).mpr hi⟩).2.2.1
  change src (dst (i / s)) = i / s at hp
  unfold move
  rw [Nat.mul_comm (dst (i / s)) s, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt i hs), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_mod, hp, Nat.div_add_mod']

/-- The bridge reads four limbs per coefficient after rotating six bits.
    Every limb read by the last four columns comes from an unused old page
    provided only that the declared live pages fit in the compact prefix. -/
theorem trailing (i j : Nat) (hi : i < 524288) (hj : j < 4)
    (last : i % 16 ≥ 12) :
    let k := 4 * (i % 64 * 8192 + i / 64) + j
    packed (src (k / 8192)) ≥ 192 := by
  intro k
  have hp : k / 8192 < 256 := by unfold k; omega
  have h := pages ⟨k / 8192, hp⟩
  have hb : src (k / 8192) < 256 := h.2.1
  have he : dst (src (k / 8192)) = k / 8192 := h.2.2.2.1
  apply (pages ⟨src (k / 8192), hb⟩).2.2.2.2.mp
  change dst (src (k / 8192)) % 64 ≥ 48
  rw [he]
  have hex : k / 8192 = 4 * (i % 64) + (4 * (i / 64) + j) / 8192 := by
    unfold k
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,
      Nat.mul_comm (4 * (i % 64)) 8192, Nat.mul_add_div (by decide : 0 < 8192)]
  have heq : i % 64 = 16 * (i % 64 / 16) + i % 16 := by
    have hh := Nat.div_add_mod (i % 64) 16
    rw [Nat.mod_mod_of_dvd i (by decide : 16 ∣ 64)] at hh
    exact hh.symm
  rw [hex, heq, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.mul_add_mod]
  have hsmall : 4 * (i % 16) + (4 * (i / 64) + j) / 8192 < 64 := by omega
  rw [Nat.mod_eq_of_lt hsmall]
  omega

end SparsePages
