import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Packed674
variable {F : Type} [Field F]

-- In characteristic two the two differences below are sums.
def low (s : F ≃+* F) (z : F) := -s z / (z - s z)
def high (s : F ≃+* F) (z : F) := 1 / (z - s z)
def tr₂ (s : F ≃+* F) (x : F) := x + s x

theorem quadratic (s : F ≃+* F) (z a b : F) (hz : s (s z) = z)
    (hne : z ≠ s z) (ha : s a = a) (hb : s b = b) :
    tr₂ s (low s z * (a + z*b)) = a ∧ tr₂ s (high s z * (a + z*b)) = b := by
  have h := sub_ne_zero.mpr hne
  have h' := sub_ne_zero.mpr (Ne.symm hne)
  simp only [tr₂, low, high, map_mul, map_add, map_sub, map_neg, map_div₀, map_one, hz, ha, hb]
  constructor <;> field_simp <;> ring

def tr₄ (s : F ≃+* F) (x : F) := x + s x + s (s x) + s (s (s x))

theorem compose_trace (s : F ≃+* F) (u v x : F) (hu : s (s u) = u) :
    tr₄ s (u * v * x) = tr₂ s (u * tr₂ (s.trans s) (v*x)) := by
  simp only [tr₄, tr₂, RingEquiv.trans_apply, map_add, map_mul, hu]
  ring

theorem tower_reconstruction (s : F ≃+* F) (z y a b c d : F)
    (hz : s (s z) = z) (hy : s (s (s (s y))) = y)
    (nz : z ≠ s z) (ny : y ≠ s (s y))
    (ha : s a = a) (hb : s b = b) (hc : s c = c) (hd : s d = d) :
    let t := s.trans s
    let x := a + z*b + y*(c + z*d)
    tr₄ s (low s z * low t y * x) = a ∧
    tr₄ s (high s z * low t y * x) = b ∧
    tr₄ s (low s z * high t y * x) = c ∧
    tr₄ s (high s z * high t y * x) = d := by
  have u : s (s (low s z)) = low s z := by simp [low, hz]
  have v : s (s (high s z)) = high s z := by simp [high, hz]
  have outer := quadratic (s.trans s) y (a + z*b) (c + z*d) hy ny
    (by simp [hz, ha, hb]) (by simp [hz, hc, hd])
  dsimp only
  rw [compose_trace _ _ _ _ u, compose_trace _ _ _ _ v,
      compose_trace _ _ _ _ u, compose_trace _ _ _ _ v, outer.1, outer.2]
  exact ⟨(quadratic s z a b hz nz ha hb).1, (quadratic s z a b hz nz ha hb).2,
         quadratic s z c d hz nz hc hd⟩
end Packed674
