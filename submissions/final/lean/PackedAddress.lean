import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Packed674
open Finset

private theorem splitRadix (a b n : Nat) (h : b < n) :
    (n*a+b)/n = a ∧ (n*a+b)%n = b := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < n),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- Each packed coefficient owns four consecutive q32 addresses.
    Rotate the six highest physical bits into the first six fold variables. -/
def address : Fin 524288 × Fin 4 ≃ Fin 2097152 where
  toFun p := ⟨4 * (8192 * (p.1.val % 64) + p.1.val / 64) + p.2.val, by omega⟩
  invFun j := (⟨64 * (j.val / 4 % 8192) + j.val / 4 / 8192, by omega⟩, ⟨j.val % 4, by omega⟩)
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · simp only [(splitRadix _ k 4 hk).1,
        (splitRadix _ (i/64) 8192 (by omega)).1, (splitRadix _ (i/64) 8192 (by omega)).2]
      omega
    · exact (splitRadix _ k 4 hk).2
  right_inv := by
    intro j
    apply Fin.ext
    dsimp
    have h := splitRadix (j.val / 4 % 8192) (j.val / 4 / 8192) 64 (by omega)
    rw [h.1,h.2, Nat.div_add_mod, Nat.div_add_mod]

theorem last_seven (i : Fin 524288) (k : Fin 4) :
    (address (i,k)).val / 256 % 128 = i.val / 4096 := by
  change (4 * (8192 * (i.val % 64) + i.val / 64) + k.val) / 256 % 128 = _
  rw [show 256 = 4*64 from rfl, ← Nat.div_div_eq_div_mul, (splitRadix _ _ _ k.isLt).1,
    show 8192 * (i.val % 64) + i.val / 64 = i.val / 64 + 64 * (128 * (i.val % 64)) by omega,
    Nat.add_mul_div_left _ _ (by decide : 0 < 64), Nat.add_mul_mod_self_left,
    Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (by omega)]

theorem address_sum {F : Type} [AddCommMonoid F] (f : Fin 2097152 → F) :
    (∑ j, f j) = ∑ i, ∑ k, f (address (i,k)) := by
  rw [← Fintype.sum_equiv address (fun p => f (address p)) f (fun _ => rfl),
      Fintype.sum_prod_type]

end Packed674
