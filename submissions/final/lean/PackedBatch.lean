import PackedTower
import PackedBundle0301
import PackedBundle0059

namespace Packed674
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.Tower32 Finset
noncomputable section

def inferred {F : Type} [Field F] (s : F ≃+* F) (t a b c : F) : Fin 4 → F :=
  ![t + s (a + s (b + s c)), a, b, c]

theorem reconstruct {F : Type} [Field F] [CharP F 2] (s : F ≃+* F) (t a b c : F) :
    (∑ k, powers s k (inferred s t a b c k)) = t := by
  rw [Fin.sum_univ_four]
  change t + s (a + s (b + s c)) + s a + s (s b) + s (s (s c)) = t
  rw [map_add, map_add, map_add]
  have h := CharTwo.add_self_eq_zero (s a + s (s b) + s (s (s c)))
  linear_combination h

private theorem batch_bound_of_ne {ι : Type} [Fintype ι]
    (s : E2 ≃+* E2) (w : ι → Fin 4 → E2) (z : ι → E2)
    (t a b c : E2) (h : t ≠ ∑ k, powers s k (∑ j, w j k * z j)) :
    (univ.filter fun r : E2 =>
      (∑ k, inferred s t a b c k * r ^ k.val) =
      ∑ j, (∑ k : Fin 4, r ^ k.val * w j k) * z j).card ≤ 3 := by
  let v := fun k => ∑ j, w j k * z j
  have hn : inferred s t a b c ≠ v := by
    intro he
    apply h
    exact (reconstruct s t a b c).symm.trans (by rw [he])
  have hc := LeanVM.Protocol.Whir.card_polyEval_eq_le (d := 3) _ _ hn
  simp_rw [batch w z]
  simpa only [v, mul_comm] using hc

theorem packed_batch_bound (q : Addr → K) (hq : ∀ i, q i ∈ Lvm6.Subfield32.low)
    (w : Addr → E2) (t a b c : E2) (h : t ≠ ∑ i, w i * Lvm6.Ring.ofK2 (q i)) :
    (univ.filter fun r : E2 =>
      (∑ k, inferred sigma t a b c k * r ^ k.val) =
      ∑ j, (∑ k : Fin 4, r ^ k.val * column w j k) * pack q j).card ≤ 3 := by
  exact batch_bound_of_ne sigma (column w) (pack q) t a b c
    (fun e => h (e.trans (packed_functional q hq w).symm))

theorem twist_correct (x : FE2) : FE2.toE2 (twist32 x) = sigma (FE2.toE2 x) := by
  exact toE2_frobFE2 32 x

theorem initial_correct (t a b c r : FE2) :
    FE2.toE2 (initialTarget t #[a,b,c] r) =
    ∑ k, inferred sigma t.toE2 a.toE2 b.toE2 c.toE2 k * r.toE2 ^ k.val := by
  rw [Fin.sum_univ_four]
  simp only [initialTarget,FE2.toE2_add,twist_correct,FE2.fe2_mul_eq]
  change t.toE2 + sigma (a.toE2 + sigma (b.toE2 + sigma c.toE2)) +
    r.toE2 * (a.toE2 + r.toE2 * (b.toE2 + r.toE2 * c.toE2)) = (t.toE2 + sigma (a.toE2 + sigma (b.toE2 + sigma c.toE2))) * r.toE2 ^ 0 +
    a.toE2 * r.toE2 ^ 1 + b.toE2 * r.toE2 ^ 2 + c.toE2 * r.toE2 ^ 3
  ring

end
end Packed674
