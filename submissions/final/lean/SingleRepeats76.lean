import PackedBundle0308
import Mathlib.Data.Fintype.Perm
namespace Packed674.SinglePrice
open Lvm6.Balanced
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 2048
theorem permuted_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r * r.factorial ≤
      (n*n) ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Repeats r w}
  have hw (w : Bad) := w.property
  unfold Repeats at hw
  choose a b hi he using hw
  let enc : (Bad × (Fin r → S)) × Equiv.Perm (Fin r) →
      (Fin r → Fin n × Fin n) × (Fin n → S) :=
    fun p => (fun i => (a p.1.1 (p.2 i), b p.1.1 (p.2 i)),
      overwrite (a p.1.1 ∘ p.2) p.1.1.val p.1.2)
  have hinj : Function.Injective enc := by
    rintro ⟨⟨w,v⟩,s⟩ ⟨⟨w',v'⟩,s'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    have ha : a w ∘ s = a w' ∘ s' := funext fun i => congrArg Prod.fst (congrFun h.1 i)
    have hb : b w ∘ s = b w' ∘ s' := funext fun i => congrArg Prod.snd (congrFun h.1 i)
    have he' : ∀ i, (b w' ∘ s') i < (a w' ∘ s') i ∧
        w'.val ((a w' ∘ s') i) = w'.val ((b w' ∘ s') i) := fun i => he w' (s' i)
    have eq := h.2
    rw [← ha,← hb] at he'
    rw [← ha] at eq
    obtain ⟨e₁,e₂⟩ := recover ((hi w).comp s.injective) (b := b w ∘ s)
      (w := w.val) (fun i => he w (s i)) he' eq
    have ew : w = w' := Subtype.ext e₁
    subst w'
    have es : s = s' := Equiv.ext fun i => hi w (congrFun ha i)
    exact Prod.ext (Prod.ext rfl e₂) es
  simpa only [Bad,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin] using
    Fintype.card_le_of_injective enc hinj
theorem repeat_scale (n : Nat) (hn : n ≤ 2^25) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats 16 w} * 2^264 ≤ Fintype.card S ^ n := by
  have cap : 2^264 * (2^25 * 2^25)^16 ≤ Fintype.card S ^ 16 * Nat.factorial 16 := by
    rw [hs]
    decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show (0:Nat) < (2^25 * 2^25)^16 by positivity)
  rw [Nat.mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ cap) ?_
  rw [← Nat.mul_assoc,Nat.mul_comm (Fintype.card S ^ n)]
  exact (permuted_count n 16 S).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul hn hn) 16))
end Packed674.SinglePrice
