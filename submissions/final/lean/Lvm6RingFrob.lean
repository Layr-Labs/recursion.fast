import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination
namespace Lvm6.Ring
open Finset
section
variable {R : Type*} [CommRing R]
def frobPsi {m : ℕ} (g : Fin m → R) (a : R) : R := ∑ b : Fin m, g b * a ^ 2 ^ (b : ℕ)
def frobPhi (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) : R :=
  ∑ p : Fin n, f p * frobPsi g a ^ 2 ^ (s * p)
def frobPair {ι : Type*} (S : Finset ι) (w δ : ι → R) (k : ℕ) : R :=
  ∑ i ∈ S, w i * δ i ^ 2 ^ k
variable [CharP R 2]
theorem frobPsi_add {m : ℕ} (g : Fin m → R) (a b : R) :
    frobPsi g (a + b) = frobPsi g a + frobPsi g b := by
  simp only [frobPsi, add_pow_char_pow, mul_add, Finset.sum_add_distrib]
theorem frobPhi_add (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a b : R) :
    frobPhi s f g (a + b) = frobPhi s f g a + frobPhi s f g b := by
  simp only [frobPhi, frobPsi_add, add_pow_char_pow, mul_add, Finset.sum_add_distrib]
theorem frobPhi_zero (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) :
    frobPhi s f g 0 = 0 := by
  have h := frobPhi_add s f g 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h
def frobPhiHom (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) : R →+ R where
  toFun := frobPhi s f g
  map_zero' := frobPhi_zero s f g
  map_add' := frobPhi_add s f g
theorem frobPhi_sub (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a b : R) :
    frobPhi s f g (a - b) = frobPhi s f g a - frobPhi s f g b :=
  map_sub (frobPhiHom s f g) a b
theorem frobPhi_sum (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) {ι : Type*}
    (S : Finset ι) (a : ι → R) :
    frobPhi s f g (∑ i ∈ S, a i) = ∑ i ∈ S, frobPhi s f g (a i) :=
  map_sum (frobPhiHom s f g) a S
theorem frobPsi_pow {m : ℕ} (g : Fin m → R) (a : R) (t : ℕ) :
    frobPsi g a ^ 2 ^ t = ∑ b : Fin m, g b ^ 2 ^ t * a ^ 2 ^ (t + (b : ℕ)) := by
  rw [frobPsi, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_comm (b : ℕ) t]
theorem frobPhi_eq_sum (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) :
    frobPhi s f g a =
      ∑ p : Fin n, ∑ b : Fin m, f p * g b ^ 2 ^ (s * p) * a ^ 2 ^ (s * p + (b : ℕ)) := by
  simp only [frobPhi, frobPsi_pow, Finset.mul_sum, mul_assoc]
theorem sum_frobPhi (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) {ι : Type*}
    (S : Finset ι) (w δ : ι → R) :
    ∑ i ∈ S, w i * frobPhi s f g (δ i) =
      ∑ p : Fin n, f p * ∑ b : Fin m, g b ^ 2 ^ (s * p) * frobPair S w δ (s * p + b) := by
  simp only [frobPhi_eq_sum, frobPair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring
end
section Count
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem card_linear_zero_le {m : ℕ} {c : Fin m → F} (hc : c ≠ 0) :
    #{h : Fin m → F | ∑ b, h b * c b = 0} ≤ Fintype.card F ^ (m - 1) := by
  classical
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hc
  refine (Finset.card_le_card_of_injOn (fun (h : Fin m → F) (b : {b // b ≠ b₀}) ↦ h b)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans ?_
  · intro h₁ hh₁ h₂ hh₂ he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh₁ hh₂
    funext b
    by_cases hb : b = b₀
    · subst hb
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hh₁ hh₂
      have hrest : ∑ x ∈ Finset.univ.erase b, h₁ x * c x = ∑ x ∈ Finset.univ.erase b, h₂ x * c x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx' : x ≠ b := (Finset.mem_erase.mp hx).1
          rw [show h₁ x = h₂ x from congrFun he ⟨x, hx'⟩]
      have h' : h₁ b * c b = h₂ b * c b := by linear_combination hh₁ - hh₂ - hrest
      exact mul_right_cancel₀ hb₀ h'
    · exact congrFun he ⟨b, hb⟩
  · rw [Finset.card_univ, Fintype.card_fun]
    refine Nat.pow_le_pow_right Fintype.card_pos (le_of_eq ?_)
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
theorem card_frob_linear_zero_le [CharP F 2] {m : ℕ} (t : ℕ) {c : Fin m → F} (hc : c ≠ 0) :
    #{g : Fin m → F | ∑ b, g b ^ 2 ^ t * c b = 0} ≤ Fintype.card F ^ (m - 1) := by
  refine (Finset.card_le_card_of_injOn (fun g b ↦ g b ^ 2 ^ t) ?_ ?_).trans
    (card_linear_zero_le hc)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    exact hg
  · intro g₁ _ g₂ _ h
    funext b
    exact iterateFrobenius_inj F 2 t (congrFun h b)
private theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    #{x : α × β | P x.1 x.2} = ∑ b : β, #{a : α | P a b} := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.card_filter]
theorem card_frobPhi_zero_le [CharP F 2] {ι : Type*} (S : Finset ι) (w δ : ι → F) (s : ℕ)
    {n m : ℕ} (h : ∃ p : Fin n, ∃ b : Fin m, frobPair S w δ (s * p + b) ≠ 0) :
    #{fg : (Fin n → F) × (Fin m → F) | ∑ i ∈ S, w i * frobPhi s fg.1 fg.2 (δ i) = 0} ≤
      2 * Fintype.card F ^ (n + m - 1) := by
  obtain ⟨p₀, b₀, hne⟩ := h
  let M : (Fin m → F) → Fin n → F := fun g p ↦
    ∑ b : Fin m, g b ^ 2 ^ (s * p) * frobPair S w δ (s * p + b)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; exact p₀.elim0
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; exact b₀.elim0
  have hf : ∀ g : Fin m → F, #{f : Fin n → F | ∑ p, f p * M g p = 0} ≤
      Fintype.card F ^ (n - 1) + (if M g p₀ = 0 then Fintype.card F ^ n else 0) := by
    intro g
    by_cases h0 : M g p₀ = 0
    · simp only [h0, ↓reduceIte]
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.le_add_left _ _
    · simp only [h0, ↓reduceIte, add_zero]
      exact card_linear_zero_le fun hM ↦ h0 (congrFun hM p₀)
  have hg : #{g : Fin m → F | M g p₀ = 0} ≤ Fintype.card F ^ (m - 1) :=
    card_frob_linear_zero_le (s * p₀) fun hc ↦ hne (congrFun hc b₀)
  have hset : (Finset.univ.filter fun fg : (Fin n → F) × (Fin m → F) ↦
      ∑ i ∈ S, w i * frobPhi s fg.1 fg.2 (δ i) = 0) =
      Finset.univ.filter fun fg : (Fin n → F) × (Fin m → F) ↦ ∑ p, fg.1 p * M fg.2 p = 0 :=
    Finset.filter_congr fun fg _ ↦ by rw [sum_frobPhi s fg.1 fg.2 S w δ]
  have hsplit : #{fg : (Fin n → F) × (Fin m → F) | ∑ p, fg.1 p * M fg.2 p = 0} =
      ∑ g : Fin m → F, #{f : Fin n → F | ∑ p, f p * M g p = 0} :=
    card_filter_prod (fun (f : Fin n → F) (g : Fin m → F) ↦ ∑ p, f p * M g p = 0)
  have hite : ∑ g : Fin m → F, (if M g p₀ = 0 then Fintype.card F ^ n else 0) =
      #{g : Fin m → F | M g p₀ = 0} * Fintype.card F ^ n := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hconst : ∑ _g : Fin m → F, Fintype.card F ^ (n - 1) =
      Fintype.card F ^ m * Fintype.card F ^ (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [hset, hsplit]
  refine (Finset.sum_le_sum fun g _ ↦ hf g).trans ?_
  rw [Finset.sum_add_distrib, hite, hconst]
  calc Fintype.card F ^ m * Fintype.card F ^ (n - 1) + #{g : Fin m → F | M g p₀ = 0} *
        Fintype.card F ^ n
      ≤ Fintype.card F ^ m * Fintype.card F ^ (n - 1) + Fintype.card F ^ (m - 1) *
        Fintype.card F ^ n := Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _
    _ = 2 * Fintype.card F ^ (n + m - 1) := by
        rw [← pow_add, ← pow_add, two_mul]
        congr 2 <;> omega
end Count
end Lvm6.Ring
