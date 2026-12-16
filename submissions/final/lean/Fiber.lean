import Mathlib.Tactic
namespace HashBits
-- View a digest as a 256-bit integer. The result transfers through any
-- injection into that space, including a fixed byte-order encoding.
abbrev Word := Fin (2^256)
def keep (b : ℕ) (x : Word) := x.val % 2^b
def discarded (b : ℕ) (hb : b ≤ 256) (x : Word) : Fin (2^(256-b)) :=
  ⟨x.val / 2^b, by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b), ← pow_add, Nat.sub_add_cancel hb]
    exact x.isLt⟩
theorem restore {b : ℕ} (hb : b ≤ 256) {x y : Word}
    (hk : keep b x = keep b y) (hd : discarded b hb x = discarded b hb y) : x = y := by
  have hd' : x.val / 2^b = y.val / 2^b := congrArg Fin.val hd
  unfold keep at hk
  apply Fin.ext
  exact (Nat.mod_add_div x.val (2^b)).symm.trans (by rw [hk,hd',Nat.mod_add_div])
theorem fiber {α : Type} [Fintype α] (e : α ↪ Word) {b : ℕ} (hb : b ≤ 256) (t : ℕ) :
    Fintype.card {x : α // keep b (e x) = t} ≤ 2^(256-b) := by
  let f : {x : α // keep b (e x) = t} → Fin (2^(256-b)) :=
    fun x => discarded b hb (e x.val)
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (e.injective (restore hb (x.property.trans y.property.symm) h))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
#print axioms fiber
end HashBits
