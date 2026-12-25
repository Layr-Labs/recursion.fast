-- New for H6 (shape B): the two-half sponge link restricts to each half. Half `t` of the κ_s = 14 batch (rows
-- `x + 8192·t`) with continuation rows `rows ∪ (rows + 8192)` (`rows ⊆ [1, 8192)`) and the messages `msgH 13 10`
-- is a κ_s = 13 sponge link with P17's message split `ksMsg 7168` on child `t`'s stream and `X`'s rows `+ 1024·t`:
-- the form `NodeFacts6` asks of a node's sponge (`Lvm.KG.SpongeLink 13 (rowsBK2 B 7567 8032) …`).
import Lvm6KsHLink
import LvmKeccakCaller

/-!
# The sponge link of a half (`spongeLink_half`)

* `rowsH rows = rows ++ rows.map (· + 2^hh)`: the continuation rows of both halves.
* `ksHalf hh t ks`: half `t`'s `KS` table at `2^hh` rows (`KS` word `x + 2^(hh+1)·l` of row `x + 2^hh·t`);
  `yHalf`, `xHalf`: `Y`'s rows and `X`'s rows of half `t`.
* **`spongeLink_half`**: `SpongeLink (hh+1) (rowsH rows) ks Y (msgH hh xl M X)` gives, for `t < 2`,
  `SpongeLink hh rows (ksHalf hh t ks) (yHalf hh t Y) (ksMsg (ksSplitN hh xl) (M t) (xHalf xl t X))`.
-/

set_option autoImplicit false

namespace Lvm6.KsH

open LeanVM.Parameters
open Lvm.KG (SpongeLink ksMsg ksSplitN)

/-- The continuation rows of both halves. -/
def rowsH (hh : ℕ) (rows : List ℕ) : List ℕ := rows ++ rows.map (· + 2 ^ hh)

/-- Half `t`'s `KS` table on `2^hh` rows: word `x + 2^hh·l` is the batch's word `x + 2^hh·t + 2^(hh+1)·l`. -/
def ksHalf (hh t : ℕ) (ks : ℕ → K) (w : ℕ) : K := ks (w % 2 ^ hh + 2 ^ hh * t + 2 ^ (hh + 1) * (w / 2 ^ hh))

/-- Half `t`'s `Y` rows. -/
def yHalf (hh t : ℕ) (Y : ℕ → ℕ → K) (i l : ℕ) : K := Y (i + 2 ^ hh * t) l

/-- Half `t`'s `X` rows (`X`'s row `j + 2^xl·t`). -/
def xHalf (xl t : ℕ) (X : ℕ → ℕ → K) (j l : ℕ) : K := X (j + 2 ^ xl * t) l

theorem mem_rowsH {hh : ℕ} {rows : List ℕ} (hr : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ hh) {t i : ℕ} (ht : t < 2)
    (hi : i < 2 ^ hh) : i + 2 ^ hh * t ∈ rowsH hh rows ↔ i ∈ rows := by
  unfold rowsH
  rw [List.mem_append, List.mem_map]
  interval_cases t
  · simp only [mul_zero, add_zero]
    constructor
    · rintro (h | ⟨r, hr', he⟩)
      · exact h
      · have := hr r hr'; omega
    · exact Or.inl
  · simp only [mul_one]
    constructor
    · rintro (h | ⟨r, hr', he⟩)
      · have := hr _ h; omega
      · have : r = i := by omega
        exact this ▸ hr'
    · exact fun h ↦ Or.inr ⟨i, h, rfl⟩

/-- **The link of a half.** -/
theorem spongeLink_half (hh xl : ℕ) (hxl : xl ≤ hh) (rows : List ℕ) (hr : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ hh)
    (ks : ℕ → K) (Y : ℕ → ℕ → K) (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K)
    (H : SpongeLink (hh + 1) (rowsH hh rows) ks Y (msgH hh xl M X)) (t : ℕ) (ht : t < 2) :
    SpongeLink hh rows (ksHalf hh t ks) (yHalf hh t Y) (ksMsg (ksSplitN hh xl) (M t) (xHalf xl t X)) := by
  intro i hi l hl
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  have hi' : i + 2 ^ hh * t < 2 ^ (hh + 1) := by
    rw [pow_succ]; interval_cases t <;> omega
  have e := H (i + 2 ^ hh * t) hi' l hl
  have hks : ksHalf hh t ks (i + 2 ^ hh * l) = ks (i + 2 ^ hh * t + 2 ^ (hh + 1) * l) := by
    unfold ksHalf
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi,
      zero_add]
  rw [hks, e]
  congr 1
  · by_cases hm : i ∈ rows
    · have hm' : i + 2 ^ hh * t ∈ rowsH hh rows := (mem_rowsH hr ht hi).2 hm
      have h1 := (hr i hm).1
      rw [if_pos hm', if_pos hm, yHalf]
      congr 1; omega
    · have hm' : i + 2 ^ hh * t ∉ rowsH hh rows := fun h ↦ hm ((mem_rowsH hr ht hi).1 h)
      rw [if_neg hm', if_neg hm]
  · by_cases h17 : l < 17
    · rw [if_pos h17, if_pos h17]
      unfold msgH ksMsg xHalf
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi,
        zero_add]
    · rw [if_neg h17, if_neg h17]

/-- Half `t`'s permutation inputs are the batch's at row `x + 2^hh·t`. -/
theorem inState_half (hh t : ℕ) (col : ℕ → K) {x : ℕ} (hx : x < 2 ^ hh) :
    LeanVM.Protocol.KeccakGkr.inState hh (ksHalf hh t col) 0 x = LeanVM.Protocol.KeccakGkr.inState (hh + 1) col 0 (x + 2 ^ hh * t) := by
  unfold LeanVM.Protocol.KeccakGkr.inState
  congr 1
  funext l
  unfold ksHalf
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  rw [mul_zero, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx, zero_add]

/-- **The caller's output relation of a half**: `OutRel (hh+1)` on the batch gives `OutRel hh` on half `t`. -/
theorem outRel_half (hh nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (H : Lvm.KG.OutRel (hh + 1) nt col Y) (t : ℕ)
    (ht : t < 2) : Lvm.KG.OutRel hh nt (ksHalf hh t col) (fun l x ↦ Y l (x + 2 ^ hh * t)) := by
  intro l hl x hx
  have hx' : x + 2 ^ hh * t < 2 ^ (hh + 1) := by
    rw [pow_succ]; interval_cases t <;> omega
  show Y l (x + 2 ^ hh * t) = _
  rw [inState_half hh t col hx]
  exact H l hl _ hx'

end Lvm6.KsH
