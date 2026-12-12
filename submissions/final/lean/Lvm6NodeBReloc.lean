-- New for H6 (shape B): the index map behind `viewB` (P17 word → B word) and the cell-reading law, for relocating
-- P17 facts on copy `t`'s view to the B stack (plan item A, LOG-L1 round 8).
import Lvm6NodeBView

/-!
# Relocation: `viewB t q w = q (wB t w)` on the six mapped regions

* `vB t w : Option ℕ`: the B word that `viewB t` reads at P17 word `w` (`none` outside the six regions: stream/C_rec
  window, SP, com, Y, counts, X, and on the unreferenced words with no place: (w44) the `com` words with
  `comPlaced = false` (half-block 15 and the unmoved blocks of half-blocks 0, 7 and, w43, 1) and the stream words from
  `2^17 + 2^11`).
* **`viewB_eq_vB`**: `viewB t q w = (vB t w).elim 0 q`; **`viewB_of_vB`**: `vB t w = some i → viewB t q w = q i`.
* `vB_com`: a placed com word `w` of `[9·2^20, 10·2^20)` → `comB t (w − 9·2^20)`; `vB_com15`: an unplaced one →
  `none`; `vB_rec`: the C_rec window word `33·2^18 + n` (`n < 2^17 + 2^11`) → `stB t n`; `vB_rec_lo` (`n < 2^17`,
  the copy's own slot); `vB_rec_hi` (`2^17 + 2^11 ≤ n < 2^18`) → `none`.
* `stB_add`: a shift inside an aligned piece of `2^16` stream words; `comB_add` (w44): inside an aligned block of
  `2^10` `com` words outside piece 1, `comB_add6` (w43): inside an aligned block of `2^6`; `relBlk_lt`,
  `relBlk1_lt`, `comB_lt`, `comB_dvd` (divisors of `2^6`).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- The B word read by `viewB t` at P17 word `w` (`none`: read as `0`). -/
def vB (t w : ℕ) : Option ℕ :=
  if 33 * 2 ^ 18 ≤ w ∧ w < 34 * 2 ^ 18 then
    (if w - 33 * 2 ^ 18 < 2 ^ 17 + 2 ^ 11 then some (stB t (w - 33 * 2 ^ 18)) else none)
  else if 17 * 2 ^ 19 ≤ w ∧ w < 18 * 2 ^ 19 then
    let s := (w - 17 * 2 ^ 19) / 2 ^ 13
    some ((w - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (if s < 25 then s else 75 + s))
  else if 9 * 2 ^ 20 ≤ w ∧ w < 10 * 2 ^ 20 then
    (if comPlaced (w - 9 * 2 ^ 20) then some (comB t (w - 9 * 2 ^ 20)) else none)
  else if 40 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 then
    some ((w - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (200 + (w - 40 * 2 ^ 18) / 2 ^ 13))
  else if 41 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 + 8192 then some (w - 41 * 2 ^ 18 + (225 * 2 ^ 14 + 8192 * t))
  else if 42 * 2 ^ 18 ≤ w ∧ w < 43 * 2 ^ 18 then
    some ((w - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (1824 + (w - 42 * 2 ^ 18) / 2 ^ 10))
  else none

/-- **The cell-reading law of the view.** -/
theorem viewB_eq_vB (t : ℕ) (q : Stack) (w : ℕ) : viewB t q w = (vB t w).elim 0 q := by
  unfold viewB vB
  split_ifs <;> rfl

theorem viewB_of_vB {t : ℕ} (q : Stack) {w i : ℕ} (h : vB t w = some i) : viewB t q w = q i := by
  rw [viewB_eq_vB, h]; rfl

theorem vB_com (t : ℕ) {w : ℕ} (h1 : 9 * 2 ^ 20 ≤ w) (h2 : w < 10 * 2 ^ 20) (h3 : comPlaced (w - 9 * 2 ^ 20) = true) :
    vB t w = some (comB t (w - 9 * 2 ^ 20)) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩, if_pos h3]

theorem vB_com15 (t : ℕ) {w : ℕ} (h1 : 9 * 2 ^ 20 ≤ w) (h2 : w < 10 * 2 ^ 20) (h3 : comPlaced (w - 9 * 2 ^ 20) = false) :
    vB t w = none := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩, if_neg (by rw [h3]; decide)]

/-- w44: every word of a whole piece (w43: `k ∉ {0, 1, 7, 15}`) is placed. -/
theorem comPlaced_whole {w' : ℕ} (h0 : w' / 2 ^ 16 ≠ 0) (h1 : w' / 2 ^ 16 ≠ 1) (h7 : w' / 2 ^ 16 ≠ 7)
    (h15 : w' / 2 ^ 16 ≠ 15) : comPlaced w' = true := by
  simp only [comPlaced, if_neg h15, if_neg (show ¬ (w' / 2 ^ 16 = 0 ∨ w' / 2 ^ 16 = 7) by omega), if_neg h1]

/-- w44: a whole piece's `com` word (w43: not in piece 1) is a shift onto lane `laneB k`. -/
theorem comB_whole (t : ℕ) {w' : ℕ} (h0 : w' / 2 ^ 16 ≠ 0) (h1 : w' / 2 ^ 16 ≠ 1) (h7 : w' / 2 ^ 16 ≠ 7) :
    comB t w' = w' % 2 ^ 16 + 2 ^ 16 * t + 2 ^ 17 * laneB (w' / 2 ^ 16) := by
  simp only [comB, if_neg (show ¬ (w' / 2 ^ 16 = 0 ∨ w' / 2 ^ 16 = 7) by omega), if_neg h1]

theorem vB_rec (t : ℕ) {n : ℕ} (hn : n < 2 ^ 17 + 2 ^ 11) :
    vB t (33 * 2 ^ 18 + n) = some (stB t n) := by
  unfold vB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_pos hn]

theorem vB_rec_hi (t : ℕ) {n : ℕ} (h1 : 2 ^ 17 + 2 ^ 11 ≤ n) (h2 : n < 2 ^ 18) :
    vB t (33 * 2 ^ 18 + n) = none := by
  unfold vB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_neg (by omega)]

theorem stB_lo (t : ℕ) {n : ℕ} (hn : n < 2 ^ 17) : stB t n = n + 2 ^ 18 * SPB.streamSlotB t := by
  unfold stB; rw [if_pos hn]

theorem vB_rec_lo (t : ℕ) {n : ℕ} (hn : n < 2 ^ 17) :
    vB t (33 * 2 ^ 18 + n) = some (n + 2 ^ 18 * SPB.streamSlotB t) := by
  rw [vB_rec t (by omega), stB_lo t hn]

/-- `stB` is a shift inside an aligned piece of `2^16` stream words. -/
theorem stB_add (t : ℕ) {n x : ℕ} (hx : n % 2 ^ 16 + x < 2 ^ 16) : stB t (n + x) = stB t n + x := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

/-- w43: `comB` is a shift inside an aligned block of `2^6` `com` words. -/
theorem comB_add6 (t : ℕ) {w x : ℕ} (hx : w % 2 ^ 6 + x < 2 ^ 6) : comB t (w + x) = comB t w + x := by
  have e1 : (w + x) / 2 ^ 16 = w / 2 ^ 16 := by omega
  have e2 : (w % 2 ^ 16 + x) / 2 ^ 10 = w % 2 ^ 16 / 2 ^ 10 := by omega
  have e2' : (w % 2 ^ 16 + x) / 2 ^ 6 = w % 2 ^ 16 / 2 ^ 6 := by omega
  have e3 : (w + x) % 2 ^ 10 = w % 2 ^ 10 + x := by omega
  have e3' : (w + x) % 2 ^ 6 = w % 2 ^ 6 + x := by omega
  have e4 : (w + x) % 2 ^ 16 = w % 2 ^ 16 + x := by omega
  simp only [comB, e1, e4, e2, e2', e3, e3']
  split_ifs <;> omega

/-- w44: `comB` is a shift inside an aligned block of `2^10` `com` words outside piece 1 (w43: piece 1 moves by
blocks of `2^6`, `comB_add6`). -/
theorem comB_add (t : ℕ) {w x : ℕ} (hx : w % 2 ^ 10 + x < 2 ^ 10) (h1 : w / 2 ^ 16 ≠ 1) :
    comB t (w + x) = comB t w + x := by
  have e1 : (w + x) / 2 ^ 16 = w / 2 ^ 16 := by omega
  have e2 : (w % 2 ^ 16 + x) / 2 ^ 10 = w % 2 ^ 16 / 2 ^ 10 := by omega
  have e3 : (w + x) % 2 ^ 10 = w % 2 ^ 10 + x := by omega
  have e4 : (w + x) % 2 ^ 16 = w % 2 ^ 16 + x := by omega
  simp only [comB, e1, e4, e2, e3, h1, if_false]
  split_ifs <;> omega

/-- The entries of a list of numbers below `B` read below `B` (the default `0` included). -/
theorem getD_lt_of_forall {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x < B) (hB : 0 < B) (b : ℕ) : l.getD b 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hb : l[b]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? hb)

/-- w44: the moved blocks' targets lie below lane 44 (`44·128 = 5632`). -/
theorem relBlk_lt (k b : ℕ) : relBlk k b < 5568 := by
  unfold relBlk
  split
  · exact getD_lt_of_forall (by decide) (by norm_num) b
  · exact getD_lt_of_forall (by decide) (by norm_num) b

/-- w43: piece 1's 64-word targets lie below lane 43 (`43·2048 = 88064`). -/
theorem relBlk1_lt (b : ℕ) : relBlk1 b < 88064 := by
  unfold relBlk1
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]
  exact getD_lt_of_forall (l := relTab1.toList) (by decide +kernel) (by norm_num) b

/-- w44: `comB` keeps the alignment of a divisor of `2^6` (w43: piece 1 moves by blocks of `2^6`). -/
theorem comB_dvd (t : ℕ) {d w : ℕ} (hd : d ∣ 2 ^ 6) (hw : d ∣ w) : d ∣ comB t w := by
  have h10 : d ∣ 2 ^ 10 := hd.trans (pow_dvd_pow 2 (by norm_num))
  have h16 : d ∣ 2 ^ 16 := hd.trans (pow_dvd_pow 2 (by norm_num))
  have h17 : d ∣ 2 ^ 17 := hd.trans (pow_dvd_pow 2 (by norm_num))
  simp only [comB]
  split_ifs
  · exact Nat.dvd_add (Dvd.dvd.mul_right h10 _) ((Nat.dvd_mod_iff h10).mpr hw)
  · exact Nat.dvd_add (Dvd.dvd.mul_right hd _) ((Nat.dvd_mod_iff hd).mpr hw)
  · exact Nat.dvd_add (Nat.dvd_add ((Nat.dvd_mod_iff h16).mpr hw) (Dvd.dvd.mul_right h16 _))
      (Dvd.dvd.mul_right h17 _)

theorem stB_lt {t n : ℕ} (ht : t < 2) (hn : n < 2 ^ 18) : stB t n < 2 ^ 23 := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

theorem comB_lt {t w : ℕ} (ht : t < 2) (hw : w < 2 ^ 20) : comB t w < 2 ^ 23 := by
  have hr := relBlk_lt (w / 2 ^ 16) (w % 2 ^ 16 / 2 ^ 10)
  have hr1 := relBlk1_lt (w % 2 ^ 16 / 2 ^ 6)
  simp only [comB, laneB]
  split_ifs <;> omega

/-- A piece of `2^16` stream words lands on a `2^11`-aligned word (w44: the signature block). -/
theorem stB_mod (t k : ℕ) (hk : k < 3) : stB t (2 ^ 16 * k) % 2 ^ 11 = 0 := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

end Lvm6.NodeB
