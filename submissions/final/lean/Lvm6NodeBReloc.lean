-- Relocation map behind `viewB` (`M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)` words) with
-- `B = 64` `com` repacking (`comBOpt`), `W` (`24` planes in `q32[127*2^14..]`), and constant `ksConstB`.
import Lvm6NodeBView

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- The Step-16 `M_K = 20` `K`-stack word read by `viewB` at `Pure4` virtual address `w` (`w ≥ 75 * 2^12`,
i.e., `STREAM_0`, `σ_0`, `STREAM_1`, `σ_1`, active `Y`, `com_0`, `com_1`, `X`; `none` on `SP`,
unused stream/sigma tails, inactive `Y` rows, and bit-only/inactive `com` pages). -/
def vB (w : ℕ) : Option ℕ :=
  if 10 * 2 ^ 15 ≤ w ∧ w < 10 * 2 ^ 15 + 19771 then
    some (29 * 2 ^ 15 + (w - 10 * 2 ^ 15))
  else if 174 * 2 ^ 11 ≤ w ∧ w < 174 * 2 ^ 11 + 1024 then
    some (479 * 2 ^ 11 + (w - 174 * 2 ^ 11))
  else if 11 * 2 ^ 15 ≤ w ∧ w < 11 * 2 ^ 15 + 27072 then
    some (30 * 2 ^ 15 + (w - 11 * 2 ^ 15))
  else if 190 * 2 ^ 11 ≤ w ∧ w < 190 * 2 ^ 11 + 1024 then
    some (495 * 2 ^ 11 + (w - 190 * 2 ^ 11))
  else if 96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12 then
    (rowMapB (w % 2 ^ 12)).map fun r => r + 2 ^ 12 * (125 + (w - 96 * 2 ^ 12) / 2 ^ 12)
  else if 1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19 then
    comBOpt 0 (w - 1 * 2 ^ 19)
  else if 2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19 then
    comBOpt 1 (w - 2 * 2 ^ 19)
  else if 1536 * 2 ^ 10 ≤ w ∧ w < 1553 * 2 ^ 10 then
    some (992 * 2 ^ 10 + (w - 1536 * 2 ^ 10))
  else none

/-- **The exact cell-reading law of `viewB`** on all non-`SP` addresses (`75 * 2^12 ≤ w`):
`viewB q32 w = (vB w).elim 0 (unpackStack32 q32) + wViewB q32 w + ksConstB w`. -/
theorem viewB_eq_vB_add (q32 : Stack) {w : ℕ} (hsp : 75 * 2 ^ 12 ≤ w) :
    viewB q32 w = (vB w).elim 0 (Lvm6.Tower32.unpackStack32 q32) + wViewB q32 w + ksConstB w := by
  unfold viewB vB wViewB ksConstB
  dsimp only
  rw [if_neg (by omega)]
  by_cases h1 : 10 * 2 ^ 15 ≤ w ∧ w < 10 * 2 ^ 15 + 19771
  · simp only [h1, and_self, ↓reduceIte,
      show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
      show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
      show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
      Option.elim_some, add_zero]
  · by_cases h2 : 174 * 2 ^ 11 ≤ w ∧ w < 174 * 2 ^ 11 + 1024
    · simp only [h1, h2, and_self, ↓reduceIte,
        show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
        show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
        show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
        Option.elim_some, add_zero]
    · by_cases h3 : 11 * 2 ^ 15 ≤ w ∧ w < 11 * 2 ^ 15 + 27072
      · simp only [h1, h2, h3, and_self, ↓reduceIte,
          show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
          show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
          show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
          Option.elim_some, add_zero]
      · by_cases h4 : 190 * 2 ^ 11 ≤ w ∧ w < 190 * 2 ^ 11 + 1024
        · simp only [h1, h2, h3, h4, and_self, ↓reduceIte,
            show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
            show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
            show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
            Option.elim_some, add_zero]
        · by_cases h5 : 96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12
          · simp only [h1, h2, h3, h4, h5, and_self, ↓reduceIte,
              show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
              show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega, add_zero]
            cases rowMapB (w % 2 ^ 12) <;> simp
          · by_cases h6 : 1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19
            · simp only [h1, h2, h3, h4, h5, h6, and_self, ↓reduceIte, add_zero]
            · by_cases h7 : 2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19
              · simp only [h1, h2, h3, h4, h5, h6, h7, and_self, ↓reduceIte, add_zero]
              · by_cases h8 : 1536 * 2 ^ 10 ≤ w ∧ w < 1553 * 2 ^ 10
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, and_self, ↓reduceIte, Option.elim_some, add_zero]
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Option.elim_none, add_zero]

theorem comBOpt_lt {t u i : ℕ} (h : comBOpt t u = some i) : i < 2 ^ 20 := by
  unfold comBOpt at h
  cases hcp : comPage t (u / 64) with
  | none => simp [hcp] at h
  | some d =>
    simp only [hcp] at h
    split_ifs at h with hd
    have hi := Option.some.inj h; omega

theorem vB_lt {w i : ℕ} (h : vB w = some i) : i < 2 ^ 20 := by
  unfold vB at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  · have hi := Option.some.inj h; omega
  · have hi := Option.some.inj h; omega
  · have hi := Option.some.inj h; omega
  · have hi := Option.some.inj h; omega
  · cases hr : rowMapB (w % 2 ^ 12) with
    | none => rw [hr] at h; cases h
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      have hrLt : r < 3712 := rowMapB_lt hr
      omega
  · exact comBOpt_lt h
  · exact comBOpt_lt h
  · have hi := Option.some.inj h; omega

theorem wViewB_eq_zero_of_not_com (q32 : Stack) {w : ℕ} (hw : ¬ (1 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19)) :
    wViewB q32 w = 0 := by
  unfold wViewB
  rw [if_neg (by omega), if_neg (by omega)]

theorem ksConstB_eq_zero_of_not_Y {w : ℕ} (hw : ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12)) :
    ksConstB w = 0 := by
  unfold ksConstB
  rw [if_neg hw]

end Lvm6.NodeB
