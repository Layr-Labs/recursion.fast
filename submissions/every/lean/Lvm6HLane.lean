-- New for every H(0) (Δ4): the lane algebra of the H(0) position stage (DESIGN-H0-every §2.2-2.4), over any field.
import LvmE2VFastK
import LvmE2VWireAlg

/-!
# H(0): the readout, the cover and the next lane weights

After the six `z` rounds of an H(0) layer the claim is `v = Σ_l W'_l (κ X'_l + (κ + X'_{l⊕1}) X'_{l⊕2})` over the
25 lanes, `l ⊕ k` the lane `k` columns along in the same row, `W'` the weights folded over `z` at `p_hi` (the
**readout** `laneRead`) and `X'` the state folded the same way. The **cover** writes it as a sum over 16 slots
`S = 5h + r` (`h < 3`, row `r < 5`) and slot 15: `Σ_S A_S B_S` (`coverA`, `coverB`, `cover_sum`). Three quadratic
rounds over the slot's low three bits leave `v_L = A_0 B_0 + A_1 B_1` at `p_L`, the half `h = S / 8` and
`A_h = Σ_j eq(p_L, j) A_{8h+j}`. The prover sends `m₀ m₁` (`A_0`, `A_1` at `p_L`), the verifier draws `β`, and the
next claim is the value `v_L + β(m₀ + β(m₁ + eq(p_L, 7)))` on the lane weights `hLaneW` (`Y'`), whose inner product
with `X'` is `m₀ B_0 + m₁ B_1 + β A_0 + β² (A_1 − eq(p_L, 7))` (`hLaneW_dot`).

The definitions are the Rust verifier's (`crates/verifier/src/keccak.rs`: `verify_position_h`, `h_lane_weights`),
index for index: `eL = eq_kernel(p_L)`, the slot weight `eL[S mod 8]`.
-/

set_option autoImplicit false

namespace Lvm6.H

open Lvm.E2V Finset

section

variable {F : Type} [Field F]

/-- **The readout** `W'_l = Σ_{z<64} eqZ_z · w_{64 l + z}` (`verify_position_h`'s `w`): the weights folded over
the slice index at `eqZ = eq(p_hi)`, one value per lane. -/
def laneRead (eqZ : Array F) (w : List F) : Array F :=
  (Array.range 25).map fun l => sumF ((List.range 64).map fun z => eqZ.getD z 0 * w.getD (64 * l + z) 0)

/-- The `A`-coefficient of slot `S` in the next claim: `β · eL[S]` in half 0, `β² · eL[S − 8]` in half 1. -/
def slotA (eL : Array F) (beta : F) (S : ℕ) : F := (if S < 8 then beta else beta * beta) * eL.getD (S % 8) 0

/-- The `B`-coefficient of slot `S` in the next claim: `m₀ · eL[S]` in half 0, `m₁ · eL[S − 8]` in half 1. -/
def slotB (eL : Array F) (m0 m1 : F) (S : ℕ) : F := (if S < 8 then m0 else m1) * eL.getD (S % 8) 0

/-- **The next lane weights `Y'`** (`h_lane_weights`): lane `L = 5r + x` collects the `A`-coefficient of the slot
whose `A` is `X'_L` (`x ∈ {0, 2, 4}`), the `B`-coefficients of the cover's edges through `X'_L` times their `W'`,
and slot 15's `λ (W'_L + W'_{L ⊖ 2})`, `λ = m₁ · eL[7] · κ`. -/
def hLaneW (W eL : Array F) (m0 m1 beta kappa : F) : Array F :=
  let lam := m1 * eL.getD 7 0 * kappa
  (Array.range 25).map fun L =>
    let r := L / 5
    let x := L % 5
    let w (i : ℕ) : F := W.getD (5 * r + i % 5) 0
    let a (h : ℕ) : F := slotA eL beta (5 * h + r)
    let b (h : ℕ) : F := slotB eL m0 m1 (5 * h + r)
    lam * (w x + w (x + 3)) +
      if x = 0 then a 0 + b 2 * w 3
      else if x = 1 then b 0 * w 4 + b 1 * w 0
      else if x = 2 then a 1
      else if x = 3 then b 1 * w 1 + b 2 * w 2
      else a 2

/-- **The cover's `A`** (DESIGN-H0-every §2.3): slot `S = 5h + r < 15` holds `X'` at lane `5r + 2h`; slot 15 holds 1. -/
def coverA (X : Array F) (S : ℕ) : F :=
  if S = 15 then 1 else X.getD (5 * (S % 5) + 2 * (S / 5)) 0

/-- **The cover's `B`** (DESIGN-H0-every §2.3), in-row lanes `i = 5r + i`: `h = 0`: `W'_4 X'_1`; `h = 1`:
`W'_0 X'_1 + W'_1 X'_3`; `h = 2`: `W'_2 X'_3 + W'_3 X'_0`; slot 15: `κ Σ_l (W'_l + W'_{l ⊖ 2}) X'_l`. -/
def coverB (W X : Array F) (kappa : F) (S : ℕ) : F :=
  let r := S % 5
  let w (i : ℕ) : F := W.getD (5 * r + i) 0
  let x (i : ℕ) : F := X.getD (5 * r + i) 0
  if S = 15 then
    kappa * ∑ l ∈ range 25, (W.getD l 0 + W.getD (5 * (l / 5) + (l % 5 + 3) % 5) 0) * X.getD l 0
  else if S / 5 = 0 then w 4 * x 1
  else if S / 5 = 1 then w 0 * x 1 + w 1 * x 3
  else w 2 * x 3 + w 3 * x 0

/-- The summand of an H(0) layer's claim over the lanes, after the `z` rounds:
`W'_l (κ X'_l + (κ + X'_{l⊕1}) X'_{l⊕2})`. -/
def laneTerm (W X : Array F) (kappa : F) (l : ℕ) : F :=
  W.getD l 0 * (kappa * X.getD l 0 +
    (kappa + X.getD (5 * (l / 5) + (l % 5 + 1) % 5) 0) * X.getD (5 * (l / 5) + (l % 5 + 2) % 5) 0)

theorem hLaneW_getD (W eL : Array F) (m0 m1 beta kappa : F) {L : ℕ} (hL : L < 25) :
    (hLaneW W eL m0 m1 beta kappa).getD L 0 =
      m1 * eL.getD 7 0 * kappa * (W.getD (5 * (L / 5) + L % 5 % 5) 0 + W.getD (5 * (L / 5) + (L % 5 + 3) % 5) 0) +
      if L % 5 = 0 then slotA eL beta (5 * 0 + L / 5) + slotB eL m0 m1 (5 * 2 + L / 5) * W.getD (5 * (L / 5) + 3 % 5) 0
      else if L % 5 = 1 then slotB eL m0 m1 (5 * 0 + L / 5) * W.getD (5 * (L / 5) + 4 % 5) 0 +
        slotB eL m0 m1 (5 * 1 + L / 5) * W.getD (5 * (L / 5) + 0 % 5) 0
      else if L % 5 = 2 then slotA eL beta (5 * 1 + L / 5)
      else if L % 5 = 3 then slotB eL m0 m1 (5 * 1 + L / 5) * W.getD (5 * (L / 5) + 1 % 5) 0 +
        slotB eL m0 m1 (5 * 2 + L / 5) * W.getD (5 * (L / 5) + 2 % 5) 0
      else slotA eL beta (5 * 2 + L / 5) := by
  simp [hLaneW, Array.getD_eq_getD_getElem?, hL]

/-- **The cover is the claim**: `Σ_{S < 16} A_S B_S = Σ_l W'_l (κ X'_l + (κ + X'_{l⊕1}) X'_{l⊕2})` (each edge of a
row's 5-cycle is covered once; slot 15 carries the terms linear in `X'`). -/
theorem cover_sum (W X : Array F) (kappa : F) :
    ∑ S ∈ range 16, coverA X S * coverB W X kappa S = ∑ l ∈ range 25, laneTerm W X kappa l := by
  simp only [coverA, coverB, laneTerm, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- **`Y'` is the next claim's coefficient vector**: `⟨Y', X'⟩ = m₀ B_0 + m₁ B_1 + β A_0 + β² (A_1 − eL[7])`, with
`A_h = Σ_j eL[j] A_{8h+j}`, `B_h` likewise (slot 15's `A` is 1, so `A_1 − eL[7]` stops at slot 14). -/
theorem hLaneW_dot (W X eL : Array F) (m0 m1 beta kappa : F) :
    ∑ l ∈ range 25, (hLaneW W eL m0 m1 beta kappa).getD l 0 * X.getD l 0 =
      m0 * ∑ j ∈ range 8, eL.getD j 0 * coverB W X kappa j +
      m1 * ∑ j ∈ range 8, eL.getD j 0 * coverB W X kappa (8 + j) +
      beta * ∑ j ∈ range 8, eL.getD j 0 * coverA X j +
      beta ^ 2 * ∑ j ∈ range 7, eL.getD j 0 * coverA X (8 + j) := by
  rw [Finset.sum_congr rfl fun l hl => by rw [hLaneW_getD W eL m0 m1 beta kappa (mem_range.1 hl)]]
  simp only [slotA, slotB, coverA, coverB, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- **The H(0) next value** `v_L + β(m₀ + β(m₁ + eL[7]))` (`verify_position_h`'s `value + beta * (m[0] + beta *
(m[1] + e_l[7]))`, the Horner form of DESIGN-H0-every §5). -/
def nextValueH (vL m0 m1 beta : F) (eL : Array F) : F := vL + beta * (m0 + beta * (m1 + eL.getD 7 0))

/-- The cover's `A`, half `h`, at `eL`: `A_h = Σ_{j<8} eL[j] A_{8h+j}` (slot 15's `A = 1` in `A_1`). -/
def halfA (eL X : Array F) (h : ℕ) : F := ∑ j ∈ range 8, eL.getD j 0 * coverA X (8 * h + j)

/-- The cover's `B`, half `h`, at `eL`: `B_h = Σ_{j<8} eL[j] B_{8h+j}`. -/
def halfB (eL W X : Array F) (kappa : F) (h : ℕ) : F := ∑ j ∈ range 8, eL.getD j 0 * coverB W X kappa (8 * h + j)

/-- **The next value is the next claim's** (characteristic 2, as `E2`): with the honest `m₀ = A_0`, `m₁ = A_1` and
`v_L = A_0 B_0 + A_1 B_1`, the next value is `⟨Y', X'⟩` for `Y' = hLaneW W' eL m₀ m₁ β κ` (`hLaneW_dot`, slot 15's
`eL[7]` counted twice, `2 = 0`). -/
theorem nextValueH_dot [CharP F 2] (W X eL : Array F) (beta kappa : F) :
    nextValueH (halfA eL X 0 * halfB eL W X kappa 0 + halfA eL X 1 * halfB eL W X kappa 1) (halfA eL X 0)
        (halfA eL X 1) beta eL =
      ∑ l ∈ range 25, (hLaneW W eL (halfA eL X 0) (halfA eL X 1) beta kappa).getD l 0 * X.getD l 0 := by
  rw [hLaneW_dot]
  simp only [halfA, halfB, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  have h1 : ∑ j ∈ range 8, eL.getD j 0 * coverA X (8 + j) =
      ∑ j ∈ range 7, eL.getD j 0 * coverA X (8 + j) + eL.getD 7 0 := by
    rw [Finset.sum_range_succ]
    simp [coverA]
  rw [h1, nextValueH]
  linear_combination (beta ^ 2 * eL.getD 7 0) * CharTwo.two_eq_zero (R := F)

end

end Lvm6.H
