-- New for the H(0) position stage: the 16-slot form of the lane sum left after the six `z` rounds of a tree layer,
-- its two linear-form tables, their coefficient vectors over the lanes, and the quadratic slot family.
import LvmE2VGkrLayer

/-!
# The slot identity of the H(0) position stage

After the six `z` rounds of a layer's position stage the claim is a sum over the 25 lanes `l = x + 5y`:

  `laneSum κ W X = Σ_l W_l · (κ X_l + (κ + X_{l+1}) X_{l+2})`   (`l + k`: `k` columns along in the row)

with `W` the 25 lane weights (known to the verifier) and `X` the 25 lane values (the prover's).

* **Slots.** Slot `s = i + 3y` (`i < 3`, `y < 5`) reads lane `2i + 5y` in `A` (the vertex cover `{0, 2, 4}` of a row's
  5-cycle) and `rowB` in `B`; slot `15` is `A = 1`, `B = κ Σ_l (W_l + W_{l−2}) X_l` (the linear part).
  **`slot_identity`**: `laneSum κ W X = Σ_{s<16} slotA X s · slotB κ W X s`, a ring identity.
* **Coefficient vectors** (what a verifier evaluates): `aCoef e`, `bCoef κ W e` over the lanes, for slot weights `e`;
  `slotA_lin`: `Σ_s e_s A_s = Σ_l aCoef e l · X_l + e_15`; `slotB_lin`: `Σ_s e_s B_s = Σ_l bCoef κ W e l · X_l`.
* **The slot family** `slotFam fa fb acc` (four slot bits, lowest first): `slotFam_plain` (degree 2, plain),
  `slotFam_nil` (the full sum), `slotFam_three` (after three challenges `ρ`: two products at `ρ ++ [0]`,
  `ρ ++ [1]`), `eqAtF_slot15_zero` (slot 15's weight at `ρ ++ [0]` is `0`).
-/

set_option autoImplicit false

namespace Lvm6.KH

open Finset
open Lvm.E2V

section Ring

variable {F : Type} [CommRing F]

/-! ## Lanes and slots -/

/-- The lane `k` columns along lane `l` in its row: `x + 5y ↦ (x + k) % 5 + 5y` (`keccakAlong` on lanes). -/
def laneAlong (l k : ℕ) : ℕ := (l % 5 + k) % 5 + 5 * (l / 5)

theorem laneAlong_row {x : ℕ} (y k : ℕ) (hx : x < 5) : laneAlong (x + 5 * y) k = (x + k) % 5 + 5 * y := by
  unfold laneAlong; omega

theorem laneAlong_zero {l : ℕ} (hl : l < 25) : laneAlong l 0 = l := by
  unfold laneAlong; omega

/-- **The lane sum** after the six `z` rounds. -/
def laneSum (κ : F) (W X : ℕ → F) : F :=
  ∑ l ∈ range 25, W l * (κ * X l + (κ + X (laneAlong l 1)) * X (laneAlong l 2))

/-- A row's three product slots' `B` (`w`, `x`: the row's weights and values by column). -/
def rowB (w x : ℕ → F) : ℕ → F
  | 0 => w 3 * x 4 + w 4 * x 1
  | 1 => w 0 * x 1 + w 1 * x 3
  | _ + 2 => w 2 * x 3

/-- Slot 15's `B`: the linear part `κ Σ_l (W_l + W_{l−2}) X_l`. -/
def linB (κ : F) (W X : ℕ → F) : F := κ * ∑ l ∈ range 25, (W l + W (laneAlong l 3)) * X l

/-- **The `A` table**: slot `i + 3y < 15` reads lane `2i + 5y`; slot 15 is `1`. -/
def slotA (X : ℕ → F) (s : ℕ) : F := if s < 15 then X (2 * (s % 3) + 5 * (s / 3)) else 1

/-- **The `B` table**: slot `i + 3y < 15` is `rowB` of row `y`, slot 15 the linear part. -/
def slotB (κ : F) (W X : ℕ → F) (s : ℕ) : F :=
  if s < 15 then rowB (fun x ↦ W (x + 5 * (s / 3))) (fun x ↦ X (x + 5 * (s / 3))) (s % 3) else linB κ W X

theorem sum_lanes {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ l ∈ range 25, G l = ∑ y ∈ range 5, ∑ x ∈ range 5, G (x + 5 * y) :=
  sum_range_mulW 5 5 G

theorem sum_slots {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ s ∈ range 16, G s = ∑ y ∈ range 5, ∑ i ∈ range 3, G (i + 3 * y) + G 15 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + G 15) (sum_range_mulW 3 5 G)

theorem slotA_row {i : ℕ} (y : ℕ) (hi : i < 3) (hy : y < 5) (X : ℕ → F) :
    slotA X (i + 3 * y) = X (2 * i + 5 * y) := by
  have h1 : (i + 3 * y) % 3 = i := by omega
  have h2 : (i + 3 * y) / 3 = y := by omega
  rw [slotA, if_pos (show i + 3 * y < 15 by omega), h1, h2]

theorem slotB_row {i : ℕ} (y : ℕ) (hi : i < 3) (hy : y < 5) (κ : F) (W X : ℕ → F) :
    slotB κ W X (i + 3 * y) = rowB (fun x ↦ W (x + 5 * y)) (fun x ↦ X (x + 5 * y)) i := by
  have h1 : (i + 3 * y) % 3 = i := by omega
  have h2 : (i + 3 * y) / 3 = y := by omega
  rw [slotB, if_pos (show i + 3 * y < 15 by omega), h1, h2]

theorem slotA_15 (X : ℕ → F) : slotA X 15 = 1 := by simp [slotA]

theorem slotB_15 (κ : F) (W X : ℕ → F) : slotB κ W X 15 = linB κ W X := by simp [slotB]

theorem rowB_0 (w x : ℕ → F) : rowB w x 0 = w 3 * x 4 + w 4 * x 1 := rfl
theorem rowB_1 (w x : ℕ → F) : rowB w x 1 = w 0 * x 1 + w 1 * x 3 := rfl
theorem rowB_2 (w x : ℕ → F) : rowB w x 2 = w 2 * x 3 := rfl

/-- The lane sum by rows. -/
theorem laneSum_rows (κ : F) (W X : ℕ → F) :
    laneSum κ W X = ∑ y ∈ range 5, ∑ x ∈ range 5, W (x + 5 * y) *
      (κ * X (x + 5 * y) + (κ + X ((x + 1) % 5 + 5 * y)) * X ((x + 2) % 5 + 5 * y)) := by
  rw [laneSum, sum_lanes]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [laneAlong_row y 1 (Finset.mem_range.1 hx), laneAlong_row y 2 (Finset.mem_range.1 hx)]

/-- The linear part by rows. -/
theorem linSum_rows (W X : ℕ → F) :
    ∑ l ∈ range 25, (W l + W (laneAlong l 3)) * X l =
      ∑ y ∈ range 5, ∑ x ∈ range 5, (W (x + 5 * y) + W ((x + 3) % 5 + 5 * y)) * X (x + 5 * y) := by
  rw [sum_lanes]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [laneAlong_row y 3 (Finset.mem_range.1 hx)]

/-- The product slots by rows. -/
theorem slotSum_rows (e : ℕ → F) (κ : F) (W X : ℕ → F) :
    ∑ y ∈ range 5, ∑ i ∈ range 3, e (i + 3 * y) * (slotA X (i + 3 * y) * slotB κ W X (i + 3 * y)) =
      ∑ y ∈ range 5, ∑ i ∈ range 3, e (i + 3 * y) *
        (X (2 * i + 5 * y) * rowB (fun x ↦ W (x + 5 * y)) (fun x ↦ X (x + 5 * y)) i) :=
  Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [slotA_row y (Finset.mem_range.1 hi) (Finset.mem_range.1 hy),
      slotB_row y (Finset.mem_range.1 hi) (Finset.mem_range.1 hy)]

/-- **The slot identity**: the lane sum is the sum over the 16 slots of `A_s · B_s`. -/
theorem slot_identity (κ : F) (W X : ℕ → F) :
    laneSum κ W X = ∑ s ∈ range 16, slotA X s * slotB κ W X s := by
  rw [sum_slots, slotA_15, slotB_15, one_mul, linB, linSum_rows, laneSum_rows]
  have h := slotSum_rows (fun _ ↦ (1 : F)) κ W X
  simp only [one_mul] at h
  rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rowB_0, rowB_1, rowB_2,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul]
  ring

/-! ## Coefficient vectors over the lanes -/

/-- A row's `A` coefficients by column (`e i`: the weight of the row's slot `i`). -/
def rowAc (e : ℕ → F) (x : ℕ) : F := if x = 0 then e 0 else if x = 2 then e 1 else if x = 4 then e 2 else 0

/-- A row's `B` coefficients by column (`w`: the row's weights, `e i`: the weight of the row's slot `i`). -/
def rowBc (w e : ℕ → F) (x : ℕ) : F :=
  if x = 1 then e 0 * w 4 + e 1 * w 0 else if x = 3 then e 1 * w 1 + e 2 * w 2 else if x = 4 then e 0 * w 3 else 0

theorem rowAc_0 (e : ℕ → F) : rowAc e 0 = e 0 := rfl
theorem rowAc_1 (e : ℕ → F) : rowAc e 1 = 0 := rfl
theorem rowAc_2 (e : ℕ → F) : rowAc e 2 = e 1 := rfl
theorem rowAc_3 (e : ℕ → F) : rowAc e 3 = 0 := rfl
theorem rowAc_4 (e : ℕ → F) : rowAc e 4 = e 2 := rfl
theorem rowBc_0 (w e : ℕ → F) : rowBc w e 0 = 0 := rfl
theorem rowBc_1 (w e : ℕ → F) : rowBc w e 1 = e 0 * w 4 + e 1 * w 0 := rfl
theorem rowBc_2 (w e : ℕ → F) : rowBc w e 2 = 0 := rfl
theorem rowBc_3 (w e : ℕ → F) : rowBc w e 3 = e 1 * w 1 + e 2 * w 2 := rfl
theorem rowBc_4 (w e : ℕ → F) : rowBc w e 4 = e 0 * w 3 := rfl

/-- **The `A` coefficient vector** of the slot weights `e`: lane `l` of row `y` carries `e` of its slot. -/
def aCoef (e : ℕ → F) (l : ℕ) : F := rowAc (fun i ↦ e (i + 3 * (l / 5))) (l % 5)

/-- **The `B` coefficient vector** of the slot weights `e` (lane weights `W`, `κ`). -/
def bCoef (κ : F) (W e : ℕ → F) (l : ℕ) : F :=
  rowBc (fun x ↦ W (x + 5 * (l / 5))) (fun i ↦ e (i + 3 * (l / 5))) (l % 5) + e 15 * (κ * (W l + W (laneAlong l 3)))

theorem aCoef_row {x : ℕ} (y : ℕ) (hx : x < 5) (e : ℕ → F) :
    aCoef e (x + 5 * y) = rowAc (fun i ↦ e (i + 3 * y)) x := by
  have h1 : (x + 5 * y) % 5 = x := by omega
  have h2 : (x + 5 * y) / 5 = y := by omega
  rw [aCoef, h1, h2]

theorem bCoef_row {x : ℕ} (y : ℕ) (hx : x < 5) (κ : F) (W e : ℕ → F) :
    bCoef κ W e (x + 5 * y) = rowBc (fun x ↦ W (x + 5 * y)) (fun i ↦ e (i + 3 * y)) x +
      e 15 * (κ * (W (x + 5 * y) + W ((x + 3) % 5 + 5 * y))) := by
  have h1 : (x + 5 * y) % 5 = x := by omega
  have h2 : (x + 5 * y) / 5 = y := by omega
  rw [bCoef, h1, h2, laneAlong_row y 3 hx]

/-- **`A` is affine in the lanes**: `Σ_s e_s A_s = Σ_l aCoef e l · X_l + e_15`. -/
theorem slotA_lin (e X : ℕ → F) :
    ∑ s ∈ range 16, e s * slotA X s = ∑ l ∈ range 25, aCoef e l * X l + e 15 := by
  rw [sum_slots, slotA_15, mul_one, sum_lanes]
  have hS : ∑ y ∈ range 5, ∑ i ∈ range 3, e (i + 3 * y) * slotA X (i + 3 * y) =
      ∑ y ∈ range 5, ∑ i ∈ range 3, e (i + 3 * y) * X (2 * i + 5 * y) :=
    Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [slotA_row y (Finset.mem_range.1 hi) (Finset.mem_range.1 hy)]
  have hL : ∑ y ∈ range 5, ∑ x ∈ range 5, aCoef e (x + 5 * y) * X (x + 5 * y) =
      ∑ y ∈ range 5, ∑ x ∈ range 5, rowAc (fun i ↦ e (i + 3 * y)) x * X (x + 5 * y) :=
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [aCoef_row y (Finset.mem_range.1 hx)]
  rw [hS, hL]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rowAc_0, rowAc_1, rowAc_2,
    rowAc_3, rowAc_4, Nat.reduceAdd, Nat.reduceMul]
  ring

/-- **`B` is linear in the lanes**: `Σ_s e_s B_s = Σ_l bCoef κ W e l · X_l`. -/
theorem slotB_lin (κ : F) (W X e : ℕ → F) :
    ∑ s ∈ range 16, e s * slotB κ W X s = ∑ l ∈ range 25, bCoef κ W e l * X l := by
  rw [sum_slots, slotB_15, linB, linSum_rows, sum_lanes, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hS : ∑ y ∈ range 5, (∑ i ∈ range 3, e (i + 3 * y) * slotB κ W X (i + 3 * y) +
        e 15 * (κ * ∑ x ∈ range 5, (W (x + 5 * y) + W ((x + 3) % 5 + 5 * y)) * X (x + 5 * y))) =
      ∑ y ∈ range 5, (∑ i ∈ range 3, e (i + 3 * y) *
          rowB (fun x ↦ W (x + 5 * y)) (fun x ↦ X (x + 5 * y)) i +
        e 15 * (κ * ∑ x ∈ range 5, (W (x + 5 * y) + W ((x + 3) % 5 + 5 * y)) * X (x + 5 * y))) :=
    Finset.sum_congr rfl fun y hy ↦ congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ by
      rw [slotB_row y (Finset.mem_range.1 hi) (Finset.mem_range.1 hy)])
  have hL : ∑ y ∈ range 5, ∑ x ∈ range 5, bCoef κ W e (x + 5 * y) * X (x + 5 * y) =
      ∑ y ∈ range 5, ∑ x ∈ range 5, (rowBc (fun x ↦ W (x + 5 * y)) (fun i ↦ e (i + 3 * y)) x +
        e 15 * (κ * (W (x + 5 * y) + W ((x + 3) % 5 + 5 * y)))) * X (x + 5 * y) :=
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [bCoef_row y (Finset.mem_range.1 hx)]
  rw [hS, hL]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rowB_0, rowB_1, rowB_2,
    rowBc_0, rowBc_1, rowBc_2, rowBc_3, rowBc_4, Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul]
  ring

end Ring

/-! ## The slot family -/

section Field

variable {F : Type} [Field F]

/-- A slot table's multilinear extension at a slot point (four coordinates, lowest first). -/
def slotMle (pt : List F) (f : ℕ → F) : F := ∑ o ∈ range 16, eqAtF pt o * f o

/-- **The slot rounds' family**: `Σ_u Â(acc, u) · B̂(acc, u)` over the slot bits not yet bound. -/
def slotFam (fa fb : ℕ → F) (acc : List F) : F :=
  ∑ u ∈ range (2 ^ (4 - acc.length)),
    slotMle (acc ++ bitsF u (4 - acc.length)) fa * slotMle (acc ++ bitsF u (4 - acc.length)) fb

/-- **The slot family is plain of degree 2** over the four slot bits. -/
theorem slotFam_plain {β : Type} (fa fb : β → ℕ → F) :
    PlainFamilyF (fun q acc ↦ slotFam (fa q) (fb q) acc) 2 4 := by
  intro q acc hacc
  have hm : 4 - acc.length = (4 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, slotFam (fa q) (fb q) (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (4 - (acc.length + 1))),
          slotMle (acc ++ x :: bitsF u (4 - (acc.length + 1))) (fa q) *
            slotMle (acc ++ x :: bitsF u (4 - (acc.length + 1))) (fb q) := by
      intro x
      simp only [slotFam, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (4 - (acc.length + 1))),
      slotMle (acc ++ x :: bitsF u (4 - (acc.length + 1))) (fa q) *
        slotMle (acc ++ x :: bitsF u (4 - (acc.length + 1))) (fb q)) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun u _ ↦ polyLEF_mle_mul (fa q) (fb q) 16 16 acc _
  · simp only [slotFam, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- After three slot challenges: the two products at the last slot bit `0` and `1`. -/
theorem slotFam_three (fa fb : ℕ → F) {ρ : List F} (hρ : ρ.length = 3) :
    slotFam fa fb ρ = slotMle (ρ ++ [0]) fa * slotMle (ρ ++ [0]) fb +
      slotMle (ρ ++ [1]) fa * slotMle (ρ ++ [1]) fb := by
  rw [slotFam, hρ, show 4 - 3 = 1 from rfl, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
  rfl

variable [CharP F 2]

/-- **The full slot sum**: with no slot bit bound the family is `Σ_{s<16} fa_s · fb_s`. -/
theorem slotFam_nil (fa fb : ℕ → F) : slotFam fa fb [] = ∑ s ∈ range 16, fa s * fb s := by
  have h : ∀ f : ℕ → F, ∀ u < 2 ^ 4, slotMle (bitsF u 4) f = f u := fun f u hu ↦
    sum_eqAtF_bitsF (m := 4) hu f
  simp only [slotFam, List.length_nil, Nat.sub_zero, List.nil_append]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [h fa u (Finset.mem_range.1 hu), h fb u (Finset.mem_range.1 hu)]

/-- Slot 15's weight vanishes at `ρ ++ [0]` (its top bit is `1`). -/
theorem eqAtF_slot15_zero {ρ : List F} (hρ : ρ.length = 3) : eqAtF (ρ ++ [0]) 15 = 0 := by
  rw [eqAtF_append, hρ]
  simp [eqAtF_succ]

end Field

end Lvm6.KH
