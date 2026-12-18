-- The A-layer of shape B's sponge GKR (v1): the position stage of each of the three layers absorbs the
-- incoming weights into two 512-slot table pairs `(A, B)` over the cover `{0, 2, 4}` of Keccak's `chi`, runs a
-- 9-round plain sumcheck of degree 2 on `Σ_h Ã_h B̃_h`, and pivots on the A side with a fresh `β`.
import SixCheckpointShape

/-!
# The A-layer algebra (`Lvm6KALayer`)

One GKR layer of shape B's sponge, after the instance rounds bind the point `c`, claims
`v = Σ_j w_j chi5(t)_j` over the 1,600 linear-layer outputs `t_j = ShatB T h j c` (position
`j = 64 (x + 5 y) + z`), with `chi5(t)_x = t_x + (1 + t_{x+1}) t_{x+2}` along `x` (`gtB`). The A-layer
writes this sum as an inner product of two tables of 1,024 slots:

* slot `320 h' + 64 y + z` (`h' < 3`, `y < 5`, `z < 64`): `A = t_{2h'}` (the cover vertex `x = 2h'`) and `B` the
  edge terms of `chi` that touch it: `w₄ t₁`, `w₀ t₁ + w₁ t₃`, `w₂ t₃ + w₃ t₀` (`aRowB`);
* slot 960: `A = 1`, `B = Σ_rows Σ_x (w_x + w_{x−2}) t_x`, the linear part (`aLin`);
* slots 961–1023: `A = B = 0`.

The slot's 10 bits split into a half `h = slot / 512` and 9 variables (the slot's low bits, lowest first).

* `aSlot_sum` (absorbed-weight identity): `Σ_slot A·B = Σ_j w_j (t_j + (1 + t_{j+1}) t_{j+2})`;
* `FXA` (the 9-round family `Σ_h Ã_h B̃_h` over the remaining cube): `FXA_plain`, `FXA_nil`, `FXA_full`,
  and `FXA_nil_gtB` (the family starts at the layer's claim `gtB`);
* `aFunctional` (the next functional before `L^T`, closed form per column) and `aC1 = eq(p, 448)`:
  `aFun_pullback` (`Σ_j y_j t_j = m₀B̃₀(p) + m₁B̃₁(p) + βÃ₀(p) + β²(Ã₁(p) − c₁)`) and `aFun_claimSumB`
  (the same through `linearTransposeF`, as the next layer's claim);
* `aPivot_ne` (the pivot's hypothesis for `quad_escapeG`: a false terminal claim makes the coefficient triples
  `(v, m₀, m₁ − c₁)` and `(m₀B̃₀ + m₁B̃₁, Ã₀, Ã₁ − c₁)` differ; the `β`-polynomial step itself is `quad_escapeG`'s,
  in `Lvm6KMultiLayerB.tailSpecA`).

`aSlot_sum`, `aFun_pullback`, `FXA_plain` and `FXA_full` hold in any field. `FXA_nil`, `FXA_nil_gtB` and
`aFun_claimSumB` need characteristic two (cube points, `transpose_bitsF`). No division, no branch on a field value:
the only `if`s test public indices (slot, half). Source: `DESIGN-alayer-B.md` §2b–§2d (Revision 2); controls at the
end (`decide +kernel` over `ZMod 65537`).
-/

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Protocol.KeccakGkr (States Lb)
open Lvm.E2V
open Finset

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Tables (§2b) -/

section Tables

variable {F : Type} [Field F]

/-- The weight of lane `(x, y)`, slice `z` (position `64 (x + 5 y) + z`; `0` past the list). -/
def aW (w : List F) (x y z : ℕ) : F := w.getD (64 * (x + 5 * y) + z) 0

/-- The linear-layer output of lane `(x, y)`, slice `z` (position `64 (x + 5 y) + z`). -/
def aT (t : ℕ → F) (x y z : ℕ) : F := t (64 * (x + 5 * y) + z)

/-- The slot of block `h' < 3` (cover vertex `x = 2 h'`) at row `(y, z)`: `320 h' + 64 y + z`. -/
abbrev aSlot (h' y z : ℕ) : ℕ := 320 * h' + 64 * y + z

/-- The B entry of block `h'` at row `(y, z)`: the `chi` edge products at the cover vertex `x = 2 h'`, with
edge weights `a_i = w_{i−1}` (`w₄ t₁`; `w₀ t₁ + w₁ t₃`; `w₂ t₃ + w₃ t₀`). -/
def aRowB (w : List F) (t : ℕ → F) (h' y z : ℕ) : F :=
  match h' with
  | 0 => aW w 4 y z * aT t 1 y z
  | 1 => aW w 0 y z * aT t 1 y z + aW w 1 y z * aT t 3 y z
  | _ => aW w 2 y z * aT t 3 y z + aW w 3 y z * aT t 0 y z

/-- The linear part of `Σ_j w_j chi5(t)_j`: `Σ_rows Σ_x (w_x + w_{x−2}) t_x` (the B entry of slot 960). -/
def aLin (w : List F) (t : ℕ → F) : F :=
  ∑ y ∈ range 5, ∑ z ∈ range 64, ∑ x ∈ range 5, (aW w x y z + aW w ((x + 3) % 5) y z) * aT t x y z

/-- **The A table** (1,024 slots): `t_{2h'}` at slot `320 h' + 64 y + z`, `1` at slot 960, `0` after. -/
def aTabA (t : ℕ → F) (s : ℕ) : F :=
  if s < 960 then aT t (2 * (s / 320)) (s % 320 / 64) (s % 64) else if s = 960 then 1 else 0

/-- **The B table** (1,024 slots): `aRowB` at slot `320 h' + 64 y + z`, `aLin` at slot 960, `0` after. -/
def aTabB (w : List F) (t : ℕ → F) (s : ℕ) : F :=
  if s < 960 then aRowB w t (s / 320) (s % 320 / 64) (s % 64) else if s = 960 then aLin w t else 0

/-- The multilinear extension of half `hf` (slots `512 hf + u`, `u < 512`) of a table at `p`. -/
def aMle (tab : ℕ → F) (hf : ℕ) (p : List F) : F :=
  ∑ u ∈ range 512, eqAtF p u * tab (512 * hf + u)

/-- `c₁ = Ã₁`'s constant: the equality weight at slot 960's position in half 1 (`448`). -/
def aC1 (p : List F) : F := eqAtF p 448

/-- The sumcheck's integrand at a point: `Σ_{h < 2} Ã_h · B̃_h`. -/
def aSumPair (A B : ℕ → F) (pt : List F) : F :=
  ∑ hf ∈ range 2, aMle A hf pt * aMle B hf pt

/-- **The 9-round family**: `Σ_h Ã_h B̃_h` summed over the cube left after the bound coordinates `acc`. -/
def FXA (A B : ℕ → F) (acc : List F) : F :=
  cubeSumF (aSumPair A B) 9 acc

end Tables

/-! ## The next functional (§2c) -/

section Functional

variable {F : Type} [Field F]

/-- The equality weight `E_{h'}(y, z) = eq(p, slot mod 512)` of block `h'`'s slot at row `(y, z)`. -/
def aE (p : List F) (h' y z : ℕ) : F := eqAtF p (aSlot h' y z % 512)

/-- `m_half` of block `h'` at lane row `y` (`half = [320 h' + 64 y ≥ 512]`). -/
def aCm (m0 m1 : F) (h' y : ℕ) : F := if 512 ≤ 320 * h' + 64 * y then m1 else m0

/-- `β^{1 + half}` of block `h'` at lane row `y`. -/
def aCb (beta : F) (h' y : ℕ) : F := if 512 ≤ 320 * h' + 64 * y then beta ^ 2 else beta

/-- The next functional's coefficient at lane `(x, y)`, slice `z` (§2c's table, `λ = m₁ c₁`). -/
def aCol (w p : List F) (m0 m1 beta : F) (x y z : ℕ) : F :=
  let lam := m1 * aC1 p
  match x with
  | 0 => aCb beta 0 y * aE p 0 y z + aCm m0 m1 2 y * aE p 2 y z * aW w 3 y z +
      lam * (aW w 0 y z + aW w 3 y z)
  | 1 => aCm m0 m1 0 y * aE p 0 y z * aW w 4 y z + aCm m0 m1 1 y * aE p 1 y z * aW w 0 y z +
      lam * (aW w 1 y z + aW w 4 y z)
  | 2 => aCb beta 1 y * aE p 1 y z + lam * (aW w 2 y z + aW w 0 y z)
  | 3 => aCm m0 m1 1 y * aE p 1 y z * aW w 1 y z + aCm m0 m1 2 y * aE p 2 y z * aW w 2 y z +
      lam * (aW w 3 y z + aW w 1 y z)
  | _ => aCb beta 2 y * aE p 2 y z + lam * (aW w 4 y z + aW w 2 y z)

/-- **The A-layer's next functional** (before `L^T`): `y = m₀V₀ + m₁V₁ + βU₀ + β²U₁` where
`Ã_h(p) = c_h + U_h·t`, `B̃_h(p) = V_h·t`; 1,600 entries in position order. -/
def aFunctional (w p : List F) (m0 m1 beta : F) : List F :=
  (List.range 1600).map fun j ↦ aCol w p m0 m1 beta (j / 64 % 5) (j / 64 / 5) (j % 64)

end Functional

/-! ## Proof helpers (slot arithmetic, table entries, the functional's entries) -/

section Helpers

variable {F : Type} [Field F]

/-- The slot sum in blocks: slots `< 960` as `(y, z, h')`, slot 960, and the 63 zero slots. -/
theorem sum_slots {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ s ∈ range 1024, G s =
      ∑ y ∈ range 5, ∑ z ∈ range 64, (G (aSlot 0 y z) + G (aSlot 1 y z) + G (aSlot 2 y z)) +
        G 960 + ∑ k ∈ range 63, G (961 + k) := by
  have h1 : ∑ s ∈ range 1024, G s = ∑ s ∈ range 960, G s + (G 960 + ∑ k ∈ range 63, G (961 + k)) := by
    rw [show (1024 : ℕ) = 960 + (1 + 63) from rfl, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_one]
    simp only [Nat.add_zero, show ∀ k, 960 + (1 + k) = 961 + k from fun k ↦ by omega]
  have h2 : ∑ s ∈ range 960, G s =
      ∑ y ∈ range 5, ∑ z ∈ range 64, ∑ i ∈ range 3, G (aSlot i y z) := by
    rw [show (960 : ℕ) = 3 * (5 * 64) from rfl, sum_range_mulK 3 (5 * 64)]
    simp only [sum_range_mulK 5 64]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aSlot, Nat.add_assoc]
  have h3 : ∀ y z, ∑ i ∈ range 3, G (aSlot i y z) = G (aSlot 0 y z) + G (aSlot 1 y z) + G (aSlot 2 y z) :=
    fun y z ↦ by rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [h1, h2, Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ h3 y z, add_assoc]

/-- A cover slot's block, row and bit. -/
theorem aSlot_facts {h' y z : ℕ} (hh : h' < 3) (hy : y < 5) (hz : z < 64) :
    aSlot h' y z < 960 ∧ aSlot h' y z / 320 = h' ∧ aSlot h' y z % 320 / 64 = y ∧ aSlot h' y z % 64 = z := by
  unfold aSlot; omega

/-- The A table at a cover slot. -/
theorem aTabA_slot (t : ℕ → F) {h' y z : ℕ} (hh : h' < 3) (hy : y < 5) (hz : z < 64) :
    aTabA t (aSlot h' y z) = aT t (2 * h') y z := by
  obtain ⟨h1, h2, h3, h4⟩ := aSlot_facts hh hy hz
  rw [aTabA, ite_eq_left h1, h2, h3, h4]

/-- The B table at a cover slot. -/
theorem aTabB_slot (w : List F) (t : ℕ → F) {h' y z : ℕ} (hh : h' < 3) (hy : y < 5) (hz : z < 64) :
    aTabB w t (aSlot h' y z) = aRowB w t h' y z := by
  obtain ⟨h1, h2, h3, h4⟩ := aSlot_facts hh hy hz
  rw [aTabB, ite_eq_left h1, h2, h3, h4]

/-- The A table at slot 960. -/
theorem aTabA_960 (t : ℕ → F) : aTabA t 960 = 1 := by simp [aTabA]

/-- The B table at slot 960. -/
theorem aTabB_960 (w : List F) (t : ℕ → F) : aTabB w t 960 = aLin w t := by simp [aTabB]

/-- The A table past slot 960. -/
theorem aTabA_pad (t : ℕ → F) (k : ℕ) : aTabA t (961 + k) = 0 := by
  rw [aTabA, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The B table past slot 960. -/
theorem aTabB_pad (w : List F) (t : ℕ → F) (k : ℕ) : aTabB w t (961 + k) = 0 := by
  rw [aTabB, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The 1,024 slots as two halves of 512 (`512 h + u`, `u < 512`). -/
theorem sum_halves {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ s ∈ range 1024, G s = ∑ u ∈ range 512, G u + ∑ u ∈ range 512, G (512 + u) := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, Finset.sum_range_add]

/-- The functional's entry at lane `(x, y)`, bit `z` is `aCol`. -/
theorem aFunctional_getD (w p : List F) (m0 m1 beta : F) {x y z : ℕ} (hx : x < 5) (hy : y < 5)
    (hz : z < 64) :
    (aFunctional w p m0 m1 beta).getD (64 * (x + 5 * y) + z) 0 = aCol w p m0 m1 beta x y z := by
  have hj : 64 * (x + 5 * y) + z < 1600 := by omega
  rw [aFunctional, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, show (64 * (x + 5 * y) + z) / 64 % 5 = x by omega,
    show (64 * (x + 5 * y) + z) / 64 / 5 = y by omega, show (64 * (x + 5 * y) + z) % 64 = z by omega]

/-- The half test on a slot (`slot < 512`) is the row test of `aCm`/`aCb` (`512 ≤ 320 h' + 64 y`). -/
theorem aHalf_ite {α : Type*} (a b : α) {h' y z : ℕ} (hz : z < 64) :
    (if aSlot h' y z < 512 then a else b) = if 512 ≤ 320 * h' + 64 * y then b else a := by
  by_cases hc : 512 ≤ 320 * h' + 64 * y
  · rw [ite_eq_right (by unfold aSlot; omega), ite_eq_left hc]
  · rw [ite_eq_left (by unfold aSlot; omega), ite_eq_right hc]

end Helpers

/-! ## Load-bearing identities -/

section Identities

variable {F : Type} [Field F]

/-- **The absorbed-weight identity** (O1): the two tables' inner product is the weighted `chi` sum. -/
theorem aSlot_sum (w : List F) (t : ℕ → F) :
    ∑ s ∈ range 1024, aTabA t s * aTabB w t s =
      ∑ j ∈ range 1600, w.getD j 0 * (t j + (1 + t (kAlong j 1)) * t (kAlong j 2)) := by
  rw [sum_slots, sum1600_xyz, aTabA_960, aTabB_960, one_mul]
  simp only [aTabA_pad, aTabB_pad, zero_mul, Finset.sum_const_zero, add_zero]
  rw [aLin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hz' := Finset.mem_range.1 hz
  have hx : ∀ x ∈ range 5, w.getD (64 * (x + 5 * y) + z) 0 *
      (t (64 * (x + 5 * y) + z) + (1 + t (kAlong (64 * (x + 5 * y) + z) 1)) *
        t (kAlong (64 * (x + 5 * y) + z) 2)) =
      aW w x y z * (aT t x y z + (1 + aT t ((x + 1) % 5) y z) * aT t ((x + 2) % 5) y z) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    rw [kAlong_xyz hx' hz', kAlong_xyz hx' hz']
    rfl
  rw [Finset.sum_congr rfl hx, aTabA_slot t (by norm_num) hy' hz', aTabB_slot w t (by norm_num) hy' hz',
    aTabA_slot t (by norm_num) hy' hz', aTabB_slot w t (by norm_num) hy' hz',
    aTabA_slot t (by norm_num) hy' hz', aTabB_slot w t (by norm_num) hy' hz']
  simp only [aRowB, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceMul]
  ring

/-- **The pull-back identity** (O3): the next functional is the linear functional of the pivoted
claim, `Σ_j y_j t_j = m₀B̃₀(p) + m₁B̃₁(p) + βÃ₀(p) + β²(Ã₁(p) − c₁)`, for every `t`. -/
theorem aFun_pullback (w p : List F) (t : ℕ → F) (m0 m1 beta : F) :
    ∑ j ∈ range 1600, (aFunctional w p m0 m1 beta).getD j 0 * t j =
      m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p +
        beta * aMle (aTabA t) 0 p + beta ^ 2 * (aMle (aTabA t) 1 p - aC1 p) := by
  -- the right side as one sum over the 1,024 slots
  let G : ℕ → F := fun s ↦ (if s < 512 then m0 else m1) * eqAtF p (s % 512) * aTabB w t s +
    (if s < 512 then beta else beta ^ 2) * eqAtF p (s % 512) * aTabA t s
  have hR : m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p +
      beta * aMle (aTabA t) 0 p + beta ^ 2 * aMle (aTabA t) 1 p = ∑ s ∈ range 1024, G s := by
    rw [sum_halves]
    have h0 : ∀ u ∈ range 512, G u = m0 * (eqAtF p u * aTabB w t u) + beta * (eqAtF p u * aTabA t u) := by
      intro u hu
      have hu' := Finset.mem_range.1 hu
      simp only [G, ite_eq_left hu', Nat.mod_eq_of_lt hu']
      ring
    have h1 : ∀ u ∈ range 512, G (512 + u) =
        m1 * (eqAtF p u * aTabB w t (512 + u)) + beta ^ 2 * (eqAtF p u * aTabA t (512 + u)) := by
      intro u hu
      have hu' := Finset.mem_range.1 hu
      simp only [G, ite_eq_right (show ¬ 512 + u < 512 by omega),
        show (512 + u) % 512 = u by omega]
      ring
    rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [aMle, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    ring
  have hR' : m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p +
      beta * aMle (aTabA t) 0 p + beta ^ 2 * (aMle (aTabA t) 1 p - aC1 p) =
      ∑ s ∈ range 1024, G s - beta ^ 2 * aC1 p := by
    rw [← hR]; ring
  have g960 : G 960 = m1 * aC1 p * aLin w t + beta ^ 2 * aC1 p := by
    simp only [G, ite_eq_right (show ¬ (960 : ℕ) < 512 by norm_num), aTabA_960, aTabB_960, aC1,
      show (960 : ℕ) % 512 = 448 from rfl]
    ring
  have gpad : ∀ k, G (961 + k) = 0 := fun k ↦ by simp only [G, aTabA_pad, aTabB_pad]; ring
  have gslot : ∀ h' y z, h' < 3 → y < 5 → z < 64 → G (aSlot h' y z) =
      aCm m0 m1 h' y * aE p h' y z * aRowB w t h' y z + aCb beta h' y * aE p h' y z * aT t (2 * h') y z := by
    intro h' y z hh hy hz
    simp only [G, aTabA_slot t hh hy hz, aTabB_slot w t hh hy hz, aHalf_ite _ _ hz, aCm, aCb, aE]
  rw [hR', sum_slots]
  simp only [gpad, Finset.sum_const_zero, add_zero, g960]
  suffices key : ∑ j ∈ range 1600, (aFunctional w p m0 m1 beta).getD j 0 * t j =
      ∑ y ∈ range 5, ∑ z ∈ range 64, (G (aSlot 0 y z) + G (aSlot 1 y z) + G (aSlot 2 y z)) +
        m1 * aC1 p * aLin w t by rw [key]; ring
  rw [aLin, Finset.mul_sum, ← Finset.sum_add_distrib, sum1600_xyz]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hz' := Finset.mem_range.1 hz
  have hx : ∀ x ∈ range 5, (aFunctional w p m0 m1 beta).getD (64 * (x + 5 * y) + z) 0 *
      t (64 * (x + 5 * y) + z) = aCol w p m0 m1 beta x y z * aT t x y z := fun x hx ↦ by
    rw [aFunctional_getD w p m0 m1 beta (Finset.mem_range.1 hx) hy' hz']; rfl
  rw [Finset.sum_congr rfl hx, gslot 0 y z (by norm_num) hy' hz', gslot 1 y z (by norm_num) hy' hz',
    gslot 2 y z (by norm_num) hy' hz', Finset.mul_sum]
  simp only [aCol, aRowB, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceMul]
  ring

/-! ## The 9-round family (O2) -/

/-- **The family is a plain degree-2 sumcheck family over 9 rounds** (any tables, indexed by `q`). -/
theorem FXA_plain {β : Type} (A B : β → ℕ → F) :
    PlainFamilyF (fun q acc ↦ FXA (A q) (B q) acc) 2 9 :=
  cube_plainFamilyF (fun q pt ↦ aSumPair (A q) (B q) pt) 9 fun q pre post ↦ by
    unfold aSumPair aMle
    exact PolyLEF.sum _ fun hf _ ↦ polyLEF_mle_mul (fun u ↦ A q (512 * hf + u))
      (fun u ↦ B q (512 * hf + u)) 512 512 pre post

/-- **The family ends at the terminal claim** `Σ_h Ã_h(p) B̃_h(p)`. -/
theorem FXA_full (A B : ℕ → F) {acc : List F} (h : acc.length = 9) :
    FXA A B acc = aSumPair A B acc :=
  cubeSumF_full _ h

/-- **The family starts at the tables' inner product** (cube points: characteristic two). -/
theorem FXA_nil [CharP F 2] (A B : ℕ → F) : FXA A B [] = ∑ s ∈ range 1024, A s * B s := by
  have hm : ∀ (tab : ℕ → F) (hf u : ℕ), u < 2 ^ 9 → aMle tab hf (bitsF u 9) = tab (512 * hf + u) :=
    fun tab hf _ hu ↦ sum_eqAtF_bitsF (m := 9) hu (fun v ↦ tab (512 * hf + v))
  rw [FXA, cubeSumF_nil, sum_halves]
  rw [Finset.sum_congr rfl fun u hu ↦ by
    rw [aSumPair, Finset.sum_range_succ, Finset.sum_range_one, hm A 0 u (Finset.mem_range.1 hu),
      hm B 0 u (Finset.mem_range.1 hu), hm A 1 u (Finset.mem_range.1 hu), hm B 1 u (Finset.mem_range.1 hu)]]
  rw [Finset.sum_add_distrib]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rfl

/-- **The family starts at the layer's claim** `gtB` (O1 with `t = ShatB T h · c`). -/
theorem FXA_nil_gtB [CharP F 2] (T : States) (h : ℕ) (w c : List F) :
    FXA (aTabA fun j ↦ ShatB T h j c) (aTabB w fun j ↦ ShatB T h j c) [] = gtB T h w c := by
  rw [FXA_nil, aSlot_sum]
  rfl

/-- **The next claim** (O3 through `L^T`): the claim on the previous states with weights
`L^T(aFunctional …)` has the pivoted value `m₀B̃₀ + m₁B̃₁ + βÃ₀ + β²(Ã₁ − c₁)` at `t = ShatB T h · c`. -/
theorem aFun_claimSumB [CharP F 2] (T : States) (h : ℕ) (c w p : List F) (m0 m1 beta : F) :
    claimSumB T h c (linearTransposeF (aFunctional w p m0 m1 beta)) =
      m0 * aMle (aTabB w fun j ↦ ShatB T h j c) 0 p + m1 * aMle (aTabB w fun j ↦ ShatB T h j c) 1 p +
        beta * aMle (aTabA fun j ↦ ShatB T h j c) 0 p +
          beta ^ 2 * (aMle (aTabA fun j ↦ ShatB T h j c) 1 p - aC1 p) := by
  have step1 : ∑ j ∈ range 1600, (aFunctional w p m0 m1 beta).getD j 0 * ShatB T h j c =
      ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z *
        ∑ j ∈ range 1600, (aFunctional w p m0 m1 beta).getD j 0 *
          bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) := by
    simp only [ShatB, Shat0B, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hp := aFun_pullback w p (fun j ↦ ShatB T h j c) m0 m1 beta
  rw [← hp, step1, claimSumB]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) ?_
  exact (transpose_bitsF (aFunctional w p m0 m1 beta) (T (z / 2 ^ h) (z % 2 ^ h))).symm

/-- **The pivot** (O4's hypothesis): if the terminal claim `v = Ã₀B̃₀ + Ã₁B̃₁` is false, the triples
`(v, m₀, m₁ − c)` and `(m₀B̃₀ + m₁B̃₁, Ã₀, Ã₁ − c)` differ, whatever `m₀, m₁` the prover sends. The `− c` (`c = c₁`)
cancels in the third coordinate: it is written so that the triples are exactly the coefficients `quad_escapeG`
compares (the next claim and its truth, as polynomials in `β`); `c₁` itself is pinned by `aFun_pullback`. -/
theorem aPivot_ne {v m0 m1 a0 a1 b0 b1 c : F} (hv : v ≠ a0 * b0 + a1 * b1) :
    ¬ (v = m0 * b0 + m1 * b1 ∧ m0 = a0 ∧ m1 - c = a1 - c) := by
  rintro ⟨h1, h2, h3⟩
  rw [sub_left_inj] at h3
  exact hv (by rw [h1, h2, h3])

end Identities

end Lvm6.KBB.Six
