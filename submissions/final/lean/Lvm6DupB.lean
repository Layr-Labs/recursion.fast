-- Shape B, `d2`: the sponge rows of the second copy's vestigial empty-trace signature check are read from the first
-- copy. The logical stack `dupS q`, and the weights of claims on it as weights on the committed stack.
import Lvm6SpPhase

/-!
# `d2`: duplicated sponge rows (`M = 22`)

Each copy of `Q` checks, as every P17S step does, a signature on the empty trace for a witness-sending right leaf.
In the final proof both children are SNARK proofs: that check is vestigial in both copies, and the prover gives both
the same signature. The sponge rows `3584 … 4095` of half 1 (13-bit rows `7680 … 8191`) then repeat those of half 0.

* `dupAddr a`: the cell read for stack address `a`: its twin `a - 4096` for the `SP` and `Y` sub-slots
  (`a < 225·2^13`) on the rows `a % 8192 ≥ 7680`, else `a` itself.
* `dupS q`: the logical stack `q ∘ dupAddr`. The sponge relation, the sponge claims and the views read it; the cells
  `dupAddr a ≠ a` of the committed stack are free (`comMoves0/1` put `com` pages there).
* `set1`, `pushW W`: a weight `W` on the logical stack as a weight on the committed one, for `W` supported below
  sub-slot 225 on the duplicated rows: `W(z) + z₉z₁₀z₁₁·W(z[9…12 := 1])` (characteristic 2).
* `cutW W`: `W` cut to the sub-slots below 225 (nine slot bits `13 … 21`); `pushR W = W + z₉z₁₀z₁₁·cutW W ∘ set1`: the
  same for any weight (the ring claim's covers all 256 sub-slots of the block).
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters in
/-- **A bit-linear claim on the stack** (`rf6`): a point, 64 weights `om_z` of the bit slices and a value. It is what
the Frobenius switch takes in place of 64 sent slice values: the sponge's input claim after its slot rounds
(`om = ω`), and the `W = h42` planes' contribution to the wiring equation (`om = ξ`). -/
structure BitClaim where
  /-- The point, `μ` coordinates. -/
  pt : List E2
  /-- The 64 weights of the bit slices. -/
  om : List E2
  /-- The claimed value. -/
  v : E2

open LeanVM.Parameters Finset in
/-- **A bit-linear claim holds**: `Σ_{z<64} om_z · Σ_x eq(pt, x)·bit_z(q x) = v` over the cube of `μ` variables. -/
def BitClaim.Holds (μ : ℕ) (c : BitClaim) (q : Stack) : Prop :=
  ∑ z ∈ range 64, c.om.getD z 0 * ∑ x : Fin (2 ^ μ), eqPt c.pt (boolPt μ x) * bitE (q x) z = c.v

open LeanVM.Parameters in
/-- **A slot-weighted bit claim on the stack** (`noslot`): the sponge's input claim as the GKR head leaves it,
without slot rounds: an instance point `a` (13 coordinates), the segment point `rs` (3) and the 1,600 position
weights `w` of a Keccak state (lane `l`, bit `z` at `64·l + z`). Sub-slot `o = 25·m + l < 200` of the stack (rows
`x < 2^13`, address `x + 2^13·o`) is lane `l` of segment `m`. -/
structure SlotClaim where
  /-- The instance point, 13 coordinates. -/
  a : List E2
  /-- The segment point, 3 coordinates. -/
  rs : List E2
  /-- The 1,600 position weights. -/
  w : List E2
  /-- The claimed value. -/
  v : E2

open LeanVM.Parameters Lvm.E2V in
/-- The weight of bit `z` of sub-slot `o`: `eq(rs, o / 25)·w_{64·(o mod 25) + z}` (`o < 200`, `z < 64`), else `0`. -/
def SlotClaim.om (c : SlotClaim) (o z : ℕ) : E2 :=
  if o < 200 ∧ z < 64 then eqAtF c.rs (o / 25) * c.w.getD (64 * (o % 25) + z) 0 else 0

open LeanVM.Parameters in
/-- An instance point cut or padded with zeros to 13 coordinates (the identity on 13 coordinates). -/
def padA (a : List E2) : List E2 := (a ++ List.replicate 13 0).take 13

open LeanVM.Parameters in
theorem padA_length (a : List E2) : (padA a).length = 13 := by simp [padA]

open LeanVM.Parameters in
theorem padA_of_length {a : List E2} (h : a.length = 13) : padA a = a := by
  unfold padA
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

open LeanVM.Parameters Lvm.E2V Finset in
/-- **A slot-weighted bit claim holds**: `Σ_{z<64} Σ_{o<200} om(o, z)·Σ_{x<2^13} eq(a, x)·bit_z(q(x + 2^13·o)) = v`
(`a` read on 13 coordinates, `padA`; the stack has 22 variables; `_μ` is kept for the shape of `BitClaim.Holds`). -/
def SlotClaim.Holds (_μ : ℕ) (c : SlotClaim) (q : Stack) : Prop :=
  ∑ z ∈ range 64, ∑ o ∈ range 200, c.om o z *
    ∑ x ∈ range (2 ^ 13), eqAtF (padA c.a) x * bitE (q (x + 2 ^ 13 * o)) z = c.v

end Lvm6

namespace Lvm6.Dup

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Finset

/-- The committed cell behind logical stack address `a`: on the rows `7680 … 8191` (13 bits: half 1, rows
`3584 … 4095`) of the sub-slots below 225 (`SP` states and `Y`), the same row of half 0. -/
def dupAddr (a : ℕ) : ℕ := if a < 225 * 2 ^ 13 ∧ 7680 ≤ a % 8192 then a - 4096 else a

/-- **The logical stack**: the committed stack read through `dupAddr`. -/
def dupS (q : Stack) : Stack := fun a ↦ q (dupAddr a)

/-- Coordinates `9 … 12` set to `1` (the rows `7680 … 8191` of a sub-slot). -/
def set1 (pt : List E2) : List E2 := (((pt.set 9 1).set 10 1).set 11 1).set 12 1

/-- A weight on the logical stack, as a weight on the committed stack (for weights that vanish on the cube points
`x` with `x % 8192 ≥ 7680` and `x ≥ 225·2^13`). -/
def pushW (W : List E2 → E2) (pt : List E2) : E2 :=
  W pt + pt.getD 9 0 * pt.getD 10 0 * pt.getD 11 0 * W (set1 pt)

/-- `W` cut to the sub-slots below 225: on the cube it is `W` where the nine bits `13 … 21` are below 225, else `0`
(the complement is bit 21, the aligned block `[224, 256)` and, back in, sub-slot 224). -/
def cutW (W : List E2 → E2) (pt : List E2) : E2 :=
  W pt + pt.getD 21 0 * W (pt.set 21 1) +
    (1 + pt.getD 21 0) *
      (pt.getD 18 0 * pt.getD 19 0 * pt.getD 20 0 * W ((((pt.set 18 1).set 19 1).set 20 1).set 21 0) +
        eqPt (bitsF 224 8) ((pt.drop 13).take 8) * W (pt.take 13 ++ bitsF 224 8 ++ [0]))

/-- Any weight on the logical stack, as a weight on the committed stack. -/
def pushR (W : List E2 → E2) (pt : List E2) : E2 :=
  W pt + pt.getD 9 0 * pt.getD 10 0 * pt.getD 11 0 * cutW W (set1 pt)

/-! ## The cell map -/

theorem dupAddr_le (a : ℕ) : dupAddr a ≤ a := by
  unfold dupAddr
  split_ifs <;> omega

theorem dupAddr_of_ge {a : ℕ} (h : 225 * 2 ^ 13 ≤ a) : dupAddr a = a := by
  unfold dupAddr
  rw [if_neg (by omega)]

theorem dupAddr_of_row {a : ℕ} (h : a % 8192 < 7680) : dupAddr a = a := by
  unfold dupAddr
  rw [if_neg (by omega)]

theorem dupS_of_ge (q : Stack) {a : ℕ} (h : 225 * 2 ^ 13 ≤ a) : dupS q a = q a := by
  unfold dupS
  rw [dupAddr_of_ge h]

theorem dupS_of_row (q : Stack) {a : ℕ} (h : a % 8192 < 7680) : dupS q a = q a := by
  unfold dupS
  rw [dupAddr_of_row h]

/-- Two stacks that agree below `2^22` have the same logical stack there. -/
theorem dupS_congr_lt {q q' : Stack} (h : ∀ i < 2 ^ 22, q i = q' i) {a : ℕ} (ha : a < 2 ^ 22) :
    dupS q a = dupS q' a :=
  h _ (lt_of_le_of_lt (dupAddr_le a) ha)

/-! ## Cube points: coordinates, set coordinates, splits -/

theorem boolPt_length (μ x : ℕ) : (boolPt μ x).length = μ := by simp [boolPt]

theorem boolPt_getD : ∀ (i μ x : ℕ), i < μ → (boolPt μ x).getD i 0 = if x / 2 ^ i % 2 = 1 then 1 else 0
  | 0, μ + 1, x, _ => by
    rw [boolPt_succ, List.getD_cons_zero, pow_zero, Nat.div_one]
  | i + 1, μ + 1, x, h => by
    rw [boolPt_succ, List.getD_cons_succ, boolPt_getD i μ (x / 2) (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

theorem boolPt_set_one : ∀ (i μ x : ℕ), i < μ →
    (boolPt μ x).set i 1 = boolPt μ (if x / 2 ^ i % 2 = 1 then x else x + 2 ^ i)
  | 0, μ + 1, x, _ => by
    rw [boolPt_succ, boolPt_succ, List.set_cons_zero, pow_zero, Nat.div_one]
    have h1 : (if x % 2 = 1 then x else x + 1) % 2 = 1 := by split_ifs <;> omega
    have h2 : (if x % 2 = 1 then x else x + 1) / 2 = x / 2 := by split_ifs <;> omega
    rw [h1, h2, if_pos rfl]
  | i + 1, μ + 1, x, h => by
    have hd : x / 2 / 2 ^ i = x / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [boolPt_succ, boolPt_succ, List.set_cons_succ, boolPt_set_one i μ (x / 2) (by omega), hd]
    have h1 : (if x / 2 ^ (i + 1) % 2 = 1 then x else x + 2 ^ (i + 1)) % 2 = x % 2 := by
      split_ifs
      · rfl
      · rw [pow_succ']; omega
    have h2 : (if x / 2 ^ (i + 1) % 2 = 1 then x else x + 2 ^ (i + 1)) / 2 =
        if x / 2 ^ (i + 1) % 2 = 1 then x / 2 else x / 2 + 2 ^ i := by
      split_ifs
      · rfl
      · rw [pow_succ']; omega
    rw [h1, h2]

theorem boolPt_set_zero : ∀ (i μ x : ℕ), i < μ →
    (boolPt μ x).set i 0 = boolPt μ (if x / 2 ^ i % 2 = 1 then x - 2 ^ i else x)
  | 0, μ + 1, x, _ => by
    rw [boolPt_succ, boolPt_succ, List.set_cons_zero, pow_zero, Nat.div_one]
    have h1 : ¬ (if x % 2 = 1 then x - 1 else x) % 2 = 1 := by split_ifs <;> omega
    have h2 : (if x % 2 = 1 then x - 1 else x) / 2 = x / 2 := by split_ifs <;> omega
    rw [if_neg h1, h2]
  | i + 1, μ + 1, x, h => by
    have hd : x / 2 / 2 ^ i = x / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [boolPt_succ, boolPt_succ, List.set_cons_succ, boolPt_set_zero i μ (x / 2) (by omega), hd]
    have hge : x / 2 ^ (i + 1) % 2 = 1 → 2 * 2 ^ i ≤ x := by
      intro hc
      by_contra hlt
      rw [Nat.div_eq_of_lt (by rw [pow_succ']; omega)] at hc
      omega
    have h1 : (if x / 2 ^ (i + 1) % 2 = 1 then x - 2 ^ (i + 1) else x) % 2 = x % 2 := by
      split_ifs with hc
      · have := hge hc
        rw [pow_succ']; omega
      · rfl
    have h2 : (if x / 2 ^ (i + 1) % 2 = 1 then x - 2 ^ (i + 1) else x) / 2 =
        if x / 2 ^ (i + 1) % 2 = 1 then x / 2 - 2 ^ i else x / 2 := by
      split_ifs with hc
      · have := hge hc
        rw [pow_succ']; omega
      · rfl
    rw [h1, h2]

theorem boolPt_add : ∀ (a b x : ℕ), boolPt (a + b) x = boolPt a x ++ boolPt b (x / 2 ^ a)
  | 0, b, x => by simp [boolPt]
  | a + 1, b, x => by
    rw [Nat.add_right_comm, boolPt_succ, boolPt_succ, boolPt_add a b (x / 2), Nat.div_div_eq_div_mul, ← pow_succ',
      List.cons_append]

theorem boolPt_mod : ∀ (μ x : ℕ), boolPt μ (x % 2 ^ μ) = boolPt μ x
  | 0, _ => by simp [boolPt]
  | μ + 1, x => by
    rw [boolPt_succ, boolPt_succ, pow_succ, mul_comm (2 ^ μ) 2, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      boolPt_mod μ (x / 2)]

theorem bitsF_eq_boolPt : ∀ (m z : ℕ), (bitsF z m : List E2) = boolPt m z
  | 0, _ => by simp [bitsF, boolPt]
  | m + 1, z => by rw [bitsF, boolPt_succ, bitsF_eq_boolPt m (z / 2)]

theorem getD_set_ne (p : List E2) {i j : ℕ} (h : i ≠ j) (c : E2) : (p.set i c).getD j 0 = p.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- `set1` of a cube point whose bits `9 … 11` are set: bit 12 set too. -/
theorem set1_boolPt (x : ℕ) (h : 3584 ≤ x % 4096) :
    set1 (boolPt 22 x) = boolPt 22 (if x % 8192 < 4096 then x + 4096 else x) := by
  have e9 : (boolPt 22 x).set 9 1 = boolPt 22 x := by
    rw [boolPt_set_one 9 22 x (by norm_num), if_pos (by omega)]
  have e10 : (boolPt 22 x).set 10 1 = boolPt 22 x := by
    rw [boolPt_set_one 10 22 x (by norm_num), if_pos (by omega)]
  have e11 : (boolPt 22 x).set 11 1 = boolPt 22 x := by
    rw [boolPt_set_one 11 22 x (by norm_num), if_pos (by omega)]
  unfold set1
  rw [e9, e10, e11, boolPt_set_one 12 22 x (by norm_num)]
  congr 1
  split_ifs <;> omega

/-- **`pushW` on the cube**: nothing on the duplicated rows, both cells' weights on their twins. -/
theorem pushW_cube (W : List E2 → E2) (x : ℕ) :
    pushW W (boolPt 22 x) =
      if 7680 ≤ x % 8192 then 0
      else if 3584 ≤ x % 4096 then W (boolPt 22 x) + W (boolPt 22 (x + 4096))
      else W (boolPt 22 x) := by
  unfold pushW
  rw [boolPt_getD 9 22 x (by norm_num), boolPt_getD 10 22 x (by norm_num), boolPt_getD 11 22 x (by norm_num)]
  by_cases h : 3584 ≤ x % 4096
  · have c9 : x / 2 ^ 9 % 2 = 1 := by omega
    have c10 : x / 2 ^ 10 % 2 = 1 := by omega
    have c11 : x / 2 ^ 11 % 2 = 1 := by omega
    rw [set1_boolPt x h, if_pos c9, if_pos c10, if_pos c11, mul_one, mul_one, one_mul]
    by_cases h2 : x % 8192 < 4096
    · have c1 : ¬ 7680 ≤ x % 8192 := by omega
      rw [if_pos h2, if_neg c1, if_pos h]
    · have c1 : 7680 ≤ x % 8192 := by omega
      rw [if_neg h2, if_pos c1]
      exact CharTwo.add_self_eq_zero _
  · have hz : ((if x / 2 ^ 9 % 2 = 1 then (1 : E2) else 0) * (if x / 2 ^ 10 % 2 = 1 then 1 else 0) *
        (if x / 2 ^ 11 % 2 = 1 then 1 else 0)) = 0 := by
      split_ifs <;> first | (exfalso; omega) | simp
    have c1 : ¬ 7680 ≤ x % 8192 := by omega
    rw [hz, zero_mul, add_zero, if_neg c1, if_neg h]

/-! ## Sums over the cube -/

/-- A sum over the cube, pair by pair of twin cells (characteristic 2). -/
theorem sum_twin (A B : ℕ → E2)
    (h : ∀ x, x < 2 ^ 22 → x % 8192 < 4096 → A x + A (x + 4096) = B x + B (x + 4096)) :
    ∑ x ∈ range (2 ^ 22), A x = ∑ x ∈ range (2 ^ 22), B x := by
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  have hz : ∑ x ∈ range (2 ^ 22), (A x + B x) = 0 := by
    refine Finset.sum_involution (fun x _ ↦ if x % 8192 < 4096 then x + 4096 else x - 4096) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_range.1 hx
      by_cases hlt : x % 8192 < 4096
      · have e := h x hx' hlt
        simp only [if_pos hlt]
        linear_combination e + (B x + B (x + 4096)) * h2
      · have e := h (x - 4096) (by omega) (by omega)
        rw [show x - 4096 + 4096 = x by omega] at e
        simp only [if_neg hlt]
        linear_combination e + (B (x - 4096) + B x) * h2
    · intro x _ _
      by_cases hlt : x % 8192 < 4096
      · simp only [if_pos hlt]; omega
      · simp only [if_neg hlt]; omega
    · intro x hx
      have hx' := Finset.mem_range.1 hx
      rw [Finset.mem_range]
      by_cases hlt : x % 8192 < 4096
      · simp only [if_pos hlt]; omega
      · simp only [if_neg hlt]; omega
    · intro x _
      by_cases hlt : x % 8192 < 4096
      · have h' : ¬ (x + 4096) % 8192 < 4096 := by omega
        simp only [if_pos hlt, if_neg h']; omega
      · have h' : (x - 4096) % 8192 < 4096 := by omega
        simp only [if_neg hlt, if_pos h']; omega
  rw [Finset.sum_add_distrib] at hz
  linear_combination hz - (∑ x ∈ range (2 ^ 22), B x) * h2

/-- **A pushed weight against the committed stack is the weight against the logical stack**, for a weight that
vanishes on the duplicated rows of the sub-slots from 225 on. -/
theorem sum_pushW (W : List E2 → E2)
    (hW : ∀ x, x < 2 ^ 22 → 7680 ≤ x % 8192 → 225 * 2 ^ 13 ≤ x → W (boolPt 22 x) = 0) (q : Stack) :
    ∑ x : Fin (2 ^ 22), pushW W (boolPt 22 x) * algebraMap K E2 (q x) =
      ∑ x : Fin (2 ^ 22), W (boolPt 22 x) * algebraMap K E2 (dupS q x) := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ pushW W (boolPt 22 x) * algebraMap K E2 (q x)),
    Fin.sum_univ_eq_sum_range (fun x ↦ W (boolPt 22 x) * algebraMap K E2 (dupS q x))]
  refine sum_twin _ _ fun x hx hlt ↦ ?_
  have c1 : ¬ 7680 ≤ x % 8192 := by omega
  rw [pushW_cube W x, pushW_cube W (x + 4096), if_neg c1, dupS_of_row q (a := x) (by omega)]
  by_cases h1 : 3584 ≤ x % 4096
  · have c2 : 7680 ≤ (x + 4096) % 8192 := by omega
    rw [if_pos h1, if_pos c2, zero_mul, add_zero]
    by_cases h2 : x + 4096 < 225 * 2 ^ 13
    · have hd : dupS q (x + 4096) = q x := by
        unfold dupS dupAddr
        rw [if_pos ⟨h2, by omega⟩, Nat.add_sub_cancel]
      rw [hd]
      ring
    · rw [hW (x + 4096) (by omega) (by omega) (by omega)]
      ring
  · have c2 : ¬ 7680 ≤ (x + 4096) % 8192 := by omega
    have c3 : ¬ 3584 ≤ (x + 4096) % 4096 := by omega
    rw [if_neg h1, if_neg c2, if_neg c3, dupS_of_row q (a := x + 4096) (by omega)]

/-- A weight that vanishes on the duplicated cells sees the same stack. -/
theorem sum_dupS_of_zero (W : List E2 → E2)
    (hW : ∀ x, x < 2 ^ 22 → 7680 ≤ x % 8192 → x < 225 * 2 ^ 13 → W (boolPt 22 x) = 0) (q : Stack) :
    ∑ x : Fin (2 ^ 22), W (boolPt 22 x) * algebraMap K E2 (dupS q x) =
      ∑ x : Fin (2 ^ 22), W (boolPt 22 x) * algebraMap K E2 (q x) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (x : ℕ) < 225 * 2 ^ 13 ∧ 7680 ≤ (x : ℕ) % 8192
  · rw [hW x x.2 h.2 h.1, zero_mul, zero_mul]
  · have hd : dupAddr x = x := by
      unfold dupAddr
      rw [if_neg h]
    unfold dupS
    rw [hd]

/-- **`cutW` on the cube**: the weight on the sub-slots below 225, zero from 225 on. -/
theorem cutW_cube (W : List E2 → E2) (x : ℕ) (hx : x < 2 ^ 22) :
    cutW W (boolPt 22 x) = if x / 2 ^ 13 < 225 then W (boolPt 22 x) else 0 := by
  have h11 : (1 : E2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hs : boolPt 22 x = boolPt 13 x ++ boolPt 9 (x / 2 ^ 13) := boolPt_add 13 9 x
  have ht : (boolPt 22 x).take 13 = boolPt 13 x := by
    rw [hs, List.take_left' (boolPt_length 13 x)]
  have hdr : ((boolPt 22 x).drop 13).take 8 = boolPt 8 (x / 2 ^ 13) := by
    rw [hs, List.drop_left' (boolPt_length 13 x), boolPt_add 8 1 (x / 2 ^ 13),
      List.take_left' (boolPt_length 8 _)]
  have he : eqPt (bitsF 224 8) (boolPt 8 (x / 2 ^ 13)) = if x / 2 ^ 13 % 2 ^ 8 = 224 then 1 else 0 := by
    rw [SP.eqPtN (bitsF_length 224 8) (x / 2 ^ 13), eqAtF_mod, bitsF_length,
      eqAtF_bitsF_lt (by norm_num) (Nat.mod_lt _ (by norm_num))]
  have h224 : boolPt 13 x ++ bitsF 224 8 ++ [0] = boolPt 22 (x % 8192 + 8192 * 224) := by
    rw [boolPt_add 13 9 (x % 8192 + 8192 * 224), boolPt_add 8 1, bitsF_eq_boolPt, List.append_assoc,
      ← boolPt_mod 13 (x % 8192 + 8192 * 224), ← boolPt_mod 13 x]
    have e1 : (x % 8192 + 8192 * 224) % 2 ^ 13 = x % 2 ^ 13 := by omega
    have e2 : (x % 8192 + 8192 * 224) / 2 ^ 13 = 224 := by omega
    rw [e1, e2]
    rfl
  unfold cutW
  rw [ht, hdr, he, h224, boolPt_getD 21 22 x (by norm_num), boolPt_getD 18 22 x (by norm_num),
    boolPt_getD 19 22 x (by norm_num), boolPt_getD 20 22 x (by norm_num)]
  by_cases hk : 2 ^ 21 ≤ x
  · -- sub-slots 256 … 511: bit 21 is set
    have b21 : x / 2 ^ 21 % 2 = 1 := by omega
    have s21 : (boolPt 22 x).set 21 1 = boolPt 22 x := by
      rw [boolPt_set_one 21 22 x (by norm_num), if_pos b21]
    have hc : ¬ x / 2 ^ 13 < 225 := by omega
    simp only [if_pos b21, s21, if_neg hc, h11, zero_mul, one_mul, CharTwo.add_self_eq_zero]
  · have b21 : ¬ x / 2 ^ 21 % 2 = 1 := by omega
    simp only [if_neg b21, zero_mul, add_zero, one_mul]
    by_cases hlo : x / 2 ^ 13 < 224
    · have hz : ((if x / 2 ^ 18 % 2 = 1 then (1 : E2) else 0) * (if x / 2 ^ 19 % 2 = 1 then 1 else 0) *
          (if x / 2 ^ 20 % 2 = 1 then 1 else 0)) = 0 := by
        split_ifs <;> first | (exfalso; omega) | simp
      have c1 : ¬ x / 2 ^ 13 % 2 ^ 8 = 224 := by omega
      have c2 : x / 2 ^ 13 < 225 := by omega
      rw [hz, zero_mul, zero_add, if_neg c1, zero_mul, add_zero, if_pos c2]
    · have c18 : x / 2 ^ 18 % 2 = 1 := by omega
      have c19 : x / 2 ^ 19 % 2 = 1 := by omega
      have c20 : x / 2 ^ 20 % 2 = 1 := by omega
      have e18 : (boolPt 22 x).set 18 1 = boolPt 22 x := by
        rw [boolPt_set_one 18 22 x (by norm_num), if_pos c18]
      have e19 : (boolPt 22 x).set 19 1 = boolPt 22 x := by
        rw [boolPt_set_one 19 22 x (by norm_num), if_pos c19]
      have e20 : (boolPt 22 x).set 20 1 = boolPt 22 x := by
        rw [boolPt_set_one 20 22 x (by norm_num), if_pos c20]
      have e21 : (boolPt 22 x).set 21 0 = boolPt 22 x := by
        rw [boolPt_set_zero 21 22 x (by norm_num), if_neg b21]
      rw [if_pos c18, if_pos c19, if_pos c20, e18, e19, e20, e21, mul_one, mul_one, one_mul]
      by_cases h4 : x / 2 ^ 13 = 224
      · have c1 : x / 2 ^ 13 % 2 ^ 8 = 224 := by omega
        have c2 : x / 2 ^ 13 < 225 := by omega
        rw [if_pos c1, one_mul, show x % 8192 + 8192 * 224 = x by omega, if_pos c2,
          CharTwo.add_self_eq_zero, add_zero]
      · have c1 : ¬ x / 2 ^ 13 % 2 ^ 8 = 224 := by omega
        have c2 : ¬ x / 2 ^ 13 < 225 := by omega
        rw [if_neg c1, zero_mul, add_zero, if_neg c2]
        exact CharTwo.add_self_eq_zero _

/-- **A cut and pushed weight against the committed stack is the weight against the logical stack**, for every
weight. -/
theorem sum_pushR (W : List E2 → E2) (q : Stack) :
    ∑ x : Fin (2 ^ 22), pushR W (boolPt 22 x) * algebraMap K E2 (q x) =
      ∑ x : Fin (2 ^ 22), W (boolPt 22 x) * algebraMap K E2 (dupS q x) := by
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  have hp : ∀ pt, pushR W pt = (W pt + cutW W pt) + pushW (cutW W) pt := fun pt ↦ by
    unfold pushR pushW
    linear_combination (-cutW W pt) * h2
  have e1 := sum_pushW (cutW W) (fun x hx _ hk ↦ by
    rw [cutW_cube W x hx, if_neg (by omega)]) q
  have e2 := sum_dupS_of_zero (fun pt ↦ W pt + cutW W pt) (fun x hx _ hk ↦ by
    show W (boolPt 22 x) + cutW W (boolPt 22 x) = 0
    rw [cutW_cube W x hx, if_pos (by omega)]
    exact CharTwo.add_self_eq_zero _) q
  calc ∑ x : Fin (2 ^ 22), pushR W (boolPt 22 x) * algebraMap K E2 (q x)
      = ∑ x : Fin (2 ^ 22), (W (boolPt 22 x) + cutW W (boolPt 22 x)) * algebraMap K E2 (q x) +
          ∑ x : Fin (2 ^ 22), pushW (cutW W) (boolPt 22 x) * algebraMap K E2 (q x) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hp]; ring
    _ = ∑ x : Fin (2 ^ 22), (W (boolPt 22 x) + cutW W (boolPt 22 x)) * algebraMap K E2 (dupS q x) +
          ∑ x : Fin (2 ^ 22), cutW W (boolPt 22 x) * algebraMap K E2 (dupS q x) := by rw [e1, e2]
    _ = ∑ x : Fin (2 ^ 22), W (boolPt 22 x) * algebraMap K E2 (dupS q x) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by
          linear_combination (cutW W (boolPt 22 x) * algebraMap K E2 (dupS q x)) * h2

/-- **A pushed claim holds of the committed stack iff the claim holds of the logical stack.** -/
theorem holds_pushW (W : List E2 → E2)
    (hW : ∀ x, x < 2 ^ 22 → 7680 ≤ x % 8192 → 225 * 2 ^ 13 ≤ x → W (boolPt 22 x) = 0) (v : E2) (q : Stack) :
    StackClaim6.Holds 22 (pushW W, v) q ↔ StackClaim6.Holds 22 (W, v) (dupS q) := by
  unfold StackClaim6.Holds
  dsimp only
  rw [sum_pushW W hW q]

/-- **A cut and pushed claim holds of the committed stack iff the claim holds of the logical stack.** -/
theorem holds_pushR (W : List E2 → E2) (v : E2) (q : Stack) :
    StackClaim6.Holds 22 (pushR W, v) q ↔ StackClaim6.Holds 22 (W, v) (dupS q) := by
  unfold StackClaim6.Holds
  dsimp only
  rw [sum_pushR W q]

/-! ## Multiaffinity -/

theorem isMA_cons {μ : ℕ} {f : List E2 → E2} (h : IsMA (μ + 1) f) (c : E2) : IsMA μ (fun p ↦ f (c :: p)) := by
  obtain ⟨haff, h0, h1⟩ := h
  exact ((h0.smul (1 + c)).add (h1.smul c)).congr fun p hp ↦ (haff c p hp).symm

theorem isMA_set : ∀ (i : ℕ) (c : E2) {μ : ℕ} {f : List E2 → E2}, IsMA μ f → IsMA μ (fun p ↦ f (p.set i c))
  | _, _, 0, _, _ => trivial
  | 0, c, μ + 1, f, h => by
    refine ⟨fun t p _ ↦ ?_, ?_, ?_⟩
    · simp only [List.set_cons_zero]
      linear_combination (-(t * f (c :: p))) * two_eq_zero_E2
    · simpa only [List.set_cons_zero] using isMA_cons h c
    · simpa only [List.set_cons_zero] using isMA_cons h c
  | i + 1, c, μ + 1, f, h => by
    obtain ⟨haff, h0, h1⟩ := h
    refine ⟨fun t p hp ↦ ?_, ?_, ?_⟩
    · simp only [List.set_cons_succ]
      exact haff t _ (by simpa using hp)
    · simpa only [List.set_cons_succ] using isMA_set i c h0
    · simpa only [List.set_cons_succ] using isMA_set i c h1

theorem isMA_getD_mul : ∀ (i : ℕ) (c : E2) {μ : ℕ} {f : List E2 → E2}, IsMA μ f →
    IsMA μ (fun p ↦ p.getD i 0 * f (p.set i c))
  | _, _, 0, _, _ => trivial
  | 0, c, μ + 1, f, h => by
    refine ⟨fun t p _ ↦ ?_, ?_, ?_⟩
    · simp only [List.getD_cons_zero, List.set_cons_zero]
      ring
    · simpa only [List.getD_cons_zero, List.set_cons_zero, zero_mul] using isMA_const 0 μ
    · simpa only [List.getD_cons_zero, List.set_cons_zero, one_mul] using isMA_cons h c
  | i + 1, c, μ + 1, f, h => by
    obtain ⟨haff, h0, h1⟩ := h
    refine ⟨fun t p hp ↦ ?_, ?_, ?_⟩
    · simp only [List.getD_cons_succ, List.set_cons_succ]
      rw [haff t _ (by simpa using hp)]
      ring
    · simpa only [List.getD_cons_succ, List.set_cons_succ] using isMA_getD_mul i c h0
    · simpa only [List.getD_cons_succ, List.set_cons_succ] using isMA_getD_mul i c h1

theorem isMA_one_add_getD_mul : ∀ (i : ℕ) (c : E2) {μ : ℕ} {f : List E2 → E2}, IsMA μ f →
    IsMA μ (fun p ↦ (1 + p.getD i 0) * f (p.set i c))
  | _, _, 0, _, _ => trivial
  | 0, c, μ + 1, f, h => by
    refine ⟨fun t p _ ↦ ?_, ?_, ?_⟩
    · simp only [List.getD_cons_zero, List.set_cons_zero]
      linear_combination (-(t * f (c :: p))) * two_eq_zero_E2
    · simpa only [List.getD_cons_zero, List.set_cons_zero, add_zero, one_mul] using isMA_cons h c
    · refine (isMA_const 0 μ).congr fun p _ ↦ ?_
      simp only [List.getD_cons_zero, List.set_cons_zero]
      linear_combination (-f (c :: p)) * two_eq_zero_E2
  | i + 1, c, μ + 1, f, h => by
    obtain ⟨haff, h0, h1⟩ := h
    refine ⟨fun t p hp ↦ ?_, ?_, ?_⟩
    · simp only [List.getD_cons_succ, List.set_cons_succ]
      rw [haff t _ (by simpa using hp)]
      ring
    · simpa only [List.getD_cons_succ, List.set_cons_succ] using isMA_one_add_getD_mul i c h0
    · simpa only [List.getD_cons_succ, List.set_cons_succ] using isMA_one_add_getD_mul i c h1

/-- A multiaffine weight with its last coordinates fixed. -/
theorem isMA_append_const : ∀ (k : ℕ) {m : ℕ} {W : List E2 → E2} (s : List E2), s.length = m →
    IsMA (k + m) W → IsMA k (fun a ↦ W (a ++ s))
  | 0, _, _, _, _, _ => trivial
  | k + 1, m, W, s, hs, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨haff, h0, h1⟩ := h
    refine ⟨fun t p hp ↦ ?_, isMA_append_const k s hs h0, isMA_append_const k s hs h1⟩
    simp only [List.cons_append]
    exact haff t _ (by simp [hp, hs])

/-- The three duplicated-row coordinates times a weight at `set1`. -/
theorem isMA_rows {μ : ℕ} {W : List E2 → E2} (h : IsMA μ W) :
    IsMA μ (fun p ↦ p.getD 9 0 * p.getD 10 0 * p.getD 11 0 * W (set1 p)) := by
  refine (isMA_getD_mul 9 1 (isMA_getD_mul 10 1 (isMA_getD_mul 11 1 (isMA_set 12 1 h)))).congr fun p _ ↦ ?_
  unfold set1
  rw [getD_set_ne p (by norm_num : 9 ≠ 10), getD_set_ne _ (by norm_num : 10 ≠ 11),
    getD_set_ne p (by norm_num : 9 ≠ 11)]
  ring

/-- **A pushed weight is multiaffine.** -/
theorem isMA_pushW {μ : ℕ} {W : List E2 → E2} (h : IsMA μ W) : IsMA μ (pushW W) :=
  h.add (isMA_rows h)

/-- **A cut weight is multiaffine** (22 coordinates). -/
theorem isMA_cutW {W : List E2 → E2} (h : IsMA 22 W) : IsMA 22 (cutW W) := by
  have hB : IsMA 22 (fun p ↦ p.getD 21 0 * W (p.set 21 1)) := isMA_getD_mul 21 1 h
  have hC : IsMA 22 (fun p : List E2 ↦ (1 + p.getD 21 0) * (p.getD 18 0 * p.getD 19 0 * p.getD 20 0 *
      W ((((p.set 18 1).set 19 1).set 20 1).set 21 0))) := by
    refine (isMA_getD_mul 18 1 (isMA_getD_mul 19 1 (isMA_getD_mul 20 1
      (isMA_one_add_getD_mul 21 0 h)))).congr fun p _ ↦ ?_
    rw [getD_set_ne p (by norm_num : 18 ≠ 19), getD_set_ne _ (by norm_num : 19 ≠ 20),
      getD_set_ne p (by norm_num : 18 ≠ 20), getD_set_ne _ (by norm_num : 20 ≠ 21),
      getD_set_ne _ (by norm_num : 19 ≠ 21), getD_set_ne p (by norm_num : 18 ≠ 21)]
    ring
  have h1 : IsMA 1 (fun c : List E2 ↦ 1 + c.getD 0 0) :=
    ((isMA_const 1 1).add (isMA_getD_mul 0 0 (isMA_const 1 1))).congr fun c _ ↦ by ring
  have h9 : IsMA (8 + 1) (fun b : List E2 ↦ eqPt (bitsF 224 8) (b.take 8) * (1 + (b.drop 8).getD 0 0)) :=
    IsMA.mul_split h1 8 (isMA_eqPt (bitsF 224 8) 8)
  have h13 : IsMA 13 (fun a : List E2 ↦ W (a ++ (bitsF 224 8 ++ [0]))) :=
    isMA_append_const 13 (m := 9) (bitsF 224 8 ++ [0]) (by simp) h
  have hD : IsMA 22 (fun p : List E2 ↦ (1 + p.getD 21 0) * (eqPt (bitsF 224 8) ((p.drop 13).take 8) *
      W (p.take 13 ++ bitsF 224 8 ++ [0]))) := by
    refine (IsMA.mul_split h9 13 h13).congr fun p _ ↦ ?_
    have e : ((p.drop 13).drop 8).getD 0 0 = p.getD 21 0 := by
      simp [List.getD_eq_getElem?_getD]
    rw [e, List.append_assoc]
    ring
  refine (((h.add hB).add (hC.add hD))).congr fun p _ ↦ ?_
  unfold cutW
  ring

/-- **A cut and pushed weight is multiaffine** (22 coordinates). -/
theorem isMA_pushR {W : List E2 → E2} (h : IsMA 22 W) : IsMA 22 (pushR W) :=
  h.add (isMA_rows (isMA_cutW h))

end Lvm6.Dup
