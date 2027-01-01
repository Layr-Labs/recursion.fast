import SixCheckpointSlot
import Lvm6FrobK

set_option autoImplicit false

namespace Lvm6
open LeanVM.Parameters in
/-- **A slot-weighted bit claim on the stack** (`noslot`): the sponge's input claim as the GKR head leaves it,
without slot rounds: an instance point `a` (13 coordinates), the segment point `rs` (3) and the 1,600 position
weights `w` of a Keccak state (lane `l`, bit `z` at `64·l + z`). Sub-slot `o = 25·m + l < 150` of the stack (rows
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
/-- The weight of bit `z` of sub-slot `o`: `eq(rs, o / 25)·w_{64·(o mod 25) + z}` (`o < 150`, `z < 64`), else `0`. -/
def SlotClaim.om (c : SlotClaim) (o z : ℕ) : E2 :=
  if o < 150 ∧ z < 64 then KBB.Six.segmentWeight c.rs (o / 25) * c.w.getD (64 * (o % 25) + z) 0 else 0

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
/-- **A slot-weighted bit claim holds**: `Σ_{z<64} Σ_{o<150} om(o, z)·Σ_{x<2^13} eq(a, x)·bit_z(q(x + 2^13·o)) = v`
(`a` read on 13 coordinates, `padA`; the stack has 22 variables; `_μ` is kept for the shape of `BitClaim.Holds`). -/
def SlotClaim.Holds (_μ : ℕ) (c : SlotClaim) (q : Stack) : Prop :=
  ∑ z ∈ range 64, ∑ o ∈ range 150, c.om o z *
    ∑ x ∈ range (2 ^ 13), eqAtF (padA c.a) x * bitE (q (x + 2 ^ 13 * o)) z = c.v

end Lvm6

namespace Lvm6.FrobK

open LeanVM.Parameters Lvm Lvm.E2V Lvm6
open Finset

/-- `υ_k(o)`: conjugate `k` of sub-slot `o`'s 64 bit weights. -/
noncomputable def slotUps (c : SlotClaim) (o k : ℕ) : E2 := ups (fun z ↦ c.om o z) k

/-- The cell weight of a slot claim: bit `z` of address `y` (row `y mod 2^13`, sub-slot `y / 2^13`). -/
noncomputable def slotU (c : SlotClaim) (y z : ℕ) : E2 := c.om (y / 2 ^ 13) z * eqAtF (padA c.a) (y % 2 ^ 13)

/-- Conjugate `k`'s weight on cell `y`: `Σ_z τ_z·φ^k(u(y, z))`. -/
noncomputable def cellC (c : SlotClaim) (k y : ℕ) : E2 := ∑ z ∈ range 64, tau64E2 z * frobE2 k (slotU c y z)

/-- Conjugate `k` of the bundle: `Σ_{o<150} υ_k(o)·eq(φ^k(a) ‖ bits(o), ·)` (22 coordinates). -/
noncomputable def slotFac (c : SlotClaim) (k : ℕ) (X : List E2) : E2 :=
  ∑ o ∈ range 150, slotUps c o k * eqPt ((padA c.a).map (frobE2 k) ++ bitsF o 9) X

/-- **The bundle of a slot claim**: `C_k = slotFac c k`. -/
noncomputable def slotB (c : SlotClaim) : FrobB := ⟨64, slotFac c, c.v⟩

@[simp] theorem slotB_n (c : SlotClaim) : (slotB c).n = 64 := rfl

theorem slotOm_ge (c : SlotClaim) {o : ℕ} (ho : 150 ≤ o) (z : ℕ) : c.om o z = 0 := by
  unfold SlotClaim.om
  rw [if_neg (by omega)]

theorem slotUps_ge (c : SlotClaim) {o : ℕ} (ho : 150 ≤ o) (k : ℕ) : slotUps c o k = 0 := by
  unfold slotUps ups upsT
  exact Finset.sum_eq_zero fun z _ ↦ by beta_reduce; rw [slotOm_ge c ho, frobE2_zero, mul_zero]

/-- `eq` at a conjugate point is the conjugate `eq` on the cube. -/
theorem eqAtF_frob (k : ℕ) (a : List E2) (x : ℕ) : eqAtF (a.map (frobE2 k)) x = frobE2 k (eqAtF a x) := by
  have h1 := K.eqPt_boolPt (a.map (frobE2 k)) x
  rw [List.length_map] at h1
  rw [← h1, ← K.eqPt_boolPt a x, frobE2_eqPt, map_frobE2_boolPt]

/-- **A conjugate weight of the bundle at a cube point** is `Σ_z τ_z·φ^k(u(y, z))`. -/
theorem slotFac_bool (c : SlotClaim) (k : ℕ) {y : ℕ} (hy : y < 2 ^ 22) :
    slotFac c k (boolPt 22 y) = cellC c k y := by
  have ha := padA_length c.a
  have hyo : y / 2 ^ 13 < 2 ^ 9 := by omega
  have hterm : ∀ o ∈ range 150, slotUps c o k * eqPt ((padA c.a).map (frobE2 k) ++ bitsF o 9) (boolPt 22 y) =
      if y / 2 ^ 13 = o then slotUps c o k * eqAtF ((padA c.a).map (frobE2 k)) y else 0 := by
    intro o ho
    have ho' := Finset.mem_range.1 ho
    have hlen : ((padA c.a).map (frobE2 k) ++ bitsF o 9 : List E2).length = 22 := by simp [ha]
    rw [SP.eqPtN hlen, eqAtF_append, List.length_map, ha, eqAtF_bitsF_lt (by omega) hyo]
    split_ifs <;> ring
  unfold slotFac
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hR : cellC c k y = slotUps c (y / 2 ^ 13) k * eqAtF ((padA c.a).map (frobE2 k)) y := by
    unfold cellC slotU slotUps ups upsT
    rw [eqAtF_frob, eqAtF_mod (padA c.a) y, ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [frobE2_mul]; ring
  rw [hR]
  split_ifs with h
  · rfl
  · rw [slotUps_ge c (by simpa using h), zero_mul]

/-- **The slot bundle's sum is the bit-weighted sum of the stack** (the master identity). -/
theorem slotB_sumOn (c : SlotClaim) (q : Stack) :
    (slotB c).sumOn 22 q = ∑ y : Fin (2 ^ 22), ∑ z ∈ range 64, slotU c y z * bitE (q y) z := by
  have hk : ∀ k, dotM 22 ((slotB c).C k) q =
      ∑ y : Fin (2 ^ 22), (∑ z ∈ range 64, tau64E2 z * frobE2 k (slotU c y z)) * algebraMap K E2 (q y) :=
    fun k ↦ Finset.sum_congr rfl fun y _ ↦ by
      show slotFac c k (boolPt 22 y) * _ = _
      rw [slotFac_bool c k y.2]
      rfl
  show ∑ k ∈ range 64, invFrobE2 k (dotM 22 ((slotB c).C k) q) = _
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (invFrobE2 k) (hk k)]
  exact master64 22 q (fun y z ↦ slotU c y z)

/-- **The slot bundle holds iff the slot claim does.** -/
theorem slotB_holds_iff (c : SlotClaim) (q : Stack) : (slotB c).Holds 22 q ↔ c.Holds 22 q := by
  rw [FrobB.holds_iff_sumOn, slotB_sumOn c]
  have e : ∑ y : Fin (2 ^ 22), ∑ z ∈ range 64, slotU c y z * bitE (q y) z =
      ∑ z ∈ range 64, ∑ o ∈ range 150, c.om o z *
        ∑ x ∈ range (2 ^ 13), eqAtF (padA c.a) x * bitE (q (x + 2 ^ 13 * o)) z := by
    rw [Fin.sum_univ_eq_sum_range (fun y ↦ ∑ z ∈ range 64, slotU c y z * bitE (q y) z), Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show (22 : ℕ) = 9 + 13 from rfl, pow_add, sum_range_mulK]
    rw [show (2 : ℕ) ^ 9 = 150 + 362 from rfl, Finset.sum_range_add]
    have htail : ∑ o ∈ range 362, ∑ x ∈ range (2 ^ 13),
        slotU c (2 ^ 13 * (150 + o) + x) z * bitE (q (2 ^ 13 * (150 + o) + x)) z = 0 :=
      Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_range.1 hx
        rw [slotU, show (2 ^ 13 * (150 + o) + x) / 2 ^ 13 = 150 + o by omega, slotOm_ge c (by omega),
          zero_mul, zero_mul]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [slotU, show (2 ^ 13 * o + x) / 2 ^ 13 = o by omega, show (2 ^ 13 * o + x) % 2 ^ 13 = x by omega,
      show 2 ^ 13 * o + x = x + 2 ^ 13 * o by ring]
    ring
  rw [e]
  exact Iff.rfl

/-- Sums over `range n` of multiaffine weights are multiaffine. -/
theorem isMA_rangeSum {μ : ℕ} (F : ℕ → List E2 → E2) (h : ∀ o, IsMA μ (F o)) :
    ∀ n, IsMA μ (fun p ↦ ∑ o ∈ range n, F o p)
  | 0 => (isMA_const 0 μ).congr fun p _ ↦ by simp
  | n + 1 => ((isMA_rangeSum F h n).add (h n)).congr fun p _ ↦ by rw [Finset.sum_range_succ]

/-- **The slot bundle's weights are multiaffine** on 22 coordinates. -/
theorem slotB_ma (c : SlotClaim) : (slotB c).MA 22 := fun k ↦
  isMA_rangeSum (fun o p ↦ slotUps c o k * eqPt ((padA c.a).map (frobE2 k) ++ bitsF o 9) p)
    (fun o ↦ (isMA_eqPt _ 22).smul _) 150

end Lvm6.FrobK
