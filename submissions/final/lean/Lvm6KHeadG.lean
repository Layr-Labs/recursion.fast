-- New for lvm6 shallow sponge GKR (G3): the head of the Keccak reduction with `2^k` segments
-- (`kHeadK`): the start over `25·2^k` mismatches, `c_st`, the `d` layers, the opening of the
-- committed segment inputs on `2^sb` slots.
import Lvm6KHead
import Lvm6KLayerG

/-!
# The head of the reduction with `2^k` segments

`kHead6` (`Lvm6KProg`) with `2^k` segments of `d` rounds (`SegShape`) and `2^sb` slots, `25·2^k ≤
2^sb`. Segment `m`'s input is committed on slots `25m … 25m + 24`; the inputs of segments
`1 … 2^k - 1` are opened at `c_st` and at the end of the head.

* the start: the mismatch table `startDeltaK` (index `m + 2^k·ℓ`, `k + 5` coordinates),
  `claims_of_zeroOnK`, the committed share `OpenTrueK`, `firstClaimK_sum`, `zeroOn_of_firstK`,
  `firstClaimSK_shape`;
* the opening of the segment inputs: `wmK`, `WmK`, `QmK`, `FmK`, `FmK_nil`, `WmK_eq` (the closed
  form `midWtK`), `QmK_full`;
* `gSegK` (the start group's grind), `kHeadK`, **`headSpecK`**;
* `kHeadK_v1`: at `SegShape.v1` and six slot bits the program is `kHead6 P 25`; `headSpec_v1`,
  `headSpec_d6`, `headSpec_d3`: the generic hypotheses hold at 12 × 2, 6 × 4 and 3 × 8.
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape stAt sbit statesOfS laneWord segStateS)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Shape facts -/

theorem SegShape.d_pos (g : SegShape) : 0 < g.d := by
  rcases Nat.eq_zero_or_pos g.d with h | h
  · have := g.hd; rw [h, zero_mul] at this; exact absurd this (by norm_num)
  · exact h

theorem SegShape.k_le (g : SegShape) : g.k ≤ 3 := by
  by_contra hk
  have h16 : 2 ^ 4 ∣ 24 :=
    (Nat.pow_dvd_pow 2 (by omega : 4 ≤ g.k)).trans ⟨g.d, by rw [← g.hd, mul_comm]⟩
  norm_num at h16

theorem SegShape.one_le_pow (g : SegShape) : 1 ≤ 2 ^ g.k := Nat.one_le_two_pow

/-- The start group's grind: numerator `k + 5` (`gSeg = 3` for `k ≤ 2`, `4` for `k = 3`). -/
def gSegK (g : SegShape) : ℕ := if g.k ≤ 2 then 3 else 4

theorem gSegK_le (g : SegShape) : gSegK g ≤ 64 := by unfold gSegK; split_ifs <;> norm_num

theorem grpEps_segK (g : SegShape) : grpEps 1 (g.k + 4 + 1) (gSegK g) ≤ epsS := by
  have := g.k_le
  have := g.hk
  rcases (by omega : g.k = 1 ∨ g.k = 2 ∨ g.k = 3) with h | h | h <;>
    simp only [gSegK, h, grpEps, epsS] <;> norm_num

/-! ## Sums picking slots -/

/-- **A sum over slots of an indicator family**: the weight
`Σ_s a_s·Σ_ℓ [o = c(s, ℓ)]·b(s, ℓ)` picks the slots `c(s, ℓ)`. -/
theorem sum_pickK {n N : ℕ} (c : ℕ → ℕ → ℕ) (hc : ∀ s < n, ∀ l < 25, c s l < N) (a : ℕ → E2)
    (b : ℕ → ℕ → E2) (F : ℕ → E2) :
    ∑ o ∈ range N, (∑ s ∈ range n, a s * ∑ l ∈ range 25, if o = c s l then b s l else 0) * F o =
      ∑ s ∈ range n, a s * ∑ l ∈ range 25, b s l * F (c s l) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_ite_eq', ite_eq_left (mem_range.2 (hc s (mem_range.1 hs) l (mem_range.1 hl)))]

/-! ## The start -/

section Start

variable (g : SegShape) (h : ℕ)

/-- **The output-lane claims** at `inst` against the last segment's output. -/
def outClaimsTrueK (I : ℕ → ℕ → KeccakState) (inst output : List E2) : Prop :=
  ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateS g.sh I (2 ^ g.k - 1) g.d x) l) =
    output.getD l 0

/-- Segment `m`'s output and segment `m + 1`'s input agree at `inst`, for every `m < 2^k - 1`. -/
def midAgreeK (I : ℕ → ℕ → KeccakState) (inst : List E2) : Prop :=
  ∀ m < 2 ^ g.k - 1, ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateS g.sh I m g.d x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- `committed` opens the inputs of segments `1 … 2^k - 1` at `(segment, lanesPt)`. -/
def OpenTrueK (I : ℕ → ℕ → KeccakState) (inst segment lanesPt : List E2) (committed : E2) :
    Prop :=
  committed = ∑ m ∈ range (2 ^ g.k - 1), eqAtF segment m *
    ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- **The `25·2^k` mismatches**, index `m + 2^k·ℓ`: segment `m`'s output lane `ℓ` against segment
`m + 1`'s input, or against the claimed output for the last segment. -/
def startDeltaK (I : ℕ → ℕ → KeccakState) (inst output : List E2) (u : ℕ) : E2 :=
  if u / 2 ^ g.k < 25 then
    stepMleK h inst (fun x ↦ laneWord (segStateS g.sh I (u % 2 ^ g.k) g.d x) (u / 2 ^ g.k)) +
      (if u % 2 ^ g.k + 1 = 2 ^ g.k then output.getD (u / 2 ^ g.k) 0
        else stepMleK h inst (fun x ↦ laneWord (I (u % 2 ^ g.k + 1) x) (u / 2 ^ g.k)))
  else 0

theorem idx_divK (k : ℕ) {m : ℕ} (hm : m < 2 ^ k) (l : ℕ) : (m + 2 ^ k * l) / 2 ^ k = l := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add]

theorem idx_modK (k : ℕ) {m : ℕ} (hm : m < 2 ^ k) (l : ℕ) : (m + 2 ^ k * l) % 2 ^ k = m := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

theorem idx_ltK (k : ℕ) {m l : ℕ} (hm : m < 2 ^ k) (hl : l < 32) : m + 2 ^ k * l < 2 ^ (k + 5) := by
  have : 2 ^ k * (l + 1) ≤ 2 ^ k * 32 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add]
  norm_num
  rw [mul_add, mul_one] at this
  omega

/-- A zero mismatch table: the output claims hold, and the segments agree. -/
theorem claims_of_zeroOnK (I : ℕ → ℕ → KeccakState) (inst output : List E2)
    (hz : ZeroOnF (startDeltaK g h I inst output) [] (g.k + 5)) :
    outClaimsTrueK g h I inst output ∧ midAgreeK g h I inst := by
  rw [zeroOnF_nil] at hz
  have hK := g.one_le_pow
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have hm : 2 ^ g.k - 1 < 2 ^ g.k := by omega
    have := hz _ (idx_ltK g.k hm (by omega : l < 32))
    rw [startDeltaK, idx_divK g.k hm, idx_modK g.k hm, ite_eq_left hl,
      ite_eq_left (by omega)] at this
    exact addF_eq_zero_iff.1 this
  · have hm' : m < 2 ^ g.k := by omega
    have := hz _ (idx_ltK g.k hm' (by omega : l < 32))
    rw [startDeltaK, idx_divK g.k hm', idx_modK g.k hm', ite_eq_left hl,
      ite_eq_right (by omega)] at this
    exact addF_eq_zero_iff.1 this

/-- A sum over (pack, segment) and instance is a sum over the steps, segment by segment, with `k`
segment coordinates (`sum_splitF` at `k = 1`). -/
theorem sum_splitK {P k : ℕ} {a b seg : List E2} (ha : a.length = 4) (hb : b.length = P)
    (G : ℕ → ℕ → E2) :
    ∑ z ∈ range (2 ^ (P + k)), eqAtF (b ++ seg) z *
        ∑ i ∈ range 16, eqAtF a i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) =
      ∑ m ∈ range (2 ^ k), eqAtF seg m * ∑ x ∈ range (2 ^ (P + 4)), eqAtF (a ++ b) x * G m x := by
  rw [show 2 ^ (P + k) = 2 ^ k * 2 ^ P by rw [pow_add, mul_comm], sum_range_mulK (2 ^ k) (2 ^ P)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show 2 ^ (P + 4) = 2 ^ P * 16 by rw [pow_add]; rfl, sum_range_mulK (2 ^ P) 16,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hd : (2 ^ P * m + y) / 2 ^ P = m := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
  have hmod : (2 ^ P * m + y) % 2 ^ P = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
  rw [eqAtF_append, hb, hd, eqAtF_mod b, hb, hmod, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  have e1 : (16 * y + i) / 2 ^ 4 = y := by omega
  have e2 : (16 * y + i) % 2 ^ 4 = i := by omega
  rw [eqAtF_append a b (16 * y + i), ha, e1, eqAtF_mod a (16 * y + i), ha, e2,
    show i + 16 * y = 16 * y + i by ring]
  ring

/-- **The first claim on a candidate** with `2^k` segments: the lanes of every segment's output. -/
theorem firstClaimK_sum (P : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List E2}
    (hi : inst.length = P + 4) (hl : lanesPt.length = 5) (output : List E2) (committed : E2) :
    claimSumF (statesOfK g P I 0) (P + g.k - 1)
        (firstClaimSF g.sh inst segment lanesPt output committed).point
        (firstClaimSF g.sh inst segment lanesPt output committed).mu
        (firstClaimSF g.sh inst segment lanesPt output committed).weights =
      ∑ m ∈ range (2 ^ g.k), eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK (P + 4) inst (fun x ↦ laneWord (segStateS g.sh I m g.d x) l) := by
  have ha : (inst.take 4).length = 4 := by simp [hi]
  have hb : (inst.drop 4).length = P := by simp [hi]
  have hP : P + g.k - 1 + 1 = P + g.k := by have := g.hk; omega
  simp only [firstClaimSF, claimSumF]
  rw [hP]
  have hmu : ∀ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 = eqAtF (inst.take 4) i :=
    fun i hi' ↦ by
      rw [eqKernelF_getD, ha, ite_eq_left (show i < 2 ^ 4 by
        have := Finset.mem_range.1 hi'; simpa using this)]
  let G : ℕ → ℕ → E2 := fun m x ↦ ∑ l ∈ range 25, eqAtF lanesPt l *
    kF (laneWord (segStateS g.sh I m g.d x) l)
  have e : ∀ z, ∑ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 * ∑ j ∈ range 1600,
      (firstWeightsF lanesPt).getD j 0 * bitF (stAt (statesOfK g P I 0) (P + g.k - 1) z i j) =
      ∑ i ∈ range 16, eqAtF (inst.take 4) i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    intro z
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [hmu i hi', stAt_statesOfK g P I 0 z i (Finset.mem_range.1 hi'), Nat.sub_zero]
    exact congrArg _ (sum_firstWeightsK hl _)
  simp only [e]
  rw [sum_splitK ha hb G, List.take_append_drop]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  simp only [G, stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- The `k`-segment first claim's point has `P + k` coordinates, its shape at `P + k - 1`. -/
theorem firstClaimSK_shape {P : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = P + 4) (hs : segment.length = g.k) :
    ClaimShapeF (P + g.k - 1) (firstClaimSF g.sh inst segment lanesPt output committed) := by
  simp only [ClaimShapeF, firstClaimSF]
  refine ⟨?_, ?_, ?_⟩
  · rw [eqKernelF_length, List.length_take, hi, min_eq_left (by omega)]; rfl
  · rw [List.length_append, List.length_drop, hi, hs]; have := g.hk; omega
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

/-- **After `committed`** with `2^k` segments: an open value and a true first claim leave the
mismatch table's extension zero at `segment ++ lanesPt`. -/
theorem zeroOn_of_firstK (P : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt output : List E2}
    (hi : inst.length = P + 4) (hs : segment.length = g.k) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : E2)
    (hopen : OpenTrueK g (P + 4) I inst segment lanesPt committed)
    (htrue : ClaimTrueF (statesOfK g P I 0) (P + g.k - 1)
      (firstClaimSF g.sh inst segment lanesPt output committed)) :
    ZeroOnF (startDeltaK g (P + 4) I inst output) (segment ++ lanesPt) (g.k + 5) := by
  have hK := g.one_le_pow
  rw [zeroOnF_full _ (by simp [hs, hl])]
  rw [ClaimTrueF, firstClaimK_sum g P I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernelF segment).getD (2 ^ g.k - 1) 0 = eqAtF segment (2 ^ g.k - 1) := by
    rw [eqKernelF_getD, hs, ite_eq_left (by omega)]
  change committed + (eqKernelF segment).getD (2 ^ g.k - 1) 0 *
    dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  let δ := startDeltaK g (P + 4) I inst output
  have hsplit : ∑ w ∈ range (2 ^ (g.k + 5)), eqAtF (segment ++ lanesPt) w * δ w =
      ∑ m ∈ range (2 ^ g.k), eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l * δ (m + 2 ^ g.k * l) := by
    rw [show 2 ^ (g.k + 5) = 32 * 2 ^ g.k by rw [pow_add]; ring, sum_range_mulK 32 (2 ^ g.k),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    rw [show (32 : ℕ) = 25 + 7 from rfl, Finset.sum_range_add, Finset.mul_sum]
    have hz : ∑ x ∈ range 7, eqAtF (segment ++ lanesPt) (2 ^ g.k * (25 + x) + m) *
        δ (2 ^ g.k * (25 + x) + m) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [show δ (2 ^ g.k * (25 + x) + m) = 0 by
          simp only [δ, startDeltaK]
          rw [Nat.add_comm, idx_divK g.k hm', ite_eq_right (by omega)], mul_zero]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hd : (2 ^ g.k * l + m) / 2 ^ g.k = l := by rw [Nat.add_comm]; exact idx_divK g.k hm' l
    have hmod : (2 ^ g.k * l + m) % 2 ^ g.k = m := by rw [Nat.add_comm]; exact idx_modK g.k hm' l
    rw [eqAtF_append, hs, hd, eqAtF_mod segment, hs, hmod, Nat.add_comm (2 ^ g.k * l) m]
    ring
  have hA : ∑ m ∈ range (2 ^ g.k), eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l * δ (m + 2 ^ g.k * l) =
      ∑ m ∈ range (2 ^ g.k), eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK (P + 4) inst (fun x ↦ laneWord (segStateS g.sh I m g.d x) l) +
      ∑ m ∈ range (2 ^ g.k), eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        (if m + 1 = 2 ^ g.k then output.getD l 0
          else stepMleK (P + 4) inst (fun x ↦ laneWord (I (m + 1) x) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
    simp only [δ, startDeltaK]
    rw [idx_divK g.k hm', idx_modK g.k hm', ite_eq_left (Finset.mem_range.1 hl), mul_add]
  have hsucc : ∀ f : ℕ → E2, ∑ m ∈ range (2 ^ g.k), f m =
      ∑ m ∈ range (2 ^ g.k - 1), f m + f (2 ^ g.k - 1) := fun f ↦ by
    conv_lhs => rw [show 2 ^ g.k = 2 ^ g.k - 1 + 1 by omega]
    exact Finset.sum_range_succ f _
  have hB : ∑ m ∈ range (2 ^ g.k), eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        (if m + 1 = 2 ^ g.k then output.getD l 0
          else stepMleK (P + 4) inst (fun x ↦ laneWord (I (m + 1) x) l)) =
      committed + eqAtF segment (2 ^ g.k - 1) *
        ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [hsucc, hopen]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm ↦ ?_) ?_
    · have hm' := Finset.mem_range.1 hm
      refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [ite_eq_right (by omega)]
    · refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [ite_eq_left (by omega)]
  rw [hsplit, hA, hB, ← htrue]
  exact CharTwo.add_self_eq_zero _

end Start

/-! ## The opening of the segment inputs -/

section Mid

variable (g : SegShape) (sb : ℕ)

/-- The slot weight of slot `o` in the opening of the inputs of segments `1 … 2^k - 1` at
`(rseg, rlane)`: segment `m + 1`'s lane `ℓ` sits on slot `25(m + 1) + ℓ`. -/
def wmK (rseg rlane : List E2) (o : ℕ) : E2 :=
  ∑ m ∈ range (2 ^ g.k - 1), eqAtF rseg m *
    ∑ l ∈ range 25, if o = 25 * (m + 1) + l then eqAtF rlane l else 0

/-- The weights extended over the `sb` slot bits. -/
def WmK (rseg rlane pt : List E2) : E2 := ∑ o ∈ range (2 ^ sb), eqAtF pt o * wmK g rseg rlane o

/-- The table's slots at the steps' point `inst`, extended over the `sb` slot bits. -/
def QmK (h : ℕ) (col : ℕ → K) (inst pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ sb), eqAtF pt o * stepMleK h inst (fun x ↦ col (x + 2 ^ h * o))

/-- The opening's family (`sb` plain rounds). -/
def FmK (h : ℕ) (col : ℕ → K) (inst rseg rlane acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ WmK g sb rseg rlane pt * QmK sb h col inst pt) sb acc

/-- **The opening's weight** at the slot point `ϱ`:
`Σ_{m < 2^k - 1} eq(rseg, m)·Σ_ℓ eq(ϱ, 25(m + 1) + ℓ)·eq(rlane, ℓ)`. -/
def midWtK (rseg rlane ϱ : List E2) : E2 :=
  ∑ m ∈ range (2 ^ g.k - 1), eqAtF rseg m *
    ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

theorem FmK_plain {β : Type} (h : ℕ) (col : β → ℕ → K) (inst rseg rlane : List E2) :
    PlainFamilyF (fun q acc ↦ FmK g sb h (col q) inst rseg rlane acc) 2 sb :=
  cube_plainFamilyF (fun q pt ↦ WmK g sb rseg rlane pt * QmK sb h (col q) inst pt) sb
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

variable {g sb}

theorem sum_wmK (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (rseg rlane : List E2) (F : ℕ → E2) :
    ∑ u ∈ range (2 ^ sb), wmK g rseg rlane u * F u =
      ∑ m ∈ range (2 ^ g.k - 1), eqAtF rseg m *
        ∑ l ∈ range 25, eqAtF rlane l * F (25 * (m + 1) + l) :=
  sum_pickK (fun m l ↦ 25 * (m + 1) + l) (fun _ hm _ hl ↦ by omega) (eqAtF rseg)
    (fun _ l ↦ eqAtF rlane l) F

theorem FmK_nil (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (h : ℕ) (col : ℕ → K) (inst rseg rlane : List E2) :
    FmK g sb h col inst rseg rlane [] = ∑ m ∈ range (2 ^ g.k - 1), eqAtF rseg m *
      ∑ l ∈ range 25, eqAtF rlane l *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l))) := by
  rw [FmK, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ sb),
      WmK g sb rseg rlane (bitsF u sb) * QmK sb h col inst (bitsF u sb) =
      wmK g rseg rlane u * stepMleK h inst (fun x ↦ col (x + 2 ^ h * u)) := fun u hu ↦ by
    rw [WmK, QmK, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu]
  exact sum_wmK hsb rseg rlane fun u ↦ stepMleK h inst (fun x ↦ col (x + 2 ^ h * u))

theorem WmK_eq (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (rseg rlane pt : List E2) :
    WmK g sb rseg rlane pt = midWtK g rseg rlane pt := by
  rw [WmK, midWtK, Finset.sum_congr rfl fun o _ ↦ mul_comm (eqAtF pt o) _, sum_wmK hsb]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)

theorem QmK_full {h : ℕ} (col : ℕ → K) {inst pt : List E2} (ha : inst.length = h)
    (hpt : pt.length = sb) : QmK sb h col inst pt = stepMleK (h + sb) (inst ++ pt) col := by
  rw [stepMleK, ← hpt, col_splitF ha, QmK, hpt]
  rfl

end Mid

/-! ## The head program -/

/-- **The head with `2^k` segments** for a batch of `2^(P+4)` rows at `inst` with the output lanes
`output`: `G(gSegK) D(k + 4)` → `(r_seg, r_lane)`, `c_st`, the first claim, `d` layers, the
opening of the segment inputs on `2^sb` slots (`sb` rounds, `c_out`). -/
def kHeadK (g : SegShape) (sb P : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint (gSegK g) (g.k + 4) >>= fun sl ↦
  e2Read >>= fun cst ↦
  layers6Sh g.sh (P + 4) (List.range g.d)
    (firstClaimSF g.sh inst (sl.take g.k) (sl.drop g.k) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate sb none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtK g (sl.take g.k) (sl.drop g.k) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

theorem SegShape.range_d (g : SegShape) : List.range' 0 (g.d - 1 + 1) = List.range g.d := by
  rw [List.range_eq_range', Nat.sub_add_cancel g.d_pos]

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- What the head leaves: the lengths, and doom of "the claim after the layers holds of the inputs
`I` and the opening's word claim holds". -/
abbrev HeadPostK (g : SegShape) (sb P : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K)
    (R : β → Prop) (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = g.k + 5 ∧ ClaimShapeF (P + g.k - 1) out.claim ∧ out.ϱm.length = sb ∧
    Doomed C (fun q ↦ ClaimTrueF (statesOfK g P (I q) g.d) (P + g.k - 1) out.claim ∧
      stepMleK (P + 4 + sb) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
/-- **The head with `2^k` segments** (`kHeadK`): from doom of the start claims at `inst` on inputs
`I` whose segments `1 … 2^k - 1` are the table's slots `25m + ℓ` to `HeadPostK`. Lead `0`; groups:
the start `G(gSegK) D(k + 4)` (numerator `k + 5`), the layers', the `sb` slot rounds `(2, 2)`;
the follower's `T` after `c_out`. -/
noncomputable def headSpecK (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (I : β → ℕ → ℕ → KeccakState)
    (col : β → ℕ → K) (P : ℕ)
    (hI : ∀ q x m, 1 ≤ m → m < 2 ^ g.k → ∀ l < 25,
      laneWord (I q m x) l = col q (x + 2 ^ (P + 4) * (25 * m + l)))
    {inst output : List E2} (hi : inst.length = P + 4) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHeadK g sb P inst output)
      (Doomed C (fun q ↦ outClaimsTrueK g (P + 4) (I q) inst output ∧
        midAgreeK g (P + 4) (I q) inst ∧ R q))
      (HeadPostK (C := C) g sb P I col R inst) εS 0 T :=
  let δ : β → ℕ → E2 := fun q ↦ startDeltaK g (P + 4) (I q) inst output
  ((gPointSpec (T := 0) hst hcard (gSegK_le g) (g.k + 4) (ZeroAliveF δ R (g.k + 5)) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R (g.k + 5) acc q hq)
      εS_lt_one (grp_le (grpEps_segK g))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOnK g (P + 4) (I q) inst output hz
      exact ⟨h1, h2, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = g.k + 4 + 1 then
    have hs : (sl.take g.k).length = g.k := by simp only [List.length_take, hsl]; omega
    have hl : (sl.drop g.k).length = 5 := by simp only [List.length_drop, hsl]; omega
    ((e2ReadSpec (T := 0) hst (fun q ↦ ZeroAliveF δ R (g.k + 5) sl q) zero_le).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cst ↦
    (Spec.congr (by rw [g.range_d])
      ((layersSpecK (T := 0) g hst hcard
          (fun q ↦ OpenTrueK g (P + 4) (I q) inst (sl.take g.k) (sl.drop g.k) cst ∧ R q)
          I P errG_c2' (g.d - 1) 0 (by have := g.d_pos; omega) _
          (firstClaimSK_shape g (lanesPt := sl.drop g.k) (output := output) cst hi hs)).mono
        (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
          ⟨by omega, by
            have := zeroOn_of_firstK g P (I q) hi hs hl ho _ hop hct
            rwa [List.take_append_drop] at this, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun claim ↦
    if hc : ClaimShapeF (P + g.k - 1) claim then
      let R' : β → Prop := fun q ↦
        ClaimTrueF (statesOfK g P (I q) g.d) (P + g.k - 1) claim ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R'
          (FmK_plain g sb (P + 4) col inst (sl.take g.k) (sl.drop g.k))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 sb [] cst
          (by simp)).mono
        (fun _ (hd : ClaimShapeF (P + g.k - 1) claim ∧ Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            rw [OpenTrueK, hv, FmK_nil hsb]
            refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
            have hm' := Finset.mem_range.1 hm
            rw [show (fun x ↦ col q (x + 2 ^ (P + 4) * (25 * (m + 1) + l))) =
                (fun x ↦ laneWord (I q (m + 1) x) l) from funext fun x ↦
                  (hI q x (m + 1) (by omega) (by omega) l (Finset.mem_range.1 hl)).symm], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = sb then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmK g sb (P + 4) (col q) inst (sl.take g.k)
            (sl.drop g.k) ([] ++ om.1) ∧ R' q))
          (Post := fun _ h ↦ Doomed C (fun q ↦
            ClaimTrueF (statesOfK g P (I q) g.d) (P + g.k - 1) claim ∧
              stepMleK (P + 4 + sb) (inst ++ om.1) (col q) = cout ∧ R q) h)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmK, cubeSumF_full _ hom, ← hcheck, WmK_eq hsb,
              QmK_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostK (C := C) g sb P I col R inst)
          (⟨sl, cst, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Instances -/

/-- At `k = 1` the opening's weight is `midWt 25`. -/
theorem midWtK_v1 (sl ϱ : List E2) :
    midWtK SegShape.v1 (sl.take SegShape.v1.k) (sl.drop SegShape.v1.k) ϱ =
      midWt 25 (sl.headD 0) (sl.drop 1) ϱ := by
  rw [midWtK, midWt]
  change ∑ m ∈ range 1, eqAtF (sl.take 1) m *
    ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF (sl.drop 1) l = _
  rw [Finset.sum_range_one]
  cases sl with
  | nil => simp
  | cons a t => simp [eqAtF_succ]

/-- **Regression control**: at `SegShape.v1` and six slot bits the head is `kHead6 P 25`. -/
theorem kHeadK_v1 (P : ℕ) (inst output : List E2) :
    kHeadK SegShape.v1 6 P inst output = kHead6 P 25 inst output := by
  simp only [kHeadK, kHead6, midWtK_v1, layers6_eq]
  rfl

/-- The head at 12 rounds × 2 segments and 6 slot bits. -/
noncomputable def headSpec_v1 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (P : ℕ)
    (hI : ∀ q x m, 1 ≤ m → m < 2 → ∀ l < 25,
      laneWord (I q m x) l = col q (x + 2 ^ (P + 4) * (25 * m + l)))
    {inst output : List E2} (hi : inst.length = P + 4) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHeadK SegShape.v1 6 P inst output)
      (Doomed C (fun q ↦ outClaimsTrueK SegShape.v1 (P + 4) (I q) inst output ∧
        midAgreeK SegShape.v1 (P + 4) (I q) inst ∧ R q))
      (HeadPostK (C := C) SegShape.v1 6 P I col R inst) εS 0 T :=
  headSpecK SegShape.v1 6 (by norm_num [SegShape.v1]) hst hcard R I col P hI hi ho hT

/-- The head at 6 rounds × 4 segments and 7 slot bits. -/
noncomputable def headSpec_d6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (P : ℕ)
    (hI : ∀ q x m, 1 ≤ m → m < 4 → ∀ l < 25,
      laneWord (I q m x) l = col q (x + 2 ^ (P + 4) * (25 * m + l)))
    {inst output : List E2} (hi : inst.length = P + 4) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHeadK SegShape.d6 7 P inst output)
      (Doomed C (fun q ↦ outClaimsTrueK SegShape.d6 (P + 4) (I q) inst output ∧
        midAgreeK SegShape.d6 (P + 4) (I q) inst ∧ R q))
      (HeadPostK (C := C) SegShape.d6 7 P I col R inst) εS 0 T :=
  headSpecK SegShape.d6 7 (by norm_num [SegShape.d6]) hst hcard R I col P hI hi ho hT

/-- The head at 3 rounds × 8 segments and 8 slot bits. -/
noncomputable def headSpec_d3 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (P : ℕ)
    (hI : ∀ q x m, 1 ≤ m → m < 8 → ∀ l < 25,
      laneWord (I q m x) l = col q (x + 2 ^ (P + 4) * (25 * m + l)))
    {inst output : List E2} (hi : inst.length = P + 4) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHeadK SegShape.d3 8 P inst output)
      (Doomed C (fun q ↦ outClaimsTrueK SegShape.d3 (P + 4) (I q) inst output ∧
        midAgreeK SegShape.d3 (P + 4) (I q) inst ∧ R q))
      (HeadPostK (C := C) SegShape.d3 8 P I col R inst) εS 0 T :=
  headSpecK SegShape.d3 8 (by norm_num [SegShape.d3]) hst hcard R I col P hI hi ho hT

end Lvm6.KG
