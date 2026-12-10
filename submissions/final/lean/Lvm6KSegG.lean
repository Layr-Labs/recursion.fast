-- New for lvm6 shallow sponge GKR (G1): the Keccak GKR's layer algebra with `2^k` segments of
-- `d` rounds each (`d·2^k = 24`, `1 ≤ k`), by flattening a claim's `k` segment bits into `k - 1`
-- extra pack bits and one top bit.
import LvmE2VGkrSpec

/-!
# `2^k` segments

`LvmE2VGkrLayer`'s claim sums read the states `st m x` with one top bit `m < 2` (`stAt`). A claim of
the `k`-segment GKR has point `pack ++ segment` with `P` pack and `k` segment coordinates; read with
`P + k - 1` pack bits, its top bit `m` is the segment's top bit and the step `x` carries the
segment's low `k - 1` bits above the `P + 4` step bits. `segOf` decodes the segment,
`x % 2^(P+4)` the step.

* `SegShape`: `d` rounds per segment, `2^k` segments; `SegShape.sh` its `Shape`;
* `statesOfK`, `afterRoundK`, `stAt_statesOfK` (the decoding on a claim's reads);
* `sum_segmentK`, `claimSumF_roundK`, `iota_eqK`, **`product_checkK`**: a layer's product check;
* `statesOfK_round`, **`claimTrue_roundK`**: a layer is one round of every segment;
* `roundsFrom_add`; the one-bit instance `SegShape.v1` (`statesOfK_v1`, `afterRoundK_v1`,
  `claimTrue_statesOfK_v1`, `product_checkF_v1`) and the instances `SegShape.d6`, `SegShape.d3`.
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States stAt Lb sbit chiB iotaB roundB Shape segStateS statesOfS
  afterRoundS roundsFrom roundsFrom_succ sbit_round)
open Lvm.E2V
open Finset Polynomial

/-! ## Shapes -/

/-- A GKR shape with `2^k` segments of `d` rounds each, covering Keccak's 24 rounds. -/
structure SegShape where
  /-- Rounds (layers) per segment. -/
  d : ℕ
  /-- Segment bits: `2^k` segments. -/
  k : ℕ
  /-- The segments cover the 24 rounds. -/
  hd : d * 2 ^ k = 24
  /-- At least two segments (one segment bit is the claim's top bit). -/
  hk : 1 ≤ k

/-- The `Shape` of a `SegShape`: `d` layers, `2^k` segments. -/
def SegShape.sh (g : SegShape) : Shape := ⟨g.d, 2 ^ g.k⟩

/-- v1's shape, 12 rounds × 2 segments. -/
def SegShape.v1 : SegShape := ⟨12, 1, rfl, le_rfl⟩

/-- 6 rounds × 4 segments. -/
def SegShape.d6 : SegShape := ⟨6, 2, rfl, by norm_num⟩

/-- 3 rounds × 8 segments. -/
def SegShape.d3 : SegShape := ⟨3, 3, rfl, by norm_num⟩

/-! ## States -/

/-- The segment of the pair `(m, x)` read with `P + k - 1` pack bits: the top bit `m` above the
low `k - 1` segment bits, which sit above the `P + 4` step bits of `x`. -/
def segOf (g : SegShape) (P m x : ℕ) : ℕ := 2 ^ (g.k - 1) * m + x / 2 ^ (P + 4) % 2 ^ (g.k - 1)

/-- The states at depth `dep` (`d - dep` rounds into each segment), as bits, indexed by the pair
`(m, x)` of a claim with `P + k - 1` pack bits: segment `segOf g P m x`, step `x % 2^(P+4)`. -/
def statesOfK (g : SegShape) (P : ℕ) (I : ℕ → ℕ → KeccakState) (dep : ℕ) : States :=
  fun m x j ↦ sbit (segStateS g.sh I (segOf g P m x) (g.d - dep) (x % 2 ^ (P + 4))) j

/-- The round constant of segment `s` at layer `step`: round `d·(s + 1) - step - 1`. -/
def rcK (g : SegShape) (step s : ℕ) : UInt64 := keccakRC.getD (g.d * (s + 1) - step - 1) 0

/-- The states after the layer's round: each pair takes its segment's round. -/
def afterRoundK (g : SegShape) (P : ℕ) (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (rcK g step (segOf g P m x)) (T m x) j

theorem pow_packK (g : SegShape) (P : ℕ) : 2 ^ (P + g.k - 1) = 2 ^ P * 2 ^ (g.k - 1) := by
  rw [← pow_add]; congr 1; have := g.hk; omega

theorem segOf_lt (g : SegShape) (P : ℕ) {m : ℕ} (hm : m < 2) (x : ℕ) : segOf g P m x < 2 ^ g.k := by
  have hk : 2 ^ g.k = 2 ^ (g.k - 1) * 2 := by rw [← pow_succ]; congr 1; have := g.hk; omega
  have hr : x / 2 ^ (P + 4) % 2 ^ (g.k - 1) < 2 ^ (g.k - 1) := Nat.mod_lt _ (by positivity)
  rw [segOf, hk]
  interval_cases m <;> omega

/-- Above the step bits of a claim's read: `(i + 16·b) / 2^(P+4) = b / 2^P` for `i < 16`. -/
theorem div_step (P i b : ℕ) (hi : i < 16) : (i + 16 * b) / 2 ^ (P + 4) = b / 2 ^ P := by
  rw [show 2 ^ (P + 4) = 16 * 2 ^ P by rw [pow_add]; ring, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 16), Nat.div_eq_of_lt hi, zero_add]

theorem mod_step (P i b : ℕ) (hi : i < 16) :
    (i + 16 * b) % 2 ^ (P + 4) = i + 16 * (b % 2 ^ P) := by
  have hb := Nat.mod_add_div b (2 ^ P)
  have hlt : i + 16 * (b % 2 ^ P) < 2 ^ (P + 4) := by
    have := Nat.mod_lt b (show 0 < 2 ^ P by positivity)
    rw [pow_add]; omega
  conv_lhs => rw [← hb]
  rw [show i + 16 * (b % 2 ^ P + 2 ^ P * (b / 2 ^ P)) =
      i + 16 * (b % 2 ^ P) + 2 ^ (P + 4) * (b / 2 ^ P) by rw [pow_add]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **The segment of a claim's read** `(z, i)` is `z / 2^P`, the point's segment coordinates. -/
theorem segOf_stAt (g : SegShape) (P z i : ℕ) (hi : i < 16) :
    segOf g P (z / 2 ^ (P + g.k - 1)) (i + 16 * (z % 2 ^ (P + g.k - 1))) = z / 2 ^ P := by
  rw [segOf, div_step P i _ hi, pow_packK, Nat.mod_mul_right_div_self, Nat.mod_mod,
    ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

/-- The step of a claim's read `(z, i)` is `i + 16·(z mod 2^P)`. -/
theorem step_stAt (g : SegShape) (P z i : ℕ) (hi : i < 16) :
    (i + 16 * (z % 2 ^ (P + g.k - 1))) % 2 ^ (P + 4) = i + 16 * (z % 2 ^ P) := by
  rw [mod_step P i _ hi, pow_packK, Nat.mod_mul_right_mod]

/-- **What a claim reads of `statesOfK`**: segment `z / 2^P`, step `i + 16·(z mod 2^P)`. -/
theorem stAt_statesOfK (g : SegShape) (P : ℕ) (I : ℕ → ℕ → KeccakState) (dep z i : ℕ)
    (hi : i < 16) :
    stAt (statesOfK g P I dep) (P + g.k - 1) z i =
      sbit (segStateS g.sh I (z / 2 ^ P) (g.d - dep) (i + 16 * (z % 2 ^ P))) := by
  funext j
  rw [stAt, statesOfK, segOf_stAt g P z i hi, step_stAt g P z i hi]

/-! ## The round -/

/-- `b + c` rounds from `a` are `b` rounds, then `c` more. -/
theorem roundsFrom_add (a b c : ℕ) (s : KeccakState) :
    roundsFrom a (b + c) s = roundsFrom (a + b) c (roundsFrom a b s) := by
  unfold roundsFrom
  rw [List.take_add, List.foldl_append, List.drop_drop]

theorem statesOfK_round (g : SegShape) (P : ℕ) (I : ℕ → ℕ → KeccakState) {dep : ℕ}
    (hdep : dep < g.d) (m x j : ℕ) (hm : m < 2) (hj : j < 1600) :
    statesOfK g P I dep m x j = afterRoundK g P (statesOfK g P I (dep + 1)) dep m x j := by
  have hs := segOf_lt g P hm x
  have hD := g.hd
  generalize hsm : segOf g P m x = sm at hs
  have hle : g.d * (sm + 1) ≤ g.d * 2 ^ g.k := Nat.mul_le_mul_left _ hs
  rw [mul_add, mul_one] at hle
  generalize hA : g.d * sm = A at hle
  have e : g.d - dep = (g.d - (dep + 1)) + 1 := by omega
  have hlt : A + (g.d - (dep + 1)) < 24 := by omega
  have e2 : g.d * (sm + 1) - dep - 1 = A + (g.d - (dep + 1)) := by
    rw [mul_add, mul_one, hA]; omega
  rw [statesOfK, segStateS, hsm, SegShape.sh, hA, e, roundsFrom_succ hlt, sbit_round _ _ hj,
    afterRoundK, rcK, hsm, e2]
  show _ = roundB _ (fun j ↦ sbit (roundsFrom (g.d * segOf g P m x) (g.d - (dep + 1))
    (I (segOf g P m x) (x % 2 ^ (P + 4)))) j) j
  rw [hsm, hA]

/-- **A layer is a round of every segment**: a claim holds of the states at depth `dep` iff it
holds of the states at depth `dep + 1` after the layer's round. -/
theorem claimTrue_roundK (g : SegShape) (P : ℕ) (I : ℕ → ℕ → KeccakState) {dep : ℕ}
    (hdep : dep < g.d) (c : KClaim E2) :
    ClaimTrueF (statesOfK g P I dep) (P + g.k - 1) c ↔
      ClaimTrueF (afterRoundK g P (statesOfK g P I (dep + 1)) dep) (P + g.k - 1) c := by
  unfold ClaimTrueF
  rw [claimSumF_congr (P + g.k - 1) (fun m x j hm hj ↦ statesOfK_round g P I hdep m x j hm hj)]

/-! ## The product check -/

section

variable {F : Type} [Field F] [CharP F 2]

/-- A sum over the (pack, segment) indices of a function of the `k`-bit segment. -/
theorem sum_segmentK {P k : ℕ} {point : List F} (hpt : point.length = P + k) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (P + k)), eqAtF point z * f (z / 2 ^ P) =
      ∑ s ∈ range (2 ^ k), eqAtF (point.drop P) s * f s := by
  have hsplit : point = point.take P ++ point.drop P := (List.take_append_drop P point).symm
  have htl : (point.take P).length = P := by simp [hpt]
  rw [pow_add, mul_comm, sum_range_mulB]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : ∀ y ∈ range (2 ^ P), eqAtF point (2 ^ P * s + y) * f ((2 ^ P * s + y) / 2 ^ P) =
      eqAtF (point.take P) y * (eqAtF (point.drop P) s * f s) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ P * s + y) / 2 ^ P = s := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take P), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ P), eqAtF (point.take P) y = 1 := by
    have := sum_eqAtF (point.take P); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

/-- The claim's sum after the round with `2^k` segments: the projection of `G` and ι's known bits,
ι summed over the segments. -/
theorem claimSumF_roundK (g : SegShape) (T : States) (step P : ℕ) (point mu w : List F)
    (hpt : point.length = P + g.k) :
    claimSumF (afterRoundK g P T step) (P + g.k - 1) point mu w =
      ∑ i ∈ range 16, mu.getD i 0 *
          projF (Lvm.rmfeProject.getD i 0) (GpolyF T (P + g.k - 1) point w) +
        (∑ s ∈ range (2 ^ g.k), eqAtF (point.drop P) s * iotaWF (rcK g step s) w) *
          ∑ i ∈ range 16, mu.getD i 0 := by
  have hP : P + g.k - 1 + 1 = P + g.k := by have := g.hk; omega
  have hb : ∀ z i j, i < 16 → (bitF (stAt (afterRoundK g P T step) (P + g.k - 1) z i j) : F) =
      bitF (chiB (Lb (stAt T (P + g.k - 1) z i)) j) + bitF (iotaB (rcK g step (z / 2 ^ P)) j) := by
    intro z i j hi
    rw [stAt, afterRoundK, roundB, bitF_xor, segOf_stAt g P z i hi]
    rfl
  have e1 : claimSumF (afterRoundK g P T step) (P + g.k - 1) point mu w =
      ∑ z ∈ range (2 ^ (P + g.k - 1 + 1)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T (P + g.k - 1) z i)) j) +
      ∑ z ∈ range (2 ^ (P + g.k - 1 + 1)), eqAtF point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaWF (rcK g step (z / 2 ^ P)) w := by
    rw [claimSumF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          (bitF (stAt (afterRoundK g P T step) (P + g.k - 1) z i j) : F) =
        ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitF (chiB (Lb (stAt T (P + g.k - 1) z i)) j) +
        (∑ i ∈ range 16, mu.getD i 0) * iotaWF (rcK g step (z / 2 ^ P)) w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hb z i _ (Finset.mem_range.1 hi), mul_add, Finset.sum_add_distrib, sum_iotaBF]
    rw [this]
    ring
  have p1 : ∑ i ∈ range 16, mu.getD i 0 * projF (Lvm.rmfeProject.getD i 0)
        (GpolyF T (P + g.k - 1) point w) =
      ∑ z ∈ range (2 ^ (P + g.k - 1 + 1)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T (P + g.k - 1) z i)) j) := by
    have h : ∀ i ∈ range 16, mu.getD i 0 * projF (Lvm.rmfeProject.getD i 0)
          (GpolyF T (P + g.k - 1) point w) =
        mu.getD i 0 * ∑ z ∈ range (2 ^ (P + g.k - 1 + 1)), eqAtF point z *
          ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T (P + g.k - 1) z i)) j) :=
      fun i hi ↦ by rw [projF_Gpoly T (P + g.k - 1) point w (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have p2 : ∑ z ∈ range (2 ^ (P + g.k - 1 + 1)), eqAtF point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaWF (rcK g step (z / 2 ^ P)) w =
      (∑ s ∈ range (2 ^ g.k), eqAtF (point.drop P) s * iotaWF (rcK g step s) w) *
        ∑ i ∈ range 16, mu.getD i 0 := by
    rw [← sum_segmentK hpt (fun s ↦ iotaWF (rcK g step s) w), Finset.sum_mul, hP]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e1, p1, p2]

omit [CharP F 2] in
/-- **The verifier's `iota` with `2^k` segments**: the segments' round constants weighted by the
point's `k` segment coordinates. -/
theorem iota_eqK (g : SegShape) (step P : ℕ) (claim : KClaim F)
    (hpt : claim.point.length = P + g.k) :
    iotaSF g.sh (P + 4) step claim =
      ∑ s ∈ range (2 ^ g.k),
        eqAtF (claim.point.drop P) s * iotaWF (rcK g step s) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop P).length = g.k := by simp [hpt]
  unfold iotaSF
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s < 2 ^ g.k := Finset.mem_range.1 hs
  dsimp only
  rw [hsum, Nat.add_sub_cancel, eqKernelF_getD, hl, ite_eq_left hs']
  rfl

end

/-- **The product check with `2^k` segments**: if the prover's product is `G` and the verifier's
check passes, the claim holds of the states after the layer's round. -/
theorem product_checkK (g : SegShape) (T : States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeF (P + g.k - 1) claim) (product : List E2)
    (hG : ∀ c < 47, product.getD c 0 = (GpolyF T (P + g.k - 1) claim.point claim.weights).coeff c)
    (hc : projectedF claim product + iotaSF g.sh (P + 4) step claim * sumF claim.mu = claim.value) :
    ClaimTrueF (afterRoundK g P T step) (P + g.k - 1) claim := by
  have hpt : claim.point.length = P + g.k := by have := hshape.2.1; have := g.hk; omega
  rw [ClaimTrueF, claimSumF_roundK g T step P _ _ _ hpt, ← hc, projectedF,
    projected_eqF claim.mu product hshape.1 _ hG, iota_eqK g step P claim hpt, sumF_mu hshape.1]

/-! ## The one-bit instance -/

theorem v1_sh : SegShape.v1.sh = Shape.v1 := rfl

theorem segOf_v1 (P m x : ℕ) : segOf SegShape.v1 P m x = m := by
  simp [segOf, SegShape.v1, Nat.mod_one]

/-- At `k = 1` the round is v1's. -/
theorem afterRoundK_v1 (P : ℕ) (T : States) (step : ℕ) :
    afterRoundK SegShape.v1 P T step = afterRoundS Shape.v1 T step := by
  funext m x j
  rw [afterRoundK, segOf_v1]
  rfl

/-- At `k = 1` the states are v1's on every step a claim with `P` pack bits reads. -/
theorem statesOfK_v1 (P : ℕ) (I : ℕ → ℕ → KeccakState) (dep m x : ℕ) (hx : x < 2 ^ (P + 4)) :
    statesOfK SegShape.v1 P I dep m x = statesOfS Shape.v1 P I dep m x := by
  funext j
  rw [statesOfK, segOf_v1, Nat.mod_eq_of_lt hx]
  rfl

/-- At `k = 1` a claim on `statesOfK` is a claim on v1's `statesOfS`. -/
theorem claimTrue_statesOfK_v1 (P : ℕ) (I : ℕ → ℕ → KeccakState) (dep : ℕ) (c : KClaim E2) :
    ClaimTrueF (statesOfK SegShape.v1 P I dep) P c ↔
      ClaimTrueF (statesOfS Shape.v1 P I dep) P c := by
  unfold ClaimTrueF claimSumF
  refine Iff.of_eq (congrArg _ (Finset.sum_congr rfl fun z _ ↦ congrArg _ (Finset.sum_congr rfl
    fun i hi ↦ ?_)))
  have hi' := Finset.mem_range.1 hi
  have hx : i + 16 * (z % 2 ^ P) < 2 ^ (P + 4) := by
    have := Nat.mod_lt z (show 0 < 2 ^ P by positivity)
    rw [pow_add]; omega
  rw [stAt, stAt, statesOfK_v1 P I dep _ _ hx]

/-- **v1's product check follows from the generic one** at `k = 1`. -/
theorem product_checkF_v1 (T : States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) (product : List E2)
    (hG : ∀ c < 47, product.getD c 0 = (GpolyF T P claim.point claim.weights).coeff c)
    (hc : projectedF claim product + iotaSF Shape.v1 (Shape.v1.logSteps P) step claim *
      sumF claim.mu = claim.value) :
    ClaimTrueF (afterRoundS Shape.v1 T step) P claim := by
  rw [← afterRoundK_v1 P]
  exact product_checkK SegShape.v1 T step P claim hshape product hG hc

/-! ## The other instances -/

/-- The generic layer statements apply at 6 rounds × 4 segments: a claim with `P + 1` pack
coordinates and two segment coordinates. -/
theorem claimTrue_round_d6 (P : ℕ) (I : ℕ → ℕ → KeccakState) (c : KClaim E2) :
    ClaimTrueF (statesOfK SegShape.d6 P I 0) (P + 1) c ↔
      ClaimTrueF (afterRoundK SegShape.d6 P (statesOfK SegShape.d6 P I 1) 0) (P + 1) c :=
  claimTrue_roundK SegShape.d6 P I (by decide) c

/-- At 3 rounds × 8 segments: `P + 2` pack coordinates and three segment coordinates. -/
theorem claimTrue_round_d3 (P : ℕ) (I : ℕ → ℕ → KeccakState) (c : KClaim E2) :
    ClaimTrueF (statesOfK SegShape.d3 P I 2) (P + 2) c ↔
      ClaimTrueF (afterRoundK SegShape.d3 P (statesOfK SegShape.d3 P I 3) 2) (P + 2) c :=
  claimTrue_roundK SegShape.d3 P I (by decide) c

end Lvm6.KG
