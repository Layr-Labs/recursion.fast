-- Milestone B3-4a (Module 3): `Pure4` (`b ∈ {1, 2}`) `S = 3, D = 8` multi-segment Keccak GKR
-- (`spCaller6D8`, `spongeSpecD8`, explicit `Y` with zero aliasing) + 2-half `κs = 12` `ksLinkProg2`
-- (`isB2`-switched `B_0 ∈ {1564, 1083}`, char-2 `j' < 32` `X`-exclusion `msgInner4_mle`, `ksLinkSpec2`)
-- + combined `SGoodInner4` doom-calculus soundness and trace-digest / WOTS row extraction.
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import Lvm6Inner4Link4Sound
import PackedBundle0205
import PackedBundle0194
import Lvm6SpPhase

set_option autoImplicit false

namespace Lvm6.Inner4Ary.SpD8

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round laneWord inState
  lane_inState laneWord_inState roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq
  keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.KB Lvm6.QK Lvm6.KsH Lvm6.SP
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Lvm6.Inner4Ary
open Finset
open scoped ENNReal

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## 1. `M = 21` `Pure4` Stack Placements (`SP`, explicit `Y`, `STREAM_0/1`, `X`) & Disjointness -/

/-- `SP` block on the `M = 21` `Pure4` stack: active slots `0..74` of `2^12` words (`[0, 307200)`). -/
def spOf4 (q : Stack) (x : ℕ) : K := q x

/-- Explicit `Y` block on the `M = 21` `Pure4` stack (`25` lanes at slots `96..120` of `2^12`: `[393216, 495616)`). -/
def yOf4 (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 12 * (96 + l))

/-- Stream message lanes `STREAM_t` (`t ∈ {0, 1}`, `x < 1590`, `l < 17`) at `2^15 * (10 + t)` (`[327680, 393216)`). -/
def mOf4 (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 15 * (10 + t))

/-- WOTS / statement `X` lanes (`j < 1024`, `l < 17`) at `2^10 * (1536 + l)` (`[1572864, 1590272)`). -/
def xOf4 (q : Stack) (j l : ℕ) : K := q (j + 2 ^ 10 * (1536 + l))

/-- **Zero aliasing on the `M = 21` `Pure4` stack (`98` contiguous `K`-lanes = `[0, 1,605,632)`)**:
`SP` (`[0, 307200)`), `STREAM_0/1` (`[327680, 393216)` including `σ_0/σ_1`), explicit `Y` (`[393216, 495616)`),
`Copy 0 com` (`[524288, 1048576)`), `Copy 1 com` (`[1048576, 1572864)`), and `X` (`[1572864, 1590272)`)
are pairwise disjoint and lie inside `98 * 2 ^ 14 = 1,605,632 < 2 ^ 21`. -/
theorem pure4_regions_disjoint :
    (∀ o < 75, ∀ x < 2 ^ 12, x + 2 ^ 12 * o < 2 ^ 15 * 10) ∧
    (∀ t < 2, ∀ x < 1590, ∀ l < 17,
      2 ^ 15 * (10 + t) ≤ 17 * x + l + 2 ^ 15 * (10 + t) ∧
      17 * x + l + 2 ^ 15 * (10 + t) < 2 ^ 15 * (10 + t) + 14 * 2 ^ 11 ∧
      2 ^ 15 * (10 + t) + 15 * 2 ^ 11 ≤ 2 ^ 15 * (10 + t + 1) ∧
      2 ^ 15 * (10 + t + 1) ≤ 2 ^ 12 * 96) ∧
    (∀ l < 25, ∀ x < 2 ^ 12, 2 ^ 12 * 96 ≤ x + 2 ^ 12 * (96 + l) ∧
      x + 2 ^ 12 * (96 + l) < 1 * 2 ^ 19) ∧
    (∀ l < 17, ∀ j < 2 ^ 10, 3 * 2 ^ 19 ≤ j + 2 ^ 10 * (1536 + l) ∧
      j + 2 ^ 10 * (1536 + l) < 98 * 2 ^ 14 ∧
      98 * 2 ^ 14 < 2 ^ 21) := by
  refine ⟨fun o ho x hx ↦ by omega, fun t ht x hx l hl ↦ by omega,
    fun l hl x hx ↦ by omega, fun l hl j hj ↦ by omega⟩

/-! ## 2. `S = 3, D = 8` Multi-Segment Keccak GKR Algebra (`segBits = 2`, `slotBits = 7`, `8` layers) -/

/-- All-zero `KeccakState`, used as the fixed-point dummy 4th segment (`m = 3`) in `2^2 = 4` segment indexing. -/
def zeroKS : KeccakState := Vector.replicate 25 0

private theorem sbit_zeroKS (j : ℕ) : sbit zeroKS j = false := by
  have hl : Keccak.lane zeroKS (j / 64) = 0 := by
    by_cases h : j / 64 < 25 <;> simp [Keccak.lane, zeroKS, Array.getD, h]
  rw [sbit, hl]
  simp

private theorem laneWord_zeroKS (l : ℕ) : laneWord zeroKS l = 0 := by
  have hl : Keccak.lane zeroKS l = 0 := by
    by_cases h : l < 25 <;> simp [Keccak.lane, zeroKS, Array.getD, h]
  rw [laneWord, hl]
  rfl

private theorem roundB_zero_false (j : ℕ) : roundB 0 (fun _ ↦ false) j = false := by
  have hcol : ∀ x z, LeanVM.Protocol.KeccakGkr.colB (fun _ ↦ false) x z = false := by
    intro x z; simp [LeanVM.Protocol.KeccakGkr.colB]
  simp [roundB, chiB, iotaB, Lb, LeanVM.Protocol.KeccakGkr.thetaB, hcol]

/-- **Multi-segment sponge validity (`S = 3, D = 8`)**: each committed segment `m + 1` (`m < 2`) is
8 rounds from segment `m` at every instance `x < 2^h`. -/
def RegionValidD8 (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ m < 2, ∀ x < 2 ^ h, inState h col (m + 1) x = roundsFrom (8 * m) 8 (inState h col m x)

/-- By induction on `m < 3`, `RegionValidD8` implies segment `m` is `8 * m` rounds from segment 0. -/
theorem RegionValidD8_rounds {h : ℕ} {col : ℕ → K} (hv : RegionValidD8 h col) :
    ∀ m < 3, ∀ x < 2 ^ h, inState h col m x = roundsFrom 0 (8 * m) (inState h col 0 x)
  | 0, _, x, _ => rfl
  | m + 1, hm, x, hx => by
    have h1 := roundsFrom_add 0 (8 * m) 8 (by omega) (inState h col 0 x)
    simp only [Nat.zero_add] at h1
    rw [hv m (by omega) x hx, RegionValidD8_rounds hv m (by omega) x hx, h1,
      show 8 * (m + 1) = 8 * m + 8 by omega]

/-- Eight rounds from segment 2 gives the full 24-round `keccakF1600` of segment 0 (`8 + 8 + 8 = 24`). -/
theorem RegionValidD8_out {h : ℕ} {col : ℕ → K} (hv : RegionValidD8 h col) {x : ℕ} (hx : x < 2 ^ h) :
    roundsFrom 16 8 (inState h col 2 x) = keccakF1600 (inState h col 0 x) := by
  rw [RegionValidD8_rounds hv 2 (by norm_num) x hx, show (16 : ℕ) = 0 + 16 by rfl,
    roundsFrom_add 0 16 8 (by norm_num), keccakF_eq_roundsFrom24]

/-- Input state per segment (`m < 3` from `inState h col m x`; dummy `m = 3` is `zeroKS`). -/
def inStateD8 (h : ℕ) (col : ℕ → K) (m x : ℕ) : KeccakState :=
  if m < 3 then inState h col m x else zeroKS

/-- Round constant for segment `m < 4` at layer `step < 8` (`m < 3` matches `rcAtD8`; dummy `m = 3` is `0`). -/
def layerRCD8 (step m : ℕ) : UInt64 :=
  if m < 3 then LeanVM.Parameters.keccakRC.getD (8 * (m + 1) - step - 1) 0 else 0

/-- The states after layer `step`'s round across the `2^2 = 4` segment indices. -/
def afterRoundD8 (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCD8 step m) (T m x) j

/-- The state `e` rounds into segment `m` (`8 * m` base round for `m < 3`; `zeroKS` for `m ≥ 3`). -/
def segStateD8 (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  if m < 3 then roundsFrom (8 * m) e (I m x) else zeroKS

/-- The states at depth `d ≤ 8` (`8 - d` rounds into each active segment), as bits. -/
def statesOfD8 (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateD8 I m (8 - d) x) j

theorem statesOfD8_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 8) (m x j : ℕ) (hm : m < 4)
    (hj : j < 1600) : statesOfD8 I d m x j = afterRoundD8 (statesOfD8 I (d + 1)) d m x j := by
  by_cases hm3 : m < 3
  · have e1 : 8 - d = (8 - (d + 1)) + 1 := by omega
    have hlt : 8 * m + (8 - (d + 1)) < 24 := by omega
    have e2 : 8 * (m + 1) - d - 1 = 8 * m + (8 - (d + 1)) := by omega
    have hfn : statesOfD8 I (d + 1) m x = sbit (roundsFrom (8 * m) (8 - (d + 1)) (I m x)) :=
      funext fun k ↦ by simp only [statesOfD8, segStateD8, hm3, ite_true]
    simp only [statesOfD8, segStateD8, hm3, ite_true, afterRoundD8, layerRCD8, e1, roundsFrom_succ hlt,
      sbit_round _ _ hj, e2, hfn]
  · have hfn : statesOfD8 I (d + 1) m x = fun _ ↦ false :=
      funext fun k ↦ by simp only [statesOfD8, segStateD8, hm3, ite_false, sbit_zeroKS]
    simp only [statesOfD8, segStateD8, hm3, ite_false, afterRoundD8, layerRCD8, sbit_zeroKS, hfn]
    exact (roundB_zero_false j).symm

section FieldAlgD8

variable {F : Type} [Field F] [CharP F 2]

/-- An unpacked `S = 3, D = 8` claim's sum over `2 ^ (h + 2)` instance-segment pairs. -/
def claimSumD8 (st : States) (h : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 2)), eqAtF point z *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (st (z / 2 ^ h) (z % 2 ^ h) j)

/-- A true `S = 3, D = 8` multi-segment claim on `st`. -/
def ClaimTrueD8 (st : States) (h : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumD8 st h c.point c.weights

/-- Shape of an `S = 3, D = 8` multi-segment claim (`point.length = h + 2`, `weights.length = 1600`). -/
def ClaimShapeD8 (h : ℕ) (c : KClaim F) : Prop :=
  c.point.length = h + 2 ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumD8_congr {st st' : States} (h : ℕ)
    (hs : ∀ m x j, m < 4 → j < 1600 → st m x j = st' m x j) (point w : List F) :
    claimSumD8 st h point w = claimSumD8 st' h point w := by
  unfold claimSumD8
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ h < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_add] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [hs _ _ _ hm (Finset.mem_range.1 hj)]

omit [CharP F 2] in
theorem claimTrueD8_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 8) (h : ℕ) (c : KClaim F) :
    ClaimTrueD8 (statesOfD8 I d) h c ↔ ClaimTrueD8 (afterRoundD8 (statesOfD8 I (d + 1)) d) h c := by
  unfold ClaimTrueD8
  rw [claimSumD8_congr h (fun m x j hm hj ↦ statesOfD8_round I hd m x j hm hj)]

theorem sum_segmentD8 {h : ℕ} {point : List F} (hpt : point.length = h + 2) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (h + 2)), eqAtF point z * f (z / 2 ^ h) =
      ∑ m ∈ range 4, eqAtF (point.drop h) m * f m := by
  have hsplit : point = point.take h ++ point.drop h := (List.take_append_drop h point).symm
  have htl : (point.take h).length = h := by simp [hpt]
  rw [show 2 ^ (h + 2) = 4 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 4 (2 ^ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ y ∈ range (2 ^ h), eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) =
      eqAtF (point.take h) y * (eqAtF (point.drop h) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ h * m + y) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take h), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ h), eqAtF (point.take h) y = 1 := by
    have := sum_eqAtF (point.take h); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

omit [CharP F 2] in
/-- The verifier's `iota` term for `S = 3, D = 8` (exact match to `iotaMultiD8G`!). -/
def iotaGD8 (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  sumF ((List.range 3).map fun segment ↦
    segments.getD segment 0 * rc (Lvm.keccakRC.getD (8 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F` (`S = 3, D = 8`). -/
def iotaSD8 (h step : ℕ) (claim : KClaim F) : F :=
  iotaGD8 h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSD8 (h step : ℕ) (claim : KClaim F) (hpt : claim.point.length = h + 2) :
    iotaSD8 h step claim =
      ∑ m ∈ range 4, eqAtF (claim.point.drop h) m * iotaWF (layerRCD8 step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hzero3 : iotaWF (layerRCD8 step 3) claim.weights = 0 := by
    simp only [layerRCD8, show ¬ (3 < 3) by decide, ite_false, iotaWF]
    exact Finset.sum_eq_zero fun z _ ↦ by simp
  have hl : (claim.point.drop h).length = 2 := by simp [hpt]
  unfold iotaSD8 iotaGD8
  dsimp only
  rw [sumF_map_range, Finset.sum_range_succ (n := 3), hzero3, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by omega), hsum, layerRCD8, ite_eq_left hm', keccakRC_eqV]

section LayerVarsD8

variable (T : States) (h : ℕ) (w : List F)

def Shat0D8 (z j : ℕ) : F := bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j)

noncomputable def ShatD8 (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 2)), eqAtF c z * Shat0D8 T h z j

noncomputable def gtD8 (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (ShatD8 T h j c +
    (1 + ShatD8 T h (kAlong j 1) c) * ShatD8 T h (kAlong j 2) c)

noncomputable def FPD8 (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 2 - acc.length)), eqAtF (r.drop acc.length) z *
    gtD8 T h w (acc ++ bitsF z (h + 2 - acc.length))

theorem ShatD8_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (h + 2)) :
    (ShatD8 T h j (bitsF z (h + 2)) : F) = Shat0D8 T h z j :=
  sum_eqAtF_bitsF hz _

theorem FPD8_nil (r : List F) :
    FPD8 T h w r [] = ∑ z ∈ range (2 ^ (h + 2)), eqAtF r z *
      ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) := by
  rw [FPD8]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtD8]
  have hz' := Finset.mem_range.1 hz
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [ShatD8_bitsF T h _ hz', Shat0D8, bitF_chiB]

omit [CharP F 2] in
theorem FPD8_full (r acc : List F) (hr : r.length = h + 2) (ha : acc.length = h + 2) :
    FPD8 T h w r acc = gtD8 T h w acc := by
  rw [FPD8, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatD8 (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatD8 T h j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtD8 (pre post : List F) : PolyLEF 2 fun x ↦ gtD8 T h w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_ShatD8 T h pre post j).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatD8 T h pre post _))
    (polyLEF_ShatD8 T h pre post _)

omit [CharP F 2] in
theorem FPD8_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = h + 2) :
    EqFamilyF (fun q acc ↦ FPD8 (Tq q) h w r acc) r 2 := by
  intro q acc hacc
  have hm : h + 2 - acc.length = (h + 2 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPD8 (Tq q) h w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (h + 2 - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtD8 (Tq q) h w (acc ++ x :: bitsF z (h + 2 - (acc.length + 1))) := by
      intro x
      simp only [FPD8, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (h + 2 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtD8 (Tq q) h w (acc ++ x :: bitsF z (h + 2 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtD8 (Tq q) h w acc _) _
  · simp only [FPD8, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

noncomputable def TkD8 (c : List F) (k : ℕ) (p : List F) : F :=
  ∑ j ∈ range 1600, eqAtF p j * ShatD8 T h (kAlong j k) c

noncomputable def phiD8 (c p : List F) : F :=
  WtF w p * (TkD8 T h c 0 p + (1 + TkD8 T h c 1 p) * TkD8 T h c 2 p)

noncomputable def FXD8 (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiD8 T h w c (acc ++ bitsF u (11 - acc.length))

theorem FXD8_nil (c : List F) (scale : F) : FXD8 T h w c scale [] = scale * gtD8 T h w c := by
  unfold FXD8
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiD8 T h w c (bitsF (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phiD8, WtF, sum1600_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtD8]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phiD8, WtF, TkD8, TkD8, TkD8, sum1600_bitsF (by omega), sum1600_bitsF (by omega),
    sum1600_bitsF (by omega), sum1600_bitsF (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

omit [CharP F 2] in
theorem FXD8_full (c : List F) (scale : F) (acc : List F) (ha : acc.length = 11) :
    FXD8 T h w c scale acc = scale * phiD8 T h w c acc := by
  rw [FXD8, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiD8 (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiD8 T h w c (pre ++ x :: post) := by
  unfold phiD8 WtF TkD8
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXD8_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXD8 (Tq q) h w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXD8 (Tq q) h w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phiD8 (Tq q) h w c (acc ++ x :: bitsF u (11 - (acc.length + 1))) := by
      intro x
      simp only [FXD8, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phiD8 (Tq q) h w c (acc ++ x :: bitsF u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiD8 (Tq q) h w c acc _) scale
  · simp only [FXD8, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem TkD8_shift (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkD8 T h c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatD8 T h j c := by
  unfold TkD8
  calc ∑ j ∈ range 1600, eqAtF p j * ShatD8 T h (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') *
          ShatD8 T h (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatD8 T h j c)

theorem batch_eqD8 (c p : List F) (hp : p.length = 11) (beta : F) :
    TkD8 T h c 0 p + beta * (TkD8 T h c 1 p + beta * TkD8 T h c 2 p) =
      claimSumD8 T h c (linearTransposeF (batchWF p beta)) := by
  have h0 : TkD8 T h c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatD8 T h j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkD8 T h c 0 p + beta * (TkD8 T h c 1 p + beta * TkD8 T h c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatD8 T h j c := by
    rw [h0, TkD8_shift T h c p (show 1 + 4 = 5 from rfl),
      TkD8_shift T h c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatD8 T h j c =
      ∑ z ∈ range (2 ^ (h + 2)), eqAtF c z *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) := by
    simp only [ShatD8, Shat0D8, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumD8]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (transpose_bitsF _ _)

end LayerVarsD8

theorem claimSumD8_round (T : States) (step h : ℕ) (point w : List F)
    (hpt : point.length = h + 2) :
    claimSumD8 (afterRoundD8 T step) h point w =
      FPD8 T h w point [] +
        ∑ m ∈ range 4, eqAtF (point.drop h) m * iotaWF (layerRCD8 step m) w := by
  have hb : ∀ z j, (bitF (afterRoundD8 T step (z / 2 ^ h) (z % 2 ^ h) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) +
        bitF (iotaB (layerRCD8 step (z / 2 ^ h)) j) := by
    intro z j
    rw [afterRoundD8, roundB, bitF_xor]
  rw [claimSumD8, FPD8_nil, ← sum_segmentD8 hpt (fun m ↦ iotaWF (layerRCD8 step m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hb, mul_add]

end FieldAlgD8

theorem claimTrueD8_of_iota (T : States) (step h : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = h + 2)
    (hv : claim.value + iotaSD8 h step claim = FPD8 T h claim.weights claim.point []) :
    ClaimTrueD8 (afterRoundD8 T step) h claim := by
  rw [ClaimTrueD8, claimSumD8_round T step h _ _ hpt, ← iota_eqSD8 h step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

theorem final_checkD8N (T : States) (h : ℕ) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkD8 T h c 0 L ∧ t.getD 1 0 = TkD8 T h c 1 L ∧
      t.getD 2 0 = TkD8 T h c 2 L)
    (hc : dotF ((eqKernelF L).take Lvm.keccakBits) w *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiD8 T h w c L := by
  rw [one_mul, ← hc, dot_weightsF w L hL hw, ht.1, ht.2.1, ht.2.2, phiD8]

/-- Unpacked first claim for `S = 3, D = 8`: committed middle states (`0, 1`) plus segment 2's output. -/
def firstClaimD8 {F : Type} [Field F] [Algebra K F] (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 2 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, firstWeightsF lanesPt⟩

theorem firstClaimD8_shape {h : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 2) :
    ClaimShapeD8 h (firstClaimD8 inst segment lanesPt output committed) := by
  simp only [ClaimShapeD8, firstClaimD8]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimD8_sum {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List F}
    (hi : inst.length = h) (hl : lanesPt.length = 5) (output : List F) (committed : F) :
    claimSumD8 (statesOfD8 I 0) h
        (firstClaimD8 inst segment lanesPt output committed).point
        (firstClaimD8 inst segment lanesPt output committed).weights =
      ∑ m ∈ range 3, eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateD8 I m 8 x) l) := by
  simp only [firstClaimD8, claimSumD8]
  rw [show 2 ^ (h + 2) = 4 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 4 (2 ^ h)]
  have h1 : ∀ m, ∀ x ∈ range (2 ^ h),
      eqAtF (inst ++ segment) (2 ^ h * m + x) *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (statesOfD8 I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateD8 I m 8 x) l)) := by
    intro m x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    rw [eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (statesOfD8 I 0 m x j) =
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateD8 I m 8 x) l) :=
      sum_firstWeightsK hl (segStateD8 I m 8 x)
    rw [hst]
    ring
  have hstep : ∀ m, ∑ x ∈ range (2 ^ h),
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
            bitF (statesOfD8 I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateD8 I m 8 x) l) := by
    intro m
    rw [Finset.sum_congr rfl (h1 m), ← Finset.mul_sum]
    refine congrArg (HMul.hMul _) ?_
    simp only [stepMleK, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [Finset.sum_congr rfl fun m _ ↦ hstep m, Finset.sum_range_succ (n := 3)]
  have hm3 : ∑ l ∈ range 25, eqAtF lanesPt l *
      stepMleK h inst (fun x ↦ laneWord (segStateD8 I 3 8 x) l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      have : (fun x ↦ laneWord (segStateD8 I 3 8 x) l) = fun _ ↦ (0 : K) :=
        funext fun x ↦ by simp [segStateD8, laneWord_zeroKS]
      rw [this, stepMleK]
      simp
  rw [hm3, mul_zero, add_zero]

/-! ## 3. `S = 3, D = 8` Layer, Head, End, and Caller Programs & Doom-Calculus Specs -/

/-- One unpacked normalized `S = 3, D = 8` layer at `h` instance bits. -/
def layer6D8 (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSD8 h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailB claim vp.2 lv

/-- The `S = 3, D = 8` layers `steps`, in order (`List.range 8` = 8 rounds per segment). -/
def layers6D8 (h : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6D8 h step claim >>= fun c ↦ layers6D8 h steps c

section LayerSpecD8

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
noncomputable def tailSpecD8 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeD8 h claim)
    (point : List E2) (hpoint : point.length = h + 2) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailB claim point res2)
      (Doomed C (fun q ↦ res2.2 = 1 * phiD8 (Tq q) h claim.weights point res2.1 ∧ R q))
      (fun c hh ↦ ClaimShapeD8 h c ∧ Doomed C (fun q ↦ ClaimTrueD8 (Tq q) h c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun hh ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        1 * phiD8 (Tq q) h claim.weights point res2.1 ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkD8 (Tq q) h point 0 res2.1 ∧
        t.getD 1 0 = TkD8 (Tq q) h point 1 res2.1 ∧
        t.getD 2 0 = TkD8 (Tq q) h point 2 res2.1) ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkD8N (Tq q) h claim.weights point res2.1 res2.2 t hres2
          hshape.2 ht hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkD8 (Tq q) h point 0 res2.1 + b * (TkD8 (Tq q) h point 1 res2.1 +
            b * TkD8 (Tq q) h point 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c hh ↦ ClaimShapeD8 h c ∧
            Doomed C (fun q ↦ ClaimTrueD8 (Tq q) h c ∧ R q) hh)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), [], point,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqD8 (Tq q) h point res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
noncomputable def layerSpecD8 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeD8 h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6D8 h step claim)
      (Doomed C (fun q ↦ ClaimTrueD8 (afterRoundD8 (Tq q) step) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeD8 h c ∧ Doomed C (fun q ↦ ClaimTrueD8 (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPD8_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSD8 h step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueD8_of_iota (Tq q) step h claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 2 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXD8_plainFamily h claim.weights Tq res.2 1) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXD8_nil, List.nil_append, FPD8_full _ _ _ _ _ hshape.1 hres, one_mul], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 11 then
      (tailSpecD8 hst hcard R Tq h claim hshape res.2 hres res2 hres2 hβ).mono
        (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXD8_full _ _ _ _ _ _ hres2], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
noncomputable def layersSpecD8 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = 8 → (claim : KClaim E2) → ClaimShapeD8 h claim →
      Spec (layers6D8 h (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueD8 (statesOfD8 (Iq q) d) h claim ∧ R q))
        (fun c hh ↦ ClaimShapeD8 h c ∧
          Doomed C (fun q ↦ ClaimTrueD8 (statesOfD8 (Iq q) 8) h c ∧ R q) hh) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpecD8 (T := T) hst hcard R (fun q ↦ statesOfD8 (Iq q) (d + 1)) d h claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueD8_round (Iq q) (by omega) h claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeD8 h c ∧
        Doomed C (fun q ↦ ClaimTrueD8 (statesOfD8 (Iq q) 8) h c ∧ R q) hh) c).mono
      (fun _ h' ↦ by rw [show d + 1 = 8 by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpecD8 (T := 0) hst hcard R (fun q ↦ statesOfD8 (Iq q) (d + 1)) d h claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueD8_round (Iq q) (by omega) h claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeD8 h c then
      (layersSpecD8 hst hcard R Iq h hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end LayerSpecD8

section HeadEndD8

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

def outClaimsTrueMidD8 (I : ℕ → ℕ → KeccakState) (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateD8 I 2 8 x) l) = output.getD l 0

def midAgreeD8 (I : ℕ → ℕ → KeccakState) (inst : List F) : Prop :=
  ∀ m < 2, ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateD8 I m 8 x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

def OpenTrueD8 (I : ℕ → ℕ → KeccakState) (inst segment lanesPt : List F) (committed : F) : Prop :=
  committed = ∑ m ∈ range 2, eqAtF segment m *
    ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- The 75 segment-output mismatches, indexed by `u = m + 4 * l` (`m < 3, l < 25`) in `2^7 = 128`. -/
def startDeltaD8 (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if u / 4 < 25 ∧ u % 4 < 3 then
    stepMleK h inst (fun x ↦ laneWord (segStateD8 I (u % 4) 8 x) (u / 4)) +
      (if u % 4 = 2 then output.getD (u / 4) 0
        else stepMleK h inst (fun x ↦ laneWord (I (u % 4 + 1) x) (u / 4)))
  else 0

theorem claims_of_zeroOnD8 (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaD8 h I inst output) [] 7) :
    outClaimsTrueMidD8 h I inst output ∧ midAgreeD8 h I inst := by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have := hz (2 + 4 * l) (by omega)
    have e1 : (2 + 4 * l) / 4 = l := by omega
    have e2 : (2 + 4 * l) % 4 = 2 := by omega
    rw [startDeltaD8, e1, e2, ite_eq_left ⟨hl, by omega⟩, ite_eq_left rfl] at this
    exact addF_eq_zero_iff.1 this
  · have := hz (m + 4 * l) (by omega)
    have e1 : (m + 4 * l) / 4 = l := by omega
    have e2 : (m + 4 * l) % 4 = m := by omega
    rw [startDeltaD8, e1, e2, ite_eq_left ⟨hl, by omega⟩, ite_eq_right (by omega)] at this
    exact addF_eq_zero_iff.1 this

theorem zeroOn_of_firstD8 (I : ℕ → ℕ → KeccakState) {inst segment lanesPt output : List F}
    (hi : inst.length = h) (hs : segment.length = 2) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : F)
    (hopen : OpenTrueD8 h I inst segment lanesPt committed)
    (htrue : ClaimTrueD8 (statesOfD8 I 0) h
      (firstClaimD8 inst segment lanesPt output committed)) :
    ZeroOnF (startDeltaD8 h I inst output) (segment ++ lanesPt) 7 := by
  rw [zeroOnF_full _ (by simp [hs, hl])]
  rw [ClaimTrueD8, firstClaimD8_sum h I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernelF segment).getD 2 0 = eqAtF segment 2 := by
    rw [eqKernelF_getD, hs]; simp
  change committed + (eqKernelF segment).getD 2 0 *
    dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  rw [OpenTrueD8] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 7), eqAtF (segment ++ lanesPt) w *
        startDeltaD8 h I inst output w =
      ∑ m ∈ range 4, eqAtF segment m * ∑ l ∈ range 32, eqAtF lanesPt l *
        startDeltaD8 h I inst output (4 * l + m) := by
    rw [show 2 ^ 7 = 32 * 4 from rfl, sum_range_mulK 32 4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (4 * l + m) / 4 = l := by omega
    rw [eqAtF_append, hs, eqAtF_mod segment, hs, show (2 : ℕ) ^ 2 = 4 from rfl, e1,
      show (4 * l + m) % 4 = m by omega]
    ring
  have hm3 : ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaD8 h I inst output (4 * l + 3) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [startDeltaD8, ite_eq_right (by omega), mul_zero]
  have hzero : ∀ m < 3, ∑ x ∈ range 7, eqAtF lanesPt (25 + x) *
      startDeltaD8 h I inst output (4 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDeltaD8, ite_eq_right (by omega), mul_zero]
  have hm_lt : ∀ m < 2, ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaD8 h I inst output (4 * l + m) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateD8 I m 8 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l) := by
    intro m hm
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero m (by omega), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaD8, show (4 * l + m) / 4 = l by omega, show (4 * l + m) % 4 = m by omega,
      ite_eq_left ⟨hl'', by omega⟩, ite_eq_right (by omega), mul_add]
  have hm2 : ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaD8 h I inst output (4 * l + 2) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateD8 I 2 8 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 2 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaD8, show (4 * l + 2) / 4 = l by omega, show (4 * l + 2) % 4 = 2 by omega,
      ite_eq_left ⟨hl'', by omega⟩, ite_eq_left rfl, mul_add]
  have hsum2 : ∑ m ∈ range 2, eqAtF segment m *
        ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaD8 h I inst output (4 * l + m) =
      (∑ m ∈ range 2, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (segStateD8 I m 8 x) l)) +
      (∑ m ∈ range 2, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm), mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 3), hm3, mul_zero, add_zero,
    Finset.sum_range_succ (n := 2), hsum2, hm2]
  rw [Finset.sum_range_succ (n := 2)] at htrue
  linear_combination (-1 : F) * htrue + (-1 : F) * hopen +
    (CharTwo.two_eq_zero (R := F)) * (eqAtF segment 2 *
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 + committed)

end HeadEndD8

/-- Closed-form middle-state weight at 7-bit slot point `ϱ` (`2` committed mid-states: `25 ≤ o < 75`). -/
def midWtD8 (rseg rlane ϱ : List E2) : E2 :=
  ∑ m ∈ range 2, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

def wmFD8 (rseg rlane : List E2) (o : ℕ) : E2 :=
  if 25 ≤ o ∧ o < 75 then eqAtF rseg (o / 25 - 1) * eqAtF rlane (o % 25) else 0

def WmFD8 (rseg rlane pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 7), eqAtF pt o * wmFD8 rseg rlane o

def QmFD8 (h : ℕ) (col : ℕ → K) (inst pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 7), eqAtF pt o * stepMleK h inst (fun x ↦ col (x + 2 ^ h * o))

def FmFD8 (h : ℕ) (col : ℕ → K) (inst rseg rlane acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ WmFD8 rseg rlane pt * QmFD8 h col inst pt) 7 acc

theorem FmFD8_plain {β : Type} (h : ℕ) (col : β → ℕ → K) (inst rseg rlane : List E2) :
    PlainFamilyF (fun q acc ↦ FmFD8 h (col q) inst rseg rlane acc) 2 7 :=
  cube_plainFamilyF (fun q pt ↦ WmFD8 rseg rlane pt * QmFD8 h (col q) inst pt) 7
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem sum_mid_slotsD8 (f : ℕ → E2) :
    ∑ o ∈ range (2 ^ 7), (if 25 ≤ o ∧ o < 75 then f o else 0) =
      ∑ m ∈ range 2, ∑ l ∈ range 25, f (25 * (m + 1) + l) := by
  rw [show 2 ^ 7 = 25 + (2 * 25 + 53) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ o ∈ range 25, (if 25 ≤ o ∧ o < 75 then f o else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by rw [ite_eq_right (by have := Finset.mem_range.1 ho; omega)]
  have h3 : ∑ o ∈ range 53, (if 25 ≤ 25 + (2 * 25 + o) ∧ 25 + (2 * 25 + o) < 75 then
      f (25 + (2 * 25 + o)) else 0) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ by rw [ite_eq_right (by omega)]
  rw [h1, h3, zero_add, add_zero, sum_range_mulK 2 25]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hl' := Finset.mem_range.1 hl
  rw [ite_eq_left (by omega), show 25 + (25 * m + l) = 25 * (m + 1) + l by omega]

theorem FmFD8_nil (h : ℕ) (col : ℕ → K) (inst rseg rlane : List E2) :
    FmFD8 h col inst rseg rlane [] =
      ∑ m ∈ range 2, eqAtF rseg m * ∑ l ∈ range 25, eqAtF rlane l *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l))) := by
  rw [FmFD8, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 7), WmFD8 rseg rlane (bitsF u 7) * QmFD8 h col inst (bitsF u 7) =
      (if 25 ≤ u ∧ u < 75 then eqAtF rseg (u / 25 - 1) * eqAtF rlane (u % 25) *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * u)) else 0) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [WmFD8, QmFD8, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', wmFD8]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hu, sum_mid_slotsD8]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]
  ring

theorem WmFD8_eq (rseg rlane pt : List E2) : WmFD8 rseg rlane pt = midWtD8 rseg rlane pt := by
  rw [WmFD8, midWtD8]
  have h : ∀ o, eqAtF pt o * wmFD8 rseg rlane o =
      if 25 ≤ o ∧ o < 75 then eqAtF rseg (o / 25 - 1) * (eqAtF pt o * eqAtF rlane (o % 25)) else 0 := by
    intro o; rw [wmFD8]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun o _ ↦ h o, sum_mid_slotsD8]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]

theorem QmFD8_full {h : ℕ} (col : ℕ → K) {inst pt : List E2} (ha : inst.length = h)
    (hpt : pt.length = 7) : QmFD8 h col inst pt = stepMleK (h + 7) (inst ++ pt) col := by
  rw [stepMleK, ← hpt, col_splitF ha, QmFD8, hpt]
  rfl

/-- Unpacked `S = 3, D = 8` reduction head: `G(4) D(6)` (`7` coords), `c_st`, `8` layers, `7` slot rounds, `c_out`. -/
def kHead6D8 (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 6 >>= fun sl ↦
  e2Read >>= fun cst ↦
  layers6D8 h (List.range 8)
    (firstClaimD8 inst (sl.take 2) (sl.drop 2) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate 7 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtD8 (sl.take 2) (sl.drop 2) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

def kHead6D8Flat (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 6 >>= fun sl ↦
  VerifierProgram.readScalar >>= fun c ↦
  layers6D8 h (List.range' 0 (7 + 1))
    (firstClaimD8 inst (sl.take 2) (sl.drop 2) output (e2OfE c)) >>= fun claim ↦
  sumcheckE2 gC2 (e2OfE c) 3 (List.replicate 7 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtD8 (sl.take 2) (sl.drop 2) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, e2OfE c, claim, om.1, cout⟩

theorem kHead6D8_flat (h : ℕ) (inst output : List E2) :
    kHead6D8 h inst output = kHead6D8Flat h inst output := by
  have heq : List.range 8 = List.range' 0 (7 + 1) := by rw [List.range_eq_range']
  simp only [kHead6D8, kHead6D8Flat, heq]
  rfl

/-- Closed-form `S = 3, D = 8` sponge input-end weight of slice `z` at 7-bit slot point `ϱs` (`m < 3`). -/
def spWtD8 {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 3, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- Unpacked `S = 3, D = 8` sponge input end (`7` slot rounds, `64` slices). -/
def spongeEnd6D8 (h : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 7 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (∑ z ∈ range 64,
    spWtD8 (claim.point.drop h) claim.weights lv.1 z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, s⟩

/-- Unpacked `S = 3, D = 8` sponge core. -/
def spongeCore6D8 (h : ℕ) (inst output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6D8 h inst output >>= fun hd ↦ spongeEnd6D8 h hd.claim >>= fun en ↦ pure (hd, en)

/-- Unpacked `S = 3, D = 8` sponge caller (`h` instance coords, `25` output scalars, `S = 3, D = 8` core). -/
def spCaller6D8 (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCore6D8 h r v >>= fun res ↦
  pure (r, v, res)

theorem spCaller6D8_eq (m : ℕ) :
    spCaller6D8 (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCore6D8 (m + 1) r v >>= fun res ↦ pure (r, v, res)) := rfl

section EndAlgD8

variable (h : ℕ)

theorem statesD8_8 (col : ℕ → K) (m x : ℕ) (hm : m < 3) {j : ℕ} (hj : j < 1600) :
    statesOfD8 (inStateD8 h col) 8 m x j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  simp only [statesOfD8, segStateD8, hm, ite_true, Nat.sub_self, roundsFrom_zero, inStateD8]
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

def slotWtD8 (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 75 ∧ z < 64 then eqAtF rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

def WsFD8 (claim : KClaim E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 7), eqAtF pt o * slotWtD8 (claim.point.drop h) claim.weights o z

def QsFD8 (col : ℕ → K) (a : List E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 7), eqAtF pt o * sliceMleFB h col a o z

def FsFD8 (col : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64,
    WsFD8 h claim z pt * QsFD8 h col (claim.point.take h) z pt) 7 acc

theorem FsFD8_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) :
    PlainFamilyF (fun q acc ↦ FsFD8 h (qk q) claim acc) 2 7 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      WsFD8 h claim z pt * QsFD8 h (qk q) (claim.point.take h) z pt) 7
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem FsFD8_nil (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeD8 h claim) :
    FsFD8 h col claim [] =
      claimSumD8 (statesOfD8 (inStateD8 h col) 8) h claim.point claim.weights := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFD8, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 7), ∑ z ∈ range 64, WsFD8 h claim z (bitsF u 7) *
        QsFD8 h col (claim.point.take h) z (bitsF u 7) =
      ∑ z ∈ range 64, slotWtD8 (claim.point.drop h) claim.weights u z *
        sliceMleFB h col (claim.point.take h) u z := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [WsFD8, QsFD8, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, show 2 ^ 7 = 3 * 25 + 53 from rfl, Finset.sum_range_add,
    sum_range_mulK 3 25]
  have hzero : ∑ x ∈ range 53, ∑ z ∈ range 64,
      slotWtD8 (claim.point.drop h) claim.weights (3 * 25 + x) z *
        sliceMleFB h col (claim.point.take h) (3 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotWtD8, ite_eq_right (by omega), zero_mul]
  rw [hzero, add_zero, claimSumD8, show 2 ^ (h + 2) = 4 * 2 ^ h by rw [pow_add]; ring,
    sum_range_mulK 4 (2 ^ h), Finset.sum_range_succ (n := 3)]
  have hm3 : ∑ x ∈ range (2 ^ h), eqAtF claim.point (2 ^ h * 3 + x) *
      ∑ j ∈ range 1600, claim.weights.getD j 0 *
        bitF (statesOfD8 (inStateD8 h col) 8 ((2 ^ h * 3 + x) / 2 ^ h) ((2 ^ h * 3 + x) % 2 ^ h) j) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx' := Finset.mem_range.1 hx
      have hd : (2 ^ h * 3 + x) / 2 ^ h = 3 := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
      rw [hd]
      have hz : ∑ j ∈ range 1600, claim.weights.getD j 0 *
          bitF (statesOfD8 (inStateD8 h col) 8 3 ((2 ^ h * 3 + x) % 2 ^ h) j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [statesOfD8, segStateD8, sbit_zeroKS, bitF]
      rw [hz, mul_zero]
  rw [hm3, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hR : ∀ x ∈ range (2 ^ h),
      eqAtF claim.point (2 ^ h * m + x) *
        ∑ j ∈ range 1600, claim.weights.getD j 0 *
          bitF (statesOfD8 (inStateD8 h col) 8 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim m x) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    conv_lhs => rw [← List.take_append_drop h claim.point]
    rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod]
    have hGin : ∑ j ∈ range 1600, claim.weights.getD j 0 *
        bitF (statesOfD8 (inStateD8 h col) 8 m x j) = GinFB h col claim m x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [statesD8_8 h col m x hm' (Finset.mem_range.1 hj)]
    rw [hGin]
    ring
  symm
  rw [Finset.sum_congr rfl hR]
  simp only [GinFB_eq, sliceMleFB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl' := Finset.mem_range.1 hl
  have hz' := Finset.mem_range.1 hz
  rw [slotWtD8, ite_eq_left (show 25 * m + l < 75 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem spWtD8_eq (claim : KClaim E2) (slot : List E2) {z : ℕ} (hz : z < 64) :
    spWtD8 (claim.point.drop h) claim.weights slot z = WsFD8 h claim z slot := by
  rw [WsFD8, show 2 ^ 7 = 3 * 25 + 53 from rfl, Finset.sum_range_add, sum_range_mulK 3 25]
  have hzero : ∑ x ∈ range 53, eqAtF slot (3 * 25 + x) *
      slotWtD8 (claim.point.drop h) claim.weights (3 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [slotWtD8, ite_eq_right (by omega), mul_zero]
  rw [hzero, add_zero, spWtD8]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [slotWtD8, ite_eq_left (show 25 * m + l < 75 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem slices_eqFD8 (col : ℕ → K) {a slot : List E2} (ha : a.length = h) (hslot : slot.length = 7)
    (z : ℕ) :
    ∑ n ∈ range (2 ^ (h + 7)), eqAtF (a ++ slot) n * bitF ((col n).toBitVec.getLsbD z) =
      QsFD8 h col a z slot := by
  rw [← hslot, col_splitF ha, QsFD8, hslot]
  rfl

theorem final_spFD8 (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeD8 h claim)
    {lv slices : List E2} (hlv : lv.length = 7) (value : E2)
    (hs : SlicesTrue6 (h + 7) col (claim.point.take h ++ lv) slices)
    (hc : ∑ z ∈ range 64, spWtD8 (claim.point.drop h) claim.weights lv z * slices.getD z 0 =
        value) :
    value = FsFD8 h col claim lv := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFD8, cubeSumF_full _ hlv, ← hc]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [spWtD8_eq h claim _ hz', hs.2.2 z hz', slices_eqFD8 h col ha hlv z]

end EndAlgD8

section CallerAlgD8

variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

def midDeltaD8 (m l x : ℕ) : E2 :=
  kF (laneWord (roundsFrom (8 * m) 8 (inState h col m x)) l) +
    kF (col (x + 2 ^ h * (25 * (m + 1) + l)))

/-- Zero-test table for `r` in `2 ^ (h + 7)`: `t < 50` middle states (`m < 2, l < 25`),
`50 ≤ t < 50 + nt` output lanes tied to `Y`. -/
def callDeltaD8 (w : ℕ) : E2 :=
  let t := w / 2 ^ h
  let x := w % 2 ^ h
  if t < 50 then midDeltaD8 h col (t / 25) (t % 25) x
  else if t < 50 + nt then
    kF (Y (t - 50) x) + kF (laneWord (roundsFrom 16 8 (inState h col 2 x)) (t - 50))
  else 0

theorem valid_of_callDeltaD8_zero (hnt : nt ≤ 25)
    (hz : ZeroOnF (callDeltaD8 h nt col Y) [] (h + 7)) :
    RegionValidD8 h col ∧ Lvm.KG.OutRel h nt col Y := by
  rw [zeroOnF_nil] at hz
  have hp := Nat.two_pow_pos h
  have at_ : ∀ x < 2 ^ h, ∀ t < 128, callDeltaD8 h nt col Y (x + 2 ^ h * t) = 0 :=
    fun x hx t ht ↦ hz _ (by rw [pow_add]; nlinarith)
  have hmid : ∀ m < 2, ∀ x < 2 ^ h, ∀ l < 25,
      laneWord (roundsFrom (8 * m) 8 (inState h col m x)) l = col (x + 2 ^ h * (25 * (m + 1) + l)) := by
    intro m hm x hx l hl
    have := at_ x hx (25 * m + l) (by omega)
    simp only [callDeltaD8, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
      show 25 * m + l < 50 by omega, ite_true, show (25 * m + l) / 25 = m by omega,
      show (25 * m + l) % 25 = l by omega, midDeltaD8] at this
    exact (algebraMap K E2).injective (addF_eq_zero_iff.1 this)
  have hv : RegionValidD8 h col := by
    intro m hm x hx
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col (m + 1) x hl, ← hmid m hm x hx l hl, laneWord, Lvm.KG.lane_ofLane']
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  have := at_ x hx (50 + l) (by omega)
  simp only [callDeltaD8, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
    show ¬ 50 + l < 50 by omega, ite_false, show 50 + l < 50 + nt by omega, ite_true,
    Nat.add_sub_cancel_left] at this
  rw [(algebraMap K E2).injective (addF_eq_zero_iff.1 this), RegionValidD8_out hv hx]

theorem callDeltaD8_zeroOn {r v : List E2} (hr : r.length = h) (hnt : nt ≤ 25)
    (hout : outClaimsTrueMidD8 h (inStateD8 h col) r v) (hmid : midAgreeD8 h (inStateD8 h col) r)
    (htied : ∀ l < nt, stepMleK h r (Y l) = v.getD l 0) :
    ZeroOnF (callDeltaD8 h nt col Y) r (h + 7) := by
  intro t ht
  rw [hr, show h + 7 - h = 7 by omega] at ht
  unfold foldTF
  rw [hr]
  have e : ∀ w ∈ range (2 ^ h), callDeltaD8 h nt col Y (w + 2 ^ h * t) =
      if t < 50 then midDeltaD8 h col (t / 25) (t % 25) w
      else if t < 50 + nt then
        kF (Y (t - 50) w) + kF (laneWord (roundsFrom 16 8 (inState h col 2 w)) (t - 50))
      else 0 := by
    intro w hw
    have hw' := Finset.mem_range.1 hw
    rw [callDeltaD8, Lvm.KG.idx_div h hw', Lvm.KG.idx_mod h hw']
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have hm' : t / 25 < 2 := by omega
    have hl' : t % 25 < 25 := Nat.mod_lt _ (by norm_num)
    have hm : stepMleK h r (fun x ↦ laneWord (roundsFrom (8 * (t / 25)) 8 (inState h col (t / 25) x)) (t % 25)) =
        stepMleK h r (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) := by
      have hmid0 := hmid (t / 25) hm' (t % 25) hl'
      have eL : (fun x ↦ laneWord (segStateD8 (inStateD8 h col) (t / 25) 8 x) (t % 25)) =
          fun x ↦ laneWord (roundsFrom (8 * (t / 25)) 8 (inState h col (t / 25) x)) (t % 25) :=
        funext fun x ↦ by simp [segStateD8, inStateD8, show t / 25 < 3 by omega]
      have eR : (fun x ↦ laneWord (inStateD8 h col (t / 25 + 1) x) (t % 25)) =
          fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25)) :=
        funext fun x ↦ by
          simp only [inStateD8, show t / 25 + 1 < 3 by omega, ite_true]
          exact laneWord_inState h col (t / 25 + 1) x hl'
      rw [eL, eR] at hmid0
      exact hmid0
    simp only [stepMleK] at hm
    simp only [midDeltaD8, mul_add, Finset.sum_add_distrib, hm]
    exact CharTwo.add_self_eq_zero _
  · have h3 := htied (t - 50) (by omega)
    have h4 : stepMleK h r (fun x ↦ laneWord (roundsFrom 16 8 (inState h col 2 x)) (t - 50)) =
        v.getD (t - 50) 0 := by
      have h40 := hout (t - 50) (by omega)
      have eL : (fun x ↦ laneWord (segStateD8 (inStateD8 h col) 2 8 x) (t - 50)) =
          fun x ↦ laneWord (roundsFrom 16 8 (inState h col 2 x)) (t - 50) :=
        funext fun x ↦ by simp [segStateD8, inStateD8]
      rwa [eL] at h40
    simp only [stepMleK] at h3 h4
    simp only [mul_add, Finset.sum_add_distrib, h3, h4]
    exact CharTwo.add_self_eq_zero _
  · simp

end CallerAlgD8

/-- Claims left by `spCaller6D8 h` on `2 ^ (h + 7)` words of `sp` and `nt` tied lanes of `Y`. -/
def SpongeClaimsD8 (h nt : ℕ) (sp : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOut) : Prop :=
  ColTrue (h + 7) sp (out.1 ++ out.2.2.1.ϱm, out.2.2.1.cout) ∧
    SlicesTrue6 (h + 7) sp out.2.2.2.pt out.2.2.2.s ∧
    ∀ l < nt, stepMleK h out.1 (Y l) = out.2.1.getD l 0

/-- Lengths of `spCaller6D8 h`'s output. -/
def SpongeShapeD8 (h : ℕ) (out : SpOut) : Prop :=
  out.1.length = h ∧ out.2.1.length = 25 ∧ out.2.2.1.sl.length = 7 ∧
    ClaimShapeD8 h out.2.2.1.claim ∧ out.2.2.1.ϱm.length = 7 ∧ out.2.2.2.ϱ.length = 7 ∧
    out.2.2.2.pt.length = h + 7 ∧ out.2.2.2.s.length = 64

section SpCallerSpecD8

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev HeadPostD8 (h : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (R : β → Prop)
    (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = 7 ∧ ClaimShapeD8 h out.claim ∧ out.ϱm.length = 7 ∧
    Doomed C (fun q ↦ ClaimTrueD8 (statesOfD8 (I q) 8) h out.claim ∧
      stepMleK (h + 7) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
noncomputable def headSpecD8 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (h : ℕ)
    (hI : ∀ q m, m < 2 → ∀ x, ∀ l < 25,
      laneWord (I q (m + 1) x) l = col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst output : List E2} (hi : inst.length = h) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHead6D8 h inst output)
      (Doomed C (fun q ↦ outClaimsTrueMidD8 h (I q) inst output ∧
        midAgreeD8 h (I q) inst ∧ R q))
      (HeadPostD8 (C := C) h I col R inst) εS 0 T :=
  Spec.congr (kHead6D8_flat h inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDeltaD8 h (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 6 (ZeroAliveF δ R 7) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 7 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOnD8 h (I q) inst output hz
      exact ⟨h1, h2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = 7 then
    have hs : (sl.take 2).length = 2 := by simp [hsl]
    have hl : (sl.drop 2).length = 5 := by simp [hsl]
    ((doomRead (T := 0) hst (fun q ↦ ZeroAliveF δ R 7 sl q) zero_le).mono (fun _ hd ↦ hd.2)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecD8 (T := 0) hst hcard
        (fun q ↦ OpenTrueD8 h (I q) inst (sl.take 2) (sl.drop 2) (e2OfE c) ∧ R q)
        I h errG_c2' 7 0 rfl _ (firstClaimD8_shape (e2OfE c) hi hs)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
        ⟨hsl.le, by
          have := zeroOn_of_firstD8 h (I q) hi hs hl ho _ hop hct
          rwa [List.take_append_drop] at this, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShapeD8 h claim then
      let R' : β → Prop := fun q ↦ ClaimTrueD8 (statesOfD8 (I q) 8) h claim ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R' (FmFD8_plain h col inst (sl.take 2) (sl.drop 2))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 7 [] (e2OfE c)
          (by simp)).mono
        (fun _ (hd : ClaimShapeD8 h claim ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            have hsum : ∀ m ∈ range 2, ∑ l ∈ range 25, eqAtF (sl.drop 2) l *
                stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l ∈ range 25, eqAtF (sl.drop 2) l *
                stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            rw [OpenTrueD8, hv, FmFD8_nil]
            exact Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (hsum m hm), hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = 7 then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmFD8 h (col q) inst (sl.take 2) (sl.drop 2)
            ([] ++ om.1) ∧ R' q))
          (Post := fun _ hh ↦ Doomed C (fun q ↦ ClaimTrueD8 (statesOfD8 (I q) 8) h claim ∧
            stepMleK (h + 7) (inst ++ om.1) (col q) = cout ∧ R q) hh)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmFD8, cubeSumF_full _ hom, ← hcheck, WmFD8_eq,
              QmFD8_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostD8 (C := C) h I col R inst)
          (⟨sl, e2OfE c, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
noncomputable def endSpecD8 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (qk : β → ℕ → K) (h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeD8 h claim) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spongeEnd6D8 h claim)
      (Doomed C (fun q ↦ ClaimTrueD8 (statesOfD8 (inStateD8 h (qk q)) 8) h claim ∧ R q))
      (fun en hh ↦ en.ϱ.length = 7 ∧ en.pt.length = h + 7 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (h + 7) (qk q) en.pt en.s ∧ R q) hh) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R (FsFD8_plain h qk claim) (count := 3) (by norm_num)
      (by norm_num) (g := gC2) (by norm_num) errG_c2 7 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨by rw [ClaimTrueD8, ← FsFD8_nil h (qk q) claim hshape]; exact hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 7 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun hh ↦ s.length = 63 + 1 ∧
        Doomed C (fun q ↦ lv.2 = FsFD8 h (qk q) claim ([] ++ lv.1) ∧ R q) hh)
      (Post := fun _ hh ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦
        SlicesTrue6 (h + 7) (qk q) (claim.point.take h ++ lv.1) s ∧ R q) hh)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_spFD8 h (qk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, claim.point.take h ++ lv.1, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.1], hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

abbrev CorePostD8 (h : ℕ) (sp : β → ℕ → K) (R : β → Prop) (r : List E2) (res : HeadOut × EndOut)
    (hist : List Ev) : Prop :=
  res.1.sl.length = 7 ∧ ClaimShapeD8 h res.1.claim ∧ res.1.ϱm.length = 7 ∧ res.2.ϱ.length = 7 ∧
    res.2.pt.length = h + 7 ∧ res.2.s.length = 64 ∧
    Doomed C (fun q ↦ ColTrue (h + 7) (sp q) (r ++ res.1.ϱm, res.1.cout) ∧
      SlicesTrue6 (h + 7) (sp q) res.2.pt res.2.s ∧ R q) hist

open Classical in
noncomputable def coreSpecD8 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (sp : β → ℕ → K) (h : ℕ) {r v : List E2} (hr : r.length = h) (hv : v.length = 25)
    {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeCore6D8 h r v)
      (Doomed C (fun q ↦ outClaimsTrueMidD8 h (inStateD8 h (sp q)) r v ∧
        midAgreeD8 h (inStateD8 h (sp q)) r ∧ R q))
      (CorePostD8 (C := C) h sp R r) εS 0 T :=
  (headSpecD8 (T := 0) hst hcard R (fun q ↦ inStateD8 h (sp q)) sp h
      (fun q m hm x l hl ↦ by
        simp only [inStateD8, show m + 1 < 3 by omega, ite_true]
        exact laneWord_inState h (sp q) (m + 1) x hl)
      hr hv zero_le).bind' fun hd ↦
  if hh : hd.sl.length = 7 ∧ ClaimShapeD8 h hd.claim ∧ hd.ϱm.length = 7 then
    ((endSpecD8 (T := T) hst hcard
        (fun q ↦ stepMleK (h + 7) (r ++ hd.ϱm) (sp q) = hd.cout ∧ R q) sp h hd.claim hh.2.1
        hT).mono
      (fun _ hp ↦ hp.2.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd, en)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2.1, hh.2.2, hp.1, hp.2.1, hp.2.2.1,
        Doomed.mono hp.2.2.2 fun q ⟨hcol, hs, hR⟩ ↦ ⟨hs, hcol.2, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

abbrev SpPostD8 (h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (out : SpOut)
    (hist : List Ev) : Prop :=
  SpongeShapeD8 h out ∧ Doomed C (fun q ↦ SpongeClaimsD8 h nt (sp q) (Y q) out ∧ R q) hist

open Classical in
noncomputable def spongeSpecD8W (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (m nt : ℕ)
    (hnt : nt ≤ 25) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spCaller6D8 (m + 1))
      (Doomed C (fun q ↦ RegionValidD8 (m + 1) (sp q) ∧ Lvm.KG.OutRel (m + 1) nt (sp q) (Y q) ∧ R q))
      (SpPostD8 (C := C) (m + 1) nt sp Y R) εS 0 T :=
  Spec.congr (spCaller6D8_eq m).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaD8 (m + 1) nt (sp q) (Y q)) R (n := m + 1 + 7) (m := m) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨(valid_of_callDeltaD8_zero (m + 1) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaD8_zero (m + 1) nt (sp q) (Y q) hnt hz).2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = m + 1 then
    ((e2ReadsSpec (T := 0) hst
        (fun q ↦ ZeroOnF (callDeltaD8 (m + 1) nt (sp q) (Y q)) r (m + 1 + 7) ∧ R q) zero_le 24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((coreSpecD8 (T := T) hst hcard
          (fun q ↦ (∀ l < nt, stepMleK (m + 1) r (Y q l) = v.getD l 0) ∧ R q) sp (m + 1) hr hv hT).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hmid, htied, hR⟩ ↦
          ⟨callDeltaD8_zeroOn (m + 1) nt (sp q) (Y q) hr hnt hout hmid htied, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret (r, v, res)).mono
        (fun _ hp ↦ ⟨⟨hr, hv, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩,
          Doomed.mono hp.2.2.2.2.2.2 fun q ⟨⟨hcol, hs, htied⟩, hR⟩ ↦ ⟨hcol, hs, htied, hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **Doom-calculus soundness of `spCaller6D8`** (`S = 3, D = 8`, `h ≥ 5, nt ≤ 25`):
from doom of `RegionValidD8 ∧ OutRel` to doom of `SpongeClaimsD8`. -/
theorem spongeSpecD8 (h nt : ℕ) (hh : 5 ≤ h) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (T : ℝ≥0∞) (hT : T ≤ εS) :
    Nonempty (Spec (spCaller6D8 h)
      (Doomed C (fun q ↦ RegionValidD8 h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧ R q))
      (SpPostD8 (C := C) h nt sp Y R) εS 0 T) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  exact ⟨spongeSpecD8W hst hcard m nt hnt sp Y R hT⟩

end SpCallerSpecD8

section FollowD8

variable (L : List V.Lev)

theorem fq_layer6D8 (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 2) :
    Lvm6.QK.FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 2) (layer6D8 h step cl)
      (opsOf L (layerItemsD8 h)) := by
  have heq : layerItemsD8 h = rep (h + 2) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])) := by
    simp [layerItemsD8, List.append_assoc]
  rw [heq]
  simp only [opsOf_append]
  unfold layer6D8 layerTailB
  refine Lvm6.QK.FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine Lvm6.QK.FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact Lvm6.QK.FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ Lvm6.QK.FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_layers6D8 (h : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = h + 2 →
    Lvm6.QK.FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 2) (layers6D8 h steps cl)
      (opsOf L (rep steps.length (layerItemsD8 h)))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (layerItemsD8 h) =
      layerItemsD8 h ++ rep steps.length (layerItemsD8 h) from rfl, opsOf_append]
    exact Lvm6.QK.FollowsQ.bind (fq_layer6D8 L h s cl hpt) fun c hc ↦ fq_layers6D8 h steps c hc

def headCoreItemsD8 (h : ℕ) : List Item :=
  [.G 4, .D 6] ++ ([.E 1] ++ (rep 8 (layerItemsD8 h) ++ (rep 7 (rnd 2 2) ++ [.E 1])))

theorem fq_kHead6D8 (h : ℕ) (inst output : List E2) (hi : inst.length = h) :
    Lvm6.QK.FollowsQ (fun hd : HeadOut ↦ hd.claim.point.length = h + 2) (kHead6D8 h inst output)
      (opsOf L (headCoreItemsD8 h)) := by
  unfold kHead6D8 headCoreItemsD8
  simp only [opsOf_append]
  refine Lvm6.QK.FollowsQ.bind (fq_gPoint L _ 4 6) fun sl hsl ↦ Lvm6.QK.FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm)
    fun cst _ ↦ ?_
  have hpt : (firstClaimD8 inst (sl.take 2) (sl.drop 2) output cst).point.length = h + 2 := by
    simp only [firstClaimD8, List.length_append, List.length_take, hi, hsl]
    omega
  refine Lvm6.QK.FollowsQ.bind ((fq_layers6D8 L h (List.range 8) _ hpt).congr (by rw [List.length_range]))
    fun c hc ↦ ?_
  exact Lvm6.QK.FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 7 _) fun _ _ ↦
    (fq_e2Read.congr (ops_E L 1).symm).bind_nil fun _ _ ↦ fq_req_ret _ hc

theorem fq_spongeEnd6D8 (h : ℕ) (claim : KClaim E2) :
    Lvm6.QK.FollowsQ (fun _ ↦ True) (spongeEnd6D8 h claim) (opsOf L spEndItemsD8) := by
  unfold spongeEnd6D8 spEndItemsD8
  simp only [opsOf_append]
  exact Lvm6.QK.FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 7 _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

theorem fq_spCaller6D8 (h : ℕ) :
    Lvm6.QK.FollowsQ (fun _ ↦ True) (spCaller6D8 h) (opsOf L (spItemsD8 h)) := by
  have hsp : spItemsD8 h =
      rep h [.G 1] ++ ([.E 25] ++ (headCoreItemsD8 h ++ spEndItemsD8)) := by
    simp [spItemsD8, spHeadItemsD8, headCoreItemsD8, midItemsD8, List.append_assoc]
  rw [hsp]
  simp only [opsOf_append]
  unfold spCaller6D8 spongeCore6D8
  refine Lvm6.QK.FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ Lvm6.QK.FollowsQ.bind (fq_e2Reads L 25) fun v _ ↦ ?_
  exact (Lvm6.QK.FollowsQ.bind (Q := fun _ ↦ True) (fq_kHead6D8 L h r v hr) fun hd _ ↦
    (fq_spongeEnd6D8 L h hd.claim).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial).bind_ret (Q := fun _ ↦ True)
    fun _ _ ↦ trivial

/-- `spCaller6D8 h` follows the exact wire schedule `spItemsD8 h`! -/
theorem spCaller6D8_follows (h : ℕ) :
    Follows (spCaller6D8 h) (opsOf L (spItemsD8 h)) :=
  Lvm6.QK.FollowsQ.follows (fq_spCaller6D8 L h)

theorem allS_spItemsD8 (h : ℕ) : AllS (spItemsD8 h) := by
  have hallL : AllS (layerItemsD8 h) :=
    allS_append (allS_append (allS_rep (allS_rnd 2 2) _) (allS_rep (allS_rnd 3 2) _)) (by simp [AllS, simpleB])
  unfold spItemsD8 spHeadItemsD8 midItemsD8 spEndItemsD8
  exact allS_append (allS_append (allS_append (allS_append (allS_rep (by simp [AllS, simpleB]) _)
      (by simp [AllS, simpleB])) (allS_rep hallL _))
      (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB])))
      (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB]))

theorem spCaller6D8_noCommit (h : ℕ) : Stmt.noCommit (spCaller6D8 h) :=
  nc_of_follows (spCaller6D8_follows [] h) (ops_nocap [] _ (allS_spItemsD8 h))

end FollowD8

/-! ## 4. 2-Half `ksLinkG6_2` (`κs = 12`, `split = 1596`, `isB2`-Switched `B_0 ∈ {1590, 1163}`) -/

/-- Active Child 0 trace block count: `1163` for `b = 2` (`Pure4`), `1590` for `b = 1` (`Leaf4`). -/
def B0Of (isB2 : Bool) : ℕ := if isB2 then 1163 else 1590

/-- All 4 continuation-row intervals of 2-child `Pure4` (`κs = 12`, `split = 1596`, matching `ksLinkG6_2`):
* Child 0 stream: `[1, B0Of isB2)` (`1589` or `1162` rows),
* Child 0 WOTS key leaf: `[1996, 2027)` (`31` rows, linking `32` blocks `1995..2026`),
* Child 1 `Leaf4` stream: `[2049, 3638)` (`1589` rows, linking `1590` blocks `2048..3637`),
* Child 1 WOTS key leaf: `[4044, 4075)` (`31` rows, linking `32` blocks `4043..4074`). -/
def contRowsInner4 (isB2 : Bool) : List ℕ :=
  ((List.range (B0Of isB2 - 1)).map (· + 1)) ++
  ((List.range 31).map (1996 + ·)) ++
  ((List.range 1589).map (2049 + ·)) ++
  ((List.range 31).map (4044 + ·))

theorem contRowsInner4_bounds (isB2 : Bool) : ∀ i ∈ contRowsInner4 isB2, 1 ≤ i ∧ i < 2 ^ 12 := by
  intro i hi
  simp only [contRowsInner4, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · cases isB2 <;> simp [B0Of] at ha <;> omega
  · omega
  · omega
  · omega

theorem contRowsInner4_nodup (isB2 : Bool) : (contRowsInner4 isB2).Nodup := by
  have h1 : ((List.range (B0Of isB2 - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h ↦ by omega
  have h2 : ((List.range 31).map (1996 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by omega
  have h3 : ((List.range 1589).map (2049 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by omega
  have h4 : ((List.range 31).map (4044 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by omega
  have hB : B0Of isB2 ≤ 1590 := by cases isB2 <;> decide
  unfold contRowsInner4
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb; omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩ <;> omega

/-- **Exact 2-half message table of `Pure4` (`κs = 12`, `split = 1596`, ZERO overlap)**:
* `r = k % 2048 < 1590`: `M (k / 2048) r l` (`STREAM_0` / `STREAM_1`),
* `1590 ≤ r < 1596`: `0` (6-row buffer separating `M` and `X`!),
* `1596 ≤ r < 2048`: `X (r - 1536 + 512 * (k / 2048)) l` (`j' = r - 1536 ∈ [60, 512)`). -/
def msgInner4 (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K) (k l : ℕ) : K :=
  let r := k % 2048
  let t := k / 2048
  if r < 1590 then M t r l
  else if r < 1596 then 0
  else X (r - 1536 + 512 * t) l

/-- Char-2 masked `X` table (`0` for `j % 512 < 60`, else `X j l`). -/
def xMasked4 (X : ℕ → ℕ → K) (j l : ℕ) : K :=
  if j % 512 < 60 then 0 else X j l

section MsgInner4Alg

variable {F : Type} [Field F] [Algebra K F] [CharP F 2]

omit [Algebra K F] [CharP F 2] in
private theorem eqAtF_split_lo64 {a : List F} (ha : a.length = 9) {j : ℕ} (hj : j < 64) :
    eqAtF a j = eqAtF ((a.drop 6).take 3) 0 * eqAtF (a.take 6) j := by
  have ht6 : (a.take 6).length = 6 := by simp [ha]
  have hd3 : (a.drop 6).length = 3 := by simp [ha]
  have htk : (a.drop 6).take 3 = a.drop 6 := List.take_of_length_le (by omega)
  rw [htk]
  conv_lhs => rw [← List.take_append_drop 6 a]
  rw [eqAtF_append, ht6, show j / 2 ^ 6 = 0 by omega, eqAtF_mod (a.take 6), ht6,
    show j % 2 ^ 6 = j by omega]
  ring

omit [Algebra K F] [CharP F 2] in
private theorem eqAtF_split_60_63 {a : List F} (ha : a.length = 9) {j : ℕ} (hj : j < 4) :
    eqAtF a (60 + j) = eqAtF ((a.drop 2).take 7) 15 * eqAtF (a.take 2) j := by
  have ht2 : (a.take 2).length = 2 := by simp [ha]
  have hd7 : (a.drop 2).length = 7 := by simp [ha]
  have htk : (a.drop 2).take 7 = a.drop 2 := List.take_of_length_le (by omega)
  rw [htk]
  conv_lhs => rw [← List.take_append_drop 2 a]
  rw [eqAtF_append, ht2, show (60 + j) / 2 ^ 2 = 15 by omega, eqAtF_mod (a.take 2), ht2,
    show (60 + j) % 2 ^ 2 = j by omega]
  ring

omit [Algebra K F] [CharP F 2] in
private theorem eqAtF_zeros3_lt {k : ℕ} (hk : k < 8) :
    eqAtF ([0, 0, 0] : List F) k = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hne
  · simp [eqAtF]
  · rw [ite_eq_right hne]
    simp only [eqAtF]
    by_cases b0 : k % 2 = 1
    · simp [b0]
    · by_cases b1 : k / 2 % 2 = 1
      · simp [b0, b1]
      · have b2 : k / 2 / 2 % 2 = 1 := by omega
        simp [b0, b1, b2]

omit [Algebra K F] in
private theorem eqAtF_15_7_lt {k : ℕ} (hk : k < 128) :
    eqAtF ([1, 1, 1, 1, 0, 0, 0] : List F) k = if k = 15 then 1 else 0 := by
  have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rcases eq_or_ne k 15 with rfl | hne
  · simp [eqAtF]
  · rw [ite_eq_right hne]
    simp only [eqAtF]
    by_cases b0 : k % 2 = 1
    · by_cases b1 : k / 2 % 2 = 1
      · by_cases b2 : k / 2 / 2 % 2 = 1
        · by_cases b3 : k / 2 / 2 / 2 % 2 = 1
          · by_cases b4 : k / 2 / 2 / 2 / 2 % 2 = 1
            · simp [b0, b1, b2, b3, b4]
            · by_cases b5 : k / 2 / 2 / 2 / 2 / 2 % 2 = 1
              · simp [b0, b1, b2, b3, b4, b5]
              · have b6 : k / 2 / 2 / 2 / 2 / 2 / 2 % 2 = 1 := by omega
                simp [b0, b1, b2, b3, b4, b5, b6]
          · simp [b0, b1, b2, b3, h2]
        · simp [b0, b1, b2, h2]
      · simp [b0, b1, h2]
    · simp [b0, h2]

omit [CharP F 2] in
private theorem stepMleF_lo64_eq (X : ℕ → K) {pt : List F} (hpt : pt.length = 12) :
    stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) X =
      ∑ t ∈ range 2, eqAtF [pt.getD 11 0] t *
        ∑ j ∈ range 64, eqAtF (pt.take 6) j * kF (X (j + 512 * t)) := by
  have h6 : (pt.take 6).length = 6 := by simp [hpt]
  have h9 : (pt.take 6 ++ [0, 0, 0]).length = 9 := by simp [h6]
  have hcat : pt.take 6 ++ [0, 0, 0, pt.getD 11 0] = (pt.take 6 ++ [0, 0, 0]) ++ [pt.getD 11 0] := by
    simp
  rw [hcat, ← xhalves_mle 9 X h9 (pt.getD 11 0)]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (HMul.hMul _) ?_
  rw [show 2 ^ 9 = 64 + 448 from rfl, Finset.sum_range_add]
  have hhi : ∑ j ∈ range 448, eqAtF (pt.take 6 ++ [0, 0, 0]) (64 + j) * kF (X (64 + j + 512 * t)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      rw [eqAtF_append, h6, show (64 + j) / 2 ^ 6 = 1 + j / 64 by omega,
        eqAtF_zeros3_lt (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
  rw [hhi, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [eqAtF_append, h6, show j / 2 ^ 6 = 0 by omega, eqAtF_zeros3_lt (by omega), ite_eq_left rfl,
    mul_one, eqAtF_mod (pt.take 6), h6, show j % 2 ^ 6 = j by omega]

private theorem stepMleF_60_63_eq (X : ℕ → K) {pt : List F} (hpt : pt.length = 12) :
    stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) X =
      ∑ t ∈ range 2, eqAtF [pt.getD 11 0] t *
        ∑ j ∈ range 4, eqAtF (pt.take 2) j * kF (X (60 + j + 512 * t)) := by
  have h2 : (pt.take 2).length = 2 := by simp [hpt]
  have h9 : (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0]).length = 9 := by simp [h2]
  have hcat : pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0] =
      (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0]) ++ [pt.getD 11 0] := by simp
  rw [hcat, ← xhalves_mle 9 X h9 (pt.getD 11 0)]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (HMul.hMul _) ?_
  rw [show 2 ^ 9 = 60 + (4 + 448) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have hlo : ∑ j ∈ range 60, eqAtF (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0]) j * kF (X (j + 512 * t)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      rw [eqAtF_append, h2, eqAtF_15_7_lt (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
  have hhi : ∑ j ∈ range 448, eqAtF (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0]) (60 + (4 + j)) *
      kF (X (60 + (4 + j) + 512 * t)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      rw [eqAtF_append, h2, eqAtF_15_7_lt (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
  rw [hlo, hhi, zero_add, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [eqAtF_append, h2, show (60 + j) / 2 ^ 2 = 15 by omega, eqAtF_15_7_lt (by omega), ite_eq_left rfl,
    mul_one, eqAtF_mod (pt.take 2), h2, show (60 + j) % 2 ^ 2 = j by omega]

/-- **Char-2 `j' < 60` `X`-exclusion identity (`60 = 64 - 4`)**: masking `j' < 60` out of `X` equals
`X(ρ'_{0..8}, ρ'_{11}) + eq(ρ'_{6..8}, 0) * X(ρ'_{0..5}, 0^3, ρ'_{11}) + eq(ρ'_{2..8}, 15) * X(ρ'_{0..1}, 1^4, 0^3, ρ'_{11})`! -/
theorem xMasked4_mle (X : ℕ → ℕ → K) (l : ℕ) {pt : List F} (hpt : pt.length = 12) :
    stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ xMasked4 X j l) =
      stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ X j l) +
        eqAtF ((pt.drop 6).take 3) 0 *
          stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l) +
        eqAtF ((pt.drop 2).take 7) 15 *
          stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l) := by
  have h9 : (pt.take 9).length = 9 := by simp [hpt]
  have htake6 : (pt.take 9).take 6 = pt.take 6 := by rw [List.take_take]; rfl
  have hdrop6 : ((pt.take 9).drop 6).take 3 = (pt.drop 6).take 3 := by
    rw [List.drop_take, List.take_take]; rfl
  have htake2 : (pt.take 9).take 2 = pt.take 2 := by rw [List.take_take]; rfl
  have hdrop2 : ((pt.take 9).drop 2).take 7 = (pt.drop 2).take 7 := by
    rw [List.drop_take, List.take_take]; rfl
  rw [← xhalves_mle 9 (fun j ↦ xMasked4 X j l) h9 (pt.getD 11 0),
      ← xhalves_mle 9 (fun j ↦ X j l) h9 (pt.getD 11 0),
      stepMleF_lo64_eq (fun j ↦ X j l) hpt,
      stepMleF_60_63_eq (fun j ↦ X j l) hpt,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcomm1 : eqAtF ((pt.drop 6).take 3) 0 * (eqAtF [pt.getD 11 0] t *
      ∑ j ∈ range 64, eqAtF (pt.take 6) j * kF (X (j + 512 * t) l)) =
    eqAtF [pt.getD 11 0] t * (eqAtF ((pt.drop 6).take 3) 0 *
      ∑ j ∈ range 64, eqAtF (pt.take 6) j * kF (X (j + 512 * t) l)) := by ring
  have hcomm2 : eqAtF ((pt.drop 2).take 7) 15 * (eqAtF [pt.getD 11 0] t *
      ∑ j ∈ range 4, eqAtF (pt.take 2) j * kF (X (60 + j + 512 * t) l)) =
    eqAtF [pt.getD 11 0] t * (eqAtF ((pt.drop 2).take 7) 15 *
      ∑ j ∈ range 4, eqAtF (pt.take 2) j * kF (X (60 + j + 512 * t) l)) := by ring
  rw [hcomm1, hcomm2, ← mul_add, ← mul_add]
  refine congrArg (HMul.hMul _) ?_
  rw [show 2 ^ 9 = 60 + (4 + 448) from rfl, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_add]
  have hlo0 : ∑ j ∈ range 60, eqAtF (pt.take 9) j * kF (xMasked4 X (j + 512 * t) l) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      simp [xMasked4, show (j + 512 * t) % 512 = j by omega, hj']
  have hmidEq : ∑ j ∈ range 4, eqAtF (pt.take 9) (60 + j) * kF (xMasked4 X (60 + j + 512 * t) l) =
      ∑ j ∈ range 4, eqAtF (pt.take 9) (60 + j) * kF (X (60 + j + 512 * t) l) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      simp [xMasked4, show (60 + j + 512 * t) % 512 = 60 + j by omega, show ¬ (60 + j < 60) by omega]
  have hhiEq : ∑ j ∈ range 448, eqAtF (pt.take 9) (60 + (4 + j)) * kF (xMasked4 X (60 + (4 + j) + 512 * t) l) =
      ∑ j ∈ range 448, eqAtF (pt.take 9) (60 + (4 + j)) * kF (X (60 + (4 + j) + 512 * t) l) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      simp [xMasked4, show (60 + (4 + j) + 512 * t) % 512 = 60 + (4 + j) by omega,
        show ¬ (60 + (4 + j) < 60) by omega]
  have h64Eq : eqAtF ((pt.drop 6).take 3) 0 * ∑ j ∈ range 64, eqAtF (pt.take 6) j * kF (X (j + 512 * t) l) =
      (∑ j ∈ range 60, eqAtF (pt.take 9) j * kF (X (j + 512 * t) l)) +
      (∑ j ∈ range 4, eqAtF (pt.take 9) (60 + j) * kF (X (60 + j + 512 * t) l)) := by
    rw [show 64 = 60 + 4 from rfl, Finset.sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [eqAtF_split_lo64 h9 (by omega : j < 64), htake6, hdrop6]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [eqAtF_split_lo64 h9 (by omega : 60 + j < 64), htake6, hdrop6]; ring
  have h4Eq : eqAtF ((pt.drop 2).take 7) 15 * ∑ j ∈ range 4, eqAtF (pt.take 2) j * kF (X (60 + j + 512 * t) l) =
      ∑ j ∈ range 4, eqAtF (pt.take 9) (60 + j) * kF (X (60 + j + 512 * t) l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [eqAtF_split_60_63 h9 hj', htake2, hdrop2]; ring
  rw [hlo0, zero_add, hmidEq, hhiEq, h64Eq, h4Eq]
  set A0 := ∑ j ∈ range 60, eqAtF (pt.take 9) j * kF (X (j + 512 * t) l)
  set A1 := ∑ j ∈ range 4, eqAtF (pt.take 9) (60 + j) * kF (X (60 + j + 512 * t) l)
  set B  := ∑ j ∈ range 448, eqAtF (pt.take 9) (60 + (4 + j)) * kF (X (60 + (4 + j) + 512 * t) l)
  linear_combination -(A0 + A1) * CharTwo.two_eq_zero (R := F)

/-- **Exact algebraic MLE identity of `msgInner4`** (matches `ksLinkG6_2` + `ccGoPure4` verbatim!):
`stepMleF 12 pt (msgInner4 M X · l)` splits cleanly into `cM2` (`x < 1590`) +
`selX * (X_full + selLo64 * X_lo64 + sel60 * X_60_63)` (`r ∈ [1596, 2048)`), with ZERO overlap! -/
theorem msgInner4_mle (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K) (l : ℕ)
    {pt : List F} (hpt : pt.length = 12) :
    stepMleF 12 pt (fun k ↦ msgInner4 M X k l) =
      (∑ t ∈ range 2, eqAtF [pt.getD 11 0] t *
          ∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (M t x l)) +
        (pt.getD 9 0 * pt.getD 10 0) *
          (stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ X j l) +
            eqAtF ((pt.drop 6).take 3) 0 *
              stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l) +
            eqAtF ((pt.drop 2).take 7) 15 *
              stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l)) := by
  have hsel : pt.getD 9 0 * pt.getD 10 0 = selXHF 11 9 pt := by
    unfold selXHF selXF prodF
    have hlen : (pt.take 11).length = 11 := by simp [hpt]
    have hd : (pt.take 11).drop 9 = [pt.getD 9 0, pt.getD 10 0] := by
      have h9 : 9 < (pt.take 11).length := by omega
      have h10 : 10 < (pt.take 11).length := by omega
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi : i < 2 := by simpa using hi2
        match i with
        | 0 =>
          rw [List.getD_eq_getElem _ _ (by omega : 9 < pt.length)]
          simp
        | 1 =>
          rw [List.getD_eq_getElem _ _ (by omega : 10 < pt.length)]
          simp
    rw [hd]
    simp
  rw [hsel, ← xMasked4_mle X l hpt]
  have h11 : (pt.take 11).length = 11 := by simp [hpt]
  have hsplit : pt = pt.take 11 ++ [pt.getD 11 0] := by
    conv_lhs => rw [← List.take_append_drop 11 pt]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
      List.getD_eq_getElem _ _ (by omega)]
  have h9 : (pt.take 9).length = 9 := by simp [hpt]
  have htk9 : (pt.take 11).take 9 = pt.take 9 := by rw [List.take_take]; rfl
  rw [← xhalves_mle 9 (fun j ↦ xMasked4 X j l) h9 (pt.getD 11 0), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  unfold stepMleF
  rw [show 2 ^ 12 = 2048 + 2048 from rfl, Finset.sum_range_add]
  conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have half_eq : ∀ t < 2,
      ∑ x ∈ range 2048, eqAtF pt (x + 2048 * t) * kF (msgInner4 M X (x + 2048 * t) l) =
        eqAtF [pt.getD 11 0] t *
          (∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (M t x l) +
            selXHF 11 9 pt * ∑ j ∈ range 512, eqAtF (pt.take 9) j * kF (xMasked4 X (j + 512 * t) l)) := by
    intro t ht
    have hfactor : ∀ x ∈ range 2048,
        eqAtF pt (x + 2048 * t) * kF (msgInner4 M X (x + 2048 * t) l) =
          eqAtF [pt.getD 11 0] t * (eqAtF (pt.take 11) x * kF (msgInner4 M X (x + 2048 * t) l)) := by
      intro x hx
      have hx' : x < 2 ^ (pt.take 11).length := by rw [h11]; exact Finset.mem_range.1 hx
      conv_lhs => rw [hsplit]
      have hc := eqAtF_cat (pt.take 11) [pt.getD 11 0] hx' t
      rw [h11] at hc
      rw [show (2 : ℕ) ^ 11 = 2048 from rfl] at hc
      rw [hc]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    refine congrArg (HMul.hMul _) ?_
    rw [show 2048 = 1590 + (6 + 452) from rfl, Finset.sum_range_add, Finset.sum_range_add]
    have hM : ∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (msgInner4 M X (x + 2048 * t) l) =
        ∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (M t x l) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_range.1 hx
        simp [msgInner4, show (x + 2048 * t) % 2048 = x by omega,
          show (x + 2048 * t) / 2048 = t by omega, hx']
    have hGap : ∑ x ∈ range 6, eqAtF (pt.take 11) (1590 + x) * kF (msgInner4 M X (1590 + x + 2048 * t) l) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_range.1 hx
        simp [msgInner4, show (1590 + x + 2048 * t) % 2048 = 1590 + x by omega,
          show ¬ (1590 + x < 1590) by omega, show 1590 + x < 1596 by omega]
    have hX : ∑ j ∈ range 452, eqAtF (pt.take 11) (1590 + (6 + j)) *
          kF (msgInner4 M X (1590 + (6 + j) + 2048 * t) l) =
        selXHF 11 9 pt * ∑ j ∈ range 512, eqAtF (pt.take 9) j * kF (xMasked4 X (j + 512 * t) l) := by
      rw [show 512 = 60 + 452 from rfl, Finset.sum_range_add]
      have hlo : ∑ j ∈ range 60, eqAtF (pt.take 9) j * kF (xMasked4 X (j + 512 * t) l) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' := Finset.mem_range.1 hj
          simp [xMasked4, show (j + 512 * t) % 512 = j by omega, hj']
      rw [hlo, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      have hsp := eqAtF_split (hk := 11) (xl := 9) (by omega) h11 (j := 60 + j) (by omega)
      rw [show Lvm.KG.ksSplitN 11 9 = 1536 by decide, htk9] at hsp
      have heqIdx : 1590 + (6 + j) = 1536 + (60 + j) := by omega
      rw [heqIdx, hsp]
      simp only [msgInner4, xMasked4,
        show (1536 + (60 + j) + 2048 * t) % 2048 = 1536 + (60 + j) by omega,
        show (1536 + (60 + j) + 2048 * t) / 2048 = t by omega,
        show ¬ (1536 + (60 + j) < 1590) by omega,
        show ¬ (1536 + (60 + j) < 1596) by omega,
        show 1536 + (60 + j) - 1536 = 60 + j by omega,
        show (60 + j + 512 * t) % 512 = 60 + j by omega,
        show ¬ (60 + j < 60) by omega, ite_false]
      unfold selXHF
      ring
    rw [hM, hGap, zero_add, hX]
  have h0 := half_eq 0 (by decide)
  have h1 := half_eq 1 (by decide)
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  have h1' : ∑ x ∈ range 2048, eqAtF pt (2048 + x) * kF (msgInner4 M X (2048 + x) l) =
      eqAtF [pt.getD 11 0] 1 *
        (∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (M 1 x l) +
          selXHF 11 9 pt * ∑ j ∈ range 512, eqAtF (pt.take 9) j * kF (xMasked4 X (j + 512) l)) := by
    rw [← h1]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_comm]
  rw [h0, h1']
  simp only [mul_zero, add_zero, mul_one, mul_add]
  ring_nf

end MsgInner4Alg

/-- Output of the 2-half `ksLinkProg2` verifier program (matching `ksLinkG6_2`). -/
structure Link2Out where
  kchal : List E2
  shift : List E2
  val   : E2
  vals  : List E2

/-- **6-claim interface of `ksLinkG6_2`** (`[Y, in, M, X_full, X_lo64, X_60_63]`, matching `ccGoPure4`). -/
def KsClaimsInner4 (ks : ℕ → K) (Y : ℕ → ℕ → K) (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K)
    (lam rho' vals : List E2) : Prop :=
  vals.getD 0 0 = ∑ l ∈ range 25, eqAtF lam l * stepMleF 12 rho' (fun x ↦ Y x l) ∧
  vals.getD 1 0 = ∑ l ∈ range 25, eqAtF lam l * stepMleF 12 rho' (fun x ↦ ks (x + 2 ^ 12 * l)) ∧
  vals.getD 2 0 = ∑ l ∈ range 17, eqAtF lam l *
    ∑ t ∈ range 2, eqAtF [rho'.getD 11 0] t * ∑ x ∈ range 1590, eqAtF (rho'.take 11) x * kF (M t x l) ∧
  vals.getD 3 0 = ∑ l ∈ range 17, eqAtF lam l *
    stepMleF 10 (rho'.take 9 ++ [rho'.getD 11 0]) (fun j ↦ X j l) ∧
  vals.getD 4 0 = ∑ l ∈ range 17, eqAtF lam l *
    stepMleF 10 (rho'.take 6 ++ [0, 0, 0, rho'.getD 11 0]) (fun j ↦ X j l) ∧
  vals.getD 5 0 = ∑ l ∈ range 17, eqAtF lam l *
    stepMleF 10 (rho'.take 2 ++ [1, 1, 1, 1, 0, 0, 0, rho'.getD 11 0]) (fun j ↦ X j l)

/-- **Ideal 2-half `ksLinkProg2` verifier program** matching `ksLinkG6_2` verbatim! -/
def ksLinkProg2 (isB2 : Bool) : VerifierProgram Link2Out :=
  e2Samples gC1 17 >>= fun kchal ↦
  sumcheckE2 gC2 0 3 (List.replicate 12 none) >>= fun sh ↦
  e2Reads 6 >>= fun vals ↦
  let rho := kchal.take 12
  let selX := sh.1.getD 9 0 * sh.1.getD 10 0
  let selLo64 := eqAtF ((sh.1.drop 6).take 3) 0
  let sel60 := eqAtF ((sh.1.drop 2).take 7) 15
  let xNet := vals.getD 3 0 + selLo64 * vals.getD 4 0 + sel60 * vals.getD 5 0
  VerifierProgram.require (sh.2 =
    contShiftF (contRowsInner4 isB2) rho sh.1 * vals.getD 0 0 +
      eqEvalF rho sh.1 * (vals.getD 1 0 + vals.getD 2 0 + selX * xNet)) >>= fun _ ↦
  pure ⟨kchal, sh.1, sh.2, vals⟩

/-- End-of-sumcheck algebraic identity for `ksLinkProg2`:
`FksF 12 12 (contRowsInner4 isB2) ks Y 0 (msgInner4 M X) lam rho pt` matches `ksLinkProg2`'s check! -/
theorem FksInner4_end (isB2 : Bool) (ks : ℕ → K) (Y : ℕ → ℕ → K) (M : ℕ → ℕ → ℕ → K)
    (X : ℕ → ℕ → K) (lam rho pt : List E2) (hr : rho.length = 12) (hpt : pt.length = 12) :
    FksF 12 12 (contRowsInner4 isB2) ks Y (fun _ _ ↦ 0) (msgInner4 M X) lam rho pt =
      contShiftF (contRowsInner4 isB2) rho pt *
          (∑ l ∈ range 25, eqAtF lam l * stepMleF 12 pt (fun x ↦ Y x l)) +
        eqEvalF rho pt *
          ((∑ l ∈ range 25, eqAtF lam l * stepMleF 12 pt (fun x ↦ ks (x + 2 ^ 12 * l))) +
            (∑ l ∈ range 17, eqAtF lam l *
              ∑ t ∈ range 2, eqAtF [pt.getD 11 0] t * ∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (M t x l)) +
            (pt.getD 9 0 * pt.getD 10 0) *
              ((∑ l ∈ range 17, eqAtF lam l * stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ X j l)) +
                eqAtF ((pt.drop 6).take 3) 0 *
                  (∑ l ∈ range 17, eqAtF lam l * stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l)) +
                eqAtF ((pt.drop 2).take 7) 15 *
                  (∑ l ∈ range 17, eqAtF lam l *
                    stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l)))) := by
  have hF := FksF_end 12 12 (contRowsInner4 isB2) ks Y (fun _ _ ↦ 0) (msgInner4 M X) lam
    le_rfl (contRowsInner4_nodup isB2) (contRowsInner4_bounds isB2) hr hpt
  have hsp0 : Lvm.KG.ksSplitN 12 12 = 0 := ksSplitN_self 12
  have hsel1 : selXF 12 pt = (1 : E2) := by
    unfold selXF prodF
    rw [List.drop_of_length_le (by omega)]
    rfl
  rw [hF, hsp0, hsel1, one_mul, List.take_of_length_le (by omega)]
  simp only [Finset.sum_range_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hmsg : ∑ l ∈ range 17, eqAtF lam l * stepMleF 12 pt (fun x ↦ msgInner4 M X x l) =
      (∑ l ∈ range 17, eqAtF lam l *
        ∑ t ∈ range 2, eqAtF [pt.getD 11 0] t * ∑ x ∈ range 1590, eqAtF (pt.take 11) x * kF (M t x l)) +
      (pt.getD 9 0 * pt.getD 10 0) *
        ((∑ l ∈ range 17, eqAtF lam l * stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ X j l)) +
          eqAtF ((pt.drop 6).take 3) 0 *
            (∑ l ∈ range 17, eqAtF lam l * stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l)) +
          eqAtF ((pt.drop 2).take 7) 15 *
            (∑ l ∈ range 17, eqAtF lam l *
              stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l))) := by
    have hR : (pt.getD 9 0 * pt.getD 10 0) *
        ((∑ l ∈ range 17, eqAtF lam l * stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ X j l)) +
          eqAtF ((pt.drop 6).take 3) 0 *
            (∑ l ∈ range 17, eqAtF lam l * stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l)) +
          eqAtF ((pt.drop 2).take 7) 15 *
            (∑ l ∈ range 17, eqAtF lam l *
              stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l))) =
        ∑ l ∈ range 17, eqAtF lam l * ((pt.getD 9 0 * pt.getD 10 0) *
          (stepMleF 10 (pt.take 9 ++ [pt.getD 11 0]) (fun j ↦ X j l) +
            eqAtF ((pt.drop 6).take 3) 0 *
              stepMleF 10 (pt.take 6 ++ [0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l) +
            eqAtF ((pt.drop 2).take 7) 15 *
              stepMleF 10 (pt.take 2 ++ [1, 1, 1, 1, 0, 0, 0, pt.getD 11 0]) (fun j ↦ X j l))) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [msgInner4_mle M X l hpt, mul_add]
  rw [hmsg]
  ring

/-- **Doom-calculus soundness of 2-half `ksLinkProg2`** (`κs = 12`, `split = 1596`, `isB2`-switched `B_0`):
from doom of `SpongeLink 12 (contRowsInner4 isB2) ks Y (msgInner4 M X)` to doom of `KsClaimsInner4`! -/
theorem ksLinkSpec2 {β : Type} {C : List Ev → Set β} [Finite β]
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (isB2 : Bool)
    (ks : β → ℕ → K) (Y : β → ℕ → ℕ → K) (M : β → ℕ → ℕ → ℕ → K) (X : β → ℕ → ℕ → K)
    (R : β → Prop) :
    Nonempty (Spec (ksLinkProg2 isB2)
      (Doomed C (fun q ↦
        Lvm.KG.SpongeLink 12 (contRowsInner4 isB2) (ks q) (Y q) (msgInner4 (M q) (X q)) ∧ R q))
      (fun out hist ↦ out.kchal.length = 17 ∧ out.shift.length = 12 ∧ out.vals.length = 6 ∧
        Doomed C (fun q ↦ KsClaimsInner4 (ks q) (Y q) (M q) (X q)
          (out.kchal.drop 12) out.shift out.vals ∧ R q) hist)
      εS 0 0) := by
  classical
  have h0 : 0 ∉ contRowsInner4 isB2 := fun hm ↦ by
    have := contRowsInner4_bounds isB2 0 hm; omega
  have hlt : ∀ i ∈ contRowsInner4 isB2, i < 2 ^ 12 := fun i hi ↦ (contRowsInner4_bounds isB2 i hi).2
  refine ⟨?_⟩
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ ksDeltaF 12 12 (contRowsInner4 isB2) (ks q) (Y q) (fun _ _ ↦ 0) (msgInner4 (M q) (X q)))
      R (n := 17) (m := 16) (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦ by
      have hsp := spongeLink_of_zeroF 12 12 (contRowsInner4 isB2) (ks q) (Y q) (fun _ _ ↦ 0)
        (msgInner4 (M q) (X q)) hz
      rw [ksMsg_self 12] at hsp
      exact ⟨hsp, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun kchal ↦ ?_
  by_cases hkc : kchal.length = 17
  · have hrho : (kchal.take 12).length = 12 := by simp [hkc]
    refine ((sumcheckGSpec (T := 0) hst hcard R
        (FksF_plain 12 12 (contRowsInner4 isB2) (kchal.drop 12) ks Y (fun _ _ _ ↦ 0)
          (fun q ↦ msgInner4 (M q) (X q)) (kchal.take 12))
        (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 12 [] 0
        (by simp)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0eq, hR⟩ ↦
        ⟨ks_zero_of_claimF 12 12 (contRowsInner4 isB2) (ks q) (Y q) (fun _ _ ↦ 0)
          (msgInner4 (M q) (X q)) h0 hlt hkc h0eq, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun sh ↦ ?_
    by_cases hsh : sh.1.length = 12
    · refine ((e2ReadsSpec (T := 0) hst _ zero_le 5).mono (fun _ hd ↦ hd.2)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun vals ↦ ?_
      refine (Spec.require
        (Pre := fun hist ↦ vals.length = 5 + 1 ∧ Doomed C (fun q ↦
          sh.2 = FksF 12 12 (contRowsInner4 isB2) (ks q) (Y q) (fun _ _ ↦ 0)
            (msgInner4 (M q) (X q)) (kchal.drop 12) (kchal.take 12) ([] ++ sh.1) ∧ R q) hist)
        (Post := fun _ hist ↦ vals.length = 6 ∧ Doomed C (fun q ↦
          KsClaimsInner4 (ks q) (Y q) (M q) (X q) (kchal.drop 12) sh.1 vals ∧ R q) hist)
        fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hcs, hR⟩ ↦ ⟨by
          rw [List.nil_append, FksInner4_end isB2 (ks q) (Y q) (M q) (X q) (kchal.drop 12)
            (kchal.take 12) sh.1 hrho hsh, ← hcs.1, ← hcs.2.1, ← hcs.2.2.1, ← hcs.2.2.2.1,
            ← hcs.2.2.2.2.1, ← hcs.2.2.2.2.2]
          exact hc, hR⟩⟩).bind' fun _ ↦ ?_
      exact (Spec.ret (⟨kchal, sh.1, sh.2, vals⟩ : Link2Out)).mono
        (fun _ hd ↦ ⟨hkc, hsh, hd.1, hd.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ hd ↦ hsh hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hd ↦ hkc hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- `ksLinkProg2` follows `rep 17 [.G 1] ++ (rep 12 (rnd 2 2) ++ [.E 6])`. -/
theorem fq_ksLinkProg2 (L : List V.Lev) (isB2 : Bool) :
    Lvm6.QK.FollowsQ (fun _ ↦ True) (ksLinkProg2 isB2)
      (opsOf L (rep 17 [.G 1] ++ (rep 12 (rnd 2 2) ++ [.E 6]))) := by
  simp only [opsOf_append]
  unfold ksLinkProg2
  exact Lvm6.QK.FollowsQ.bind (fq_e2Samples L _ 1 17) fun _ _ ↦
    Lvm6.QK.FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 12 _) fun _ _ ↦
    (fq_e2Reads L 6).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- `ksLinkProg2` commits nothing (`Stmt.noCommit`). -/
theorem ksLinkProg2_noCommit (isB2 : Bool) : Stmt.noCommit (ksLinkProg2 isB2) := by
  refine nc_of_follows (Lvm6.QK.FollowsQ.follows (fq_ksLinkProg2 [] isB2)) (ops_nocap [] _ ?_)
  exact allS_append (allS_rep (by simp [AllS, simpleB]) _)
    (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB]))

/-! ## 5. Combined `Pure4` Sponge Phase (`SGoodInner4`, `spongePhaseInner4_spec`, `spongePhaseInner4_doomSpec`) -/

/-- The 2-half `Pure4` sponge link relation on a `M = 21` stack `q`. -/
def LinkRelInner4 (isB2 : Bool) (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 12 (contRowsInner4 isB2) (spOf4 q) (fun i l ↦ yOf4 q l i)
    (msgInner4 (mOf4 q) (xOf4 q))

/-- **Complete `Pure4` sponge soundness relation (`SGoodInner4`)**:
`S = 3, D = 8` multi-segment Keccak validity (`RegionValidD8 12`), explicit 25-lane `Y` output relation
(`OutRel 12 25`), and 2-half `κs = 12` `isB2`-switched sponge link (`LinkRelInner4 isB2`). -/
def SGoodInner4 (isB2 : Bool) (q : Stack) : Prop :=
  RegionValidD8 12 (spOf4 q) ∧ Lvm.KG.OutRel 12 25 (spOf4 q) (yOf4 q) ∧ LinkRelInner4 isB2 q

/-- Combined `Pure4` sponge phase verifier program: `spCaller6D8 12` followed by `ksLinkProg2 isB2`. -/
def spongePhaseInner4 (isB2 : Bool) : VerifierProgram (SpOut × Link2Out) :=
  spCaller6D8 12 >>= fun sp ↦ ksLinkProg2 isB2 >>= fun lk ↦ pure (sp, lk)

/-- Combined claims left by `spongePhaseInner4` on the `M = 21` stack `q`. -/
def SpPhaseClaimsInner4 (out : SpOut × Link2Out) (q : Stack) : Prop :=
  SpongeShapeD8 12 out.1 ∧
  out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6 ∧
  SpongeClaimsD8 12 25 (spOf4 q) (yOf4 q) out.1 ∧
  KsClaimsInner4 (spOf4 q) (fun i l ↦ yOf4 q l i) (mOf4 q) (xOf4 q)
    (out.2.kchal.drop 12) out.2.shift out.2.vals

/-- **Combined doom-calculus soundness of `spongePhaseInner4`** (Season-1 `Spec` form):
from doom of `SGoodInner4 isB2` to doom of `SpPhaseClaimsInner4`! -/
theorem spongePhaseInner4_spec {β : Type} {C : List Ev → Set β} [Finite β]
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (isB2 : Bool)
    (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (spongePhaseInner4 isB2)
      (Doomed C (fun q ↦ SGoodInner4 isB2 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ SpPhaseClaimsInner4 out (stk q) ∧ R q) hist)
      εS 0 0) := by
  classical
  obtain ⟨Ssp⟩ := spongeSpecD8 12 25 (by norm_num) (by norm_num) C hst hcard
    (fun q ↦ spOf4 (stk q)) (fun q ↦ yOf4 (stk q))
    (fun q ↦ LinkRelInner4 isB2 (stk q) ∧ R q) 0 zero_le
  refine ⟨?_⟩
  refine (Ssp.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun sp ↦ ?_
  by_cases hsh : SpongeShapeD8 12 sp
  · let Slk := (ksLinkSpec2 hst hcard isB2
      (fun q ↦ spOf4 (stk q)) (fun q i l ↦ yOf4 (stk q) l i)
      (fun q ↦ mOf4 (stk q)) (fun q ↦ xOf4 (stk q))
      (fun q ↦ SpongeClaimsD8 12 25 (spOf4 (stk q)) (yOf4 (stk q)) sp ∧ R q)).some
    refine (Slk.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hlk, hsp, hR⟩ ↦ ⟨hsp, hlk, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lk ↦ ?_
    exact (Spec.ret (sp, lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨⟨_, _, _, _, hsp, hlk⟩, hR⟩ ↦ ⟨hlk, hsp, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hd ↦ hsh hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **S-level `DoomSpec` of `spongePhaseInner4`** (for direct composition into B3-4b's `Lvm6Inner4Node`!). -/
theorem spongePhaseInner4_doomSpec (isB2 : Bool) :
    DoomSpec (spongePhaseInner4 isB2) (SGoodInner4 isB2)
      (fun out q ↦ SpongeClaimsD8 12 25 (spOf4 q) (yOf4 q) out.1 ∧
        KsClaimsInner4 (spOf4 q) (fun i l ↦ yOf4 q l i) (mOf4 q) (xOf4 q)
          (out.2.kchal.drop 12) out.2.shift out.2.vals) := by
  refine doomSpec_of fun C hst hcard stk R ↦ ?_
  obtain ⟨Ssp⟩ := spongeSpecD8 12 25 (by norm_num) (by norm_num) C hst hcard
    (fun q ↦ spOf4 (stk q)) (fun q ↦ yOf4 (stk q))
    (fun q ↦ LinkRelInner4 isB2 (stk q) ∧ R q) 0 zero_le
  refine ⟨?_⟩
  refine (Ssp.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun sp ↦ ?_
  let Slk := (ksLinkSpec2 hst hcard isB2
    (fun q ↦ spOf4 (stk q)) (fun q i l ↦ yOf4 (stk q) l i)
    (fun q ↦ mOf4 (stk q)) (fun q ↦ xOf4 (stk q))
    (fun q ↦ SpongeClaimsD8 12 25 (spOf4 (stk q)) (yOf4 (stk q)) sp ∧ R q)).some
  refine (Slk.mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hlk, hsp, hR⟩ ↦ ⟨hsp, hlk, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lk ↦ ?_
  exact (Spec.ret (sp, lk)).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨⟨hsp, hlk⟩, hR⟩ ↦ ⟨hlk, hsp, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- `spongePhaseInner4` commits nothing (`Stmt.noCommit`). -/
theorem spongePhaseInner4_noCommit (isB2 : Bool) : Stmt.noCommit (spongePhaseInner4 isB2) := by
  have hfol : Follows (spongePhaseInner4 isB2)
      (opsOf [] (spItemsD8 12 ++ (rep 17 [.G 1] ++ (rep 12 (rnd 2 2) ++ [.E 6])))) := by
    refine Lvm6.QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
    rw [opsOf_append]
    unfold spongePhaseInner4
    exact Lvm6.QK.FollowsQ.bind (fq_spCaller6D8 [] 12) fun _ _ ↦
      (fq_ksLinkProg2 [] isB2).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial
  refine nc_of_follows hfol (ops_nocap [] _ ?_)
  exact allS_append (allS_spItemsD8 12)
    (allS_append (allS_rep (by simp [AllS, simpleB]) _)
      (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB])))

/-! ## 6. Trace-Digest & Static-449 WOTS Row Extraction from `SGoodInner4` (via `Lvm.KG`) -/

/-- `KeccakState` view of explicit `Y` row `i` (`25` lanes `K.lane (yOf4 q l i)`, `l < 25`). -/
def yState4 (q : Stack) (i : ℕ) : RecursionFast.Keccak.State :=
  Lvm.KG.yState (fun r l ↦ yOf4 q l r) i

/-- Little-endian byte `b < 136` of 17-lane message row `msg l` (`l = b / 8`, byte `b % 8`). -/
def rowByte4 (msg : ℕ → K) (b : ℕ) : UInt8 :=
  (K.lane (msg (b / 8)) >>> (8 * (b % 8)).toUInt64).toUInt8

/-- **Bridge from `SGoodInner4` to `Lvm.KG.SpongeRel`** (reuses `row_perm` & `sponge_segment` verbatim!). -/
theorem SGoodInner4_spongeRel {isB2 : Bool} {q : Stack} (hS : SGoodInner4 isB2 q) :
    Lvm.KG.SpongeRel 12 (spOf4 q) (fun i l ↦ yOf4 q l i)
      (msgInner4 (mOf4 q) (xOf4 q)) (fun i ↦ decide (i ∈ contRowsInner4 isB2)) where
  out := fun i hi l hl ↦ hS.2.1 l hl i hi
  link := fun i hi l hl ↦ by
    simpa [decide_eq_true_eq] using hS.2.2 i hi l hl
  cont0 := by
    rw [decide_eq_false_iff_not]
    intro hm
    have := contRowsInner4_bounds isB2 0 hm
    omega

/-- **Child 0 & Child 1 trace-digest extraction from `SGoodInner4`**:
whenever half `t ∈ {0, 1}` carries a padded byte stream of length `L` (`nBlk L = B0Of isB2` for `t = 0`,
`nBlk L = 1590` for `t = 1`) with `PadOk`, the digest of row `2048 * t + (nBlk L - 1)` in
explicit `Y` equals **`RecursionFast.keccakDigest`** of those `L` bytes! -/
theorem SGoodInner4_half_digest {isB2 : Bool} {q : Stack} (hS : SGoodInner4 isB2 q)
    (t : ℕ) (ht : t < 2) (L : ℕ)
    (hB : Lvm.KSponge.nBlk L = if t = 0 then B0Of isB2 else 1590)
    (hpad : Lvm.KSponge.PadOk (fun i ↦ rowByte4 (mOf4 q t i)) L) :
    Lvm.KSponge.stDigest (yState4 q (2048 * t + (Lvm.KSponge.nBlk L - 1))) =
      RecursionFast.keccakDigest (Lvm.KSponge.streamOf (fun i ↦ rowByte4 (mOf4 q t i)) L) := by
  have hBle : Lvm.KSponge.nBlk L ≤ 1590 := by
    rw [hB]; split_ifs
    · cases isB2 <;> decide
    · exact le_rfl
  have hrel := SGoodInner4_spongeRel hS
  have hfirst : decide (2048 * t ∈ contRowsInner4 isB2) = false := by
    rw [decide_eq_false_iff_not]
    intro hm
    simp only [contRowsInner4, List.mem_append, List.mem_map, List.mem_range] at hm
    rcases hm with ((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩
    · cases isB2 <;> simp [B0Of] at ha <;> omega
    · omega
    · omega
    · omega
  have hin : ∀ i, 0 < i → i < Lvm.KSponge.nBlk L → decide (2048 * t + i ∈ contRowsInner4 isB2) = true := by
    intro i h0 hi
    rw [decide_eq_true_iff]
    simp only [contRowsInner4, List.mem_append, List.mem_map, List.mem_range]
    rcases eq_or_ne t 0 with rfl | ht1
    · rw [ite_eq_left rfl] at hB
      left; left; left
      exact ⟨i - 1, by omega, by omega⟩
    · have ht' : t = 1 := by omega
      subst ht'
      rw [ite_eq_right (by decide)] at hB
      left; right
      exact ⟨i - 1, by omega, by omega⟩
  have hbytes : ∀ i < Lvm.KSponge.nBlk L,
      Lvm.KG.msgBytes (msgInner4 (mOf4 q) (xOf4 q)) (2048 * t + i) = rowByte4 (mOf4 q t i) := by
    intro i hi
    funext b
    have hi1590 : i < 1590 := lt_of_lt_of_le hi hBle
    simp only [Lvm.KG.msgBytes, rowByte4, msgInner4,
      show (2048 * t + i) % 2048 = i by omega, show (2048 * t + i) / 2048 = t by omega, hi1590, ite_true]
  have hpad' : Lvm.KSponge.PadOk (fun i ↦ Lvm.KG.msgBytes (msgInner4 (mOf4 q) (xOf4 q)) (2048 * t + i)) L := by
    intro p hp1 hp2
    have hpi : p / RecursionFast.Keccak.rate < Lvm.KSponge.nBlk L := by
      have hr : RecursionFast.Keccak.rate = 136 := rfl
      rw [hr] at hp2 ⊢
      omega
    dsimp only
    rw [hbytes _ hpi]
    exact hpad p hp1 hp2
  have hseg := Lvm.KG.sponge_segment 12 (spOf4 q) (fun i l ↦ yOf4 q l i)
    (msgInner4 (mOf4 q) (xOf4 q)) (fun i ↦ decide (i ∈ contRowsInner4 isB2))
    hrel (2048 * t) L (by omega) hfirst hin hpad'
  have hstEq : Lvm.KSponge.streamOf (fun i ↦ Lvm.KG.msgBytes (msgInner4 (mOf4 q) (xOf4 q)) (2048 * t + i)) L =
      Lvm.KSponge.streamOf (fun i ↦ rowByte4 (mOf4 q t i)) L := by
    unfold Lvm.KSponge.streamOf
    congr 1
    funext p
    have hpi : p.1 / RecursionFast.Keccak.rate < Lvm.KSponge.nBlk L := by
      have hp := p.isLt
      unfold Lvm.KSponge.nBlk
      have hr : RecursionFast.Keccak.rate = 136 := rfl
      rw [hr] at *; omega
    dsimp only
    rw [hbytes _ hpi]
  rw [hstEq] at hseg
  exact hseg

/-- **Both children's Static-449 WOTS / statement row extraction from `SGoodInner4`**:
for half `t ∈ {0, 1}` and WOTS row `r ∈ [0, 449)` (`row = 2048 * t + 1596 + r`, `j = 60 + r + 512 * t`),
`yState4 q row` is the exact `keccakF` of `xOf4 q j` XORed with `yState4 q (row - 1)` iff `r ∈ [400, 431)`
(the 32-block WOTS public-key leaf) and `zeroSt` otherwise! -/
theorem SGoodInner4_wots_row {isB2 : Bool} {q : Stack} (hS : SGoodInner4 isB2 q)
    (t : ℕ) (ht : t < 2) (r : ℕ) (hr : r < 449) :
    let row := 2048 * t + 1596 + r
    Lvm.KSponge.BlockPerm
      (Lvm.KSponge.xorMsg
        (if 400 ≤ r ∧ r < 431 then yState4 q (row - 1) else Lvm.KSponge.zeroSt)
        (rowByte4 (xOf4 q (60 + r + 512 * t))))
      (yState4 q row) := by
  dsimp only
  have hrel := SGoodInner4_spongeRel hS
  have hrowLt : 2048 * t + 1596 + r < 2 ^ 12 := by omega
  have hperm := Lvm.KG.row_perm 12 (spOf4 q) (fun i l ↦ yOf4 q l i)
    (msgInner4 (mOf4 q) (xOf4 q)) (fun i ↦ decide (i ∈ contRowsInner4 isB2)) hrel hrowLt
  have hmsg : Lvm.KG.msgBytes (msgInner4 (mOf4 q) (xOf4 q)) (2048 * t + 1596 + r) =
      rowByte4 (xOf4 q (60 + r + 512 * t)) := by
    funext b
    simp only [Lvm.KG.msgBytes, rowByte4, msgInner4,
      show (2048 * t + 1596 + r) % 2048 = 1596 + r by omega,
      show (2048 * t + 1596 + r) / 2048 = t by omega,
      show ¬ (1596 + r < 1590) by omega, show ¬ (1596 + r < 1596) by omega, ite_false,
      show 1596 + r - 1536 = 60 + r by omega]
  have hiff : (2048 * t + 1596 + r ∈ contRowsInner4 isB2) ↔ (400 ≤ r ∧ r < 431) := by
    simp only [contRowsInner4, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩)
      · cases isB2 <;> simp [B0Of] at ha <;> omega
      · omega
      · omega
      · omega
    · rintro ⟨h1, h2⟩
      rcases eq_or_ne t 0 with rfl | ht1
      · left; left; right
        exact ⟨r - 400, by omega, by omega⟩
      · have ht' : t = 1 := by omega
        subst ht'
        right
        exact ⟨r - 400, by omega, by omega⟩
  rw [hmsg] at hperm
  unfold Lvm.KG.prevState at hperm
  by_cases hkr : 400 ≤ r ∧ r < 431
  · have hm : decide (2048 * t + 1596 + r ∈ contRowsInner4 isB2) = true := decide_eq_true (hiff.mpr hkr)
    rw [ite_eq_left hm] at hperm
    rw [ite_eq_left hkr]
    exact hperm
  · have hm : decide (2048 * t + 1596 + r ∈ contRowsInner4 isB2) = false :=
      decide_eq_false fun h ↦ hkr (hiff.mp h)
    dsimp only at hperm
    rw [ite_eq_right (by rw [hm]; decide)] at hperm
    rw [ite_eq_right hkr]
    exact hperm

end Lvm6.Inner4Ary.SpD8
