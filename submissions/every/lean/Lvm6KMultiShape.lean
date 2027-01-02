-- M-s2 (S4 package WP2, `directions/M-x2/DESIGN.md`): the multi-segment layer algebra at `D = 6, S = 4 = 2^2`
-- (segBits 2, slot space kept at `2^8`). Next to `Lvm6KMultiShape` (`D = 3, S = 8`), which stays as it is until the
-- tree switches over. Three parts:
-- * generic in the segment bits `sb` (`2 ^ (h + sb)` instance-segment pairs): `claimSumG`, `ClaimTrueG`,
--   `ClaimShapeG`, `sum_segmentG` and the layer algebra `ShatG … batch_eqG`; the old `…B` forms are these at
--   `sb = 3` (`claimSumB_eq_G` and the other `…_eq_G` theorems, by `rfl`);
-- * generic in the segment count `S` with `25 * S ≤ 2^8` (the slot space, design assumption 8): `sum_slotsS`,
--   `sum_midSlotsS`;
-- * `D = 6, S = 4`: `RegionValidB`, `layerRCB`, `statesOfB`, `iotaSB`, `firstClaimB`, …
import Lvm6KMultiShapeD3

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## The slot space (design assumption 8): `S` segments of 25 slots inside `2^8` -/

section Slots

variable {M : Type*} [AddCommMonoid M]

/-- **Assumption 8, sum form.** A function supported on the first `25 * S` slots of the `2^8` slot space sums to
its sum over the `S` segments of 25 lanes (`S = 8` today: slots `0..199`; `S = 4`: slots `0..99`). -/
theorem sum_slotsS (S : ℕ) (hS : 25 * S ≤ 2 ^ 8) (f : ℕ → M) :
    ∑ o ∈ range (2 ^ 8), (if o < 25 * S then f o else 0) =
      ∑ m ∈ range S, ∑ l ∈ range 25, f (25 * m + l) := by
  have h256 : (2 : ℕ) ^ 8 = 256 := rfl
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ 8 = S * 25 + k := ⟨2 ^ 8 - S * 25, by omega⟩
  rw [hk, Finset.sum_range_add, sum_range_mulK S 25]
  have h0 : ∑ x ∈ range k, (if S * 25 + x < 25 * S then f (S * 25 + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [if_neg (by omega)]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hl' := Finset.mem_range.1 hl
  rw [if_pos (by omega)]

/-- **Assumption 8, middle-state form.** A function supported on slots `25 ≤ o < 25 * S` (the committed middle
states `1 .. S - 1`) sums to its sum over the segments `m + 1`, `m < S - 1`. -/
theorem sum_midSlotsS (S : ℕ) (hS : 25 * S ≤ 2 ^ 8) (f : ℕ → M) :
    ∑ o ∈ range (2 ^ 8), (if 25 ≤ o ∧ o < 25 * S then f o else 0) =
      ∑ m ∈ range (S - 1), ∑ l ∈ range 25, f (25 * (m + 1) + l) := by
  have e : ∀ o, (if 25 ≤ o ∧ o < 25 * S then f o else 0) =
      if o < 25 * S then (if 25 ≤ o then f o else 0) else 0 := fun o ↦ by
    by_cases h1 : 25 ≤ o <;> by_cases h2 : o < 25 * S <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun o _ ↦ e o, sum_slotsS S hS]
  beta_reduce
  rcases S with _ | S
  · simp
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  have h0 : ∑ l ∈ range 25, (if 25 ≤ 25 * 0 + l then f (25 * 0 + l) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by rw [if_neg (by have := Finset.mem_range.1 hl; omega)]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [if_pos (by omega)]

end Slots

/-! ## Unpacked claims over `2 ^ (h + sb)` instance-segment pairs (generic in the segment bits) -/

section FieldAlgG

variable {F : Type} [Field F] [CharP F 2]

/-- An unpacked claim's sum over `2 ^ (h + sb)` instance-segment pairs. -/
def claimSumG (st : States) (h sb : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ (h + sb)), eqAtF point z *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (st (z / 2 ^ h) (z % 2 ^ h) j)

/-- A true unpacked multi-segment claim on `st` (`2^sb` segments). -/
def ClaimTrueG (st : States) (h sb : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumG st h sb c.point c.weights

/-- Shape of an unpacked multi-segment claim (`point.length = h + sb`). -/
def ClaimShapeG (h sb : ℕ) (c : KClaim F) : Prop :=
  c.point.length = h + sb ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumG_congr {st st' : States} (h sb : ℕ)
    (hs : ∀ m x j, m < 2 ^ sb → j < 1600 → st m x j = st' m x j) (point w : List F) :
    claimSumG st h sb point w = claimSumG st' h sb point w := by
  unfold claimSumG
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ h < 2 ^ sb := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc z < 2 ^ (h + sb) := Finset.mem_range.1 hz
      _ = 2 ^ sb * 2 ^ h := by rw [pow_add, mul_comm]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [hs _ _ _ hm (Finset.mem_range.1 hj)]

/-- A sum over the `(instance, segment)` indices (`2 ^ (h + sb)`) of a function of the segment `m < 2^sb`. -/
theorem sum_segmentG {h sb : ℕ} {point : List F} (hpt : point.length = h + sb) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (h + sb)), eqAtF point z * f (z / 2 ^ h) =
      ∑ m ∈ range (2 ^ sb), eqAtF (point.drop h) m * f m := by
  have hsplit : point = point.take h ++ point.drop h := (List.take_append_drop h point).symm
  have htl : (point.take h).length = h := by simp [hpt]
  rw [show 2 ^ (h + sb) = 2 ^ sb * 2 ^ h by rw [pow_add]; ring, sum_range_mulK (2 ^ sb) (2 ^ h)]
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

section LayerVarsG

variable (T : States) (h sb : ℕ) (w : List F)

noncomputable def ShatG (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (h + sb)), eqAtF c z * Shat0B T h z j

noncomputable def gtG (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (ShatG T h sb j c +
    (1 + ShatG T h sb (kAlong j 1) c) * ShatG T h sb (kAlong j 2) c)

noncomputable def FPG (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (h + sb - acc.length)), eqAtF (r.drop acc.length) z *
    gtG T h sb w (acc ++ bitsF z (h + sb - acc.length))

theorem ShatG_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (h + sb)) :
    (ShatG T h sb j (bitsF z (h + sb)) : F) = Shat0B T h z j :=
  sum_eqAtF_bitsF hz _

theorem FPG_nil (r : List F) :
    FPG T h sb w r [] = ∑ z ∈ range (2 ^ (h + sb)), eqAtF r z *
      ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) := by
  rw [FPG]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtG]
  have hz' := Finset.mem_range.1 hz
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [ShatG_bitsF T h sb _ hz', Shat0B, bitF_chiB]

omit [CharP F 2] in
theorem FPG_full (r acc : List F) (hr : r.length = h + sb) (ha : acc.length = h + sb) :
    FPG T h sb w r acc = gtG T h sb w acc := by
  rw [FPG, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatG (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatG T h sb j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtG (pre post : List F) : PolyLEF 2 fun x ↦ gtG T h sb w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_ShatG T h sb pre post j).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatG T h sb pre post _))
    (polyLEF_ShatG T h sb pre post _)

omit [CharP F 2] in
theorem FPG_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = h + sb) :
    EqFamilyF (fun q acc ↦ FPG (Tq q) h sb w r acc) r 2 := by
  intro q acc hacc
  have hm : h + sb - acc.length = (h + sb - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPG (Tq q) h sb w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (h + sb - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtG (Tq q) h sb w (acc ++ x :: bitsF z (h + sb - (acc.length + 1))) := by
      intro x
      simp only [FPG, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (h + sb - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtG (Tq q) h sb w (acc ++ x :: bitsF z (h + sb - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtG (Tq q) h sb w acc _) _
  · simp only [FPG, List.length_append, List.length_singleton]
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

noncomputable def TkG (c : List F) (k : ℕ) (p : List F) : F :=
  ∑ j ∈ range 1600, eqAtF p j * ShatG T h sb (kAlong j k) c

noncomputable def phiG (c p : List F) : F :=
  WtF w p * (TkG T h sb c 0 p + (1 + TkG T h sb c 1 p) * TkG T h sb c 2 p)

noncomputable def FXG (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiG T h sb w c (acc ++ bitsF u (11 - acc.length))

theorem FXG_nil (c : List F) (scale : F) : FXG T h sb w c scale [] = scale * gtG T h sb w c := by
  unfold FXG
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiG T h sb w c (bitsF (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phiG, WtF, sum1600_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtG]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phiG, WtF, TkG, TkG, TkG, sum1600_bitsF (by omega), sum1600_bitsF (by omega),
    sum1600_bitsF (by omega), sum1600_bitsF (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

omit [CharP F 2] in
theorem FXG_full (c : List F) (scale : F) (acc : List F) (ha : acc.length = 11) :
    FXG T h sb w c scale acc = scale * phiG T h sb w c acc := by
  rw [FXG, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiG (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiG T h sb w c (pre ++ x :: post) := by
  unfold phiG WtF TkG
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXG_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXG (Tq q) h sb w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXG (Tq q) h sb w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phiG (Tq q) h sb w c (acc ++ x :: bitsF u (11 - (acc.length + 1))) := by
      intro x
      simp only [FXG, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phiG (Tq q) h sb w c (acc ++ x :: bitsF u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiG (Tq q) h sb w c acc _) scale
  · simp only [FXG, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem TkG_shift (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkG T h sb c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatG T h sb j c := by
  unfold TkG
  calc ∑ j ∈ range 1600, eqAtF p j * ShatG T h sb (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') *
          ShatG T h sb (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatG T h sb j c)

theorem batch_eqG (c p : List F) (hp : p.length = 11) (beta : F) :
    TkG T h sb c 0 p + beta * (TkG T h sb c 1 p + beta * TkG T h sb c 2 p) =
      claimSumG T h sb c (linearTransposeF (batchWF p beta)) := by
  have h0 : TkG T h sb c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatG T h sb j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkG T h sb c 0 p + beta * (TkG T h sb c 1 p + beta * TkG T h sb c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatG T h sb j c := by
    rw [h0, TkG_shift T h sb c p (show 1 + 4 = 5 from rfl),
      TkG_shift T h sb c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatG T h sb j c =
      ∑ z ∈ range (2 ^ (h + sb)), eqAtF c z *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) := by
    simp only [ShatG, Shat0B, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumG]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (transpose_bitsF _ _)

end LayerVarsG

/-! ## `D = 6, S = 4`: the iota term and the round over the 4 segments (field part) -/

/-- Round constant for segment `m < 4` at layer `step < 6`: round `6 * (m + 1) - step - 1`. -/
def layerRCB (step m : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (6 * (m + 1) - step - 1) 0

/-- The states after layer `step`'s round across the 4 segments. -/
def afterRoundB (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCB step m) (T m x) j

omit [CharP F 2] in
/-- The verifier's `iota` term for `D = 6, S = 4` (generalized in the round-constant sum `rc`). -/
def iotaGB (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  sumF ((List.range 4).map fun segment ↦
    segments.getD segment 0 * rc (Lvm.keccakRC.getD (6 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F` (`D = 6, S = 4`). -/
def iotaSB (h step : ℕ) (claim : KClaim F) : F :=
  iotaGB h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSB (h step : ℕ) (claim : KClaim F) (hpt : claim.point.length = h + 2) :
    iotaSB h step claim =
      ∑ m ∈ range 4, eqAtF (claim.point.drop h) m * iotaWF (layerRCB step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop h).length = 2 := by simp [hpt]
  unfold iotaSB iotaGB
  dsimp only
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCB, keccakRC_eqV]

/-- The claim's sum after the round: `FPG` at `[]` plus `iota` over the 4 segments. -/
theorem claimSumB_round (T : States) (step h : ℕ) (point w : List F)
    (hpt : point.length = h + 2) :
    claimSumG (afterRoundB T step) h 2 point w =
      FPG T h 2 w point [] +
        ∑ m ∈ range 4, eqAtF (point.drop h) m * iotaWF (layerRCB step m) w := by
  have hb : ∀ z j, (bitF (afterRoundB T step (z / 2 ^ h) (z % 2 ^ h) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) +
        bitF (iotaB (layerRCB step (z / 2 ^ h)) j) := by
    intro z j
    rw [afterRoundB, roundB, bitF_xor]
  rw [claimSumG, FPG_nil, show (4 : ℕ) = 2 ^ 2 from rfl,
    ← sum_segmentG hpt (fun m ↦ iotaWF (layerRCB step m) w), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hb, mul_add]

end FieldAlgG

/-! ## The old shape is the generic forms at `sb = 3` -/

section OldG

variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem claimSumB_eq_G (st : States) (h : ℕ) (point w : List F) :
    claimSumB st h point w = claimSumG st h 3 point w := rfl

omit [CharP F 2] in
theorem ClaimTrueB_eq_G (st : States) (h : ℕ) (c : KClaim F) : ClaimTrueB st h c = ClaimTrueG st h 3 c := rfl

omit [CharP F 2] in
theorem ClaimShapeB_eq_G (h : ℕ) (c : KClaim F) : ClaimShapeB h c = ClaimShapeG h 3 c := rfl

omit [CharP F 2] in
theorem FPB_eq_G (T : States) (h : ℕ) (w r acc : List F) : FPB T h w r acc = FPG T h 3 w r acc := rfl

omit [CharP F 2] in
theorem TkB_eq_G (T : States) (h : ℕ) (c : List F) (k : ℕ) (p : List F) :
    TkB T h c k p = TkG T h 3 c k p := rfl

omit [CharP F 2] in
theorem FXB_eq_G (T : States) (h : ℕ) (w c : List F) (scale : F) (acc : List F) :
    FXB T h w c scale acc = FXG T h 3 w c scale acc := rfl

end OldG

/-! ## `D = 6, S = 4`: sponge validity, states and the round step -/

/-- **Multi-segment sponge validity (`D = 6, S = 4`)**: each committed segment `m + 1` (`m < 3`) is six rounds
from segment `m` at every instance `x < 2^h`. -/
def RegionValidB (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ m < 3, ∀ x < 2 ^ h, inState h col (m + 1) x = roundsFrom (6 * m) 6 (inState h col m x)

/-- By induction on `m < 4`, `RegionValidB` implies segment `m` is `6 * m` rounds from segment 0. -/
theorem RegionValidB_rounds {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) :
    ∀ m < 4, ∀ x < 2 ^ h, inState h col m x = roundsFrom 0 (6 * m) (inState h col 0 x)
  | 0, _, x, _ => rfl
  | m + 1, hm, x, hx => by
    have h1 := roundsFrom_add 0 (6 * m) 6 (by omega) (inState h col 0 x)
    simp only [Nat.zero_add] at h1
    rw [hv m (by omega) x hx, RegionValidB_rounds hv m (by omega) x hx, h1,
      show 6 * (m + 1) = 6 * m + 6 by omega]

/-- Six rounds from segment 3 give the full 24-round `keccakF1600` of segment 0. -/
theorem RegionValidB_out {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 2 ^ h) :
    roundsFrom 18 6 (inState h col 3 x) = keccakF1600 (inState h col 0 x) := by
  rw [RegionValidB_rounds hv 3 (by norm_num) x hx, show (18 : ℕ) = 0 + 18 by rfl,
    roundsFrom_add 0 18 6 (by norm_num), keccakF_eq_roundsFrom24]

/-- The state `e` rounds into segment `m` (`6 * m` base round). -/
def segStateB (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (6 * m) e (I m x)

/-- The states at depth `d ≤ 6` (`6 - d` rounds into each segment), as bits. -/
def statesOfB (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateB I m (6 - d) x) j

theorem statesOfB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 6) (m x j : ℕ) (hm : m < 4)
    (hj : j < 1600) : statesOfB I d m x j = afterRoundB (statesOfB I (d + 1)) d m x j := by
  have e1 : 6 - d = (6 - (d + 1)) + 1 := by omega
  have hlt : 6 * m + (6 - (d + 1)) < 24 := by omega
  have e2 : 6 * (m + 1) - d - 1 = 6 * m + (6 - (d + 1)) := by omega
  rw [statesOfB, segStateB, e1, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundB, layerRCB, e2]
  rfl

theorem claimTrueB_round {F : Type} [Field F] (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 6) (h : ℕ)
    (c : KClaim F) :
    ClaimTrueG (statesOfB I d) h 2 c ↔ ClaimTrueG (afterRoundB (statesOfB I (d + 1)) d) h 2 c := by
  unfold ClaimTrueG
  rw [claimSumG_congr h 2 (fun m x j hm hj ↦ statesOfB_round I hd m x j hm hj)]

/-! ## `D = 6, S = 4`: checks at `E2` and the first claim -/

theorem claimTrueB_of_iota (T : States) (step h : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = h + 2)
    (hv : claim.value + iotaSB h step claim = FPG T h 2 claim.weights claim.point []) :
    ClaimTrueG (afterRoundB T step) h 2 claim := by
  rw [ClaimTrueG, claimSumB_round T step h _ _ hpt, ← iota_eqSB h step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

theorem final_checkGN (T : States) (h sb : ℕ) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkG T h sb c 0 L ∧ t.getD 1 0 = TkG T h sb c 1 L ∧
      t.getD 2 0 = TkG T h sb c 2 L)
    (hc : dotF ((eqKernelF L).take Lvm.keccakBits) w *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiG T h sb w c L := by
  rw [one_mul, ← hc, dot_weightsF w L hL hw, ht.1, ht.2.1, ht.2.2, phiG]

/-- The unpacked first claim for `D = 6, S = 4`: committed middle states (`0..2`) plus segment 3's output. -/
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 3 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, firstWeightsF lanesPt⟩

theorem firstClaimB_shape {h : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 2) :
    ClaimShapeG h 2 (firstClaimB inst segment lanesPt output committed) := by
  simp only [ClaimShapeG, firstClaimB]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List F}
    (hi : inst.length = h) (hl : lanesPt.length = 5) (output : List F) (committed : F) :
    claimSumG (statesOfB I 0) h 2
        (firstClaimB inst segment lanesPt output committed).point
        (firstClaimB inst segment lanesPt output committed).weights =
      ∑ m ∈ range 4, eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I m 6 x) l) := by
  simp only [firstClaimB, claimSumG]
  rw [show 2 ^ (h + 2) = 4 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 4 (2 ^ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ x ∈ range (2 ^ h),
      eqAtF (inst ++ segment) (2 ^ h * m + x) *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateB I m 6 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    rw [eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (statesOfB I 0 m x j) =
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateB I m 6 x) l) := by
      exact sum_firstWeightsK hl (segStateB I m 6 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

end Lvm6.KB
