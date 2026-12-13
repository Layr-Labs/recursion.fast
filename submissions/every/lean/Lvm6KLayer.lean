-- New for lvm6 (Strike 2A): zero-RMFE (`D = 12, S = 2, packBits = 0`) Keccak GKR layer algebra
-- and doom-calculus spec (`layerSpec6`, `layersSpec6`), mirroring `Lvm6KMultiShape`/`Lvm6KMultiLayer`
-- with 2 segments (`2 ^ (κ + 1)` instance-segment pairs), 12 rounds per segment, and zero RMFE packing.
import Lvm6KProg
import LvmE2VKec

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape Lb chiB iotaB roundB sbit sbit_round laneWord
  roundsFrom roundsFrom_succ segStateS keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Unpacked 2-segment (`D = 12, S = 2`) states and round step -/

/-- Round constant for segment `m < 2` at layer `step < 12`: round `12 * (m + 1) - step - 1`. -/
def layerRCT (step m : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (12 * (m + 1) - step - 1) 0

/-- The states after layer `step`'s round across the 2 segments. -/
def afterRoundT (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCT step m) (T m x) j

/-- The states at depth `d ≤ 12` (`12 - d` rounds into each segment), as bits. -/
def statesOfT (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateS Shape.v1 I m (12 - d) x) j

theorem statesOfT_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 12) (m x j : ℕ) (hm : m < 2)
    (hj : j < 1600) : statesOfT I d m x j = afterRoundT (statesOfT I (d + 1)) d m x j := by
  have e1 : 12 - d = (12 - (d + 1)) + 1 := by omega
  have hlt : 12 * m + (12 - (d + 1)) < 24 := by omega
  have e2 : 12 * (m + 1) - d - 1 = 12 * m + (12 - (d + 1)) := by omega
  rw [statesOfT, segStateS, show Shape.v1.depth = 12 from rfl, e1, roundsFrom_succ hlt,
    sbit_round _ _ hj, afterRoundT, layerRCT, e2]
  rfl

/-! ## Unpacked claims and layer algebra over `F` (`2 ^ (κ + 1)` instance-segment pairs) -/

section FieldAlgT

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiT (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiB b j) : F) = bitF (b j) + (1 + bitF (b (kAlong j 1))) * bitF (b (kAlong j 2)) := by
  rw [chiB, bitF_xor, bitF_and, bitF_not]

/-- An unpacked claim's sum over `2 ^ (κ + 1)` instance-segment pairs (2 segments). -/
def claimSumT (st : States) (κ : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ (κ + 1)), eqAtF point z *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (st (z / 2 ^ κ) (z % 2 ^ κ) j)

/-- A true unpacked 2-segment claim on `st`. -/
def ClaimTrueT (st : States) (κ : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumT st κ c.point c.weights

omit [CharP F 2] in
theorem claimSumT_congr {st st' : States} (κ : ℕ)
    (hs : ∀ m x j, m < 2 → j < 1600 → st m x j = st' m x j) (point w : List F) :
    claimSumT st κ point w = claimSumT st' κ point w := by
  unfold claimSumT
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ κ < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_succ] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [hs _ _ _ hm (Finset.mem_range.1 hj)]

omit [CharP F 2] in
theorem claimTrueT_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 12) (κ : ℕ) (c : KClaim F) :
    ClaimTrueT (statesOfT I d) κ c ↔ ClaimTrueT (afterRoundT (statesOfT I (d + 1)) d) κ c := by
  unfold ClaimTrueT
  rw [claimSumT_congr κ (fun m x j hm hj ↦ statesOfT_round I hd m x j hm hj)]

/-- A sum over the `(instance, segment)` indices (`2 ^ (κ + 1)`) of a function of the segment `m < 2`. -/
theorem sum_segmentT {κ : ℕ} {point : List F} (hpt : point.length = κ + 1) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (κ + 1)), eqAtF point z * f (z / 2 ^ κ) =
      ∑ m ∈ range 2, eqAtF (point.drop κ) m * f m := by
  have hsplit : point = point.take κ ++ point.drop κ := (List.take_append_drop κ point).symm
  have htl : (point.take κ).length = κ := by simp [hpt]
  rw [show 2 ^ (κ + 1) = 2 * 2 ^ κ by rw [pow_succ]; ring, sum_range_mulK 2 (2 ^ κ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ y ∈ range (2 ^ κ), eqAtF point (2 ^ κ * m + y) * f ((2 ^ κ * m + y) / 2 ^ κ) =
      eqAtF (point.take κ) y * (eqAtF (point.drop κ) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ κ * m + y) / 2 ^ κ = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take κ), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ κ), eqAtF (point.take κ) y = 1 := by
    have := sum_eqAtF (point.take κ); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

omit [CharP F 2] in
theorem iota_eqST (κ step : ℕ) (claim : KClaim F) (hpt : claim.point.length = κ + 1) :
    iotaST κ step claim =
      ∑ m ∈ range 2, eqAtF (claim.point.drop κ) m * iotaWF (layerRCT step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop κ).length = 1 := by simp [hpt]
  unfold iotaST iotaGT
  dsimp only
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCT, keccakRC_eqV]

/-! ## Instance + segment rounds (`κ + 1` rounds) and position rounds (11 rounds) -/

section LayerVarsT

variable (T : States) (κ : ℕ) (w : List F)

def Shat0T (z j : ℕ) : F :=
  bitF (Lb (T (z / 2 ^ κ) (z % 2 ^ κ)) j)

noncomputable def ShatT (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (κ + 1)), eqAtF c z * Shat0T T κ z j

noncomputable def gtT (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (ShatT T κ j c +
    (1 + ShatT T κ (kAlong j 1) c) * ShatT T κ (kAlong j 2) c)

noncomputable def FPT (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (κ + 1 - acc.length)), eqAtF (r.drop acc.length) z *
    gtT T κ w (acc ++ bitsF z (κ + 1 - acc.length))

theorem ShatT_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (κ + 1)) :
    (ShatT T κ j (bitsF z (κ + 1)) : F) = Shat0T T κ z j :=
  sum_eqAtF_bitsF hz _

theorem FPT_nil (r : List F) :
    FPT T κ w r [] = ∑ z ∈ range (2 ^ (κ + 1)), eqAtF r z *
      ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ κ) (z % 2 ^ κ))) j) := by
  rw [FPT]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtT]
  have hz' := Finset.mem_range.1 hz
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [ShatT_bitsF T κ _ hz', Shat0T, bitF_chiT]

omit [CharP F 2] in
theorem FPT_full (r acc : List F) (hr : r.length = κ + 1) (ha : acc.length = κ + 1) :
    FPT T κ w r acc = gtT T κ w acc := by
  rw [FPT, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatT (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatT T κ j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtT (pre post : List F) : PolyLEF 2 fun x ↦ gtT T κ w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_ShatT T κ pre post j).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatT T κ pre post _))
    (polyLEF_ShatT T κ pre post _)

omit [CharP F 2] in
theorem FPT_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = κ + 1) :
    EqFamilyF (fun q acc ↦ FPT (Tq q) κ w r acc) r 2 := by
  intro q acc hacc
  have hm : κ + 1 - acc.length = (κ + 1 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPT (Tq q) κ w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (κ + 1 - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtT (Tq q) κ w (acc ++ x :: bitsF z (κ + 1 - (acc.length + 1))) := by
      intro x
      simp only [FPT, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (κ + 1 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtT (Tq q) κ w (acc ++ x :: bitsF z (κ + 1 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtT (Tq q) κ w acc _) _
  · simp only [FPT, List.length_append, List.length_singleton]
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

noncomputable def TkT (c : List F) (k : ℕ) (p : List F) : F :=
  ∑ j ∈ range 1600, eqAtF p j * ShatT T κ (kAlong j k) c

noncomputable def phiT (c p : List F) : F :=
  WtF w p * (TkT T κ c 0 p + (1 + TkT T κ c 1 p) * TkT T κ c 2 p)

noncomputable def FXT (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiT T κ w c (acc ++ bitsF u (11 - acc.length))

theorem FXT_nil (c : List F) (scale : F) : FXT T κ w c scale [] = scale * gtT T κ w c := by
  unfold FXT
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiT T κ w c (bitsF (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phiT, WtF, sum1600_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtT]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phiT, WtF, TkT, TkT, TkT, sum1600_bitsF (by omega), sum1600_bitsF (by omega),
    sum1600_bitsF (by omega), sum1600_bitsF (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

omit [CharP F 2] in
theorem FXT_full (c : List F) (scale : F) (acc : List F) (ha : acc.length = 11) :
    FXT T κ w c scale acc = scale * phiT T κ w c acc := by
  rw [FXT, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiT (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiT T κ w c (pre ++ x :: post) := by
  unfold phiT WtF TkT
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXT_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXT (Tq q) κ w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXT (Tq q) κ w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phiT (Tq q) κ w c (acc ++ x :: bitsF u (11 - (acc.length + 1))) := by
      intro x
      simp only [FXT, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phiT (Tq q) κ w c (acc ++ x :: bitsF u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiT (Tq q) κ w c acc _) scale
  · simp only [FXT, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem TkT_shift (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkT T κ c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatT T κ j c := by
  unfold TkT
  calc ∑ j ∈ range 1600, eqAtF p j * ShatT T κ (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') *
          ShatT T κ (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatT T κ j c)

theorem batch_eqT (c p : List F) (hp : p.length = 11) (beta : F) :
    TkT T κ c 0 p + beta * (TkT T κ c 1 p + beta * TkT T κ c 2 p) =
      claimSumT T κ c (linearTransposeF (batchWF p beta)) := by
  have h0 : TkT T κ c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatT T κ j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkT T κ c 0 p + beta * (TkT T κ c 1 p + beta * TkT T κ c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatT T κ j c := by
    rw [h0, TkT_shift T κ c p (show 1 + 4 = 5 from rfl),
      TkT_shift T κ c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatT T κ j c =
      ∑ z ∈ range (2 ^ (κ + 1)), eqAtF c z *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (T (z / 2 ^ κ) (z % 2 ^ κ)) j) := by
    simp only [ShatT, Shat0T, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumT]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (transpose_bitsF _ _)

end LayerVarsT

theorem claimSumT_round (T : States) (step κ : ℕ) (point w : List F)
    (hpt : point.length = κ + 1) :
    claimSumT (afterRoundT T step) κ point w =
      FPT T κ w point [] +
        ∑ m ∈ range 2, eqAtF (point.drop κ) m * iotaWF (layerRCT step m) w := by
  have hb : ∀ z j, (bitF (afterRoundT T step (z / 2 ^ κ) (z % 2 ^ κ) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ κ) (z % 2 ^ κ))) j) +
        bitF (iotaB (layerRCT step (z / 2 ^ κ)) j) := by
    intro z j
    rw [afterRoundT, roundB, bitF_xor]
  rw [claimSumT, FPT_nil, ← sum_segmentT hpt (fun m ↦ iotaWF (layerRCT step m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hb, mul_add]

end FieldAlgT

/-! ## Checks at `E2` and the first claim -/

theorem claimTrueT_of_iota (T : States) (step κ : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = κ + 1)
    (hv : claim.value + iotaST κ step claim = FPT T κ claim.weights claim.point []) :
    ClaimTrueT (afterRoundT T step) κ claim := by
  rw [ClaimTrueT, claimSumT_round T step κ _ _ hpt, ← iota_eqST κ step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

theorem final_checkTN (T : States) (κ : ℕ) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkT T κ c 0 L ∧ t.getD 1 0 = TkT T κ c 1 L ∧
      t.getD 2 0 = TkT T κ c 2 L)
    (hc : dotF ((eqKernelF L).take Lvm.keccakBits) w *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiT T κ w c L := by
  rw [one_mul, ← hc, dot_weightsF w L hL hw, ht.1, ht.2.1, ht.2.2, phiT]

theorem firstClaimT_shape {κ : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = κ) (hs : segment.length = 1) :
    ClaimShapeT κ (firstClaimT inst segment lanesPt output committed) := by
  simp only [ClaimShapeT, firstClaimT]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimT_sum {F : Type} [Field F] [Algebra K F]
    (κ : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List F}
    (hi : inst.length = κ) (hl : lanesPt.length = 5) (output : List F) (committed : F) :
    claimSumT (statesOfT I 0) κ
        (firstClaimT inst segment lanesPt output committed).point
        (firstClaimT inst segment lanesPt output committed).weights =
      ∑ m ∈ range 2, eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK κ inst (fun x ↦ laneWord (segStateS Shape.v1 I m 12 x) l) := by
  simp only [firstClaimT, claimSumT]
  rw [show 2 ^ (κ + 1) = 2 * 2 ^ κ by rw [pow_succ]; ring, sum_range_mulK 2 (2 ^ κ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ x ∈ range (2 ^ κ),
      eqAtF (inst ++ segment) (2 ^ κ * m + x) *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (statesOfT I 0 ((2 ^ κ * m + x) / 2 ^ κ) ((2 ^ κ * m + x) % 2 ^ κ) j) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateS Shape.v1 I m 12 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ κ * m + x) / 2 ^ κ = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ κ * m + x) % 2 ^ κ = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    rw [eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (statesOfT I 0 m x j) =
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateS Shape.v1 I m 12 x) l) := by
      exact sum_firstWeightsK hl (segStateS Shape.v1 I m 12 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## Doom-calculus specs (`layerSpec6`, `layersSpec6`) -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- Tail of an unpacked normalized 2-segment layer at `E2` (`point.length = κ + 1`). -/
noncomputable def tailSpecT (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (point : List E2) (hpoint : point.length = κ + 1) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailT claim point res2)
      (Doomed C (fun q ↦ res2.2 = 1 * phiT (Tq q) κ claim.weights point res2.1 ∧ R q))
      (fun c hh ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun hh ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        1 * phiT (Tq q) κ claim.weights point res2.1 ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkT (Tq q) κ point 0 res2.1 ∧
        t.getD 1 0 = TkT (Tq q) κ point 1 res2.1 ∧
        t.getD 2 0 = TkT (Tq q) κ point 2 res2.1) ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkTN (Tq q) κ claim.weights point res2.1 res2.2 t hres2
          hshape.2 ht hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkT (Tq q) κ point 0 res2.1 + b * (TkT (Tq q) κ point 1 res2.1 +
            b * TkT (Tq q) κ point 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c hh ↦ ClaimShapeT κ c ∧
            Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) hh)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), [], point,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqT (Tq q) κ point res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **One unpacked normalized 2-segment layer (`layer6`) in the doom calculus.** -/
noncomputable def layerSpec6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6 κ step claim)
      (Doomed C (fun q ↦ ClaimTrueT (afterRoundT (Tq q) step) κ claim ∧ R q))
      (fun c hh ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPT_eqFamily κ claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaST κ step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueT_of_iota (Tq q) step κ claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = κ + 1 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXT_plainFamily κ claim.weights Tq res.2 1) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXT_nil, List.nil_append, FPT_full _ _ _ _ _ hshape.1 hres, one_mul], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 11 then
      (tailSpecT hst hcard R Tq κ claim hshape res.2 hres res2 hres2 hβ).mono
        (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXT_full _ _ _ _ _ _ hres2], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl
    le_rfl

open Classical in
/-- **The 12 unpacked 2-segment layers from depth `d` (`d + n + 1 = 12`).** -/
noncomputable def layersSpec6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (κ : ℕ) (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = 12 → (claim : KClaim E2) → ClaimShapeT κ claim →
      Spec (layers6 κ (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) d) κ claim ∧ R q))
        (fun c hh ↦ ClaimShapeT κ c ∧
          Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 12) κ c ∧ R q) hh) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpec6 (T := T) hst hcard R (fun q ↦ statesOfT (Iq q) (d + 1)) d κ claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueT_round (Iq q) (by omega) κ claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeT κ c ∧
        Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 12) κ c ∧ R q) hh) c).mono
      (fun _ h' ↦ by rw [show d + 1 = 12 by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec6 (T := 0) hst hcard R (fun q ↦ statesOfT (Iq q) (d + 1)) d κ claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueT_round (Iq q) (by omega) κ claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeT κ c then
      (layersSpec6 hst hcard R Iq κ hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K
