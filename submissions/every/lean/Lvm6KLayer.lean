-- New for lvm6 (Strike 2B): zero-midstate zero-RMFE (`D = 24, S = 1, packBits = 0`) Keccak GKR layer
-- algebra and doom-calculus spec (`layerSpec6`, `layersSpec6`) over `2 ^ κ` instances and 24 rounds.
import Lvm6KProg
import LvmE2VKec

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Lb chiB iotaB roundB sbit sbit_round laneWord
  roundsFrom roundsFrom_succ keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Single-segment (`D = 24, S = 1`) states and round step -/

/-- Single-segment bit states: `(instance, bit) ↦ Bool`. -/
abbrev States1 : Type := ℕ → ℕ → Bool

/-- Round constant at layer `step < 24`: round `23 - step`. -/
def layerRCT (step : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (23 - step) 0

/-- The states after layer `step`'s round. -/
def afterRoundT (T : States1) (step : ℕ) : States1 :=
  fun x j ↦ roundB (layerRCT step) (T x) j

/-- The states at depth `d ≤ 24` (`24 - d` rounds from the input), as bits. -/
def statesOfT (I : ℕ → KeccakState) (d : ℕ) : States1 :=
  fun x j ↦ sbit (roundsFrom 0 (24 - d) (I x)) j

theorem statesOfT_round (I : ℕ → KeccakState) {d : ℕ} (hd : d < 24) (x j : ℕ) (hj : j < 1600) :
    statesOfT I d x j = afterRoundT (statesOfT I (d + 1)) d x j := by
  have e1 : 24 - d = (24 - (d + 1)) + 1 := by omega
  have hlt : 0 + (24 - (d + 1)) < 24 := by omega
  have e2 : 23 - d = 0 + (24 - (d + 1)) := by omega
  rw [statesOfT, e1, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundT, layerRCT, e2]
  rfl

/-! ## Unpacked claims and layer algebra over `F` (`2 ^ κ` instances) -/

section FieldAlgT

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiT (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiB b j) : F) = bitF (b j) + (1 + bitF (b (kAlong j 1))) * bitF (b (kAlong j 2)) := by
  rw [chiB, bitF_xor, bitF_and, bitF_not]

/-- An unpacked single-segment claim's sum over `2 ^ κ` instances. -/
def claimSumT (st : States1) (κ : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ κ), eqAtF point z *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (st z j)

/-- A true unpacked single-segment claim on `st`. -/
def ClaimTrueT (st : States1) (κ : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumT st κ c.point c.weights

omit [CharP F 2] in
theorem claimSumT_congr {st st' : States1} (κ : ℕ)
    (hs : ∀ x j, j < 1600 → st x j = st' x j) (point w : List F) :
    claimSumT st κ point w = claimSumT st' κ point w := by
  unfold claimSumT
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [hs z j (Finset.mem_range.1 hj)]

omit [CharP F 2] in
theorem claimTrueT_round (I : ℕ → KeccakState) {d : ℕ} (hd : d < 24) (κ : ℕ) (c : KClaim F) :
    ClaimTrueT (statesOfT I d) κ c ↔ ClaimTrueT (afterRoundT (statesOfT I (d + 1)) d) κ c := by
  unfold ClaimTrueT
  rw [claimSumT_congr κ (fun x j hj ↦ statesOfT_round I hd x j hj)]

omit [CharP F 2] in
theorem iota_eqST (step : ℕ) (claim : KClaim F) :
    iotaST step claim = iotaWF (layerRCT step) claim.weights := by
  unfold iotaST iotaGT
  dsimp only
  rw [sumF_filterMap_range, layerRCT, keccakRC_eqV]
  rfl

/-! ## Instance rounds (`κ` rounds) and position rounds (11 rounds) -/

section LayerVarsT

variable (T : States1) (κ : ℕ) (w : List F)

def Shat0T (z j : ℕ) : F :=
  bitF (Lb (T z) j)

noncomputable def ShatT (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ κ), eqAtF c z * Shat0T T z j

noncomputable def gtT (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (ShatT T κ j c +
    (1 + ShatT T κ (kAlong j 1) c) * ShatT T κ (kAlong j 2) c)

noncomputable def FPT (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (κ - acc.length)), eqAtF (r.drop acc.length) z *
    gtT T κ w (acc ++ bitsF z (κ - acc.length))

theorem ShatT_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ κ) :
    (ShatT T κ j (bitsF z κ) : F) = Shat0T T z j :=
  sum_eqAtF_bitsF hz _

theorem FPT_nil (r : List F) :
    FPT T κ w r [] = ∑ z ∈ range (2 ^ κ), eqAtF r z *
      ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T z)) j) := by
  rw [FPT]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtT]
  have hz' := Finset.mem_range.1 hz
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [ShatT_bitsF T κ _ hz', Shat0T, bitF_chiT]

omit [CharP F 2] in
theorem FPT_full (r acc : List F) (hr : r.length = κ) (ha : acc.length = κ) :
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
theorem FPT_eqFamily {β : Type} (Tq : β → States1) (r : List F) (hr : r.length = κ) :
    EqFamilyF (fun q acc ↦ FPT (Tq q) κ w r acc) r 2 := by
  intro q acc hacc
  have hm : κ - acc.length = (κ - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPT (Tq q) κ w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (κ - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtT (Tq q) κ w (acc ++ x :: bitsF z (κ - (acc.length + 1))) := by
      intro x
      simp only [FPT, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (κ - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtT (Tq q) κ w (acc ++ x :: bitsF z (κ - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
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
theorem FXT_plainFamily {β : Type} (Tq : β → States1) (c : List F) (scale : F) :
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
      ∑ z ∈ range (2 ^ κ), eqAtF c z *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (T z) j) := by
    simp only [ShatT, Shat0T, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumT]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (transpose_bitsF _ _)

end LayerVarsT

theorem claimSumT_round (T : States1) (step κ : ℕ) (point w : List F)
    (hpt : point.length = κ) :
    claimSumT (afterRoundT T step) κ point w =
      FPT T κ w point [] + iotaWF (layerRCT step) w := by
  have hb : ∀ z j, (bitF (afterRoundT T step z j) : F) =
      bitF (chiB (Lb (T z)) j) + bitF (iotaB (layerRCT step) j) := by
    intro z j
    rw [afterRoundT, roundB, bitF_xor]
  have hs : ∑ z ∈ range (2 ^ κ), eqAtF point z * iotaWF (layerRCT step) w =
      iotaWF (layerRCT step) w := by
    have h1 := sum_eqAtF point
    rw [hpt] at h1
    rw [← Finset.sum_mul, h1, one_mul]
  rw [claimSumT, FPT_nil, ← hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hb, mul_add]

end FieldAlgT

/-! ## Checks at `E2` and the first claim -/

theorem claimTrueT_of_iota (T : States1) (step κ : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = κ)
    (hv : claim.value + iotaST step claim = FPT T κ claim.weights claim.point []) :
    ClaimTrueT (afterRoundT T step) κ claim := by
  rw [ClaimTrueT, claimSumT_round T step κ _ _ hpt, ← iota_eqST step claim, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

theorem final_checkTN (T : States1) (κ : ℕ) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkT T κ c 0 L ∧ t.getD 1 0 = TkT T κ c 1 L ∧
      t.getD 2 0 = TkT T κ c 2 L)
    (hc : dotF ((eqKernelF L).take Lvm.keccakBits) w *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiT T κ w c L := by
  rw [one_mul, ← hc, dot_weightsF w L hL hw, ht.1, ht.2.1, ht.2.2, phiT]

theorem firstClaimT_shape {κ : ℕ} {inst lanesPt output : List E2}
    (hi : inst.length = κ) :
    ClaimShapeT κ (firstClaimT inst lanesPt output) := by
  simp only [ClaimShapeT, firstClaimT]
  refine ⟨hi, ?_⟩
  rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimT_sum {F : Type} [Field F] [Algebra K F]
    (κ : ℕ) (I : ℕ → KeccakState) {inst lanesPt : List F}
    (hl : lanesPt.length = 5) (output : List F) :
    claimSumT (statesOfT I 0) κ
        (firstClaimT inst lanesPt output).point
        (firstClaimT inst lanesPt output).weights =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) := by
  simp only [firstClaimT, claimSumT]
  have h1 : ∀ x ∈ range (2 ^ κ),
      eqAtF inst x * ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (statesOfT I 0 x j) =
      eqAtF inst x * ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I x)) l) := by
    intro x _
    simp only [statesOfT, Nat.sub_zero]
    exact congrArg (eqAtF inst x * ·) (sum_firstWeightsK hl (roundsFrom 0 24 (I x)))
  rw [Finset.sum_congr rfl h1]
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## Doom-calculus specs (`layerSpec6`, `layersSpec6`) -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- Tail of an unpacked normalized single-segment layer at `E2` (`point.length = κ`). -/
noncomputable def tailSpecT (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States1) (κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (point : List E2) (hpoint : point.length = κ) (res2 : List E2 × E2)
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
/-- **One unpacked normalized single-segment layer (`layer6`) in the doom calculus.** -/
noncomputable def layerSpec6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States1) (step κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6 step claim)
      (Doomed C (fun q ↦ ClaimTrueT (afterRoundT (Tq q) step) κ claim ∧ R q))
      (fun c hh ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPT_eqFamily κ claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaST step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueT_of_iota (Tq q) step κ claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = κ then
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
/-- **The 24 unpacked single-segment layers from depth `d` (`d + n + 1 = 24`).** -/
noncomputable def layersSpec6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → KeccakState) (κ : ℕ) (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = 24 → (claim : KClaim E2) → ClaimShapeT κ claim →
      Spec (layers6 (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) d) κ claim ∧ R q))
        (fun c hh ↦ ClaimShapeT κ c ∧
          Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 24) κ c ∧ R q) hh) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpec6 (T := T) hst hcard R (fun q ↦ statesOfT (Iq q) (d + 1)) d κ claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueT_round (Iq q) (by omega) κ claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeT κ c ∧
        Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 24) κ c ∧ R q) hh) c).mono
      (fun _ h' ↦ by rw [show d + 1 = 24 by omega] at h'; exact h') (fun _ _ h' ↦ h')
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

/-! ## K1b: layer 0's vacuous position rounds -/

section VacuousRounds

variable {F : Type} [Field F] [CharP F 2]

/-- The equality weight at a point with coordinate `1` at position `|pre|` vanishes on every index whose bit
there is `0`. -/
theorem eqAtF_one_of_lt (pre post : List F) {j : ℕ} (hj : j < 2 ^ pre.length) :
    eqAtF (pre ++ 1 :: post) j = 0 := by
  rw [eqAtF_append, Nat.div_eq_of_lt hj, eqAtF_succ, if_neg (by norm_num), CharTwo.add_self_eq_zero,
    zero_mul, mul_zero]

/-- **The position weights vanish on the half at `1`** of a bit `b` when the weights vanish from `N ≤ 2^b` on. -/
theorem WtF_one_eq_zero (w : List F) {N : ℕ} (hw : ∀ j, N ≤ j → w.getD j 0 = 0)
    (pre post : List F) (hN : N ≤ 2 ^ pre.length) : WtF w (pre ++ 1 :: post) = 0 := by
  unfold WtF
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j < 2 ^ pre.length
  · rw [eqAtF_one_of_lt pre post hj, zero_mul]
  · rw [hw j (hN.trans (not_lt.1 hj)), mul_zero]

/-- **K1b, the vacuous position round**: with the weights zero from `256` on, the position rounds' family at a
bit `≥ 8` set to `1` is zero. -/
theorem FXT_one_eq_zero (T : States1) (κ : ℕ) (w : List F) (hw : ∀ j, 256 ≤ j → w.getD j 0 = 0)
    (c : List F) (scale : F) (acc : List F) (h8 : 8 ≤ acc.length) :
    FXT T κ w c scale (acc ++ [1]) = 0 := by
  have h0 : ∀ u, phiT T κ w c ((acc ++ [1]) ++ bitsF u (11 - (acc ++ [1]).length)) = 0 := fun u ↦ by
    rw [phiT, List.append_assoc, List.singleton_append, WtF_one_eq_zero w hw acc _
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h8)), zero_mul]
  unfold FXT
  rw [Finset.sum_eq_zero fun u _ ↦ h0 u, mul_zero]

/-- K1b: the vacuity hypothesis of `sumcheckVacSpec` for layer 0's position rounds. -/
theorem FXT_vac_family {β : Type} (Tq : β → States1) (κ : ℕ) (w : List F)
    (hw : ∀ j, 256 ≤ j → w.getD j 0 = 0) (c : List F) (scale : F) :
    ∀ q (b : List F), ([] : List F).length + 8 ≤ b.length → b.length < 11 →
      FXT (Tq q) κ w c scale (b ++ [1]) = 0 :=
  fun q b hb _ ↦ FXT_one_eq_zero (Tq q) κ w hw c scale b (by simpa using hb)

end VacuousRounds

open Classical in
/-- K1b: `layerSpec6` for `layer6K` (needs the claim's weights zero from position 256 on). -/
noncomputable def layerSpec6K (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States1) (step κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (hlow : ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6K step claim)
      (Doomed C (fun q ↦ ClaimTrueT (afterRoundT (Tq q) step) κ claim ∧ R q))
      (fun c hh ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPT_eqFamily κ claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaST step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueT_of_iota (Tq q) step κ claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = κ then
    ((sumcheckVacSpec (T := 0) hst hcard R
      (FXT_plainFamily κ claim.weights Tq res.2 1) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) zero_le errG_c3 8 3 [] res.1 (by simp)
      (FXT_vac_family Tq κ claim.weights hlow res.2 1)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXT_nil, List.nil_append, FPT_full _ _ _ _ _ hshape.1 hres, one_mul], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 11 then
      (tailSpecT hst hcard R Tq κ claim hshape res.2 hres res2 hres2 hβ).mono
        (fun _ (hd : res2.1.length = 8 + 3 ∧ res2.1.drop 8 = List.replicate 3 0 ∧ Doomed C _ _) ↦
          Doomed.mono hd.2.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXT_full _ _ _ _ _ _ hres2], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl
    le_rfl

end Lvm6.K
