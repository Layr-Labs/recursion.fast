-- Multi-segment (D = 3, S = 8 = 2^3, segBits = 3, slotBits = 8) Keccak GKR layer algebra for Shape B.
-- Purely Shape-B-local (zero changes to P17 / core modules). Mirrors `LvmE2VGkrLayer` with 8 segments
-- (`2 ^ (P + 3)` pack-segment pairs) and 3 rounds per segment.
import Lvm6KPackLayer
import Lvm6KStmt

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States stAt Lb chiB iotaB roundB sbit sbit_round laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset Polynomial

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Multi-segment shape constants (`D = 3, S = 8`) -/

/-- Grind for the 8-coordinate `(r_seg, r_lane)` start group (`admits 8 4 = true`). -/
abbrev gSegB : ℕ := 4

/-- Composing consecutive `roundsFrom` segments. -/
theorem roundsFrom_add (s a b : ℕ) (h : s + a + b ≤ 24) (x : KeccakState) :
    roundsFrom (s + a) b (roundsFrom s a x) = roundsFrom s (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [roundsFrom_succ (by omega), show a + (b + 1) = (a + b) + 1 by omega,
      roundsFrom_succ (by omega), ih (by omega), Nat.add_assoc]

/-- `keccakF1600` is 24 rounds from round 0. -/
theorem keccakF_eq_roundsFrom24 (a : KeccakState) : keccakF1600 a = roundsFrom 0 24 a := by
  rw [keccakF_eq, show (12 : ℕ) = 0 + 12 by rfl, roundsFrom_add 0 12 12 (by norm_num)]

/-- **Multi-segment sponge validity (`D = 3, S = 8`)**: each committed segment `m + 1` (`m < 7`) is
three rounds from segment `m` at every instance `x < 2^h`. -/
def RegionValidB (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ m < 7, ∀ x < 2 ^ h, inState h col (m + 1) x = roundsFrom (3 * m) 3 (inState h col m x)

/-- By induction on `m < 8`, `RegionValidB` implies segment `m` is `3 * m` rounds from segment 0. -/
theorem RegionValidB_rounds {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) :
    ∀ m < 8, ∀ x < 2 ^ h, inState h col m x = roundsFrom 0 (3 * m) (inState h col 0 x)
  | 0, _, x, _ => rfl
  | m + 1, hm, x, hx => by
    have h1 := roundsFrom_add 0 (3 * m) 3 (by omega) (inState h col 0 x)
    simp only [Nat.zero_add] at h1
    rw [hv m (by omega) x hx, RegionValidB_rounds hv m (by omega) x hx, h1,
      show 3 * (m + 1) = 3 * m + 3 by omega]

/-- In particular, segment 4 (`slots 100..124`) is 12 rounds from segment 0 (`slots 0..24`). -/
theorem RegionValidB_half {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 2 ^ h) :
    inState h col 4 x = roundsFrom 0 12 (inState h col 0 x) :=
  RegionValidB_rounds hv 4 (by norm_num) x hx

/-- Three rounds from segment 7 gives the full 24-round `keccakF1600` of segment 0. -/
theorem RegionValidB_out {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 2 ^ h) :
    roundsFrom 21 3 (inState h col 7 x) = keccakF1600 (inState h col 0 x) := by
  rw [RegionValidB_rounds hv 7 (by norm_num) x hx, show (21 : ℕ) = 0 + 21 by rfl,
    roundsFrom_add 0 21 3 (by norm_num), keccakF_eq_roundsFrom24]

/-! ## Multi-segment states and round step -/

/-- Round constant for segment `m < 8` at layer `step < 3`: round `3 * (m + 1) - step - 1`. -/
def layerRCB (step m : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (3 * (m + 1) - step - 1) 0

/-- The states after layer `step`'s round across the 8 segments. -/
def afterRoundB (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCB step m) (T m x) j

/-- The state `e` rounds into segment `m` (`3 * m` base round). -/
def segStateB (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (3 * m) e (I m x)

/-- The states at depth `d ≤ 3` (`3 - d` rounds into each segment), as bits. -/
def statesOfB (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateB I m (3 - d) x) j

theorem statesOfB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 3) (m x j : ℕ) (hm : m < 8)
    (hj : j < 1600) : statesOfB I d m x j = afterRoundB (statesOfB I (d + 1)) d m x j := by
  have e1 : 3 - d = (3 - (d + 1)) + 1 := by omega
  have hlt : 3 * m + (3 - (d + 1)) < 24 := by omega
  have e2 : 3 * (m + 1) - d - 1 = 3 * m + (3 - (d + 1)) := by omega
  rw [statesOfB, segStateB, e1, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundB, layerRCB, e2]
  rfl

/-! ## Claims and layer algebra over `F` (`2 ^ (P + 3)` pack-segment pairs) -/

section FieldAlg

variable {F : Type} [Field F] [CharP F 2]

/-- A claim's sum over `2 ^ (P + 3)` pack-segment pairs (8 segments). -/
def claimSumB (st : States) (P : ℕ) (point mu w : List F) : F :=
  ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (stAt st P z i j)

/-- A true multi-segment claim on `st`. -/
def ClaimTrueB (st : States) (P : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumB st P c.point c.mu c.weights

/-- Shape of a multi-segment claim (`point.length = P + 3`). -/
def ClaimShapeB (P : ℕ) (c : KClaim F) : Prop :=
  c.mu.length = 16 ∧ c.point.length = P + 3 ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumB_congr {st st' : States} (P : ℕ)
    (h : ∀ m x j, m < 8 → j < 1600 → st m x j = st' m x j) (point mu w : List F) :
    claimSumB st P point mu w = claimSumB st' P point mu w := by
  unfold claimSumB
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ P < 8 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_add] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun j hj ↦ ?_))
  rw [stAt, stAt, h _ _ _ hm (Finset.mem_range.1 hj)]

omit [CharP F 2] in
theorem claimTrueB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 3) (P : ℕ) (c : KClaim F) :
    ClaimTrueB (statesOfB I d) P c ↔ ClaimTrueB (afterRoundB (statesOfB I (d + 1)) d) P c := by
  unfold ClaimTrueB
  rw [claimSumB_congr P (fun m x j hm hj ↦ statesOfB_round I hd m x j hm hj)]

/-- The honest product polynomial over `2 ^ (P + 3)` pack-segment pairs. -/
noncomputable def GpolyB (T : States) (P : ℕ) (point w : List F) : F[X] :=
  ∑ z ∈ range (2 ^ (P + 3)), C (eqAtF point z) *
    ∑ j ∈ range 1600, C (w.getD j 0) * GtermF T P z j

theorem projF_GpolyB (T : States) (P : ℕ) (point w : List F) {i : ℕ} (hi : i < 16) :
    projF (Lvm.rmfeProject.getD i 0) (GpolyB T P point w) =
      ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) := by
  rw [GpolyB, projF_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [projF_C_mul, projF_sum]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [projF_C_mul, projF_Gterm T P z j hi]

theorem natDegree_GpolyB (T : States) (P : ℕ) (point w : List F) :
    (GpolyB T P point w).natDegree ≤ 46 :=
  natDegree_sum_le_of_forall_le _ _ fun z _ ↦ (natDegree_C_mul_le _ _).trans
    (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans
      (natDegree_GtermF T P z j))

/-- A sum over the `(pack, segment)` indices (`2 ^ (P + 3)`) of a function of the segment `m < 8`. -/
theorem sum_segmentB {P : ℕ} {point : List F} (hpt : point.length = P + 3) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * f (z / 2 ^ P) =
      ∑ m ∈ range 8, eqAtF (point.drop P) m * f m := by
  have hsplit : point = point.take P ++ point.drop P := (List.take_append_drop P point).symm
  have htl : (point.take P).length = P := by simp [hpt]
  rw [show 2 ^ (P + 3) = 8 * 2 ^ P by rw [pow_add]; ring, sum_range_mulB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ y ∈ range (2 ^ P), eqAtF point (2 ^ P * m + y) * f ((2 ^ P * m + y) / 2 ^ P) =
      eqAtF (point.take P) y * (eqAtF (point.drop P) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ P * m + y) / 2 ^ P = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take P), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ P), eqAtF (point.take P) y = 1 := by
    have := sum_eqAtF (point.take P); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

/-- The claim's sum after the round: projection of `GpolyB` plus `iota` over the 8 segments. -/
theorem claimSumB_round (T : States) (step P : ℕ) (point mu w : List F)
    (hpt : point.length = P + 3) :
    claimSumB (afterRoundB T step) P point mu w =
      ∑ i ∈ range 16, mu.getD i 0 * projF (Lvm.rmfeProject.getD i 0) (GpolyB T P point w) +
        (∑ m ∈ range 8, eqAtF (point.drop P) m * iotaWF (layerRCB step m) w) *
          ∑ i ∈ range 16, mu.getD i 0 := by
  have hb : ∀ z i j, (bitF (stAt (afterRoundB T step) P z i j) : F) =
      bitF (chiB (Lb (stAt T P z i)) j) + bitF (iotaB (layerRCB step (z / 2 ^ P)) j) := by
    intro z i j
    rw [stAt, afterRoundB, roundB, bitF_xor]
    rfl
  have e1 : claimSumB (afterRoundB T step) P point mu w =
      ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) +
      ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaWF (layerRCB step (z / 2 ^ P)) w := by
    rw [claimSumB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          (bitF (stAt (afterRoundB T step) P z i j) : F) =
        ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitF (chiB (Lb (stAt T P z i)) j) +
        (∑ i ∈ range 16, mu.getD i 0) * iotaWF (layerRCB step (z / 2 ^ P)) w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hb, mul_add, Finset.sum_add_distrib, sum_iotaBF]
    rw [this]
    ring
  have p1 : ∑ i ∈ range 16, mu.getD i 0 * projF (Lvm.rmfeProject.getD i 0) (GpolyB T P point w) =
      ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) := by
    have h : ∀ i ∈ range 16, mu.getD i 0 * projF (Lvm.rmfeProject.getD i 0) (GpolyB T P point w) =
        mu.getD i 0 * ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z *
          ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) :=
      fun i hi ↦ by rw [projF_GpolyB T P point w (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have p2 : ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaWF (layerRCB step (z / 2 ^ P)) w =
      (∑ m ∈ range 8, eqAtF (point.drop P) m * iotaWF (layerRCB step m) w) *
        ∑ i ∈ range 16, mu.getD i 0 := by
    rw [← sum_segmentB hpt (fun m ↦ iotaWF (layerRCB step m) w), Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e1, p1, p2]

omit [CharP F 2] in
/-- The verifier's `iota` term for `D = 3, S = 8` (generalized in the round-constant sum `rc`). -/
def iotaGB (P step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop P)
  sumF ((List.range 8).map fun segment ↦
    segments.getD segment 0 * rc (Lvm.keccakRC.getD (3 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F`. -/
def iotaSB (P step : ℕ) (claim : KClaim F) : F :=
  iotaGB P step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSB (P step : ℕ) (claim : KClaim F) (hpt : claim.point.length = P + 3) :
    iotaSB P step claim =
      ∑ m ∈ range 8, eqAtF (claim.point.drop P) m * iotaWF (layerRCB step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop P).length = 3 := by simp [hpt]
  unfold iotaSB iotaGB
  dsimp only
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCB, keccakRC_eqV]

omit [CharP F 2] in
theorem eval_GpolyB (T : States) (P : ℕ) (point w : List F) (s : F) :
    (GpolyB T P point w).eval s =
      ∑ z ∈ range (2 ^ (P + 3)), eqAtF point z * ∑ j ∈ range 1600, w.getD j 0 *
        (kappaAtF s * Shat0F T P s z j + (kappaAtF s + Shat0F T P s z (kAlong j 1)) *
          Shat0F T P s z (kAlong j 2)) := by
  have hS : ∀ z j, (SPF T P z j).eval s = Shat0F T P s z j := fun z j ↦ by
    simp only [SPF, Shat0F, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hk : (kPF : F[X]).eval s = kappaAtF s := by
    simp only [kPF, kappaAtF, eval_finsetSum, eval_mul, eval_C, one_mul]
  simp only [GpolyB, GtermF, eval_finsetSum, eval_mul, eval_C, eval_add, hS, hk]

/-! ## Pack + segment rounds (`P + 3` rounds) and position rounds (11 rounds) -/

variable (T : States) (P : ℕ) (s : F) (w : List F)

noncomputable def ShatB (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (P + 3)), eqAtF c z * Shat0F T P s z j

noncomputable def gtB (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (kappaAtF s * ShatB T P s j c +
    (kappaAtF s + ShatB T P s (kAlong j 1) c) * ShatB T P s (kAlong j 2) c)

noncomputable def FPB (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (P + 3 - acc.length)), eqAtF (r.drop acc.length) z *
    gtB T P s w (acc ++ bitsF z (P + 3 - acc.length))

theorem ShatB_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (P + 3)) :
    ShatB T P s j (bitsF z (P + 3)) = Shat0F T P s z j :=
  sum_eqAtF_bitsF hz _

theorem FPB_nil (r : List F) : FPB T P s w r [] = (GpolyB T P r w).eval s := by
  rw [eval_GpolyB, FPB]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtB]
  have hz' := Finset.mem_range.1 hz
  simp only [ShatB_bitsF T P s _ hz']

omit [CharP F 2] in
theorem FPB_full (r acc : List F) (hr : r.length = P + 3) (h : acc.length = P + 3) :
    FPB T P s w r acc = gtB T P s w acc := by
  rw [FPB, h, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatB (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatB T P s j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtB (pre post : List F) : PolyLEF 2 fun x ↦ gtB T P s w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((PolyLEF.const_mul (polyLEF_ShatB T P s pre post j) _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatB T P s pre post _))
    (polyLEF_ShatB T P s pre post _)

omit [CharP F 2] in
theorem FPB_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = P + 3) :
    EqFamilyF (fun q acc ↦ FPB (Tq q) P s w r acc) r 2 := by
  intro q acc hacc
  have hm : P + 3 - acc.length = (P + 3 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPB (Tq q) P s w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (P + 3 - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtB (Tq q) P s w (acc ++ x :: bitsF z (P + 3 - (acc.length + 1))) := by
      intro x
      simp only [FPB, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (P + 3 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtB (Tq q) P s w (acc ++ x :: bitsF z (P + 3 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtB (Tq q) P s w acc _) _
  · simp only [FPB, List.length_append, List.length_singleton]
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

noncomputable def TkB (c : List F) (k : ℕ) (p : List F) : F :=
  ∑ j ∈ range 1600, eqAtF p j * ShatB T P s (kAlong j k) c

noncomputable def phiB (c p : List F) : F :=
  WtF w p * (kappaAtF s * TkB T P s c 0 p + (kappaAtF s + TkB T P s c 1 p) * TkB T P s c 2 p)

noncomputable def FXB (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiB T P s w c (acc ++ bitsF u (11 - acc.length))

theorem FXB_nil (c : List F) (scale : F) : FXB T P s w c scale [] = scale * gtB T P s w c := by
  unfold FXB
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiB T P s w c (bitsF (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phiB, WtF, sum1600_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtB]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phiB, WtF, TkB, TkB, TkB, sum1600_bitsF (by omega), sum1600_bitsF (by omega),
    sum1600_bitsF (by omega), sum1600_bitsF (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

omit [CharP F 2] in
theorem FXB_full (c : List F) (scale : F) (acc : List F) (h : acc.length = 11) :
    FXB T P s w c scale acc = scale * phiB T P s w c acc := by
  rw [FXB, h, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiB (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiB T P s w c (pre ++ x :: post) := by
  unfold phiB WtF TkB
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((PolyLEF.const_mul (polyLEF_mle pre post _ _) _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXB_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXB (Tq q) P s w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXB (Tq q) P s w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phiB (Tq q) P s w c (acc ++ x :: bitsF u (11 - (acc.length + 1))) := by
      intro x
      simp only [FXB, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phiB (Tq q) P s w c (acc ++ x :: bitsF u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiB (Tq q) P s w c acc _) scale
  · simp only [FXB, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem TkB_shift (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkB T P s c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatB T P s j c := by
  unfold TkB
  calc ∑ j ∈ range 1600, eqAtF p j * ShatB T P s (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') *
          ShatB T P s (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatB T P s j c)

theorem batch_eqB (c p : List F) (hp : p.length = 11) (beta : F) :
    TkB T P s c 0 p + beta * (TkB T P s c 1 p + beta * TkB T P s c 2 p) =
      claimSumB T P c (instWeightsF s) (linearTransposeF (batchWF p beta)) := by
  have h0 : TkB T P s c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatB T P s j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkB T P s c 0 p + beta * (TkB T P s c 1 p + beta * TkB T P s c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatB T P s j c := by
    rw [h0, TkB_shift T P s c p (show 1 + 4 = 5 from rfl),
      TkB_shift T P s c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatB T P s j c =
      ∑ z ∈ range (2 ^ (P + 3)), eqAtF c z * ∑ i ∈ range 16, (embPF i).eval s *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (stAt T P z i) j) := by
    simp only [ShatB, Shat0F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumB]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [transpose_bitsF, instWeightsF_getD s (Finset.mem_range.1 hi)]

omit T P s w [CharP F 2] in
/-- A sum over `(pack, segment)` (`2 ^ (P + 3)`) and instance (`16`) splits by segment (`m < 8`). -/
theorem sum_splitB {P : ℕ} {a b seg : List F} (ha : a.length = 4) (hb : b.length = P)
    (G : ℕ → ℕ → F) :
    ∑ z ∈ range (2 ^ (P + 3)), eqAtF (b ++ seg) z *
        ∑ i ∈ range 16, eqAtF a i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) =
      ∑ m ∈ range 8, eqAtF seg m * ∑ x ∈ range (2 ^ (P + 4)), eqAtF (a ++ b) x * G m x := by
  rw [show 2 ^ (P + 3) = 8 * 2 ^ P by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ P)]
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

end FieldAlg

/-! ## Checks at `E2` and the first claim -/

theorem product_checkB (T : States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeB P claim) (product : List E2)
    (hG : ∀ c < 47, product.getD c 0 = (GpolyB T P claim.point claim.weights).coeff c)
    (hc : projectedF claim product + iotaSB P step claim * sumF claim.mu = claim.value) :
    ClaimTrueB (afterRoundB T step) P claim := by
  rw [ClaimTrueB, claimSumB_round T step P _ _ _ hshape.2.1, ← hc, projectedF,
    projected_eqF claim.mu product hshape.1 _ hG, iota_eqSB P step claim hshape.2.1,
    sumF_mu hshape.1]

theorem final_checkBN (T : States) (P : ℕ) (s : E2) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkB T P s c 0 L ∧ t.getD 1 0 = TkB T P s c 1 L ∧
      t.getD 2 0 = TkB T P s c 2 L)
    (hc : dotF ((eqKernelF L).take Lvm.keccakBits) w *
      (sumF (instWeightsF s) * t.getD 0 0 +
        (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiB T P s w c L := by
  rw [one_mul, ← hc, dot_weightsF w L hL hw, kappa_eqF, ht.1, ht.2.1, ht.2.2, phiB]

/-- The first claim for `D = 3, S = 8`: committed middle states (`0..6`) plus segment 7's output. -/
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, firstWeightsF lanesPt⟩

theorem firstClaimB_shape {P : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = P + 4) (hs : segment.length = 3) :
    ClaimShapeB P (firstClaimB inst segment lanesPt output committed) := by
  simp only [ClaimShapeB, firstClaimB]
  refine ⟨?_, ?_, ?_⟩
  · rw [eqKernelF_length, List.length_take, hi, min_eq_left (by omega)]; rfl
  · rw [List.length_append, List.length_drop, hi, hs]; omega
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum {F : Type} [Field F] [Algebra K F]
    (P : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List F}
    (hi : inst.length = P + 4) (hl : lanesPt.length = 5) (output : List F) (committed : F) :
    claimSumB (statesOfB I 0) P
        (firstClaimB inst segment lanesPt output committed).point
        (firstClaimB inst segment lanesPt output committed).mu
        (firstClaimB inst segment lanesPt output committed).weights =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK (P + 4) inst (fun x ↦ laneWord (segStateB I m 3 x) l) := by
  have ha : (inst.take 4).length = 4 := by simp [hi]
  have hb : (inst.drop 4).length = P := by simp [hi]
  simp only [firstClaimB, claimSumB, stAt]
  have hmu : ∀ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 = eqAtF (inst.take 4) i :=
    fun i hi' ↦ by
      rw [eqKernelF_getD, ha, ite_eq_left (show i < 2 ^ 4 by
        have := Finset.mem_range.1 hi'; simpa using this)]
  let G : ℕ → ℕ → F := fun m x ↦ ∑ l ∈ range 25, eqAtF lanesPt l *
    kF (laneWord (segStateB I m 3 x) l)
  have e : ∀ z, ∑ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 * ∑ j ∈ range 1600,
      (firstWeightsF lanesPt).getD j 0 *
        bitF (statesOfB I 0 (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) j) =
      ∑ i ∈ range 16, eqAtF (inst.take 4) i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    intro z
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [hmu i hi']
    exact congrArg _ (sum_firstWeightsK hl _)
  simp only [e]
  rw [sum_splitB ha hb G, List.take_append_drop]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  simp only [G, stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

end Lvm6.KB
