-- M-s3: the D = 3, S = 8 form (before S4), kept for its shared lemmas; names with an S4 counterpart carry `_d3`.
-- Multi-segment (D = 3, S = 8 = 2^3, segBits = 3, slotBits = 8, unpacked packBits = 0) Keccak GKR
-- layer algebra for Shape B. Purely Shape-B-local (zero changes to P17 / core modules). Mirrors
-- `LvmE2VGkrLayer` with 8 segments (`2 ^ (h + 3)` instance-segment pairs), 3 rounds per segment,
-- and zero RMFE packing (kappa = 1, no product polynomial).
import Lvm6KPackLayer
import Lvm6KStmt

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset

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
def RegionValidB_d3 (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ m < 7, ∀ x < 2 ^ h, inState h col (m + 1) x = roundsFrom (3 * m) 3 (inState h col m x)

/-- By induction on `m < 8`, `RegionValidB_d3` implies segment `m` is `3 * m` rounds from segment 0. -/
theorem RegionValidB_rounds_d3 {h : ℕ} {col : ℕ → K} (hv : RegionValidB_d3 h col) :
    ∀ m < 8, ∀ x < 2 ^ h, inState h col m x = roundsFrom 0 (3 * m) (inState h col 0 x)
  | 0, _, x, _ => rfl
  | m + 1, hm, x, hx => by
    have h1 := roundsFrom_add 0 (3 * m) 3 (by omega) (inState h col 0 x)
    simp only [Nat.zero_add] at h1
    rw [hv m (by omega) x hx, RegionValidB_rounds_d3 hv m (by omega) x hx, h1,
      show 3 * (m + 1) = 3 * m + 3 by omega]

/-- In particular, segment 4 (`slots 100..124`) is 12 rounds from segment 0 (`slots 0..24`). -/
theorem RegionValidB_half {h : ℕ} {col : ℕ → K} (hv : RegionValidB_d3 h col) {x : ℕ} (hx : x < 2 ^ h) :
    inState h col 4 x = roundsFrom 0 12 (inState h col 0 x) :=
  RegionValidB_rounds_d3 hv 4 (by norm_num) x hx

/-- Three rounds from segment 7 gives the full 24-round `keccakF1600` of segment 0. -/
theorem RegionValidB_out_d3 {h : ℕ} {col : ℕ → K} (hv : RegionValidB_d3 h col) {x : ℕ} (hx : x < 2 ^ h) :
    roundsFrom 21 3 (inState h col 7 x) = keccakF1600 (inState h col 0 x) := by
  rw [RegionValidB_rounds_d3 hv 7 (by norm_num) x hx, show (21 : ℕ) = 0 + 21 by rfl,
    roundsFrom_add 0 21 3 (by norm_num), keccakF_eq_roundsFrom24]

/-! ## Multi-segment states and round step -/

/-- Round constant for segment `m < 8` at layer `step < 3`: round `3 * (m + 1) - step - 1`. -/
def layerRCB_d3 (step m : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (3 * (m + 1) - step - 1) 0

/-- The states after layer `step`'s round across the 8 segments. -/
def afterRoundB_d3 (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCB_d3 step m) (T m x) j

/-- The state `e` rounds into segment `m` (`3 * m` base round). -/
def segStateB_d3 (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (3 * m) e (I m x)

/-- The states at depth `d ≤ 3` (`3 - d` rounds into each segment), as bits. -/
def statesOfB_d3 (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateB_d3 I m (3 - d) x) j

theorem statesOfB_round_d3 (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 3) (m x j : ℕ) (hm : m < 8)
    (hj : j < 1600) : statesOfB_d3 I d m x j = afterRoundB_d3 (statesOfB_d3 I (d + 1)) d m x j := by
  have e1 : 3 - d = (3 - (d + 1)) + 1 := by omega
  have hlt : 3 * m + (3 - (d + 1)) < 24 := by omega
  have e2 : 3 * (m + 1) - d - 1 = 3 * m + (3 - (d + 1)) := by omega
  rw [statesOfB_d3, segStateB_d3, e1, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundB_d3, layerRCB_d3, e2]
  rfl

/-! ## Unpacked claims and layer algebra over `F` (`2 ^ (h + 3)` instance-segment pairs) -/

section FieldAlg

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiB (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiB b j) : F) = bitF (b j) + (1 + bitF (b (kAlong j 1))) * bitF (b (kAlong j 2)) := by
  rw [chiB, bitF_xor, bitF_and, bitF_not]

/-- An unpacked claim's sum over `2 ^ (h + 3)` instance-segment pairs (8 segments). -/
def claimSumB (st : States) (h : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), eqAtF point z *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (st (z / 2 ^ h) (z % 2 ^ h) j)

/-- A true unpacked multi-segment claim on `st`. -/
def ClaimTrueB (st : States) (h : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumB st h c.point c.weights

/-- Shape of an unpacked multi-segment claim (`point.length = h + 3`). -/
def ClaimShapeB (h : ℕ) (c : KClaim F) : Prop :=
  c.point.length = h + 3 ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumB_congr {st st' : States} (h : ℕ)
    (hs : ∀ m x j, m < 8 → j < 1600 → st m x j = st' m x j) (point w : List F) :
    claimSumB st h point w = claimSumB st' h point w := by
  unfold claimSumB
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ h < 8 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_add] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [hs _ _ _ hm (Finset.mem_range.1 hj)]

omit [CharP F 2] in
theorem claimTrueB_round_d3 (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 3) (h : ℕ) (c : KClaim F) :
    ClaimTrueB (statesOfB_d3 I d) h c ↔ ClaimTrueB (afterRoundB_d3 (statesOfB_d3 I (d + 1)) d) h c := by
  unfold ClaimTrueB
  rw [claimSumB_congr h (fun m x j hm hj ↦ statesOfB_round_d3 I hd m x j hm hj)]

/-- A sum over the `(instance, segment)` indices (`2 ^ (h + 3)`) of a function of the segment `m < 8`. -/
theorem sum_segmentB {h : ℕ} {point : List F} (hpt : point.length = h + 3) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (h + 3)), eqAtF point z * f (z / 2 ^ h) =
      ∑ m ∈ range 8, eqAtF (point.drop h) m * f m := by
  have hsplit : point = point.take h ++ point.drop h := (List.take_append_drop h point).symm
  have htl : (point.take h).length = h := by simp [hpt]
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h)]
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
/-- The verifier's `iota` term for `D = 3, S = 8` (generalized in the round-constant sum `rc`). -/
def iotaGB_d3 (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  sumF ((List.range 8).map fun segment ↦
    segments.getD segment 0 * rc (Lvm.keccakRC.getD (3 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F`. -/
def iotaSB_d3 (h step : ℕ) (claim : KClaim F) : F :=
  iotaGB_d3 h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSB_d3 (h step : ℕ) (claim : KClaim F) (hpt : claim.point.length = h + 3) :
    iotaSB_d3 h step claim =
      ∑ m ∈ range 8, eqAtF (claim.point.drop h) m * iotaWF (layerRCB_d3 step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold iotaSB_d3 iotaGB_d3
  dsimp only
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCB_d3, keccakRC_eqV]

/-! ## Instance + segment rounds (`h + 3` rounds) and position rounds (11 rounds) -/

section LayerVars

variable (T : States) (h : ℕ) (w : List F)

/-- Linear-layer bit at `(z, j)` before `chi`. -/
def Shat0B (z j : ℕ) : F :=
  bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j)

noncomputable def ShatB (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z * Shat0B T h z j

noncomputable def gtB (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (ShatB T h j c +
    (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c)

noncomputable def FPB (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3 - acc.length)), eqAtF (r.drop acc.length) z *
    gtB T h w (acc ++ bitsF z (h + 3 - acc.length))

theorem ShatB_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (h + 3)) :
    (ShatB T h j (bitsF z (h + 3)) : F) = Shat0B T h z j :=
  sum_eqAtF_bitsF hz _

theorem FPB_nil (r : List F) :
    FPB T h w r [] = ∑ z ∈ range (2 ^ (h + 3)), eqAtF r z *
      ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) := by
  rw [FPB]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtB]
  have hz' := Finset.mem_range.1 hz
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [ShatB_bitsF T h _ hz', Shat0B, bitF_chiB]

omit [CharP F 2] in
theorem FPB_full (r acc : List F) (hr : r.length = h + 3) (ha : acc.length = h + 3) :
    FPB T h w r acc = gtB T h w acc := by
  rw [FPB, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatB (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatB T h j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtB (pre post : List F) : PolyLEF 2 fun x ↦ gtB T h w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_ShatB T h pre post j).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatB T h pre post _))
    (polyLEF_ShatB T h pre post _)

omit [CharP F 2] in
theorem FPB_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = h + 3) :
    EqFamilyF (fun q acc ↦ FPB (Tq q) h w r acc) r 2 := by
  intro q acc hacc
  have hm : h + 3 - acc.length = (h + 3 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPB (Tq q) h w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtB (Tq q) h w (acc ++ x :: bitsF z (h + 3 - (acc.length + 1))) := by
      intro x
      simp only [FPB, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtB (Tq q) h w (acc ++ x :: bitsF z (h + 3 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtB (Tq q) h w acc _) _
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
  ∑ j ∈ range 1600, eqAtF p j * ShatB T h (kAlong j k) c

noncomputable def phiB (c p : List F) : F :=
  WtF w p * (TkB T h c 0 p + (1 + TkB T h c 1 p) * TkB T h c 2 p)

noncomputable def FXB (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiB T h w c (acc ++ bitsF u (11 - acc.length))

theorem FXB_nil (c : List F) (scale : F) : FXB T h w c scale [] = scale * gtB T h w c := by
  unfold FXB
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiB T h w c (bitsF (1600 + x) 11) = 0 := by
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
theorem FXB_full (c : List F) (scale : F) (acc : List F) (ha : acc.length = 11) :
    FXB T h w c scale acc = scale * phiB T h w c acc := by
  rw [FXB, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiB (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiB T h w c (pre ++ x :: post) := by
  unfold phiB WtF TkB
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXB_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXB (Tq q) h w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXB (Tq q) h w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phiB (Tq q) h w c (acc ++ x :: bitsF u (11 - (acc.length + 1))) := by
      intro x
      simp only [FXB, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phiB (Tq q) h w c (acc ++ x :: bitsF u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiB (Tq q) h w c acc _) scale
  · simp only [FXB, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem TkB_shift (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkB T h c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatB T h j c := by
  unfold TkB
  calc ∑ j ∈ range 1600, eqAtF p j * ShatB T h (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') *
          ShatB T h (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatB T h j c)

theorem batch_eqB (c p : List F) (hp : p.length = 11) (beta : F) :
    TkB T h c 0 p + beta * (TkB T h c 1 p + beta * TkB T h c 2 p) =
      claimSumB T h c (linearTransposeF (batchWF p beta)) := by
  have h0 : TkB T h c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatB T h j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkB T h c 0 p + beta * (TkB T h c 1 p + beta * TkB T h c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatB T h j c := by
    rw [h0, TkB_shift T h c p (show 1 + 4 = 5 from rfl),
      TkB_shift T h c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatB T h j c =
      ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) := by
    simp only [ShatB, Shat0B, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumB]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (transpose_bitsF _ _)

end LayerVars

/-- The claim's sum after the round: `FPB` at `[]` plus `iota` over the 8 segments. -/
theorem claimSumB_round_d3 (T : States) (step h : ℕ) (point w : List F)
    (hpt : point.length = h + 3) :
    claimSumB (afterRoundB_d3 T step) h point w =
      FPB T h w point [] +
        ∑ m ∈ range 8, eqAtF (point.drop h) m * iotaWF (layerRCB_d3 step m) w := by
  have hb : ∀ z j, (bitF (afterRoundB_d3 T step (z / 2 ^ h) (z % 2 ^ h) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) +
        bitF (iotaB (layerRCB_d3 step (z / 2 ^ h)) j) := by
    intro z j
    rw [afterRoundB_d3, roundB, bitF_xor]
  rw [claimSumB, FPB_nil, ← sum_segmentB hpt (fun m ↦ iotaWF (layerRCB_d3 step m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hb, mul_add]

end FieldAlg

/-! ## Checks at `E2` and the first claim -/

theorem claimTrueB_of_iota_d3 (T : States) (step h : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = h + 3)
    (hv : claim.value + iotaSB_d3 h step claim = FPB T h claim.weights claim.point []) :
    ClaimTrueB (afterRoundB_d3 T step) h claim := by
  rw [ClaimTrueB, claimSumB_round_d3 T step h _ _ hpt, ← iota_eqSB_d3 h step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

theorem final_checkBN (T : States) (h : ℕ) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkB T h c 0 L ∧ t.getD 1 0 = TkB T h c 1 L ∧
      t.getD 2 0 = TkB T h c 2 L)
    (hc : dotF ((eqKernelF L).take Lvm.keccakBits) w *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiB T h w c L := by
  rw [one_mul, ← hc, dot_weightsF w L hL hw, ht.1, ht.2.1, ht.2.2, phiB]

/-- The unpacked first claim for `D = 3, S = 8`: committed middle states (`0..6`) plus segment 7's output. -/
def firstClaimB_d3 {F : Type} [Field F] [Algebra K F] (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, firstWeightsF lanesPt⟩

theorem firstClaimB_shape_d3 {h : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 3) :
    ClaimShapeB h (firstClaimB_d3 inst segment lanesPt output committed) := by
  simp only [ClaimShapeB, firstClaimB_d3]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum_d3 {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List F}
    (hi : inst.length = h) (hl : lanesPt.length = 5) (output : List F) (committed : F) :
    claimSumB (statesOfB_d3 I 0) h
        (firstClaimB_d3 inst segment lanesPt output committed).point
        (firstClaimB_d3 inst segment lanesPt output committed).weights =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I m 3 x) l) := by
  simp only [firstClaimB_d3, claimSumB]
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ x ∈ range (2 ^ h),
      eqAtF (inst ++ segment) (2 ^ h * m + x) *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (statesOfB_d3 I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateB_d3 I m 3 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    rw [eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (statesOfB_d3 I 0 m x j) =
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateB_d3 I m 3 x) l) := by
      exact sum_firstWeightsK hl (segStateB_d3 I m 3 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

end Lvm6.KB
