import Lvm6KPackLayer
import Lvm6KStmt
import Lvm6KHead

section
-- Lvm6KMultiLayer
section
-- Lvm6KMultiShape
-- Multi-segment (D = 3, S = 8 = 2^3, segBits = 3, slotBits = 8, unpacked packBits = 0) Keccak GKR
-- layer algebra for Shape B. Purely Shape-B-local (zero changes to P17 / core modules). Mirrors
-- `LvmE2VGkrLayer` with 8 segments (`2 ^ (h + 3)` instance-segment pairs), 3 rounds per segment,
-- and zero RMFE packing (kappa = 1, no product polynomial).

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
theorem claimTrueB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 3) (h : ℕ) (c : KClaim F) :
    ClaimTrueB (statesOfB I d) h c ↔ ClaimTrueB (afterRoundB (statesOfB I (d + 1)) d) h c := by
  unfold ClaimTrueB
  rw [claimSumB_congr h (fun m x j hm hj ↦ statesOfB_round I hd m x j hm hj)]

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
def iotaGB (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  sumF ((List.range 8).map fun segment ↦
    segments.getD segment 0 * rc (Lvm.keccakRC.getD (3 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F`. -/
def iotaSB (h step : ℕ) (claim : KClaim F) : F :=
  iotaGB h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSB (h step : ℕ) (claim : KClaim F) (hpt : claim.point.length = h + 3) :
    iotaSB h step claim =
      ∑ m ∈ range 8, eqAtF (claim.point.drop h) m * iotaWF (layerRCB step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold iotaSB iotaGB
  dsimp only
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCB, keccakRC_eqV]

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
theorem claimSumB_round (T : States) (step h : ℕ) (point w : List F)
    (hpt : point.length = h + 3) :
    claimSumB (afterRoundB T step) h point w =
      FPB T h w point [] +
        ∑ m ∈ range 8, eqAtF (point.drop h) m * iotaWF (layerRCB step m) w := by
  have hb : ∀ z j, (bitF (afterRoundB T step (z / 2 ^ h) (z % 2 ^ h) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) +
        bitF (iotaB (layerRCB step (z / 2 ^ h)) j) := by
    intro z j
    rw [afterRoundB, roundB, bitF_xor]
  rw [claimSumB, FPB_nil, ← sum_segmentB hpt (fun m ↦ iotaWF (layerRCB step m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hb, mul_add]

end FieldAlg

/-! ## Checks at `E2` and the first claim -/

theorem claimTrueB_of_iota (T : States) (step h : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = h + 3)
    (hv : claim.value + iotaSB h step claim = FPB T h claim.weights claim.point []) :
    ClaimTrueB (afterRoundB T step) h claim := by
  rw [ClaimTrueB, claimSumB_round T step h _ _ hpt, ← iota_eqSB h step claim hpt, ← hv, add_assoc,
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
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment lanesPt output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, firstWeightsF lanesPt⟩

theorem firstClaimB_shape {h : ℕ} {inst segment lanesPt output : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 3) :
    ClaimShapeB h (firstClaimB inst segment lanesPt output committed) := by
  simp only [ClaimShapeB, firstClaimB]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment lanesPt : List F}
    (hi : inst.length = h) (hl : lanesPt.length = 5) (output : List F) (committed : F) :
    claimSumB (statesOfB I 0) h
        (firstClaimB inst segment lanesPt output committed).point
        (firstClaimB inst segment lanesPt output committed).weights =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) := by
  simp only [firstClaimB, claimSumB]
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ x ∈ range (2 ^ h),
      eqAtF (inst ++ segment) (2 ^ h * m + x) *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateB I m 3 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    rw [eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (statesOfB I 0 m x j) =
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (segStateB I m 3 x) l) := by
      exact sum_firstWeightsK hl (segStateB I m 3 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

end Lvm6.KB

end

-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B. Purely Shape-B-local twin of `Lvm6KLayer` for `ClaimShapeB` (`point.length = h + 3`),
-- 3 layers, and zero RMFE packing.

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

/-- Unpacked normalized multi-segment layer tail: `t`, the final check (`κ = 1`), `β`, next claim. -/
def layerTailB (claim : KClaim E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    linearTransposeF (batchWF lv.1 beta)⟩

/-- One unpacked normalized multi-segment (`D = 3, S = 8`, `packBits = 0`) layer at `h` instance bits. -/
def layer6Multi (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailB claim vp.2 lv

/-- The multi-segment layers `steps`, in order. -/
def layers6Multi (h : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6Multi h step claim >>= fun c ↦ layers6Multi h steps c

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- Tail of an unpacked normalized multi-segment layer at `E2` (`point.length = h + 3`). -/
noncomputable def tailSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (point : List E2) (hpoint : point.length = h + 3) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailB claim point res2)
      (Doomed C (fun q ↦ res2.2 = 1 * phiB (Tq q) h claim.weights point res2.1 ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun hh ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        1 * phiB (Tq q) h claim.weights point res2.1 ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkB (Tq q) h point 0 res2.1 ∧
        t.getD 1 0 = TkB (Tq q) h point 1 res2.1 ∧
        t.getD 2 0 = TkB (Tq q) h point 2 res2.1) ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkBN (Tq q) h claim.weights point res2.1 res2.2 t hres2
          hshape.2 ht hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkB (Tq q) h point 0 res2.1 + b * (TkB (Tq q) h point 1 res2.1 +
            b * TkB (Tq q) h point 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), [], point,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqB (Tq q) h point res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- One unpacked normalized multi-segment layer in the doom calculus. -/
noncomputable def layerSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6Multi h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) step h claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXB_plainFamily h claim.weights Tq res.2 1) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXB_nil, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres, one_mul], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 11 then
      (tailSpecMulti hst hcard R Tq h claim hshape res.2 hres res2 hres2 hβ).mono
        (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXB_full _ _ _ _ _ _ hres2], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl
    le_rfl

open Classical in
/-- The 3 unpacked multi-segment layers from depth `d` (`d + n + 1 = 3`). -/
noncomputable def layersSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = 3 → (claim : KClaim E2) → ClaimShapeB h claim →
      Spec (layers6Multi h (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) d) h claim ∧ R q))
        (fun c hh ↦ ClaimShapeB h c ∧
          Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h c ∧ R q) hh) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpecMulti (T := T) hst hcard R (fun q ↦ statesOfB (Iq q) (d + 1)) d h claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h c ∧ R q) hh) c).mono
      (fun _ h' ↦ by rw [show d + 1 = 3 by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpecMulti (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) (d + 1)) d h claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeB h c then
      (layersSpecMulti hst hcard R Iq h hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.KB

end

-- Unpacked multi-segment (D = 3, S = 8, slotBits = 8, packBits = 0) Keccak reduction head (`kHead6Multi`)
-- in the doom calculus. Start group `G(4) D(7)` (3 segment + 5 lane coords), committed middle-states scalar
-- `c_st`, 3 unpacked layers, and the 8-round middle-state opening on committed slots `25 * (m + 1) + l`.

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Multi-segment start mismatch table (`8 × 25` in a `2^8` cube) -/

section StartB

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

/-- Segment 7's 3-round output matches the claimed output lanes at `inst`. -/
def outClaimsTrueMidB (I : ℕ → ℕ → KeccakState) (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB I 7 3 x) l) = output.getD l 0

/-- Each segment `m < 7`'s 3-round output agrees with segment `m + 1`'s committed input at `inst`. -/
def midAgreeB (I : ℕ → ℕ → KeccakState) (inst : List F) : Prop :=
  ∀ m < 7, ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- `committed` equals the segment-and-lane-weighted sum of committed middle states `I 1 .. I 7`. -/
def OpenTrueB (I : ℕ → ℕ → KeccakState) (inst segment lanesPt : List F) (committed : F) : Prop :=
  committed = ∑ m ∈ range 7, eqAtF segment m *
    ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- The 200 segment-output mismatches, indexed by `u = m + 8 * l` (`m < 8, l < 25`) in `2^8`. -/
def startDeltaB (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if u / 8 < 25 then
    stepMleK h inst (fun x ↦ laneWord (segStateB I (u % 8) 3 x) (u / 8)) +
      (if u % 8 = 7 then output.getD (u / 8) 0
        else stepMleK h inst (fun x ↦ laneWord (I (u % 8 + 1) x) (u / 8)))
  else 0

theorem claims_of_zeroOnB (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaB h I inst output) [] 8) :
    outClaimsTrueMidB h I inst output ∧ midAgreeB h I inst := by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have := hz (7 + 8 * l) (by omega)
    have e1 : (7 + 8 * l) / 8 = l := by omega
    have e2 : (7 + 8 * l) % 8 = 7 := by omega
    rw [startDeltaB, e1, e2, if_pos hl, if_pos rfl] at this
    exact addF_eq_zero_iff.1 this
  · have := hz (m + 8 * l) (by omega)
    have e1 : (m + 8 * l) / 8 = l := by omega
    have e2 : (m + 8 * l) % 8 = m := by omega
    rw [startDeltaB, e1, e2, if_pos hl, if_neg (by omega)] at this
    exact addF_eq_zero_iff.1 this

theorem zeroOn_of_firstB (I : ℕ → ℕ → KeccakState) {inst segment lanesPt output : List F}
    (hi : inst.length = h) (hs : segment.length = 3) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : F)
    (hopen : OpenTrueB h I inst segment lanesPt committed)
    (htrue : ClaimTrueB (statesOfB I 0) h
      (firstClaimB inst segment lanesPt output committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ lanesPt) 8 := by
  rw [zeroOnF_full _ (by simp [hs, hl])]
  rw [ClaimTrueB, firstClaimB_sum h I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernelF segment).getD 7 0 = eqAtF segment 7 := by
    rw [eqKernelF_getD, hs]; simp
  change committed + (eqKernelF segment).getD 7 0 *
    dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 8), eqAtF (segment ++ lanesPt) w *
        startDeltaB h I inst output w =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 32, eqAtF lanesPt l *
        startDeltaB h I inst output (8 * l + m) := by
    rw [show 2 ^ 8 = 32 * 8 from rfl, sum_range_mulK 32 8, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (8 * l + m) / 8 = l := by omega
    rw [eqAtF_append, hs, eqAtF_mod segment, hs, show (2 : ℕ) ^ 3 = 8 from rfl, e1,
      show (8 * l + m) % 8 = m by omega]
    ring
  have hzero : ∀ m < 8, ∑ x ∈ range 7, eqAtF lanesPt (25 + x) *
      startDeltaB h I inst output (8 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDeltaB, if_neg (by omega), mul_zero]
  have hm_lt : ∀ m < 7, ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (8 * l + m) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l) := by
    intro m hm
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero m (by omega), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB, show (8 * l + m) / 8 = l by omega, show (8 * l + m) % 8 = m by omega,
      if_pos hl'', if_neg (by omega), mul_add]
  have hm7 : ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (8 * l + 7) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I 7 3 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 7 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB, show (8 * l + 7) / 8 = l by omega, show (8 * l + 7) % 8 = 7 by omega,
      if_pos hl'', if_pos rfl, mul_add]
  have hsum7 : ∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (8 * l + m) =
      (∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l)) +
      (∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm), mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 7), hsum7, hm7]
  rw [Finset.sum_range_succ (n := 7)] at htrue
  linear_combination (-1 : F) * htrue + (-1 : F) * hopen +
    (CharTwo.two_eq_zero (R := F)) * (eqAtF segment 7 *
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 + committed)

end StartB

/-! ## The 8-slot-bit middle-state opening (`25 ≤ o < 200`) -/

/-- Closed-form middle-state weight at slot point `ϱ`:
`Σ_{m < 7} eq(rseg, m) · Σ_{l < 25} eq(ϱ, 25*(m+1) + l) · eq(rlane, l)`. -/
def midWtB (rseg rlane ϱ : List E2) : E2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

/-- Slice-0 weight of slot `o < 256` for the 7 committed middle states (`25 ≤ o < 200`). -/
def wmFB (rseg rlane : List E2) (o : ℕ) : E2 :=
  if 25 ≤ o ∧ o < 200 then eqAtF rseg (o / 25 - 1) * eqAtF rlane (o % 25) else 0

/-- Middle-state weights extended over the 8 slot bits. -/
def WmFB (rseg rlane pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * wmFB rseg rlane o

/-- Table slots at `inst`, extended over the 8 slot bits. -/
def QmFB (h : ℕ) (col : ℕ → K) (inst pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * stepMleK h inst (fun x ↦ col (x + 2 ^ h * o))

/-- The 8-round middle-state opening sumcheck family. -/
def FmFB (h : ℕ) (col : ℕ → K) (inst rseg rlane acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ WmFB rseg rlane pt * QmFB h col inst pt) 8 acc

theorem FmFB_plain {β : Type} (h : ℕ) (col : β → ℕ → K) (inst rseg rlane : List E2) :
    PlainFamilyF (fun q acc ↦ FmFB h (col q) inst rseg rlane acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ WmFB rseg rlane pt * QmFB h (col q) inst pt) 8
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- Summing over the 256 slots a function supported on `[25, 200)`. -/
theorem sum_mid_slotsB (f : ℕ → E2) :
    ∑ o ∈ range (2 ^ 8), (if 25 ≤ o ∧ o < 200 then f o else 0) =
      ∑ m ∈ range 7, ∑ l ∈ range 25, f (25 * (m + 1) + l) := by
  rw [show 2 ^ 8 = 25 + (7 * 25 + 56) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ o ∈ range 25, (if 25 ≤ o ∧ o < 200 then f o else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by rw [if_neg (by have := Finset.mem_range.1 ho; omega)]
  have h3 : ∑ o ∈ range 56, (if 25 ≤ 25 + (7 * 25 + o) ∧ 25 + (7 * 25 + o) < 200 then
      f (25 + (7 * 25 + o)) else 0) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ by rw [if_neg (by omega)]
  rw [h1, h3, zero_add, add_zero, sum_range_mulK 7 25]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hl' := Finset.mem_range.1 hl
  rw [if_pos (by omega), show 25 + (25 * m + l) = 25 * (m + 1) + l by omega]

theorem FmFB_nil (h : ℕ) (col : ℕ → K) (inst rseg rlane : List E2) :
    FmFB h col inst rseg rlane [] =
      ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF rlane l *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l))) := by
  rw [FmFB, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), WmFB rseg rlane (bitsF u 8) * QmFB h col inst (bitsF u 8) =
      (if 25 ≤ u ∧ u < 200 then eqAtF rseg (u / 25 - 1) * eqAtF rlane (u % 25) *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * u)) else 0) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [WmFB, QmFB, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', wmFB]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hu, sum_mid_slotsB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]
  ring

theorem WmFB_eq (rseg rlane pt : List E2) : WmFB rseg rlane pt = midWtB rseg rlane pt := by
  rw [WmFB, midWtB]
  have h : ∀ o, eqAtF pt o * wmFB rseg rlane o =
      if 25 ≤ o ∧ o < 200 then eqAtF rseg (o / 25 - 1) * (eqAtF pt o * eqAtF rlane (o % 25)) else 0 := by
    intro o; rw [wmFB]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun o _ ↦ h o, sum_mid_slotsB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]

theorem QmFB_full {h : ℕ} (col : ℕ → K) {inst pt : List E2} (ha : inst.length = h)
    (hpt : pt.length = 8) : QmFB h col inst pt = stepMleK (h + 8) (inst ++ pt) col := by
  rw [stepMleK, ← hpt, col_splitF ha, QmFB, hpt]
  rfl

/-! ## The unpacked multi-segment head program and doom-calculus spec -/

/-- Unpacked multi-segment (`D = 3, S = 8`) reduction head: `G(4) D(7)` -> `(rseg, rlane)`, `c_st`,
3 unpacked layers, 8 slot rounds, `c_out`, check with `midWtB`. -/
def kHead6Multi (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 7 >>= fun sl ↦
  e2Read >>= fun cst ↦
  layers6Multi h (List.range 3)
    (firstClaimB inst (sl.take 3) (sl.drop 3) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB (sl.take 3) (sl.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

def kHead6MultiFlat (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 7 >>= fun sl ↦
  VerifierProgram.readScalar >>= fun c ↦
  layers6Multi h (List.range' 0 (2 + 1))
    (firstClaimB inst (sl.take 3) (sl.drop 3) output (e2OfE c)) >>= fun claim ↦
  sumcheckE2 gC2 (e2OfE c) 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB (sl.take 3) (sl.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, e2OfE c, claim, om.1, cout⟩

theorem kHead6Multi_flat (h : ℕ) (inst output : List E2) :
    kHead6Multi h inst output = kHead6MultiFlat h inst output := by
  have heq : List.range 3 = List.range' 0 (2 + 1) := by rw [List.range_eq_range']
  simp only [kHead6Multi, kHead6MultiFlat, heq]
  rfl

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev HeadPostB (h : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (R : β → Prop)
    (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = 8 ∧ ClaimShapeB h out.claim ∧ out.ϱm.length = 8 ∧
    Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 3) h out.claim ∧
      stepMleK (h + 8) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
/-- Unpacked multi-segment head spec (`kHead6Multi`). -/
noncomputable def headSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (h : ℕ)
    (hI : ∀ q m, m < 7 → ∀ x, ∀ l < 25,
      laneWord (I q (m + 1) x) l = col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst output : List E2} (hi : inst.length = h) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHead6Multi h inst output)
      (Doomed C (fun q ↦ outClaimsTrueMidB h (I q) inst output ∧
        midAgreeB h (I q) inst ∧ R q))
      (HeadPostB (C := C) h I col R inst) εS 0 T :=
  Spec.congr (kHead6Multi_flat h inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDeltaB h (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 7 (ZeroAliveF δ R 8) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 8 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOnB h (I q) inst output hz
      exact ⟨h1, h2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = 8 then
    have hs : (sl.take 3).length = 3 := by simp [hsl]
    have hl : (sl.drop 3).length = 5 := by simp [hsl]
    ((doomRead (T := 0) hst (fun q ↦ ZeroAliveF δ R 8 sl q) zero_le).mono (fun _ hd ↦ hd.2)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMulti (T := 0) hst hcard
        (fun q ↦ OpenTrueB h (I q) inst (sl.take 3) (sl.drop 3) (e2OfE c) ∧ R q)
        I h errG_c2' 2 0 rfl _ (firstClaimB_shape (e2OfE c) hi hs)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
        ⟨hsl.le, by
          have := zeroOn_of_firstB h (I q) hi hs hl ho _ hop hct
          rwa [List.take_append_drop] at this, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShapeB h claim then
      let R' : β → Prop := fun q ↦ ClaimTrueB (statesOfB (I q) 3) h claim ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R' (FmFB_plain h col inst (sl.take 3) (sl.drop 3))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] (e2OfE c)
          (by simp)).mono
        (fun _ (hd : ClaimShapeB h claim ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            have hsum : ∀ m ∈ range 7, ∑ l ∈ range 25, eqAtF (sl.drop 3) l *
                stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l ∈ range 25, eqAtF (sl.drop 3) l *
                stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            rw [OpenTrueB, hv, FmFB_nil]
            exact Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (hsum m hm), hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = 8 then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmFB h (col q) inst (sl.take 3) (sl.drop 3)
            ([] ++ om.1) ∧ R' q))
          (Post := fun _ hh ↦ Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 3) h claim ∧
            stepMleK (h + 8) (inst ++ om.1) (col q) = cout ∧ R q) hh)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmFB, cubeSumF_full _ hom, ← hcheck, WmFB_eq,
              QmFB_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostB (C := C) h I col R inst)
          (⟨sl, e2OfE c, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-! ## The unpacked multi-segment sponge programs -/

/-- Closed-form sponge input-end weight of slice `z` at slot point `ϱs` (slots `25*m + l`, `m < 8`). -/
def spWtB {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- Unpacked multi-segment sponge input end (`8` plain slot rounds, 64 slices). -/
def spongeEnd6Multi (h : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (∑ z ∈ range 64,
    spWtB (claim.point.drop h) claim.weights lv.1 z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, s⟩

/-- Unpacked multi-segment sponge core (`D = 3, S = 8`, `packBits = 0`). -/
def spongeCore6Multi (h : ℕ) (inst output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6Multi h inst output >>= fun hd ↦ spongeEnd6Multi h hd.claim >>= fun en ↦ pure (hd, en)

/-- Unpacked multi-segment sponge caller (`h` instance coords, 25 scalars, `D = 3, S = 8` core). -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCore6Multi h r v >>= fun res ↦
  pure (r, v, res)

theorem spCaller6Multi_eq (m : ℕ) :
    spCaller6Multi (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCore6Multi (m + 1) r v >>= fun res ↦ pure (r, v, res)) := rfl

end Lvm6.KB
