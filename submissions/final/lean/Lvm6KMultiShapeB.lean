-- Multi-segment (D = 3, S = 8 = 2^3, segBits = 3, slotBits = 8, unpacked packBits = 0) Keccak GKR
-- layer algebra for Shape B, with 9-round `(z, y)` row-local sumcheck (`080`) on all 3 layers and
-- Layer-0 `firstWArr` pure-`eq` Gruen (`115`/`118`, `sl = (r_seg:3, r_x:3, r_y:3)`).
import Lvm6KPackLayer
import Lvm6KStmt
import LvmFieldKCorrect

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round sbit_lane laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset
open scoped ENNReal

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Multi-segment shape constants (`D = 3, S = 8`, 9-round `(z, y)` + Layer-0 Gruen) -/

/-- Grind for the 9-coordinate `(r_seg:3, r_x:3, r_y:3)` start group (`G(4) D(8)`, `9/2^132 ≤ 25/2^133`). -/
abbrev gSegB : ℕ := 4

/-- Grind for the degree-4 5-column batch challenge `β` (`4/2^131 = 16/2^133 ≤ 25/2^133 = εS`). -/
abbrev gC4 : ℕ := 3

theorem errG_c4 : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + 0 ≤ Lvm.ASM.εS :=
  errG_le_εS (by unfold grpEps epsS; norm_num)

theorem errG_c4' : errG gC4 4 + 0 ≤ Lvm.ASM.εS := by
  have := errG_c4
  rwa [Nat.cast_one, one_mul] at this

/-! ## Exact `GF(2^64)` pure-`eq` factorization of `x^z` (`z < 64`) -/

/-- `C_pow = ∏_{m=0}^5 (1 + x^{2^m}) = 0xFFFFFFFFFFFFFFFF ∈ GF(2^64)`. -/
def cPowFK : Lvm.FK := ⟨0xffffffffffffffff⟩

/-- `C_pow⁻¹ = 0x1d3a74e9d3a74e9c ∈ GF(2^64)`. -/
def cPowInvFK : Lvm.FK := ⟨0x1d3a74e9d3a74e9c⟩

/-- `ρ_m = x^{2^m} / (1 + x^{2^m}) ∈ GF(2^64)` for `m = 0..5`. -/
def rhoPowFK : List Lvm.FK :=
  [⟨0xfffffffffffffff7⟩, ⟨0x5555555555555553⟩, ⟨0xbbbbbbbbbbbbbbb5⟩,
   ⟨0xf4f4f4f4f4f4f4fc⟩, ⟨0x53a753a753a753a1⟩, ⟨0xba74e9d3ba74e9dd⟩]

/-- Multilinear `eq` evaluated in `Lvm.FK` for kernel verification. -/
def eqAtFK : List Lvm.FK → ℕ → Lvm.FK
  | [], _ => 1
  | r :: rs, idx => (if idx % 2 = 1 then r else 1 + r) * eqAtFK rs (idx / 2)

theorem cPowFK_mul_inv : cPowFK * cPowInvFK = 1 := by decide +kernel

theorem cPowFK_mul_eqAtFK : ∀ z : Fin 64,
    cPowFK * eqAtFK rhoPowFK z.val = ⟨UInt64.ofNat (2 ^ z.val)⟩ := by decide +kernel

/-- `C_pow` lifted to any `K`-algebra field `F`. -/
def cPowF {F : Type} [Field F] [Algebra K F] : F := kF (Lvm.FK.toBF64 cPowFK)

/-- `C_pow⁻¹` lifted to any `K`-algebra field `F`. -/
def cPowInvF {F : Type} [Field F] [Algebra K F] : F := kF (Lvm.FK.toBF64 cPowInvFK)

/-- `ρ` lifted to any `K`-algebra field `F` (`length = 6`). -/
def rhoPowF {F : Type} [Field F] [Algebra K F] : List F :=
  rhoPowFK.map fun x ↦ kF (Lvm.FK.toBF64 x)

theorem rhoPowF_length {F : Type} [Field F] [Algebra K F] : (rhoPowF (F := F)).length = 6 := rfl

theorem cPowF_mul_inv {F : Type} [Field F] [Algebra K F] : (cPowF (F := F)) * cPowInvF = 1 := by
  unfold cPowF cPowInvF
  rw [← map_mul, ← Lvm.FK.toBF64_mul, cPowFK_mul_inv, Lvm.FK.toBF64_one, map_one]

private theorem map_eqAtFK {F : Type} [Field F] [Algebra K F] :
    ∀ (rs : List Lvm.FK) (idx : ℕ),
      (kF (Lvm.FK.toBF64 (eqAtFK rs idx)) : F) = eqAtF (rs.map fun x ↦ kF (Lvm.FK.toBF64 x)) idx
  | [], _ => by simp [eqAtFK, eqAtF_nil, Lvm.FK.toBF64_one]
  | r :: rs, idx => by
    simp only [eqAtFK, List.map_cons, eqAtF_succ, Lvm.FK.toBF64_mul, ← map_eqAtFK rs]
    show algebraMap K F _ = _
    rw [map_mul]
    congr 1
    split_ifs
    · rfl
    · simp [Lvm.FK.toBF64_add, Lvm.FK.toBF64_one]

theorem cPowF_mul_eqAtF {F : Type} [Field F] [Algebra K F] {z : ℕ} (hz : z < 64) :
    (cPowF (F := F)) * eqAtF rhoPowF z = nF (2 ^ z) := by
  have h := congrArg (fun x ↦ (kF (Lvm.FK.toBF64 x) : F)) (cPowFK_mul_eqAtFK ⟨z, hz⟩)
  have h1 : (kF (Lvm.FK.toBF64 (cPowFK * eqAtFK rhoPowFK z)) : F) = cPowF * eqAtF rhoPowF z := by
    rw [Lvm.FK.toBF64_mul]
    show algebraMap K F _ = _
    rw [map_mul]
    exact congrArg (cPowF * ·) (map_eqAtFK rhoPowFK z)
  exact h1.symm.trans h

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

/-! ## 9-round `(z, y)` row-local sumcheck (`080`) and Layer-0 9-round Gruen (`115`/`118`) -/

theorem sum320_bitsF {u : ℕ} (hu : u < 2 ^ 9) (f : ℕ → F) :
    ∑ y ∈ range 5, ∑ z ∈ range 64, eqAtF (bitsF u 9) (64 * y + z) * f (64 * y + z) =
      if u < 320 then f u else 0 := by
  rw [← sum_range_mulK 5 64 (fun v ↦ eqAtF (bitsF u 9) v * f v)]
  have h5 : 5 * 64 = 320 := rfl
  rw [h5]
  split_ifs with hlt
  · rw [Finset.sum_eq_single u]
    · rw [eqAtF_bitsF_lt hu (by omega), ite_eq_left rfl, one_mul]
    · intro v hv hne
      have hv' := Finset.mem_range.1 hv
      rw [eqAtF_bitsF_lt hu (by omega), ite_eq_right hne, zero_mul]
    · intro hn; exact absurd (Finset.mem_range.2 hlt) hn
  · refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv' := Finset.mem_range.1 hv
    rw [eqAtF_bitsF_lt hu (by omega), ite_eq_right (by omega), zero_mul]

omit [CharP F 2] in
theorem sum1600_xyz (G : ℕ → F) :
    ∑ j ∈ range 1600, G j =
      ∑ y ∈ range 5, ∑ z ∈ range 64, ∑ x ∈ range 5, G (64 * (x + 5 * y) + z) := by
  rw [show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64,
      show 25 = 5 * 5 from rfl, sum_range_mulK 5 5]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [add_comm (5 * y) x]

/-- Row-local `(z, y)` MLE of column `x < 5` before `chi` (`p.length = 9`). -/
noncomputable def TkB5 (c : List F) (x : ℕ) (p : List F) : F :=
  ∑ y ∈ range 5, ∑ z ∈ range 64, eqAtF p (64 * y + z) * ShatB T h (64 * (x + 5 * y) + z) c

/-- Row-local `(z, y)` MLE of weight column `x < 5` (`p.length = 9`). -/
def WtF5 (w : List F) (x : ℕ) (p : List F) : F :=
  ∑ y ∈ range 5, ∑ z ∈ range 64, eqAtF p (64 * y + z) * w.getD (64 * (x + 5 * y) + z) 0

/-- Keccak `chi` applied to 5 column values `b 0 .. b 4` at column `x < 5`. -/
def chi5 (b : ℕ → F) (x : ℕ) : F :=
  b x + (1 + b ((x + 1) % 5)) * b ((x + 2) % 5)

/-- Weighted `chi` sum across the 5 columns `x < 5`. -/
def chiSum5 (wx : ℕ → F) (b : List F) : F :=
  ∑ x ∈ range 5, wx x * chi5 (fun k ↦ b.getD k 0) x

/-- Linear coefficient of `b_0` in `chiSum5 wx [b_0, b_1, b_2, b_3, b_4]`. -/
def chi5Coeff0 (wx : ℕ → F) (b4 : List F) : F :=
  wx 0 + wx 3 * (1 + b4.getD 3 0) + wx 4 * b4.getD 0 0

/-- Non-`b_0` constant term in `chiSum5 wx [b_0, b_1, b_2, b_3, b_4]`. -/
def chi5Const0 (wx : ℕ → F) (b4 : List F) : F :=
  wx 0 * ((1 + b4.getD 0 0) * b4.getD 1 0) +
    wx 1 * (b4.getD 0 0 + (1 + b4.getD 1 0) * b4.getD 2 0) +
    wx 2 * (b4.getD 1 0 + (1 + b4.getD 2 0) * b4.getD 3 0) +
    wx 3 * b4.getD 2 0 + wx 4 * (b4.getD 3 0 + b4.getD 0 0)

/-- `080` linear `b_0` derivation from `(wx, fin, [b_1, b_2, b_3, b_4])`. -/
def b5Of (wx : ℕ → F) (fin : F) (b4 : List F) : List F :=
  [(fin + chi5Const0 wx b4) * (chi5Coeff0 wx b4)⁻¹,
    b4.getD 0 0, b4.getD 1 0, b4.getD 2 0, b4.getD 3 0]

/-- Degree-4 Horner batching of 5 column claims at `beta`. -/
def poly5Val (b : List F) (beta : F) : F :=
  b.getD 0 0 + beta * (b.getD 1 0 + beta * (b.getD 2 0 + beta * (b.getD 3 0 + beta * b.getD 4 0)))

/-- Layers 1–2 9-round `(z, y)` integrand (degree 3 in `(z, y)`). -/
noncomputable def phiB5 (c p : List F) : F :=
  ∑ x ∈ range 5, WtF5 w x p * chi5 (fun k ↦ TkB5 T h c k p) x

/-- Layers 1–2 9-round `(z, y)` plain sumcheck family. -/
noncomputable def FXB5 (c acc : List F) : F :=
  ∑ u ∈ range (2 ^ (9 - acc.length)), phiB5 T h w c (acc ++ bitsF u (9 - acc.length))

theorem TkB5_bitsF (c : List F) (x : ℕ) {u : ℕ} (hu : u < 2 ^ 9) :
    TkB5 T h c x (bitsF u 9) = if u < 320 then ShatB T h (64 * (x + 5 * (u / 64)) + u % 64) c else 0 := by
  unfold TkB5
  have h1 : ∀ y z, z < 64 → ShatB T h (64 * (x + 5 * y) + z) c =
      ShatB T h (64 * (x + 5 * ((64 * y + z) / 64)) + (64 * y + z) % 64) c := by
    intro y z hz; rw [show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z hz ↦ by rw [h1 y z (Finset.mem_range.1 hz)]]
  exact sum320_bitsF hu (fun v ↦ ShatB T h (64 * (x + 5 * (v / 64)) + v % 64) c)

theorem WtF5_bitsF (x : ℕ) {u : ℕ} (hu : u < 2 ^ 9) :
    WtF5 w x (bitsF u 9) = if u < 320 then w.getD (64 * (x + 5 * (u / 64)) + u % 64) 0 else 0 := by
  unfold WtF5
  have h1 : ∀ y z, z < 64 → w.getD (64 * (x + 5 * y) + z) 0 =
      w.getD (64 * (x + 5 * ((64 * y + z) / 64)) + (64 * y + z) % 64) 0 := by
    intro y z hz; rw [show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z hz ↦ by rw [h1 y z (Finset.mem_range.1 hz)]]
  exact sum320_bitsF hu (fun v ↦ w.getD (64 * (x + 5 * (v / 64)) + v % 64) 0)

omit [CharP F 2] in
theorem kAlong_xyz {x y z : ℕ} (hx : x < 5) (hz : z < 64) (k : ℕ) :
    kAlong (64 * (x + 5 * y) + z) k = 64 * ((x + k) % 5 + 5 * y) + z := by
  show LeanVM.Protocol.Verifier.keccakAlong (64 * (x + 5 * y) + z) k = _
  unfold LeanVM.Protocol.Verifier.keccakAlong
  have hdiv : (64 * (x + 5 * y) + z) / 64 = x + 5 * y := by omega
  have hmod : (64 * (x + 5 * y) + z) % 64 = z := by omega
  have hx' : (x + 5 * y) % 5 = x := by omega
  have hy' : (x + 5 * y) / 5 = y := by omega
  dsimp only
  rw [hdiv, hmod, hx', hy']

theorem FXB5_nil (c : List F) : FXB5 T h w c [] = gtB T h w c := by
  unfold FXB5
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ t ∈ range 192, phiB5 T h w c (bitsF (320 + t) 9) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [WtF5_bitsF w x (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtB, sum1600_xyz, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hz' := Finset.mem_range.1 hz
  have hu : 64 * y + z < 320 := by omega
  unfold phiB5
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [WtF5_bitsF w x (by omega), ite_eq_left hu, chi5,
      TkB5_bitsF T h c x (by omega), TkB5_bitsF T h c ((x + 1) % 5) (by omega),
      TkB5_bitsF T h c ((x + 2) % 5) (by omega),
      ite_eq_left hu, ite_eq_left hu, ite_eq_left hu,
      show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
      kAlong_xyz hx' hz' 1, kAlong_xyz hx' hz' 2]

omit [CharP F 2] in
theorem FXB5_full (c acc : List F) (ha : acc.length = 9) :
    FXB5 T h w c acc = phiB5 T h w c acc := by
  rw [FXB5, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
private theorem polyLEF_TkB5 (c : List F) (x : ℕ) (pre post : List F) :
    PolyLEF 1 fun t ↦ TkB5 T h c x (pre ++ t :: post) := by
  unfold TkB5
  refine PolyLEF.sum _ fun y _ ↦ PolyLEF.sum _ fun z _ ↦ ?_
  have h : (fun t ↦ eqAtF (pre ++ t :: post) (64 * y + z) * ShatB T h (64 * (x + 5 * y) + z) c) =
      (fun t ↦ ShatB T h (64 * (x + 5 * y) + z) c * eqAtF (pre ++ t :: post) (64 * y + z)) :=
    funext fun t ↦ mul_comm _ _
  rw [h]
  exact PolyLEF.const_mul (polyLEF_eqAtF pre post (64 * y + z)) _

omit [CharP F 2] in
private theorem polyLEF_WtF5 (x : ℕ) (pre post : List F) :
    PolyLEF 1 fun t ↦ WtF5 w x (pre ++ t :: post) := by
  unfold WtF5
  refine PolyLEF.sum _ fun y _ ↦ PolyLEF.sum _ fun z _ ↦ ?_
  have h : (fun t ↦ eqAtF (pre ++ t :: post) (64 * y + z) * w.getD (64 * (x + 5 * y) + z) 0) =
      (fun t ↦ w.getD (64 * (x + 5 * y) + z) 0 * eqAtF (pre ++ t :: post) (64 * y + z)) :=
    funext fun t ↦ mul_comm _ _
  rw [h]
  exact PolyLEF.const_mul (polyLEF_eqAtF pre post (64 * y + z)) _

omit [CharP F 2] in
theorem polyLEF_phiB5 (c pre post : List F) :
    PolyLEF 3 fun t ↦ phiB5 T h w c (pre ++ t :: post) := by
  unfold phiB5
  refine PolyLEF.sum _ fun x _ ↦ PolyLEF.mul (d := 1) (d' := 2) (polyLEF_WtF5 w x pre post) ?_
  unfold chi5
  refine PolyLEF.add ((polyLEF_TkB5 T h c x pre post).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_TkB5 T h c _ pre post))
    (polyLEF_TkB5 T h c _ pre post)

omit [CharP F 2] in
theorem FXB5_plainFamily {β : Type} (Tq : β → States) (c : List F) :
    PlainFamilyF (fun q acc ↦ FXB5 (Tq q) h w c acc) 3 9 := by
  intro q acc hacc
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ t, FXB5 (Tq q) h w c (acc ++ [t]) =
        ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          phiB5 (Tq q) h w c (acc ++ t :: bitsF u (9 - (acc.length + 1))) := by
      intro t
      simp only [FXB5, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun t ↦ ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      phiB5 (Tq q) h w c (acc ++ t :: bitsF u (9 - (acc.length + 1)))) ?_ fun t ↦ (e t).symm
    exact PolyLEF.sum _ fun u _ ↦ polyLEF_phiB5 (Tq q) h w c acc _
  · simp only [FXB5, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-! ## Layer-0 9-round `(z, y)` Gruen family (`firstWeightsXYF`, `FXB0`) -/

/-- Layer-0 position weights indexed by `(r_x:3, r_y:3)`:
lane `l = x + 5*y` gets `eq(r_x, x) · eq(r_y, y) · x^z`. -/
def firstWeightsXYF {F : Type} [Field F] [Algebra K F] (rx ry : List F) : List F :=
  (List.range keccakBits).map fun j ↦
    eqAtF rx ((j / 64) % 5) * eqAtF ry ((j / 64) / 5) * nF (2 ^ (j % 64))

omit [CharP F 2] in
theorem sum_firstWeightsXYK {F : Type} [Field F] [Algebra K F] (rx ry : List F) (a : KeccakState) :
    ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 * bitF (sbit a j) =
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * kF (laneWord a l) := by
  rw [show 1600 = 25 * 64 from rfl, sum_range_mulK]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [laneWord, kF_ofLaneK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hj : 64 * l + z < 1600 := by omega
  rw [firstWeightsXYF, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some,
    show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega, sbit_lane a l hz']
  ring

/-- Layer-0 9-round `(z, y)` Gruen inner integrand (degree 2 in `(z, y)`). -/
noncomputable def phiB0 (rx c p : List F) : F :=
  ∑ x ∈ range 5, eqAtF rx x * chi5 (fun k ↦ TkB5 T h c k p) x

/-- Layer-0 9-round `(z, y)` Gruen equality family at `r = rhoPowF ++ ry`. -/
noncomputable def FXB0 [Algebra K F] (rx c ry acc : List F) : F :=
  ∑ u ∈ range (2 ^ (9 - acc.length)),
    eqAtF ((rhoPowF ++ ry).drop acc.length) u * phiB0 T h rx c (acc ++ bitsF u (9 - acc.length))

theorem FXB0_nil [Algebra K F] (rx c ry : List F) :
    cPowF * FXB0 T h rx c ry [] = gtB T h (firstWeightsXYF rx ry) c := by
  unfold FXB0
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append]
  rw [show 2 ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ t ∈ range 192,
      eqAtF (rhoPowF ++ ry) (320 + t) * phiB0 T h rx c (bitsF (320 + t) 9) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    have hphi : phiB0 T h rx c (bitsF (320 + t) 9) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [chi5, TkB5_bitsF T h c x (by omega), TkB5_bitsF T h c _ (by omega),
          TkB5_bitsF T h c _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      ring
    rw [hphi, mul_zero]
  rw [hrest, add_zero, Finset.mul_sum, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64,
      gtB, sum1600_xyz]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hy' := Finset.mem_range.1 hy
  have hz' := Finset.mem_range.1 hz
  have hu : 64 * y + z < 320 := by omega
  unfold phiB0
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  have hj : 64 * (x + 5 * y) + z < 1600 := by omega
  have hwt : (firstWeightsXYF rx ry).getD (64 * (x + 5 * y) + z) 0 =
      cPowF * eqAtF (rhoPowF ++ ry) (64 * y + z) * eqAtF rx x := by
    rw [firstWeightsXYF, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by simpa [keccakBits] using hj)]
    simp only [Option.map_some, Option.getD_some,
      show (64 * (x + 5 * y) + z) / 64 = x + 5 * y by omega,
      show (64 * (x + 5 * y) + z) % 64 = z by omega,
      show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]
    rw [eqAtF_append, rhoPowF_length, show 2 ^ 6 = 64 from rfl,
        show (64 * y + z) / 64 = y by omega, eqAtF_mod rhoPowF, rhoPowF_length,
        show 2 ^ 6 = 64 from rfl, show (64 * y + z) % 64 = z by omega,
        ← cPowF_mul_eqAtF hz']
    ring
  rw [hwt, chi5, TkB5_bitsF T h c x (by omega), TkB5_bitsF T h c ((x + 1) % 5) (by omega),
      TkB5_bitsF T h c ((x + 2) % 5) (by omega), ite_eq_left hu, ite_eq_left hu, ite_eq_left hu,
      show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
      kAlong_xyz hx' hz' 1, kAlong_xyz hx' hz' 2]
  ring

theorem FXB0_nil_inv [Algebra K F] (rx c ry : List F) :
    FXB0 T h rx c ry [] = gtB T h (firstWeightsXYF rx ry) c * cPowInvF := by
  rw [← FXB0_nil T h rx c ry]
  calc FXB0 T h rx c ry [] = 1 * FXB0 T h rx c ry [] := (one_mul _).symm
    _ = (cPowF * cPowInvF) * FXB0 T h rx c ry [] := by rw [cPowF_mul_inv]
    _ = cPowF * FXB0 T h rx c ry [] * cPowInvF := by ring

omit [CharP F 2] in
theorem FXB0_full [Algebra K F] (rx c ry acc : List F) (hry : ry.length = 3) (ha : acc.length = 9) :
    FXB0 T h rx c ry acc = phiB0 T h rx c acc := by
  rw [FXB0, ha, Nat.sub_self, List.drop_eq_nil_of_le (by simp [rhoPowF_length, hry])]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiB0 (rx c pre post : List F) :
    PolyLEF 2 fun t ↦ phiB0 T h rx c (pre ++ t :: post) := by
  unfold phiB0
  refine PolyLEF.sum _ fun x _ ↦ PolyLEF.const_mul ?_ _
  unfold chi5
  refine PolyLEF.add ((polyLEF_TkB5 T h c x pre post).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_TkB5 T h c _ pre post))
    (polyLEF_TkB5 T h c _ pre post)

omit [CharP F 2] in
theorem FXB0_eqFamily {β : Type} [Algebra K F] (Tq : β → States) (rx c ry : List F)
    (hry : ry.length = 3) :
    EqFamilyF (fun q acc ↦ FXB0 (Tq q) h rx c ry acc) (rhoPowF ++ ry) 2 := by
  intro q acc hacc
  have hrlen : (rhoPowF (F := F) ++ ry).length = 9 := by simp [rhoPowF_length, hry]
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  have hdrop : (rhoPowF ++ ry).drop acc.length =
      (rhoPowF ++ ry)[acc.length] :: (rhoPowF ++ ry).drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ t, FXB0 (Tq q) h rx c ry (acc ++ [t]) =
        ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          eqAtF ((rhoPowF ++ ry).drop (acc.length + 1)) u *
            phiB0 (Tq q) h rx c (acc ++ t :: bitsF u (9 - (acc.length + 1))) := by
      intro t
      simp only [FXB0, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun t ↦ ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      eqAtF ((rhoPowF ++ ry).drop (acc.length + 1)) u *
        phiB0 (Tq q) h rx c (acc ++ t :: bitsF u (9 - (acc.length + 1)))) ?_ fun t ↦ (e t).symm
    exact PolyLEF.sum _ fun u _ ↦ PolyLEF.const_mul (polyLEF_phiB0 (Tq q) h rx c acc _) _
  · simp only [FXB0, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * u % 2 = 0 := by omega
    have h2 : (2 * u + 1) % 2 = 1 := by omega
    have h3 : 2 * u / 2 = u := by omega
    have h4 : (2 * u + 1) / 2 = u := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## 5-column batching (`batchWF5`, `batch_eqB5`) -/

/-- Batched weights for the 5 columns `x = 0..4` at `(z, y)` point `p` (`p.length = 9`) and `β`. -/
def batchWF5 (p : List F) (beta : F) : List F :=
  (List.range 1600).map fun j ↦ eqAtF p (64 * ((j / 64) / 5) + j % 64) * beta ^ ((j / 64) % 5)

omit [CharP F 2] in
theorem batchWF5_length (p : List F) (beta : F) : (batchWF5 p beta).length = 1600 := by
  simp [batchWF5]

omit [CharP F 2] in
theorem batchWF5_getD (p : List F) (beta : F) {j : ℕ} (hj : j < 1600) :
    (batchWF5 p beta).getD j 0 = eqAtF p (64 * ((j / 64) / 5) + j % 64) * beta ^ ((j / 64) % 5) := by
  rw [batchWF5, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp

theorem batch_eqB5 (c p : List F) (beta : F) :
    poly5Val ((List.range 5).map fun x ↦ TkB5 T h c x p) beta =
      claimSumB T h c (linearTransposeF (batchWF5 p beta)) := by
  have hcomb : poly5Val ((List.range 5).map fun x ↦ TkB5 T h c x p) beta =
      ∑ j ∈ range 1600, (batchWF5 p beta).getD j 0 * ShatB T h j c := by
    rw [sum1600_xyz]
    have h1 : ∀ y ∈ range 5, ∀ z ∈ range 64, ∀ x ∈ range 5,
        (batchWF5 p beta).getD (64 * (x + 5 * y) + z) 0 * ShatB T h (64 * (x + 5 * y) + z) c =
        beta ^ x * (eqAtF p (64 * y + z) * ShatB T h (64 * (x + 5 * y) + z) c) := by
      intro y hy z hz x hx
      have hy' := Finset.mem_range.1 hy
      have hz' := Finset.mem_range.1 hz
      have hx' := Finset.mem_range.1 hx
      rw [batchWF5_getD p beta (by omega),
          show (64 * (x + 5 * y) + z) / 64 = x + 5 * y by omega,
          show (64 * (x + 5 * y) + z) % 64 = z by omega,
          show (x + 5 * y) / 5 = y by omega, show (x + 5 * y) % 5 = x by omega]
      ring
    rw [Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦
        Finset.sum_congr rfl fun x hx ↦ h1 y hy z hz x hx]
    have hswap : (∑ y ∈ range 5, ∑ z ∈ range 64, ∑ x ∈ range 5,
        beta ^ x * (eqAtF p (64 * y + z) * ShatB T h (64 * (x + 5 * y) + z) c)) =
        ∑ x ∈ range 5, beta ^ x * TkB5 T h c x p := by
      trans (∑ y ∈ range 5, ∑ x ∈ range 5, ∑ z ∈ range 64,
          beta ^ x * (eqAtF p (64 * y + z) * ShatB T h (64 * (x + 5 * y) + z) c))
      · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [TkB5, Finset.mul_sum]
    rw [hswap, poly5Val]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range, Option.map_some, Option.getD_some]
    norm_num
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF5 p beta).getD j 0 * ShatB T h j c =
      ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z *
        ∑ j ∈ range 1600, (batchWF5 p beta).getD j 0 * bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) := by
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

/-! ## Checks at `E2` and the first claim (`rx, ry` start coordinates) -/

theorem claimTrueB_of_iota (T : States) (step h : ℕ) (claim : KClaim E2)
    (hpt : claim.point.length = h + 3)
    (hv : claim.value + iotaSB h step claim = FPB T h claim.weights claim.point []) :
    ClaimTrueB (afterRoundB T step) h claim := by
  rw [ClaimTrueB, claimSumB_round T step h _ _ hpt, ← iota_eqSB h step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- Degree-4 `β` escape at `E2`: distinct 5-tuples give distinct degree-4 polynomials. -/
theorem poly5_escapeG {g : ℕ} (hg : g ≤ 64) {b a : List E2}
    (h : ¬ (∀ k < 5, b.getD k 0 = a.getD k 0)) :
    avgE (fun c ↦ indE (powOK g c ∧ poly5Val b (e2OfE c) = poly5Val a (e2OfE c))) ≤ errG g 4 := by
  open Polynomial in
  let p : E2[X] := C (b.getD 0 0) + C (b.getD 1 0) * X + C (b.getD 2 0) * X ^ 2 +
    C (b.getD 3 0) * X ^ 3 + C (b.getD 4 0) * X ^ 4
  let q : E2[X] := C (a.getD 0 0) + C (a.getD 1 0) * X + C (a.getD 2 0) * X ^ 2 +
    C (a.getD 3 0) * X ^ 3 + C (a.getD 4 0) * X ^ 4
  have hdeg : ∀ (l : List E2),
      (C (l.getD 0 0) + C (l.getD 1 0) * X + C (l.getD 2 0) * X ^ 2 +
        C (l.getD 3 0) * X ^ 3 + C (l.getD 4 0) * X ^ 4 : E2[X]).natDegree ≤ 4 := fun l ↦
    natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le
          (natDegree_add_le_of_degree_le
            ((natDegree_C _).trans_le (by norm_num))
            ((natDegree_C_mul_le _ _).trans (by simp)))
          ((natDegree_C_mul_le _ _).trans (by simp)))
        ((natDegree_C_mul_le _ _).trans (by simp)))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hne : p ≠ q := by
    intro he
    refine h fun k hk ↦ ?_
    interval_cases k
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa [p, q] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 1) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 2) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 3) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 4) he; simpa [p, q, coeff_X] using this
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hne (hdeg b) (hdeg a))
  simp only [p, q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  unfold poly5Val at hc
  linear_combination hc.2

/-- The unpacked first claim for `D = 3, S = 8` with `(r_x:3, r_y:3)` start coordinates. -/
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment rx ry output : List F)
    (committed : F) : KClaim F :=
  ⟨committed + (eqKernelF segment).getD 7 0 * output.getD 0 0,
    [], inst ++ segment, firstWeightsXYF rx ry⟩

theorem firstClaimB_shape {h : ℕ} {inst segment rx ry output : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 3) :
    ClaimShapeB h (firstClaimB inst segment rx ry output committed) := by
  simp only [ClaimShapeB, firstClaimB]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsXYF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (I : ℕ → ℕ → KeccakState) {inst segment rx ry : List F}
    (hi : inst.length = h) (output : List F) (committed : F) :
    claimSumB (statesOfB I 0) h
        (firstClaimB inst segment rx ry output committed).point
        (firstClaimB inst segment rx ry output committed).weights =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 25,
        (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) := by
  simp only [firstClaimB, claimSumB]
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ x ∈ range (2 ^ h),
      eqAtF (inst ++ segment) (2 ^ h * m + x) *
        ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
          bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          kF (laneWord (segStateB I m 3 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    rw [eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 * bitF (statesOfB I 0 m x j) =
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          kF (laneWord (segStateB I m 3 x) l) := by
      exact sum_firstWeightsXYK rx ry (segStateB I m 3 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

end Lvm6.KBB
