-- Multi-segment (D = 4, S = 6, segBits = 3, slotBits = 8, unpacked packBits = 0) Keccak GKR
-- layer algebra with `080` 9-round `(z, y)` local sumcheck (`E(4)`, `b_0` linear derivation,
-- degree-4 `β` batching at `gC4B = 3`) for Shape B. Purely Shape-B-local (zero changes to P17).
import Lvm6KPackLayer
import Lvm6KStmt
import LvmFieldKCorrect

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States Lb chiB iotaB roundB sbit sbit_round sbit_lane laneWord inState
  roundsFrom roundsFrom_zero roundsFrom_succ keccakF_eq keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

/-! ## Multi-segment shape constants (`D = 4, S = 6`, 9-round `(z, y)` + Layer-0 Gruen) -/

/-- Grind for the 9-coordinate `(r_seg:3, r_x:3, r_y:3)` start group (`G(4) D(8)`, `admits 9 4 = true`). -/
abbrev gSegB : ℕ := 4

/-- Grind for degree-4 `β`-batching of the 5 column evaluations `b_0..b_4` (`4 / 2^131 = 16 / 2^133 ≤ 25 / 2^133 = εS`). -/
abbrev gC4B : ℕ := 3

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
  have h1 : (kF (Lvm.FK.toBF64 (cPowFK * eqAtFK rhoPowFK z)) : F) = (cPowF (F := F)) * eqAtF rhoPowF z := by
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

/-- Active row predicate for the 7/8-filled sponge (`x < 7 * 2 ^ (h - 3)`, i.e. `x < 7168` at `h = 13`). -/
abbrev activeRowB (h x : ℕ) : Prop := x < 7 * 2 ^ (h - 3)

/-- Active `(segment, row)` predicate inside `2 ^ (h + 3)`: `m < 6` and `x < 7 * 2 ^ (h - 3)`. -/
abbrev activeZB (h z : ℕ) : Prop := z / 2 ^ h < 6 ∧ z % 2 ^ h < 7 * 2 ^ (h - 3)

theorem two_pow_eq_seven_add {h : ℕ} (hh : 3 ≤ h) : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩
  simp [pow_add]; ring

theorem two_pow_eq_eight_mul {h : ℕ} (hh : 3 ≤ h) : 2 ^ h = 8 * 2 ^ (h - 3) := by
  have := two_pow_eq_seven_add hh; omega

/-- Masked multilinear evaluation over the `7 * 2 ^ (h - 3)` active rows (`x < 7168` at `h = 13`). -/
def stepMleK7 {F : Type} [Field F] [Algebra K F] (h : ℕ) (point : List F) (f : ℕ → K) : F :=
  ∑ x ∈ range (7 * 2 ^ (h - 3)), eqAtF point x * algebraMap K F (f x)

/-- **Multi-segment sponge validity (`D = 4, S = 6`, 7/8 rows)**: each committed segment `m + 1` (`m < 5`) is
four rounds from segment `m` at every active instance `x < 7 * 2 ^ (h - 3)`. -/
def RegionValidB (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ m < 5, ∀ x < 7 * 2 ^ (h - 3), inState h col (m + 1) x = roundsFrom (4 * m) 4 (inState h col m x)

/-- Output relation on the `7 * 2 ^ (h - 3)` active rows (`x < 7168` at `h = 13`). -/
def OutRel7 (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) : Prop :=
  ∀ l < nt, ∀ x < 7 * 2 ^ (h - 3), Y l x = laneWord (keccakF1600 (inState h col 0 x)) l

/-- By induction on `m < 6`, `RegionValidB` implies segment `m` is `4 * m` rounds from segment 0. -/
theorem RegionValidB_rounds {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) :
    ∀ m < 6, ∀ x < 7 * 2 ^ (h - 3), inState h col m x = roundsFrom 0 (4 * m) (inState h col 0 x)
  | 0, _, x, _ => rfl
  | m + 1, hm, x, hx => by
    have h1 := roundsFrom_add 0 (4 * m) 4 (by omega) (inState h col 0 x)
    simp only [Nat.zero_add] at h1
    rw [hv m (by omega) x hx, RegionValidB_rounds hv m (by omega) x hx, h1,
      show 4 * (m + 1) = 4 * m + 4 by omega]

/-- In particular, segment 3 (`slots 75..99`) is 12 rounds from segment 0 (`slots 0..24`). -/
theorem RegionValidB_half {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 7 * 2 ^ (h - 3)) :
    inState h col 3 x = roundsFrom 0 12 (inState h col 0 x) :=
  RegionValidB_rounds hv 3 (by norm_num) x hx

/-- Four rounds from segment 5 gives the full 24-round `keccakF1600` of segment 0. -/
theorem RegionValidB_out {h : ℕ} {col : ℕ → K} (hv : RegionValidB h col) {x : ℕ} (hx : x < 7 * 2 ^ (h - 3)) :
    roundsFrom 20 4 (inState h col 5 x) = keccakF1600 (inState h col 0 x) := by
  rw [RegionValidB_rounds hv 5 (by norm_num) x hx, show (20 : ℕ) = 0 + 20 by rfl,
    roundsFrom_add 0 20 4 (by norm_num), keccakF_eq_roundsFrom24]

/-! ## Multi-segment states and round step (`D = 4, S = 6`) -/

/-- Round constant for segment `m < 6` at layer `step < 4`: round `4 * (m + 1) - step - 1`. -/
def layerRCB (step m : ℕ) : UInt64 :=
  LeanVM.Parameters.keccakRC.getD (4 * (m + 1) - step - 1) 0

/-- The states after layer `step`'s round across the 6 segments. -/
def afterRoundB (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCB step m) (T m x) j

/-- The state `e` rounds into segment `m` (`4 * m` base round). -/
def segStateB (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (4 * m) e (I m x)

/-- The states at depth `d ≤ 4` (`4 - d` rounds into each segment), as bits. -/
def statesOfB (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateB I m (4 - d) x) j

theorem statesOfB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 4) (m x j : ℕ) (hm : m < 6)
    (hj : j < 1600) : statesOfB I d m x j = afterRoundB (statesOfB I (d + 1)) d m x j := by
  have e1 : 4 - d = (4 - (d + 1)) + 1 := by omega
  have hlt : 4 * m + (4 - (d + 1)) < 24 := by omega
  have e2 : 4 * (m + 1) - d - 1 = 4 * m + (4 - (d + 1)) := by omega
  rw [statesOfB, segStateB, e1, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundB, layerRCB, e2]
  rfl

/-! ## Unpacked claims and layer algebra over `F` (`6` active segments in `2 ^ (h + 3)`) -/

section FieldAlg

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiB (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiB b j) : F) = bitF (b j) + (1 + bitF (b (kAlong j 1))) * bitF (b (kAlong j 2)) := by
  rw [chiB, bitF_xor, bitF_and, bitF_not]

/-- An unpacked claim's sum over the 6 active segments and `7 * 2^(h-3)` active rows in `2 ^ (h + 3)`. -/
def claimSumB (st : States) (h : ℕ) (point w : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
    eqAtF point z * ∑ j ∈ range 1600, w.getD j 0 * bitF (st (z / 2 ^ h) (z % 2 ^ h) j)
  else 0

/-- A true unpacked multi-segment claim on `st`. -/
def ClaimTrueB (st : States) (h : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumB st h c.point c.weights

/-- Shape of an unpacked multi-segment claim (`point.length = h + 3`). -/
def ClaimShapeB (h : ℕ) (c : KClaim F) : Prop :=
  c.point.length = h + 3 ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumB_congr {st st' : States} (h : ℕ)
    (hs : ∀ m x j, m < 6 → x < 7 * 2 ^ (h - 3) → j < 1600 → st m x j = st' m x j) (point w : List F) :
    claimSumB st h point w = claimSumB st' h point w := by
  unfold claimSumB
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [hs _ _ _ hm.1 hm.2 (Finset.mem_range.1 hj)]
  · rfl

omit [CharP F 2] in
theorem claimTrueB_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 4) (h : ℕ) (c : KClaim F) :
    ClaimTrueB (statesOfB I d) h c ↔ ClaimTrueB (afterRoundB (statesOfB I (d + 1)) d) h c := by
  unfold ClaimTrueB
  rw [claimSumB_congr h (fun m x j hm _ hj ↦ statesOfB_round I hd m x j hm hj)]

/-- Sum of `eqAtF r x` over the `7 * 2 ^ (h - 3)` active rows equals `1 + eqAtF (r.drop (h - 3)) 7` (char 2). -/
theorem sum_eqAtF_active7 {h : ℕ} (hh : 3 ≤ h) {r : List F} (hr : r.length = h) :
    ∑ y ∈ range (7 * 2 ^ (h - 3)), eqAtF r y = 1 + eqAtF (r.drop (h - 3)) 7 := by
  have h1 : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := two_pow_eq_seven_add hh
  have htot : ∑ y ∈ range (2 ^ h), eqAtF r y = 1 := by
    have := sum_eqAtF r; rwa [hr] at this
  rw [h1, Finset.sum_range_add] at htot
  have htail : ∑ y ∈ range (2 ^ (h - 3)), eqAtF r (7 * 2 ^ (h - 3) + y) = eqAtF (r.drop (h - 3)) 7 := by
    have hsplit : r = r.take (h - 3) ++ r.drop (h - 3) := (List.take_append_drop (h - 3) r).symm
    have htl : (r.take (h - 3)).length = h - 3 := by simp [hr]
    have hterm : ∀ y ∈ range (2 ^ (h - 3)),
        eqAtF r (7 * 2 ^ (h - 3) + y) = eqAtF (r.take (h - 3)) y * eqAtF (r.drop (h - 3)) 7 := by
      intro y hy
      have hy' := Finset.mem_range.1 hy
      conv_lhs => rw [hsplit]
      rw [eqAtF_append, htl, eqAtF_mod (r.take (h - 3)), htl,
        show 7 * 2 ^ (h - 3) + y = y + 2 ^ (h - 3) * 7 by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hy', zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hs : ∑ y ∈ range (2 ^ (h - 3)), eqAtF (r.take (h - 3)) y = 1 := by
      have := sum_eqAtF (r.take (h - 3)); rwa [htl] at this
    rw [hs, one_mul]
  rw [htail] at htot
  have h2 : eqAtF (r.drop (h - 3)) 7 + eqAtF (r.drop (h - 3)) 7 = 0 := CharTwo.add_self_eq_zero _
  linear_combination htot - h2

/-- `stepMleK7` equals `stepMleK` plus `eqAtF (r.drop (h - 3)) 7 * stepMleK (r.take (h - 3) ++ [1, 1, 1])` (char 2). -/
theorem stepMleK7_eq_add [Algebra K F] {h : ℕ} (hh : 3 ≤ h) {r : List F} (hr : r.length = h) (f : ℕ → K) :
    stepMleK7 h r f = stepMleK h r f + eqAtF (r.drop (h - 3)) 7 * stepMleK h (r.take (h - 3) ++ [1, 1, 1]) f := by
  have h1 : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := two_pow_eq_seven_add hh
  have htl : (r.take (h - 3)).length = h - 3 := by simp [hr]
  have hsplit : r = r.take (h - 3) ++ r.drop (h - 3) := (List.take_append_drop (h - 3) r).symm
  have h111 : ∀ u < 8, (eqAtF ([1, 1, 1] : List F) u : F) = if u = 7 then 1 else 0 := by
    intro u hu
    interval_cases u <;> simp [eqAtF, CharTwo.add_self_eq_zero]
  have htail_zero : ∑ x ∈ range (7 * 2 ^ (h - 3)),
      eqAtF (r.take (h - 3) ++ [1, 1, 1]) x * algebraMap K F (f x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hdiv : x / 2 ^ (h - 3) < 7 := Nat.div_lt_of_lt_mul (by linarith)
    rw [eqAtF_append, htl, h111 _ (by omega), ite_eq_right (by omega), mul_zero, zero_mul]
  have htail_eq : ∑ y ∈ range (2 ^ (h - 3)),
      eqAtF (r.take (h - 3) ++ [1, 1, 1]) (7 * 2 ^ (h - 3) + y) * algebraMap K F (f (7 * 2 ^ (h - 3) + y)) =
      ∑ y ∈ range (2 ^ (h - 3)),
      eqAtF (r.take (h - 3)) y * algebraMap K F (f (7 * 2 ^ (h - 3) + y)) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    rw [eqAtF_append, htl, eqAtF_mod (r.take (h - 3)), htl,
      show 7 * 2 ^ (h - 3) + y = y + 2 ^ (h - 3) * 7 by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hy', zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy', h111 7 (by omega), ite_eq_left rfl, mul_one]
  have hr_tail : ∑ y ∈ range (2 ^ (h - 3)),
      eqAtF r (7 * 2 ^ (h - 3) + y) * algebraMap K F (f (7 * 2 ^ (h - 3) + y)) =
      eqAtF (r.drop (h - 3)) 7 * ∑ y ∈ range (2 ^ (h - 3)),
      eqAtF (r.take (h - 3)) y * algebraMap K F (f (7 * 2 ^ (h - 3) + y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, eqAtF_mod (r.take (h - 3)), htl,
      show 7 * 2 ^ (h - 3) + y = y + 2 ^ (h - 3) * 7 by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hy', zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  unfold stepMleK stepMleK7
  rw [h1, Finset.sum_range_add, Finset.sum_range_add, htail_zero, zero_add, htail_eq, hr_tail]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- A sum over the 6 active segments and `7 * 2^(h-3)` active rows in `2 ^ (h + 3)` of a function of `m < 6`. -/
theorem sum_segmentB {h : ℕ} (hh : 3 ≤ h) {point : List F} (hpt : point.length = h + 3) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (h + 3)), (if activeZB h z then eqAtF point z * f (z / 2 ^ h) else 0) =
      (1 + eqAtF ((point.take h).drop (h - 3)) 7) * ∑ m ∈ range 6, eqAtF (point.drop h) m * f m := by
  have hsplit : point = point.take h ++ point.drop h := (List.take_append_drop h point).symm
  have htl : (point.take h).length = h := by simp [hpt]
  have h7 : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := two_pow_eq_seven_add hh
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h),
    show (8 : ℕ) = 6 + 2 by rfl, Finset.sum_range_add]
  have hzero : ∑ m ∈ range 2, ∑ y ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * (6 + m) + y) then
        eqAtF point (2 ^ h * (6 + m) + y) * f ((2 ^ h * (6 + m) + y) / 2 ^ h) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ h * (6 + m) + y) / 2 ^ h = 6 + m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    exact ite_eq_right (fun hc ↦ by have := hc.1; omega)
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hsplitSum : ∑ y ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0) =
      (∑ y ∈ range (7 * 2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0) +
      (∑ y ∈ range (2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + y)) then
          eqAtF point (2 ^ h * m + (7 * 2 ^ (h - 3) + y)) * f ((2 ^ h * m + (7 * 2 ^ (h - 3) + y)) / 2 ^ h)
        else 0) :=
    (congrArg (fun n ↦ ∑ y ∈ range n,
      if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0)
      h7).trans (Finset.sum_range_add _ _ _)
  rw [hsplitSum]
  have hhi : ∑ y ∈ range (2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + y)) then
        eqAtF point (2 ^ h * m + (7 * 2 ^ (h - 3) + y)) * f ((2 ^ h * m + (7 * 2 ^ (h - 3) + y)) / 2 ^ h)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    have hmod : (2 ^ h * m + (7 * 2 ^ (h - 3) + y)) % 2 ^ h = 7 * 2 ^ (h - 3) + y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_right (fun hc ↦ by have := hc.2; omega)
  rw [hhi, add_zero]
  have h1 : ∀ y ∈ range (7 * 2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + y) then eqAtF point (2 ^ h * m + y) * f ((2 ^ h * m + y) / 2 ^ h) else 0) =
      eqAtF (point.take h) y * (eqAtF (point.drop h) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hylt : y < 2 ^ h := by omega
    have hd : (2 ^ h * m + y) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hylt, zero_add]
    have hmod : (2 ^ h * m + y) % 2 ^ h = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hylt]
    rw [ite_eq_left (show activeZB h (2 ^ h * m + y) from ⟨by omega, by omega⟩), hd]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take h), htl, hmod]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_eqAtF_active7 hh htl]

omit [CharP F 2] in
/-- The verifier's `iota` term for `D = 4, S = 6`, 7/8 rows (generalized in the round-constant sum `rc`). -/
def iotaGB (h step : ℕ) (point : List F) (rc : UInt64 → F) : F :=
  let segments := eqKernelF (point.drop h)
  (1 + eqAtF ((point.take h).drop (h - 3)) 7) *
    sumF ((List.range 6).map fun segment ↦
      segments.getD segment 0 * rc (Lvm.keccakRC.getD (4 * (segment + 1) - step - 1) 0))

/-- The verifier's `iota` term on a `KClaim F`. -/
def iotaSB (h step : ℕ) (claim : KClaim F) : F :=
  iotaGB h step claim.point fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

omit [CharP F 2] in
theorem iota_eqSB (h step : ℕ) (claim : KClaim F) (hpt : claim.point.length = h + 3) :
    iotaSB h step claim =
      (1 + eqAtF ((claim.point.take h).drop (h - 3)) 7) *
        ∑ m ∈ range 6, eqAtF (claim.point.drop h) m * iotaWF (layerRCB step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold iotaSB iotaGB
  dsimp only
  rw [sumF_map_range]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqKernelF_getD, hl, ite_eq_left (by omega), hsum, layerRCB, keccakRC_eqV]

/-! ## Instance + segment rounds (`h + 3` rounds) and `080` 9-round `(z, y)` local sumcheck -/

section LayerVars

variable (T : States) (h : ℕ) (w : List F)

/-- Linear-layer bit at `(z, j)` before `chi` (`0` for unused segments `m ≥ 6` or rows `x ≥ 7 * 2^(h-3)`). -/
def Shat0B (z j : ℕ) : F :=
  if activeZB h z then bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j) else 0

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
    FPB T h w r [] = ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
      eqAtF r z * ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j)
    else 0 := by
  rw [FPB]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtB]
  have hz' := Finset.mem_range.1 hz
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_left hm, bitF_chiB]
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
      simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_right hm, add_zero, mul_zero]), mul_zero]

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

/-! ### `080` 9-round `(z, y)` local sumcheck (`x ∈ {0..4}` unsummed, `u = 64 * y + z < 320 < 2^9`) -/

/-- Column `x < 5` weight at 9-bit `(z, y)` point `p` (`z = u % 64`, `y = u / 64 < 5`). -/
def Wt9F (x : ℕ) (p : List F) : F :=
  ∑ u ∈ range 320, eqAtF p u * w.getD (64 * (x + 5 * (u / 64)) + u % 64) 0

/-- Column `x < 5` state evaluation at `(z, y)` point `p` and `(instance, seg)` point `c`. -/
noncomputable def TkB9 (c : List F) (x : ℕ) (p : List F) : F :=
  ∑ u ∈ range 320, eqAtF p u * ShatB T h (64 * (x + 5 * (u / 64)) + u % 64) c

/-- The 9-round degree-3 local sumcheck integrand summed over the 5 columns `x < 5`. -/
noncomputable def phiB9 (c p : List F) : F :=
  ∑ x ∈ range 5, Wt9F w x p *
    (TkB9 T h c x p + (1 + TkB9 T h c ((x + 1) % 5) p) * TkB9 T h c ((x + 2) % 5) p)

/-- The 9-round local sumcheck family (`FXB9`). -/
noncomputable def FXB9 (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (9 - acc.length)), phiB9 T h w c (acc ++ bitsF u (9 - acc.length))

private theorem sum320_bitsF {u : ℕ} (hu : u < 512) (f : ℕ → F) :
    ∑ v ∈ range 320, eqAtF (bitsF u 9) v * f v = if u < 320 then f u else 0 := by
  have h512 := sum_eqAtF_bitsF (F := F) (m := 9) (by omega : u < 2 ^ 9) (fun v ↦ if v < 320 then f v else 0)
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add] at h512
  have hrest : ∑ v ∈ range 192, eqAtF (bitsF u 9) (320 + v) * (if 320 + v < 320 then f (320 + v) else 0) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [ite_eq_right (by omega), mul_zero]
  rw [hrest, add_zero] at h512
  rw [← h512]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [ite_eq_left (Finset.mem_range.1 hv)]

private theorem kAlong_xy {x y z k : ℕ} (hx : x < 5) (_hy : y < 5) (hz : z < 64) :
    kAlong (64 * (x + 5 * y) + z) k = 64 * ((x + k) % 5 + 5 * y) + z := by
  show 64 * (((64 * (x + 5 * y) + z) / 64 % 5 + k) % 5 + 5 * ((64 * (x + 5 * y) + z) / 64 / 5)) +
      (64 * (x + 5 * y) + z) % 64 = _
  have hdiv : (64 * (x + 5 * y) + z) / 64 = x + 5 * y := by omega
  have hmod : (64 * (x + 5 * y) + z) % 64 = z := by omega
  have hx5 : (x + 5 * y) % 5 = x := by omega
  have hy5 : (x + 5 * y) / 5 = y := by omega
  rw [hdiv, hmod, hx5, hy5]

theorem FXB9_nil (c : List F) (scale : F) : FXB9 T h w c scale [] = scale * gtB T h w c := by
  unfold FXB9
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ r ∈ range 192, phiB9 T h w c (bitsF (320 + r) 9) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.1 hr
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Wt9F, sum320_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero]
  have h320 : ∑ u ∈ range 320, phiB9 T h w c (bitsF u 9) =
      ∑ u ∈ range 320, ∑ x ∈ range 5,
        let j := 64 * (x + 5 * (u / 64)) + u % 64
        w.getD j 0 * (ShatB T h j c + (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.1 hu
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hy' : u / 64 < 5 := by omega
    have hz' : u % 64 < 64 := Nat.mod_lt _ (by norm_num)
    simp only [Wt9F, TkB9, sum320_bitsF (show u < 512 by omega), hu', ite_true]
    rw [kAlong_xy hx' hy' hz', kAlong_xy hx' hy' hz']
  rw [h320, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  -- Reindex `y < 5, z < 64, x < 5` to `j = 64 * (x + 5 * y) + z < 1600`.
  have hgt : gtB T h w c = ∑ y ∈ range 5, ∑ x ∈ range 5, ∑ z ∈ range 64,
      let j := 64 * (x + 5 * y) + z
      w.getD j 0 * (ShatB T h j c + (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c) := by
    unfold gtB
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Nat.add_comm x (5 * y)]
  rw [hgt]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hd : (64 * y + z) / 64 = y := by omega
  have hm : (64 * y + z) % 64 = z := by omega
  simp only [hd, hm]

omit [CharP F 2] in
theorem FXB9_full (c : List F) (scale : F) (acc : List F) (ha : acc.length = 9) :
    FXB9 T h w c scale acc = scale * phiB9 T h w c acc := by
  rw [FXB9, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiB9 (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiB9 T h w c (pre ++ x :: post) := by
  unfold phiB9 Wt9F TkB9
  refine PolyLEF.sum _ fun col _ ↦ ?_
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
theorem FXB9_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXB9 (Tq q) h w c scale acc) 3 9 := by
  intro q acc hacc
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXB9 (Tq q) h w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          phiB9 (Tq q) h w c (acc ++ x :: bitsF u (9 - (acc.length + 1))) := by
      intro x
      simp only [FXB9, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      phiB9 (Tq q) h w c (acc ++ x :: bitsF u (9 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phiB9 (Tq q) h w c acc _) scale
  · simp only [FXB9, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- Next-layer batched weights for `080` 9-round `(z, y)` local sumcheck:
`batchWF9 p beta [64*(x + 5*y) + z] = eqAtF p (64*y + z) * beta ^ x`. -/
def batchWF9 (p : List F) (beta : F) : List F :=
  let eqP := eqKernelF p
  (List.range 1600).map fun j ↦ eqP.getD (64 * (j / 64 / 5) + j % 64) 0 * beta ^ (j / 64 % 5)

omit [CharP F 2] in
theorem batchWF9_length (p : List F) (beta : F) : (batchWF9 p beta).length = 1600 := by
  simp [batchWF9]

omit [CharP F 2] in
theorem batchWF9_getD (p : List F) (hp : p.length = 9) (beta : F) {j : ℕ} (hj : j < 1600) :
    (batchWF9 p beta).getD j 0 = eqAtF p (64 * (j / 64 / 5) + j % 64) * beta ^ (j / 64 % 5) := by
  have hu : 64 * (j / 64 / 5) + j % 64 < 2 ^ 9 := by omega
  unfold batchWF9
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, eqKernelF_getD, hp, ite_eq_left hu]

/-- Horner evaluation of the 5 column values `b_0..b_4` at `beta`: `Σ_{x<5} beta^x · b_x`. -/
def horner5 (beta : F) (t : List F) : F :=
  t.getD 0 0 + beta * (t.getD 1 0 + beta * (t.getD 2 0 + beta * (t.getD 3 0 + beta * t.getD 4 0)))

theorem batch_eqB9 (c p : List F) (hp : p.length = 9) (beta : F) :
    TkB9 T h c 0 p + beta * (TkB9 T h c 1 p + beta * (TkB9 T h c 2 p +
        beta * (TkB9 T h c 3 p + beta * TkB9 T h c 4 p))) =
      claimSumB T h c (linearTransposeF (batchWF9 p beta)) := by
  have hsum5 : TkB9 T h c 0 p + beta * (TkB9 T h c 1 p + beta * (TkB9 T h c 2 p +
      beta * (TkB9 T h c 3 p + beta * TkB9 T h c 4 p))) =
      ∑ x ∈ range 5, beta ^ x * TkB9 T h c x p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
    ring
  have hcomb : ∑ x ∈ range 5, beta ^ x * TkB9 T h c x p =
      ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * ShatB T h j c := by
    symm
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    -- LHS: ∑ y < 5, ∑ x < 5, ∑ z < 64, ...
    conv_rhs =>
      arg 2; ext x
      rw [TkB9, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    conv_rhs => arg 2; ext x; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hz' := Finset.mem_range.1 hz
    have hj : 64 * (5 * y + x) + z < 1600 := by omega
    rw [batchWF9_getD p hp beta hj]
    have h1 : (64 * (5 * y + x) + z) / 64 = 5 * y + x := by omega
    have h2 : (64 * (5 * y + x) + z) % 64 = z := by omega
    have h3 : (5 * y + x) / 5 = y := by omega
    have h4 : (5 * y + x) % 5 = x := by omega
    have h5 : (64 * y + z) / 64 = y := by omega
    have h6 : (64 * y + z) % 64 = z := by omega
    rw [h1, h2, h3, h4, h5, h6, Nat.add_comm (5 * y) x]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * ShatB T h j c =
      ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
        eqAtF c z * ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j)
      else 0 := by
    simp only [ShatB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold Shat0B
    split_ifs with hm
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hsum5, hcomb, step1, claimSumB]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · exact congrArg (HMul.hMul _) (transpose_bitsF _ _)
  · rfl

/-! ### Layer-0 9-round `(z, y)` Gruen family (`firstWeightsXYF`, `phiB0`, `FXB0`) -/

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
  ∑ x ∈ range 5, eqAtF rx x *
    (TkB9 T h c x p + (1 + TkB9 T h c ((x + 1) % 5) p) * TkB9 T h c ((x + 2) % 5) p)

/-- Layer-0 9-round `(z, y)` Gruen equality family at `r = rhoPowF ++ ry`. -/
noncomputable def FXB0 [Algebra K F] (rx c ry acc : List F) : F :=
  ∑ u ∈ range (2 ^ (9 - acc.length)),
    eqAtF ((rhoPowF ++ ry).drop acc.length) u * phiB0 T h rx c (acc ++ bitsF u (9 - acc.length))

theorem FXB0_nil [Algebra K F] (rx c ry : List F) :
    cPowF * FXB0 T h rx c ry [] = gtB T h (firstWeightsXYF rx ry) c := by
  unfold FXB0
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append]
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ t ∈ range 192,
      eqAtF (rhoPowF ++ ry) (320 + t) * phiB0 T h rx c (bitsF (320 + t) 9) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    have hphi : phiB0 T h rx c (bitsF (320 + t) 9) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [TkB9, sum320_bitsF (show 320 + t < 512 by omega), ite_eq_right (by omega : ¬ 320 + t < 320)]
      ring
    rw [hphi, mul_zero]
  rw [hrest, add_zero, Finset.mul_sum, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  have hgt : gtB T h (firstWeightsXYF rx ry) c = ∑ y ∈ range 5, ∑ z ∈ range 64, ∑ x ∈ range 5,
      let j := 64 * (x + 5 * y) + z
      (firstWeightsXYF rx ry).getD j 0 * (ShatB T h j c + (1 + ShatB T h (kAlong j 1) c) * ShatB T h (kAlong j 2) c) := by
    unfold gtB
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Nat.add_comm x (5 * y)]
  rw [hgt]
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
  simp only [TkB9, sum320_bitsF (show 64 * y + z < 512 by omega), hu, ite_true,
    show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
    kAlong_xy hx' hy' hz', hwt]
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
  unfold phiB0 TkB9
  refine PolyLEF.sum _ fun col _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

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

end LayerVars

/-- The claim's sum after the round: `FPB` at `[]` plus `iota` over the 6 segments and 7/8 rows. -/
theorem claimSumB_round (T : States) (step h : ℕ) (hh : 3 ≤ h) (point w : List F)
    (hpt : point.length = h + 3) :
    claimSumB (afterRoundB T step) h point w =
      FPB T h w point [] +
        (1 + eqAtF ((point.take h).drop (h - 3)) 7) *
          ∑ m ∈ range 6, eqAtF (point.drop h) m * iotaWF (layerRCB step m) w := by
  have hb : ∀ z j, (bitF (afterRoundB T step (z / 2 ^ h) (z % 2 ^ h) j) : F) =
      bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j) +
        bitF (iotaB (layerRCB step (z / 2 ^ h)) j) := by
    intro z j
    rw [afterRoundB, roundB, bitF_xor]
  rw [claimSumB, FPB_nil, ← sum_segmentB hh hpt (fun m ↦ iotaWF (layerRCB step m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hb, mul_add]
  · simp

end FieldAlg

/-! ## Checks at `E2` and the first claim (`D = 4, S = 6`) -/

theorem claimTrueB_of_iota (T : States) (step h : ℕ) (hh : 3 ≤ h) (claim : KClaim E2)
    (hpt : claim.point.length = h + 3)
    (hv : claim.value + iotaSB h step claim = FPB T h claim.weights claim.point []) :
    ClaimTrueB (afterRoundB T step) h claim := by
  rw [ClaimTrueB, claimSumB_round T step h hh _ _ hpt, ← iota_eqSB h step claim hpt, ← hv, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- The 5-column `chi` check polynomial `Σ_{x<5} W_x · (t_x + (1 + t_{(x+1)%5}) · t_{(x+2)%5})`. -/
def chiCheck9 {F : Type} [Field F] (W : ℕ → F) (t : List F) : F :=
  ∑ x ∈ range 5, W x * (t.getD x 0 + (1 + t.getD ((x + 1) % 5) 0) * t.getD ((x + 2) % 5) 0)

theorem final_checkBN9W (T : States) (h : ℕ) (W : ℕ → E2) (c L : List E2) (value : E2) (t : List E2)
    (ht : ∀ x < 5, t.getD x 0 = TkB9 T h c x L)
    (hc : chiCheck9 W t = value) :
    value = ∑ x ∈ range 5, W x *
      (TkB9 T h c x L + (1 + TkB9 T h c ((x + 1) % 5) L) * TkB9 T h c ((x + 2) % 5) L) := by
  rw [← hc, chiCheck9]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [ht x hx', ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)), ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))]

theorem final_checkBN9 (T : States) (h : ℕ) (w c L : List E2) (value : E2) (t : List E2)
    (ht : ∀ x < 5, t.getD x 0 = TkB9 T h c x L)
    (hc : chiCheck9 (fun x ↦ Wt9F w x L) t = value) :
    value = 1 * phiB9 T h w c L := by
  rw [one_mul]
  exact final_checkBN9W T h (fun x ↦ Wt9F w x L) c L value t ht hc

/-- The unpacked first claim for `D = 4, S = 6` with `(r_x:3, r_y:3)` start coordinates and unified `c_tot`. -/
def firstClaimB {F : Type} [Field F] [Algebra K F] (inst segment rx ry : List F)
    (committed : F) : KClaim F :=
  ⟨committed, [], inst ++ segment, firstWeightsXYF rx ry⟩

theorem firstClaimB_shape {h : ℕ} {inst segment rx ry : List E2} (committed : E2)
    (hi : inst.length = h) (hs : segment.length = 3) :
    ClaimShapeB h (firstClaimB inst segment rx ry committed) := by
  simp only [ClaimShapeB, firstClaimB]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hi, hs]
  · rw [firstWeightsXYF, List.length_map, List.length_range]; rfl

theorem firstClaimB_sum {F : Type} [Field F] [Algebra K F]
    (h : ℕ) (hh : 3 ≤ h) (I : ℕ → ℕ → KeccakState) {inst segment rx ry : List F}
    (hi : inst.length = h) (committed : F) :
    claimSumB (statesOfB I 0) h
        (firstClaimB inst segment rx ry committed).point
        (firstClaimB inst segment rx ry committed).weights =
      ∑ m ∈ range 6, eqAtF segment m * ∑ l ∈ range 25,
        (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK7 h inst (fun x ↦ laneWord (segStateB I m 4 x) l) := by
  have h7 : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := two_pow_eq_seven_add hh
  simp only [firstClaimB, claimSumB]
  rw [show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 8 (2 ^ h),
    show (8 : ℕ) = 6 + 2 by rfl, Finset.sum_range_add]
  have hzero : ∑ m ∈ range 2, ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * (6 + m) + x) then
        eqAtF (inst ++ segment) (2 ^ h * (6 + m) + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * (6 + m) + x) / 2 ^ h) ((2 ^ h * (6 + m) + x) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * (6 + m) + x) / 2 ^ h = 6 + m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    exact ite_eq_right (fun hc ↦ by have := hc.1; omega)
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hsplitSum : ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      (∑ x ∈ range (7 * 2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + x) then
          eqAtF (inst ++ segment) (2 ^ h * m + x) *
            ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
              bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
        else 0) +
      (∑ x ∈ range (2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) then
          eqAtF (inst ++ segment) (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) *
            ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
              bitF (statesOfB I 0 ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) / 2 ^ h)
                ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h) j)
        else 0) :=
    (congrArg (fun n ↦ ∑ x ∈ range n,
      if activeZB h (2 ^ h * m + x) then
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) h7).trans (Finset.sum_range_add _ _ _)
  rw [hsplitSum]
  have hhi : ∑ x ∈ range (2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) then
        eqAtF (inst ++ segment) (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) / 2 ^ h)
              ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hmod : (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h = 7 * 2 ^ (h - 3) + x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_right (fun hc ↦ by have := hc.2; omega)
  rw [hhi, add_zero]
  have h1 : ∀ x ∈ range (7 * 2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF (inst ++ segment) (2 ^ h * m + x) *
          ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 *
            bitF (statesOfB I 0 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      eqAtF segment m * (eqAtF inst x *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          kF (laneWord (segStateB I m 4 x) l)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hxlt : x < 2 ^ h := by omega
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hxlt, zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
    rw [ite_eq_left (show activeZB h (2 ^ h * m + x) from ⟨by omega, by omega⟩), hd, hmod,
      eqAtF_append, hi, hd, eqAtF_mod inst, hi, hmod]
    have hst : ∑ j ∈ range 1600, (firstWeightsXYF rx ry).getD j 0 * bitF (statesOfB I 0 m x j) =
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * kF (laneWord (segStateB I m 4 x) l) :=
      sum_firstWeightsXYK rx ry (segStateB I m 4 x)
    rw [hst]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  simp only [stepMleK7, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## `MITM-TOP` 2-round meet-in-the-middle top layer (`L(χ(L(s₂)) ⊕ RC₁) = χ⁻¹(s₄ ⊕ RC₀)`) -/

section MitmTop

/-- Exact ANF inverse of Keccak's 5-bit row `χ` map (`χ⁻¹(y)_x = y_x ⊕ (1⊕y_{x+1})(y_{x+2} ⊕ (1⊕y_{x+3})y_{x+4})`). -/
def chiInvB (b : ℕ → Bool) (j : ℕ) : Bool :=
  b j ^^ (!(b (kAlong j 1)) && (b (kAlong j 2) ^^ (!(b (kAlong j 3)) && b (kAlong j 4))))

private theorem chiB_chiInvB_bool (a0 a1 a2 a3 a4 : Bool) :
    let y0 := a0 ^^ (!a1 && (a2 ^^ (!a3 && a4)))
    let y1 := a1 ^^ (!a2 && (a3 ^^ (!a4 && a0)))
    let y2 := a2 ^^ (!a3 && (a4 ^^ (!a0 && a1)))
    (y0 ^^ (!y1 && y2)) = a0 := by
  decide +revert

private theorem kAlong_add (j a b : ℕ) : kAlong (kAlong j a) b = kAlong j ((a + b) % 5) := by
  unfold LeanVM.Protocol.Verifier.keccakAlong
  dsimp only
  have hdiv : (64 * ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5) := by omega
  have hmod : (64 * ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  have h5d : ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) / 5 = j / 64 / 5 := by omega
  have h5m : ((j / 64 % 5 + a) % 5 + 5 * (j / 64 / 5)) % 5 = (j / 64 % 5 + a) % 5 := by omega
  rw [hdiv, hmod, h5d, h5m]
  congr 2; congr 1
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]

private theorem kAlong_zero_all (j : ℕ) : kAlong j 0 = j := by
  unfold LeanVM.Protocol.Verifier.keccakAlong
  dsimp only
  omega

theorem chiB_chiInvB (b : ℕ → Bool) (j : ℕ) : chiB (chiInvB b) j = b j := by
  unfold chiB chiInvB
  simp only [kAlong_add, Nat.reduceAdd, Nat.reduceMod, kAlong_zero_all]
  exact chiB_chiInvB_bool (b j) (b (kAlong j 1)) (b (kAlong j 2)) (b (kAlong j 3)) (b (kAlong j 4))

/-- Top state XORed with the final round's constant `RC_{4m+3}` (`step = 0`). -/
def topXorRc (S : States) : States :=
  fun m x j ↦ S m x j ^^ iotaB (layerRCB 0 m) j

/-- Grind for the 28-coordinate `MITM-TOP` start group (`G(6) D(27)`, `28 / 2^134 = 14 / 2^133 ≤ εS`). -/
abbrev gMitmStartB : ℕ := 6

/-- The 5-column `χ⁻¹` check polynomial `Σ_{x<5} W_x · (u_x + (1 + u_{x+1})·(u_{x+2} + (1 + u_{x+3})·u_{x+4}))`. -/
def chiInvCheck9 {F : Type} [Field F] (W : ℕ → F) (u : List F) : F :=
  ∑ x ∈ range 5, W x *
    (u.getD x 0 + (1 + u.getD ((x + 1) % 5) 0) *
      (u.getD ((x + 2) % 5) 0 + (1 + u.getD ((x + 3) % 5) 0) * u.getD ((x + 4) % 5) 0))

/-- Outer 1600-bit query weight for `MITM-TOP`: `eq(r_zy, 64*y + z) * eq(r_c, x)` at bit `j = 64*(x + 5*y) + z`. -/
def mitmOutWt {F : Type} [Field F] (rzy rc : List F) : List F :=
  (List.range keccakBits).map fun j ↦
    eqAtF rzy (64 * (j / 64 / 5) + j % 64) * eqAtF rc (j / 64 % 5)

theorem mitmOutWt_length {F : Type} [Field F] (rzy rc : List F) : (mitmOutWt rzy rc).length = 1600 := by
  simp [mitmOutWt, keccakBits]

theorem mitmOutWt_getD {F : Type} [Field F] (rzy rc : List F) {j : ℕ} (hj : j < 1600) :
    (mitmOutWt rzy rc).getD j 0 = eqAtF rzy (64 * (j / 64 / 5) + j % 64) * eqAtF rc (j / 64 % 5) := by
  unfold mitmOutWt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa [keccakBits] using hj)]
  simp

section MitmField

variable {F : Type} [Field F] [CharP F 2]

theorem bitF_chiInvB (b : ℕ → Bool) (j : ℕ) :
    (bitF (chiInvB b j) : F) =
      bitF (b j) + (1 + bitF (b (kAlong j 1))) *
        (bitF (b (kAlong j 2)) + (1 + bitF (b (kAlong j 3))) * bitF (b (kAlong j 4))) := by
  unfold chiInvB
  cases b j <;> cases b (kAlong j 1) <;> cases b (kAlong j 2) <;>
    cases b (kAlong j 3) <;> cases b (kAlong j 4) <;>
    simp [bitF, CharTwo.add_self_eq_zero]

/-- Raw (no `Lb`) active bit at `(z, j)` (`0` for unused segments `m ≥ 6` or rows `x ≥ 7 * 2^(h-3)`). -/
def Rhat0B (S : States) (h z j : ℕ) : F :=
  if activeZB h z then bitF (S (z / 2 ^ h) (z % 2 ^ h) j) else 0

noncomputable def RhatB (S : States) (h j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3)), eqAtF c z * Rhat0B S h z j

theorem RhatB_bitsF (S : States) (h j : ℕ) {z : ℕ} (hz : z < 2 ^ (h + 3)) :
    (RhatB S h j (bitsF z (h + 3)) : F) = Rhat0B S h z j :=
  sum_eqAtF_bitsF hz _

/-- Column `x < 5` raw state evaluation at 9-bit `(z, y)` point `p` and `(instance, seg)` point `c`. -/
noncomputable def RkB9 (S : States) (h : ℕ) (c : List F) (x : ℕ) (p : List F) : F :=
  ∑ u ∈ range 320, eqAtF p u * RhatB S h (64 * (x + 5 * (u / 64)) + u % 64) c

/-- Inner `(x, m)`-summed `MITM-TOP` polynomial at `(instance, seg)` point `c` (degree 3 in each coordinate of `c`). -/
noncomputable def gtMitm (T S : States) (h : ℕ) (wFwd rzy rc c : List F) : F :=
  gtB T h wFwd c +
    ∑ j ∈ range 1600, (mitmOutWt rzy rc).getD j 0 *
      (RhatB S h j c + (1 + RhatB S h (kAlong j 1) c) *
        (RhatB S h (kAlong j 2) c + (1 + RhatB S h (kAlong j 3) c) * RhatB S h (kAlong j 4) c))

/-- Outer `h + 3` `(x, m)` equality-mode sumcheck family for `MITM-TOP` (degree 3). -/
noncomputable def FPMitm (T S : States) (h : ℕ) (wFwd rzy rc r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (h + 3 - acc.length)), eqAtF (r.drop acc.length) z *
    gtMitm T S h wFwd rzy rc (acc ++ bitsF z (h + 3 - acc.length))

theorem FPMitm_nil (T S : States) (h : ℕ) (wFwd rzy rc r : List F) :
    FPMitm T S h wFwd rzy rc r [] =
      ∑ z ∈ range (2 ^ (h + 3)), if activeZB h z then
        eqAtF r z * (
          (∑ j ∈ range 1600, wFwd.getD j 0 * bitF (chiB (Lb (T (z / 2 ^ h) (z % 2 ^ h))) j)) +
          (∑ j ∈ range 1600, (mitmOutWt rzy rc).getD j 0 * bitF (chiInvB (S (z / 2 ^ h) (z % 2 ^ h)) j)))
      else 0 := by
  rw [FPMitm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtMitm, gtB]
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by
        simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_left hm, bitF_chiB])
      (Finset.sum_congr rfl fun j _ ↦ by
        simp only [RhatB_bitsF S h _ hz', Rhat0B, ite_eq_left hm, bitF_chiInvB]))
  · rw [Finset.sum_eq_zero (fun j _ ↦ by
        simp only [ShatB_bitsF T h _ hz', Shat0B, ite_eq_right hm, add_zero, mul_zero]),
      Finset.sum_eq_zero (fun j _ ↦ by
        simp only [RhatB_bitsF S h _ hz', Rhat0B, ite_eq_right hm, add_zero, mul_zero]),
      add_zero, mul_zero]

omit [CharP F 2] in
theorem FPMitm_full (T S : States) (h : ℕ) (wFwd rzy rc r acc : List F)
    (hr : r.length = h + 3) (ha : acc.length = h + 3) :
    FPMitm T S h wFwd rzy rc r acc = gtMitm T S h wFwd rzy rc acc := by
  rw [FPMitm, ha, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_gtMitm (T S : States) (h : ℕ) (wFwd rzy rc pre post : List F) :
    PolyLEF 3 fun x ↦ gtMitm T S h wFwd rzy rc (pre ++ x :: post) := by
  unfold gtMitm
  refine PolyLEF.add ((polyLEF_gtB T h wFwd pre post).mono (by norm_num)) ?_
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  have hR : ∀ j', PolyLEF 1 fun x ↦ RhatB S h j' (pre ++ x :: post) :=
    fun j' ↦ polyLEF_mle pre post _ _
  refine PolyLEF.add ((hR j).mono (by norm_num)) ?_
  refine PolyLEF.mul (d := 1) (d' := 2) (PolyLEF.add (PolyLEF.const 1 _) (hR _)) ?_
  refine PolyLEF.add ((hR _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (hR _)) (hR _)

omit [CharP F 2] in
theorem FPMitm_eqFamily {β : Type} (Tq Sq : β → States) (h : ℕ) (wFwd rzy rc r : List F)
    (hr : r.length = h + 3) :
    EqFamilyF (fun q acc ↦ FPMitm (Tq q) (Sq q) h wFwd rzy rc r acc) r 3 := by
  intro q acc hacc
  have hm : h + 3 - acc.length = (h + 3 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPMitm (Tq q) (Sq q) h wFwd rzy rc r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))),
          eqAtF (r.drop (acc.length + 1)) z *
            gtMitm (Tq q) (Sq q) h wFwd rzy rc (acc ++ x :: bitsF z (h + 3 - (acc.length + 1))) := by
      intro x
      simp only [FPMitm, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (h + 3 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtMitm (Tq q) (Sq q) h wFwd rzy rc (acc ++ x :: bitsF z (h + 3 - (acc.length + 1))))
      ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtMitm (Tq q) (Sq q) h wFwd rzy rc acc _) _
  · simp only [FPMitm, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc, List.singleton_append]
    ring

/-- Multilinear equality polynomial `∏_i (a_i b_i + (1 + a_i)(1 + b_i))` over any field `F`. -/
def eqPtPoly {F : Type} [Field F] (a b : List F) : F :=
  (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) a b).prod

/-- Inner 9-round `(z, y)` `MITM-TOP` integrand at `(instance, seg)` point `c` and `(z, y)` point `p` (degree 4). -/
noncomputable def phiMitm (T S : States) (h : ℕ) (wFwd rzy rc c p : List F) : F :=
  phiB9 T h wFwd c p +
    eqPtPoly rzy p * ∑ x ∈ range 5, eqAtF rc x *
      (RkB9 S h c x p + (1 + RkB9 S h c ((x + 1) % 5) p) *
        (RkB9 S h c ((x + 2) % 5) p + (1 + RkB9 S h c ((x + 3) % 5) p) * RkB9 S h c ((x + 4) % 5) p))

/-- Inner 9-round `(z, y)` plain sumcheck family for `MITM-TOP` (degree 4). -/
noncomputable def FXMitm (T S : States) (h : ℕ) (wFwd rzy rc c acc : List F) : F :=
  ∑ u ∈ range (2 ^ (9 - acc.length)), phiMitm T S h wFwd rzy rc c (acc ++ bitsF u (9 - acc.length))

private theorem eqPtPoly_bitsF_eq {a : List F} : ∀ (u : ℕ), eqPtPoly a (bitsF u a.length) = eqAtF a u := by
  induction a with
  | nil => intro u; simp [eqPtPoly, bitsF, eqAtF]
  | cons r rs ih =>
    intro u
    rw [List.length_cons, bitsF, eqPtPoly, List.zipWith_cons_cons, List.prod_cons, ← eqPtPoly, ih (u / 2), eqAtF_succ]
    congr 1
    by_cases hu : u % 2 = 1
    · simp only [hu, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero]
    · simp only [hu, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]

theorem FXMitm_nil (T S : States) (h : ℕ) (wFwd rzy rc c : List F) (hrzy : rzy.length = 9) :
    FXMitm T S h wFwd rzy rc c [] = gtMitm T S h wFwd rzy rc c := by
  rw [FXMitm, gtMitm]
  simp only [List.length_nil, Nat.sub_zero, List.nil_append, phiMitm, Finset.sum_add_distrib]
  have h1 : ∑ u ∈ range (2 ^ 9), phiB9 T h wFwd c (bitsF u 9) = gtB T h wFwd c := by
    have := FXB9_nil T h wFwd c (1 : F)
    simpa [FXB9] using this
  rw [h1]
  refine congrArg (HAdd.hAdd _) ?_
  rw [show (2 : ℕ) ^ 9 = 320 + 192 from rfl, Finset.sum_range_add]
  have hrest : ∑ r ∈ range 192, eqPtPoly rzy (bitsF (320 + r) 9) * ∑ x ∈ range 5, eqAtF rc x *
      (RkB9 S h c x (bitsF (320 + r) 9) +
        (1 + RkB9 S h c ((x + 1) % 5) (bitsF (320 + r) 9)) *
          (RkB9 S h c ((x + 2) % 5) (bitsF (320 + r) 9) +
            (1 + RkB9 S h c ((x + 3) % 5) (bitsF (320 + r) 9)) *
              RkB9 S h c ((x + 4) % 5) (bitsF (320 + r) 9))) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.1 hr
    have h0 : ∀ x, RkB9 S h c x (bitsF (320 + r) 9) = 0 := fun x ↦ by
      rw [RkB9, sum320_bitsF (by omega), ite_eq_right (by omega)]
    simp [h0]
  rw [hrest, add_zero]
  have h320 : ∑ u ∈ range 320, eqPtPoly rzy (bitsF u 9) * ∑ x ∈ range 5, eqAtF rc x *
        (RkB9 S h c x (bitsF u 9) +
          (1 + RkB9 S h c ((x + 1) % 5) (bitsF u 9)) *
            (RkB9 S h c ((x + 2) % 5) (bitsF u 9) +
              (1 + RkB9 S h c ((x + 3) % 5) (bitsF u 9)) * RkB9 S h c ((x + 4) % 5) (bitsF u 9))) =
      ∑ u ∈ range 320, ∑ x ∈ range 5,
        let j := 64 * (x + 5 * (u / 64)) + u % 64
        (mitmOutWt rzy rc).getD j 0 *
          (RhatB S h j c + (1 + RhatB S h (kAlong j 1) c) *
            (RhatB S h (kAlong j 2) c + (1 + RhatB S h (kAlong j 3) c) * RhatB S h (kAlong j 4) c)) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' := Finset.mem_range.1 hu
    have hy' : u / 64 < 5 := by omega
    have hz' : u % 64 < 64 := Nat.mod_lt _ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hj : 64 * (x + 5 * (u / 64)) + u % 64 < 1600 := by omega
    have heq : eqPtPoly rzy (bitsF u 9) = eqAtF rzy u := by
      have := eqPtPoly_bitsF_eq (a := rzy) u; rwa [hrzy] at this
    dsimp only
    rw [mitmOutWt_getD rzy rc hj, heq,
      show (64 * (x + 5 * (u / 64)) + u % 64) / 64 = x + 5 * (u / 64) by omega,
      show (64 * (x + 5 * (u / 64)) + u % 64) % 64 = u % 64 by omega,
      show (x + 5 * (u / 64)) / 5 = u / 64 by omega,
      show (x + 5 * (u / 64)) % 5 = x by omega,
      show 64 * (u / 64) + u % 64 = u by omega]
    simp only [RkB9, sum320_bitsF (show u < 512 by omega), hu', ite_true,
      kAlong_xy hx' hy' hz']
    ring
  rw [h320, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  symm
  rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
    show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.1 hy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega, Nat.add_comm x (5 * y)]

omit [CharP F 2] in
theorem FXMitm_full (T S : States) (h : ℕ) (wFwd rzy rc c acc : List F) (ha : acc.length = 9) :
    FXMitm T S h wFwd rzy rc c acc = phiMitm T S h wFwd rzy rc c acc := by
  rw [FXMitm, ha, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
private theorem polyLEF_eqPtPoly : ∀ (r pre post : List F),
    PolyLEF 1 fun x ↦ eqPtPoly r (pre ++ x :: post)
  | [], _, _ => by simp only [eqPtPoly, List.zipWith_nil_left, List.prod_nil]; exact PolyLEF.const 1 1
  | a :: rs, [], post => by
    refine PolyLEF.congr (f := fun x ↦ eqPtPoly rs post * (a * x + (1 + a) * (1 + x)))
      (PolyLEF.const_mul (PolyLEF.add (PolyLEF.const_mul PolyLEF.id a)
        (PolyLEF.const_mul (PolyLEF.add (PolyLEF.const 1 1) PolyLEF.id) (1 + a))) _)
      fun x ↦ by simp only [List.nil_append, eqPtPoly, List.zipWith_cons_cons, List.prod_cons]; ring
  | a :: rs, b :: pre, post => by
    refine PolyLEF.congr (f := fun x ↦ (a * b + (1 + a) * (1 + b)) * eqPtPoly rs (pre ++ x :: post))
      (PolyLEF.const_mul (polyLEF_eqPtPoly rs pre post) _)
      fun x ↦ by simp only [List.cons_append, eqPtPoly, List.zipWith_cons_cons, List.prod_cons]

omit [CharP F 2] in
theorem polyLEF_phiMitm (T S : States) (h : ℕ) (wFwd rzy rc c pre post : List F) :
    PolyLEF 4 fun x ↦ phiMitm T S h wFwd rzy rc c (pre ++ x :: post) := by
  unfold phiMitm
  refine PolyLEF.add ((polyLEF_phiB9 T h wFwd c pre post).mono (by norm_num)) ?_
  refine PolyLEF.mul (d := 1) (d' := 3) (polyLEF_eqPtPoly rzy pre post) ?_
  refine PolyLEF.sum _ fun col _ ↦ PolyLEF.const_mul ?_ _
  have hR : ∀ col', PolyLEF 1 fun x ↦ RkB9 S h c col' (pre ++ x :: post) :=
    fun col' ↦ polyLEF_mle pre post _ _
  refine PolyLEF.add ((hR col).mono (by norm_num)) ?_
  refine PolyLEF.mul (d := 1) (d' := 2) (PolyLEF.add (PolyLEF.const 1 _) (hR _)) ?_
  refine PolyLEF.add ((hR _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (hR _)) (hR _)

omit [CharP F 2] in
theorem FXMitm_plainFamily {β : Type} (Tq Sq : β → States) (h : ℕ) (wFwd rzy rc c : List F) :
    PlainFamilyF (fun q acc ↦ FXMitm (Tq q) (Sq q) h wFwd rzy rc c acc) 4 9 := by
  intro q acc hacc
  have hm : 9 - acc.length = (9 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXMitm (Tq q) (Sq q) h wFwd rzy rc c (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
          phiMitm (Tq q) (Sq q) h wFwd rzy rc c (acc ++ x :: bitsF u (9 - (acc.length + 1))) := by
      intro x
      simp only [FXMitm, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (9 - (acc.length + 1))),
      phiMitm (Tq q) (Sq q) h wFwd rzy rc c (acc ++ x :: bitsF u (9 - (acc.length + 1))))
      ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun u _ ↦ polyLEF_phiMitm (Tq q) (Sq q) h wFwd rzy rc c acc _
  · simp only [FXMitm, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
theorem batch_eqB9_raw (S : States) (h : ℕ) (c p : List F) (hp : p.length = 9) (beta : F) :
    RkB9 S h c 0 p + beta * (RkB9 S h c 1 p + beta * (RkB9 S h c 2 p +
        beta * (RkB9 S h c 3 p + beta * RkB9 S h c 4 p))) =
      claimSumB S h c (batchWF9 p beta) := by
  have hsum5 : RkB9 S h c 0 p + beta * (RkB9 S h c 1 p + beta * (RkB9 S h c 2 p +
      beta * (RkB9 S h c 3 p + beta * RkB9 S h c 4 p))) =
      ∑ x ∈ range 5, beta ^ x * RkB9 S h c x p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
    ring
  have hcomb : ∑ x ∈ range 5, beta ^ x * RkB9 S h c x p =
      ∑ j ∈ range 1600, (batchWF9 p beta).getD j 0 * RhatB S h j c := by
    symm
    rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
      show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    conv_rhs =>
      arg 2; ext x
      rw [RkB9, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    conv_rhs => arg 2; ext x; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hz' := Finset.mem_range.1 hz
    have hj : 64 * (5 * y + x) + z < 1600 := by omega
    rw [batchWF9_getD p hp beta hj]
    rw [show (64 * (5 * y + x) + z) / 64 = 5 * y + x by omega,
      show (64 * (5 * y + x) + z) % 64 = z by omega,
      show (5 * y + x) / 5 = y by omega, show (5 * y + x) % 5 = x by omega,
      show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
      Nat.add_comm (5 * y) x]
    ring
  rw [hsum5, hcomb, claimSumB]
  simp only [RhatB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  unfold Rhat0B
  split_ifs with hm
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_eq_zero fun j _ ↦ by ring

theorem claimSumB_topXorRc (S : States) (h : ℕ) (hh : 3 ≤ h) (point w : List F)
    (hpt : point.length = h + 3) :
    claimSumB (topXorRc S) h point w =
      claimSumB S h point w +
        (1 + eqAtF ((point.take h).drop (h - 3)) 7) *
          ∑ m ∈ range 6, eqAtF (point.drop h) m * iotaWF (layerRCB 0 m) w := by
  rw [claimSumB, claimSumB, ← sum_segmentB hh hpt (fun m ↦ iotaWF (layerRCB 0 m) w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [topXorRc, bitF_xor, mul_add]
  · simp

theorem claimTrueB_topXorRc (S : States) (h : ℕ) (hh : 3 ≤ h) (val : E2) (pt w : List E2)
    (hpt : pt.length = h + 3) (hv : val = claimSumB (topXorRc S) h pt w) :
    ClaimTrueB S h ⟨val + iotaSB h 0 ⟨0, [], pt, w⟩, [], pt, w⟩ := by
  rw [ClaimTrueB]
  dsimp only
  rw [hv, claimSumB_topXorRc S h hh pt w hpt, iota_eqSB h 0 ⟨0, [], pt, w⟩ hpt,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem final_checkMitm (T S : States) (h : ℕ) (wFwd rzy rc c L : List E2) (value : E2)
    (tA tB : List E2)
    (hA : ∀ x < 5, tA.getD x 0 = TkB9 T h c x L)
    (hB : ∀ x < 5, tB.getD x 0 = RkB9 S h c x L)
    (hc : chiCheck9 (fun x ↦ Wt9F wFwd x L) tA +
          chiInvCheck9 (fun x ↦ eqPtPoly rzy L * eqAtF rc x) tB = value) :
    value = phiMitm T S h wFwd rzy rc c L := by
  rw [← hc, phiMitm, chiCheck9, chiInvCheck9, phiB9, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun x hx ↦ by
      have hx' := Finset.mem_range.1 hx
      rw [hA x hx', hA ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)),
        hA ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))])
    (Finset.sum_congr rfl fun x hx ↦ by
      have hx' := Finset.mem_range.1 hx
      rw [hB x hx', hB ((x + 1) % 5) (Nat.mod_lt _ (by norm_num)),
        hB ((x + 2) % 5) (Nat.mod_lt _ (by norm_num)),
        hB ((x + 3) % 5) (Nat.mod_lt _ (by norm_num)),
        hB ((x + 4) % 5) (Nat.mod_lt _ (by norm_num))]
      ring)

end MitmField

end MitmTop

end Lvm6.KBB
