-- New for lvm6 (Strike 2B-RMFE): zero-midstate `16:1` packed RMFE tree head (`kHead6`, `Shape.tape`,
-- `D = 24, S = 1`) in the doom calculus: lane group `G(3) D(4)` (`5` coordinates), packed first claim,
-- 24 `Shape.tape` RMFE layers.
import Lvm6KGroup
import Lvm6KStmt
import Lvm6KLayer
import LvmE2VKec

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS stAt sbit laneWord roundsFrom)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Groups within `εS` (also used by `Lvm6KMultiHead`) -/

theorem errG_zero_one : errG 0 1 = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by simp [errG]

/-- A group of `c` draws with escape `errG 0 1` each, after a `g`-bit grind, fits `εS`. -/
theorem grp_le {c g : ℕ} (h : grpEps 1 c g ≤ epsS) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((c : ℕ) * errG 0 1) + 0 ≤ εS := by
  have := errG_le_εS h
  rw [errG_zero_one]
  rwa [Nat.cast_one, one_mul, errG] at this

theorem εS_lt_one : εS < 1 := by
  rw [εS, epsS_eq]; exact ENNReal.ofReal_lt_one.2 (by unfold epsS; norm_num)

theorem grp_lt {c g : ℕ} (h : grpEps 1 c g ≤ epsS) : (2 : ℝ≥0∞)⁻¹ ^ g * ((c : ℕ) * errG 0 1) < 1 :=
  lt_of_le_of_lt ((le_of_eq (add_zero _).symm).trans (grp_le h)) εS_lt_one

/-- Appending a `0` coordinate restricts a cube sum to its lower half. -/
theorem sum_eqAtF_append_zero {n : ℕ} {p : List E2} (hp : p.length = n) (f : ℕ → E2) :
    ∑ x ∈ range (2 ^ (n + 1)), eqAtF (p ++ [0]) x * f x = ∑ x ∈ range (2 ^ n), eqAtF p x * f x := by
  have hs := col_splitF (h := n) (a := p) (s := [(0 : E2)]) hp f
  simp only [List.length_singleton, pow_one] at hs
  rw [hs, Finset.sum_range_succ, Finset.sum_range_one]
  simp [eqAtF]

/-! ## `Shape.tape` indexing and the first claim -/

theorem stAt_statesOfS_tape (P : ℕ) (I : ℕ → KeccakState) (d z i j : ℕ) :
    stAt (statesOfS Shape.tape P (fun _ x ↦ I x) d) P z i j =
      sbit (roundsFrom 0 (24 - d) (I (i + 16 * z))) j := by
  have h := Nat.mod_add_div z (2 ^ P)
  have e : i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P) = i + 16 * z := by
    calc i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)
        = i + 16 * (z % 2 ^ P + 2 ^ P * (z / 2 ^ P)) := by rw [pow_add]; ring
      _ = i + 16 * z := by rw [h]
  show sbit (roundsFrom (24 * 0) (24 - d)
    (I (i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)))) j = _
  rw [e, Nat.mul_zero]

theorem firstClaimT_shape {P : ℕ} {inst lanesPt output : List E2} (hi : inst.length = P + 5) :
    ClaimShapeF P (firstClaimT inst lanesPt output) := by
  simp only [ClaimShapeF, firstClaimT, eqKernelF_length, List.length_take, List.length_drop, hi]
  refine ⟨by norm_num, by omega, ?_⟩
  rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimT_sum {F : Type} [Field F] [Algebra K F]
    (P : ℕ) (I : ℕ → KeccakState) {inst lanesPt : List F}
    (hi : inst.length = P + 5) (hl : lanesPt.length = 5) (output : List F) :
    claimSumF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P
        (firstClaimT inst lanesPt output).point
        (firstClaimT inst lanesPt output).mu
        (firstClaimT inst lanesPt output).weights =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK (P + 5) inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) := by
  have ht : (inst.take 4).length = 4 := by simp [hi]
  have hd : (inst.drop 4).length = P + 1 := by simp [hi]
  simp only [firstClaimT, claimSumF]
  have hinner : ∀ z ∈ range (2 ^ (P + 1)), ∀ i ∈ range 16,
      (eqKernelF (inst.take 4)).getD i 0 *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
      eqAtF (inst.take 4) i *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I (i + 16 * z))) l) := by
    intro z _ i hi'
    have hi16 : i < 16 := Finset.mem_range.1 hi'
    rw [eqKernelF_getD, ht, ite_eq_left (by omega)]
    refine congrArg (eqAtF (inst.take 4) i * ·) ?_
    have hbit : ∀ j ∈ range 1600,
        (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
        (firstWeightsF lanesPt).getD j 0 *
          bitF (sbit (roundsFrom 0 24 (I (i + 16 * z))) j) := fun j _ ↦ by
      rw [stAt_statesOfS_tape, Nat.sub_zero]
    rw [Finset.sum_congr rfl hbit]
    exact sum_firstWeightsK hl (roundsFrom 0 24 (I (i + 16 * z)))
  have h1 : ∑ z ∈ range (2 ^ (P + 1)), eqAtF (inst.drop 4) z *
      ∑ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF (inst.drop 4) z *
        ∑ i ∈ range 16, eqAtF (inst.take 4) i *
          ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I (i + 16 * z))) l) :=
    Finset.sum_congr rfl fun z hz ↦ congrArg _ (Finset.sum_congr rfl fun i hi' ↦ hinner z hz i hi')
  rw [h1]
  have hcol := col_splitF (h := 4) (a := inst.take 4) (s := inst.drop 4) ht
    (fun x ↦ ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I x)) l))
  rw [List.take_append_drop, hd, show 4 + (P + 1) = P + 5 by omega,
    show (2 : ℕ) ^ 4 = 16 by rfl] at hcol
  rw [← hcol]
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## Single-segment start mismatch table (`25` lanes in a `2^5` cube) -/

/-- All 25 output lanes of `roundsFrom 0 24 (I ·)` match `output` at `inst`. -/
def outClaimsTrue1 {F : Type} [Field F] [Algebra K F] (κ : ℕ) (I : ℕ → KeccakState)
    (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) = output.getD l 0

/-- The 25 lane mismatches, padded to `32` (`2^5`). -/
def startDelta1 {F : Type} [Field F] [Algebra K F] (κ : ℕ) (I : ℕ → KeccakState)
    (inst output : List F) (l : ℕ) : F :=
  if l < 25 then stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) + output.getD l 0 else 0

theorem claims_of_zeroOn1 {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (κ : ℕ) (I : ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDelta1 κ I inst output) [] 5) :
    outClaimsTrue1 κ I inst output := by
  rw [zeroOnF_nil] at hz
  intro l hl
  have h := hz l (by omega)
  rw [startDelta1, if_pos hl] at h
  exact addF_eq_zero_iff.1 h

theorem zeroOn_of_firstT {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (P : ℕ) (I : ℕ → KeccakState) {inst lanesPt output : List F}
    (hi : inst.length = P + 5) (hl : lanesPt.length = 5) (ho : output.length = 25)
    (htrue : ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P (firstClaimT inst lanesPt output)) :
    ZeroOnF (startDelta1 (P + 5) I inst output) lanesPt 5 := by
  rw [zeroOnF_full _ hl]
  rw [ClaimTrueF, firstClaimT_sum P I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  change dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hdot] at htrue
  rw [show 2 ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have hzero : ∑ x ∈ range 7, eqAtF lanesPt (25 + x) * startDelta1 (P + 5) I inst output (25 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [startDelta1, if_neg (by omega), mul_zero]
  rw [hzero, add_zero]
  have hsum : ∑ l ∈ range 25, eqAtF lanesPt l * startDelta1 (P + 5) I inst output l =
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK (P + 5) inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    rw [startDelta1, if_pos (Finset.mem_range.1 hl'), mul_add]
  rw [hsum, ← htrue, CharTwo.add_self_eq_zero]

/-! ## Four digest lanes with a five-coordinate zero test

Keep the five-draw statement. Extend the mismatch on lanes 0 through 3
by zero to all 32 indices. Its evaluation at the full random point is
the evaluation at the digest point multiplied by a common scalar.
No division by that scalar is required. -/

def digestDelta (κ : ℕ) (I : ℕ → KeccakState) (inst output : List E2) (l : ℕ) : E2 :=
  if l < 4 then startDelta1 κ I inst output l else 0

def digestClaims (κ : ℕ) (I : ℕ → KeccakState) (inst output : List E2) : Prop :=
  ∀ l < 4, stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) = output.getD l 0

theorem digestClaims_of_zero (κ : ℕ) (I : ℕ → KeccakState) (inst output : List E2)
    (hz : ZeroOnF (digestDelta κ I inst output) [] 5) :
    digestClaims κ I inst output := by
  rw [zeroOnF_nil] at hz
  intro l hl
  have h := hz l (by omega)
  rw [digestDelta, if_pos hl, startDelta1, if_pos (by omega)] at h
  exact addF_eq_zero_iff.1 h

theorem digest_zero_on (P : ℕ) (I : ℕ → KeccakState) {inst lanes output : List E2}
    (hi : inst.length = P + 5) (hl : lanes.length = 5) (ho : output.length = 25)
    (htrue : ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P
      (firstClaimT inst (digestPt lanes) output)) :
    ZeroOnF (digestDelta (P + 5) I inst output) lanes 5 := by
  have hp : (lanes.take 2).length = 2 := by simp [hl]
  have hd : (digestPt lanes).length = 5 := by simp [digestPt, hl]
  have h := zeroOn_of_firstT P I hi hd ho htrue
  rw [zeroOnF_full _ hd] at h
  rw [zeroOnF_full _ hl]
  have hz (q : ℕ) (hq : q < 8) :
      eqAtF ([0, 0, 0] : List E2) q = if q = 0 then 1 else 0 := by
    interval_cases q <;> simp [eqAtF_succ]
  apply Eq.trans (b := eqAtF (lanes.drop 2) 0 *
    (∑ l ∈ range (2^5), eqAtF (digestPt lanes) l * startDelta1 (P+5) I inst output l))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hlt := Finset.mem_range.mp hl'
    rw [digestPt, eqAtF_append, hp, show (2 : ℕ)^2 = 4 by rfl, hz _ (by omega)]
    by_cases h4 : l < 4
    · have he : eqAtF lanes l = eqAtF (lanes.take 2) l * eqAtF (lanes.drop 2) 0 := by
        conv => lhs; rw [← List.take_append_drop 2 lanes, eqAtF_append]
        rw [hp, Nat.div_eq_of_lt (show l < 2^2 by omega)]
      rw [digestDelta, if_pos h4, if_pos (by omega), he, mul_one]
      ring
    · rw [digestDelta, if_neg h4, if_neg (by omega), mul_zero, mul_zero, zero_mul, mul_zero]
  · rw [h, mul_zero]

/-! ## The zero-midstate `16:1` RMFE head in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- What the zero-midstate tree head leaves: `lanes.length = 5`, `ClaimShapeF P`, and doom of
"the claim after 24 layers holds of the inputs `I`". -/
abbrev HeadPost (P : ℕ) (I : β → ℕ → KeccakState) (R : β → Prop)
    (out : TreeHeadOut) (hist : List Ev) : Prop :=
  out.lanes.length = 5 ∧ ClaimShapeF P out.claim ∧
    Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I q x) 24) P out.claim ∧ R q) hist

/-- K1b helper (was K1z's): `eq` at three zero coordinates is the indicator of index `0`. -/
theorem eqAtF_zeros3T {v : ℕ} (hv : v < 8) : eqAtF ([0, 0, 0] : List E2) v = if v = 0 then 1 else 0 := by
  interval_cases v <;> simp [eqAtF_succ]

/-- **K1z's first claim's weights vanish from `256` on** (lanes `≥ 4`; any `a` of at most two coordinates):
layer 0's position rounds 9–11 are vacuous. -/
theorem firstWeightsF_lanePt2 {a : List E2} (ha : a.length ≤ 2) (j : ℕ) (hj : 256 ≤ j) :
    (firstWeightsF (a ++ [0, 0, 0])).getD j 0 = 0 := by
  rw [firstWeightsF, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < Lvm.keccakBits
  · have h' : j < 1600 := h
    rw [List.getElem?_range h, Option.map_some, Option.getD_some, eqKernelF_getD]
    split_ifs with hlt
    · have hlen : (a ++ [0, 0, 0]).length = a.length + 3 := by simp
      rw [hlen] at hlt
      have key : ∀ k, k ≤ 2 → j / 64 < 2 ^ (k + 3) →
          eqAtF ([0, 0, 0] : List E2) (j / 64 / 2 ^ k) = 0 := by
        intro k hk hk'
        have hv : j / 64 / 2 ^ k < 8 ∧ j / 64 / 2 ^ k ≠ 0 := by
          interval_cases k <;> norm_num at hk' ⊢ <;> omega
        rw [eqAtF_zeros3T hv.1, if_neg hv.2]
      rw [eqAtF_append, key a.length ha hlt, mul_zero, zero_mul]
    · rw [zero_mul]
  · rw [List.getElem?_eq_none (by simpa using not_lt.1 h)]
    rfl

theorem firstClaimT_weightsK {F : Type} [Field F] [Algebra K F] (inst lanesPt output : List F) :
    (firstClaimT inst lanesPt output).weights = firstWeightsF lanesPt := by
  simp only [firstClaimT]

def kHead6Flat (P : ℕ) (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layer6ShK Shape.tape (Shape.tape.logSteps P) 0 (firstClaimT inst (digestPt lanes) output) >>= fun c0 ↦
  layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 1 (22 + 1)) c0 >>=
    fun claim ↦
  pure ⟨lanes, claim⟩

theorem kHead6_flat (P : ℕ) (inst output : List E2) :
    kHead6 (P + 5) inst output = kHead6Flat P inst output := by
  simp only [kHead6, kHead6Flat, layer6K_eq, layers6_eq, Shape.tape_logSteps]

open Classical in
/-- **Zero-midstate `16:1` RMFE head (`kHead6 (P + 5)`, `Shape.tape`)**: from doom of
`digestClaims ∧ R` to `HeadPost`. -/
noncomputable def headSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (P : ℕ)
    {inst output : List E2} (hi : inst.length = P + 5) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : errG gC2 2 + T ≤ εS) :
    Spec (kHead6 (P + 5) inst output)
      (Doomed C (fun q ↦ digestClaims (P + 5) (I q) inst output ∧ R q))
      (HeadPost (C := C) P I R) εS 0 T :=
  Spec.congr (kHead6_flat P inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ digestDelta (P + 5) (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveF δ R 5) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 5 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ ⟨digestClaims_of_zero (P + 5) (I q) inst output hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
    have ha : (lanes.take 2).length = 2 := by simp [hl]
    -- K1b: layer 0 with its position rounds 9–11 vacuous (the first claim's weights vanish from 256 on).
    ((layerSpec6K (T := 0) Shape.tape_ok hst hcard R (fun q ↦ statesOfS Shape.tape P (fun _ x ↦ I q x) 1) 0 P
        (firstClaimT inst (digestPt lanes) output) (firstClaimT_shape hi)
        (fun j hj ↦ by rw [firstClaimT_weightsK]; exact firstWeightsF_lanePt2 ha.le j hj) errG_c2).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hct, hR⟩ ↦
        ⟨hl.le, digest_zero_on P (I q) hi hl ho
          ((claimTrue_roundSF Shape.tape_ok P (fun _ x ↦ I q x) (show 0 < 24 by norm_num) _).2 hct), hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if hc0 : ClaimShapeF P c0 then
      ((layersSpec6 (T := T) Shape.tape_ok hst hcard R (fun q _ x ↦ I q x) P hT 22 1 rfl c0 hc0).mono
        (fun _ h' ↦ h'.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
      (Spec.ret (Post := HeadPost (C := C) P I R) (⟨lanes, claim⟩ : TreeHeadOut)).mono
        (fun _ hd ↦ ⟨hl, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc0 h'.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.K
