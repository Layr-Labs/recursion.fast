-- New for lvm6 (Strike 2B): zero-midstate tree head (`kHead6`, `D = 24, S = 1`) in the doom
-- calculus: lane group `G(3) D(4)` (`5` coordinates), first claim, 24 unpacked layers.
import Lvm6KGroup
import Lvm6KStmt
import Lvm6KLayer
import LvmE2VKec

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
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
    (κ : ℕ) (I : ℕ → KeccakState) {inst lanesPt output : List F}
    (hl : lanesPt.length = 5) (ho : output.length = 25)
    (htrue : ClaimTrueT (statesOfT I 0) κ (firstClaimT inst lanesPt output)) :
    ZeroOnF (startDelta1 κ I inst output) lanesPt 5 := by
  rw [zeroOnF_full _ hl]
  rw [ClaimTrueT, firstClaimT_sum κ I hl] at htrue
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
  have hzero : ∑ x ∈ range 7, eqAtF lanesPt (25 + x) * startDelta1 κ I inst output (25 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [startDelta1, if_neg (by omega), mul_zero]
  rw [hzero, add_zero]
  have hsum : ∑ l ∈ range 25, eqAtF lanesPt l * startDelta1 κ I inst output l =
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    rw [startDelta1, if_pos (Finset.mem_range.1 hl'), mul_add]
  rw [hsum, ← htrue, CharTwo.add_self_eq_zero]

/-! ## The zero-midstate head in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- What the zero-midstate tree head leaves: `lanes.length = 5`, `ClaimShapeT κ`, and doom of
"the claim after 24 layers holds of the inputs `I`". -/
abbrev HeadPost (κ : ℕ) (I : β → ℕ → KeccakState) (R : β → Prop)
    (out : TreeHeadOut) (hist : List Ev) : Prop :=
  out.lanes.length = 5 ∧ ClaimShapeT κ out.claim ∧
    Doomed C (fun q ↦ ClaimTrueT (statesOfT (I q) 24) κ out.claim ∧ R q) hist

def kHead6Flat (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layers6 (List.range' 0 (23 + 1)) (firstClaimT inst lanes output) >>= fun claim ↦
  pure ⟨lanes, claim⟩

theorem kHead6_flat (inst output : List E2) : kHead6 inst output = kHead6Flat inst output := by
  have h : List.range 24 = List.range' 0 (23 + 1) := by rw [List.range_eq_range']
  simp only [kHead6, kHead6Flat, h]

open Classical in
/-- **Zero-midstate head (`kHead6`, `D = 24, S = 1`)**: from doom of `outClaimsTrue1 ∧ R` to `HeadPost`. -/
noncomputable def headSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (κ : ℕ)
    {inst output : List E2} (hi : inst.length = κ) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : errG gC2 2 + T ≤ εS) :
    Spec (kHead6 inst output)
      (Doomed C (fun q ↦ outClaimsTrue1 κ (I q) inst output ∧ R q))
      (HeadPost (C := C) κ I R) εS 0 T :=
  Spec.congr (kHead6_flat inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDelta1 κ (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveF δ R 5) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 5 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ ⟨claims_of_zeroOn1 κ (I q) inst output hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
    ((layersSpec6 (T := T) hst hcard R I κ hT 23 0 rfl (firstClaimT inst lanes output) (firstClaimT_shape hi)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hct, hR⟩ ↦
        ⟨hl.le, zeroOn_of_firstT κ (I q) hl ho hct, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
    (Spec.ret (Post := HeadPost (C := C) κ I R) (⟨lanes, claim⟩ : TreeHeadOut)).mono
      (fun _ hd ↦ ⟨hl, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.K
