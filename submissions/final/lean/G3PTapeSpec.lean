import G3PArithmetic
import T24Spec
import Lvm6KTreeSpec

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS segStateS stAt tapeStates laneWord sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast Finset
open Lvm6 (Stack)
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

/-- Once all five lane coordinates are fixed, the zero test and first claim are equivalent. -/
theorem firstClaim_true_of_zeroOn (P : ℕ) (I : ℕ → KeccakState) {inst lp output : List E2}
    (hi : inst.length = P + 5) (hl : lp.length = 5) (ho : output.length = 25)
    (hz : ZeroOnF (laneDelta P inst output I) lp 5) :
    ClaimTrueF (tapeStates P I 0) P (firstClaimSF Shape.tape inst [] lp output 0) := by
  rw [zeroOnF_full _ hl] at hz
  rw [ClaimTrueF, firstClaim_sumE2 P I hi hl output]
  have hv : (firstClaimSF Shape.tape inst [] lp output 0).value =
      ∑ l ∈ range 25, eqAtF lp l * output.getD l 0 := by
    simp only [firstClaimSF]
    rw [eqKernelF_getD, ite_eq_left (by decide), show Shape.tape.segments - 1 = 0 from rfl]
    simp only [eqAtF_nil, zero_add, one_mul]
    rw [← ho, dot_eqKernelF lp output (by rw [hl, ho]; norm_num)]
  have ht : ∑ x ∈ range 7, eqAtF lp (25 + x) * laneDelta P inst output I (25 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [laneDelta, ite_eq_right (by omega), mul_zero]
  rw [show 2 ^ 5 = 25 + 7 from rfl, Finset.sum_range_add, ht, add_zero,
    Finset.sum_congr rfl (fun l hm ↦ by rw [laneDelta, ite_eq_left (Finset.mem_range.1 hm), mul_add]),
    Finset.sum_add_distrib] at hz
  rw [hv, add_eq_zero_iff_eq_neg.mp hz, CharTwo.neg_eq]

/-- FORMAT6's tape lane draw followed by the existing `layersSpec6` at the tape shape. -/
noncomputable def laneLayers24Spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → KeccakState) (P : ℕ) {inst output : List E2} (hi : inst.length = P + 5)
    (ho : output.length = 25) (hβ : errG gC2 2 + T ≤ εS) :
    Spec (gPoint gSeg 4 >>= fun lp ↦ layers6Sh Shape.tape (P + 5) (List.range 24)
      (firstClaimSF Shape.tape inst [] lp output 0))
      (Doomed C (fun q ↦ (∀ l < 25, stepMleF (P + 5) inst
        (fun x ↦ laneWord (keccakF1600 (Iq q x)) l) = output.getD l 0) ∧ R q))
      (fun claim h ↦ ClaimShapeF P claim ∧
        Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 24) P claim ∧ R q) h) εS 0 T :=
  let delta : β → ℕ → E2 := fun q ↦ laneDelta P inst output (Iq q)
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveF delta R 5) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) delta R 5 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hr⟩ ↦ ⟨laneDelta_of_zeroOn_nil P inst output (Iq q) hz, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lp ↦
  if hl : lp.length = 5 then
    let claim := firstClaimSF Shape.tape inst [] lp output 0
    have hpre : ∀ h, (lp.length = 5 ∧ Doomed C (ZeroAliveF delta R 5 lp) h) →
        Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 0) P claim ∧ R q) h := by
      intro h hh
      exact Doomed.mono hh.2 fun q hc ↦
        ⟨hl.le, laneDelta_zeroOn_of_first P (Iq q) hi hl ho hc.1, hc.2⟩
    -- The prefix rules use the direction from truth of the claim to the lane zero test.
    Spec.congr (layers24_eq P claim).symm <|
      (layers24Spec hst hcard R (fun q _ ↦ Iq q) P hβ claim (firstClaim_shapeE2 hi)).mono
        hpre (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Interpret the same input states with a formal top segment coordinate fixed to zero. -/
def padEndClaim (claim : KClaim E2) : KClaim E2 :=
  { claim with point := claim.point ++ [0] }

theorem treeEnd6_pad (P : ℕ) (claim : KClaim E2) (hlen : claim.point.length = P + 1) :
    treeEnd6 (P + 1) (padEndClaim claim) = treeEnd6 (P + 1) claim := by
  have hzero : (claim.point ++ [0]).getD (P + 1) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  have htop : (claim.point ++ [0]).getD P 0 = claim.point.getD P 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : P < claim.point.length)]
  have htake : (claim.point ++ [0]).take P = claim.point.take P := by
    exact List.take_append_of_le_length (by omega)
  simp only [treeEnd6, treeV', padEndClaim, Nat.add_sub_cancel, hzero, htop, htake,
    G3P.tapeSegmentDefault hlen]

theorem claimTrue_padTape (P : ℕ) (q : Stack) (claim : KClaim E2) (hlen : claim.point.length = P + 1) :
    ClaimTrueF (statesOfS Shape.tape P (fun _ ↦ inTree (P + 5) q) 24) P claim ↔
      ClaimTrueF (statesOfS Shape.v1 (P + 1) (Itree (P + 1 + 4) q) 12) (P + 1) (padEndClaim claim) := by
  have hsum := col_splitF (s := [0]) hlen (fun z ↦ ∑ i ∈ range 16, claim.mu.getD i 0 *
    ∑ j ∈ range 1600, claim.weights.getD j 0 * bitF
      (stAt (statesOfS Shape.v1 (P + 1) (Itree (P + 1 + 4) q) 12) (P + 1) z i j))
  simp only [List.length_singleton, pow_one, sum_two, eq1_zero, eq1_one, add_zero,
    one_mul, zero_mul, mul_zero] at hsum
  unfold ClaimTrueF claimSumF
  simp only [padEndClaim, hsum]
  apply Iff.of_eq
  apply congrArg (fun value : E2 ↦ claim.value = value)
  refine Finset.sum_congr rfl fun z hz ↦ congrArg (eqAtF claim.point z * ·) (Finset.sum_congr rfl fun i _ ↦
    congrArg (claim.mu.getD i 0 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  have hz' := Finset.mem_range.mp hz
  have hrow : i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P) = i + 16 * z := by
    rw [pow_add]
    calc
      _ = i + 16 * (z % 2 ^ P + 2 ^ P * (z / 2 ^ P)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  rw [stAt, stAt, Nat.div_eq_of_lt hz', Nat.mod_eq_of_lt hz']
  simp only [statesOfS, Shape.seg, Shape.step, Shape.v1, Shape.tape]
  change _ * bitF (sbit (inTree (P + 5) q
      (i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P))) j) =
    _ * bitF (sbit (inTree (P + 1 + 4) q (i + 16 * z)) j)
  rw [hrow]

/-- The parent's probabilistic end proof, transported through the zero segment coordinate. -/
noncomputable def tapeEndSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (stk : β → Stack) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim) (hT : T ≤ εS) :
    Spec (treeEnd6 (P + 1) claim)
      (Doomed C (fun q ↦ ClaimTrueF (tapeStates P (inTree (P + 5) (stk q)) 24) P claim ∧ R q))
      (fun en h ↦ en.ϱ.length = 11 ∧ en.pt.length = P + 5 + 6 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 6) (stk q) en.pt en.s ∧ R q) h) εS 0 T :=
  have hp : ClaimShapeF (P + 1) (padEndClaim claim) :=
    ⟨hshape.1, by simp [padEndClaim, hshape.2.1], hshape.2.2⟩
  have hpre : ∀ h, Doomed C (fun q ↦ ClaimTrueF (tapeStates P (inTree (P + 5) (stk q)) 24) P claim ∧ R q) h →
      Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.v1 (P + 1) (Itree (P + 1 + 4) (stk q)) 12)
        (P + 1) (padEndClaim claim) ∧ R q) h := by
    intro h hd
    exact Doomed.mono hd fun q ⟨hc, hr⟩ ↦ ⟨(claimTrue_padTape P (stk q) claim hshape.2.1).2 hc, hr⟩
  Spec.congr (treeEnd6_pad P claim hshape.2.1) <|
    (treeEndSpec hst hcard R stk (P + 1) (by omega) (padEndClaim claim) hp hT).mono
      hpre
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end R9T24
