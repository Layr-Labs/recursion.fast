-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R16Step
import LvmE2VSpecTape
import Lvm6KTreeSpec
import Lvm6KTree
/-
R9 (CryptoOps RECURSION): an existing theorem retained for the T24 tree program (no new proof work).

PR #46's `layersSpec6` (`Lvm6KLayer.lean`, unchanged in PR #77) is the soundness statement of the normalized
FORMAT6 layers at *any* GKR shape `sh` with `sh.Ok`. Instantiated at upstream's `Shape.tape` (`24 × 1`,
`Shape.tape_ok`), it covers exactly the 24-layer program `treeProg24` runs (`layers24_eq`), from a first claim
of the shape `firstClaim24` produces (`firstClaim24_shape`, by PR #40/#46's `firstClaim_shapeE2`).

What this does NOT cover: the head's lane group `G(3) D(4)` (the parent's `gPoint` at 4 further draws, not
upstream `tapeGkrE2`'s five ground samples), the input end at a claim without a segment coordinate, the gadget
(`treeG24`) re-executing the program (the parent's CB-1 `treeHar` has no T24 counterpart yet), and every
node-level statement. Those are G3 obligations. Model-assisted (claude-opus-5-5).
-/

set_option autoImplicit false

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

/-- `treeProg24`'s layers at `κ = P + 5` are `layersSpec6`'s program at the tape shape. -/
theorem layers24_eq (P : ℕ) (claim : KClaim E2) :
    layers6Sh Shape.tape (P + 5) (List.range 24) claim =
      layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 0 (23 + 1)) claim := by
  rw [Shape.tape_logSteps, List.range_eq_range']

/-- `treeProg24`'s first claim has `ClaimShapeF P` when `ρ` has `P + 4` coordinates (`κ = P + 5`). -/
theorem firstClaim24_shape {P : ℕ} (v : HeadV24) (hρ : v.2.1.length = P + 4) :
    ClaimShapeF P (firstClaim24 v) := by
  unfold firstClaim24
  exact firstClaim_shapeE2 (by simp [hρ])

/-- **PR #46's shape-generic layer soundness, at the tape shape**: doom of "the claim holds of the states
before round 0" to doom of "the returned claim holds of the inputs' states after 24 rounds"; every group
`≤ εS`; groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layers24Spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ) (hβ : errG gC2 2 + T ≤ εS) (claim : KClaim E2)
    (hs : ClaimShapeF P claim) :
    Spec (layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 0 (23 + 1)) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) 0) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) Shape.tape.depth) P c ∧ R q) h) εS 0 T :=
  layersSpec6 Shape.tape_ok hst hcard R Iq P hβ 23 0 rfl claim hs


/-! ## K1b: layer 0 with vacuous position rounds 9–11

Under K1z, layer 0's claim has weights `eq((r₀, r₁, 0, 0, 0), lane) · x^z`, zero from position `2^8` on. Its
position rounds 9–11 (lane bits `b₂, b₃, b₄`) still read their messages and draw their challenges, but the
verifier ignores both (`sumcheckVacE2 gC3 _ 4 8 3`): the claim is kept and the point passed on is
`r₁ … r₈ ++ [0, 0, 0]`. The algebra is `FXF_vac_family` (`LvmE2VSpecTape`), the rule `sumcheckVacSpec`
(`LvmE2VZero`); the programs `layer6ShK`, `treeEnd6K` and `treeProg24` are `T24Core`'s. -/

/-- K1b: the claim's weights vanish on every position `j ≥ 256` (lanes `≥ 4`). -/
def LowLanesF (claim : KClaim E2) : Prop := ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0

/-- K1b: K1z's first claim (lane point `lp.take 2 ++ [0, 0, 0]`) has low lanes only. -/
theorem firstClaim24_lowLanes (inst output lp : List E2) :
    LowLanesF (firstClaimSF Shape.tape inst [] (lp.take 2 ++ [0, 0, 0]) output 0) :=
  fun j hj ↦ by
    have hw : (firstClaimSF Shape.tape inst [] (lp.take 2 ++ [0, 0, 0]) output 0).weights =
        firstWeightsF (lp.take 2 ++ [0, 0, 0]) := by simp only [firstClaimSF]
    rw [hw]
    exact firstWeightsF_lanePt2 (a := lp.take 2) (by simp) j hj

set_option maxRecDepth 4000 in
open Classical in
/-- **K1b: layer 0's soundness** (`layerSpec6` on `layer6ShK`): the same statement and groups, for a claim with
low lanes only. -/
noncomputable def layerSpec6K {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hlow : LowLanesF claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6ShK sh (sh.logSteps P) step claim)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) P claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkF hsh (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun s q ↦ polyEvalF product s = (GpolyF (Tq q) P claim.point claim.weights).eval s ∧ R q)
      (errG gC46 46) (fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, hs.2.1⟩).trans
            (s_escapeG (by norm_num) hlen (natDegree_GpolyF _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c46).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
      fun s ↦
    ((packGNSpec (T := 0) hst hcard R
      (EqFamilyF.mono (FPF_eqFamily P s claim.weights Tq claim.point hshape.2.1) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point [] (polyEvalF product s) rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, FPF_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.length = P + 1 then
      ((sumcheckVacSpec (T := 0) hst hcard R
        (FXF_plainFamily P s claim.weights Tq res.2 1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) zero_le errG_c3 8 3 [] res.1 (by simp)
        (FXF_vac_family Tq P s claim.weights hlow res.2 1)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpecE2N hst hcard R Tq P claim hshape s res.2 hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 8 + 3 ∧ res2.1.drop 8 = List.replicate 3 0 ∧ Doomed C _ _) ↦
            Doomed.mono hd.2.2 fun q ⟨hv, hR⟩ ↦
              ⟨by rw [hv, List.nil_append, FXF_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end R9T24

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

/-! ### K1b: the input end with vacuous rounds 9–11

With the segment coordinate `r'_seg = 0`, the end's weight `wtX 0 = pwT` has no slot `≥ 8`, so the family `FeF` at a
slot bit `3 … 5` (sumcheck variable `≥ 8`) set to `1` is zero: `treeEnd6K`'s last three rounds are vacuous. -/

/-- With `r'_seg = 0` the input end's weight vanishes from index `256` (slot `≥ 8`) on. -/
theorem aE_hi_zero (rt : E2) (mu w : List E2) (z : ℕ) {n : ℕ} (hn : 256 ≤ n) : aE rt 0 mu w z n = 0 := by
  simp [aE, wtX, pwT, pwP, pwL, show ¬ (n / 32 < 8) by omega, show ¬ (n / 32 < 4) by omega]

/-- **K1b: the input end's vacuous rounds**: at `r'_seg = 0` the family at a variable `≥ 8` set to `1` is zero. -/
theorem FeF_one_eq_zero (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) (b : List E2)
    (h8 : 8 ≤ b.length) : FeF P q rm rt 0 mu w (b ++ [1]) = 0 := by
  unfold FeF cubeSumF
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  have hA : ∀ post : List E2, ∑ n ∈ range (2 ^ 11), eqAtF (b ++ 1 :: post) n * aE rt 0 mu w z n = 0 :=
    fun post ↦ Finset.sum_eq_zero fun n _ ↦ by
      by_cases hn : n < 2 ^ b.length
      · rw [eqAtF_one_of_lt b post hn, zero_mul]
      · rw [aE_hi_zero rt mu w z (le_trans (by norm_num)
          ((Nat.pow_le_pow_right (by norm_num) h8).trans (not_lt.1 hn))), mul_zero]
  rw [List.append_assoc, List.singleton_append, hA, zero_mul]

/-- **K1b: row 10 of the tree batch** (`treeEnd6K`): `treeEndSpec`'s statement for the input end with vacuous
rounds 9–11, at a claim whose segment coordinate is `0`. Same groups (8 plain rounds `(2, 2)`; the vacuous
challenges escape at `0`). -/
noncomputable def treeEndSpecK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (stk : β → Stack) (P : ℕ) (hP : 1 ≤ P) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hseg : claim.point.getD P 0 = 0) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (treeEnd6K P claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.v1 P (Itree (P + 4) (stk q)) 12) P claim ∧ R q))
      (fun en hist ↦ en.ϱ.length = 11 ∧ en.pt.length = P + 4 + 6 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 4 + 6) (stk q) en.pt en.s ∧ R q) hist) εS 0 T :=
  ((sumcheckVacSpec (T := 0) hst hcard R
      (FeF_plain P stk (claim.point.take (P - 1)) (claim.point.getD (P - 1) 0) (claim.point.getD P 0)
        claim.mu claim.weights) (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num)
      zero_le errG_c2 8 3 [] (treeV' P claim) (by simp)
      (fun q b hb _ ↦ by
        simp only [hseg]
        exact FeF_one_eq_zero P (stk q) _ _ _ _ b (by simpa using hb))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨claimTrue_of_treeV' hP (stk q) claim hshape hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 11 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ lv.2 = FeF P (stk q)
        (claim.point.take (P - 1)) (claim.point.getD (P - 1) 0) (claim.point.getD P 0) claim.mu
        claim.weights ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ SlicesTrue6 (P + 4 + 6) (stk q)
        (lv.1.take 4 ++ claim.point.take (P - 1) ++ [lv.1.getD 4 0] ++ lv.1.drop 5) s ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]; exact final_tree hP (stk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, lv.1.take 4 ++ claim.point.take (P - 1) ++ [lv.1.getD 4 0] ++ lv.1.drop 5, s⟩ :
        EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.2.1]; omega, hd.1, hd.2⟩) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- Interpret the same input states with a formal top segment coordinate fixed to zero. -/
def padEndClaim (claim : KClaim E2) : KClaim E2 :=
  { claim with point := claim.point ++ [0] }

theorem treeEnd6K_pad (P : ℕ) (claim : KClaim E2) (hlen : claim.point.length = P + 1) :
    treeEnd6K (P + 1) (padEndClaim claim) = treeEnd6K (P + 1) claim := by
  have hzero : (claim.point ++ [0]).getD (P + 1) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  have htop : (claim.point ++ [0]).getD P 0 = claim.point.getD P 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : P < claim.point.length)]
  have htake : (claim.point ++ [0]).take P = claim.point.take P := by
    exact List.take_append_of_le_length (by omega)
  simp only [treeEnd6K, treeV', padEndClaim, Nat.add_sub_cancel, hzero, htop, htake,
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

/-- The parent's probabilistic end proof, transported through the zero segment coordinate (K1b: on `treeEnd6K`; the
zero segment coordinate makes its rounds 9–11 vacuous). -/
noncomputable def tapeEndSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (stk : β → Stack) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim) (hT : T ≤ εS) :
    Spec (treeEnd6K (P + 1) claim)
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
  have hseg : (padEndClaim claim).point.getD (P + 1) 0 = 0 := by
    have hlen : claim.point.length = P + 1 := hshape.2.1
    show (claim.point ++ [0]).getD (P + 1) 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  Spec.congr (treeEnd6K_pad P claim hshape.2.1) <|
    (treeEndSpecK hst hcard R stk (P + 1) (by omega) (padEndClaim claim) hp hseg hT).mono
      hpre
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end R9T24

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6 Lvm6.K
open Lvm.ASM (εS)
open RecursionFast Finset
open scoped ENNReal

/-- The output lane of a tape row, computed directly from its input. -/
def outW24 (κ : ℕ) (q : Stack) (x m : ℕ) : K := laneWord (keccakF1600 (inTree κ q x)) m

theorem outW24_eq (N : ℕ) (q : Stack) (x m : ℕ) :
    K.lane (outW24 (N + 1) q x m) = rowOut N q x m := by
  rw [outW24, Lvm.KSponge.keccakF1600_eq, inTree_eq_rowIn]
  rfl

def tabL24 (κ : ℕ) (Q : Stack) (δ : List K) (m k : ℕ) : E2 :=
  kF (Q (k + 2 ^ κ * m)) + kF (outW24 κ Q (2 * k) m) + (if k = 0 then kF (δ.getD m 0) else 0)

def tabR24 (κ : ℕ) (Q : Stack) (m k : ℕ) : E2 :=
  kF (Q (k + 2 ^ κ * (4 + m))) + kF (outW24 κ Q (2 * k + 1) m)

def wireTabs24 (κ : ℕ) (Q : Stack) (δ : List K) : List (ℕ → E2) :=
  (List.range 4).map (tabL24 κ Q δ) ++ (List.range 4).map (tabR24 κ Q)

theorem mem_wireTabs24 {κ : ℕ} {Q : Stack} {δ : List K} {t : ℕ → E2} (ht : t ∈ wireTabs24 κ Q δ) :
    (∃ m < 4, t = tabL24 κ Q δ m) ∨ ∃ m < 4, t = tabR24 κ Q m := by
  simpa only [wireTabs24, List.mem_append, List.mem_map, List.mem_range, eq_comm] using ht

variable {β : Type}

def AliveR24 (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (pre : List E2) (q : β) : Prop :=
  pre.length ≤ κ - 1 ∧ (∀ t ∈ wireTabs24 κ (stk q) δ, ZeroOnF t pre (κ - 1)) ∧ RootOk κ (stk q) h ∧ R q

def AliveU24 (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (ρ dd : List E2)
    (u : E2) (q : β) : Prop :=
  WireOk κ (stk q) δ ρ dd ∧ RootOk κ (stk q) h ∧
    (∀ m < 4, stepMleK κ (u :: ρ) (fun x ↦ outW24 κ (stk q) x m) = (oLow u dd).getD m 0) ∧ R q

theorem treeOkAt_of_aliveR24 {N : ℕ} {stk : β → Stack} {h : Digest} {R : β → Prop} {δ : List K} {q : β}
    (ha : AliveR24 (N + 1) stk h R δ [] q) : TreeOkAt N (stk q) h ∧ R q := by
  obtain ⟨_, hz, hroot, hR⟩ := ha
  have hab : ∀ t ∈ wireTabs24 (N + 1) (stk q) δ, ∀ r < 2 ^ N, t r = 0 := by
    intro t ht
    exact (zeroOnF_nil t N).mp (by simpa only [Nat.add_sub_cancel] using hz t ht)
  refine ⟨⟨fun r hr hb m hm ↦ ?_, fun r hr m hm ↦ ?_, fun m hm ↦ ?_⟩, hR⟩
  · have htab : tabL24 (N + 1) (stk q) δ m ∈ wireTabs24 (N + 1) (stk q) δ :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hm))
    have hh := hab _ htab r (by simpa only [Nat.add_sub_cancel] using hb)
    rw [tabL24, ite_eq_right (by omega), add_zero] at hh
    rw [slot, kF_inj (eq_of_add_zero hh), outW24_eq]
  · have htab : tabR24 (N + 1) (stk q) m ∈ wireTabs24 (N + 1) (stk q) δ :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hm))
    have hh := hab _ htab r (by simpa only [Nat.add_sub_cancel] using hr)
    rw [tabR24] at hh
    rw [slot, kF_inj (eq_of_add_zero hh), outW24_eq]
  · rw [slot, zero_add, hroot m hm]
    rfl

theorem aliveR24_escape {N : ℕ} (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K)
    (acc : List E2) (q : β) (hq : ¬ AliveR24 (N + 1) stk h R δ acc q) :
    avgE (fun c ↦ indE (powOK 0 c ∧ AliveR24 (N + 1) stk h R δ (acc ++ [e2OfE c]) q)) ≤ errG 0 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG 0 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have hN : N + 1 - 1 = N := by omega
  simp only [AliveR24, hN] at hq ⊢
  by_cases hl : acc.length < N
  · by_cases hRR : RootOk (N + 1) (stk q) h ∧ R q
    · have : ¬ ∀ t ∈ wireTabs24 (N + 1) (stk q) δ, ZeroOnF t acc N :=
        fun hz ↦ hq ⟨hl.le, hz, hRR.1, hRR.2⟩
      push_neg at this
      obtain ⟨t, ht, hnz⟩ := this
      exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1 t ht⟩).trans
        (zeroOnG_escape (g := 0) (by norm_num) t hl hnz)
    · exact zero_bound _ fun c hc ↦ hRR ⟨hc.2.2.2.1, hc.2.2.2.2⟩
  · exact zero_bound _ fun c hc ↦ by
      have := hc.2.1
      rw [List.length_append, List.length_singleton] at this
      omega

theorem aliveU24_escape {N g : ℕ} (hg : g ≤ 64) (stk : β → Stack) (h : Digest) (R : β → Prop)
    (δ : List K) {ρ : List E2} (hρ : ρ.length = N) (dd : List E2) (q : β)
    (hq : ¬ AliveR24 (N + 1) stk h R δ ρ q) :
    avgE (fun c ↦ indE (powOK g c ∧ AliveU24 (N + 1) stk h R δ ρ dd (e2OfE c) q)) ≤ errG g 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG g 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  by_cases hW : WireOk (N + 1) (stk q) δ ρ dd ∧ RootOk (N + 1) (stk q) h ∧ R q
  swap
  · exact zero_bound _ fun c hc ↦ hW ⟨hc.2.1, hc.2.2.1, hc.2.2.2.2⟩
  obtain ⟨⟨hWL, hWR⟩, hroot, hR⟩ := hW
  have hN : N + 1 - 1 = N := by omega
  have : ¬ ∀ t ∈ wireTabs24 (N + 1) (stk q) δ, ZeroOnF t ρ N := fun hz ↦
    hq ⟨by rw [hρ]; omega, by rwa [hN], hroot, hR⟩
  push_neg at this
  obtain ⟨t, ht, hnz⟩ := this
  rw [zeroOnF_full _ hρ] at hnz
  set Q := stk q
  rcases mem_wireTabs24 ht with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · -- (W) left
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * m))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabL24 (N + 1) Q δ m k =
        S + D0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      simp only [tabL24, mul_add, Finset.sum_add_distrib, sum_eq_mul_ite, S, D0]
    have hS : S = dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      rw [← hWL m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; linear_combination hab.1 + eqAtF ρ 0 * kF (δ.getD m 0) * h2))
      (fun u ↦ AliveU24 (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2
  · -- (W) right
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * (4 + m)))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabR24 (N + 1) Q m k = S + D1 := by
      simp only [tabR24, mul_add, Finset.sum_add_distrib, S, D1]
    have hS : S = dd.getD (4 + m) 0 := by
      rw [← hWR m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; exact hab.2))
      (fun u ↦ AliveU24 (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2

end R9T24

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- Keep the lane point in the tape reduction's output for the tree HAR interface. -/
def laneLayersPair24 (P : ℕ) (inst output : List E2) : VerifierProgram (List E2 × KClaim E2) :=
  gPoint gSeg 4 >>= fun lp ↦
  layer6ShK LeanVM.Protocol.KeccakGkr.Shape.tape (P + 5) 0
    (firstClaimSF LeanVM.Protocol.KeccakGkr.Shape.tape inst [] (lp.take 2 ++ [0, 0, 0]) output 0) >>= fun c0 ↦
  layers6Sh LeanVM.Protocol.KeccakGkr.Shape.tape (P + 5) (List.range' 1 23) c0 >>= fun claim ↦ pure (lp, claim)

open LeanVM.Protocol.KeccakGkr (Shape tapeStates)

open Classical in
/-- **The lane group and layers (K1z, K1b)**: the lane group still draws five coordinates (`G(3) D(4)`), the first
claim uses `lp.take 2 ++ [0, 0, 0]`, so the zero test covers the output lanes `0–3` at two variables (the only lanes
the wire and root claims read); layer 0's position rounds 9–11 are vacuous (`layerSpec6K`). The doom predicate reads the first two coordinates (`ZeroAliveTakeF … 2`); a
later coordinate cannot revive a doomed candidate, so the group's error is `errG 0 1` per coordinate as before. -/
noncomputable def laneLayersPairSpec24 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → KeccakState) (P : ℕ) {inst output : List E2} (hi : inst.length = P + 5)
    (ho : output.length = 25) :
    Spec (laneLayersPair24 P inst output)
      (Doomed C (fun q ↦ (∀ l < 4, stepMleF (P + 5) inst
        (fun x ↦ laneWord (keccakF1600 (Iq q x)) l) = output.getD l 0) ∧ R q))
      (fun out h ↦ ClaimShapeF P out.2 ∧
        Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 24) P out.2 ∧ R q) h) εS 0 0 :=
  let delta : β → ℕ → E2 := fun q ↦ laneDelta4 P inst output (Iq q)
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveTakeF delta R 2) (errG 0 1)
      (fun acc q hq ↦ zeroAliveTakeG_escape (g := 0) (by norm_num) delta R 2 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hr⟩ ↦ ⟨laneDelta4_of_zeroOn_nil P inst output (Iq q) hz, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lp ↦
  if hl : lp.length = 5 then
    let claim := firstClaimSF Shape.tape inst [] (lp.take 2 ++ [0, 0, 0]) output 0
    have ha : (lp.take 2).length = 2 := by simp [hl]
    have hpre : ∀ h, (lp.length = 5 ∧ Doomed C (ZeroAliveTakeF delta R 2 lp) h) →
        Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 0) P claim ∧ R q) h := by
      intro h hh
      exact Doomed.mono hh.2 fun q hc ↦
        ⟨ha.le, laneDelta4_zeroOn_of_first P (Iq q) hi ha ho hc.1, hc.2⟩
    ((layerSpec6K (T := 0) Shape.tape_ok hst hcard R (fun q ↦ LeanVM.Protocol.KeccakGkr.statesOfS Shape.tape P (fun _ ↦ Iq q) 1) 0 P
        claim (firstClaim_shapeE2 hi) (firstClaim24_lowLanes inst output lp) errG_c2).mono
      (fun h hh ↦ Doomed.mono (hpre h hh) fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok P (fun _ ↦ Iq q) (d := 0) (by show 0 < 24; norm_num) claim).2 hc, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if hc : ClaimShapeF P c0 then
      ((layersSpec6 Shape.tape_ok hst hcard R (fun q _ ↦ Iq q) P errG_c2' 22 1 rfl c0 hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
          Spec.ret (Post := fun out h ↦ ClaimShapeF P out.2 ∧
            Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 24) P out.2 ∧ R q) h) (lp, c)
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Tape row count as `P+5`, with the input end's `P+1` row coordinates. -/
def treeFlat24 (P : ℕ) : VerifierProgram TreeOut24 :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (P + 3) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  laneLayersPair24 P (u :: ρ) (oLow u dd ++ o') >>= fun out ↦
  treeEnd6K (P + 1) out.2 >>= fun en ↦ pure ⟨(δ, ρ, dd, u, o', out.1), out.2, en⟩

theorem treeFlat24_eq (P : ℕ) : treeProg24 (P + 5) = treeFlat24 P := by
  simp only [treeProg24, treeHeadProg24, treeFlat24, laneLayersPair24, firstClaim24, bind_assoc, pure_bind,
    show P + 5 - 2 = P + 3 by omega, G3P.tapeEndWidth]

/-- Root, wire and slice claims left by the tree reduction. -/
def TreeClaims24 (κ : ℕ) (stk : Stack) (h : Digest) (t : TreeOut24) : Prop :=
  SlicesTrue6 (κ + 6) stk t.en.pt t.en.s ∧ WireOk κ stk t.v.1 t.v.2.1 t.v.2.2.1 ∧ RootOk κ stk h

open Classical in
/-- The tape tree reduction with the circuit's reads, grinds and precise logical outputs. -/
noncomputable def treeTapeSpec (hst : Stable C) (hcard : ∀ hist, (C hist).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) (P : ℕ) (hP : P + 4 ≤ 28) :
    Spec (treeProg24 (P + 5)) (Doomed C (fun q ↦ TreeOkAt (P + 4) (stk q) h ∧ R q))
      (fun t hist ↦ t.v.2.1.length = P + 4 ∧ t.en.pt.length = P + 5 + 6 ∧ t.en.s.length = 64 ∧
        Doomed C (fun q ↦ TreeClaims24 (P + 5) (stk q) h t ∧ R q) hist) εS 0 T :=
  Spec.congr (treeFlat24_eq P).symm <|
  (kReadsSpec (T := 0) hst (fun q ↦ TreeOkAt (P + 4) (stk q) h ∧ R q) zero_le 3).bind' fun δ ↦
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (P + 3)
      (AliveR24 (P + 4 + 1) stk h R δ) (errG 0 1)
      (fun acc q hq ↦ aliveR24_escape (N := P + 4) stk h R δ acc q hq)
      εS_lt_one (grp_le (grp_rho hP))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkAt_of_aliveR24 ha)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = P + 4 then
    ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR24 (P + 5) stk h R δ ρ q) zero_le 7).mono
      (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun dd ↦
    ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR24 (P + 5) stk h R δ ρ q)
        (fun u q ↦ AliveU24 (P + 5) stk h R δ ρ dd u q) (errG gU 1)
        (fun q hq ↦ aliveU24_escape (N := P + 4) (by norm_num) stk h R δ hρ dd q hq) errG_c1).mono
      (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun u ↦
    (e2ReadsSpec (T := 0) hst (fun q ↦ AliveU24 (P + 5) stk h R δ ρ dd u q) zero_le 20).bind' fun o' ↦
    if ho : o'.length = 21 then
      let R' : β → Prop := fun q ↦ WireOk (P + 5) (stk q) δ ρ dd ∧ RootOk (P + 5) (stk q) h ∧ R q
      ((laneLayersPairSpec24 hst hcard R' (fun q ↦ inTree (P + 5) (stk q)) P
          (inst := u :: ρ) (output := oLow u dd ++ o')
          (by simp [hρ]) (by simp [oLow, ho])).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hw, hr, hR⟩ ↦
          ⟨hw, hr, fun m hm ↦ by
            have he := hout m hm
            rwa [oLow_append_getD u dd o' hm] at he, hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun out ↦
      if hc : ClaimShapeF P out.2 then
        ((tapeEndSpec hst hcard R' stk P out.2 hc hT).mono
          (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun en ↦
          (Spec.ret (Post := fun t hist ↦ t.v.2.1.length = P + 4 ∧ t.en.pt.length = P + 5 + 6 ∧ t.en.s.length = 64 ∧
            Doomed C (fun q ↦ TreeClaims24 (P + 5) (stk q) h t ∧ R q) hist)
            (⟨⟨δ, ρ, dd, u, o', out.1⟩, out.2, en⟩ : TreeOut24)).mono (fun _ hd ↦
            ⟨hρ, hd.2.1, hd.2.2.1, Doomed.mono hd.2.2.2 fun q ⟨⟨hs, hw, hr⟩, hR⟩ ↦ ⟨hs, ⟨hw, hr, hR⟩⟩⟩)
            (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ ho hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hρ hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

end R9T24

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Lvm6.V.T24

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K R9T24 RecursionFast Finset

theorem columnLength24 {κ : ℕ} (hκ : 1 ≤ κ) (h : Digest) (v : HeadV24) (hρ : v.2.1.length = κ - 1) :
    ∀ c ∈ treeCols24 κ h v, c.1.length = κ + 6 := by
  intro c hc
  simp only [treeCols24, List.mem_append, List.mem_map, List.mem_range, List.append_assoc] at hc
  rcases hc with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩ <;> simp [hρ] <;> omega

theorem treeTapeClaims_of_holds {κ : ℕ} (hκ : 1 ≤ κ) (h : Digest) (t : TreeOut24) (q : Stack)
    (hρ : t.v.2.1.length = κ - 1) (hpt : t.en.pt.length = κ + 6) (hs : t.en.s.length = 64)
    (hh : (treeColsOut24 κ h t).Holds (κ + 6) q) : TreeClaims24 κ q h t := by
  have cols : ∀ c ∈ treeCols24 κ h t.v, ColTrue (κ + 6) q c := by
    intro c hc
    have hl := columnLength24 hκ h t.v hρ c hc
    have cw := hh.2 _ (List.mem_map_of_mem (f := fun c : SClaim ↦ (fun x ↦ eqPt c.1 x, c.2)) hc)
    change StackClaim6.Holds (κ + 6) (fun x ↦ eqPt c.1 x, c.2) q at cw
    rw [← hl] at cw ⊢
    exact ⟨rfl, (stepMleK_eq_holds q c).symm.trans cw⟩
  refine ⟨⟨hpt, hs, fun i hi ↦ ?_⟩, ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩, fun m hm ↦ ?_⟩
  · have hi' := hh.1 ⟨i, hi⟩
    change (∑ x : Fin (2 ^ (κ + 6)), eqPt t.en.pt (boolPt (κ + 6) x) * bitE (q x) i) = t.en.s.getD i 0 at hi'
    rw [← hi', Fin.sum_univ_eq_sum_range (fun x ↦ eqPt t.en.pt (boolPt (κ + 6) x) * bitE (q x) i)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hpt, eqPt_boolPt, bitE_eq]
  · have hc : (t.v.2.1 ++ [0] ++ bitsF m 6,
        t.v.2.2.1.getD m 0 + eqAtF t.v.2.1 0 * kF (t.v.1.getD m 0)) ∈ treeCols24 κ h t.v := by
      simp only [treeCols24, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨m, hm, rfl⟩
    exact (cols _ hc).2
  · have hc : (t.v.2.1 ++ [0] ++ bitsF (4 + m) 6,
        t.v.2.2.1.getD (4 + m) 0) ∈ treeCols24 κ h t.v := by
      simp only [treeCols24, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inl ⟨m, hm, rfl⟩)
    exact (cols _ hc).2
  · have hroot : ColTrue (κ + 6) q (bitsF 0 κ ++ bitsF (4 + m) 6, kF (K.ofLane (dLane h m))) := cols _ (by
      simp only [treeCols24, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inr ⟨m, hm, rfl⟩))
    have he := hroot.2
    rw [stepMle_boolpt q (Nat.two_pow_pos _) (by omega), zero_add] at he
    exact kF_inj he

theorem treeProgS24_follows (sh : Lvm6.Shape) (x : Hdr)
    (hitems : treeItems24 (sh.logN + 1) = treePartT24 sh) :
    Follows (treeProgS24 sh x) (opsOf sh.levs (treePartT24 sh)) := by
  unfold treeProgS24
  split
  · rw [← hitems, ← List.append_nil (opsOf sh.levs (treeItems24 (sh.logN + 1)))]
    have hmin : 2 ≤ sh.logN + 1 := by
      rename_i hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      omega
    exact Follows.bind' (treeProg24_follows _ _ hmin) fun _ ↦ rfl
  · trivial

theorem treeProgS24_noCommit (sh : Lvm6.Shape) (x : Hdr) :
    Stmt.noCommit (treeProgS24 sh x) := by
  have hItems (κ : ℕ) : Lvm6.QK.AllS (treeItems24 κ) := by
    simp only [treeItems24, headItems24, Lvm6.QK.treeEndItems, List.append_assoc]
    exact Lvm6.QK.allS_append (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB])
      (Lvm6.QK.allS_append (Lvm6.QK.allS_rep (Lvm6.QK.allS_layer _) _)
        (Lvm6.QK.allS_append (Lvm6.QK.allS_rep (Lvm6.QK.allS_rnd _ _) _)
          (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB])))
  unfold treeProgS24
  split
  · rename_i hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    have hmin : 2 ≤ sh.logN + 1 := by omega
    apply Lvm6.QK.nc_of_follows (os := opsOf [] (treeItems24 (sh.logN + 1)))
    · rw [← List.append_nil (opsOf [] (treeItems24 (sh.logN + 1)))]
      exact Follows.bind' (treeProg24_follows [] _ hmin) fun _ ↦ rfl
    · exact Lvm6.QK.ops_nocap [] _ (hItems _)
  · intro _ _ h
    exact (show (VerifierProgram.fail : VerifierProgram Lvm6.TreeOut).NoCommit from trivial).reach_commits h

/-- The executable tree's logical program fits the existing outer tree phase statement. -/
theorem treeSpecS24 : Stmt.treeSpec treeProgS24 := by
  intro sh x
  by_cases hc : (treeShapeOK24 sh && decide (sh.M = sh.logN + 7) &&
      decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28)) = true
  · simp only [treeProgS24, ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨_, hM⟩, hlo⟩, hhi⟩ := hc
    obtain ⟨P, hP⟩ : ∃ P, sh.logN = P + 4 := ⟨sh.logN - 4, by omega⟩
    have hμ : sh.M = P + 5 + 6 := by omega
    simp only [hP]
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
    refine ⟨(treeTapeSpec hst hcard stk x.h R zero_le P (by omega)).bind' fun out ↦ ?_⟩
    refine (Spec.ret (Post := fun o hist ↦ Doomed C (fun q ↦ o.Holds sh.M (stk q) ∧ R q) hist)
      (treeColsOut24 (P + 4 + 1) x.h out)).mono (fun _ hd ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    exact Doomed.mono hd.2.2.2 fun q ⟨hh, hr⟩ ↦
      ⟨treeTapeClaims_of_holds (by omega) x.h out (stk q) hd.1 hd.2.1 hd.2.2.1 (hμ ▸ hh), hr⟩
  · simp only [treeProgS24, ite_eq_right hc]
    intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.V.T24

#print axioms Lvm6.V.T24.treeSpecS24
