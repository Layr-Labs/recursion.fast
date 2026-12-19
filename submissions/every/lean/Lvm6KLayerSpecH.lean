-- New for every H(0) (Δ6 step 2): the H(0) tree layer's soundness in the doom calculus (`layerSpec6H`,
-- `layersSpec6H`, `treeLayersSpecH`), the H analogue of `Lvm6KLayer.layerSpec6`.
import Lvm6KLayerH
import Lvm6VTwA

/-!
# The H(0) tree layer in the doom calculus

`layer6ShH` (`Lvm6KLayerH`) keeps `layer6Sh`'s product check, `s` and pack rounds, then runs the H(0) position stage:

* **stage Z**: six cubic rounds on the leader's position family `FXF` (`sumcheckGSpec`, six of its eleven
  variables), leaving `FXF … p_hi`;
* **the cover** (`FXF_six`): at a six-coordinate `p_hi` the family is `Σ_l laneTerm W' X' κ l`, `W'` the readout
  `laneRead (eq p_hi) w` the program computes, `X'` the packs' state folded the same way (`laneXH`); `cover_sum`
  (`Lvm6HLane`) writes it as `Σ_{S<16} A_S B_S`;
* **stage L**: three quadratic rounds on the cube family of `slotPhi` (`Σ_{h<2} Â_h·B̂_h`, the two halves' MLEs),
  leaving `v_L = A_0 B_0 + A_1 B_1` at `p_L` (`slot_full`);
* **the pivot** (`beta_escapeH`): `quad_escapeG` with `t = (v_L, m₀, m₁ + eL[7])` against
  `a = (m₀ B_0 + m₁ B_1, A_0, A_1 − eL[7])` (`hLaneW_dot`): if `v_L ≠ A_0 B_0 + A_1 B_1` the triples differ, so at
  most two `β` make the next value the next claim's sum (`next_sumH`: `⟨Y', X'⟩`).

The groups: `(46, 6)`, `(3, 2)` per pack round, six `(3, 2)` (stage Z), three `(2, 2)` (stage L), `(2, 2)` for `β`
with the follower's `T`; each at one candidate within `εS`. Nothing here reads `posRounds`: the six `z` rounds and
three slot rounds are `layer6ShH`'s own constants.

* **`layerSpec6H`**: `layerSpec6`'s statement for `layer6ShH`;
* **`layersSpec6H`**: the H(0) layers `layers6H (P + 5)` from depth `d` (`layersSpec6`'s statement at
  `Shape.tape`);
* **`treeLayersSpecH`**: the tree's 24 layers `treeLayersH` (layer 0 `layerSpec6K`, then `layersSpec6H`).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS stAt Lb)
open Lvm.E2V Lvm6.KPack Lvm6.H
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The algebra of the H(0) position stage -/

section Alg

/-- `((Array.range n).map f).getD i 0 = f i` below `n`. -/
theorem arrRange_getD (f : ℕ → E2) {n i : ℕ} (hi : i < n) : ((Array.range n).map f).getD i 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, hi]

variable (T : States) (P : ℕ) (s : E2)

/-- **`X'`, the packs' state folded over the slice index** at `eq(p_hi)` (proof helper): lane `l`'s
`Σ_{z<64} eq(p_hi, z) · Ŝ(64 l + z, c)`, `Ŝ` the packs' state at `s` extended over the pack point `c`. -/
noncomputable def laneXH (c pHi : List E2) : Array E2 :=
  (Array.range 25).map fun l ↦ ∑ z ∈ range 64, eqAtF pHi z * ShatF T P s (64 * l + z) c

theorem laneXH_getD (c pHi : List E2) {l : ℕ} (hl : l < 25) :
    (laneXH T P s c pHi).getD l 0 = ∑ z ∈ range 64, eqAtF pHi z * ShatF T P s (64 * l + z) c :=
  arrRange_getD _ hl

omit T P s in
/-- A sum over the 1600 positions against `eq(p_hi ++ bits(u))` picks lane `u` (zero off the 25 lanes). -/
theorem sum1600_lane {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 32) (f : ℕ → E2) :
    ∑ j ∈ range 1600, eqAtF (pHi ++ bitsF u 5) j * f j =
      if u < 25 then ∑ z ∈ range 64, eqAtF pHi z * f (64 * u + z) else 0 := by
  rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulB]
  have h : ∀ l ∈ range 25, ∑ z ∈ range 64, eqAtF (pHi ++ bitsF u 5) (64 * l + z) * f (64 * l + z) =
      if u = l then ∑ z ∈ range 64, eqAtF pHi z * f (64 * u + z) else 0 := by
    intro l hl
    have hl' := mem_range.1 hl
    have hb : ∀ z ∈ range 64, eqAtF (pHi ++ bitsF u 5) (64 * l + z) * f (64 * l + z) =
        if u = l then eqAtF pHi z * f (64 * u + z) else 0 := by
      intro z hz
      have hz' := mem_range.1 hz
      rw [eqAtF_append, hp, eqAtF_mod pHi, hp, show (64 * l + z) % 2 ^ 6 = z by omega,
        show (64 * l + z) / 2 ^ 6 = l by omega,
        eqAtF_bitsF_lt (show u < 2 ^ 5 by norm_num; omega) (show l < 2 ^ 5 by norm_num; omega)]
      by_cases hul : u = l
      · subst hul; simp
      · simp [hul, Ne.symm hul]
    rw [Finset.sum_congr rfl hb]
    by_cases hul : u = l
    · simp [hul]
    · simp [hul]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp

omit T P s in
/-- **The readout is the position weight**: at `p_hi ++ bits(u)`, `u < 25`, `W` is lane `u` of
`laneRead (eq p_hi) w`. -/
theorem WtF_lane (w : List E2) {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 25) :
    WtF w (pHi ++ bitsF u 5) = (laneRead (eqKernelAF pHi) w).getD u 0 := by
  rw [WtF, sum1600_lane hp (by omega), ite_eq_left hu, laneRead, arrRange_getD _ hu, sumF_map_range]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Lvm6.V.eqKernelAF_getD, hp, ite_eq_left (by have := mem_range.1 hz; norm_num; omega)]

omit T P s in
/-- Off the 25 lanes the position weight vanishes. -/
theorem WtF_off (w : List E2) {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 32) (hu' : 25 ≤ u) :
    WtF w (pHi ++ bitsF u 5) = 0 := by
  rw [WtF, sum1600_lane hp hu, ite_eq_right (by omega)]

/-- **The state `k` columns along, at `p_hi ++ bits(u)`**, is `X'` of the lane `k` columns along. -/
theorem TkF_lane (c : List E2) {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 25) (k : ℕ) :
    TkF T P s c k (pHi ++ bitsF u 5) = (laneXH T P s c pHi).getD (5 * (u / 5) + (u % 5 + k) % 5) 0 := by
  rw [TkF, sum1600_lane hp (by omega), ite_eq_left hu, laneXH_getD _ _ _ _ _ (by omega)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := mem_range.1 hz
  rw [show LeanVM.Protocol.Verifier.keccakAlong (64 * u + z) k = 64 * (5 * (u / 5) + (u % 5 + k) % 5) + z by
    rw [← keccakAlong_eqV]; unfold Lvm.keccakAlong; simp only []; omega]

/-- **Stage Z's family at a six-coordinate `p_hi`** is the lane sum of `laneTerm` on the readout `W'` and `X'`. -/
theorem FXF_six (w c : List E2) {pHi : List E2} (hp : pHi.length = 6) :
    FXF T P s w c 1 pHi =
      ∑ l ∈ range 25, laneTerm (laneRead (eqKernelAF pHi) w) (laneXH T P s c pHi) (kappaAtF s) l := by
  rw [FXF, hp, one_mul, show 11 - 6 = 5 from rfl, show (2 : ℕ) ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have hoff : ∑ x ∈ range 7, phiF T P s w c (pHi ++ bitsF (25 + x) 5) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [phiF, WtF_off w hp (by have := mem_range.1 hx; omega) (by omega), zero_mul]
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.1 hu
  rw [phiF, WtF_lane w hp hu', TkF_lane T P s c hp hu', TkF_lane T P s c hp hu', TkF_lane T P s c hp hu',
    laneTerm, show 5 * (u / 5) + (u % 5 + 0) % 5 = u by omega]

/-! ### Stage L: the slot rounds' family -/

omit T P s in
/-- **The slot rounds' summand** at `x` (proof helper): `Σ_{h<2} Â_h(x) · B̂_h(x)`, `Â_h`, `B̂_h` the multilinear
extensions over the slot's low three bits of `A_{8h + ·}`, `B_{8h + ·}`. -/
noncomputable def slotPhi (A B : ℕ → E2) (x : List E2) : E2 :=
  ∑ h ∈ range 2, (∑ o ∈ range 8, eqAtF x o * A (8 * h + o)) * ∑ o ∈ range 8, eqAtF x o * B (8 * h + o)

omit T P s in
/-- `A_0 B_0 + A_1 B_1`, the halves of the cover at `eL` (proof helper): what the slot rounds leave. -/
def halvesH (eL W X : Array E2) (kappa : E2) : E2 :=
  halfA eL X 0 * halfB eL W X kappa 0 + halfA eL X 1 * halfB eL W X kappa 1

omit T P s in
theorem polyLEF_slotPhi (A B : ℕ → E2) (pre post : List E2) :
    PolyLEF 2 fun x ↦ slotPhi A B (pre ++ x :: post) :=
  PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ 8 8 pre post

omit T P s in
/-- **The slot rounds' family**: degree two, plain, three variables. -/
theorem slot_plainFamily {β : Type} (A B : β → ℕ → E2) :
    PlainFamilyF (fun q acc ↦ cubeSumF (slotPhi (A q) (B q)) 3 acc) 2 3 :=
  cube_plainFamilyF (fun q ↦ slotPhi (A q) (B q)) 3 fun q pre post ↦ polyLEF_slotPhi (A q) (B q) pre post

omit T P s in
/-- **The slot rounds start at the cover**: the family's sum is `Σ_{S<16} A_S B_S`. -/
theorem slot_nil (A B : ℕ → E2) : cubeSumF (slotPhi A B) 3 [] = ∑ S ∈ range 16, A S * B S := by
  rw [cubeSumF_nil, show (16 : ℕ) = 2 * 8 from rfl, sum_range_mulB, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' : u < 2 ^ 3 := by have := mem_range.1 hu; norm_num; omega
  rw [slotPhi]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu']

omit T P s in
/-- **The slot rounds end at the halves**: at a three-coordinate `p_L` the summand is
`halfA 0 · halfB 0 + halfA 1 · halfB 1` at `eL = eq(p_L)`. -/
theorem slot_full (W X : Array E2) (kappa : E2) {pL : List E2} (hl : pL.length = 3) :
    cubeSumF (slotPhi (coverA X) (coverB W X kappa)) 3 pL = halvesH (eqKernelAF pL) W X kappa := by
  have he : ∀ o ∈ range 8, (eqKernelAF pL).getD o 0 = eqAtF pL o := fun o ho ↦ by
    rw [Lvm6.V.eqKernelAF_getD, hl, ite_eq_left (by have := mem_range.1 ho; norm_num; omega)]
  have hs : ∀ f : ℕ → E2, ∑ o ∈ range 8, eqAtF pL o * f o = ∑ o ∈ range 8, (eqKernelAF pL).getD o 0 * f o :=
    fun f ↦ Finset.sum_congr rfl fun o ho ↦ by rw [he o ho]
  rw [cubeSumF_full _ hl, slotPhi, Finset.sum_range_succ, Finset.sum_range_one, hs, hs, hs, hs]
  rfl

/-! ### The next claim -/

/-- A claim on transposed weights `Lᵀ w'` sums `w'` against the packs' state (`batch_eqF`'s first step). -/
theorem claimSum_transposeH (c w' : List E2) :
    claimSumF T P c (instWeightsF s) (linearTransposeF w') = ∑ j ∈ range 1600, w'.getD j 0 * ShatF T P s j c := by
  have step1 : ∑ j ∈ range 1600, w'.getD j 0 * ShatF T P s j c =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF c z * ∑ i ∈ range 16, (embPF i).eval s *
        ∑ j ∈ range 1600, w'.getD j 0 * bitF (Lb (stAt T P z i) j) := by
    simp only [ShatF, Shat0F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [step1, claimSumF]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [transpose_bitsF, instWeightsF_getD s (Finset.mem_range.1 hi)]

/-- **The next claim's sum is `⟨Y', X'⟩`**: on `Lᵀ(eq(p_hi) ⊗ Y)` the claim sums `Σ_l Y_l X'_l`. -/
theorem next_sumH (c : List E2) {pHi : List E2} (hp : pHi.length = 6) (Y : Array E2) :
    claimSumF T P c (instWeightsF s) (linearTransposeF (outerUGF (eqKernelAF pHi) Y)) =
      ∑ l ∈ range 25, Y.getD l 0 * (laneXH T P s c pHi).getD l 0 := by
  rw [claimSum_transposeH, show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulB]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.1 hl
  rw [laneXH_getD _ _ _ _ _ hl', Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := mem_range.1 hz
  rw [outerUGF, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show 64 * l + z < Lvm.keccakBits by unfold Lvm.keccakBits; omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [show (64 * l + z) % 64 = z by omega, show (64 * l + z) / 64 = l by omega, Lvm6.V.eqKernelAF_getD, hp,
    ite_eq_left (by norm_num; omega)]
  ring

omit T P s in
/-- **The pivot** (DESIGN-H0-every §2, `quad_escapeG` at `t = (v_L, m₀, m₁ + eL[7])`): when `v_L` is not
`A_0 B_0 + A_1 B_1` at `eL`, at most two `β` (one group `errG g 2`) make the next value `⟨Y', X'⟩`. -/
theorem beta_escapeH {g : ℕ} (hg : g ≤ 64) (W X eL : Array E2) (kappa vL m0 m1 : E2)
    (hv : vL ≠ halvesH eL W X kappa) :
    avgE (fun c ↦ indE (powOK g c ∧ nextValueH vL m0 m1 (e2OfE c) eL =
      ∑ l ∈ range 25, (hLaneW W eL m0 m1 (e2OfE c) kappa).getD l 0 * X.getD l 0)) ≤ errG g 2 := by
  set B0 := ∑ j ∈ range 8, eL.getD j 0 * coverB W X kappa j
  set B1 := ∑ j ∈ range 8, eL.getD j 0 * coverB W X kappa (8 + j)
  set A0 := ∑ j ∈ range 8, eL.getD j 0 * coverA X j
  set A1' := ∑ j ∈ range 7, eL.getD j 0 * coverA X (8 + j)
  have hA1 : halfA eL X 1 = A1' + eL.getD 7 0 := by
    rw [halfA, Finset.sum_range_succ]
    simp [coverA, A1']
  have hA0 : halfA eL X 0 = A0 := by simp [halfA, A0]
  have hB0 : halfB eL W X kappa 0 = B0 := by simp [halfB, B0]
  have hB1 : halfB eL W X kappa 1 = B1 := by simp [halfB, B1]
  have hne : ¬ (vL = m0 * B0 + m1 * B1 ∧ m0 = A0 ∧ m1 + eL.getD 7 0 = A1') := by
    rintro ⟨h0, h1, h2⟩
    refine hv ?_
    rw [halvesH, hA0, hB0, hB1, hA1, h0, ← h1, ← h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans (quad_escapeG hg hne)
  have h := hb.2
  rw [hLaneW_dot, nextValueH] at h
  linear_combination h

end Alg

/-! ## The H(0) layer in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- **The H(0) layer's tail** (`layerTailH`): `m₀ m₁`, `β`, the next claim; from doom of "`v_L` is the halves'
`A_0 B_0 + A_1 B_1` at `eq(p_L)`" to doom of the next claim. Lead `0`; the group `(2, 2)` for `β` with the
follower's `T`. -/
noncomputable def tailSpecH (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (P : ℕ) (claim : KClaim E2) (s : E2) (point pHi : List E2)
    (hpoint : point.length = P + 1) (hpHi : pHi.length = 6) (lv : List E2 × E2)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailH claim s point pHi lv)
      (Doomed C (fun q ↦ lv.2 = halvesH (eqKernelAF lv.1) (laneRead (eqKernelAF pHi) claim.weights)
        (laneXH (Tq q) P s point pHi) (sumF (instWeightsF s)) ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun m ↦
    ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard
      (fun q ↦ lv.2 = halvesH (eqKernelAF lv.1) (laneRead (eqKernelAF pHi) claim.weights)
        (laneXH (Tq q) P s point pHi) (sumF (instWeightsF s)) ∧ R q)
      (fun b q ↦ nextValueH lv.2 (m.getD 0 0) (m.getD 1 0) b (eqKernelAF lv.1) =
        claimSumF (Tq q) P point (instWeightsF s)
          (linearTransposeF (outerUGF (eqKernelAF pHi) (hLaneW (laneRead (eqKernelAF pHi) claim.weights)
            (eqKernelAF lv.1) (m.getD 0 0) (m.getD 1 0) b (sumF (instWeightsF s))))) ∧ R q)
      (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
            (beta_escapeH (by norm_num) _ _ _ _ _ (m.getD 0 0) (m.getD 1 0) fun h ↦ hq ⟨h, hR⟩)
          rw [hb.2.1, next_sumH _ _ _ _ hpHi]
        · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun b ↦
      (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h)
        (⟨nextValueH lv.2 (m.getD 0 0) (m.getD 1 0) b (eqKernelAF lv.1), instWeightsF s, point,
          linearTransposeF (outerUGF (eqKernelAF pHi) (hLaneW (laneRead (eqKernelAF pHi) claim.weights)
            (eqKernelAF lv.1) (m.getD 0 0) (m.getD 1 0) b (sumF (instWeightsF s))))⟩ : KClaim E2)).mono
        (fun _ hd ↦ ⟨⟨instWeightsF_length s, hpoint, linearTransposeF_length _⟩, hd⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One H(0) tree layer at `E2`** (`layer6ShH`): from doom of "the claim holds of the states after the round" to
doom of "the next claim holds of the states before it" (`layerSpec6`'s statement). Lead `0`; groups `(46, 6)`,
`(3, 2)` per pack round, six `(3, 2)` (stage Z), three `(2, 2)` (stage L), `(2, 2)` for `β` with the follower's
`T`. -/
noncomputable def layerSpec6H {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6ShH sh (sh.logSteps P) step claim)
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
      -- Stage Z: six cubic rounds of the position family (`FXF`'s first six variables, the slice index).
      ((sumcheckGSpec (T := 0) hst hcard R
        (FXF_plainFamily P s claim.weights Tq res.2 1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 6 [] res.1 (by norm_num)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun zv ↦
      if hz : zv.1.length = 6 then
        -- Stage L: three quadratic rounds of the slot family on the cover `Σ_S A_S B_S`.
        ((sumcheckGSpec (T := 0) hst hcard R
          (slot_plainFamily (fun q ↦ coverA (laneXH (Tq q) P s res.2 zv.1))
            (fun q ↦ coverB (laneRead (eqKernelAF zv.1) claim.weights) (laneXH (Tq q) P s res.2 zv.1)
              (sumF (instWeightsF s))))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 3 [] zv.2 (by norm_num)).mono
          (fun _ (hd : zv.1.length = 6 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, List.nil_append, FXF_six _ _ _ _ _ hz, slot_nil, cover_sum, kappa_eqF], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lv ↦
        if hl : lv.1.length = 3 then
          (tailSpecH hst hcard R Tq P claim s res.2 zv.1 hres hz lv hβ).mono
            (fun _ (hd : lv.1.length = 3 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
              ⟨by rw [hv, List.nil_append, slot_full _ _ _ hl], hR⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hz h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The H(0) layers at `Shape.tape`, from depth `d`** (`layers6H (P + 5)`, `layersSpec6`'s statement): lead `0`;
each layer's groups at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpec6H (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = Shape.tape.depth → (claim : KClaim E2) → ClaimShapeF P claim →
      Spec (layers6H (P + 5) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShapeF P c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) Shape.tape.depth) P c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpec6H (T := T) Shape.tape_ok hst hcard R (fun q ↦ statesOfS Shape.tape P (Iq q) (d + 1)) d P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (Iq q) Shape.tape.depth) P c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = Shape.tape.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec6H (T := 0) Shape.tape_ok hst hcard R (fun q ↦ statesOfS Shape.tape P (Iq q) (d + 1)) d P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF P c then
      (layersSpec6H hst hcard R Iq P hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

open Classical in
/-- **The H(0) tree's 24 layers** (`treeLayersH (P + 5)`): layer 0 (`layer6K`, its position rounds 9–11 vacuous,
`layerSpec6K`), then the 23 H(0) layers (`layersSpec6H`); from doom of the claim on the inputs' final states to
doom of the claim on the inputs. -/
noncomputable def treeLayersSpecH (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hlow : ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0) (hT : errG gC2 2 + T ≤ εS) :
    Spec (treeLayersH (P + 5) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I q x) 0) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I q x) 24) P c ∧ R q) h) εS 0 T :=
  ((layerSpec6K (T := 0) Shape.tape_ok hst hcard R (fun q ↦ statesOfS Shape.tape P (fun _ x ↦ I q x) 1) 0 P
      claim hshape hlow errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hR⟩ ↦
      ⟨(claimTrue_roundSF Shape.tape_ok P (fun _ x ↦ I q x) (show 0 < 24 by norm_num) _).2 hct, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
  if hc0 : ClaimShapeF P c0 then
    (layersSpec6H (T := T) hst hcard R (fun q _ x ↦ I q x) P hT 22 1 rfl c0 hc0).mono
      (fun _ h' ↦ h'.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc0 h'.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.K
