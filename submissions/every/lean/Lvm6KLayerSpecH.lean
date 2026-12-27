-- New for every H(0) (Δ6 step 2): the unpacked H(0) tree layer's soundness in the doom calculus (`layerSpec6H`,
-- `layersSpec6H`, `treeLayersSpecH`), the H analogue of `Lvm6KLayer.layerSpec6` on `States1`.
import Lvm6KLayerH
import Lvm6VTwA

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Lb)
open Lvm.E2V Lvm6.KPack Lvm6.H
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The algebra of the unpacked H(0) position stage (`κ_pack = 1`) -/

section Alg

/-- `((Array.range n).map f).getD i 0 = f i` below `n`. -/
theorem arrRange_getD (f : ℕ → E2) {n i : ℕ} (hi : i < n) : ((Array.range n).map f).getD i 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, hi]

variable (T : States1) (κ : ℕ)

/-- **`X'`, the unpacked state folded over the slice index** at `eq(p_hi)` (proof helper): lane `l`'s
`Σ_{z<64} eq(p_hi, z) · Ŝ(64 l + z, c)`. -/
noncomputable def laneXH (c pHi : List E2) : Array E2 :=
  (Array.range 25).map fun l ↦ ∑ z ∈ range 64, eqAtF pHi z * ShatT T κ (64 * l + z) c

theorem laneXH_getD (c pHi : List E2) {l : ℕ} (hl : l < 25) :
    (laneXH T κ c pHi).getD l 0 = ∑ z ∈ range 64, eqAtF pHi z * ShatT T κ (64 * l + z) c :=
  arrRange_getD _ hl

omit T κ in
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

omit T κ in
/-- **The readout is the position weight**: at `p_hi ++ bits(u)`, `u < 25`, `W` is lane `u` of
`laneRead (eq p_hi) w`. -/
theorem WtF_lane (w : List E2) {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 25) :
    WtF w (pHi ++ bitsF u 5) = (laneRead (eqKernelAF pHi) w).getD u 0 := by
  rw [WtF, sum1600_lane hp (by omega), ite_eq_left hu, laneRead, arrRange_getD _ hu, sumF_map_range]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Lvm6.V.eqKernelAF_getD, hp, ite_eq_left (by have := mem_range.1 hz; norm_num; omega)]

omit T κ in
/-- Off the 25 lanes the position weight vanishes. -/
theorem WtF_off (w : List E2) {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 32) (hu' : 25 ≤ u) :
    WtF w (pHi ++ bitsF u 5) = 0 := by
  rw [WtF, sum1600_lane hp hu, ite_eq_right (by omega)]

/-- **The state `k` columns along, at `p_hi ++ bits(u)`**, is `X'` of the lane `k` columns along. -/
theorem TkT_lane (c : List E2) {pHi : List E2} (hp : pHi.length = 6) {u : ℕ} (hu : u < 25) (k : ℕ) :
    TkT T κ c k (pHi ++ bitsF u 5) = (laneXH T κ c pHi).getD (5 * (u / 5) + (u % 5 + k) % 5) 0 := by
  rw [TkT, sum1600_lane hp (by omega), ite_eq_left hu, laneXH_getD _ _ _ _ (by omega)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := mem_range.1 hz
  rw [show LeanVM.Protocol.Verifier.keccakAlong (64 * u + z) k = 64 * (5 * (u / 5) + (u % 5 + k) % 5) + z by
    rw [← keccakAlong_eqV]; unfold Lvm.keccakAlong; simp only []; omega]

/-- **Stage Z's family at a six-coordinate `p_hi`** is the lane sum of `laneTerm` on the readout `W'` and `X'` at `kappa = 1`. -/
theorem FXT_six (w c : List E2) {pHi : List E2} (hp : pHi.length = 6) :
    FXT T κ w c 1 pHi =
      ∑ l ∈ range 25, laneTerm (laneRead (eqKernelAF pHi) w) (laneXH T κ c pHi) 1 l := by
  rw [FXT, hp, one_mul, show 11 - 6 = 5 from rfl, show (2 : ℕ) ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have hoff : ∑ x ∈ range 7, phiT T κ w c (pHi ++ bitsF (25 + x) 5) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [phiT, WtF_off w hp (by have := mem_range.1 hx; omega) (by omega), zero_mul]
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.1 hu
  rw [phiT, WtF_lane w hp hu', TkT_lane T κ c hp hu', TkT_lane T κ c hp hu', TkT_lane T κ c hp hu',
    laneTerm, one_mul, show 5 * (u / 5) + (u % 5 + 0) % 5 = u by omega]

/-! ### Stage L: the slot rounds' family -/

omit T κ in
/-- **The slot rounds' summand** at `x` (proof helper): `Σ_{h<2} Â_h(x) · B̂_h(x)`. -/
noncomputable def slotPhi (A B : ℕ → E2) (x : List E2) : E2 :=
  ∑ h ∈ range 2, (∑ o ∈ range 8, eqAtF x o * A (8 * h + o)) * ∑ o ∈ range 8, eqAtF x o * B (8 * h + o)

omit T κ in
/-- `A_0 B_0 + A_1 B_1`, the halves of the cover at `eL` (proof helper): what the slot rounds leave. -/
def halvesH (eL W X : Array E2) (kappa : E2) : E2 :=
  halfA eL X 0 * halfB eL W X kappa 0 + halfA eL X 1 * halfB eL W X kappa 1

omit T κ in
theorem polyLEF_slotPhi (A B : ℕ → E2) (pre post : List E2) :
    PolyLEF 2 fun x ↦ slotPhi A B (pre ++ x :: post) :=
  PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ 8 8 pre post

omit T κ in
/-- **The slot rounds' family**: degree two, plain, three variables. -/
theorem slot_plainFamily {β : Type} (A B : β → ℕ → E2) :
    PlainFamilyF (fun q acc ↦ cubeSumF (slotPhi (A q) (B q)) 3 acc) 2 3 :=
  cube_plainFamilyF (fun q ↦ slotPhi (A q) (B q)) 3 fun q pre post ↦ polyLEF_slotPhi (A q) (B q) pre post

omit T κ in
/-- **The slot rounds start at the cover**: the family's sum is `Σ_{S<16} A_S B_S`. -/
theorem slot_nil (A B : ℕ → E2) : cubeSumF (slotPhi A B) 3 [] = ∑ S ∈ range 16, A S * B S := by
  rw [cubeSumF_nil, show (16 : ℕ) = 2 * 8 from rfl, sum_range_mulB, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' : u < 2 ^ 3 := by have := mem_range.1 hu; norm_num; omega
  rw [slotPhi]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu']

omit T κ in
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

/-- An unpacked claim on transposed weights `Lᵀ w'` sums `w'` against the unpacked state. -/
theorem claimSum_transposeH (c w' : List E2) :
    claimSumT T κ c (linearTransposeF w') = ∑ j ∈ range 1600, w'.getD j 0 * ShatT T κ j c := by
  have step1 : ∑ j ∈ range 1600, w'.getD j 0 * ShatT T κ j c =
      ∑ z ∈ range (2 ^ κ), eqAtF c z *
        ∑ j ∈ range 1600, w'.getD j 0 * bitF (Lb (T z) j) := by
    simp only [ShatT, Shat0T, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [step1, claimSumT]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (transpose_bitsF w' (T z)).symm

/-- **The next claim's sum is `⟨Y', X'⟩`**: on `Lᵀ(eq(p_hi) ⊗ Y)` the claim sums `Σ_l Y_l X'_l`. -/
theorem next_sumH (c : List E2) {pHi : List E2} (hp : pHi.length = 6) (Y : Array E2) :
    claimSumT T κ c (linearTransposeF (outerUGF (eqKernelAF pHi) Y)) =
      ∑ l ∈ range 25, Y.getD l 0 * (laneXH T κ c pHi).getD l 0 := by
  rw [claimSum_transposeH, show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulB]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.1 hl
  rw [laneXH_getD _ _ _ _ hl', Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := mem_range.1 hz
  rw [Lvm6.V.outerUGF_getD (eqKernelAF pHi) Y (show 64 * l + z < 1600 by omega),
    show (64 * l + z) % 64 = z by omega, show (64 * l + z) / 64 = l by omega,
    Lvm6.V.eqKernelAF_getD, hp, ite_eq_left (by omega)]
  ring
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

/-! ## The unpacked H(0) layer in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- **The unpacked H(0) layer's tail** (`layerTailH`): `m₀ m₁`, `β`, the next claim. -/
noncomputable def tailSpecH (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States1) (κ : ℕ) (claim : KClaim E2) (point pHi : List E2)
    (hpoint : point.length = κ) (hpHi : pHi.length = 6) (lv : List E2 × E2)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailH claim point pHi lv)
      (Doomed C (fun q ↦ lv.2 = halvesH (eqKernelAF lv.1) (laneRead (eqKernelAF pHi) claim.weights)
        (laneXH (Tq q) κ point pHi) 1 ∧ R q))
      (fun c h ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun m ↦
    ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard
      (fun q ↦ lv.2 = halvesH (eqKernelAF lv.1) (laneRead (eqKernelAF pHi) claim.weights)
        (laneXH (Tq q) κ point pHi) 1 ∧ R q)
      (fun b q ↦ nextValueH lv.2 (m.getD 0 0) (m.getD 1 0) b (eqKernelAF lv.1) =
        claimSumT (Tq q) κ point
          (linearTransposeF (outerUGF (eqKernelAF pHi) (hLaneW (laneRead (eqKernelAF pHi) claim.weights)
            (eqKernelAF lv.1) (m.getD 0 0) (m.getD 1 0) b 1))) ∧ R q)
      (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
            (beta_escapeH (by norm_num) _ _ _ _ _ (m.getD 0 0) (m.getD 1 0) fun h ↦ hq ⟨h, hR⟩)
          rw [hb.2.1, next_sumH _ _ _ hpHi]
        · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun b ↦
      (Spec.ret (Post := fun c h ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) h)
        (⟨nextValueH lv.2 (m.getD 0 0) (m.getD 1 0) b (eqKernelAF lv.1), [], point,
          linearTransposeF (outerUGF (eqKernelAF pHi) (hLaneW (laneRead (eqKernelAF pHi) claim.weights)
            (eqKernelAF lv.1) (m.getD 0 0) (m.getD 1 0) b 1))⟩ : KClaim E2)).mono
        (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩, hd⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One unpacked H(0) tree layer at `E2`** (`layer6H`): from doom of "the claim holds of the states after the round"
to doom of "the next claim holds of the states before it". -/
noncomputable def layerSpec6H (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States1) (step κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6H step claim)
      (Doomed C (fun q ↦ ClaimTrueT (afterRoundT (Tq q) step) κ claim ∧ R q))
      (fun c h ↦ ClaimShapeT κ c ∧ Doomed C (fun q ↦ ClaimTrueT (Tq q) κ c ∧ R q) h) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPT_eqFamily κ claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaST step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueT_of_iota (Tq q) step κ claim hshape.1 hv, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = κ then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXT_plainFamily κ claim.weights Tq res.2 1) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 6 [] res.1 (by norm_num)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXT_nil, List.nil_append, FPT_full _ _ _ _ _ hshape.1 hres, one_mul], hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun zv ↦
    if hz : zv.1.length = 6 then
      ((sumcheckGSpec (T := 0) hst hcard R
        (slot_plainFamily (fun q ↦ coverA (laneXH (Tq q) κ res.2 zv.1))
          (fun q ↦ coverB (laneRead (eqKernelAF zv.1) claim.weights) (laneXH (Tq q) κ res.2 zv.1) 1))
        (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 3 [] zv.2 (by norm_num)).mono
        (fun _ (hd : zv.1.length = 6 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, List.nil_append, FXT_six _ _ _ _ hz, slot_nil, cover_sum], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lv ↦
      if hl : lv.1.length = 3 then
        (tailSpecH hst hcard R Tq κ claim res.2 zv.1 hres hz lv hβ).mono
          (fun _ (hd : lv.1.length = 3 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, slot_full _ _ _ hl], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hz h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.1)) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl

open Classical in
/-- **The unpacked H(0) layers from depth `d`** (`layers6H`). -/
noncomputable def layersSpec6H (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → KeccakState) (κ : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = 24 → (claim : KClaim E2) → ClaimShapeT κ claim →
      Spec (layers6H (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) d) κ claim ∧ R q))
        (fun c h ↦ ClaimShapeT κ c ∧
          Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 24) κ c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpec6H (T := T) hst hcard R (fun q ↦ statesOfT (Iq q) (d + 1)) d κ claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueT_round (Iq q) (by omega) κ claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeT κ c ∧
        Doomed C (fun q ↦ ClaimTrueT (statesOfT (Iq q) 24) κ c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = 24 by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec6H (T := 0) hst hcard R (fun q ↦ statesOfT (Iq q) (d + 1)) d κ claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueT_round (Iq q) (by omega) κ claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeT κ c then
      (layersSpec6H hst hcard R Iq κ hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

open Classical in
/-- **The unpacked H(0) tree's 24 layers** (`treeLayersH`). -/
noncomputable def treeLayersSpecH (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (κ : ℕ) (claim : KClaim E2) (hshape : ClaimShapeT κ claim)
    (hlow : ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0) (hT : errG gC2 2 + T ≤ εS) :
    Spec (treeLayersH claim)
      (Doomed C (fun q ↦ ClaimTrueT (statesOfT (I q) 0) κ claim ∧ R q))
      (fun c h ↦ ClaimShapeT κ c ∧
        Doomed C (fun q ↦ ClaimTrueT (statesOfT (I q) 24) κ c ∧ R q) h) εS 0 T :=
  ((layerSpec6K (T := 0) hst hcard R (fun q ↦ statesOfT (I q) 1) 0 κ
      claim hshape hlow errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hR⟩ ↦
      ⟨(claimTrueT_round (I q) (show 0 < 24 by norm_num) κ _).2 hct, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
  if hc0 : ClaimShapeT κ c0 then
    (layersSpec6H (T := T) hst hcard R I κ hT 22 1 rfl c0 hc0).mono
      (fun _ h' ↦ h'.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc0 h'.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.K
