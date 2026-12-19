-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B with the A-layer (v1) on all 3 layers: `h + 3` instance rounds, 9 plain position rounds of degree 2
-- on `Σ_h Ã_h B̃_h` (`Lvm6KALayer`), then the pivot `E(2) G(2)`.
import Lvm6KALayer
import Lvm6Params17B

/-!
# The A-layer program and its spec (`Lvm6KMultiLayerB`)

One layer of shape B's sponge (`DESIGN-alayer-B.md` Revision 2, §2a):

1. `iota` and the `h + 3` instance rounds (`packRoundsN`, unchanged), binding the instance point `c`;
2. 9 plain rounds of degree 2 (`sumcheckE2 gC2 · 3`: `g₀`, `g₂` read, `g₁ = claim − g₂` derived) on the family
   `FXA` of the two 512-slot table pairs `(aTabA, aTabB)` of the layer's weights at `t_j = ShatB T h j c`, binding
   `p`;
3. the pivot `layerTailA`: `m₀, m₁` read (the claimed `Ã₀(p)`, `Ã₁(p)`), `β` drawn (`gC2`), and the next claim
   `v + β (m₀ + β (m₁ − c₁))` at `c` with the weights `L^T(aFunctional w p m₀ m₁ β)`.

There is no check: a false terminal claim `v ≠ Ã₀B̃₀ + Ã₁B̃₁` survives only at a root of the nonzero quadratic in `β`
(`aPivot_ne`, `quad_escapeG`), so every position round and the pivot cost `errG gC2 2` (`groups_alayer`: ledger rows 3
and 4 of `Params17B.groups`). No division and no branch on a field value. `layersA` runs the same layer three times.
-/

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Programs -/

/-- **The A-layer's pivot** (`E(2) G(2)`): reads `m₀, m₁`, draws `β` (`gC2`), and emits the next claim
`v + β (m₀ + β (m₁ − c₁))` at `point` with weights `L^T(aFunctional w p m₀ m₁ β)` (`c₁ = aC1 p`). -/
def layerTailA (w p point : List E2) (v : E2) : VerifierProgram (KClaim E2) :=
  e2Reads 2 >>= fun m ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
    linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)⟩

/-- **One A-layer** (`step`): `iota`, `h + 3` instance rounds, 9 plain position rounds of degree 2 (`gC2`),
the pivot. -/
def layerA (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC2 vp.1 3 (List.replicate 9 none) >>= fun lv ↦
  layerTailA claim.weights lv.1 vp.2 lv.2

/-- **The three A-layers** of a segment (`step = 0, 1, 2`). -/
def layersA (h : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  layerA h 0 claim >>= fun c1 ↦
  layerA h 1 c1 >>= fun c2 ↦
  layerA h 2 c2

/-! ## Specs -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- The pivot's spec: from a doomed terminal claim `v = Σ_h Ã_h(p) B̃_h(p)` (the tables of `w` at
`t_j = ShatB (Tq q) h j point`) to a doomed next claim on `Tq q`; `β` escapes at `errG gC2 2`. -/
noncomputable def tailSpecA (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (w p point : List E2) (hpoint : point.length = h + 3) (v : E2)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailA w p point v)
      (Doomed C (fun q ↦ v = aSumPair (aTabA fun j ↦ ShatB (Tq q) h j point)
        (aTabB w fun j ↦ ShatB (Tq q) h j point) p ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun m ↦
    ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
      (fun beta q ↦ v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)) =
        claimSumB (Tq q) h point (linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)) ∧ R q)
      (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · have hv : v ≠ aMle (aTabA fun j ↦ ShatB (Tq q) h j point) 0 p *
                aMle (aTabB w fun j ↦ ShatB (Tq q) h j point) 0 p +
              aMle (aTabA fun j ↦ ShatB (Tq q) h j point) 1 p *
                aMle (aTabB w fun j ↦ ShatB (Tq q) h j point) 1 p := fun he ↦
            hq ⟨by rw [he, aSumPair, Finset.sum_range_succ, Finset.sum_range_one], hR⟩
          refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
            (quad_escapeG (by norm_num) (aPivot_ne (m0 := m.getD 0 0) (m1 := m.getD 1 0) (c := aC1 p) hv))
          have he := hb.2.1
          rw [aFun_claimSumB] at he
          linear_combination he
        · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
      (fun _ (hd : m.length = 1 + 1 ∧ Doomed C _ _) ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind'
      fun beta ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
        (⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
          linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)⟩ : KClaim E2)).mono
      (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩, Doomed.mono hd fun q hq ↦ hq⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **One A-layer's spec**: from a doomed claim on the states after the layer's round to a doomed claim on the
states before it. Instance rounds at `errG gC3 3`, position rounds and the pivot at `errG gC2 2`. -/
noncomputable def layerSpecA (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerA h step claim)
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
      (FXA_plain (fun q ↦ aTabA fun j ↦ ShatB (Tq q) h j res.2)
        (fun q ↦ aTabB claim.weights fun j ↦ ShatB (Tq q) h j res.2)) (count := 3) (by norm_num)
      (by norm_num) (g := gC2) (by norm_num) errG_c2 9 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXA_nil_gtB, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 9 then
      (tailSpecA hst hcard R Tq h claim.weights res2.1 res.2 hres res2.2 hβ).mono
        (fun _ (hd : res2.1.length = 9 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXA_full _ _ hres2], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **The three A-layers' spec**: from a doomed claim on the segment outputs (`statesOfB _ 0`) to a doomed claim
on the segment inputs (`statesOfB _ 3`). Any claim of the right shape: no hypothesis on its weights. -/
noncomputable def layersSpecA (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (hβ : errG gC2 2 + T ≤ εS) (claim : KClaim E2)
    (hs : ClaimShapeB h claim) :
    Spec (layersA h claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h c ∧ R q) hh) εS 0 T :=
  ((layerSpecA (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 1) 0 h claim hs errG_c2).mono
    (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦ ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1 : ClaimShapeB h c1 then
    ((layerSpecA (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 2) 1 h c1 hc1 errG_c2).mono
      (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦ ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c2 ↦
    if hc2 : ClaimShapeB h c2 then
      (layerSpecA (T := T) hst hcard R (fun q ↦ statesOfB (Iq q) 3) 2 h c2 hc2
        (by rw [Nat.cast_one, one_mul]; exact hβ)).mono
        (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h c2).2 hc, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc2 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## The ledger rows of the A-layer -/

/-- **Pin of ledger rows 3 and 4** (position rounds, pivot `β`): both are `(2, gC2)` and admitted, so editing
either row breaks this theorem. The third conjunct is `errG_grpEpsE` (definitional, true of every row): it records
that a row `(2, gC2)` is charged in the unit `errG gC2 2` that `layerSpecA` and `tailSpecA` spend per escape. It is
not a link from the ledger to the specs: nothing in `Solution`'s chain uses this theorem, and the counts live in
`Params17B.groups`' docstring. Row 2 (instance rounds, `(3, gC3)`) is pinned by `groups_layer_rows`. -/
theorem groups_alayer :
    ∀ i ∈ [3, 4], Params17B.groups.getD i (0, 0) = (2, gC2) ∧ Params17B.admits 2 gC2 = true ∧
      ∀ L₀ : ℕ, (L₀ : ℝ≥0∞) * errG gC2 2 =
        grpEpsE L₀ (Params17B.groups.getD i (0, 0)).1 (Params17B.groups.getD i (0, 0)).2 := by
  intro i hi
  have hrow : Params17B.groups.getD i (0, 0) = (2, gC2) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  exact ⟨hrow, by decide, fun L₀ ↦ by rw [hrow]; exact errG_grpEpsE L₀ gC2 2⟩

/-- **The per-layer rows of the ledger**: rows 2–4 of `Params17B.groups` are the A-layer's three groups, the
instance rounds `(3, gC3)` (`errG gC3 3` per escape in `layerSpecA`), the position rounds and the pivot `(2, gC2)`. -/
theorem groups_layer_rows : (Params17B.groups.drop 2).take 3 = [(3, gC3), (2, gC2), (2, gC2)] := by decide

/-- Control on the ledger: rows 3 and 4 are no longer the base's `(3, 2)` (degree-3 position rounds) and `(4, 3)`
(degree-4 batch `β`), and row 2 (instance rounds, degree 3) is not an A-layer row `(2, gC2)`. -/
theorem groups_alayer_ctl : Params17B.groups.getD 3 (0, 0) ≠ (3, 2) ∧
    Params17B.groups.getD 4 (0, 0) ≠ (4, 3) ∧ Params17B.groups.getD 2 (0, 0) ≠ (2, gC2) := by decide

end Lvm6.KBB
