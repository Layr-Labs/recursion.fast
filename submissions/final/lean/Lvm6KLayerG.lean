-- New for lvm6 shallow sponge GKR (G2): the v6 layers with `2^k` segments in the doom calculus
-- (`layerSpec6`, `layersSpec6` read with `P + k - 1` pack bits, using `Lvm6KSegG`'s product check
-- and round).
import Lvm6KLayer
import Lvm6KSegG

/-!
# The v6 layers with `2^k` segments

`layer6Sh g.sh (P + 4)` is the layer of the `k`-segment GKR whose claims have `P` pack and `k`
segment coordinates. Read with `P + k - 1` pack bits (`Lvm6KSegG`), its algebra is the one-bit
layer's, so `layerSpecK` and `layersSpecK` are `layerSpec6` and `layersSpec6` at `P + k - 1` with
`product_checkK` and `claimTrue_roundK` (groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β`;
lead `0`). `layersK_v1`, `layersSpecK_v1`: at `k = 1` the program is `layersSpec6`'s and its
statement follows from `layersSpecK`.
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape statesOfS)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- **One normalized layer of the `k`-segment GKR at `E2`**: from doom of "the claim holds of the
states after the round" to doom of "the next claim holds of the states before it", claims read
with `P + k - 1` pack bits. Lead `0`; groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β` with
the follower's `T`. -/
noncomputable def layerSpecK (g : SegShape) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF (P + g.k - 1) claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6Sh g.sh (P + 4) step claim)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundK g P (Tq q) step) (P + g.k - 1) claim ∧ R q))
      (fun c h ↦ ClaimShapeF (P + g.k - 1) c ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) (P + g.k - 1) c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundK g P (Tq q) step) (P + g.k - 1) claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) (P + g.k - 1) claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkK g (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun s q ↦ polyEvalF product s =
        (GpolyF (Tq q) (P + g.k - 1) claim.point claim.weights).eval s ∧ R q)
      (errG gC46 46) (fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, hs.2.1⟩).trans
            (s_escapeG (by norm_num) hlen (natDegree_GpolyF _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c46).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
      fun s ↦
    ((packGNSpec (T := 0) hst hcard R
      (EqFamilyF.mono (FPF_eqFamily (P + g.k - 1) s claim.weights Tq claim.point hshape.2.1)
        (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point [] (polyEvalF product s) rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, FPF_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.length = P + g.k - 1 + 1 then
      ((sumcheckGSpec (T := 0) hst hcard R
        (FXF_plainFamily (P + g.k - 1) s claim.weights Tq res.2 1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpecE2N hst hcard R Tq (P + g.k - 1) claim hshape s res.2 hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FXF_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The normalized layers of the `k`-segment GKR at `E2`, from depth `dep`**: from doom of "the
claim holds of the states at depth `dep`" to doom of "the last claim holds of the inputs" (depth
`d`), claims read with `P + k - 1` pack bits. Lead `0`; each layer's groups `(46, 6)`, `(3, 2)`,
`(2, 2)` at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpecK (g : SegShape) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n dep : ℕ) → dep + n + 1 = g.d → (claim : KClaim E2) → ClaimShapeF (P + g.k - 1) claim →
      Spec (layers6Sh g.sh (P + 4) (List.range' dep (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfK g P (Iq q) dep) (P + g.k - 1) claim ∧ R q))
        (fun c h ↦ ClaimShapeF (P + g.k - 1) c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfK g P (Iq q) g.d) (P + g.k - 1) c ∧ R q) h)
        εS 0 T
  | 0, dep, hd, claim, hs =>
    ((layerSpecK (T := T) g hst hcard R (fun q ↦ statesOfK g P (Iq q) (dep + 1)) dep P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundK g P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF (P + g.k - 1) c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfK g P (Iq q) g.d) (P + g.k - 1) c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show dep + 1 = g.d by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, dep, hd, claim, hs =>
    ((layerSpecK (T := 0) g hst hcard R (fun q ↦ statesOfK g P (Iq q) (dep + 1)) dep P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundK g P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF (P + g.k - 1) c then
      (layersSpecK g hst hcard R Iq P hβ n (dep + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## Instances -/

/-- At `k = 1` the layers' program is `layersSpec6`'s at v1. -/
theorem layersK_v1 (P : ℕ) (steps : List ℕ) (claim : KClaim E2) :
    layers6Sh SegShape.v1.sh (P + 4) steps claim =
      layers6Sh Shape.v1 (Shape.v1.logSteps P) steps claim := rfl

open Classical in
/-- **v1's layers follow from the generic ones** at `k = 1`: `layersSpec6`'s statement at
`Shape.v1`. -/
noncomputable def layersSpecK_v1 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ) (hβ : errG gC2 2 + T ≤ εS) (n dep : ℕ)
    (hd : dep + n + 1 = Shape.v1.depth) (claim : KClaim E2) (hs : ClaimShapeF P claim) :
    Spec (layers6Sh Shape.v1 (Shape.v1.logSteps P) (List.range' dep (n + 1)) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.v1 P (Iq q) dep) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.v1 P (Iq q) Shape.v1.depth) P c ∧ R q) h)
      εS 0 T :=
  (layersSpecK SegShape.v1 hst hcard R Iq P hβ n dep hd claim hs).mono
    (fun _ h ↦ Doomed.mono h fun q ⟨hc, hR⟩ ↦
      ⟨(claimTrue_statesOfK_v1 P (Iq q) dep claim).1 hc, hR⟩)
    (fun _ _ h ↦ ⟨h.1, Doomed.mono h.2 fun q ⟨hc, hR⟩ ↦
      ⟨(claimTrue_statesOfK_v1 P (Iq q) _ _).2 hc, hR⟩⟩)
    le_rfl le_rfl le_rfl

/-- The six layers of 6 rounds × 4 segments, from depth `0` to the inputs. -/
noncomputable def layersSpec_d6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ) (hβ : errG gC2 2 + T ≤ εS) (claim : KClaim E2)
    (hs : ClaimShapeF (P + 1) claim) :
    Spec (layers6Sh SegShape.d6.sh (P + 4) (List.range' 0 6) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfK SegShape.d6 P (Iq q) 0) (P + 1) claim ∧ R q))
      (fun c h ↦ ClaimShapeF (P + 1) c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfK SegShape.d6 P (Iq q) 6) (P + 1) c ∧ R q) h)
      εS 0 T :=
  layersSpecK SegShape.d6 hst hcard R Iq P hβ 5 0 rfl claim hs

/-- The three layers of 3 rounds × 8 segments, from depth `0` to the inputs. -/
noncomputable def layersSpec_d3 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ) (hβ : errG gC2 2 + T ≤ εS) (claim : KClaim E2)
    (hs : ClaimShapeF (P + 2) claim) :
    Spec (layers6Sh SegShape.d3.sh (P + 4) (List.range' 0 3) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfK SegShape.d3 P (Iq q) 0) (P + 2) claim ∧ R q))
      (fun c h ↦ ClaimShapeF (P + 2) c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfK SegShape.d3 P (Iq q) 3) (P + 2) c ∧ R q) h)
      εS 0 T :=
  layersSpecK SegShape.d3 hst hcard R Iq P hβ 2 0 rfl claim hs

end Lvm6.KG
