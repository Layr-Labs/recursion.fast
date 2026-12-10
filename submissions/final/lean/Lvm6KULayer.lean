-- New for lvm6 C11 (U2): the unpacked layer of the `k`-segment sponge GKR at `E2` (no product
-- polynomial, no `s`; equality rounds over the claim's whole point) and its doom specifications,
-- with claims read through `Lvm6KUAlg.toPackedU`.
import Lvm6KUAlg
import Lvm6KSegG
import Lvm6KPack

/-!
# The unpacked layers

`layerU g P step` is refv's `verify_layer_unpacked` at `P + 4` instance coordinates: the value plus
ι starts sixteen equality rounds (instance, then segment; `R(2,2)` each, the doom group `(3, 2)`),
then the eleven position rounds `(3, 2)`, `t`, the final check `dot(eq, w)·(t₀ + (1 + t₁)·t₂)` and
`β` `(2, 2)`. The next claim keeps the equality rounds' challenges as its point and no instance
weights.

* **`afterRound_flatU`**: a claim on the states after the round holds iff the program's start
  value `value + ι` is `FPU` at no challenge;
* `layerTailU`, `layerU`, `layersU`: the programs;
* `tailSpecU`, **`layerSpecU`**, **`layersSpecU`**: `tailSpecE2N`, `layerSpecK` and `layersSpecK`
  without the product check and `s`, on `toPackedU`'s reading of the claims.
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States stAt Lb chiB iotaB roundB)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The entry: χ and ι -/

/-- The packed reading's sum on the states after the round, flat: χ's part is the instance and
segment rounds' family at no challenge, ι's part the verifier's `ι` on the segment coordinates. -/
theorem claimSum_afterRoundU (g : SegShape) (P : ℕ) (T : States) (step : ℕ) (c : KClaim E2)
    (hpt : c.point.length = P + 4 + g.k) :
    claimSumF (afterRoundK g P T step) (P + g.k - 1) (toPackedU c).point (toPackedU c).mu
        c.weights =
      FPU T (P + g.k - 1) c.weights c.point [] + iotaSF g.sh (P + 8) step c := by
  have hP : P + g.k - 1 + 5 = P + 4 + g.k := by have := g.hk; omega
  have hb : ∀ x j, (bitF (stF (afterRoundK g P T step) (P + g.k - 1) x j) : E2) =
      bitF (chiB (Lb (stF T (P + g.k - 1) x)) j) +
        bitF (iotaB (rcK g step (x / 2 ^ (P + 4))) j) := by
    intro x j
    have hi : x % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hd : x / 16 / 2 ^ P = x / 2 ^ (P + 4) := by
      rw [Nat.div_div_eq_div_mul, pow_add, mul_comm]; rfl
    rw [stF, stAt, afterRoundK, roundB, bitF_xor, segOf_stAt g P _ _ hi, hd]
    rfl
  have hiota : ∑ x ∈ range (2 ^ (P + 4 + g.k)), eqAtF c.point x *
      iotaWF (rcK g step (x / 2 ^ (P + 4))) c.weights = iotaSF g.sh (P + 8) step c :=
    (sum_segmentK hpt fun s ↦ iotaWF (rcK g step s) c.weights).trans
      (iota_eqK g step (P + 4) c hpt).symm
  dsimp only [toPackedU]
  rw [claimSum_flat _ _ _ _ (hpt.trans hP.symm), FPU_nil, ← hiota, hP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add, ← sum_iotaBF, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← mul_add, hb x j]

/-- **The unpacked layer's entry**: a claim on the states after the round holds iff the program's
start value `value + ι` is the instance and segment rounds' family at no challenge. -/
theorem afterRound_flatU (g : SegShape) (P : ℕ) (T : States) (step : ℕ) (c : KClaim E2)
    (hs : ClaimShapeU (P + 4 + g.k) c) :
    ClaimTrueF (afterRoundK g P T step) (P + g.k - 1) (toPackedU c) ↔
      c.value + iotaSF g.sh (P + 8) step c = FPU T (P + g.k - 1) c.weights c.point [] :=
  (Eq.congr_right (claimSum_afterRoundU g P T step c hs.1)).trans CharTwo.eq_add_iff_add_eq

/-! ## The programs -/

/-- An unpacked layer's tail: `t`, the final check at `κ = 1`, `β`, the next claim (its point the
equality rounds' challenges `point`, no instance weights). -/
def layerTailU (claim : KClaim E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    linearTransposeF (batchWF lv.1 beta)⟩

/-- **One unpacked layer of the `k`-segment GKR** (refv's `verify_layer_unpacked` at `P + 4`
instance coordinates): equality rounds over the claim's whole point from `value + ι` (ι on the
coordinates after the first `P + 4`), the eleven position rounds, the tail. -/
def layerU (g : SegShape) (P step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSF g.sh (P + 8) step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailU claim vp.2 lv

/-- The unpacked layers at the steps `steps`, in order. -/
def layersU (g : SegShape) (P : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layerU g P step claim >>= fun c ↦ layersU g P steps c

/-! ## The specifications -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- The tail of an unpacked layer: from doom of "the value is the position rounds' summand at
their challenges" to doom of "the next claim's packed reading holds of the states before the
round". Group `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def tailSpecU (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (P' : ℕ) (claim : KClaim E2) (hw : claim.weights.length = 1600)
    (point : List E2) (hpoint : point.length = P' + 5) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailU claim point res2)
      (Doomed C (fun q ↦ res2.2 = phiU (Tq q) P' claim.weights point res2.1 ∧ R q))
      (fun c h ↦ ClaimShapeU (P' + 5) c ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) P' (toPackedU c) ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun h ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        phiU (Tq q) P' claim.weights point res2.1 ∧ R q) h)
      (Post := fun _ h ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkU (Tq q) P' point 0 res2.1 ∧
        t.getD 1 0 = TkU (Tq q) P' point 1 res2.1 ∧
        t.getD 2 0 = TkU (Tq q) P' point 2 res2.1) ∧ R q) h)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkU (Tq q) P' claim.weights point res2.1 t res2.2 hres2 hw ht hc, hR⟩).bind'
      fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkU (Tq q) P' point 0 res2.1 + b * (TkU (Tq q) P' point 1 res2.1 +
            b * TkU (Tq q) P' point 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun h ↦ hq ⟨h, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c h ↦ ClaimShapeU (P' + 5) c ∧
            Doomed C (fun q ↦ ClaimTrueF (Tq q) P' (toPackedU c) ∧ R q) h)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), [], point,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun h hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqU (Tq q) P' point res2.1 hpoint hres2 b).symm, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One unpacked layer of the `k`-segment GKR at `E2`**: from doom of "the claim's packed reading
holds of the states after the round" to doom of "the next claim's packed reading holds of the
states before it", claims of `P + 4 + k` coordinates read with `P + k - 1` pack bits. Lead `0`;
groups `(3, 2)` per equality and position round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpecU (g : SegShape) (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (R : β → Prop) (Tq : β → States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeU (P + 4 + g.k) claim) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerU g P step claim)
      (Doomed C (fun q ↦
        ClaimTrueF (afterRoundK g P (Tq q) step) (P + g.k - 1) (toPackedU claim) ∧ R q))
      (fun c h ↦ ClaimShapeU (P + 4 + g.k) c ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) (P + g.k - 1) (toPackedU c) ∧ R q) h) εS 0 T :=
  have hP : P + g.k - 1 + 5 = P + 4 + g.k := by have := g.hk; omega
  have hpt : claim.point.length = P + g.k - 1 + 5 := hshape.1.trans hP.symm
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPU_eqFamily (P + g.k - 1) claim.weights Tq claim.point hpt)
      (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSF g.sh (P + 8) step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨(afterRound_flatU g P (Tq q) step claim hshape).2 hv, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = P + g.k - 1 + 5 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXU_plainFamily (P + g.k - 1) claim.weights Tq res.2) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXU_nil, List.nil_append, FPU_full _ _ _ _ _ hpt hres], hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 11 then
      (tailSpecU hst hcard R Tq (P + g.k - 1) claim hshape.2 res.2 hres res2 hres2 hβ).mono
        (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXU_full _ _ _ _ _ hres2], hR⟩)
        (fun _ _ h ↦ ⟨⟨h.1.1.trans hP, h.1.2⟩, h.2⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hpt)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The unpacked layers of the `k`-segment GKR at `E2`, from depth `dep`**: from doom of "the
claim's packed reading holds of the states at depth `dep`" to doom of "the last claim's packed
reading holds of the inputs" (depth `d`). Lead `0`; each layer's groups `(3, 2)` per round and
`(2, 2)` for `β` at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpecU (g : SegShape) (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ) (hβ : errG gC2 2 + T ≤ εS) :
    (n dep : ℕ) → dep + n + 1 = g.d → (claim : KClaim E2) → ClaimShapeU (P + 4 + g.k) claim →
      Spec (layersU g P (List.range' dep (n + 1)) claim)
        (Doomed C (fun q ↦
          ClaimTrueF (statesOfK g P (Iq q) dep) (P + g.k - 1) (toPackedU claim) ∧ R q))
        (fun c h ↦ ClaimShapeU (P + 4 + g.k) c ∧
          Doomed C (fun q ↦
            ClaimTrueF (statesOfK g P (Iq q) g.d) (P + g.k - 1) (toPackedU c) ∧ R q) h)
        εS 0 T
  | 0, dep, hd, claim, hs =>
    ((layerSpecU (T := T) g hst hcard R (fun q ↦ statesOfK g P (Iq q) (dep + 1)) dep P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundK g P (Iq q) (by omega) (toPackedU claim)).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeU (P + 4 + g.k) c ∧
        Doomed C (fun q ↦
          ClaimTrueF (statesOfK g P (Iq q) g.d) (P + g.k - 1) (toPackedU c) ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show dep + 1 = g.d by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, dep, hd, claim, hs =>
    ((layerSpecU (T := 0) g hst hcard R (fun q ↦ statesOfK g P (Iq q) (dep + 1)) dep P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundK g P (Iq q) (by omega) (toPackedU claim)).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeU (P + 4 + g.k) c then
      (layersSpecU g hst hcard R Iq P hβ n (dep + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.KG
