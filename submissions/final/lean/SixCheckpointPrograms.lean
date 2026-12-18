-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B with 9-round `(z, y)` row-local sumcheck (`080`) on all 3 layers and Layer-0 `firstWArr`
-- pure-`eq` 9-round Gruen (`115`/`118`).
import SixCheckpointShape
import Lvm6Ride
import Lvm6KHead
import SixCheckpointPivot
import WeightedBoundary

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-- Unpacked 9-round `(z, y)` multi-segment layer tail: reads `b_1..b_4` (`E(4)`), derives `b_0`
linearly (`b5Of`), verifies `chiSum5 wx b = lv.2`, draws `β` (`G(3)`), and emits the next `KClaim`
with `batchWF5 lv.1 beta`. -/
def layerTailB5 (wx : ℕ → E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 4 >>= fun b4 ↦
  let b := b5Of wx lv.2 b4
  VerifierProgram.require (chiSum5 wx b = lv.2) >>= fun _ ↦
  e2Sample gC4 >>= fun beta ↦
  pure ⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 lv.1 beta)⟩

/-- Layer `0` (`step = 0`): `h + 3` pack rounds + `9` Gruen `(z, y)` rounds at `rhoPowF ++ ry`
(`rnd 2 2`) + unified 5-column tail (`wx = eqAtF rx`). -/
def layer0Multi (h : ℕ) (rx ry : List E2) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h 0 claim) >>= fun vp ↦
  packRoundsN gC3 (rhoPowF ++ ry) (vp.1 * cPowInvF) >>= fun lv ↦
  layerTailB5 (eqAtF rx) vp.2 (lv.2, lv.1)

/-- Layers `1` and `2` (`step = 1, 2`): `h + 3` pack rounds + `9` plain `(z, y)` rounds (`rnd 3 2`)
+ unified 5-column tail (`wx = WtF5 claim.weights · lv.1`). -/
def layer6Multi (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 9 none) >>= fun lv ↦
  layerTailB5 (fun x ↦ WtF5 claim.weights x lv.1) vp.2 lv

/-- All 3 unpacked multi-segment layers (`step = 0` Gruen, `steps = 1, 2` plain 9-round `(z, y)`). -/
def layers6Multi (h : ℕ) (rx ry : List E2) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  layer0Multi h rx ry claim >>= fun c1 ↦
  layer6Multi h 1 c1 >>= fun c2 ↦
  layer6Multi h 2 c2

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- Unified 5-column tail spec at `E2` (`gC4 = 3`, degree-4 `β` batching). -/
noncomputable def tailSpecMulti5 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (wx : ℕ → E2) (point : List E2) (hpoint : point.length = h + 3)
    (res2 : List E2 × E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layerTailB5 wx point res2)
      (Doomed C (fun q ↦ res2.2 = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun b4 ↦
    let b := b5Of wx res2.2 b4
    (Spec.require (Pre := fun hh ↦ b4.length = 3 + 1 ∧ Doomed C (fun q ↦
        res2.2 = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦
        (∀ k < 5, b.getD k 0 = TkB5 (Tq q) h point k res2.1) ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦ ⟨by
        rw [← hc, chiSum5]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' := Finset.mem_range.1 hx
        have h0 := ht x hx'
        have h1 := ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
        have h2 := ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
        dsimp only [b] at h0 h1 h2
        simp only [chi5, h0, h1, h2], hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x res2.1) beta ∧ R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR : R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_, hR⟩)
            have hk' := hall k hk
            simpa [List.getD_eq_getElem?_getD, hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun beta ↦
        (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
          (⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 res2.1 beta)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point res2.1 beta).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- Layer `0` (`step = 0`) spec using 9-round `(z, y)` Gruen `packRoundsN` at `rhoPowF ++ ry`. -/
noncomputable def layerSpecMulti0 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3) (claim : KClaim E2)
    (hshape : ClaimShapeB h claim) (hw : claim.weights = firstWeightsXYF rx ry)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer0Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 0 h claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((packGNSpec (T := 0) hst hcard R
      (EqFamilyF.mono (FXB0_eqFamily h Tq rx res.2 ry hry) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 (rhoPowF ++ ry) []
      (res.1 * cPowInvF) rfl).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          have h1 : res.1 = gtB (Tq q) h (firstWeightsXYF rx ry) res.2 := by
            have h0 := congrArg (· * cPowF) hv
            rw [mul_assoc, mul_comm cPowInvF cPowF, cPowF_mul_inv, mul_one] at h0
            rw [h0, mul_comm _ cPowF, FXB0_nil]
          rw [List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres, hw]
          exact h1, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.2.length = 9 then
      (tailSpecMulti5 hst hcard R Tq h (eqAtF rx) res.2 hres (res2.2, res2.1) hβ).mono
        (fun _ (hd : res2.2.length = (rhoPowF (F := E2) ++ ry).length ∧ Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
            dsimp only at hv
            rw [hv, List.nil_append, FXB0_full _ _ _ _ _ _ hry hres2, phiB0], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 (hh.1.trans (by simp [rhoPowF_length, hry])))
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- Layers `1` and `2` spec using 9-round `(z, y)` plain sumcheck (`080`). -/
noncomputable def layerSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer6Multi h step claim)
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
      (FXB5_plainFamily h claim.weights Tq res.2) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 9 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXB5_nil, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 9 then
      (tailSpecMulti5 hst hcard R Tq h (fun x ↦ WtF5 claim.weights x res2.1) res.2 hres res2 hβ).mono
        (fun _ (hd : res2.1.length = 9 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXB5_full _ _ _ _ _ hres2, phiB5], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- All 3 unpacked multi-segment layers (`step = 0` Gruen + `steps = 1, 2` 9-round `(z, y)`). -/
noncomputable def layersSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3)
    (hβ : errG gC4 4 + T ≤ εS) (claim : KClaim E2) (hs : ClaimShapeB h claim)
    (hw : claim.weights = firstWeightsXYF rx ry) :
    Spec (layers6Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h c ∧ R q) hh) εS 0 T :=
  ((layerSpecMulti0 (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 1) h rx ry hry claim hs hw
    errG_c4).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1 : ClaimShapeB h c1 then
    ((layerSpecMulti (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 2) 1 h c1 hc1
      errG_c4).mono (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c2 ↦
    if hc2 : ClaimShapeB h c2 then
      (layerSpecMulti (T := T) hst hcard R (fun q ↦ statesOfB (Iq q) 3) 2 h c2 hc2
        (by rw [Nat.cast_one, one_mul]; exact hβ)).mono
        (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h c2).2 hc, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc2 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl


/-! ## `rf7`: the typed sumchecks ride layers 1 and 2

The zerocheck (21 rounds) rides layer 1's sixteen instance rounds (its `τ_0..15` are layer 0's sixteen challenges,
the point of layer 1's claim) and the first five `(z, y)` rounds (five fresh `τ'`); the wiring (21 rounds) rides
layer 1's last four `(z, y)` rounds, layer 2's nine and the eight slot rounds. A layer crossed by a rider reads all
five column values: the host's end value is `chiSum5 wx b` and what is left of the combined end value is the
rider's carried claim. -/

open Lvm6.Ride

/-- **Tail of a layer crossed by a rider**: `E(5)` (`b_0..b_4`), `β` (`G(3)`); returns the next claim and the
rider's carried (scaled) claim `lv.2 + chiSum5 wx b`. -/
def layerTailR (wx : ℕ → E2) (point : List E2) (lv : List E2 × E2) : VerifierProgram (KClaim E2 × E2) :=
  e2Reads 5 >>= fun b ↦ e2Sample gC4 >>= fun beta ↦
  pure (⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 lv.1 beta)⟩, lv.2 + chiSum5 wx b)


/-! ## `rf8`: the accumulator rider and its product tree ride all three layers

The accumulator rider (43 rounds) rides layer 0's sixteen instance rounds and nine `(z, y)` rounds, layer 1's
sixteen instance rounds and first two cubic rounds; its product tree (four layers of 3, 4, 5, 6 variables) rides
layer 1's cubic rounds 3–9, layer 2's nine cubic rounds and the first two slot rounds. The zerocheck and the wiring
ride as in `rf7`. -/

/-- **Layer 0 with the accumulator rider on all its 25 rounds.** `require` (no host weight of the claim's point or of
`ry` is `0` or `1`), `G(1)` (`λ`), `G(1)` (`ρ_Φ`), `h + 3` equality rounds on
`value + iota + ρ_Φ·(y_A + λ·y_B)`, nine equality rounds at `rhoPowF ++ ry` on the whole value times `cPowInvF`, the
rider tail (`E(5)`, `G(3)`). Returns the next claim, the carry `K0`, the rider's multiplier `m0 = ρ_Φ·cPowInvF`,
`λ` and the nine challenges `g9`. -/
def layer0A (h : ℕ) (rx ry : List E2) (claim : KClaim E2) (yA yB : E2) :
    VerifierProgram (KClaim E2 × E2 × E2 × E2 × List E2) :=
  VerifierProgram.require (ne01 claim.point ∧ ne01 ry) >>= fun _ ↦
  e2Sample gC1 >>= fun lam ↦ e2Sample gC1 >>= fun ρΦ ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h 0 claim + ρΦ * (yA + lam * yB)) >>= fun vp ↦
  packRoundsN gC3 (rhoPowF ++ ry) (vp.1 * cPowInvF) >>= fun lv ↦
  layerTailR (eqAtF rx) vp.2 (lv.2, lv.1) >>= fun t ↦
  pure (t.1, t.2, ρΦ * cPowInvF, lam, lv.2)

/-- **Layer 1 with the accumulator rider's last 18 rounds, the zerocheck, the first four wiring rounds and the
tree's layers A and B riding** (A-layer position stage). `require` (the claim's point), `5 × G(1)` (`τ'`), `G(1)` (`μ`),
`G(1)` (`ρ_1`), `h + 3` equality rounds on `value + iota + ρ_1·K0`, two quadratic rounds, `accEnd` (`E(8)`,
`G(2) D(2)`, `G(1)`), three quadratic rounds, the homogeneous point of the zerocheck's five rounds (`warp`, no
transcript; a singular point fails), `E(3)` (`A, B, C`), `G(2)` (`γ`), `G(1)` (`ρ_w`), `treeEndW` (`E(2)`, `G(1)`, `G(1)`), four quadratic rounds,
the A-layer pivot with the carry (`E(3)`, `G(3)`), `treeEndW` on the carry. `pt25` is the rider's first 25
challenges. Returns the next claim, `(x*, γ, y4)`, the carry `K1`, `ρ_w`, `σ_C`, the tree point `z5` and the rider's
43 challenges. -/
def layer1A (phi : List E2 → E2) (h : ℕ) (claim : KClaim E2) (K0 m0 lam : E2) (pt25 : List E2) :
    VerifierProgram (KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2) :=
  VerifierProgram.require (ne01 claim.point) >>= fun _ ↦
  e2Samples gC1 5 >>= fun τ' ↦ e2Sample gC1 >>= fun μ ↦ e2Sample gC1 >>= fun ρ1 ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h 1 claim + ρ1 * K0) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 2 none) >>= fun l2 ↦
  accEnd phi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 >>= fun ae ↦
  sumcheckE2 gC3 ae.1 3 (List.replicate 3 none) >>= fun l3 ↦
  match WeightedFamily.warp τ' (l2.1 ++ l3.1) with
  | none => VerifierProgram.fail
  | some (zs, x5) =>
    e2Reads 3 >>= fun abc ↦ e2Sample gC2 >>= fun γ ↦ e2Sample gC1 >>= fun ρw ↦
    WeightedFamily.treeEndW ae.2.2 ae.2.1 l3.1 (l3.2 +
        μ * (zs * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
        ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) >>= fun te ↦
    sumcheckE2 gC3 te.1 3 (List.replicate 4 none) >>= fun l4 ↦
    positionCarry claim.weights (l2.1 ++ l3.1 ++ l4.1) vp.2 l4.2 >>= fun t ↦
    WeightedFamily.treeEndW te.2.2 te.2.1 l4.1 t.2 >>= fun tb ↦
    pure (t.1, (vp.2 ++ x5, γ, l4.1), tb.1, ρw, tb.2.2, tb.2.1, pt25 ++ vp.2 ++ l2.1)

/-- **Layer 2 with the carry waiting (the `h + 3` instance rounds) and riding (the nine position rounds), the
tree's layer C on the first five and layer D on the last four** (A-layer position stage). `G(1)` (`ρ_2`), the rounds on
`value + iota + ρ_2·K1`, five quadratic rounds, `treeEndW` (`E(2)`, `G(1)`, `G(1)`), four quadratic rounds, the
A-layer pivot with the carry (`E(3)`, `G(3)`). Returns the next claim, `y9`, the carry `K2`, `ρ_2`, `σ_D`, the tree
point `z6` and the last four challenges. -/
def layer2A (h : ℕ) (claim : KClaim E2) (K1 σC : E2) (z5 : List E2) :
    VerifierProgram (KClaim E2 × List E2 × E2 × E2 × E2 × List E2 × List E2) :=
  e2Sample gC1 >>= fun ρ2 ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h 2 claim + ρ2 * K1) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 5 none) >>= fun l5 ↦
  WeightedFamily.treeEndW (ρ2 * σC) z5 l5.1 l5.2 >>= fun te ↦
  sumcheckE2 gC3 te.1 3 (List.replicate 4 none) >>= fun l4 ↦
  positionCarry claim.weights (l5.1 ++ l4.1) vp.2 l4.2 >>= fun t ↦
  pure (t.1, l5.1 ++ l4.1, t.2, ρ2, te.2.2, te.2.1, l4.1)

/-- **All three layers with the three riders.** Returns the last claim, `(x*, γ, y4 ‖ y9)`, the carry `K2`, the
wiring multiplier `ρ_2·ρ_w`, the tree's state `(σ_D, z6, s4')` and the accumulator rider's `(λ, hosts, r)`
(`hosts` = the 41 host weights of its equality-hosted rounds, `r` = its 43 challenges). -/
def layers6MultiA (phi : List E2 → E2) (h : ℕ) (rx ry : List E2) (claim : KClaim E2) (yA yB : E2) :
    VerifierProgram (KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 × (E2 × List E2 × List E2) ×
      (E2 × List E2 × List E2)) :=
  layer0A h rx ry claim yA yB >>= fun r0 ↦
  layer1A phi h r0.1 r0.2.1 r0.2.2.1 r0.2.2.2.1 (r0.1.point ++ r0.2.2.2.2) >>= fun r1 ↦
  layer2A h r1.1 r1.2.2.1 r1.2.2.2.2.1 r1.2.2.2.2.2.1 >>= fun r2 ↦
  pure (r2.1, (r1.2.1.1, r1.2.1.2.1, r1.2.1.2.2 ++ r2.2.1), r2.2.2.1, r2.2.2.2.1 * r1.2.2.2.1,
    (r2.2.2.2.2.1, r2.2.2.2.2.2.1, r2.2.2.2.2.2.2),
    (r0.2.2.2.1, claim.point ++ rhoPowF ++ ry ++ r0.1.point, r1.2.2.2.2.2.2))


/-! ### The riders' doom-calculus specs -/

open Classical in
/-- **The rider tail**: from doom of "the combined end value is the host's `chi` sum plus the rider's carried claim
`Kq`" to doom of "the next claim is true and the carry returned is `Kq`". The five column values are read, so the
split is deterministic; `β` escapes at `errG gC4 4`. -/
noncomputable def tailSpecR (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Kq : β → E2) (h : ℕ) (wx : ℕ → E2) (point : List E2) (hpoint : point.length = h + 3)
    (lv : List E2 × E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layerTailR wx point lv)
      (Doomed C (fun q ↦ lv.2 = (∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x) + Kq q ∧
        R q))
      (fun res hh ↦ res.1.point = point ∧ ClaimShapeB h res.1 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧ res.2 = Kq q ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 4).bind' fun b ↦
    ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard
        (fun q ↦ (∀ k < 5, b.getD k 0 = TkB5 (Tq q) h point k lv.1) ∧ lv.2 + chiSum5 wx b = Kq q ∧ R q)
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x lv.1) beta ∧
            lv.2 + chiSum5 wx b = Kq q ∧ R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR : lv.2 + chiSum5 wx b = Kq q ∧ R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_, hR⟩)
            have hk' := hall k hk
            simpa [List.getD_eq_getElem?_getD, hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
      (fun _ hpre ↦ Doomed.mono hpre.2 fun q ⟨ht, hK, hR⟩ ↦ ⟨by
        have hsum : chiSum5 wx b = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x := by
          rw [chiSum5]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := Finset.mem_range.1 hx
          have h0 := ht x hx'
          have h1 := ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
          have h2 := ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
          simp only [chi5, h0, h1, h2]
        rw [← hsum, ← hK, add_comm lv.2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun beta ↦
        (Spec.ret (Post := fun (res : KClaim E2 × E2) hh ↦ res.1.point = point ∧ ClaimShapeB h res.1 ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧ res.2 = Kq q ∧ R q) hh)
          ((⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 lv.1 beta)⟩ : KClaim E2),
            lv.2 + chiSum5 wx b)).mono
          (fun _ hd ↦ ⟨rfl, ⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hK, hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point lv.1 beta).symm, hK, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-- The joined claim `a + ρ·b = fa + ρ·fb` as a definition. -/
def JoinsTo (a b ρ fa fb : E2) : Prop := a + ρ * b = fa + ρ * fb

theorem JoinsTo.of_eq {a b ρ fa fb : E2} (h : a + ρ * b = fa + ρ * fb) : JoinsTo a b ρ fa fb := h

theorem JoinsTo.of_zero {a ρ fa fb : E2} (h : a = fa + ρ * fb) : JoinsTo a 0 ρ fa fb := by
  rw [JoinsTo, mul_zero, add_zero]; exact h

noncomputable def joinSpecK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) {g : ℕ} (hg : g ≤ 64)
    (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (he : ((1 : ℕ) : ℝ≥0∞) * errG g 1 + T ≤ εS) :
    Spec (e2Sample g) (Doomed C (fun q ↦ a = Fa q ∧ b = Fb q ∧ R q))
      (fun ρ h ↦ Doomed C (fun q ↦ JoinsTo a b ρ (Fa q) (Fb q) ∧ R q) h) εS 0 T :=
  joinSpec hst hcard hg a b Fa Fb R he

/-! ### `rf8`: layer 0 hosts the accumulator rider -/

theorem rhoPowFK_ne01 : (rhoPowFK.all fun x ↦ decide (x ≠ 0 ∧ x ≠ 1)) = true := by decide +kernel

/-- **The six constant host weights of layer 0's `(z, y)` rounds are neither `0` nor `1`** (static). -/
theorem rhoPowF_ne01 : ne01 (rhoPowF (F := E2)) := by
  intro τ hτ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hτ
  obtain ⟨h0, h1⟩ := of_decide_eq_true (List.all_eq_true.1 rhoPowFK_ne01 x hx)
  refine ⟨fun e ↦ h0 (Lvm.FK.toBF64_injective ((algebraMap K E2).injective ?_)),
    fun e ↦ h1 (Lvm.FK.toBF64_injective ((algebraMap K E2).injective ?_))⟩
  · rw [Lvm.FK.toBF64_zero, map_zero]; exact e
  · rw [Lvm.FK.toBF64_one, map_one]; exact e

/-- **The `(z, y)` transition of layer 0 with a rider**: the whole combined value is multiplied by `cPowInvF`, so a
rider of multiplier `ρ` continues with multiplier `ρ·cPowInvF`. -/
theorem gruen_split {v F0 g ρ X : E2} (hv : v * cPowInvF = F0 + ρ * cPowInvF * X) (hg : cPowF * F0 = g) :
    v = g + ρ * X := by
  linear_combination cPowF * hv + hg - (v - ρ * X) * (cPowF_mul_inv (F := E2))

open Classical in
/-- **Layer 0 with the accumulator rider on its 25 rounds** (`h + 3 = 16`) and the zerocheck's zero test moving
along its sixteen instance rounds. `λ` joins the two claimed evaluations (`hstart`: the rider's start), `ρ_Φ`
joins the rider to the host; sixteen equality rounds at the claim's point, nine at `rhoPowF ++ ry` on the whole
value times `cPowInvF`; the carry out is `m0 = ρ_Φ·cPowInvF` times the rider's claim after 25 rounds. -/
noncomputable def layer0ASpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Rd : Rider β) (Ar : E2 → AccRider β) (SA SB : β → E2)
    (hstart : ∀ l q, (Ar l).P q [] [] = SA q + l * SB q)
    (Tq : β → States) (h : ℕ) (hh16 : h + 3 = 16) (rx ry : List E2) (hry : ry.length = 3)
    (claim : KClaim E2) (hshape : ClaimShapeB h claim) (hw : claim.weights = firstWeightsXYF rx ry)
    (yA yB : E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer0A h rx ry claim yA yB)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ ZeroOnF (Rd.δ q) [] 21 ∧
        yA = SA q ∧ yB = SB q ∧ R q))
      (fun res hh ↦ ClaimShapeB h res.1 ∧ res.2.2.2.2.length = 9 ∧ (ne01 claim.point ∧ ne01 ry) ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧ ZeroOnF (Rd.δ q) res.1.point 21 ∧
          res.2.1 = res.2.2.1 * (Ar res.2.2.2.1).P q (claim.point.map some ++ (rhoPowF ++ ry).map some)
            (res.1.point ++ res.2.2.2.2) ∧ R q) hh) εS 0 T := by
  have hp : claim.point.length = 16 := hshape.1.trans hh16
  unfold layer0A
  refine (Spec.require (T := 0) (Post := fun _ hh ↦ (ne01 claim.point ∧ ne01 ry) ∧
      Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ ZeroOnF (Rd.δ q) [] 21 ∧
        yA = SA q ∧ yB = SB q ∧ R q) hh)
    fun _ hpre hc ↦ ⟨hc, hpre⟩).bind' fun _ ↦ ?_
  by_cases hne : ne01 claim.point ∧ ne01 ry
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hne hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  -- `λ` joins the two claimed evaluations
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) yA yB SA SB
      (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ ZeroOnF (Rd.δ q) [] 21 ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨ha, hb, hc, hz, hR⟩ ↦ ⟨hc, hz, ha, hb, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun lam ↦ ?_
  -- `ρ_Φ` joins the rider to the host
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num)
      (claim.value + iotaSB h 0 claim) (yA + lam * yB)
      (fun q ↦ FPB (Tq q) h claim.weights claim.point []) (fun q ↦ (Ar lam).P q [] [])
      (fun q ↦ ZeroOnF (Rd.δ q) [] 21 ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha, hb, hz, hR⟩ ↦
      ⟨JoinsTo.of_eq (hb.trans (hstart lam q)), claimTrueB_of_iota (Tq q) 0 h claim hshape.1 ha, hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρΦ ↦ ?_
  -- sixteen equality rounds on host + `ρ_Φ`·rider; the zero test moves
  refine ((packGNSpecDyn (T := 0) hst hcard R (fun acc q ↦ ZeroOnF (Rd.δ q) acc 21)
      ((EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3)).addMul
        ((Ar lam).toMixRider.eqFamily [] [] claim.point rfl (by rw [hp]; norm_num) hne.1) (by norm_num) ρΦ)
      (by norm_num) (g := gC3) (by norm_num)
      (fun acc q hacc hne ↦ zeroOn_dyn_escape (by norm_num) Rd.δ 21 (by norm_num) acc q (by omega) hne)
      errG_c3 claim.point [] (claim.value + iotaSB h 0 claim + ρΦ * (yA + lam * yB)) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hz, hR⟩ ↦
      ⟨JoinsTo.of_eq (by rw [hv, MixRider.eq_nil]), hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hx16 : vp.2.length = h + 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hx16 (hd.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hr9 : (rhoPowF (F := E2) ++ ry).length = 9 := by simp [rhoPowF_length, hry]
  -- nine equality rounds at `rhoPowF ++ ry` on the whole value times `cPowInvF`
  refine ((packGNSpec (T := 0) hst hcard (fun q ↦ ZeroOnF (Rd.δ q) vp.2 21 ∧ R q)
      ((EqFamilyF.mono (FXB0_eqFamily h Tq rx vp.2 ry hry) (by norm_num : 2 ≤ 3)).addMul
        ((Ar lam).toMixRider.eqFamily (claim.point.map some) vp.2 (rhoPowF ++ ry)
          (by rw [List.length_map, hx16, hshape.1]) (by rw [hx16, hh16, hr9]; norm_num) (ne01_append.2 ⟨rhoPowF_ne01, hne.2⟩))
        (by norm_num) (ρΦ * cPowInvF))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 (rhoPowF ++ ry) []
      (vp.1 * cPowInvF) rfl).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hz, hR⟩ ↦ ⟨by
        rw [MixRider.eq_nil] at hv
        simp only [List.nil_append]
        rw [List.take_of_length_le (by rw [hx16, hshape.1]), FPB_full _ _ _ _ _ hshape.1 hx16, hw]
        exact gruen_split hv (FXB0_nil (Tq q) h rx vp.2 ry), hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
  by_cases hg9 : lv.2.length = 9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hg9 (hd.1.trans hr9)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  -- the tail: the host's five column values, the carry is the rider's
  refine ((tailSpecR hst hcard (fun q ↦ ZeroOnF (Rd.δ q) vp.2 21 ∧ R q) Tq
      (fun q ↦ ρΦ * cPowInvF * (Ar lam).P q (claim.point.map some ++ (rhoPowF ++ ry).map some) (vp.2 ++ lv.2))
      h (eqAtF rx) vp.2 hx16 (lv.2, lv.1) hβ).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
        dsimp only at hv
        rw [hv, List.nil_append, FXB0_full _ _ _ _ _ _ hry hg9, phiB0,
          (Ar lam).toMixRider.eq_full _ _ _ q (hg9.trans hr9.symm)], hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret (t.1, t.2, ρΦ * cPowInvF, lam, lv.2)).mono
    (fun _ hd ↦ ⟨hd.2.1, hg9, hne, Doomed.mono hd.2.2 fun q ⟨hc, hz, hK, hR⟩ ↦
      ⟨hc, hd.1 ▸ hK, hd.1 ▸ hz, hR⟩⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-! ### The A-layer position stage: host family, warped riders, error units -/

section ALayer

/-- **The A-layer host of a layer** after its instance rounds bound the point `pt`: the 9-round family
`Σ_h Ã_h B̃_h` of the tables of the claim's weights `w` and the linear-layer outputs at `pt`. -/
noncomputable def hostA (states : β → States) (h : ℕ) (w pt : List E2) (q : β) (acc : List E2) : E2 :=
  FXA (aTabA fun j ↦ ShatB (states q) h j pt) (aTabB w fun j ↦ ShatB (states q) h j pt) acc

theorem hostA_plain (states : β → States) (h : ℕ) (w pt : List E2) :
    PlainFamilyF (fun q acc ↦ hostA states h w pt q acc) 2 9 :=
  FXA_plain (fun q ↦ aTabA fun j ↦ ShatB (states q) h j pt) (fun q ↦ aTabB w fun j ↦ ShatB (states q) h j pt)

theorem hostA_nil (states : β → States) (h : ℕ) (w pt : List E2) (q : β) :
    hostA states h w pt q [] = gtB (states q) h w pt :=
  FXA_nil_gtB (states q) h w pt

theorem hostA_full (states : β → States) (h : ℕ) (w pt : List E2) (q : β) {acc : List E2}
    (ha : acc.length = 9) :
    hostA states h w pt q acc =
      aSumPair (aTabA fun j ↦ ShatB (states q) h j pt) (aTabB w fun j ↦ ShatB (states q) h j pt) acc :=
  FXA_full _ _ ha

theorem zRound_family (rd : Rider β) (z x : List E2) :
    PlainFamilyF (fun q acc ↦ WeightedFamily.zRound rd z x q acc) 2 z.length :=
  WeightedFamily.weightedSum_family WeightedFamily.third z (fun q u ↦ rd.G q (x ++ u))

theorem treeRound_family (leaf : β → ℕ → E2) (d : ℕ) (z : List E2) :
    PlainFamilyF (fun q acc ↦ WeightedFamily.treeRound leaf d z q acc) 2 z.length :=
  WeightedFamily.weightedSum_family WeightedFamily.third z
    (fun q p ↦ Tree.mle (leaf q) (d+1) (p ++ [0]) * Tree.mle (leaf q) (d+1) (p ++ [1]))

theorem treeRound_nil (leaf : β → ℕ → E2) {d : ℕ} (hd : d < 7) {z : List E2} (hz : z.length = d) (q : β) :
    WeightedFamily.treeRound leaf d z q [] = Tree.mle (leaf q) d z := by
  subst hz
  exact WeightedFamily.tree_start leaf WeightedFamily.third WeightedFamily.third_ne_zero
    WeightedFamily.third_ne_one z hd q

theorem zRound_start (rd : Rider β) (p z x : List E2) (hp : p.length = 16) (hz : z.length = 5)
    (hx : x.length = 16) (q : β) :
    rd.zEq (p ++ z) q x = WeightedFamily.zRound rd z x q [] :=
  WeightedFamily.zero_start rd WeightedFamily.third WeightedFamily.third_ne_zero WeightedFamily.third_ne_one
    p z x hp hz hx q

theorem errG_le_deg {g d d' : ℕ} (hd : d ≤ d') : errG g d ≤ errG g d' := by
  unfold errG
  gcongr

/-- A quadratic position round at `gC3` (two bits, as `gC2`). -/
theorem errG_q3 : ((1 : ℕ) : ℝ≥0∞) * errG gC3 2 + 0 ≤ εS := errG_c2

/-- The pivot's `β` at `gC4` (degree two). -/
theorem errG_c4_2 : ((1 : ℕ) : ℝ≥0∞) * errG gC4 2 + 0 ≤ εS :=
  le_trans (by
    have := errG_le_deg (g := gC4) (d := 2) (d' := 4) (by norm_num)
    gcongr) errG_c4

end ALayer

end Lvm6.KBB.Six
