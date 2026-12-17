-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B with 9-round `(z, y)` row-local sumcheck (`080`) on all 3 layers and Layer-0 `firstWArr`
-- pure-`eq` 9-round Gruen (`115`/`118`).
import Lvm6KMultiShapeB
import Lvm6Ride

set_option autoImplicit false

namespace Lvm6.KBB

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

/-- **The tail of layer 2, where the wiring ends** (`noslot-a1b`): `E(4)` (`b_1..b_4`), `E(1)` (`w_fin`, the wiring's
end value); `b_0` is derived from `chiSum5 wx b = value + m·w_fin` (`b5Of`) and the equation checked; `β` (`G(3)`).
Returns the next claim and `w_fin`. -/
def layerTailRW (wx : ℕ → E2) (point : List E2) (lv : List E2 × E2) (m : E2) : VerifierProgram (KClaim E2 × E2) :=
  e2Reads 4 >>= fun b4 ↦ e2Read >>= fun wfin ↦
  let b := b5Of wx (lv.2 + m * wfin) b4
  VerifierProgram.require (chiSum5 wx b = lv.2 + m * wfin) >>= fun _ ↦
  e2Sample gC4 >>= fun beta ↦
  pure (⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 lv.1 beta)⟩, wfin)

/-- **Layer 1 with the zerocheck (21 rounds) and the first four wiring rounds riding.** `5 × G(1)` (`τ'`), `G(1)`
(`μ`), `h + 3` equality rounds at the claim's point, five plain cubic rounds, `E(3)` (`A, B, C` at
`x* = x16 ‖ x5`), `G(2)` (`γ`), `G(1)` (`ρ_w`), four plain cubic rounds, the rider tail.
Returns the next claim, `(x*, γ, y4)`, the carry `K1` and the wiring multiplier `ρ_w`. -/
def layer1R (h : ℕ) (claim : KClaim E2) :
    VerifierProgram (KClaim E2 × (List E2 × E2 × List E2) × E2 × E2) :=
  e2Samples gC1 5 >>= fun τ' ↦ e2Sample gC1 >>= fun μ ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h 1 claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 5 none) >>= fun l5 ↦
  e2Reads 3 >>= fun abc ↦
  e2Sample gC2 >>= fun γ ↦ e2Sample gC1 >>= fun ρw ↦
  sumcheckE2 gC3 (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) 4 (List.replicate 4 none) >>= fun l4 ↦
  layerTailR (fun x ↦ WtF5 claim.weights x (l5.1 ++ l4.1)) vp.2 (l5.1 ++ l4.1, l4.2) >>= fun t ↦
  pure (t.1, (vp.2 ++ l5.1, γ, l4.1), t.2, ρw)

/-- **Layer 2 with the wiring waiting, then riding** (`noslot-a1`). `G(1)` (`ρ_2`); the first eight instance
rounds in equality mode on `value + iota + ρ_2·K1` (the wiring waits); the other instance rounds as plain cubic
rounds (the host's round with its equality factor `1 + r_i + T` multiplied in, plus the wiring's); the nine
`(z, y)` rounds on the host scaled by `e = eq_eval(point.drop 8, x8')` plus the wiring; the rider tail with the
weights scaled by `e`. Returns the next claim, `x8' ‖ y9` (the wiring's challenges here), the carry `K2` and
`ρ_2`. -/
def layer2R (h : ℕ) (claim : KClaim E2) (K1 ρw : E2) : VerifierProgram (KClaim E2 × List E2 × E2 × E2) :=
  e2Sample gC1 >>= fun ρ2 ↦
  packRoundsN gC3 (claim.point.take 8) (claim.value + iotaSB h 2 claim + ρ2 * K1) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 8 none) >>= fun l8 ↦
  sumcheckE2 gC3 l8.2 4 (List.replicate 9 none) >>= fun lv ↦
  layerTailRW (fun x ↦ eqEvalF (claim.point.drop 8) l8.1 * WtF5 claim.weights x lv.1) (vp.2 ++ l8.1) lv
    (ρ2 * ρw) >>= fun t ↦
  pure (t.1, l8.1 ++ lv.1, t.2, ρ2)

/-- **All three layers with the riders** (layer 0 unchanged). Returns the last claim, `(x*, γ, y4 ‖ y9)`, the
carry `K2` and the wiring multiplier `ρ_2·ρ_w`. -/
def layers6MultiR (h : ℕ) (rx ry : List E2) (claim : KClaim E2) :
    VerifierProgram (KClaim E2 × (List E2 × E2 × List E2) × E2 × E2) :=
  layer0Multi h rx ry claim >>= fun c1 ↦
  layer1R h c1 >>= fun r1 ↦
  layer2R h r1.1 r1.2.2.1 r1.2.2.2 >>= fun r2 ↦
  pure (r2.1, (r1.2.1.1, r1.2.1.2.1, r1.2.1.2.2 ++ r2.2.1), r2.2.2.1, r2.2.2.2 * r1.2.2.2)


/-! ### The riders' doom-calculus specs -/

open Classical in
/-- `tailSpecMulti5` with the returned claim's point in the postcondition. -/
noncomputable def tailSpecMulti5P (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (wx : ℕ → E2) (point : List E2) (hpoint : point.length = h + 3)
    (res2 : List E2 × E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layerTailB5 wx point res2)
      (Doomed C (fun q ↦ res2.2 = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x ∧ R q))
      (fun c hh ↦ c.point = point ∧ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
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
        (Spec.ret (Post := fun c hh ↦ c.point = point ∧ ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
          (⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 res2.1 beta)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨rfl, ⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point res2.1 beta).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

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

open Classical in
/-- **The tail of layer 2, where the wiring ends** (`noslot-a1b`): from doom of "the combined end value is the host's
`chi` sum plus `m` times the wiring's end value `Wq`" to doom of "the next claim is true and `w_fin` is `Wq`". `b_0`
is derived and the equation checked: if `b` are the true columns and `w_fin = Wq`, the combined value was the sum. -/
noncomputable def tailSpecRW (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Wq : β → E2) (h : ℕ) (wx : ℕ → E2) (point : List E2) (hpoint : point.length = h + 3)
    (lv : List E2 × E2) (m : E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layerTailRW wx point lv m)
      (Doomed C (fun q ↦ lv.2 = (∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x) + m * Wq q ∧
        R q))
      (fun res hh ↦ res.1.point = point ∧ ClaimShapeB h res.1 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧ res.2 = Wq q ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun b4 ↦
  ((e2ReadSpec (T := 0) hst _ zero_le).mono (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind'
    fun wfin ↦
    let b := b5Of wx (lv.2 + m * wfin) b4
    (Spec.require (Pre := fun hh ↦ Doomed C (fun q ↦
        lv.2 = (∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x) + m * Wq q ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦
        (∀ k < 5, b.getD k 0 = TkB5 (Tq q) h point k lv.1) ∧ wfin = Wq q ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre fun q ⟨ht, hw, hR⟩ ↦ ⟨by
        have hsum : chiSum5 wx b = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x := by
          rw [chiSum5]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := Finset.mem_range.1 hx
          have h0 := ht x hx'
          have h1 := ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
          have h2 := ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
          simp only [chi5, h0, h1, h2]
        rw [← hsum, hc, ← hw, add_assoc, CharTwo.add_self_eq_zero, add_zero], hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x lv.1) beta ∧ wfin = Wq q ∧ R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR : wfin = Wq q ∧ R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_, hR⟩)
            have hk' := hall k hk
            simpa [List.getD_eq_getElem?_getD, hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun beta ↦
        (Spec.ret (Post := fun (res : KClaim E2 × E2) hh ↦ res.1.point = point ∧ ClaimShapeB h res.1 ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧ res.2 = Wq q ∧ R q) hh)
          ((⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 lv.1 beta)⟩ : KClaim E2), wfin)).mono
          (fun _ hd ↦ ⟨rfl, ⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hw, hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point lv.1 beta).symm, hw, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **Layer 0 with the rider's zero test moving along its sixteen instance rounds** (`h + 3 = 16`): `layerSpecMulti0`
with `ZeroOnF (Rd.δ q) · 21` carried from `[]` to the next claim's point (the sixteen round challenges, the
zerocheck's `τ_0..15`); each of those challenges also pays the zero test's coordinate escape inside the round's
group (degree `1 ≤ 3`). -/
noncomputable def layerSpecMulti0R (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Rd : Rider β) (Tq : β → States) (h : ℕ) (hh16 : h + 3 = 16) (rx ry : List E2) (hry : ry.length = 3)
    (claim : KClaim E2) (hshape : ClaimShapeB h claim) (hw : claim.weights = firstWeightsXYF rx ry)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer0Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ ZeroOnF (Rd.δ q) [] 21 ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ ZeroOnF (Rd.δ q) c.point 21 ∧ R q) hh) εS 0 T :=
  have hp : claim.point.length = 16 := hshape.1.trans hh16
  ((packGNSpecDyn (T := 0) hst hcard R (fun acc q ↦ ZeroOnF (Rd.δ q) acc 21)
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num)
    (fun acc q hacc hne ↦ zeroOn_dyn_escape (by norm_num) Rd.δ 21 (by norm_num) acc q (by omega) hne)
    errG_c3 claim.point [] (claim.value + iotaSB h 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hz, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 0 h claim hshape.1 hv, hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((packGNSpec (T := 0) hst hcard (fun q ↦ ZeroOnF (Rd.δ q) res.2 21 ∧ R q)
      (EqFamilyF.mono (FXB0_eqFamily h Tq rx res.2 ry hry) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 (rhoPowF ++ ry) []
      (res.1 * cPowInvF) rfl).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hz, hR⟩ ↦ ⟨by
          have h1 : res.1 = gtB (Tq q) h (firstWeightsXYF rx ry) res.2 := by
            have h0 := congrArg (· * cPowF) hv
            rw [mul_assoc, mul_comm cPowInvF cPowF, cPowF_mul_inv, mul_one] at h0
            rw [h0, mul_comm _ cPowF, FXB0_nil]
          rw [List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres, hw]
          exact h1, hz, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.2.length = 9 then
      (tailSpecMulti5P hst hcard (fun q ↦ ZeroOnF (Rd.δ q) res.2 21 ∧ R q) Tq h (eqAtF rx) res.2 hres
          (res2.2, res2.1) hβ).mono
        (fun _ (hd : res2.2.length = (rhoPowF (F := E2) ++ ry).length ∧ Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
            dsimp only at hv
            rw [hv, List.nil_append, FXB0_full _ _ _ _ _ _ hry hres2, phiB0], hR⟩)
        (fun c _ hh ↦ ⟨hh.2.1, Doomed.mono hh.2.2 fun q ⟨hc, hz, hR⟩ ↦ ⟨hc, by rw [← hh.1]; exact hz, hR⟩⟩)
        le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 (hh.1.trans (by simp [rhoPowF_length, hry])))
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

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

open Classical in
/-- **Layer 1 with the zerocheck and the first four wiring rounds riding** (`h + 3 = 16`). From doom of "the claim
is true after round 1, the zero test holds at the claim's point" to doom of "the next claim is true and the carry
is `ρ_w` times the wiring's claim after `y4`, at `(γ, x*)`". -/
noncomputable def layer1RSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Rd : Rider β)
    (Tq : β → States) (h : ℕ) (hh16 : h + 3 = 16) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer1R h claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 1) h claim ∧ ZeroOnF (Rd.δ q) claim.point 21 ∧ R q))
      (fun res hh ↦ ClaimShapeB h res.1 ∧ res.2.1.1.length = 21 ∧ res.2.1.2.2.length = 4 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧
          res.2.2.1 = res.2.2.2 * Rd.wPl res.2.1.2.1 res.2.1.1 q res.2.1.2.2 ∧ R q) hh) εS 0 T := by
  have hp : claim.point.length = 16 := hshape.1.trans hh16
  unfold layer1R
  -- the five fresh zero-test coordinates `τ'`
  refine ((zeroMoreSpec (T := 0) hst hcard (g := gC1) (by norm_num) Rd.δ
      (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 1) h claim ∧ R q) claim.point (n := 21) (m := 4) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hc, hR⟩ ↦ ⟨hc, hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun τ' ↦ ?_
  by_cases hτ' : τ'.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hτ' hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hτ : (claim.point ++ τ').length = 21 := by simp [hp, hτ']
  -- `μ` joins the zerocheck (claim `0`)
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num)
      (claim.value + iotaSB h 1 claim) 0
      (fun q ↦ FPB (Tq q) h claim.weights claim.point [])
      (fun q ↦ Rd.zEq (claim.point ++ τ') q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨ha, hb, hR⟩ ↦
      ⟨(Rd.zEq_nil_iff _ hτ q).1 hb.symm, claimTrueB_of_iota (Tq q) 1 h claim hshape.1 ha, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun μ ↦ ?_
  -- sixteen equality rounds on host + `μ`·zerocheck
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3)).addMul
        (Rd.zEq_eqFamily_take claim.point τ' hτ) (by norm_num) μ)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
      (claim.value + iotaSB h 1 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨JoinsTo.of_zero hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hx16 : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hx16 (hd.1.trans hp)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hx16' : vp.2.length = h + 3 := hx16.trans hh16.symm
  -- five cubic rounds on host + `μ`·zerocheck
  refine ((sumcheckGSpec (T := 0) hst hcard R
      (((FXB5_plainFamily h claim.weights Tq vp.2).le (by norm_num : 5 ≤ 9)).addMul
        (Rd.zPl_plainFamily τ' vp.2 hτ') le_rfl le_rfl μ)
      (count := 4) (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3 5 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
      rw [hv, FXB5_nil, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hx16',
        Rd.zEq_bridge claim.point τ' vp.2 hp hτ' hx16 q], hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l5 ↦ ?_
  by_cases hl5 : l5.1.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl5 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hxs : (vp.2 ++ l5.1).length = 21 := by simp [hx16, hl5]
  -- `E(3)`: the three column values at `x*`
  refine ((e2ReadsSpec (T := 0) hst (fun q ↦ l5.2 = FXB5 (Tq q) h claim.weights vp.2 ([] ++ l5.1) +
      μ * Rd.zPl τ' vp.2 q ([] ++ l5.1) ∧ R q) zero_le 2).mono
    (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun abc ↦ ?_
  by_cases habc : abc.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ habc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  -- `γ` batches the three values (the host's part of the split rides in the side predicate)
  refine ((batch3Spec (T := 0) hst hcard (g := gC2) (by norm_num) abc habc
      (fun q ↦ Rd.vals q (vp.2 ++ l5.1)) (fun q ↦ Rd.vlen q _)
      (fun q ↦ l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) =
        FXB5 (Tq q) h claim.weights vp.2 l5.1 ∧ R q) errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hH, hR⟩ ↦ ⟨by
      rw [List.nil_append, Rd.zPl_full τ' vp.2 l5.1 hτ' hx16 hl5 q, ← hv]
      exact split_add hH.symm, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
  -- `ρ_w` joins the wiring
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num)
      (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)))
      (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)
      (fun q ↦ FXB5 (Tq q) h claim.weights vp.2 l5.1)
      (fun q ↦ Rd.wPl γ (vp.2 ++ l5.1) q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha, hb, hR⟩ ↦
      ⟨by rw [← Rd.wPl_nil γ _ hxs q]; exact hb, ha, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρw ↦ ?_
  -- four cubic rounds on host + `ρ_w`·wiring
  refine ((sumcheckGSpec (T := 0) hst hcard R
      ((((FXB5_plainFamily h claim.weights Tq vp.2).shift l5.1).le (N' := 4) (by omega)).addMul
        (Rd.wPl_plainFamily γ (vp.2 ++ l5.1)) (by norm_num) (by norm_num) ρw)
      (count := 4) (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3 4 []
      (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
        ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨JoinsTo.of_eq (by rw [hv, List.append_nil]), hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l4 ↦ ?_
  by_cases hl4 : l4.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl4 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  -- the tail: the host's five column values, the carry is what is left
  refine ((tailSpecR hst hcard R Tq (fun q ↦ ρw * Rd.wPl γ (vp.2 ++ l5.1) q l4.1) h
      (fun x ↦ WtF5 claim.weights x (l5.1 ++ l4.1)) vp.2 hx16' (l5.1 ++ l4.1, l4.2) hβ).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
      dsimp only at hv
      rw [hv, List.nil_append, FXB5_full _ _ _ _ _ (by simp [hl5, hl4]), phiB5], hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret (t.1, (vp.2 ++ l5.1, γ, l4.1), t.2, ρw)).mono
    (fun _ hd ↦ ⟨hd.2.1, hxs, hl4, hd.2.2⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **Layer 2 with the wiring waiting, then riding** (`noslot-a1`, `h + 3 = 16`): the carry `K1 = m1·wPl γ xs · y4`
is a constant through the first eight instance rounds (equality mode), rides the last eight (sent plain: the host's
family is `eq_eval(point.drop 8, ·)` times its equality family, `EqFamilyF.toPlain`) and the nine `(z, y)` rounds
(the host scaled by `e`); the carry out is `(ρ_2·m1)·wPl γ xs · (y4 ‖ x8' ‖ y9)`. -/
noncomputable def layer2RSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Rd : Rider β)
    (Tq : β → States) (h : ℕ) (hh16 : h + 3 = 16) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (K1 m1 γ : E2) (xs y4 : List E2) (hy4 : y4.length = 4) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer2R h claim K1 m1)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 2) h claim ∧ K1 = m1 * Rd.wPl γ xs q y4 ∧ R q))
      (fun res hh ↦ ClaimShapeB h res.1 ∧ res.2.1.length = 17 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧
          res.2.2.1 = Rd.W q γ xs (y4 ++ res.2.1) ∧ R q) hh) εS 0 T := by
  have hp : claim.point.length = 16 := hshape.1.trans hh16
  unfold layer2R
  refine ((joinSpec (T := 0) hst hcard (g := gC1) (by norm_num)
      (claim.value + iotaSB h 2 claim) K1
      (fun q ↦ FPB (Tq q) h claim.weights claim.point [])
      (fun q ↦ m1 * Rd.wPl γ xs q y4) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha, hb, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 2 h claim hshape.1 ha, hb, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ2 ↦ ?_
  -- eight equality rounds: the host, the wiring waiting
  refine ((packGNSpec (T := 0) hst hcard R
      (((EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3)).takeN 8).add_const
        (fun q ↦ ρ2 * (m1 * Rd.wPl γ xs q y4)))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 (claim.point.take 8) []
      (claim.value + iotaSB h 2 claim + ρ2 * K1) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp : vp.2.length = 8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans (by simp [hp]))) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hd8 : (claim.point.drop vp.2.length).length = 8 := by simp [hvp, hp]
  -- the other instance rounds sent plain: `eq_eval(point.drop 8, ·)·host + (ρ_2·m1)·wiring`
  refine ((sumcheckGSpec (T := 0) hst hcard R
      ((((FPB_eqFamily h claim.weights Tq claim.point hshape.1).drop vp.2).toPlain).addMul
        (Rd.wPl_shift γ xs y4) (by norm_num) (by rw [hd8, hy4]; omega) (ρ2 * m1))
      (count := 4) (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3 8 [] vp.1
      (by rw [List.length_nil, zero_add, hd8])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
      rw [hv]; simp only [List.nil_append, List.append_nil, eqEvalF_nil_right', one_mul, mul_assoc], hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l8 ↦ ?_
  by_cases hl8 : l8.1.length = 8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl8 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hpt : (vp.2 ++ l8.1).length = h + 3 := by rw [List.length_append, hvp, hl8]; omega
  have hdrop : claim.point.drop vp.2.length = claim.point.drop 8 := by rw [hvp]
  -- the nine `(z, y)` rounds: the host scaled by `e`, the wiring
  refine ((sumcheckGSpec (T := 0) hst hcard R
      (((FXB5_plainFamily h claim.weights Tq (vp.2 ++ l8.1)).const_mul
          (eqEvalF (claim.point.drop 8) l8.1)).addMul
        (Rd.wPl_shift γ xs (y4 ++ l8.1)) (by norm_num) (by simp only [List.length_append, hy4, hl8]; omega) (ρ2 * m1))
      (count := 4) (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3 9 [] l8.2 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
      rw [hv]
      simp only [List.nil_append, List.append_nil, hdrop, FXB5_nil, FPB_full _ _ _ _ _ hshape.1 hpt], hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
  by_cases hlv : lv.1.length = 9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hlv hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hfull : (y4 ++ (l8.1 ++ lv.1)).length = 21 := by simp only [List.length_append, hy4, hl8, hlv]
  refine ((tailSpecRW hst hcard R Tq (fun q ↦ Rd.W q γ xs (y4 ++ (l8.1 ++ lv.1))) h
      (fun x ↦ eqEvalF (claim.point.drop 8) l8.1 * WtF5 claim.weights x lv.1) (vp.2 ++ l8.1) hpt lv (ρ2 * m1)
      hβ).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
      rw [hv, ← Rd.wPl_full γ xs _ hfull q]
      simp only [List.nil_append, FXB5_full _ _ _ _ _ hlv, phiB5, Finset.mul_sum, List.append_assoc, mul_assoc], hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret (t.1, l8.1 ++ lv.1, t.2, ρ2)).mono
    (fun _ hd ↦ ⟨hd.2.1, by rw [List.length_append, hl8, hlv], hd.2.2⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **All three layers with the riders** (`h + 3 = 16`): from doom of "the first claim is true and the rider's zero
test holds on 21 bits" to doom of "the last claim is true and the carry is `(ρ_2·ρ_w)` times the wiring's claim
after `y4 ‖ y9`". -/
noncomputable def layersSpecMultiR (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Rd : Rider β) (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (hh16 : h + 3 = 16) (rx ry : List E2)
    (hry : ry.length = 3) (hβ : errG gC4 4 + T ≤ εS) (claim : KClaim E2) (hs : ClaimShapeB h claim)
    (hw : claim.weights = firstWeightsXYF rx ry) :
    Spec (layers6MultiR h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim ∧ ZeroOnF (Rd.δ q) [] 21 ∧ R q))
      (fun res hh ↦ ClaimShapeB h res.1 ∧ res.2.1.1.length = 21 ∧ res.2.1.2.2.length = 21 ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h res.1 ∧
          res.2.2.1 = Rd.W q res.2.1.2.1 res.2.1.1 res.2.1.2.2 ∧ R q) hh) εS 0 T :=
  ((layerSpecMulti0R (T := 0) hst hcard R Rd (fun q ↦ statesOfB (Iq q) 1) h hh16 rx ry hry claim hs hw
    errG_c4).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hz, hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hz, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1 : ClaimShapeB h c1 then
    ((layer1RSpec (T := 0) hst hcard R Rd (fun q ↦ statesOfB (Iq q) 2) h hh16 c1 hc1 errG_c4).mono
      (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hz, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc, hz, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r1 ↦
    if hr1 : ClaimShapeB h r1.1 ∧ r1.2.1.1.length = 21 ∧ r1.2.1.2.2.length = 4 then
      ((layer2RSpec (T := T) hst hcard R Rd (fun q ↦ statesOfB (Iq q) 3) h hh16 r1.1 hr1.1 r1.2.2.1 r1.2.2.2
          r1.2.1.2.1 r1.2.1.1 r1.2.1.2.2 hr1.2.2 (by rw [Nat.cast_one, one_mul]; exact hβ)).mono
        (fun _ h' ↦ Doomed.mono h'.2.2.2 fun q ⟨hc, hK, hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h r1.1).2 hc, hK, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r2 ↦
      (Spec.ret (r2.1, (r1.2.1.1, r1.2.1.2.1, r1.2.1.2.2 ++ r2.2.1), r2.2.2.1, r2.2.2.2 * r1.2.2.2)).mono
        (fun _ hd ↦ ⟨hd.1, hr1.2.1, by simp [hr1.2.2, hd.2.1], hd.2.2⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hr1 ⟨h'.1, h'.2.1, h'.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.KBB
