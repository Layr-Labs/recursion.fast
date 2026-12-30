-- New for lvm6 (Strike 2B-RMFE): the v6 `16:1` packed RMFE Keccak layer (`Shape.tape`, `D = 24, S = 1`)
-- in the doom calculus: `layerSpec6`, `layersSpec6` (from certified `wt-final-bridge/Lvm6KLayer.lean`).
import Lvm6KProg

/-!
# The v6 `16:1` packed RMFE layers (`Shape.tape`)

`layer6Sh sh` is `layer6` at a GKR shape (`layer6 = layer6Sh Shape.tape`, `layers6_eq`). `layerSpec6`,
`layersSpec6`: K0's statements for the program without `e2Sep` (groups `(46, 6)`, `(3, 2)` per round,
`(2, 2)` for `β`; lead `0`).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

/-- `layer6` at the GKR shape `sh`. -/
def layer6Sh (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- K1b: `layer6Sh` whose position rounds 9–11 are vacuous (the tree's layer 0). -/
def layer6ShK (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckVacE2 gC3 vp.1 4 8 3 >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

theorem layer6K_eq (κ step : ℕ) (claim : KClaim E2) : layer6K κ step claim = layer6ShK Shape.tape κ step claim := rfl

/-- The layers at `sh`. -/
def layers6Sh (sh : Shape) (logSteps : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6Sh sh logSteps step claim >>= fun c ↦ layers6Sh sh logSteps steps c

theorem layers6_eq (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KClaim E2),
    layers6 logSteps steps claim = layers6Sh Shape.tape logSteps steps claim
  | [], _ => rfl
  | step :: steps, claim => by
    rw [layers6, layers6Sh]
    exact congrArg _ (funext fun c ↦ layers6_eq logSteps steps c)

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- **One normalized `16:1` packed RMFE layer of the GKR at `E2`**: from doom of "the claim holds
of the states after the round" to doom of "the next claim holds of the states before it". Lead `0`;
groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpec6 {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layer6Sh sh (sh.logSteps P) step claim)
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
      ((sumcheckGSpec (T := 0) hst hcard R
        (FXF_plainFamily P s claim.weights Tq res.2 1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpecE2N hst hcard R Tq P claim hshape s res.2 hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FXF_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## K1b: layer 0's vacuous position rounds -/

section VacuousRounds

variable {F : Type} [Field F] [CharP F 2]

/-- The equality weight at a point with coordinate `1` at position `|pre|` vanishes on every index whose bit
there is `0`. -/
theorem eqAtF_one_of_lt (pre post : List F) {j : ℕ} (hj : j < 2 ^ pre.length) :
    eqAtF (pre ++ 1 :: post) j = 0 := by
  rw [eqAtF_append, Nat.div_eq_of_lt hj, eqAtF_succ, if_neg (by norm_num), CharTwo.add_self_eq_zero,
    zero_mul, mul_zero]

/-- **The position weights vanish on the half at `1`** of a bit `b` when the weights vanish from `N ≤ 2^b` on. -/
theorem WtF_one_eq_zero (w : List F) {N : ℕ} (hw : ∀ j, N ≤ j → w.getD j 0 = 0)
    (pre post : List F) (hN : N ≤ 2 ^ pre.length) : WtF w (pre ++ 1 :: post) = 0 := by
  unfold WtF
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j < 2 ^ pre.length
  · rw [eqAtF_one_of_lt pre post hj, zero_mul]
  · rw [hw j (hN.trans (not_lt.1 hj)), mul_zero]

/-- **K1b, the vacuous position round**: with the weights zero from `256` on, the position rounds' family at a
bit `≥ 8` set to `1` is zero. -/
theorem FXF_one_eq_zero (T : States) (P : ℕ) (s : F) (w : List F) (hw : ∀ j, 256 ≤ j → w.getD j 0 = 0)
    (c : List F) (scale : F) (acc : List F) (h8 : 8 ≤ acc.length) :
    FXF T P s w c scale (acc ++ [1]) = 0 := by
  have h0 : ∀ u, phiF T P s w c ((acc ++ [1]) ++ bitsF u (11 - (acc ++ [1]).length)) = 0 := fun u ↦ by
    rw [phiF, List.append_assoc, List.singleton_append, WtF_one_eq_zero w hw acc _
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h8)), zero_mul]
  unfold FXF
  rw [Finset.sum_eq_zero fun u _ ↦ h0 u, mul_zero]

/-- K1b: a vacuous position round keeps the claim; its coordinate is `0`. -/
theorem FXF_vacuous (T : States) (P : ℕ) (s : F) (w : List F) (hw : ∀ j, 256 ≤ j → w.getD j 0 = 0)
    (c : List F) (scale : F) (acc : List F) (h8 : 8 ≤ acc.length) (h11 : acc.length < 11) :
    FXF T P s w c scale acc = FXF T P s w c scale (acc ++ [0]) :=
  (FXF_plainFamily P s w (fun _ : Unit ↦ T) c scale).vacuous () h11
    (FXF_one_eq_zero T P s w hw c scale acc h8)

/-- K1b: layer 0's three vacuous rounds: after the first eight challenges the claim is the family at
`acc ++ [0, 0, 0]`. -/
theorem FXF_vacuous3 (T : States) (P : ℕ) (s : F) (w : List F) (hw : ∀ j, 256 ≤ j → w.getD j 0 = 0)
    (c : List F) (scale : F) (acc : List F) (h8 : acc.length = 8) :
    FXF T P s w c scale acc = FXF T P s w c scale (acc ++ [0, 0, 0]) :=
  (FXF_plainFamily P s w (fun _ : Unit ↦ T) c scale).vacuous_replicate () 3 acc (by omega)
    (fun b hb hb11 ↦ FXF_one_eq_zero T P s w hw c scale b (by omega))

/-- K1b: the vacuity hypothesis of `sumcheckVacSpec` for layer 0's position rounds. -/
theorem FXF_vac_family {β : Type} (Tq : β → States) (P : ℕ) (s : F) (w : List F)
    (hw : ∀ j, 256 ≤ j → w.getD j 0 = 0) (c : List F) (scale : F) :
    ∀ q (b : List F), ([] : List F).length + 8 ≤ b.length → b.length < 11 →
      FXF (Tq q) P s w c scale (b ++ [1]) = 0 :=
  fun q b hb _ ↦ FXF_one_eq_zero (Tq q) P s w hw c scale b (by simpa using hb)

end VacuousRounds

open Classical in
/-- K1b: `layerSpec6` for `layer6ShK` (needs the claim's weights zero from position 256 on). **One normalized `16:1` packed RMFE layer of the GKR at `E2`**: from doom of "the claim holds
of the states after the round" to doom of "the next claim holds of the states before it". Lead `0`;
groups `(46, 6)`, `(3, 2)` per round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpec6K {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hlow : ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0)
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

open Classical in
/-- **The normalized layers at a shape at `E2`, from depth `d`**: lead `0`;
each layer's groups `(46, 6)`, `(3, 2)`, `(2, 2)` at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpec6 {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = sh.depth → (claim : KClaim E2) → ClaimShapeF P claim →
      Spec (layers6Sh sh (sh.logSteps P) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShapeF P c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpec6 (T := T) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = sh.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpec6 (T := 0) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF P c then
      (layersSpec6 hsh hst hcard R Iq P hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K
