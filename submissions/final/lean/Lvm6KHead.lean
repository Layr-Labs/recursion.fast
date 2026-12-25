import Lvm6KGroup
import Lvm6KStmt
import Lvm6KProg
import LvmE2VKec

section
-- Lvm6KLayer
-- New for lvm6 (Strike 2B-RMFE): the v6 `16:1` packed RMFE Keccak layer (`Shape.tape`, `D = 24, S = 1`)
-- in the doom calculus: `layerSpec6`, `layersSpec6` (from certified `wt-final-bridge/Lvm6KLayer.lean`).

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
def layer6Sh (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- K1b: `layer6Sh` whose position rounds 9–11 are vacuous (the tree's layer 0). -/
def layer6ShK (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckVacE2 gC3 vp.1 4 8 3 >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

theorem layer6K_eq (κ step : ℕ) (claim : KClaim E2) : layer6K κ step claim = layer6ShK Shape.tape κ step claim := rfl

/-- The layers at `sh`. -/
def layers6Sh (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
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
noncomputable def layerSpec6 {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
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
noncomputable def layerSpec6K {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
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
noncomputable def layersSpec6 {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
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

end

-- New for lvm6 (Strike 2B-RMFE): zero-midstate `16:1` packed RMFE tree head (`kHead6`, `Shape.tape`,
-- `D = 24, S = 1`) in the doom calculus: lane group `G(3) D(4)` (`5` coordinates), packed first claim,
-- 24 `Shape.tape` RMFE layers.

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS stAt sbit laneWord roundsFrom)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Groups within `εS` (also used by `Lvm6KMultiHead`) -/

theorem errG_zero_one : errG 0 1 = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by simp [errG]

/-- A group of `c` draws with escape `errG 0 1` each, after a `g`-bit grind, fits `εS`. -/
theorem grp_le {c g : ℕ} (h : grpEps 1 c g ≤ epsS) :
    (2 : ℝ≥0∞)⁻¹ ^ g * ((c : ℕ) * errG 0 1) + 0 ≤ εS := by
  have := errG_le_εS h
  rw [errG_zero_one]
  rwa [Nat.cast_one, one_mul, errG] at this

theorem εS_lt_one : εS < 1 := by
  rw [εS, epsS_eq]; exact ENNReal.ofReal_lt_one.2 (by unfold epsS; norm_num)

theorem grp_lt {c g : ℕ} (h : grpEps 1 c g ≤ epsS) : (2 : ℝ≥0∞)⁻¹ ^ g * ((c : ℕ) * errG 0 1) < 1 :=
  lt_of_le_of_lt ((le_of_eq (add_zero _).symm).trans (grp_le h)) εS_lt_one

/-- Appending a `0` coordinate restricts a cube sum to its lower half. -/
theorem sum_eqAtF_append_zero {n : ℕ} {p : List E2} (hp : p.length = n) (f : ℕ → E2) :
    ∑ x ∈ range (2 ^ (n + 1)), eqAtF (p ++ [0]) x * f x = ∑ x ∈ range (2 ^ n), eqAtF p x * f x := by
  have hs := col_splitF (h := n) (a := p) (s := [(0 : E2)]) hp f
  simp only [List.length_singleton, pow_one] at hs
  rw [hs, Finset.sum_range_succ, Finset.sum_range_one]
  simp [eqAtF]

/-! ## `Shape.tape` indexing and the first claim -/

theorem stAt_statesOfS_tape (P : ℕ) (I : ℕ → KeccakState) (d z i j : ℕ) :
    stAt (statesOfS Shape.tape P (fun _ x ↦ I x) d) P z i j =
      sbit (roundsFrom 0 (24 - d) (I (i + 16 * z))) j := by
  have h := Nat.mod_add_div z (2 ^ P)
  have e : i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P) = i + 16 * z := by
    calc i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)
        = i + 16 * (z % 2 ^ P + 2 ^ P * (z / 2 ^ P)) := by rw [pow_add]; ring
      _ = i + 16 * z := by rw [h]
  show sbit (roundsFrom (24 * 0) (24 - d)
    (I (i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)))) j = _
  rw [e, Nat.mul_zero]

theorem firstClaimT_shape {P : ℕ} {inst lanesPt output : List E2} (hi : inst.length = P + 5) :
    ClaimShapeF P (firstClaimT inst lanesPt output) := by
  simp only [ClaimShapeF, firstClaimT, eqKernelF_length, List.length_take, List.length_drop, hi]
  refine ⟨by norm_num, by omega, ?_⟩
  rw [firstWeightsF, List.length_map, List.length_range]; rfl

theorem firstClaimT_sum {F : Type} [Field F] [Algebra K F]
    (P : ℕ) (I : ℕ → KeccakState) {inst lanesPt : List F}
    (hi : inst.length = P + 5) (hl : lanesPt.length = 5) (output : List F) :
    claimSumF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P
        (firstClaimT inst lanesPt output).point
        (firstClaimT inst lanesPt output).mu
        (firstClaimT inst lanesPt output).weights =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK (P + 5) inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) := by
  have ht : (inst.take 4).length = 4 := by simp [hi]
  have hd : (inst.drop 4).length = P + 1 := by simp [hi]
  simp only [firstClaimT, claimSumF]
  have hinner : ∀ z ∈ range (2 ^ (P + 1)), ∀ i ∈ range 16,
      (eqKernelF (inst.take 4)).getD i 0 *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
      eqAtF (inst.take 4) i *
        ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I (i + 16 * z))) l) := by
    intro z _ i hi'
    have hi16 : i < 16 := Finset.mem_range.1 hi'
    rw [eqKernelF_getD, ht, ite_eq_left (by omega)]
    refine congrArg (eqAtF (inst.take 4) i * ·) ?_
    have hbit : ∀ j ∈ range 1600,
        (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
        (firstWeightsF lanesPt).getD j 0 *
          bitF (sbit (roundsFrom 0 24 (I (i + 16 * z))) j) := fun j _ ↦ by
      rw [stAt_statesOfS_tape, Nat.sub_zero]
    rw [Finset.sum_congr rfl hbit]
    exact sum_firstWeightsK hl (roundsFrom 0 24 (I (i + 16 * z)))
  have h1 : ∑ z ∈ range (2 ^ (P + 1)), eqAtF (inst.drop 4) z *
      ∑ i ∈ range 16, (eqKernelF (inst.take 4)).getD i 0 *
        ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P z i j) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF (inst.drop 4) z *
        ∑ i ∈ range 16, eqAtF (inst.take 4) i *
          ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I (i + 16 * z))) l) :=
    Finset.sum_congr rfl fun z hz ↦ congrArg _ (Finset.sum_congr rfl fun i hi' ↦ hinner z hz i hi')
  rw [h1]
  have hcol := col_splitF (h := 4) (a := inst.take 4) (s := inst.drop 4) ht
    (fun x ↦ ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord (roundsFrom 0 24 (I x)) l))
  rw [List.take_append_drop, hd, show 4 + (P + 1) = P + 5 by omega,
    show (2 : ℕ) ^ 4 = 16 by rfl] at hcol
  rw [← hcol]
  simp only [stepMleK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## Single-segment start mismatch table (`25` lanes in a `2^5` cube) -/

/-- All 25 output lanes of `roundsFrom 0 24 (I ·)` match `output` at `inst`. -/
def outClaimsTrue1 {F : Type} [Field F] [Algebra K F] (κ : ℕ) (I : ℕ → KeccakState)
    (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) = output.getD l 0

/-- The 25 lane mismatches, padded to `32` (`2^5`). -/
def startDelta1 {F : Type} [Field F] [Algebra K F] (κ : ℕ) (I : ℕ → KeccakState)
    (inst output : List F) (l : ℕ) : F :=
  if l < 25 then stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) + output.getD l 0 else 0

theorem claims_of_zeroOn1 {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (κ : ℕ) (I : ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDelta1 κ I inst output) [] 5) :
    outClaimsTrue1 κ I inst output := by
  rw [zeroOnF_nil] at hz
  intro l hl
  have h := hz l (by omega)
  rw [startDelta1, if_pos hl] at h
  exact addF_eq_zero_iff.1 h

theorem zeroOn_of_firstT {F : Type} [Field F] [Algebra K F] [CharP F 2]
    (P : ℕ) (I : ℕ → KeccakState) {inst lanesPt output : List F}
    (hi : inst.length = P + 5) (hl : lanesPt.length = 5) (ho : output.length = 25)
    (htrue : ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P (firstClaimT inst lanesPt output)) :
    ZeroOnF (startDelta1 (P + 5) I inst output) lanesPt 5 := by
  rw [zeroOnF_full _ hl]
  rw [ClaimTrueF, firstClaimT_sum P I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  change dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hdot] at htrue
  rw [show 2 ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have hzero : ∑ x ∈ range 7, eqAtF lanesPt (25 + x) * startDelta1 (P + 5) I inst output (25 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [startDelta1, if_neg (by omega), mul_zero]
  rw [hzero, add_zero]
  have hsum : ∑ l ∈ range 25, eqAtF lanesPt l * startDelta1 (P + 5) I inst output l =
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK (P + 5) inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    rw [startDelta1, if_pos (Finset.mem_range.1 hl'), mul_add]
  rw [hsum, ← htrue, CharTwo.add_self_eq_zero]

/-! ## Four digest lanes with a five-coordinate zero test

Keep the five-draw statement. Extend the mismatch on lanes 0 through 3
by zero to all 32 indices. Its evaluation at the full random point is
the evaluation at the digest point multiplied by a common scalar.
No division by that scalar is required. -/

def digestDelta (κ : ℕ) (I : ℕ → KeccakState) (inst output : List E2) (l : ℕ) : E2 :=
  if l < 4 then startDelta1 κ I inst output l else 0

def digestClaims (κ : ℕ) (I : ℕ → KeccakState) (inst output : List E2) : Prop :=
  ∀ l < 4, stepMleK κ inst (fun x ↦ laneWord (roundsFrom 0 24 (I x)) l) = output.getD l 0

theorem digestClaims_of_zero (κ : ℕ) (I : ℕ → KeccakState) (inst output : List E2)
    (hz : ZeroOnF (digestDelta κ I inst output) [] 5) :
    digestClaims κ I inst output := by
  rw [zeroOnF_nil] at hz
  intro l hl
  have h := hz l (by omega)
  rw [digestDelta, if_pos hl, startDelta1, if_pos (by omega)] at h
  exact addF_eq_zero_iff.1 h

theorem digest_zero_on (P : ℕ) (I : ℕ → KeccakState) {inst lanes output : List E2}
    (hi : inst.length = P + 5) (hl : lanes.length = 5) (ho : output.length = 25)
    (htrue : ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I x) 0) P
      (firstClaimT inst (digestPt lanes) output)) :
    ZeroOnF (digestDelta (P + 5) I inst output) lanes 5 := by
  have hp : (lanes.take 2).length = 2 := by simp [hl]
  have hd : (digestPt lanes).length = 5 := by simp [digestPt, hl]
  have h := zeroOn_of_firstT P I hi hd ho htrue
  rw [zeroOnF_full _ hd] at h
  rw [zeroOnF_full _ hl]
  have hz (q : ℕ) (hq : q < 8) :
      eqAtF ([0, 0, 0] : List E2) q = if q = 0 then 1 else 0 := by
    interval_cases q <;> simp [eqAtF_succ]
  apply Eq.trans (b := eqAtF (lanes.drop 2) 0 *
    (∑ l ∈ range (2^5), eqAtF (digestPt lanes) l * startDelta1 (P+5) I inst output l))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hlt := Finset.mem_range.mp hl'
    rw [digestPt, eqAtF_append, hp, show (2 : ℕ)^2 = 4 by rfl, hz _ (by omega)]
    by_cases h4 : l < 4
    · have he : eqAtF lanes l = eqAtF (lanes.take 2) l * eqAtF (lanes.drop 2) 0 := by
        conv => lhs; rw [← List.take_append_drop 2 lanes, eqAtF_append]
        rw [hp, Nat.div_eq_of_lt (show l < 2^2 by omega)]
      rw [digestDelta, if_pos h4, if_pos (by omega), he, mul_one]
      ring
    · rw [digestDelta, if_neg h4, if_neg (by omega), mul_zero, mul_zero, zero_mul, mul_zero]
  · rw [h, mul_zero]

/-! ## The zero-midstate `16:1` RMFE head in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- What the zero-midstate tree head leaves: `lanes.length = 5`, `ClaimShapeF P`, and doom of
"the claim after 24 layers holds of the inputs `I`". -/
abbrev HeadPost (P : ℕ) (I : β → ℕ → KeccakState) (R : β → Prop)
    (out : TreeHeadOut) (hist : List Ev) : Prop :=
  out.lanes.length = 5 ∧ ClaimShapeF P out.claim ∧
    Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ I q x) 24) P out.claim ∧ R q) hist

/-- K1b helper (was K1z's): `eq` at three zero coordinates is the indicator of index `0`. -/
theorem eqAtF_zeros3T {v : ℕ} (hv : v < 8) : eqAtF ([0, 0, 0] : List E2) v = if v = 0 then 1 else 0 := by
  interval_cases v <;> simp [eqAtF_succ]

/-- **K1z's first claim's weights vanish from `256` on** (lanes `≥ 4`; any `a` of at most two coordinates):
layer 0's position rounds 9–11 are vacuous. -/
theorem firstWeightsF_lanePt2 {a : List E2} (ha : a.length ≤ 2) (j : ℕ) (hj : 256 ≤ j) :
    (firstWeightsF (a ++ [0, 0, 0])).getD j 0 = 0 := by
  rw [firstWeightsF, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < Lvm.keccakBits
  · have h' : j < 1600 := h
    rw [List.getElem?_range h, Option.map_some, Option.getD_some, eqKernelF_getD]
    split_ifs with hlt
    · have hlen : (a ++ [0, 0, 0]).length = a.length + 3 := by simp
      rw [hlen] at hlt
      have key : ∀ k, k ≤ 2 → j / 64 < 2 ^ (k + 3) →
          eqAtF ([0, 0, 0] : List E2) (j / 64 / 2 ^ k) = 0 := by
        intro k hk hk'
        have hv : j / 64 / 2 ^ k < 8 ∧ j / 64 / 2 ^ k ≠ 0 := by
          interval_cases k <;> norm_num at hk' ⊢ <;> omega
        rw [eqAtF_zeros3T hv.1, if_neg hv.2]
      rw [eqAtF_append, key a.length ha hlt, mul_zero, zero_mul]
    · rw [zero_mul]
  · rw [List.getElem?_eq_none (by simpa using not_lt.1 h)]
    rfl

theorem firstClaimT_weightsK {F : Type} [Field F] [Algebra K F] (inst lanesPt output : List F) :
    (firstClaimT inst lanesPt output).weights = firstWeightsF lanesPt := by
  simp only [firstClaimT]

def kHead6Flat (P : ℕ) (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layer6ShK Shape.tape (Shape.tape.logSteps P) 0 (firstClaimT inst (digestPt lanes) output) >>= fun c0 ↦
  layers6Sh Shape.tape (Shape.tape.logSteps P) (List.range' 1 (22 + 1)) c0 >>=
    fun claim ↦
  pure ⟨lanes, claim⟩

theorem kHead6_flat (P : ℕ) (inst output : List E2) :
    kHead6 (P + 5) inst output = kHead6Flat P inst output := by
  simp only [kHead6, kHead6Flat, layer6K_eq, layers6_eq, Shape.tape_logSteps]

open Classical in
/-- **Zero-midstate `16:1` RMFE head (`kHead6 (P + 5)`, `Shape.tape`)**: from doom of
`digestClaims ∧ R` to `HeadPost`. -/
noncomputable def headSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (P : ℕ)
    {inst output : List E2} (hi : inst.length = P + 5) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : errG gC2 2 + T ≤ εS) :
    Spec (kHead6 (P + 5) inst output)
      (Doomed C (fun q ↦ digestClaims (P + 5) (I q) inst output ∧ R q))
      (HeadPost (C := C) P I R) εS 0 T :=
  Spec.congr (kHead6_flat P inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ digestDelta (P + 5) (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveF δ R 5) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 5 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ ⟨digestClaims_of_zero (P + 5) (I q) inst output hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
    have ha : (lanes.take 2).length = 2 := by simp [hl]
    -- K1b: layer 0 with its position rounds 9–11 vacuous (the first claim's weights vanish from 256 on).
    ((layerSpec6K (T := 0) Shape.tape_ok hst hcard R (fun q ↦ statesOfS Shape.tape P (fun _ x ↦ I q x) 1) 0 P
        (firstClaimT inst (digestPt lanes) output) (firstClaimT_shape hi)
        (fun j hj ↦ by rw [firstClaimT_weightsK]; exact firstWeightsF_lanePt2 ha.le j hj) errG_c2).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hct, hR⟩ ↦
        ⟨hl.le, digest_zero_on P (I q) hi hl ho
          ((claimTrue_roundSF Shape.tape_ok P (fun _ x ↦ I q x) (show 0 < 24 by norm_num) _).2 hct), hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if hc0 : ClaimShapeF P c0 then
      ((layersSpec6 (T := T) Shape.tape_ok hst hcard R (fun q _ x ↦ I q x) P hT 22 1 rfl c0 hc0).mono
        (fun _ h' ↦ h'.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
      (Spec.ret (Post := HeadPost (C := C) P I R) (⟨lanes, claim⟩ : TreeHeadOut)).mono
        (fun _ hd ↦ ⟨hl, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc0 h'.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.K
