-- New for the H(0) position stage: the program of an H(0) tree layer (`layerHSh`: today's head and fourteen
-- equality rounds, six cubic `z` rounds, three quadratic slot rounds, the pivot), its specification `layerSpecH` in
-- the shape of `layerSpec6`, the chain of ordinary layers of either kind, and the layer's ledger groups.
import Lvm6KHFam
import Lvm6KLayer
import Lvm6Params17

/-!
# The H(0) layer

* **`pivotH claim s point rz ρ v`**: reads `m₀ m₁` (two `E2` values), draws `β` (`G 2`), returns `pivotClaim`
  (value `v + β(m₀ + β(m₁ + c₁))`, `instance_weights(s)`, the pack point, the dense next weights).
* **`layerHSh`**: `layer6Sh` with the eleven cubic position rounds and the tail replaced by six cubic `z` rounds
  (`sumcheckE2 gC3 _ 4`, three values each), three quadratic slot rounds (`sumcheckE2 gC3 _ 3`, two values each) and
  the pivot. Per layer after the equality rounds: 6·3 + 3·2 + 2 = 26 read values (today 11·3 + 3 = 36), 10 nonces
  and 10 oracle queries (today 12).
* **`pivotSpecH`**, **`layerSpecH`**: the statements of `tailSpecE2N`, `layerSpec6` for the new layer: from doom
  of "the claim holds of the states after the round" to doom of "the next claim holds of the states before it".
  Lead `0`; groups `(46, 6)`, `(3, 2)` for the 14 equality and 6 `z` rounds, `(2, 2)` for each slot round, `(2, 2)`
  for `β` with the follower's `T`.
* **`layerKSh kd`**, **`layersKSh kd`**, **`layerSpecK`**, **`layersSpecK`**: a layer of either kind (`kd step`:
  H(0) when `true`), the chain from depth `d` (`layersSpec6`'s statement); `layersKSh_all6`: all `false` is today's.
* **`groupsH`**, **`groupsH_admitted`**: the layer's groups, each admitted by `Lvm6.Params17.admits`.
-/

set_option autoImplicit false

namespace Lvm6.KH

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open scoped ENNReal

/-! ## The programs -/

/-- **The pivot**: `m₀ m₁`, `β`, the next claim. -/
def pivotH (claim : KClaim E2) (s : E2) (point rz ρ : List E2) (v : E2) : VerifierProgram (KClaim E2) :=
  e2Reads 2 >>= fun m ↦ e2Sample gC2 >>= fun beta ↦
  pure (pivotClaim claim.weights s point rz ρ v (m.getD 0 0) (m.getD 1 0) beta)

/-- **An H(0) layer** at the GKR shape `sh`. -/
def layerHSh (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 6 none) >>= fun lz ↦
  sumcheckE2 gC3 lz.2 3 (List.replicate 3 none) >>= fun ls ↦
  pivotH claim s vp.2 lz.1 ls.1 ls.2

/-- A layer of either kind: H(0) where `kd step`, today's `layer6Sh` elsewhere. -/
def layerKSh (kd : ℕ → Bool) (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) :
    VerifierProgram (KClaim E2) :=
  if kd step then layerHSh sh logSteps step claim else layer6Sh sh logSteps step claim

/-- The layers at `sh`, each of the kind `kd` gives it. -/
def layersKSh (kd : ℕ → Bool) (sh : Shape) (logSteps : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layerKSh kd sh logSteps step claim >>= fun c ↦ layersKSh kd sh logSteps steps c

/-- With every layer of today's kind the chain is today's. -/
theorem layersKSh_all6 (sh : Shape) (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KClaim E2),
    layersKSh (fun _ ↦ false) sh logSteps steps claim = layers6Sh sh logSteps steps claim
  | [], _ => rfl
  | step :: steps, claim => by
    have h0 : layerKSh (fun _ ↦ false) sh logSteps step claim = layer6Sh sh logSteps step claim :=
      if_neg (by simp)
    rw [layersKSh, layers6Sh, h0]
    exact congrArg _ (funext fun c ↦ layersKSh_all6 sh logSteps steps c)

/-! ## The pivot's escape -/

/-- **The pivot's escape** at `E2`: when the claim after the slot rounds is false, the folded claim is true at an
accepted `β` with probability at most `errG g 2`, whatever `m₀`, `m₁` the prover sent. -/
theorem pivot_escape {g : ℕ} (hg : g ≤ 64) {v m0 m1 a0 a1 b0 b1 c1 : E2} (h : ¬ v = a0 * b0 + a1 * b1) :
    avgE (fun c ↦ indE (powOK g c ∧ v + e2OfE c * (m0 + e2OfE c * (m1 + c1)) =
      (m0 * b0 + m1 * b1) + e2OfE c * (a0 + e2OfE c * (a1 + c1)))) ≤ errG g 2 :=
  quad_escapeG hg fun ⟨h0, h1, h2⟩ ↦ h (by
    have e1 : m1 = a1 := add_right_cancel h2
    rw [h0, h1, e1])

/-! ## The specifications -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- **The pivot of an H(0) layer**: from doom of "the claim `v` after the slot rounds holds of the states" to
`tailSpecE2N`'s post. The group is `β`'s, `(2, 2)` with the follower's `T`. -/
noncomputable def pivotSpecH (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (P : ℕ) (claim : KClaim E2) (s : E2) (point : List E2) (hpoint : point.length = P + 1)
    (rz : List E2) (hrz : rz.length = 6) (ρ : List E2) (hρ : ρ.length = 3) (v : E2)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (pivotH claim s point rz ρ v)
      (Doomed C (fun q ↦ v = FHF (Tq q) P s claim.weights point (rz ++ ρ) ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun m ↦
  ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
      (fun b q ↦ pivotValue ρ v (m.getD 0 0) (m.getD 1 0) b =
        (m.getD 0 0 * slotMle (ρ ++ [0]) (tabB (Tq q) P s claim.weights point rz) +
          m.getD 1 0 * slotMle (ρ ++ [1]) (tabB (Tq q) P s claim.weights point rz)) +
        b * (slotMle (ρ ++ [0]) (tabA (Tq q) P s point rz) +
          b * (slotMle (ρ ++ [1]) (tabA (Tq q) P s point rz) + eqAtF (ρ ++ [1]) 15)) ∧ R q)
      (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans (pivot_escape (by norm_num) ?_)
          intro hv
          exact hq ⟨hv.trans (FHF_pivot (Tq q) P s claim.weights point hrz hρ).symm, hR⟩
        · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
    (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun b ↦
  (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h)
    (pivotClaim claim.weights s point rz ρ v (m.getD 0 0) (m.getD 1 0) b)).mono
    (fun _ hd ↦ ⟨⟨instWeightsF_length s, hpoint, linearTransposeF_length _⟩,
      Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
        ⟨htrue.trans (pivot_sum (Tq q) P s claim.weights point rz ρ hρ _ _ b), hR⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One H(0) layer of the GKR at `E2`**: from doom of "the claim holds of the states after the round" to doom
of "the next claim holds of the states before it". Lead `0`; groups `(46, 6)`, `(3, 2)` per equality and `z`
round, `(2, 2)` per slot round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpecH {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerHSh sh (sh.logSteps P) step claim)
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
        (FHF_plain P s claim.weights Tq res.2) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 6 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FHF_nil, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lz ↦
      if hlz : lz.1.length = 6 then
        ((sumcheckGSpec (T := 0) hst hcard R
          (FHF_slot_plain P s claim.weights Tq res.2 hlz) (count := 3) (by norm_num)
          (by norm_num) (g := gC3) (by norm_num) errG_c2 3 [] lz.2 (by simp)).mono
          (fun _ (hd : lz.1.length = 6 ∧ Doomed C _ _) ↦ Doomed.mono hd.2
            fun q ⟨hv, hR⟩ ↦ ⟨hv.trans (by rw [List.append_nil, List.nil_append]), hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ls ↦
        if hls : ls.1.length = 3 then
          (pivotSpecH hst hcard R Tq P claim s res.2 hres lz.1 hlz ls.1 hls ls.2 hβ).mono
            (fun _ (hd : ls.1.length = 3 ∧ Doomed C _ _) ↦ Doomed.mono hd.2
              fun q ⟨hv, hR⟩ ↦ ⟨hv.trans (by rw [List.nil_append]), hR⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ h ↦ hls h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hlz h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One layer of either kind** (`layerSpecH` where `kd step`, `layerSpec6` elsewhere): the same statement. -/
noncomputable def layerSpecK (kd : ℕ → Bool) {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerKSh kd sh (sh.logSteps P) step claim)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  if hk : kd step = true then
    Spec.congr (p := layerHSh sh (sh.logSteps P) step claim) (by rw [layerKSh, if_pos hk])
      (layerSpecH hsh hst hcard R Tq step P claim hshape hβ)
  else
    Spec.congr (p := layer6Sh sh (sh.logSteps P) step claim) (by rw [layerKSh, if_neg hk])
      (layerSpec6 hsh hst hcard R Tq step P claim hshape hβ)

open Classical in
/-- **The layers of either kind at a shape at `E2`, from depth `d`** (`layersSpec6`'s statement): lead `0`;
each layer's groups at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpecK (kd : ℕ → Bool) {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = sh.depth → (claim : KClaim E2) → ClaimShapeF P claim →
      Spec (layersKSh kd sh (sh.logSteps P) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShapeF P c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpecK (T := T) kd hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = sh.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpecK (T := 0) kd hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF P c then
      (layersSpecK kd hsh hst hcard R Iq P hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## The ledger -/

/-- **The groups of an H(0) layer** (`layerSpecH`): `s` `(46, 6)`; 14 equality and 6 `z` rounds `(3, 2)`; 3 slot
rounds `(2, 2)`; `β` `(2, 2)`. -/
def groupsH : List (ℕ × ℕ) := (46, 6) :: List.replicate 20 (3, 2) ++ List.replicate 4 (2, 2)

/-- The groups of today's layer (`layerSpec6`): `(46, 6)`, 25 × `(3, 2)`, `(2, 2)`. -/
def groups6 : List (ℕ × ℕ) := (46, 6) :: List.replicate 25 (3, 2) ++ [(2, 2)]

/-- **Every group of an H(0) layer is admitted** (`32c ≤ 25·2^g`), as every group of today's layer. -/
theorem groupsH_admitted : (groupsH.all fun g ↦ Lvm6.Params17.admits g.1 g.2) = true ∧
    (groups6.all fun g ↦ Lvm6.Params17.admits g.1 g.2) = true := by decide

/-- The per-group bounds the layer's specification uses are the ones of today's layer, at `εS`. -/
theorem groupsH_bounds : ((1 : ℕ) : ℝ≥0∞) * errG gC46 46 + 0 ≤ εS ∧ ((1 : ℕ) : ℝ≥0∞) * errG gC3 3 + 0 ≤ εS ∧
    ((1 : ℕ) : ℝ≥0∞) * errG gC3 2 + 0 ≤ εS ∧ ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + 0 ≤ εS :=
  ⟨errG_c46, errG_c3, errG_c2, errG_c2⟩

end Lvm6.KH
