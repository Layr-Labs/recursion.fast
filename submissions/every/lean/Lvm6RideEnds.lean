-- New for M-c3d (C7 stage 2, package 3, E-assembly item 1, the end obligations): the end programs of `drv` as doom
-- transfers in the form `EndOKD` asks, stated without the driver invariant (the invariant is threaded through `A`).
import Lvm6RideFam

/-!
# The riders' ends (E-assembly, item 1: the cases of `EndOKD`)

Each lemma is one branch of `drvEnd`, from doom of `c = W + μ·Fr r d pt ∧ A` to doom of `c + μ·endF = W ∧ (the end's
output relation) ∧ A`. The driver invariant of `EndOKD` enters as `A`; the new state is `d` with the end's fields set.

* **`spLEnd_spec`** (the sponge layers `spL0..2`): the three values `t`, the end identity
  `endF(true t) = FrSpL d pt` (`endF_spL`), `β` (quadratic escape, group `errG gC2 2`), and the next claim is true
  on the layer's states (`batch_eqB`): `layerSpecMulti`'s tail with the host's check in place of the `require`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type}

/-! ## The sponge layers -/

/-- A sponge layer's end value on `t`. -/
noncomputable def endSpL (d : RSt) (pt t : List E2) : E2 :=
  RideS.eqPre d.cl.point (pt.take d.cl.point.length) *
    (dotF ((eqKernelF (pt.drop d.cl.point.length)).take Lvm.keccakBits) d.cl.weights *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0))

/-- The claim a sponge layer's end hands on. -/
noncomputable def nextSpL (d : RSt) (pt t : List E2) (b : E2) : KClaim E2 :=
  ⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), [], pt.take d.cl.point.length,
    linearTransposeF (batchWF (pt.drop d.cl.point.length) b)⟩

/-- **The end identity of a sponge layer**: on the true `t`, the end value is the family at the end point. -/
theorem endF_spL (W : WitR β) (k : ℕ) (d : RSt) (hd : KB.ClaimShapeG hS 2 d.cl) (pt : List E2)
    (hpt : pt.length = 25) (t : List E2) (q : β)
    (ht : t.getD 0 0 = KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 0 (pt.drop (hS + 2)) ∧
      t.getD 1 0 = KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 1 (pt.drop (hS + 2)) ∧
      t.getD 2 0 = KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 2 (pt.drop (hS + 2))) :
    endSpL d pt t = FrSpL W k d pt q := by
  have hl : (pt.drop (hS + 2)).length = 11 := by rw [List.length_drop, hpt]; rfl
  have hn : ¬ pt.length ≤ hS + 2 := by rw [hpt]; norm_num
  rw [endSpL, FrSpL, if_pos hd.1, if_neg hn, hd.1, KB.FXG_full _ _ _ _ _ _ _ hl, one_mul, KB.phiG,
    dot_weightsF d.cl.weights _ hl hd.2, ht.1, ht.2.1, ht.2.2]

/-- **The handed-on claim is true** when `β` batched the true `t`. -/
theorem nextSpL_true (T : LeanVM.Protocol.KeccakGkr.States) (d : RSt) (pt t : List E2) (b : E2) (hk : d.cl.point.length = hS + 2)
    (hpt : pt.length = 25)
    (ht : t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
      KB.TkG T hS 2 (pt.take (hS + 2)) 0 (pt.drop (hS + 2)) + b * (KB.TkG T hS 2 (pt.take (hS + 2)) 1
        (pt.drop (hS + 2)) + b * KB.TkG T hS 2 (pt.take (hS + 2)) 2 (pt.drop (hS + 2)))) :
    KB.ClaimTrueG T hS 2 (nextSpL d pt t b) := by
  unfold KB.ClaimTrueG nextSpL
  simp only [hk]
  rw [ht]
  exact KB.batch_eqG _ _ _ _ _ (by rw [List.length_drop, hpt]; rfl) b

/-- The converse: a true handed-on claim means `β` batched values agreeing with the true `t` at `β`. -/
theorem nextSpL_true_inv (T : LeanVM.Protocol.KeccakGkr.States) (d : RSt) (pt t : List E2) (b : E2)
    (hk : d.cl.point.length = hS + 2) (hpt : pt.length = 25) (h : KB.ClaimTrueG T hS 2 (nextSpL d pt t b)) :
    t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
      KB.TkG T hS 2 (pt.take (hS + 2)) 0 (pt.drop (hS + 2)) + b * (KB.TkG T hS 2 (pt.take (hS + 2)) 1
        (pt.drop (hS + 2)) + b * KB.TkG T hS 2 (pt.take (hS + 2)) 2 (pt.drop (hS + 2))) := by
  unfold KB.ClaimTrueG nextSpL at h
  simp only [hk] at h
  rw [h]
  exact (KB.batch_eqG _ _ _ _ _ (by rw [List.length_drop, hpt]; rfl) b).symm

variable {C : List Ev → Set β} [Finite β]

open Classical in
/-- **A sponge layer's end** (`spL0..2`) in `EndOKD`'s form. -/
noncomputable def spLEnd_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (W : WitR β) (k : ℕ) (d : RSt)
    (hd : KB.ClaimShapeG hS 2 d.cl) (pt : List E2) (hpt : pt.length = 25) (Wf : β → E2) (μ c : E2)
    (A : β → Prop) :
    Spec (spLayerEnd pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrSpL W k d pt q ∧ A q))
      (fun res h ↦ (∃ cl, res.2 = { d with cl := cl }) ∧ KB.ClaimShapeG hS 2 res.2.cl ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ KB.ClaimTrueG (KB.statesOfB (W.I q) (k + 1)) hS 2 res.2.cl ∧ A q) h)
      εS 0 0 := by
  have hk : d.cl.point.length = hS + 2 := hd.1
  refine Spec.congr (p := e2Reads 3 >>= fun t ↦ e2Sample gC2 >>= fun b ↦
      pure (c + μ * endSpL d pt t, { d with cl := nextSpL d pt t b }))
    (by simp only [spLayerEnd, endSpL, nextSpL, bind_assoc, pure_bind] <;> rfl) ?_
  refine (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦ ?_
  let R' : β → Prop := fun q ↦ c + μ * endSpL d pt t = Wf q ∧ A q
  refine ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard
      (fun q ↦ (t.getD 0 0 = KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 0 (pt.drop (hS + 2)) ∧ t.getD 1 0 = KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 1 (pt.drop (hS + 2)) ∧ t.getD 2 0 = KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 2 (pt.drop (hS + 2))) ∧ R' q)
      (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
        KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 0 (pt.drop (hS + 2)) + b * (KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 1 (pt.drop (hS + 2)) + b * KB.TkG (KB.statesOfB (W.I q) (k + 1)) hS 2 (pt.take (hS + 2)) 2 (pt.drop (hS + 2))) ∧ R' q) (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R' q
        · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
            (quad_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hR⟩)
        · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le))
      errG_c2).mono
    (fun _ (hp : t.length = 2 + 1 ∧ Doomed C _ _) ↦ Doomed.mono hp.2 fun q ⟨ht, hc, hA⟩ ↦ ⟨by
      rw [endF_spL W k d hd pt hpt t q ht] at hc
      rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero], hA⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
  have hpl : (pt.take d.cl.point.length).length = hS + 2 := by rw [List.length_take, hk, hpt]; norm_num
  have hdl : (pt.drop d.cl.point.length).length = 11 := by rw [List.length_drop, hk, hpt]; rfl
  exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦ (∃ cl, res.2 = { d with cl := cl }) ∧
      KB.ClaimShapeG hS 2 res.2.cl ∧
      Doomed C (fun q ↦ res.1 = Wf q ∧ KB.ClaimTrueG (KB.statesOfB (W.I q) (k + 1)) hS 2 res.2.cl ∧ A q) h)
    (c + μ * endSpL d pt t, { d with cl := nextSpL d pt t b })).mono
    (fun _ hd' ↦ ⟨⟨_, rfl⟩, ⟨hpl, linearTransposeF_length _⟩, Doomed.mono hd' fun q ⟨hc, htrue, hA⟩ ↦
      ⟨nextSpL_true_inv (KB.statesOfB (W.I q) (k + 1)) d pt t b hk hpt htrue, hc, hA⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The zerocheck -/

/-- The zerocheck's end value on `v`. -/
def endZc (d : RSt) (pt v : List E2) : E2 := RideS.eqPre d.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0)

/-- **The zerocheck's end identity**: on the true values at `pt`, the end value is the family at `pt`. -/
theorem endF_zc (Ti : Ty.TInst6) (W : WitR β) (d : RSt) (hτ : d.τ.length = Lvm.Typed.xVars) (pt : List E2)
    (hpt : pt.length = Lvm.Typed.xVars) (q : β) :
    endZc d pt (Ty.vals3 Ti.Q Ti.lay (W.z q) pt) = FrZc Ti W d pt q := by
  rw [endZc, FrZc, if_pos hτ, RideS.eqPlain, eqCubeSumF_full _ _ _ hpt hτ, Ty.zeroGE, Ty.zfinE]

open Classical in
/-- **The zerocheck's end** in `EndOKD`'s form: `A B C`, then `γ` (escape `errG gGamma 2`); afterwards the wiring's
start claim `wBatchE γ (A, B, C)` is its family's cube sum at `r_x = pt`. -/
noncomputable def zcEnd_spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (Ti : Ty.TInst6) (hTi : Ti.Ok)
    (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (W : WitR β) (d : RSt) (hτ : d.τ.length = Lvm.Typed.xVars)
    (pt : List E2) (hpt : pt.length = Lvm.Typed.xVars) (Wf : β → E2) (μ c : E2) (A : β → Prop) :
    Spec (drvEnd Ti pw acc .zc pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrZc Ti W d pt q ∧ A q))
      (fun res h ↦ (∃ v γ, res.2 = { d with rx := pt, abc := v, γ := γ }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ Ty.wBatchE res.2.γ res.2.abc = FrWire Ti W res.2 [] q ∧ A q) h)
      εS 0 0 := by
  refine Spec.congr (p := e2Reads 3 >>= fun v ↦ e2Sample Ty.gGamma >>= fun γ ↦
      pure (c + μ * endZc d pt v, { d with rx := pt, abc := v, γ := γ }))
    (by simp only [drvEnd, endZc, bind_assoc, pure_bind]) ?_
  refine (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun v ↦ ?_
  by_cases hv : v.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hv hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let R' : β → Prop := fun q ↦ c + μ * endZc d pt v = Wf q ∧ A q
  refine ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard
      (fun q ↦ v = Ty.vals3 Ti.Q Ti.lay (W.z q) pt ∧ R' q)
      (fun γ q ↦ Ty.wBatchE γ v = tCubeSumF Lvm.Typed.yVars (Ty.wireGE Ti.Q Ti.lay (W.z q) γ pt) [] ∧ R' q)
      (errG Ty.gGamma 2) (fun q hq ↦ ?_) errG_c2).mono
    (fun _ (hp : v.length = 2 + 1 ∧ Doomed C _ _) ↦ Doomed.mono hp.2 fun q ⟨hv, hc, hA⟩ ↦ ⟨by
      rw [hv, endF_zc Ti W d hτ pt hpt q] at hc
      rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero], hA⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
  · by_cases hR : R' q
    · have hne : v ≠ Ty.vals3 Ti.Q Ti.lay (W.z q) pt := fun h ↦ hq ⟨h, hR⟩
      refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
        (Ty.gamma_escapeE (by norm_num) hv (by simp [Ty.vals3]) hne)
      rw [h.2.1, Ty.wire_nilE Ti.Q Ti.lay hTi.1 _ _ hpt]
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦ (∃ v γ, res.2 = { d with rx := pt, abc := v, γ := γ }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ Ty.wBatchE res.2.γ res.2.abc = FrWire Ti W res.2 [] q ∧ A q) h)
      (c + μ * endZc d pt v, { d with rx := pt, abc := v, γ := γ })).mono
      (fun _ hd' ↦ ⟨⟨v, γ, rfl⟩, Doomed.mono hd' fun q ⟨hw, hc, hA⟩ ↦ ⟨hc, hw, hA⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

#print axioms endF_spL
#print axioms spLEnd_spec
#print axioms zcEnd_spec

end Lvm6.K.RideP
