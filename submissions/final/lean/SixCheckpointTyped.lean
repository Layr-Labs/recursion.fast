import SixCheckpointSponge
import Lvm6PhBSpecTyF

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.PhB Lvm6.Ride Lvm6.Ty
open Lvm.Typed (xVars yVars)
open Finset
open scoped ENNReal

/-- Each accumulator limb contributes the copy weight times its public-word interpolation weight. -/
noncomputable def laneWeight (Ti : TInst6) (t : ℕ) (ry X : List E2) : E2 :=
  ∑ l ∈ Ico 15 101, eqAtF ry (QD.pubBase Ti + l) * eqAtF X (accCell t l)

noncomputable def laneValue (Ti : TInst6) (ry : List E2) (tx : E2) (q : Stack) : E2 :=
  cB tx 0 * accLanes Ti 0 ry q + cB tx 1 * accLanes Ti 1 ry q

noncomputable def region (Ti : TInst6) (ry2 : List E2) (v : E2) : StackClaim6 :=
  let tx := ry2.getD yVars 0
  let ry := ry2.take yVars
  (fun X ↦ (regionTotalB Ti ry2 0).1 X + cB tx 0 * laneWeight Ti 0 ry X +
    cB tx 1 * laneWeight Ti 1 ry X, v)

theorem laneWeight_sum (Ti : TInst6) (t : ℕ) (ry : List E2) (q : Stack) :
    ∑ x : Fin (2 ^ 22), laneWeight Ti t ry (boolPt 22 x) * algebraMap K E2 (q x) =
      accLanes Ti t ry q := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ laneWeight Ti t ry (boolPt 22 x) * algebraMap K E2 (q x)) (2 ^ 22)]
  unfold laneWeight accLanes
  simp only [boolPt_eq_bitsF, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← Finset.mul_sum, sum_bits_eqAtF (accCell_lt t (by have := (Finset.mem_Ico.mp hl).2; omega))]

theorem region_reduce (Ti : TInst6) (ry2 : List E2) (v : E2) (q : Stack) :
    (region Ti ry2 v).Holds 22 q ↔
      (regionTotalB Ti ry2 (v - laneValue Ti (ry2.take yVars) (ry2.getD yVars 0) q)).Holds 22 q := by
  have hweight (u : E2) : (regionTotalB Ti ry2 u).1 = (regionTotalB Ti ry2 0).1 := rfl
  unfold StackClaim6.Holds region
  rw [hweight (v - laneValue _ _ _ _)]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, laneWeight_sum]
  change _ + _ + _ = v ↔ _ = v - (_ + _)
  rw [add_assoc, eq_sub_iff_add_eq]

theorem isMA_laneWeight (Ti : TInst6) (t : ℕ) (ry : List E2) (ν : ℕ) :
    IsMA ν (laneWeight Ti t ry) :=
  isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqAtF ν _).smul _

theorem isMA_region (Ti : TInst6) (ry2 : List E2) (v : E2) (ν : ℕ) :
    IsMA ν (region Ti ry2 v).1 := by
  have hb := (((isMA_regClaimB Ti .com ry2 0 ν).add (isMA_regClaimB Ti .sflat ry2 0 ν)).add
    (isMA_regClaimB Ti .sigma ry2 0 ν)).add (isMA_regClaimB Ti .ks ry2 0 ν)
  exact (hb.add ((isMA_laneWeight Ti 0 _ ν).smul _)).add ((isMA_laneWeight Ti 1 _ ν).smul _)

def childWords (Ti : TInst6) (x : Hdr) (yB : E2) (q : Stack) (t : ℕ) : ℕ → Lvm.FK :=
  zzB Ti (pwAq Ti x q) (fun _ ↦ pwBq Ti x yB q) [] (toPairBS q) t

def wireValue (Ti : TInst6) (x : Hdr) (yB : E2) (ro : RideOut) (q : Stack) : E2 :=
  wireGES (entsE Ti.Q Ti.lay) xVars (zComb (childWords Ti x yB q) (ro.xpt.getD xVars 0))
    ro.γ (ro.xpt.take xVars) ro.ry

def publicPart (Ti : TInst6) (x : Hdr) (yB : E2) (ry : List E2) (tx : E2) : E2 :=
  virtB Ti (pwAOf Ti (hdrAOf x accZ)) (fun _ ↦ pwBOf Ti x accZ yB) ry tx 0

theorem virtual_split (Ti : TInst6) (hlay : QD.TyLayOk Ti) (x : Hdr) (yB : E2) (q : Stack)
    (ry : List E2) (tx y : E2) :
    virtB Ti (pwAq Ti x q) (fun _ ↦ pwBq Ti x yB q) ry tx y =
      publicPart Ti x yB ry tx + laneValue Ti ry tx q := by
  unfold virtB publicPart laneValue
  change _ * virtE Ti (pwAOf Ti (hdrAOf x (accPtOf 0 q))) _ +
    _ * virtE Ti (pwBOf Ti x (accPtOf 1 q) yB) _ = _
  rw [virtE_acc_split hlay (pubAcc_hdrA Ti x) 0 q ry,
    virtE_acc_split hlay (pubAcc_hdrB Ti x yB) 1 q ry]
  unfold virtB
  ring

/-- A single field read supplies the bit-plane value. All 172 point limbs are bound by the opening. -/
noncomputable def typed (Ti : TInst6) (x : Hdr) (yB : E2) (ro : RideOut) : VerifierProgram OutB :=
  e2Read >>= fun vW ↦
    let tx := ro.xpt.getD xVars 0
    let d := phiG4E Ti.Q Ti.lay ro.γ (ro.xpt.take xVars ++ ro.ry)
    let virt := publicPart Ti x yB ro.ry tx
    let rv := ro.wfin * d⁻¹ + virt + vW
    VerifierProgram.require (ro.wfin = d * (rv + vW + virt)) >>= fun _ ↦
      pure ⟨ro.ry ++ [tx], [rv], vW⟩

def typedHolds (Ti : TInst6) (o : OutB) (q : Stack) : Prop :=
  (wBitOf o).Holds 22 q ∧ (region Ti o.ry2 (sumF o.rv)).Holds 22 q

theorem typed_value (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti)
    (x : Hdr) (yB : E2) (ro : RideOut) (hry : ro.ry.length = yVars) (rv vW : E2) (q : Stack)
    (h : typedHolds Ti ⟨ro.ry ++ [ro.xpt.getD xVars 0], [rv], vW⟩ q) :
    wireValue Ti x yB ro q = phiG4E Ti.Q Ti.lay ro.γ (ro.xpt.take xVars ++ ro.ry) *
      (rv + vW + publicPart Ti x yB ro.ry (ro.xpt.getD xVars 0)) := by
  let tx := ro.xpt.getD xVars 0
  let ry2 := ro.ry ++ [tx]
  let lanes := laneValue Ti ro.ry tx q
  let o : OutB := ⟨ry2, [rv - lanes], vW⟩
  have ht : ry2.take yVars = ro.ry := List.take_left' hry
  have hg : ry2.getD yVars 0 = tx := by
    dsimp only [ry2]
    rw [List.getD_eq_getElem _ _ (by simp [hry]), List.getElem_append_right (by omega)]
    simp [hry]
  have hr : (region Ti ry2 rv).Holds 22 q := by
    simpa [ry2,tx,sumF] using h.2
  have hb : (regionTotalB Ti ry2 (rv - lanes)).Holds 22 q := by
    simpa only [ht,hg] using (region_reduce Ti ry2 rv q).mp hr
  let A := pwAq Ti x q
  let B := fun _ : E2 ↦ pwBq Ti x yB q
  have hp := holds_regionTotalB_and_wBit Ti A B hok hc [] o (by simp [o,ry2,hry]) (toPairBS q)
    ((holds_sOfB_toPairBS _ q).mpr (by simpa [o,sumF] using hb))
    ((bitHolds_toPairBS _ q).mpr h.1)
  have he := endValue_B Ti A B [] hok ro.γ (ro.xpt.take xVars) ro.ry tx
    (PhiQE Ti.Q Ti.lay []) [rv - lanes] vW hry (toPairBS q)
    (by simpa only [o,ht,hg] using hp) rfl
  change wireGES (entsE Ti.Q Ti.lay) xVars (zComb (zzB Ti A B [] (toPairBS q)) tx) ro.γ (ro.xpt.take xVars) ro.ry = _
  rw [he]
  dsimp only [A, B]
  rw [virtual_split Ti hlay x yB q]
  rw [show sumF [rv - lanes] = rv - lanes by simp [sumF]]
  dsimp only [lanes,tx]
  ring

open Classical in
noncomputable def typedSpec {β : Type} {C : List Ev → Set β} (hst : Stable C) (stk : β → Stack) (R : β → Prop)
    (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti) (x : Hdr) (yB : E2)
    (ro : RideOut) (hry : ro.ry.length = yVars) :
    Spec (typed Ti x yB ro) (Doomed C fun q ↦ ro.wfin = wireValue Ti x yB ro (stk q) ∧ R q)
      (fun o ↦ Doomed C fun q ↦ typedHolds Ti o (stk q) ∧ R q) Lvm6.εI 0 0 := by
  unfold typed
  refine (e2ReadSpec (T := 0) hst (fun q ↦ ro.wfin = wireValue Ti x yB ro (stk q) ∧ R q)
    zero_le).bind' fun vW ↦ ?_
  extract_lets tx d virt rv
  let o : OutB := ⟨ro.ry ++ [tx], [rv], vW⟩
  refine (Spec.require (Post := fun _ ↦ Doomed C fun q ↦ typedHolds Ti o (stk q) ∧ R q)
    fun _ hd he ↦ Doomed.mono hd fun q hq ↦ ⟨he.trans (typed_value Ti hok hlay hc x yB ro hry rv vW _ hq.1).symm,hq.2⟩).bind'
    fun _ ↦ Spec.ret (Post := fun out ↦ Doomed C fun q ↦ typedHolds Ti out (stk q) ∧ R q) o

theorem typed_follows (Ti : TInst6) (x : Hdr) (yB : E2) (ro : RideOut) :
    Follows (typed Ti x yB ro) [.rd] := by
  apply FollowsP.follows (P := fun _ ↦ True)
  unfold typed
  refine FollowsP.bind_eq fp_e2Read (fun vW _ ↦ ?_) rfl
  extract_lets tx d virt rv
  have hreq := fp_require (ro.wfin = d * (rv + vW + virt))
  generalize VerifierProgram.require (ro.wfin = d * (rv + vW + virt)) = w at hreq ⊢
  exact FollowsP.bind_eq hreq (fun _ _ ↦ fp_ret _ trivial) rfl

theorem typed_noCommit (Ti : TInst6) (x : Hdr) (yB : E2) (ro : RideOut) :
    Stmt.noCommit (typed Ti x yB ro) := QK.nc_of_follows (typed_follows Ti x yB ro) (by simp)

def childRelation (Ti : TInst6) (x : Hdr) (yB : E2) (q : Stack) : Prop :=
  (∀ t < 2, WiringRelE Ti.Q Ti.lay (childWords Ti x yB q t)) ∧
  x.accIn.2 = accValue Ti 0 q ∧ yB = accValue Ti 1 q

noncomputable def front (Ti : TInst6) (x : Hdr) (yB : E2) : VerifierProgram (SpongeOut × OutB) :=
  sponge Ti x.accIn.2 yB >>= fun o ↦
  typed Ti x yB o.wire >>= fun t ↦ pure (o,t)

open Classical in
noncomputable def frontSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (stk : β → Stack) (R : β → Prop)
    (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti) (x : Hdr) (yB : E2) :
    Spec (front Ti x yB)
      (Doomed C fun q ↦ spongeGood (stk q) ∧ childRelation Ti x yB (stk q) ∧ R q)
      (fun p ↦ Doomed C fun q ↦ p.1.Holds (stk q) ∧ typedHolds Ti p.2 (stk q) ∧ R q) εI 0 0 := by
  let rd := riderQ2 Ti.Q Ti.lay hok.1 (fun q ↦ childWords Ti x yB (stk q))
  unfold front
  refine ((spongeSpec hst hcard R Ti rd stk x.accIn.2 yB).mono (fun _ hd ↦ Doomed.mono hd fun q hq ↦ ?_)
    (fun _ _ hp ↦ hp) (le_of_eq K.εS_eq_εI) le_rfl le_rfl).bind' fun o ↦ ?_
  · exact ⟨hq.1, ⟨fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hok.1 _ hq.2.1 t ht,hq.2.2.1,hq.2.2.2.1⟩,hq.2.2.2.2⟩
  by_cases hry : o.wire.ry.length = yVars
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hry hp.2.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((typedSpec hst stk (fun q ↦ o.Holds (stk q) ∧ R q) Ti hok hlay hc x yB o.wire hry).mono
    (fun _ hd ↦ Doomed.mono hd.2.2 fun q hq ↦ ⟨hq.2.1,hq.1,hq.2.2⟩) (fun _ _ hp ↦ hp)
    le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  refine (Spec.ret (Post := fun p : SpongeOut × OutB ↦ Doomed C fun q ↦
    p.1.Holds (stk q) ∧ typedHolds Ti p.2 (stk q) ∧ R q) (o,t)).mono ?_ (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact fun _ hd ↦ Doomed.mono hd fun q hp ↦ ⟨hp.2.1,hp.1,hp.2.2⟩

end Lvm6.KBB.Six
