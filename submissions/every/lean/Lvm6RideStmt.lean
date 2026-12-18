-- New for M-c3f (C7 stage 2, package 3, E-assembly item 2 (b)): the joint doom transfer of the stage-2 middle phases
-- for the real program, `Stmt.rideSpec (rideProgS inst) (fun _ ↦ SGood6) (TGood6 ∘ inst)`.
import Lvm6RideTop
import Lvm6RideJoint

/-!
# The joint statement for the real program

* `AccC`, `DIa`: the driver invariant with the incoming accumulator's relation `AccOkE` carried until the wiring's end
  (as today's typed chain carries it to A23, where `AccGoodE` gives it or A23 rejects).
* `wireEndA_spec`: the wiring's end where the invariant before may hold `AccOkE` that the invariant after drops.
* `joinOKa`, `endOKa`, `preSpecA`, `di_finalA`: the obligations of `treeSpecR` for `DIa`.
* `witOf`: the witness from the candidate's stack (`z` the typed words, `qk = col = ks = spOf`, `I = inState 12 spOf`).
* **`rideSpecW`**: the tree, sponge and typed outputs of `rideProg … 18` from doom of the tree, sponge and typed good
  relations; **`rideSpecS`**: `Stmt.rideSpec (rideProgS inst) (fun _ ↦ SP.SGood6) (fun x ↦ Ty.TGood6 (inst x))`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

variable {β : Type}

/-! ## The accumulator in the invariant -/

/-- The incoming accumulator's relation, until the wiring has ended. -/
def AccC (Ti : Ty.TInst6) (acc : List E2 × E2) (lg : List LogE) : Prop :=
  (false, Ride.Rider.wire) ∉ lg → Ty.AccOkE Ti acc

/-- **The driver invariant with the accumulator.** -/
def DIa (Ti : Ty.TInst6) (W : WitR β) (acc : List E2 × E2) (lg : List LogE) (d : RSt) (q : β) : Prop :=
  DIr Ti W lg d q ∧ AccC Ti acc lg

variable {C : List Ev → Set β}

/-- **The wiring's end, accumulator-aware**: as `wireEnd_spec`, with the carried predicate `A` before and `A'` after,
where `A'` gives `A` once the incoming accumulator holds (A23 rejects otherwise). -/
noncomputable def wireEndA_spec (hst : Stable C) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (hacc : acc.1.length = Ty.phiVarsE) (W : WitR β) (hz : MleZOk Ti pw W) (d : RSt)
    (hrx : d.rx.length = Lvm.Typed.xVars) (pt : List E2) (hpt : pt.length = Lvm.Typed.yVars) (Wf : β → E2)
    (μ c : E2) (A A' : β → Prop) (hAA : Ty.AccOkE Ti acc → ∀ q, A' q → A q) :
    Spec (drvEnd Ti pw acc .wire pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * FrWire Ti W d pt q ∧ A q))
      (fun res h ↦ (∃ vs rv, rv.length = 4 ∧ res.2 = { d with ry := pt, vs := vs, rv := rv }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ RegsZ Ti (W.z q) res.2.ry res.2.rv ∧ A' q) h)
      εS 0 0 := by
  refine Spec.congr (p := e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (d.rx ++ pt) vs >>= fun _ ↦
      pure (c + μ * endWire Ti pw d pt vs rv, { d with ry := pt, vs := vs, rv := rv }))
    (by simp only [drvEnd, endWire, bind_assoc, pure_bind]) ?_
  refine (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun vs ↦ ?_
  by_cases hvs : vs.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hvs hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  refine ((e2ReadsSpec (T := 0) hst _ zero_le 3).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl).bind' fun rv ↦ ?_
  by_cases hrv : rv.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  have hr : (d.rx ++ pt).length = Lvm.Typed.xVars + Lvm.Typed.yVars := by
    rw [List.length_append, hrx, hpt]
  refine ((Ty.accSpecQE Ti.Q Ti.lay (yIn := acc.2) acc.1 (d.rx ++ pt) vs hacc hr hvs
      (Doomed C (fun q ↦ c + μ * endWire Ti pw d pt vs rv = Wf q ∧ RegsZ Ti (W.z q) pt rv ∧ A' q))
      (fun _ _ hl hm ↦ (Doomed.append hst ((Ty.nc_accProgE _ _ _ _ _ _).reach_commits hl)).2 hm)
      errG_kappa errG_t).mono
    (fun _ hp ↦ by
      by_cases hg : Ty.AccGoodE acc.2 acc.1 Ti.Q Ti.lay vs (d.rx ++ pt)
      · refine .inr (Doomed.mono hp.2 fun q ⟨hc, hreg, hA⟩ ↦ ⟨?_, hAA hg.1 q hA⟩)
        have hV : ∀ o < 4, vs.getD o 0 = Ty.matMleE Ti.Q Ti.lay o (d.rx ++ pt) := fun o ho ↦ by
          have h0 := hg.2 o (by simp only [Ty.selBitsE]; omega)
          rw [Ty.deltaE, sub_eq_zero] at h0
          exact h0
        rw [endF_wire Ti pw W hz d pt hpt vs rv hrv q hV hreg] at hc
        rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · exact .inl hg)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × RSt) h ↦
      (∃ vs rv, rv.length = 4 ∧ res.2 = { d with ry := pt, vs := vs, rv := rv }) ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧ RegsZ Ti (W.z q) res.2.ry res.2.rv ∧ A' q) h)
    (c + μ * endWire Ti pw d pt vs rv, { d with ry := pt, vs := vs, rv := rv })).mono
    (fun _ hd ↦ ⟨⟨vs, rv, hrv, rfl⟩, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The joins with the accumulator. -/
theorem joinOKa (Ti : Ty.TInst6) (W : WitR β) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    JoinOKD (drv Ti pw acc) (FrR Ti W) (DIa Ti W acc) SIr :=
  ⟨fun r lg d q hs hd ↦ ⟨(joinOK Ti W pw acc).1 r lg d q hs hd.1,
      fun hn ↦ hd.2 fun hm ↦ hn (mem_of_true_cons hm)⟩, (joinOK Ti W pw acc).2⟩

open Classical in
/-- **The ends with the accumulator**: `endOK` for the riders other than the wiring (the accumulator's clause is
unchanged), the wiring's end by `wireEndA_spec`. -/
theorem endOKa [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (Ti : Ty.TInst6) (hTi : Ti.Ok)
    (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (hacc : acc.1.length = Ty.phiVarsE) (W : WitR β) (hz : MleZOk Ti pw W)
    (hWI : ∀ q, W.I q = inState hS (W.qk q)) :
    EndOKD (drv Ti pw acc) C (FrR Ti W) (DIa Ti W acc) SIr DepP εS 0 := by
  intro r lg pt d Wf μ c R hpt hsi
  by_cases hw : r = .wire
  · subst hw
    obtain ⟨⟨hτ, hr, hv, hsl, hk, hcl⟩, hK⟩ := hsi
    by_cases hrx : d.rx.length = Lvm.Typed.xVars
    · refine ⟨(wireEndA_spec hst Ti pw acc hacc W hz d hrx pt hpt Wf μ c (fun q ↦ DIa Ti W acc lg d q ∧ R q)
        (fun q ↦ DIr Ti W lg d q ∧ R q) (fun ha q h ↦ ⟨⟨h.1, fun _ ↦ ha⟩, h.2⟩)).mono
        (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
      rintro ⟨x, d'⟩ h ⟨⟨vs, rv, hrv, he⟩, hd⟩
      dsimp only at he hd ⊢
      subst he
      refine ⟨⟨keep_wire Ti W d pt vs rv, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
        fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun _ ↦ ⟨hpt, hrv⟩,
        fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
        fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
        hd.mono fun q ⟨h1, ⟨hdi, _⟩, hR⟩ ↦ ⟨h1, hdi.2.2.1 .wire List.mem_cons_self, ?_, hR⟩⟩
      exact di_end Ti W .wire (keep_wire Ti W d pt vs rv) (start_keep_wire d pt vs rv)
        (out_keep_wire Ti W q d pt vs rv) (fun h ↦ h) hdi
    · have hng : ¬ Good ((false, Ride.Rider.wire) :: lg) := fun hg ↦
        hrx (hK.1 (good_true_anc hg.1 (hg.2.2.1 rfl) .zc (by decide)))
      refine ⟨(wireAny_spec hst Ti pw acc d pt μ c (fun q ↦ c = Wf q + μ * FrR Ti W .wire d pt q ∧
        DIa Ti W acc lg d q ∧ R q)).mono (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
      rintro ⟨x, d'⟩ h ⟨vs, rv, hrv, he⟩
      dsimp only at he ⊢
      subst he
      exact ⟨⟨keep_wire Ti W d pt vs rv, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
        fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun _ ↦ ⟨hpt, hrv⟩,
        fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
        fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
        fun q _ hq ↦ hng hq.2.1.1.1⟩
  · obtain ⟨S⟩ := endOK hst hcard Ti hTi pw acc hacc W hz hWI r lg pt d Wf μ c (fun q ↦ AccC Ti acc lg ∧ R q) hpt hsi
    exact ⟨S.mono (fun _ hd ↦ hd.mono fun q ⟨hc, hdi, ha, hR⟩ ↦ ⟨hc, ⟨hdi, ha⟩, hR⟩)
      (fun _ _ hp ↦ ⟨hp.1, hp.2.mono fun q ⟨h1, ⟨hdi, ha⟩, hR⟩ ↦
        ⟨h1, hdi, fun hn ↦ ha fun hm ↦ hn (mem_of_false_cons hm (Ne.symm hw)), hR⟩⟩) le_rfl le_rfl le_rfl⟩

/-- The preamble with the accumulator (`G := GRide ∧ AccOkE`). -/
noncomputable def preSpecA (Ti : Ty.TInst6) (W : WitR β) (acc : List E2 × E2) [Finite β] (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (hWI : ∀ q, W.I q = inState hS (W.qk q)) (hWc : ∀ q, W.col q = W.qk q)
    (X : β → Prop) :
    Spec drvPre (Doomed C (fun q ↦ X q ∧ (GRide Ti W q ∧ Ty.AccOkE Ti acc)))
      (fun d h ↦ SIr [] d ∧ Doomed C (fun q ↦ X q ∧ DIa Ti W acc [] d q) h) εS 0 0 :=
  (preSpec Ti W hst hcard hWI hWc (fun q ↦ X q ∧ Ty.AccOkE Ti acc)).mono
    (fun _ hd ↦ hd.mono fun q ⟨⟨hX, ha⟩, hG⟩ ↦ ⟨hX, hG, ha⟩)
    (fun _ _ hp ↦ ⟨hp.1, hp.2.mono fun q ⟨hX, hdi, ha⟩ ↦ ⟨⟨hX, ha (by simp)⟩, hdi⟩⟩) le_rfl le_rfl le_rfl

set_option maxRecDepth 100000 in
/-- The final step with the accumulator (the wiring has ended). -/
theorem di_finalA (Ti : Ty.TInst6) (W : WitR β) (acc : List E2 × E2) {d : RSt} {q : β} (ht : Tied W d q)
    (hw : RegsZ Ti (W.z q) d.ry d.rv) (hsE : SlicesTrue6 (hS + 8) (W.qk q) d.en.pt d.en.s)
    (hsO : stepMleK (hS + 8) (d.r ++ d.ϱm) (W.col q) = d.cout)
    (hlk : KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) d.lpt d.vals) :
    DIa Ti W acc (lg0 Ride.P2 24) d q :=
  ⟨di_final Ti W ht hw hsE hsO hlk, fun hn ↦ absurd (all_P2 .wire (by simp)).2 hn⟩

/-! ## The witness from the stack, and the joint statement -/

/-- The witness the families read, from the candidate's stack. -/
noncomputable def witOf (i : Ty.TyInst6) (stk : β → Lvm6.Stack) : WitR β where
  z q := i.Ti.zOf Ty.L6 i.pw (Ty.toPair (stk q)).1 (Ty.toPair (stk q)).2
  I q := inState hS (SP.spOf (stk q))
  qk q := SP.spOf (stk q)
  col q := SP.spOf (stk q)
  ks q := SP.spOf (stk q)
  Y q x l := SP.yOf (stk q) l x
  M q := SP.mOf (stk q)
  X q := SP.xOf (stk q)

set_option maxRecDepth 100000 in
open Classical in
/-- **The stage-2 middle phases at the deployed shape** (`logN = 17`, `M = 22`): from doom of the tree, sponge and
typed good relations to doom of the tree's, the sponge batch's and the typed claims. -/
noncomputable def rideSpecW (i : Ty.TyInst6) [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (stk : β → Lvm6.Stack) (h : RecursionFast.Digest) (R : β → Prop) :
    Spec (rideProg i.Ti i.pw i.acc 18 >>= fun o ↦ pure (toS 18 h o.1, o.2.1, o.2.2))
      (Doomed C (fun q ↦ (TreeOkG 18 (stk q) h ∧ SP.SGood6 (stk q) ∧ Ty.TGood6 i (stk q)) ∧ R q))
      (fun o hist ↦ Doomed C (fun q ↦ (o.1.Holds 22 (stk q) ∧ o.2.1.Holds 22 (stk q) ∧
        ∀ c ∈ o.2.2, c.Holds 22 (stk q)) ∧ R q) hist) εS 0 0 := by
  have hz : MleZOk i.Ti i.pw (witOf i stk) := fun q ry hry ↦ Ty.mleZ_zOfE i.Ti Ty.L6 i.pw i.ok _ _ hry
  refine Spec.congr (p := treeProgR (drv i.Ti i.pw i.acc) Ride.P2 18 >>= fun r ↦
      pure (toS 18 h r.1, SP.spS (spOutOf r.2) (linkOf r.2),
        Ty.claimsOnStack (Ty.typedClaimsE i.Ti r.2.ry r.2.rv))) (by simp only [rideProg, bind_assoc, pure_bind]) ?_
  refine ((treeSpecR (T := 0) hst hcard stk h R (fun q ↦ GRide i.Ti (witOf i stk) q ∧ Ty.AccOkE i.Ti i.acc)
      zero_le 13 (by norm_num) (drv i.Ti i.pw i.acc) Ride.P2 P2_layersOK P2_inflight23 (FrR i.Ti (witOf i stk))
      (hFrR i.Ti (witOf i stk)) (DIa i.Ti (witOf i stk) i.acc)
      (endOKa hst hcard i.Ti i.ok i.pw i.acc i.accLen (witOf i stk) hz (fun _ ↦ rfl))
      (joinOKa i.Ti (witOf i stk) i.pw i.acc)
      (fun X ↦ ⟨preSpecA i.Ti (witOf i stk) i.acc hst hcard (fun _ ↦ rfl) (fun _ ↦ rfl) X⟩)).mono
    (fun _ hd ↦ hd.mono fun q ⟨hT, ⟨hg, ha⟩, hR⟩ ↦
      ⟨⟨hT, ⟨hg.2.1.1, hg.2.1.2, hg.2.2⟩, Ty.wiringRelE_of_zeroOn _ _ i.ok.1 _ hg.1, ha⟩, hR⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
  refine (Spec.ret (Post := fun (out : Lvm6.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6) hist ↦
      Doomed C (fun q ↦ (out.1.Holds 22 (stk q) ∧ out.2.1.Holds 22 (stk q) ∧
        ∀ c ∈ out.2.2, c.Holds 22 (stk q)) ∧ R q) hist)
    (toS 18 h o.1, SP.spS (spOutOf o.2) (linkOf o.2), Ty.claimsOnStack (Ty.typedClaimsE i.Ti o.2.ry o.2.rv))).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  obtain ⟨⟨hts, hsi⟩, hd⟩ := hp
  obtain ⟨hsh, hlpt, -, -⟩ := shape_final hsi
  refine hd.mono fun q ⟨⟨hH1, hH2, hH3⟩, hR⟩ ↦ ⟨treeClaims_of_holds (by norm_num) hts h (stk q) hH1, ?_, hR⟩
  obtain ⟨hks, hcol, hsl, htied⟩ := SP.claims_of_holds hsh (lk := linkOf o.2) hlpt hH2
  have hm : ∀ c ∈ (Ty.typedClaimsE i.Ti o.2.ry o.2.rv).2, Lvm6.StackClaim6.Holds 22 c (stk q) :=
    fun c hc ↦ hH3 c (List.mem_append_right _ hc)
  have hr : ∀ c ∈ (Ty.typedClaimsE i.Ti o.2.ry o.2.rv).1, Lvm6.StackClaim6.Holds 22 (Ty.recClaim c) (stk q) :=
    fun c hc ↦ hH3 _ (List.mem_append_left _ (List.mem_map_of_mem hc))
  refine di_finalA i.Ti (witOf i stk) i.acc htied ⟨?_, ?_, ?_, ?_⟩ hsl hcol.2 hks
  · exact ((Ty.holds_comE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_main _ _).mp (hm _ List.mem_cons_self))).symm
  · exact ((Ty.holds_sflatE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_rec _ _).mp (hr _ List.mem_cons_self))).symm
  · exact ((Ty.holds_sigmaE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_rec _ _).mp (hr _ (List.mem_cons_of_mem _ List.mem_cons_self)))).symm
  · exact ((Ty.holds_ksE i.Ti Ty.L6 i.pw i.ok i.maps _ _ _ _).mp
      ((Ty.holds_main _ _).mp (hm _ (List.mem_cons_of_mem _ List.mem_cons_self)))).symm

/-- **The joint statement for the real program** (item 2 (b)). -/
theorem rideSpecS (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.Stmt.rideSpec (rideProgS inst) (fun _ ↦ SP.SGood6) (fun x ↦ Ty.TGood6 (inst x)) := by
  intro sh x
  by_cases hs : RideShapeOK sh
  · have hM : sh.M = 22 := hs.2.2
    have hlog : sh.logN = 17 := by have := hs.1.1; omega
    simp only [rideProgS, if_pos hs]
    rw [hlog, hM]
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨(rideSpecW (inst x) hst hcard stk x.h R).mono
      (fun _ hd ↦ hd.mono fun q ⟨⟨hT, hS, hTy⟩, hR⟩ ↦
        ⟨⟨by rw [hlog]; exact treeOkG_treeOkAt 17 (stk q) x.h hT, hS, hTy⟩, hR⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl⟩
  · simp only [rideProgS, if_neg hs]
    intro C R G _ _
    exact ⟨Spec.fail⟩

#print axioms endOKa
#print axioms rideSpecW
#print axioms rideSpecS

end Lvm6.K.RideP
