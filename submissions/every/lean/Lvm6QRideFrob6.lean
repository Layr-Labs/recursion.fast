/-
  Stage 2D (`EV-HPQ2 + FROB6`): Bridge gadgets, HAR theorems, and DoomSpec proofs linking
  `Lvm6QKEndFrob6` / `Lvm6AsmFrob6` into the Stage-2A riding tree (`Lvm6QRideTopK`,
  `Lvm6QRideEnd`, `Lvm6RideEnds2`, `Lvm6KEnd`).
-/
import Lvm6QKEndFrob6
import Lvm6AsmFrob6
import Lvm6QRideTopK
import Lvm6RideEnds2
import Lvm6KBridge

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lvm6.QRideFrob6

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS)
open Lvm.ASM (εS)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Replay
open Lvm6 Lvm6.K Lvm6.KPack Lvm6.QK Lvm6.QK.En Lvm6.QK.En.Frob6 Lvm6.QR Lvm6.FrobK Lvm6.AsmFrob6
open Finset

private theorem sliceSum_eq_range {n : ℕ} (pt : List E2) (hpt : pt.length = n) (q : ℕ → K) (z : ℕ) :
    ∑ x : Fin (2 ^ n), eqPt pt (boolPt n x) * bitE (q x) z =
      ∑ x ∈ range (2 ^ n), E2V.eqAtF pt x * bitF ((q x).toBitVec.getLsbD z) := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt pt (boolPt n x) * bitE (q x) z)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  subst hpt
  rw [Lvm6.K.eqPt_boolPt]
  rfl

/-! ## 1. LoopIR `treeEndFrobOt` & `treeEndFrobGK` (for `kdH` layer 23 `.ot` claims) -/

section TreeEndOt

variable {c : Ctx} {M : Mem}

/-- **Frobenius tree input end on a claim carried as `.ot a B`** (layer 23 of `kdH`):
runs 8 plain sumcheck rounds (`treeEndFrobItems`) and computes the 64 slice weights `om` via
`treeWtG` with zero `E(64)` reads and zero `rotTabsG`. -/
def treeEndFrobOt (κ q : ℕ) (claim : ClaimC) (a B : List C2) (_gate : Cell) : BM EndFrobC :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] a >>= fun ta ↦
  cwG z ta B cPbits >>= fun cwp ↦ cwG z ta B cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 8 q v' >>= fun lv ↦
  mleG claim.mu (lv.1.take 4) >>= fun ml ↦
  treeWtG z one ta B (ml.headD z) (claim.point.getD (κ - 5) z) (lv.1.drop 4) >>= fun om ↦
  pure ⟨lv.1, lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [z], om, lv.2⟩

/-- **HAR of `treeEndFrobOt`**. -/
theorem treeEndFrobOt_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (a B : List C2) (gate : Cell)
    (hw : claim.w = .ot a B) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndFrobOt κ q claim a B gate) fun o ↦
      Runs M (layItems treeEndFrobItems q) (treeEndFrob6 κ cl)
        (fun en ↦ o.ϱ.map (ev2 M) = en.ϱ ∧ o.pt.map (ev2 M) = en.pt ∧
          o.om.map (ev2 M) = en.om ∧ ev2 M o.v = en.v) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  rw [hw, Lvm6.QK.wOf_ot] at hwts
  unfold treeEndFrobOt
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hsE_eqTab hz0 hone a)) fun ta hta ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta B _ _ hta rfl cPbits (by simp [cPbits]))) fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta B _ _ hta rfl cLbits (by simp [cLbits]))) fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q v') (hs_sc2 8 q v')))
    fun lv ⟨hom, homs, _⟩ ↦ ?_
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  have hlen4 : (lv.1.drop 4).length = 4 := by simp [hlen]
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun ml hml ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeWtG hz0 hone ta B _ _ hta rfl (ml.headD z)
    (claim.point.getD (κ - 5) z) (lv.1.drop 4) hlen4)) fun om homWt ↦ hsA_pure ?_
  intro hpw evs hev
  rw [treeEndFrobItems] at hpw hev
  rw [hv'] at hom
  unfold treeEndFrob6
  refine runs_bind hom (fun lvv ⟨h1, h2⟩ ↦ runs_pure ⟨h1.symm, ?_, ?_, h2.symm⟩) hpw evs hev
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint, h1, hz]
  · rw [homWt, hml, List.map_take, hmu, ev2_getDz hz, hpoint, hwts, List.map_drop, List.drop_drop, h1]
    have hgd4 : (lvv.1.drop 4).getD 0 0 = lvv.1.getD 4 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hgd : ev2 M ((lv.1.drop 4).getD 0 z) = lvv.1.getD 4 0 := by
      rw [ev2_getDz hz, List.map_drop, ← h1, hgd4]
    rw [hgd]
    simp only [← h1]

/-- **Frobenius tree input end on `.lt` or `.ot` weights** (replaces `En.treeEndGK`). -/
def treeEndFrobGK (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM EndFrobC :=
  match claim.w with
  | .lt pos β => treeEndFrobCore κ q claim pos β gate
  | .first _ => g2Zero claim.value >>= fun z ↦ pure ⟨[], [], [], z⟩
  | .ot a B => treeEndFrobOt κ q claim a B gate

/-- **HAR of `treeEndFrobGK`**. -/
theorem treeEndFrobGK_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (gate : Cell)
    (hlo : LtS claim.w ∨ Lvm6.QK.OtS claim.w) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndFrobGK κ q claim gate) fun o ↦
      Runs M (layItems treeEndFrobItems q) (treeEndFrob6 κ cl)
        (fun en ↦ o.ϱ.map (ev2 M) = en.ϱ ∧ o.pt.map (ev2 M) = en.pt ∧
          o.om.map (ev2 M) = en.om ∧ ev2 M o.v = en.v) := by
  rcases hlo with ⟨pos, β, hw, hpl⟩ | ⟨a, B, hw, -, -⟩
  · have e : treeEndFrobGK κ q claim gate = treeEndFrobCore κ q claim pos β gate := by
      simp only [treeEndFrobGK, hw]
    rw [e]
    exact treeEndFrobCore_har q claim pos β gate hw hpl cl hrep
  · have e : treeEndFrobGK κ q claim gate = treeEndFrobOt κ q claim a B gate := by
      simp only [treeEndFrobGK, hw]
    rw [e]
    exact treeEndFrobOt_har q claim a B gate hw cl hrep

/-! ## 2. LoopIR `spEndFrobEndG` (`[.E 1]` rider end for `spEnd`) -/

/-- Oracle program of `spEnd`'s rider end under `FROB6`: reads a single scalar `v_sp` (`[.E 1]`),
returns `v_sp` for the host split `c_host = combined + μ * v_sp`, and packages `(ϱ, pt, om, v_sp)`. -/
def spEndFrobDrv (cl : KClaim E2) (pt : List E2) : VerifierProgram (E2 × EndFrobOut) :=
  e2Read >>= fun v ↦
  let om := (List.range 64).map fun z ↦
    Lvm6.KB.spWtB (cl.point.drop Lvm6.K.RideP.hS) cl.weights pt z
  pure (v, ⟨pt, cl.point.take Lvm6.K.RideP.hS ++ pt, om, v⟩)

/-- **LoopIR `spEnd` rider-end gadget under `FROB6`**: reads `v_sp = ld2 a` (`[.E 1]`) and computes
the 64 slice weights `om` via `spWtMultiG` (zero `rotTabsG`, zero `E(64)`). -/
def spEndFrobEndG (z one : C2) (ptC : List C2) (clC : ClaimC) (a : ℕ) (gate : Cell) :
    BM (C2 × EndFrobC) :=
  match clC.w with
  | .lt pos β =>
    if pos.length = 11 ∧ (clC.point.drop 12).length = 2 ∧ ptC.length = 8 then
      En.wDataG z one pos β >>= fun wd ↦
      spWtMultiG z one wd.1 wd.2 (clC.point.drop 12) ptC >>= fun om ↦
      let v := ld2 a
      pure (v, ⟨ptC, clC.point.take 12 ++ ptC, om, v⟩)
    else failE (z, ⟨[], [], [], z⟩) one gate
  | .first _ => failE (z, ⟨[], [], [], z⟩) one gate
  | .ot _ _ => failE (z, ⟨[], [], [], z⟩) one gate

/-- **HAR of `spEndFrobEndG`**: re-executes `spEndFrobDrv` on `layItems [.E 1] a`. -/
theorem spEndFrobEndG_runs {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1)
    {gate : Cell} (hg : gate.val M = 1) (ptC : List C2) (clC : ClaimC) (a : ℕ) :
    HsA c M (spEndFrobEndG z one ptC clC a gate) fun o ↦
      ∀ cl, ClaimRep M clC cl →
        Runs M (layItems [.E 1] a) (spEndFrobDrv cl (ptC.map (ev2 M)))
          (fun res ↦ ev2 M o.1 = res.1 ∧ o.2.ϱ.map (ev2 M) = res.2.ϱ ∧
            o.2.pt.map (ev2 M) = res.2.pt ∧ o.2.om.map (ev2 M) = res.2.om ∧
            ev2 M o.2.v = res.2.v) := by
  unfold spEndFrobEndG
  cases hcw : clC.w with
  | first _ => exact hsA_failE hone0 hg
  | ot _ _ => exact hsA_failE hone0 hg
  | lt pos β =>
    dsimp only
    split_ifs with h
    swap
    · exact hsA_failE hone0 hg
    obtain ⟨hpl, hrs, hpt⟩ := h
    refine hsA_of_hs (hs_bind (En.hs_wDataG hz0 hone0 pos β) fun wd ⟨hta, hbc⟩ ↦ ?_)
    refine hs_bind (hs_spWtMultiG hz0 hone0 wd.1 wd.2 _ _ hta hbc (clC.point.drop 12) ptC hrs hpt)
      fun om homWt ↦ hs_pure fun cl ⟨_, _, hpoint, hwts⟩ ↦ ?_
    rw [hcw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
    show Runs M [LEv.e a] (spEndFrobDrv cl (ptC.map (ev2 M))) _
    unfold spEndFrobDrv
    refine runs_bind' (l₁ := [LEv.e a]) (l₂ := []) rfl (runs_e2Read M a) fun v hv ↦ ?_
    subst hv
    refine runs_pure ⟨rfl, rfl, ?_, ?_, rfl⟩
    · simp only [List.map_append, List.map_take, hpoint]
    · rw [homWt, List.map_drop, hpoint, hwts]

end TreeEndOt

/-! ## 3. DoomSpec proofs for `treeEndFrob6` and `spEndFrobDrv` -/

section Soundness

variable {β : Type} {C : List Ev → Set β}

/-- **Tree end bit-claim identity**: `BitClaim.Holds` on `q` iff `FeF ... ϱ = value`. -/
theorem final_tree_frob_iff {P : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) {ϱ : List E2} (hϱ : ϱ.length = 8) (value : E2) :
    (sliceB (ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0])
      (fun z ↦ multilinearEvalF claim.mu (ϱ.take 4) *
        treeWt (claim.point.getD P 0) (ϱ.getD 4 0) claim.weights (ϱ.drop 5) z) value).Holds
      (P + 5 + 4) q ↔
      FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ϱ = value := by
  rw [sliceB_holds_iff]
  have hrm : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hpt : (ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]).length = P + 5 + 4 := by
    simp [hϱ, hrm]; omega
  have hsum : ∑ z ∈ range 64,
      (multilinearEvalF claim.mu (ϱ.take 4) *
        treeWt (claim.point.getD P 0) (ϱ.getD 4 0) claim.weights (ϱ.drop 5) z) *
        (∑ x : Fin (2 ^ (P + 5 + 4)),
          eqPt (ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]) (boolPt (P + 5 + 4) x) *
            bitE (q x) z) =
      FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ϱ := by
    rw [FeF, cubeSumF_full _ hϱ, multilinearEvalF_mu hshape.1 (by simp [hϱ])]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [aE_full hϱ, bE_full q hrm hϱ, sliceSum_eq_range _ hpt q z]
  rw [hsum]

/-- **Row 10 of the tree batch under `FROB6`** (replaces `treeEndSpec` with zero `E(64)` reads):
from doom of the layer-24 claim on `inTree` to doom of the tree's `BitClaim` at `en.pt`. -/
noncomputable def treeEndFrob6_spec [Finite β] (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) (P : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeF P claim) :
    Spec (treeEndFrob6 (P + 5) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) (stk q) x) 24) P claim ∧ R q))
      (fun en hist ↦ en.ϱ.length = 8 ∧ en.pt.length = P + 5 + 4 ∧ en.om.length = 64 ∧
        Doomed C (fun q ↦
          (sliceB en.pt (fun z ↦ en.om.getD z 0) en.v).Holds (P + 5 + 4) (stk q) ∧ R q) hist)
      εS 0 0 :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (FeF_plain P stk (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights)
      (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num)
      errG_c2 8 [] (treeV' (P + 5) claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨claimTrue_of_treeV' (stk q) claim hshape hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 8 then
    (Spec.ret (⟨lv.1, lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0],
      (List.range 64).map fun z ↦ multilinearEvalF claim.mu (lv.1.take 4) *
        treeWt (claim.point.getD (P + 5 - 5) 0) (lv.1.getD 4 0) claim.weights (lv.1.drop 5) z,
      lv.2⟩ : EndFrobOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.2.1]; omega, by simp,
        Doomed.mono hd.2 fun q ⟨hbc, hR⟩ ↦ ⟨by
          rw [List.nil_append]
          have hbc' : (sliceB (lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4 ++ [0])
              (fun z ↦ multilinearEvalF claim.mu (lv.1.take 4) *
                treeWt (claim.point.getD P 0) (lv.1.getD 4 0) claim.weights (lv.1.drop 5) z)
              lv.2).Holds (P + 5 + 4) (stk q) := by
            rw [sliceB_holds_iff] at hbc ⊢
            dsimp only at hbc
            rw [Nat.add_sub_cancel] at hbc
            refine Eq.trans (Finset.sum_congr rfl fun z hz ↦ ?_) hbc
            have hz64 : z < 64 := Finset.mem_range.mp hz
            simp [List.getD_eq_getElem?_getD, hz64]
          exact ((final_tree_frob_iff (stk q) claim hshape hy lv.2).mp hbc').symm, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **Sponge end bit-claim identity**: `BitClaim.Holds` on `col` iff `v = FsFB h col claim pt`. -/
theorem final_sp_frob_iff {h : ℕ} (col : ℕ → K) (claim : KClaim E2)
    (hshape : Lvm6.KB.ClaimShapeG h 2 claim) {pt : List E2} (hpt : pt.length = 8) (v : E2) :
    (sliceB (claim.point.take h ++ pt)
      (fun z ↦ Lvm6.KB.spWtB (claim.point.drop h) claim.weights pt z) v).Holds (h + 8) col ↔
      Lvm6.KB.FsFB h col claim pt = v := by
  rw [sliceB_holds_iff]
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  have hlen : (claim.point.take h ++ pt).length = h + 8 := by simp [ha, hpt]
  have hsum : ∑ z ∈ range 64, Lvm6.KB.spWtB (claim.point.drop h) claim.weights pt z *
      (∑ x : Fin (2 ^ (h + 8)), eqPt (claim.point.take h ++ pt) (boolPt (h + 8) x) * bitE (col x) z) =
      Lvm6.KB.FsFB h col claim pt := by
    rw [Lvm6.KB.FsFB, cubeSumF_full _ hpt]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz64 : z < 64 := Finset.mem_range.mp hz
    rw [Lvm6.KB.spWtB_eq h claim _ hz64, sliceSum_eq_range _ hlen col z, Lvm6.KB.slices_eqFB h col ha hpt z]
  rw [hsum]

/-- **Sponge input end under `FROB6`** (replaces `spEndEnd_spec`, reading `[.E 1]` `v_sp`):
splits `c_host = combined + μ * v_sp` and establishes the `BitClaim` on `W.qk q` at `point_{<12} ++ pt`. -/
noncomputable def spEndEndFrob_spec [Finite β] (hst : Stable C)
    (W : Lvm6.K.RideP.WitR β) (cl : KClaim E2) (hd : Lvm6.KB.ClaimShapeG Lvm6.K.RideP.hS 2 cl)
    (pt : List E2) (hpt : pt.length = 8) (Wf : β → E2) (μ c : E2) (A : β → Prop) :
    Spec (spEndFrobDrv cl pt >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = Wf q + μ * Lvm6.KB.FsFB Lvm6.K.RideP.hS (W.qk q) cl pt ∧ A q))
      (fun res hist ↦ res.2.ϱ = pt ∧ res.2.pt = cl.point.take Lvm6.K.RideP.hS ++ pt ∧
        res.2.om.length = 64 ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧
          (sliceB res.2.pt (fun z ↦ res.2.om.getD z 0) res.2.v).Holds (Lvm6.K.RideP.hS + 8) (W.qk q) ∧
          A q) hist)
      εS 0 0 := by
  refine Spec.congr (p := e2Read >>= fun v ↦
      pure (c + μ * v, ⟨pt, cl.point.take Lvm6.K.RideP.hS ++ pt,
        (List.range 64).map fun z ↦ Lvm6.KB.spWtB (cl.point.drop Lvm6.K.RideP.hS) cl.weights pt z, v⟩))
    (by simp only [spEndFrobDrv, bind_assoc, pure_bind]) ?_
  refine (e2ReadSpec (T := 0) hst _ zero_le).bind' fun v ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × EndFrobOut) hist ↦
      res.2.ϱ = pt ∧ res.2.pt = cl.point.take Lvm6.K.RideP.hS ++ pt ∧ res.2.om.length = 64 ∧
        Doomed C (fun q ↦ res.1 = Wf q ∧
          (sliceB res.2.pt (fun z ↦ res.2.om.getD z 0) res.2.v).Holds (Lvm6.K.RideP.hS + 8) (W.qk q) ∧
          A q) hist)
    (c + μ * v, ⟨pt, cl.point.take Lvm6.K.RideP.hS ++ pt,
      (List.range 64).map fun z ↦ Lvm6.KB.spWtB (cl.point.drop Lvm6.K.RideP.hS) cl.weights pt z, v⟩)).mono
    (fun _ hp ↦ ⟨rfl, rfl, by simp, Doomed.mono hp fun q ⟨hc, hbc, hA⟩ ↦ ⟨by
      have hbc' : (sliceB (cl.point.take Lvm6.K.RideP.hS ++ pt)
          (fun z ↦ Lvm6.KB.spWtB (cl.point.drop Lvm6.K.RideP.hS) cl.weights pt z) v).Holds
          (Lvm6.K.RideP.hS + 8) (W.qk q) := by
        rw [sliceB_holds_iff] at hbc ⊢
        refine Eq.trans (Finset.sum_congr rfl fun z hz ↦ ?_) hbc
        have hz64 : z < 64 := Finset.mem_range.mp hz
        simp [List.getD_eq_getElem?_getD, hz64]
      have hv := (final_sp_frob_iff (W.qk q) cl hd hpt v).mp hbc'
      rw [hv, ← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero], hA⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

#print axioms treeEndFrobOt_har
#print axioms treeEndFrobGK_har
#print axioms spEndFrobEndG_runs
#print axioms treeEndFrob6_spec
#print axioms spEndEndFrob_spec

end Soundness

end Lvm6.QRideFrob6
