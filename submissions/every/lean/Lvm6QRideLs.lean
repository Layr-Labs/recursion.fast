-- New for M-c5 (C7 stage 2, package 5): the host layer gadget with riders (G6 per layer, the claim's weights
-- dispatched as `layer6G` does) and the host layers chained, generic over the riders' driver.
import Lvm6QRideL

/-!
# The host layers with riders (G6)

* **`layerRG`**: `layer6G`'s dispatch on the carried weights (`first` lane table on layer 0, `lt` afterwards) around
  `layBodyR`. **`layerRG_runs`** re-executes `RideP.layerR`.
* **`laysRG`**: the layers `Ls`, each `layEnd (hostItemsR P κ L)` lanes after the last. **`laysRG_runs`**
  re-executes `RideP.layersR` (the plain claim entering a layer is `claimV M claim`: `ClaimRep` is functional).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Q1 (iotaPos)
open Lvm6 (Item rep rnd)

variable {σ τ : Type} {c : Ctx} {M : Mem}

/-- The claim the cells stand for. -/
def claimV (M : Mem) (o : ClaimC) : KClaim E2 :=
  ⟨ev2 M o.value, o.mu.map (ev2 M), o.point.map (ev2 M), wOf M o.w⟩

theorem claimRep_V (M : Mem) (o : ClaimC) : ClaimRep M o (claimV M o) := ⟨rfl, rfl, rfl, rfl⟩

theorem claimRep_eq {o : ClaimC} {cl : KClaim E2} (h : ClaimRep M o cl) : cl = claimV M o := by
  cases cl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The host layer on the two kinds of carried weights. -/
def layWR (DG : DriverG τ) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2)
    (stC : StC τ) : WRep → BM (ClaimC × StC τ)
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBodyR DG P κ L q claim gate z one fs (firstDotG z one B) stC
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyR DG P κ L q claim gate z one fs (ltDotG z one B (pos.take 6)) stC
    else failG claim one gate >>= fun cl ↦ pure (cl, stC)
  | .ot _ _ => failG claim one gate >>= fun cl ↦ pure (cl, stC)

/-- **The host layer gadget with riders** (G6 per layer). -/
def layerRG (DG : DriverG τ) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (gate : Cell) (stC : StC τ) :
    BM (ClaimC × StC τ) :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWR DG P κ L q claim gate z one stC claim.w

/-- A carried claim of either kind (`first` on layer 0, `lt` with 11 position cells afterwards). -/
abbrev WOk (w : WRep) : Prop := LtS w ∨ ∃ rl, w = .first rl

section Layers

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **G6 per layer: the host layer gadget re-executes `layerR`.** -/
theorem layerRG_runs (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (P : List Ride.Stretch) (κ L : ℕ) (hL : L < 24) (q : ℕ)
    (claim : ClaimC) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (hw : WOk claim.w) (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layerRG DG P κ L q claim gate stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ LtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (RideP.hostItemsR P κ L) q) (RideP.layerR D P κ L cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  unfold layerRG
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw' := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    simp only [hcw, wOf] at hw'
    simp only [layWR]
    refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
      hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
    refine layBodyR_runs D DG DR (hStart z hz) hEnd P κ L hL q claim hg hpt cl hrep hz hone fs ?_ _
      (fun lp hlp ↦ hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_) stC hdc
    · rw [hfs, ← hw', firstW_eq]
    · rw [hd, ← hw', firstW_eq]
  | lt pos β =>
    simp only [hcw, wOf] at hw'
    simp only [layWR]
    split_ifs with hl
    · have hW : cl.weights = linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw', batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBodyR_runs D DG DR (hStart z hz) hEnd P κ L hL q claim hg hpt cl hrep hz hone fs ?_ _
        (fun lp hlp ↦ hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_) stC hdc
      · rw [hfs, hW, List.map_take]
      · rw [hd, hW, List.map_take]
    · exfalso
      rcases hw with ⟨pos', β', hpw, hpl⟩ | ⟨rl, hrl⟩
      · rw [hcw] at hpw
        cases hpw
        exact hl hpl
      · rw [hcw] at hrl
        cases hrl
  | ot a B =>
    exfalso
    rcases hw with ⟨pos', β', hpw, -⟩ | ⟨rl, hrl⟩
    · rw [hcw] at hpw
      cases hpw
    · rw [hcw] at hrl
      cases hrl

/-- **The host layers `Ls`** from lane `q`. -/
def laysRG (DG : DriverG τ) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → ℕ → ClaimC → StC τ → Cell → BM (ClaimC × StC τ)
  | [], _, claim, stC, _ => pure (claim, stC)
  | L :: Ls, q, claim, stC, gate => layerRG DG P κ L q claim gate stC >>= fun o ↦
      laysRG DG P κ Ls (layEnd (RideP.hostItemsR P κ L) q) o.1 o.2 gate

/-- **G6: the host layers gadget re-executes `layersR`.** -/
theorem laysRG_runs (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (P : List Ride.Stretch) (κ : ℕ) (hg : gate.val M = 1) :
    ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimC) (stC : StC τ), (∀ L ∈ Ls, L < 24) →
      claim.point.length = κ - 4 → WOk claim.w → DC M stC.d →
      HsA c M (laysRG DG P κ Ls q claim stC gate) fun o ↦
        DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ WOk o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
          Runs M (layItems (Ls.flatMap (RideP.hostItemsR P κ)) q) (RideP.layersR D P κ Ls (claimV M claim) st)
            (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2))
  | [], _, claim, stC, _, hpt, hw, hdc =>
    hsA_pure ⟨hdc, hpt, hw, fun _ _ hst ↦ runs_pure ⟨claimRep_V M claim, hst⟩⟩
  | L :: Ls, q, claim, stC, hs, hpt, hw, hdc => by
    simp only [laysRG]
    refine hsA_bind (layerRG_runs D DG DR hStart hEnd P κ L (hs L (by simp)) q claim hg hpt _
      (claimRep_V M claim) hw stC hdc) fun o ho ↦
      hsA_mono (laysRG_runs hStart hEnd P κ hg Ls _ o.1 o.2 (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
        ho.2.1 (Or.inl ho.2.2.1) ho.1) fun o2 ho2 ↦ ⟨ho2.1, ho2.2.1, ho2.2.2.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append]
    simp only [RideP.layersR]
    refine runs_bind (ho.2.2.2 hok st hst) fun res hres ↦ ?_
    beta_reduce
    rw [claimRep_eq hres.1]
    exact ho2.2.2.2 hok res.2 hres.2

end Layers

end Lvm6.QR

#print axioms Lvm6.QR.joinsG_har
#print axioms Lvm6.QR.endsG_runs
#print axioms Lvm6.QR.roundsG_runs
#print axioms Lvm6.QR.layBodyR_runs
#print axioms Lvm6.QR.layerRG_runs
#print axioms Lvm6.QR.laysRG_runs
