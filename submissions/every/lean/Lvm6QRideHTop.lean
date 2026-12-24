-- New for M-f4d (fold F4, step 2): the top statement of the tree gadget by host-layer kind, and the riders'
-- end-cell shapes through layers of both kinds (side module; today's `rideG`, `rideHar` and the shape lemmas of
-- `Lvm6QRideShape` are untouched).
import Lvm6QRideHInst
import Lvm6QRideShape

/-!
# G6 by kind: `rideGK kd P` re-executes `rideProgK kd P`

* **`RideHarStmtK kd P`**: today's top statement `RideHarStmt'` with the items `treeItemsRK kd P`, the program
  `rideProgK kd P` and the accumulator lane `aWireK kd P a + 16`; **`rideHarStmtK_kdK`**: at today's kinds and
  placement it is `RideHarStmt'`.
* **`rideHarK`**: `RideHarStmtK kd P (rideGK kd P)` for any kinds with layer 0 of kind `K`, no `K` layer after an
  `H` layer and every `H` layer's host rounds of count 3 or 4. **`rideHar_kdH`**: at `kdH`, `PH`.
* **`hsA_laysRGK_prog`** (through `roundGN`, `roundsGN`, `layBodyRH`, `layWRH`, `layerRGH`, `layerRGK`) and
  **`hsA_laysRGK_drv`**: the riders' end cells after the host layers by kind (the sponge input end's, the link's
  and the wiring's), with the static fact `laysRK` checked at `kdH`, `PH` (`hsA_laysRGK_drv_kdH`).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Typed (xVars yVars)
open Lvm6 (Item rep rnd)

variable {τ : Type} {c : Ctx} {M : Mem}

/-! ## The statement by kind -/

/-- **A23's first lane** at the kinds `kd`, placement `P`. -/
abbrev aAccRK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (a : ℕ) : ℕ := aWireK kd P a + 16

/-- **G6 by kind**: `RideHarStmt'` with the items and program of the kinds `kd`, placement `P`. -/
def RideHarStmtK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch)
    (G : Ty.TInst6 → (ℕ → Cell) → List C2 → C2 → List C2 → C2 → ℕ → Cell → BM RideOutC) : Prop :=
  ∀ (Ti : Ty.TInst6), Ti.Ok → QD.TyLayOk Ti → ∀ (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2), ain.length = Ty.phiVarsE → own.length = Ty.phiVarsE →
    ∀ (a : ℕ) (gate : Cell) (c : Ctx) (M : Mem), gate.val M = 1 →
      HsA c M (G Ti pubC ain yIn own ownY a gate) fun o ↦
        QD.accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aAccRK kd P a) 2) (o.rxy.map (ev2 M))
            (scal M (aAccRK kd P a + 20) (Ty.phiVarsE + 1))
            (ev2 M (ld2 (aAccRK kd P a + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
          (own.map (ev2 M), ev2 M ownY) ∧
        (Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
          Runs M (layItems (RideP.treeItemsRK kd P 18 (Ride.itemsOf RideP.preE)) a)
            (RideP.rideProgK kd P Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn) 18)
            (RideRep Ti M o))

/-- At today's kinds and placement the statement by kind is today's. -/
theorem rideHarStmtK_kdK (G : Ty.TInst6 → (ℕ → Cell) → List C2 → C2 → List C2 → C2 → ℕ → Cell → BM RideOutC) :
    RideHarStmtK Ride.kdK Ride.P2 G ↔ RideHarStmt' G := by
  simp only [RideHarStmtK, RideHarStmt', aAccRK, aAccR, aWireK_kdK, RideP.treeItemsRK_kdK]

theorem treeItemsRK_split (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) (pre : List Item) :
    RideP.treeItemsRK kd P κ pre =
      headItems κ ++ (pre ++ ((List.range 24).flatMap (RideP.hostItemsRK kd P κ) ++ treeEndItems)) := by
  unfold RideP.treeItemsRK headItems treeEndItems
  rfl

theorem rideProgK_split (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK)
    (acc : List E2 × E2) :
    RideP.rideProgK kd P Ti pw acc 18 = treeHeadProg 18 >>= fun v ↦ RideP.drvPre >>= fun d ↦
      layersRKW kd (RideP.drv Ti pw acc) P 18 (List.range 24)
        (firstClaimT (v.2.2.2.1 :: v.2.1) (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1))
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= fun r ↦ treeEnd6 18 r.1 >>= fun en ↦
      pure ((⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1, ⟨v.2.2.2.2.2, r.1⟩, en⟩ :
          Lvm6.K.TreeOut),
        SP.spS (RideP.spOutOf r.2.d) (RideP.linkOf r.2.d), Ty.claimsOnStack (Ty.typedClaimsE Ti r.2.d.ry r.2.d.rv)) := by
  simp only [layersRKW_eq]
  (try simp only [RideP.rideProgK, RideP.treeProgRK, treeHeadProg, bind_assoc, pure_bind]) <;> rfl

/-- The static test of the carried weights after an `H` layer gives `OtS`. -/
theorem otS_of_endB : ∀ {w : WRep}, endB .H w = true → OtS w
  | .ot a B, h => ⟨a, B, rfl, by simpa [endB] using h⟩
  | .lt _ _, h => by simp [endB] at h
  | .first _, h => by simp [endB] at h

/-- **The input end by the kind of the last layer re-executes `treeEnd6`** where the static test passes. -/
theorem treeEndK_har (k : Ride.LKind) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = 18 - 4) (hb : endB k claim.w = true) :
    HsA c M (treeEndK k 18 q claim gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 18 (claimV M claim))
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  cases k with
  | K =>
    have hlt := ltS_of_ltB (w := claim.w) hb
    exact En.treeEnd_har 18 (by norm_num) q claim gate c M hg hpt hlt _ (claimRep_V M claim)
  | H => exact En.treeEndGK_har q claim gate hg (Or.inr (otS_of_endB hb)) _ (claimRep_V M claim)

/-- **G6 by kind: the top gadget by kind re-executes `rideProgK`** (accumulator-deferred), for kinds with layer 0
of kind `K`, no `K` after an `H`, and every `H` layer's host rounds of count 3 or 4. -/
theorem rideHarK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (hk0 : kd 0 = .K)
    (hko : KindsOk kd (List.range 24))
    (hcnt : ∀ L ∈ List.range 24, kd L = .H → ∀ h ∈ List.range 9,
      RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4) :
    RideHarStmtK kd P (rideGK kd P) := by
  intro Ti hok hlay pubC ain yIn own ownY hain hown a gate c M hg
  unfold rideGK
  refine hsA_bind (hsA_of_hs (hs_and' (treeHead_runs (c := c) (M := M) 18 a) (treeHeadG_len 18 a)))
    fun hd hhd ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hsA_bind (hsA_of_hs (preG_runs (c := c) (M := M) _ hz)) fun d0 hd0 ↦ ?_
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = 18 - 4 := by
    simp [claim0, hhd.2]
  have hpre : PreL kd (List.range 24) (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).w := by
    obtain ⟨Ls, hLs⟩ : ∃ Ls, List.range 24 = 0 :: Ls := ⟨_, rfl⟩
    rw [hLs]
    show PreW (kd 0) _
    rw [hk0]
    exact Or.inr ⟨_, rfl⟩
  refine hsA_bind (laysRGK_runs (RideP.drv Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
    (drvG Ti pubC ain yIn own ownY (aWireK kd P a) z one) RStRep
    (fun z' _ ↦ drvG_start Ti pubC ain yIn own ownY (aWireK kd P a) hz hone z')
    (drvG_end Ti hok hlay pubC ain yIn own ownY hain hown (aWireK kd P a) hz hone hg) kd P 18 hg
    (List.range 24) _ (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩
    (fun L hL ↦ List.mem_range.1 hL) hcnt hko hpt0 hpre (dcw_init hd0.1)) fun o ho ↦ ?_
  try dsimp only
  by_cases hif : o.2.d.wired = true ∧ endB (kd 23) o.1.w = true
  · rw [if_pos hif]
    refine hsA_bind (treeEndK_har (kd 23) _ o.1 gate hg ho.2.1 hif.2) fun en hen ↦
      hsA_pure ⟨ho.1 hif.1, fun hOk ↦ ?_⟩
    rw [treeItemsRK_split, layItems_append, layItems_append, layItems_append, rideProgK_split]
    refine runs_bind (runs_and hhd.1 (runs_treeHead M 18 a)) fun v hv ↦ runs_bind hd0.2 fun d hdd ↦ ?_
    obtain ⟨⟨hδ, hρ, hdd', hu, -, hrl, -, hmu, hval⟩, -⟩ := hv
    have hrep0 := claim0_rep (M := M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
      (by rw [hmu, List.map_cons, hu, hρ, hrl]) (by rw [hval, List.map_cons, hu, hρ, hrl])
    rw [List.map_cons, hu, hρ, hrl] at hrep0
    rw [claimRep_eq hrep0]
    refine runs_bind (ho.2.2 hOk (⟨d, fun _ ↦ [], fun _ ↦ 0⟩ : RideP.St RideP.RSt)
      ⟨hdd, fun _ ↦ rfl, fun _ ↦ ev2_zero hz⟩) fun res hres ↦ ?_
    rw [claimRep_eq hres.1]
    refine runs_bind' (List.append_nil _).symm hen fun e he ↦ runs_pure
      ⟨⟨hδ, hρ, hdd', hu, he.2.1, he.2.2⟩, ?_, ?_⟩
    · show _ = SP.spS (RideP.spOutOf (RStV M o.2.d)) (RideP.linkOf (RStV M o.2.d))
      rw [hres.2.1.1]
    · show _ = Ty.claimsOnStack (Ty.typedClaimsE Ti (RStV M o.2.d).ry (RStV M o.2.d).rv)
      rw [hres.2.1.1]
  · rw [if_neg hif]
    exact hsA_failE hone hg

theorem kdH_zero : Ride.kdH 0 = .K := rfl

/-- **G6 at the new instance** (`kdH`, `PH`). -/
theorem rideHar_kdH : RideHarStmtK Ride.kdH Ride.PH (rideGK Ride.kdH Ride.PH) :=
  rideHarK Ride.kdH Ride.PH kdH_zero kindsOk_kdH cnt_kdH

/-! ## The riders' end cells through layers of both kinds -/

/-- Rider `r` ends in host layer `L` of the kind `kd L` (`K`: 8 or 11 position rounds; `H`: 9 host rounds). -/
def layR (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (r : Ride.Rider) (L : ℕ) : Bool :=
  match kd L with
  | .K => roundsR P r L (if L = 0 then List.range 8 else List.range 11)
  | .H => roundsR P r L (List.range 9)

/-- Rider `r` ends in one of the host layers `Ls` of the kinds `kd`. -/
def laysRK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (r : Ride.Rider) (Ls : List ℕ) : Bool :=
  Ls.any fun L ↦ layR kd P r L

section ProgK

variable (DG : DriverG τ) (F : τ → Prop) (r : Ride.Rider) {gate : Cell}

/-- **Through one host round of count `n`.** -/
theorem hsA_roundGN_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2) (P : List Ride.Stretch)
    (L h n a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ)
    (hc : F stC.d ∨ endsR r (RideP.endingAt P L h) = true) :
    HsA c M (roundGN DG z P L h n a cC actsC stC gate) fun o ↦ F o.2.2.2.d := by
  unfold roundGN
  exact hsA_bindN fun ja ↦ hsA_bindN fun rc ↦
    hsA_bind (hsA_endsG_prog DG F r hkeep hest z ja.2 _ _ _ (bindPtC P L h rc.1 stC) hc) fun ec hec ↦
      hsA_pure hec

/-- **Through host rounds of counts `cnt`.** -/
theorem hsA_roundsGN_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (z : C2) (P : List Ride.Stretch)
    (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
      (F stC.d ∨ roundsR P r L hs = true) →
      HsA c M (roundsGN DG z P L cnt hs a cC actsC stC gate) fun o ↦ F o.2.2.2.d
  | [], _, _, _, _, h => hsA_pure (h.resolve_right (by simp [roundsR]))
  | h0 :: hs, a, cC, actsC, stC, hc => by
    simp only [roundsGN]
    by_cases h1 : F stC.d ∨ endsR r (RideP.endingAt P L h0) = true
    · exact hsA_bind (hsA_roundGN_prog DG F r hkeep hest z P L h0 (cnt h0) a cC actsC stC h1) fun o ho ↦
        hsA_bind (hsA_roundsGN_prog hkeep hest z P L cnt hs _ _ _ _ (Or.inl ho)) fun res hres ↦ hsA_pure hres
    · have hc1 : ¬ F stC.d := fun h' ↦ h1 (Or.inl h')
      have hc2 : endsR r (RideP.endingAt P L h0) ≠ true := fun h' ↦ h1 (Or.inr h')
      have ht : roundsR P r L hs = true := bor_right (hc.resolve_left hc1) hc2
      exact hsA_bindN fun o ↦
        hsA_bind (hsA_roundsGN_prog hkeep hest z P L cnt hs _ _ _ _ (Or.inr ht)) fun res hres ↦ hsA_pure hres

/-- **Through an `H` layer's body.** -/
theorem hsA_layBodyRH_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (kd : ℕ → Ride.LKind)
    (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (z one : C2) (fs : List C2)
    (lnG : List C2 → BM (List C2)) (stC : StC τ) (hc : F stC.d ∨ roundsR P r L (List.range 9) = true) :
    HsA c M (layBodyRH DG kd P κ L q claim gate z one fs lnG stC) fun o ↦ F o.2.d := by
  dsimp only [layBodyRH]
  iterate 10 refine hsA_bindN fun _ ↦ ?_
  refine hsA_bind (hsA_roundsGN_prog DG F r hkeep hest z P L _ _ _ _ _ stC hc) fun rr hrr ↦ ?_
  iterate 3 refine hsA_bindN fun _ ↦ ?_
  exact hsA_pure hrr

/-- **Through an `H` layer on the carried weights** (`first` and bad lengths fail under the gate). -/
theorem hsA_layWRH_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (kd : ℕ → Ride.LKind)
    (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (z one : C2) (stC : StC τ) (hone : one.val M = 1)
    (hg : gate.val M = 1) (hc : F stC.d ∨ roundsR P r L (List.range 9) = true) :
    ∀ w, HsA c M (layWRH DG kd P κ L q claim gate z one stC w) fun o ↦ F o.2.d
  | .first _ => by
    simp only [layWRH]
    exact hsA_bind (P := fun _ ↦ False) (hsA_failG hone hg) fun _ h ↦ h.elim
  | .lt pos β => by
    simp only [layWRH]
    by_cases hp : pos.length = 11
    · rw [if_pos hp]
      iterate 5 refine hsA_bindN fun _ ↦ ?_
      exact hsA_layBodyRH_prog DG F r hkeep hest kd P κ L q claim z one _ _ stC hc
    · rw [if_neg hp]
      exact hsA_bind (P := fun _ ↦ False) (hsA_failG hone hg) fun _ h ↦ h.elim
  | .ot a B => by
    simp only [layWRH]
    by_cases hp : a.length = 6
    · rw [if_pos hp]
      iterate 3 refine hsA_bindN fun _ ↦ ?_
      exact hsA_layBodyRH_prog DG F r hkeep hest kd P κ L q claim z one _ _ stC hc
    · rw [if_neg hp]
      exact hsA_bind (P := fun _ ↦ False) (hsA_failG hone hg) fun _ h ↦ h.elim

theorem hsA_layerRGH_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (kd : ℕ → Ride.LKind)
    (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (stC : StC τ) (hg : gate.val M = 1)
    (hc : F stC.d ∨ roundsR P r L (List.range 9) = true) :
    HsA c M (layerRGH DG kd P κ L q claim gate stC) fun o ↦ F o.2.d := by
  unfold layerRGH
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  exact hsA_layWRH_prog DG F r hkeep hest kd P κ L q claim z one stC hone hg hc _

/-- **Through a layer of the kind `kd L`.** -/
theorem hsA_layerRGK_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (kd : ℕ → Ride.LKind)
    (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (stC : StC τ) (hg : gate.val M = 1)
    (hc : F stC.d ∨ layR kd P r L = true) :
    HsA c M (layerRGK DG kd P κ L q claim gate stC) fun o ↦ F o.2.d := by
  unfold layerRGK
  unfold layR at hc
  split
  · next hk =>
    rw [hk] at hc
    exact hsA_layerRG_prog DG F r hkeep hest P κ L q claim stC hg hc
  · next hk =>
    rw [hk] at hc
    exact hsA_layerRGH_prog DG F r hkeep hest kd P κ L q claim stC hg hc

/-- **Through the host layers by kind**: `F` holds at the end if it held at the start or `r` ends on the way. -/
theorem hsA_laysRGK_prog (hkeep : ∀ r' ptC dC a, F dC → HsA c M (DG.endG r' ptC dC a gate) fun o ↦ F o.2)
    (hest : ∀ ptC dC a, HsA c M (DG.endG r ptC dC a gate) fun o ↦ F o.2) (kd : ℕ → Ride.LKind)
    (P : List Ride.Stretch) (κ : ℕ) (hg : gate.val M = 1) :
    ∀ (Ls : List ℕ) (q : ℕ) (claim : ClaimC) (stC : StC τ), (F stC.d ∨ laysRK kd P r Ls = true) →
      HsA c M (laysRGK DG kd P κ Ls q claim stC gate) fun o ↦ F o.2.d
  | [], _, _, _, h => hsA_pure (h.resolve_right (by simp [laysRK]))
  | L :: Ls, q, claim, stC, hc => by
    simp only [laysRGK]
    by_cases h1 : F stC.d ∨ layR kd P r L = true
    · exact hsA_bind (hsA_layerRGK_prog DG F r hkeep hest kd P κ L q claim stC hg h1) fun o ho ↦
        hsA_laysRGK_prog hkeep hest kd P κ hg Ls _ o.1 o.2 (Or.inl ho)
    · have hc1 : ¬ F stC.d := fun h' ↦ h1 (Or.inl h')
      have hc2 : layR kd P r L ≠ true := fun h' ↦ h1 (Or.inr h')
      have ht : laysRK kd P r Ls = true := bor_right (hc.resolve_left hc1) hc2
      exact hsA_bindN fun o ↦ hsA_laysRGK_prog hkeep hest kd P κ hg Ls _ o.1 o.2 (Or.inr ht)

end ProgK

section RealK

variable {z one : C2} {gate : Cell}

/-- **The riders' end cells after the host layers by kind** of the real driver: the sponge input end's, the
link's and the wiring's have run where each ends in the schedule (`laysRK`, static). -/
theorem hsA_laysRGK_drv (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (aw : ℕ) (hone : one.val M = 1) (hg : gate.val M = 1) (kd : ℕ → Ride.LKind)
    (P : List Ride.Stretch) (hsp : laysRK kd P .spEnd (List.range 24) = true)
    (hlk : laysRK kd P .link (List.range 24) = true) (hwi : laysRK kd P .wire (List.range 24) = true)
    (q : ℕ) (claim : ClaimC) (stC : StC RStC) :
    HsA c M (laysRGK (drvG Ti pubC ain yIn own ownY aw z one) kd P 18 (List.range 24) q claim stC gate)
      fun o ↦ FSp o.2.d ∧ FLk o.2.d ∧ FWi o.2.d := by
  obtain ⟨k1, k2, k3, -⟩ := drvG_keep (c := c) (M := M) Ti pubC ain yIn own ownY aw hone hg
  exact hsA_and2
    (hsA_laysRGK_prog _ FSp .spEnd k1 (fun ptC dC a ↦ spEnd_est hone hg ptC dC a) kd P 18 hg _ q claim stC
      (Or.inr hsp))
    (hsA_and2
      (hsA_laysRGK_prog _ FLk .link k2 (fun ptC dC a ↦ link_est hone hg ptC dC a) kd P 18 hg _ q claim stC
        (Or.inr hlk))
      (hsA_laysRGK_prog _ FWi .wire k3 (fun ptC dC a ↦ wire_est Ti pubC ain yIn own ownY aw hone hg ptC dC a)
        kd P 18 hg _ q claim stC (Or.inr hwi)))

theorem laysRK_kdH_spEnd : laysRK Ride.kdH Ride.PH .spEnd (List.range 24) = true := by decide +kernel
theorem laysRK_kdH_link : laysRK Ride.kdH Ride.PH .link (List.range 24) = true := by decide +kernel
theorem laysRK_kdH_wire : laysRK Ride.kdH Ride.PH .wire (List.range 24) = true := by decide +kernel

/-- **At `kdH`, `PH`.** -/
theorem hsA_laysRGK_drv_kdH (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (aw : ℕ) (hone : one.val M = 1) (hg : gate.val M = 1) (q : ℕ) (claim : ClaimC)
    (stC : StC RStC) :
    HsA c M (laysRGK (drvG Ti pubC ain yIn own ownY aw z one) Ride.kdH Ride.PH 18 (List.range 24) q claim stC
        gate) fun o ↦ FSp o.2.d ∧ FLk o.2.d ∧ FWi o.2.d :=
  hsA_laysRGK_drv Ti pubC ain yIn own ownY aw hone hg Ride.kdH Ride.PH laysRK_kdH_spEnd laysRK_kdH_link
    laysRK_kdH_wire q claim stC

end RealK

end Lvm6.QR

#print axioms Lvm6.QR.rideHar_kdH
#print axioms Lvm6.QR.rideHarStmtK_kdK
#print axioms Lvm6.QR.hsA_laysRGK_drv_kdH
