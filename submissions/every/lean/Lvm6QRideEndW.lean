-- New for M-c5b (C7 stage 2, package 5): the wiring's end with A23 (the accumulator-deferred form), the circuit
-- driver `drvG` and its end and start statements (`EndHyp`, `StartHyp`) for the real driver `drv Ti pw acc`.
import Lvm6QRideEnd
import Lvm6QDCompose

/-!
# The wiring's end and the circuit driver

* **`wireEndG`**: `vs` at `a`, `rv` at `a + 8`; `endF = wGE γ vs·(Σ rv + virt(r_y))` (`wire6`'s final check, not
  asserted: it is returned to the host), then today's `qacc6` on A23 at `a + 16` with `r_x ‖ r_y`. The state records
  `wired` and `accRxy`. Static check: the end runs at the expected lane `aw` (`aAccR`'s source) with `|r_x| = 20`,
  `|r_y| = 21`.
* **`DCw`**: the circuit invariant of the accumulator deferral (GADGETS.md, "changed by M-c5"): once wired, the
  child's `accOut` on the stream lanes at `aw + 16` and the recorded `r_x ‖ r_y` cells is the node's `accIn`.
* **`wireEndG_hyp`**: `DCw` of the output, and under `Φ_Q(own) = ownY` the end program runs (`accProgE` included).
* **`drvG`**, **`drvG_end`** (`EndHyp` for `drv Ti pw acc`), **`drvG_start`** (`StartHyp`).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Typed (xVars yVars)
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-- The wiring's matrix values' cells. -/
def vsW (a : ℕ) : List C2 := (List.range 4).map fun i ↦ ld2 (a + 2 * i)

/-- The wiring's region values' cells. -/
def rvW (a : ℕ) : List C2 := (List.range 4).map fun i ↦ ld2 (a + 2 * 4 + 2 * i)

/-- **The wiring's end with A23** (expected lane `aw`). -/
def wireEndG (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ)
    (z one : C2) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  if a = aw ∧ dC.rx.length = xVars ∧ ptC.length = yVars then
    g2Mul dC.γ dC.γ z >>= fun γ2 ↦
    g2Add ((vsW a).getD 2 z) ((vsW a).getD 3 z) >>= fun sDW ↦
    g2Mul dC.γ ((vsW a).getD 1 z) ((vsW a).getD 0 z) >>= fun t2 ↦
    g2Mul γ2 sDW t2 >>= fun wg ↦ g2Sum z (rvW a) >>= fun srv ↦
    QD.g2Sel z one (ptC.drop 10) (QD.pubBase Ti / 2 ^ 10) >>= fun sel ↦
    QD.pubDot6 z one (ptC.take 10) (fun j ↦ pubC (QD.pubBase Ti + j)) >>= fun pd ↦ g2Mul sel pd z >>= fun pv ↦
    QD.onesSum6 z one ptC (QD.onesOf Ti) >>= fun ones ↦ g2Add pv ones >>= fun virt ↦
    g2Add srv virt >>= fun zt ↦ g2Mul wg zt z >>= fun m ↦
    QD.qacc6 Ti.Q Ti.lay ain yIn (dC.rx ++ ptC) (vsW a) own ownY (a + 2 * 4 + 2 * 4) gate >>= fun _ ↦
    pure (m, { dC with ry := ptC, vs := vsW a, rv := rvW a, wired := true, accRxy := dC.rx ++ ptC })
  else failE (z, dC) one gate

/-- **The accumulator deferral's circuit invariant** (A23 at `aw + 16`). -/
def DCw (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ) (M : Mem) (dC : RStC) : Prop :=
  dC.wired = true →
    QD.accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aw + 16) 2) (dC.accRxy.map (ev2 M))
        (scal M (aw + 16 + 20) (Ty.phiVarsE + 1)) (ev2 M (ld2 (aw + 16 + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
      (own.map (ev2 M), ev2 M ownY)

theorem dcw_init {ain : List C2} {yIn : C2} {own : List C2} {ownY : C2} {aw : ℕ} {dC : RStC}
    (h : dC.wired = false) : DCw ain yIn own ownY aw M dC := fun h' ↦ by rw [h] at h'; cases h'

theorem keeps_DCw {ain : List C2} {yIn : C2} {own : List C2} {ownY : C2} {aw : ℕ} {dC o : RStC}
    (hk : Keeps dC o) (h : DCw ain yIn own ownY aw M dC) : DCw ain yIn own ownY aw M o := by
  unfold DCw at *
  rw [hk.1, hk.2]
  exact h

/-- **The wiring's end** in `EndHyp`'s form (GADGETS.md's `wireEndG_har`, accumulator-deferred). -/
theorem wireEndG_hyp (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (pubC : ℕ → Cell) (ain : List C2)
    (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (aw : ℕ) {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) {gate : Cell} (hg : gate.val M = 1)
    (ptC : List C2) (dC : RStC) (a : ℕ) :
    HsA c M (wireEndG Ti pubC ain yIn own ownY aw z one ptC dC a gate) fun o ↦
      DCw ain yIn own ownY aw M o.2 ∧
      (Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY → ∀ d, RStRep M dC d →
        Runs M (layItems (RideP.endItems .wire) a)
          (RideP.drvEnd Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn) .wire (ptC.map (ev2 M)) d)
          (fun res ↦ ev2 M o.1 = res.1 ∧ RStRep M o.2 res.2)) := by
  unfold wireEndG
  split_ifs with h
  swap
  · exact hsA_failE hone0 hg
  obtain ⟨ha, hrx, hpl⟩ := h
  have hz := ev2_zero (M := M) hz0
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun γ2 hγ2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun sDW hsDW ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t2 ht2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg hwg ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum _ _)) fun srv hsrv ↦ ?_
  refine hsA_bind (hsA_of_hs (QD.hs_g2Sel hz0 hone0 _ _)) fun sel hsel ↦ ?_
  refine hsA_bind (hsA_of_hs (QD.hs_pubDot6 hz0 hone0 _ (by simp [hpl, yVars]) _)) fun pd hpd ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (QD.hs_onesSum6 hz0 hone0 _ _)) fun ones hones ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun virt hvirt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun zt hzt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun m hm ↦ ?_
  refine hsA_bind (QD.qacc6_har Ti.Q Ti.lay ain yIn (dC.rx ++ ptC) (vsW a) own ownY hain
    (by simp [hrx, hpl]) (by simp [vsW]) hown (a + 2 * 4 + 2 * 4) gate c M hg) fun _ hA ↦ hsA_pure ⟨?_, ?_⟩
  · have e : aw + 16 = a + 2 * 4 + 2 * 4 := by omega
    intro _
    rw [e]
    exact hA.1
  · intro hP d hd
    obtain ⟨rfl, hwk⟩ := hd
    have hvirt' : ev2 M virt = Ty.virtE Ti (fun y ↦ ((pubC y).val M).c₀) (ptC.map (ev2 M)) := by
      rw [QD.virt_eq hok hlay _ _ (by simp [hpl]), ev2_add hvirt, ev2_mul hpv, hz, add_zero, hsel,
        hpd, hones, ← List.map_drop, ← List.map_take]
    have hfin : ev2 M m = Ty.wGE (ev2 M dC.γ) ((vsW a).map (ev2 M)) *
        (sumF ((rvW a).map (ev2 M)) + Ty.virtE Ti (fun y ↦ ((pubC y).val M).c₀) (ptC.map (ev2 M))) := by
      rw [ev2_mul hm, hz, add_zero, ev2_add hzt, hvirt', ev2_mul hwg, ev2_mul ht2, ev2_add hsDW,
        ev2_mul hγ2, hz]
      congr 1
      · simp only [vsW, show List.range 4 = [0, 1, 2, 3] from rfl, Ty.wGE, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ]
        ring
      · congr 1
        simp only [ev2, hsrv, hz0, zero_add, sumF, QD.toE2_sum, List.map_map]
        rw [List.sum_eq_foldl]; rfl
    have hl : layItems (RideP.endItems .wire) a = (List.range 4).map (fun i ↦ LEv.e (a + 2 * i)) ++
        ((List.range 4).map (fun i ↦ LEv.e (a + 2 * 4 + 2 * i)) ++ layItems QD.accItems (a + 2 * 4 + 2 * 4)) := by
      rw [show RideP.endItems .wire = [.E 4] ++ ([.E 4] ++ QD.accItems) by decide, layItems_append,
        layItems_append]
      rfl
    have h1 : (vsW a).map (ev2 M) = scal M a 4 := by simp only [vsW, List.map_map]; rfl
    have h2 : (rvW a).map (ev2 M) = scal M (a + 2 * 4) 4 := by simp only [rvW, List.map_map]; rfl
    have hA' : Runs M (layItems QD.accItems (a + 2 * 4 + 2 * 4)) (Ty.accProgE Ti.Q Ti.lay (ev2 M yIn)
        (ain.map (ev2 M)) (dC.rx.map (ev2 M) ++ ptC.map (ev2 M)) (scal M a 4)) (fun _ ↦ True) := by
      rw [← List.map_append, ← h1]
      exact fun hpw evs he ↦ ⟨(), hA.2 hP hpw evs he, trivial⟩
    rw [hl]
    simp only [RideP.drvEnd]
    refine runs_bind' rfl (runs_e2Reads M 4 a) fun vs hvs ↦ ?_
    refine runs_bind' rfl (runs_e2Reads M 4 (a + 2 * 4)) fun rv hrv ↦ ?_
    subst hvs hrv
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hA' fun _ _ ↦ runs_pure ⟨?_, ?_, hwk⟩
    · dsimp only
      rw [hfin, h1, h2] <;> rfl
    · show RStV M _ = _
      simp only [RStV, h1, h2]

/-! ## The circuit driver -/

/-- **The end gadgets** dispatched on the rider. -/
def endRG (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ)
    (z one : C2) (r : Ride.Rider) (ptC : List C2) (dC : RStC) (a : ℕ) (gate : Cell) : BM (C2 × RStC) :=
  match r with
  | .zc => zcEndG z one ptC dC a
  | .wire => wireEndG Ti pubC ain yIn own ownY aw z one ptC dC a gate
  | .spL0 => spLEndG z one ptC dC a gate
  | .spL1 => spLEndG z one ptC dC a gate
  | .spL2 => spLEndG z one ptC dC a gate
  | .spL3 => spLEndG z one ptC dC a gate
  | .spL4 => spLEndG z one ptC dC a gate
  | .spL5 => spLEndG z one ptC dC a gate
  | .spEnd => spEndEndG z one ptC dC a gate
  | .spOut => spOutEndG z one ptC dC a gate
  | .link => linkEndG z one ptC dC a gate

/-- **The circuit side of `drv Ti pw acc`** (`z`, `one`: a zero and a one cell; `aw`: the wiring end's lane). -/
def drvG (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (aw : ℕ)
    (z one : C2) : DriverG RStC :=
  ⟨fun r dC _ ↦ startRG z one r dC, endRG Ti pubC ain yIn own ownY aw z one⟩

/-- **`EndHyp` for the real driver**: every rider's end gadget. -/
theorem drvG_end (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (pubC : ℕ → Cell) (ain : List C2)
    (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (aw : ℕ) {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) {gate : Cell} (hg : gate.val M = 1) :
    EndHyp (RideP.drv Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
      (drvG Ti pubC ain yIn own ownY aw z one) RStRep c M (Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
      (DCw ain yIn own ownY aw) gate := by
  intro r ptC dC a hdc
  cases r with
  | zc =>
    show HsA c M (zcEndG z one ptC dC a) _
    refine hsA_of_hs (hs_mono (zcEndG_runs hz0 hone0 Ti (fun y ↦ ((pubC y).val M).c₀)
      (ain.map (ev2 M), ev2 M yIn) ptC dC a) ?_)
    exact fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | wire => exact wireEndG_hyp Ti hok hlay pubC ain yIn own ownY hain hown aw hz0 hone0 hg ptC dC a
  | spL0 => exact hsA_mono (spLEndG_runs hz0 hone0 hg ptC dC a) fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spL1 => exact hsA_mono (spLEndG_runs hz0 hone0 hg ptC dC a) fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spL2 => exact hsA_mono (spLEndG_runs hz0 hone0 hg ptC dC a) fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spL3 => exact hsA_mono (spLEndG_runs hz0 hone0 hg ptC dC a) fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spL4 => exact hsA_mono (spLEndG_runs hz0 hone0 hg ptC dC a) fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spL5 => exact hsA_mono (spLEndG_runs hz0 hone0 hg ptC dC a) fun o h ↦ ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spEnd => exact hsA_mono (spEndEndG_runs hz0 hone0 Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn) hg ptC dC a) fun o h ↦
      ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | spOut => exact hsA_mono (spOutEndG_runs hz0 hone0 Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn) hg ptC dC a) fun o h ↦
      ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩
  | link => exact hsA_mono (linkEndG_runs hz0 hone0 Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn) hg ptC dC a) fun o h ↦
      ⟨keeps_DCw h.1 hdc, fun _ ↦ h.2⟩

/-- **`StartHyp` for the real driver** (any zero cell `z'` is passed; the gadgets use their own). -/
theorem drvG_start (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (aw : ℕ) {z one : C2} (hz0 : z.val M = 0) (hone0 : one.val M = 1) (z' : C2) :
    StartHyp (RideP.drv Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
      (drvG Ti pubC ain yIn own ownY aw z one) RStRep c M z' :=
  fun r dC d hd ↦ hs_startRG hz0 hone0 r dC d hd

end Lvm6.QR

#print axioms Lvm6.QR.drvG_end
#print axioms Lvm6.QR.drvG_start
#print axioms Lvm6.QR.hs_eqPreG
#print axioms Lvm6.QR.wireEndG_hyp
