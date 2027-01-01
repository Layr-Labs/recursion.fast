/-
  Stage 2D (`EV-HPQ2 + FROB6`): Fast `FE2`/`FK` twin of the complete deployed EV10 stage-2
  verifier (`Lvm6.prog6F (Lvm6.phasesFEV inst)`):
  * `fTreeEndFrob6` (`tw_treeEndFrob6`), `fSpEndFrobDrv` (`tw_spEndFrobDrv`),
  * `drvFEV` (`drvFEV_twin`), `fTreeProgRKFrob` (`tw_treeProgRKFrob`),
  * `fRideProgEVX` / `fRideProgSEVX` (factored region claims `tyStackFX`),
  * `fRest6FEVX` / `fProg6FEVX` / **`FREVX`** / **`FREVX_eq`** (`FREVX = F6FT ... (phasesFEV inst)`).
-/
import Lvm6VTwPQ2
import Lvm6VTwFrob6
import Lvm6VPhiReg
import Lvm6RideTwinD
import Lvm6VTwF
import Lvm6RideFrobEV

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace Lvm6.V.EV

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.KPack Lvm6.K Lvm6.K.RideP Lvm6.K.RideP.EV Lvm6.QK.En.Frob6 Lvm6.QRideFrob6
open Lvm6.AsmFrob6 Lvm6.V Lvm6.V.Frob6
open Finset

/-! ## 1. Fast `EndFrobOut` and fast `treeEndFrob6` / `spEndFrobDrv` -/

/-- Fast `EndFrobOut` in the word field. -/
structure EndFrobOutF where
  ϱ : List FE2
  pt : List FE2
  om : List FE2
  v : FE2

/-- Decoding `EndFrobOutF` to `EndFrobOut`. -/
def EndFrobOutF.dec (o : EndFrobOutF) : EndFrobOut :=
  ⟨o.ϱ.map FE2.toE2, o.pt.map FE2.toE2, o.om.map FE2.toE2, FE2.toE2 o.v⟩

/-- Fast 64-slice tree input-end weights `ml * treeWt rtop ϱtop w ϱs z` using `eqArrB 3` + `m2B`. -/
def treeWtFB (ml rtop ϱtop : FE2) (w : Array FE2) (ϱs : List FE2) : List FE2 :=
  let eq3 := eqArrB 3 ϱs
  let A := m2B (1 + rtop) (1 + ϱtop)
  let B := m2B rtop ϱtop
  let coef := Array.ofFn fun o : Fin 8 => m2B ml (m2B (eq3.getD o.val 0) (A + if o.val < 4 then B else 0))
  (List.range 64).map fun z =>
    ∑ o ∈ range 8, m2B (coef.getD o 0) (shG (fun i => w.getD i 0) o z)

theorem map_treeWtFB (ml rtop ϱtop : FE2) (w : Array FE2) (ϱs : List FE2) :
    (treeWtFB ml rtop ϱtop w ϱs).map FE2.toE2 =
      (List.range 64).map fun z =>
        FE2.toE2 ml * treeWt (FE2.toE2 rtop) (FE2.toE2 ϱtop) (w.toList.map FE2.toE2) (ϱs.map FE2.toE2) z := by
  unfold treeWtFB
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  dsimp only [Function.comp_def]
  rw [treeWt, Finset.mul_sum, toE2_sum]
  refine sum_congr rfl fun o ho => ?_
  have ho8 : o < 8 := mem_range.1 ho
  have hcoef : (Array.ofFn fun o : Fin 8 =>
      m2B ml (m2B ((eqArrB 3 ϱs).getD o.val 0) (m2B (1 + rtop) (1 + ϱtop) + if o.val < 4 then m2B rtop ϱtop else 0))).getD o 0 =
      m2B ml (m2B ((eqArrB 3 ϱs).getD o 0) (m2B (1 + rtop) (1 + ϱtop) + if o < 4 then m2B rtop ϱtop else 0)) := by
    simp [Array.getD_eq_getD_getElem?, ho8]
  rw [m2B_mul, FE2.fe2_mul_eq, hcoef, m2B_mul, m2B_mul, FE2.fe2_mul_eq, FE2.fe2_mul_eq,
    eqArrB_getD ϱs (by omega : o < 2 ^ 3), toE2_eqAtF, FE2.toE2_add, m2B_mul, m2B_mul,
    FE2.fe2_mul_eq, FE2.toE2_add, FE2.toE2_add, FE2.toE2_one]
  have hsh : FE2.toE2 (shG (fun i => w.getD i 0) o z) = shW (w.toList.map FE2.toE2) o z := by
    unfold shG shW
    split_ifs <;> exact toE2_arr_getD w _
  rw [hsh, pwP, pwL, ite_eq_left ho8]
  split_ifs <;> simp [FE2.fe2_mul_eq, FE2.toE2_zero] <;> ring

/-- **Fast `treeEndFrob6 κ`** in the word field (8 sumcheck rounds, zero `E(64)` reads). -/
def fTreeEndFrob6 (κ : ℕ) (c : KClaimF) : VF EndFrobOutF :=
  VF.bind (fSumcheck gC2 (treeV'F κ c) 3 (List.replicate 8 none)) fun lv =>
    let ml := multilinearEvalF c.mu (lv.1.take 4)
    let om := treeWtFB ml (c.point.getD (κ - 5) 0) (lv.1.getD 4 0) c.weights (lv.1.drop 5)
    VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take (κ - 5) ++ lv.1.drop 4 ++ [0], om, lv.2⟩

theorem tw_treeEndFrob6 (κ : ℕ) (c : KClaimF) :
    TwinF EndFrobOutF.dec (treeEndFrob6 κ c.dec) (fTreeEndFrob6 κ c) := by
  unfold treeEndFrob6 fTreeEndFrob6
  rw [← toE2_treeV'F]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 _) fun lv => tw_pure ?_
  simp only [EndFrobOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take, List.map_drop,
    List.map_cons, List.map_nil, toE2_zero', toE2_multilinearEvalF, toE2_getD, map_treeWtFB]

/-- Fast 64-slice sponge input-end weights `spWtB rseg w ϱs z` using `eqArrB 2` + `eqArrB 8` + `m2B`. -/
def spWtBFB (rseg : List FE2) (w : Array FE2) (ϱs : List FE2) : List FE2 :=
  let aSeg := eqArrB 2 rseg
  let aSlot := eqArrB 8 ϱs
  let wL := Array.ofFn fun l : Fin 25 =>
    ∑ m ∈ range 4, m2B (aSeg.getD m 0) (aSlot.getD (25 * m + l.val) 0)
  (List.range 64).map fun z =>
    ∑ l ∈ range 25, m2B (wL.getD l 0) (w.getD (64 * l + z) 0)

theorem map_spWtBFB (rseg : List FE2) (w : Array FE2) (ϱs : List FE2) :
    (spWtBFB rseg w ϱs).map FE2.toE2 =
      (List.range 64).map fun z =>
        Lvm6.KB.spWtB (rseg.map FE2.toE2) (w.toList.map FE2.toE2) (ϱs.map FE2.toE2) z := by
  unfold spWtBFB
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  dsimp only [Function.comp_def]
  rw [Lvm6.KB.spWtB, toE2_sum]
  have h1 : ∀ l ∈ range 25,
      FE2.toE2 (m2B ((Array.ofFn fun l : Fin 25 =>
          ∑ m ∈ range 4, m2B ((eqArrB 2 rseg).getD m 0) ((eqArrB 8 ϱs).getD (25 * m + l.val) 0)).getD l 0)
          (w.getD (64 * l + z) 0)) =
        ∑ m ∈ range 4, eqAtF (rseg.map FE2.toE2) m *
          (eqAtF (ϱs.map FE2.toE2) (25 * m + l) * (w.toList.map FE2.toE2).getD (64 * l + z) 0) := by
    intro l hl
    have hl25 : l < 25 := mem_range.1 hl
    have hwL : (Array.ofFn fun l : Fin 25 =>
        ∑ m ∈ range 4, m2B ((eqArrB 2 rseg).getD m 0) ((eqArrB 8 ϱs).getD (25 * m + l.val) 0)).getD l 0 =
        ∑ m ∈ range 4, m2B ((eqArrB 2 rseg).getD m 0) ((eqArrB 8 ϱs).getD (25 * m + l) 0) := by
      simp [Array.getD_eq_getD_getElem?, hl25]
    rw [m2B_mul, FE2.fe2_mul_eq, hwL, toE2_sum, Finset.sum_mul, toE2_arr_getD]
    refine sum_congr rfl fun m hm => ?_
    have hm4 : m < 4 := mem_range.1 hm
    rw [m2B_mul, FE2.fe2_mul_eq, eqArrB_getD rseg (by omega : m < 2 ^ 2),
      eqArrB_getD ϱs (by omega : 25 * m + l < 2 ^ 8), toE2_eqAtF, toE2_eqAtF, mul_assoc]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun m _ => by rw [Finset.mul_sum]

/-- **Fast `spEndFrobDrv`** (reads 1 scalar `v`, computes 64 slice weights via `spWtBFB`). -/
def fSpEndFrobDrv (cl : KClaimF) (pt : List FE2) : VF (FE2 × EndFrobOutF) :=
  VF.bind fReadF fun v =>
    let om := spWtBFB (cl.point.drop hS) cl.weights pt
    VF.pure (v, ⟨pt, cl.point.take hS ++ pt, om, v⟩)

theorem tw_spEndFrobDrv (cl : KClaimF) (pt : List FE2) :
    TwinF (fun p : FE2 × EndFrobOutF => (FE2.toE2 p.1, p.2.dec))
      (spEndFrobDrv cl.dec (pt.map FE2.toE2)) (fSpEndFrobDrv cl pt) := by
  unfold spEndFrobDrv fSpEndFrobDrv
  refine tw_bind tw_e2Read fun v => tw_pure ?_
  refine Prod.ext rfl ?_
  simp only [EndFrobOutF.dec, KClaimF.dec, List.map_append, List.map_take, List.map_drop, map_spWtBFB]

/-! ## 2. Fast EV10 driver (`drvFEV`) and tree hosting riders (`fTreeProgRKFrob`) -/

/-- **Fast EV10 driver end program**: identical to `drvEndF` on 10/11 riders; on `.spEnd` runs
`fSpEndFrobDrv` and stores `om ++ [v]` (length 65) in `d.en.s`. -/
def drvEndFEV (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) :
    Ride.Rider → List FE2 → RStF → VF (FE2 × RStF)
  | .spEnd, pt, d =>
      VF.bind (fSpEndFrobDrv (toKF d.cl) pt) fun ed =>
        VF.pure (ed.1, { d with en := ⟨ed.2.ϱ, ed.2.pt, ed.2.om ++ [ed.2.v]⟩ })
  | r, pt, d => drvEndF Ti pw ev acc r pt d

/-- **Fast EV10 rider driver** (`DriverF RStF`). -/
def drvFEV (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) : DriverF RStF where
  pre := drvPreF
  start := drvStartF
  endP := drvEndFEV Ti pw ev acc

theorem drvFEV_twin {Ti : Ty.TInst6} (hok : Ti.Ok) (hlay : Lvm6.QD.TyLayOk Ti) (pw : ℕ → FK)
    {ev : List FE2 → FE2} (htab : PhiOk ev Ti.Q Ti.lay) (acc : List E2 × E2) :
    DriverTwin (drvEV Ti pw acc) (drvFEV Ti pw ev acc) rstD := by
  have hbase := drvF_twin hok hlay pw htab acc
  refine ⟨hbase.pre, hbase.start, ?_⟩
  intro r xs d
  cases r with
  | spEnd =>
    show TwinF eD (drvEndEV Ti pw acc .spEnd (xs.map FE2.toE2) (rstD d))
      (drvEndFEV Ti pw ev acc .spEnd xs d)
    dsimp only [drvEndEV, drvEndFEV]
    refine tw_bind (by rw [show (rstD d).cl = (toKF d.cl).dec from (toKF_dec d.cl).symm]; exact tw_spEndFrobDrv (toKF d.cl) xs) fun ed => tw_pure ?_
    simp only [eD, rstD, EndOutF.dec, EndFrobOutF.dec, List.map_append, List.map_cons, List.map_nil]
  | zc => exact hbase.endP .zc xs d
  | wire => exact hbase.endP .wire xs d
  | spL0 => exact hbase.endP .spL0 xs d
  | spL1 => exact hbase.endP .spL1 xs d
  | spL2 => exact hbase.endP .spL2 xs d
  | spL3 => exact hbase.endP .spL3 xs d
  | spL4 => exact hbase.endP .spL4 xs d
  | spL5 => exact hbase.endP .spL5 xs d
  | spOut => exact hbase.endP .spOut xs d
  | link => exact hbase.endP .link xs d

/-- Fast `TreeOutFrob` in the word field. -/
structure TreeOutFrobF where
  δ : List K
  ρ : List FE2
  dd : List FE2
  u : FE2
  o : List FE2
  hd : TreeHeadOutF
  en : EndFrobOutF

def TreeOutFrobF.dec (t : TreeOutFrobF) : TreeOutFrob :=
  ⟨t.δ, t.ρ.map FE2.toE2, t.dd.map FE2.toE2, FE2.toE2 t.u, t.o.map FE2.toE2, t.hd.dec, t.en.dec⟩

def TreeOutFrobF.toDummy (t : TreeOutFrobF) : TreeOutF :=
  ⟨t.δ, t.ρ, t.dd, t.u, t.o, t.hd, ⟨[], [], []⟩⟩

theorem TreeOutFrobF.toDummy_dec (t : TreeOutFrobF) : t.toDummy.dec = t.dec.toDummy := rfl

/-- **Fast tree phase hosting riders under `FROB6`** (`treeProgRKFrob`). -/
def fTreeProgRKFrob {σF : Type} (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch)
    (κ : ℕ) : VF (TreeOutFrobF × σF) :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind DF.pre fun d =>
  VF.bind (fLayersRK kd DF P κ (List.range 24) (fFirst (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o'))
    ⟨d, fun _ => [], fun _ => 0⟩) fun r =>
  VF.bind (fTreeEndFrob6 κ (toKF r.1)) fun en =>
  VF.pure (⟨δ, ρ, dd, u, oLowF u dd ++ o', ⟨lanes, r.1⟩, en⟩, r.2.d)

theorem tw_treeProgRKFrob {σ σF : Type} {D : Driver σ} {DF : DriverF σF} {dd : σF → σ}
    (hD : DriverTwin D DF dd) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    TwinF (fun p : TreeOutFrobF × σF => (p.1.dec, dd p.2))
      (treeProgRKFrob kd D P κ) (fTreeProgRKFrob kd DF P κ) := by
  unfold treeProgRKFrob fTreeProgRKFrob
  refine tw_bind (tw_kReads 4) fun δ => tw_bind (tw_gPoint _ _) fun ρ => tw_bind (tw_e2Reads 8) fun ddv =>
    tw_bind (tw_e2Sample _) fun u => tw_bind (tw_e2Reads 21) fun o' => tw_bind (tw_gPoint _ _) fun lanes =>
    tw_bind hD.pre fun d => ?_
  rw [← List.map_cons, ← map_oLowF, ← List.map_append]
  have h : ∀ inst out : List FE2, (fFirst inst (lanes.take 2 ++ [0, 0, 0]) out).dec =
      firstClaimT (inst.map FE2.toE2) ((lanes.map FE2.toE2).take 2 ++ [0, 0, 0]) (out.map FE2.toE2) := by
    intro inst out
    have h1 := fFirst_dec inst (lanes.take 2 ++ [0, 0, 0]) out
    simp only [List.map_append, List.map_take, List.map_cons, List.map_nil, FE2.toE2_zero] at h1
    exact h1
  rw [← h, st0_dec dd d]
  refine tw_bind (tw_layersRK hD kd P κ (List.range 24) _ _) fun r => ?_
  rw [show treeEndFrob6 κ (lsD dd r).1 = treeEndFrob6 κ (toKF r.1).dec from
    congrArg (treeEndFrob6 κ) (toKF_dec r.1).symm]
  exact tw_bind (tw_treeEndFrob6 _ _) fun en => tw_pure rfl

/-- Factored typed claims on the stack (same as `Lvm6VTwFRX.tyStackFX`). -/
def tyStackFX (Ti : Ty.TInst6) (ry rv : List FE2) : List FClaim :=
  (typedClaimsFX Ti ry rv).1.map recClaimF ++ (typedClaimsFX Ti ry rv).2

theorem tyStackFX_eq (Ti : Ty.TInst6) (h : regsOkB Ti = true) (ry rv : List FE2) :
    tyStackFX Ti ry rv = Lvm6.K.RideP.tyStackF Ti ry rv := by
  unfold tyStackFX Lvm6.K.RideP.tyStackF
  rw [typedClaimsFX_eq Ti h]

/-! ## 3. Fast EV10 middle phase (`fRideProgEVX` / `fRideProgSEVX`) -/

def treeBitClaimF (out : TreeOutFrobF) : BitClaimF := ⟨out.en.pt, out.en.om, out.en.v⟩

theorem treeBitClaimF_dec (out : TreeOutFrobF) :
    (treeBitClaimF out).dec = treeBitClaim out.dec := rfl

def spBitClaimF (d : RStF) : BitClaimF :=
  ⟨d.en.pt ++ bitsF 2 2, d.en.s.take 64, d.en.s.getD 64 0⟩

theorem spBitClaimF_dec (d : RStF) :
    (spBitClaimF d).dec = spBitClaim (rstD d) := by
  simp only [spBitClaimF, spBitClaim, BitClaimF.dec, rstD, EndOutF.dec, List.map_append,
    List.map_take, ← coe_tE, map_bitsF tE]
  congr 1
  simpa only [← coe_tE] using toE2_getD d.en.s 64

def treeClaimsFrobF (κ : ℕ) (h : Digest) (out : TreeOutFrobF) : List FClaim :=
  (treeColsF κ h out.toDummy).map pcF

theorem treeClaimsFrobF_dec (κ : ℕ) (h : Digest) (out : TreeOutFrobF) :
    (treeClaimsFrobF κ h out).map FClaim.dec = treeClaimsFrob κ h out.dec := by
  unfold treeClaimsFrobF treeClaimsFrob
  rw [List.map_map, ← out.toDummy_dec, ← treeColsF_dec, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  exact pcF_dec c

def spClaimsEVF (d : RStF) : List FClaim :=
  (spSF (d.r, d.v, (⟨d.sl, d.cst, d.cl, d.ϱm, d.cout⟩, d.en))
    (d.kchal, (d.lpt, d.lfin), d.vals)).2

theorem spClaimsEVF_dec (d : RStF) :
    (spClaimsEVF d).map FClaim.dec = spClaimsEV (rstD d) := by
  have h := congrArg Lvm6.TreeOut.claims (spSF_dec (d.r, d.v, (⟨d.sl, d.cst, d.cl, d.ϱm, d.cout⟩, d.en))
    (d.kchal, (d.lpt, d.lfin), d.vals))
  exact h

/-- **Fast EV10 middle phase with factored region claims (`tyStackFX`)**. -/
def fRideProgEVX (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2)
    (h : Digest) (κ : ℕ) : VF (FClaim × List FClaim) :=
  VF.bind (fTreeProgRKFrob Ride.kdH (drvFEV Ti pw ev acc) Ride.PH κ) fun r =>
    let trB := treeBitClaimF r.1
    let spB := spBitClaimF r.2
    VF.bind (fFrobEnd6B trB spB) fun fo =>
      VF.pure (fo.2.2,
        treeClaimsFrobF κ h r.1 ++ spClaimsEVF r.2 ++ tyStackFX Ti r.2.ry r.2.rv)

theorem tw_rideProgEVX {Ti : Ty.TInst6} (hok : Ti.Ok) (hlay : Lvm6.QD.TyLayOk Ti)
    (hregs : regsOkB Ti = true) (pw : ℕ → FK) {ev : List FE2 → FE2}
    (htab : PhiOk ev Ti.Q Ti.lay) (acc : List E2 × E2) (h : Digest) (κ : ℕ) :
    TwinF (fun p : FClaim × List FClaim => (p.1.dec, p.2.map FClaim.dec))
      (rideProgEV Ti pw acc h κ) (fRideProgEVX Ti pw ev acc h κ) := by
  unfold rideProgEV fRideProgEVX
  refine tw_bind (tw_treeProgRKFrob (drvFEV_twin hok hlay pw htab acc) Ride.kdH Ride.PH κ) fun r => ?_
  rw [← treeBitClaimF_dec r.1, ← spBitClaimF_dec r.2]
  refine tw_bind (tw_frobEnd6B (treeBitClaimF r.1) (spBitClaimF r.2)) fun fo => tw_pure ?_
  refine Prod.ext rfl ?_
  simp only [List.map_append, treeClaimsFrobF_dec, spClaimsEVF_dec, tyStackFX_eq Ti hregs, rstD]
  rw [← typedClaimsF_dec]
  simp only [tyStackF, List.map_append, List.map_map, Function.comp_def, recClaimF_dec,
    Ty.claimsOnStack, tcD]

/-- **Fast shape-guarded EV10 middle phase**. -/
def fRideProgSEVX (inst : Hdr → Ty.TyInst6) (evOf : Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Hdr) : VF (FClaim × List FClaim) :=
  if RideShapeOK sh then
    fRideProgEVX (inst x).Ti (inst x).pw (evOf x) (inst x).acc x.h (sh.logN + 1)
  else fun _ _ => none

theorem tw_rideProgSEVX (inst : Hdr → Ty.TyInst6) (evOf : Hdr → List FE2 → FE2)
    (hlay : ∀ x, Lvm6.QD.TyLayOk (inst x).Ti) (hregs : ∀ x, regsOkB (inst x).Ti = true)
    (htab : ∀ x, PhiOk (evOf x) (inst x).Ti.Q (inst x).Ti.lay) (sh : Lvm6.Shape) (x : Hdr) :
    TwinF (fun p : FClaim × List FClaim => (p.1.dec, p.2.map FClaim.dec))
      (rideProgSEV inst sh x) (fRideProgSEVX inst evOf sh x) := by
  unfold rideProgSEV fRideProgSEVX
  by_cases h : RideShapeOK sh
  · rw [ite_eq_left h, ite_eq_left h]
    exact tw_rideProgEVX (inst x).ok (hlay x) (hregs x) (inst x).pw (htab x) (inst x).acc x.h _
  · rw [ite_eq_right h, ite_eq_right h]
    intro π tr; rw [replayP_fail]; exact Option.Rel.none

/-! ## 4. Full fast EV10 stage-2 decision `FREVX` and `FREVX_eq` -/

/-- **Fast EV10 program after commitment**: `fRideProgSEVX` -> guard -> `fBatchOnly6B` -> `fWhirPQ2B`. -/
def fRest6FEVX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fRideProgSEVX inst ev sh x) fun o =>
  VF.guard (decide (1 + (c0 :: o.2).length ≤ sh.J₀)) <|
  VF.bind (fBatchOnly6B sh o.1 (c0 :: o.2)) fun cl =>
  fWhirPQ2B cl.f cl.v

/-- **Fast EV10 full program**: `fCommit6B` -> `fRest6FEVX`. -/
def fProg6FEVX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6FEVX inst ev sh x c0

private theorem batchOnly6S_ma (sh : Lvm6.Shape) (fcl : StackClaim6) (st : List StackClaim6)
    (hf : fcl.Multiaffine sh.M) (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun cl => cl.Multiaffine sh.M) (batchOnly6S sh fcl st) := by
  have hall : ∀ c ∈ Lvm6.QC.Frob6.placeCFrob fcl st, c.Multiaffine sh.M := by
    intro c hc
    simp only [Lvm6.QC.Frob6.placeCFrob, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hst c (List.mem_of_mem_take hc)
    · exact hf
    · exact hst c (List.mem_of_mem_drop hc)
  unfold batchOnly6S
  rw [batchOnly6_eq]
  simp only [bind_assoc, pure_bind]
  refine RetAll.bind (RetAll.of_forall (fun _ => ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ => ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lam => ?_) _)
  exact Lvm6.AsmFrob6.batch_multiaffine sh.M lam _ hall

theorem tw_rest6FEVX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2)
    (hlay : ∀ x, Lvm6.QD.TyLayOk (inst x).Ti) (hregs : ∀ x, regsOkB (inst x).Ti = true)
    (htab : ∀ x, PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (hk : openKey sh = true) (x : Hdr) (c0 : FClaim)
    (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (Lvm6.rest6F (Lvm6.phasesFEV inst) sh x c0.dec) (fRest6FEVX inst ev sh x c0) := by
  unfold Lvm6.rest6F fRest6FEVX
  refine tw_bindRA (tw_rideProgSEVX inst ev hlay hregs htab sh x) (rideProgSEV_ma inst sh x) fun o ho => ?_
  obtain ⟨h1, h2⟩ := ho
  show TwinF id ((Lvm6.batchJF (Lvm6.phasesFEV inst) sh o.1.dec (c0.dec :: o.2.map FClaim.dec)) >>=
    fun cl => (Lvm6.phasesFEV inst).whir sh cl) _
  unfold Lvm6.batchJF
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_cons, List.length_cons, List.length_map]; omega
  have hst : ∀ c ∈ (c0 :: o.2).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h0
    · exact h2 c hc
  have hring : TwinF FClaim.dec (batchOnly6S sh o.1.dec ((c0 :: o.2).map FClaim.dec))
      (fBatchOnly6B sh o.1 (c0 :: o.2)) := tw_batchOnly6B sh o.1 (c0 :: o.2)
  refine tw_bindRA hring (batchOnly6S_ma sh o.1.dec ((c0 :: o.2).map FClaim.dec) h1 hst) fun cl hcl => ?_
  rw [hM] at hcl
  show TwinF id (Lvm6.whirAt Lvm6.Whir.PQ.TermP1.whirPPQ2 sh (FClaim.dec cl)) _
  unfold Lvm6.whirAt
  rw [ite_eq_left hk]
  exact tw_whirPQ2B cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

theorem tw_prog6FEVX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2)
    (hlay : ∀ x, Lvm6.QD.TyLayOk (inst x).Ti) (hregs : ∀ x, regsOkB (inst x).Ti = true)
    (htab : ∀ x, PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (hk : openKey sh = true) (vk : Digest) (x : List UInt8) :
    TwinF id (Lvm6.prog6F (Lvm6.phasesFEV inst) sh vk x) (fProg6FEVX inst ev sh (hdrView sh x)) := by
  unfold Lvm6.prog6F fProg6FEVX
  rw [fCommit6B_eq]
  exact tw_bindRA (tw_commit6 sh) (Lvm6.commit6_ma sh) fun c0 h0 =>
    tw_rest6FEVX inst ev hlay hregs htab sh hM hk _ c0 h0

/-- **The fast deployed EV10 stage-2 decision** (header read off `π.extract`, zero full-list copy). -/
def FREVX (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (v : VShape) (sh : Lvm6.Shape)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6FEVX inst ev sh (hdrView sh (bl (π.extract 0 (hdrLen v)))) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FREVX` equals `F6FT` on `phasesFEV inst`** (proving soundness of the fast deployed EV10 verifier!). -/
theorem FREVX_eq (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2)
    (hlay : ∀ x, Lvm6.QD.TyLayOk (inst x).Ti) (hregs : ∀ x, regsOkB (inst x).Ti = true)
    (htab : ∀ x, PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay) (v : VShape)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (hk : openKey sh = true) (vk : Digest)
    (π : ByteArray) (acc : List NV) :
    FREVX inst ev v sh π acc = Lvm6.F6FT (fun _ ↦ v) (Lvm6.phasesFEV inst) sh vk π acc := by
  have e : bl (π.extract 0 (hdrLen v)) = (bl π).take (hdrLen v) := by
    rw [bl_extract, List.drop_zero, Nat.sub_zero]
  unfold FREVX Lvm6.F6FT
  rw [e, replay_eq, ← List.map_reverse]
  have h := tw_prog6FEVX inst ev hlay hregs htab sh hM hk vk ((bl π).take (hdrLen v)) π acc.reverse
  revert h
  generalize fProg6FEVX inst ev sh (hdrView sh ((bl π).take (hdrLen v))) π acc.reverse = u
  generalize replayP (Lvm6.prog6F (Lvm6.phasesFEV inst) sh vk ((bl π).take (hdrLen v)))
    (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

#print axioms FREVX_eq

end Lvm6.V.EV
