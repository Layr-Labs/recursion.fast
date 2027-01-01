-- Wave 1A: fast builder twin `progQ6HF lay` with `progQ6HF_eq : progQ6HF lay = progQ6H lay`, and `tiOfLQH`.
import Lvm6NodeBuildF
import Lvm6NodeDeployH
import Lvm6GspKsW

set_option autoImplicit false

namespace Lvm6.BF

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QC Lvm6.QC.Frob6 Lvm6.Node Lvm6.Node.Dep

/-- **`node6EH` fast twin.** -/
def node6EHF (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : FM Lvm6.RideH1.Q.RidePreOutC :=
  lift (node6EH Ti pubC ain yIn own ownY gate)

theorem rep_node6EH (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) :
    Rep (node6EHF Ti pubC ain yIn own ownY gate) (node6EH Ti pubC ain yIn own ownY gate) :=
  rep_lift _

/-- **`ccGIH` fast twin.** -/
def ccGIHF (I : InpH) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (frobPhaseGen P17.gRing I.vT I.vS I.vs I.aFrob gate) >>= fun fp ↦
  levCallF I.toInp B 0 gate >>= fun l0 ↦ levCallF I.toInp B 1 gate >>= fun l1 ↦
  lift (claimGlueG fp.batchVal l0.1 l0.2.1) >>= fun s1 ↦ lift (claimGlueG s1 l1.1 l1.2.1) >>= fun s2 ↦
  let w0 := wBatchGF (claimGsFrob I fp) fp.lam
  let w2 := glueGWF (glueGWF w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2
  let lev := P17.lvl 2
  finGenF P17.finalLen lev.nOpen (posGenF (bOf B 2) lev.ht 5 2 lev.nOpen)
    (fun rc ↦ fvGenF lev.ht lev.fold P17.tail rc)
    fpGenHorner9F w2 lev.gFold 2 P17.tail lev.fold lev 64
    (I.aL 2) s2 gate >>= fun _ ↦ pure ()

theorem rep_ccGIH (I : InpH) (B : ℕ) (gate : Cell) : Rep (ccGIHF I B gate) (ccGIH I B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_levCall _ _ _ _) fun _ ↦ rep_bind (rep_levCall _ _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_finGen _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ ↦ rep_fvGen _ _ _ _ _ _ _)
      (fun _ _ _ ↦ rep_fpGenHorner9 _ _ _)
      (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_wBatchG _ _ _ _ _) _ _ _ _ _ _)
        _ _ _ _ _ _)
      _ _ _ _ _ _ _ _ _) fun _ ↦ rep_pure _

/-- **`ccGoH` fast twin.** -/
def ccGoHF (o : Lvm6.RideH1.Q.RidePreOutC) (lay : Lay) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPreH o) >>= fun pr ↦ ccGIHF (inpRealH o lay pr.1 pr.2.1 pr.2.2) B gate

theorem rep_ccGoH (o : Lvm6.RideH1.Q.RidePreOutC) (lay : Lay) (B : ℕ) (gate : Cell) :
    Rep (ccGoHF o lay B gate) (ccGoH o lay B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_ccGIH _ _ _

/-- **`famQ6H` fast twin.** -/
def famQ6HF (lay : Lay) : FM Unit :=
  node6EHF (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun o ↦ lift famRH >>= fun _ ↦
    ccGoHF o lay ccbC gateC

theorem rep_famQ6H (lay : Lay) : Rep (famQ6HF lay) (famQ6H lay) :=
  rep_bind (rep_node6EH _ _ _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGoH _ _ _ _

/-- **The deployed Wave 1A program, built fast.** -/
def progQ6HF (lay : Lay) : Program := toProgramB nK 0 (famQ6HF lay)

/-- **It is the deployed Wave 1A program**, for every layout. -/
theorem progQ6HF_eq (lay : Lay) : progQ6HF lay = progQ6H lay :=
  toProgramB_eq (rep_famQ6H lay) nK 0

end Lvm6.BF

namespace Lvm6.Node.Ti

open Lvm6.Node.Dep Lvm6.BF

/-- **The Wave 1A `KS` word map on the window table.** -/
def ksWTH (T : List Lvm6.Gsp.Win) (y : ℕ) : ℕ := ksPH.cellTgt (Lvm6.Gsp.cellOfWordT T y)

theorem ksWTH_eq (lay : Lvm.Typed.Lay) : ksWTH (Lvm6.Gsp.cowTbl lay) = ksWOfH lay := by
  funext y
  simp only [ksWTH, ksWOfH, Lvm6.KSP.ksWOf, Lvm6.Gsp.cellOfWordT_eq]

/-- **The deployed Wave 1A instance** on the layout `lay`. -/
def tiOfLH (lay : Lvm.Typed.Lay) : Lvm6.Ty.TInst6 :=
  ⟨progQ6H lay, lay, regW6 (regTgtH lay) lay .com, ksWOfH lay, regW6 (regTgtH lay) lay .sflat,
    regW6 (regTgtH lay) lay .sigma, fun _ ↦ 0⟩

/-- `tiOfLH` with a prebuilt program `p` and the window-table `KS` map. -/
def tiOfLMH (lay : Lvm.Typed.Lay) (p : Lvm.Loop.Program) : Lvm6.Ty.TInst6 :=
  ⟨p, lay, regW6 (regTgtH lay) lay .com, ksWTH (Lvm6.Gsp.cowTbl lay), regW6 (regTgtH lay) lay .sflat,
    regW6 (regTgtH lay) lay .sigma, fun _ ↦ 0⟩

/-- **`tiOfLH` with the fast build.** -/
def tiOfLQH (lay : Lvm.Typed.Lay) : Lvm6.Ty.TInst6 := tiOfLMH lay (progQ6HF lay)

theorem tiOfLQH_eq (lay : Lvm.Typed.Lay) : tiOfLQH lay = tiOfLH lay := by
  simp only [tiOfLQH, tiOfLMH, tiOfLH, progQ6HF_eq, ksWTH_eq]

end Lvm6.Node.Ti
