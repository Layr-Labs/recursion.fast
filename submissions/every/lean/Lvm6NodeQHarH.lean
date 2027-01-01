-- Wave 1A (RideH1 + FROB6 + P17 WHIR): HAR of `node6EH` (`ridePrefixGH1_har`) and `famQ6Ho`/`famQ6H_parts`.
import Lvm6NodeSlotsH
import Lvm6NodeRun

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QD
open Lvm6.Ty (TInst6 phiVarsE PhiQE)
open Lvm6.RideH1 (ridePrefixH1)
open Lvm6.RideH1.Q (RidePreOutC RidePreRep preFrobItems ridePrefixGH1_har)

variable {c : Ctx} {M : Mem}

/-- The Wave 1A link block bound: `Bh = 2,027 < 2^12`. -/
theorem Bh_lt : Bh < 2 ^ 12 := by
  unfold Bh
  rw [Lvm6.Q.blocks_P17H.2.2]
  norm_num

/-- **Wave 1A `node6EH` HAR**: `ridePrefixGH1` at `aTreeH` re-executes `ridePrefixH1` on `layItems preFrobItems aTreeH`. -/
theorem node6EH_har (Ti : TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = phiVarsE) (hown : own.length = phiVarsE)
    (hPhi : PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6EH Ti pubC ain yIn own ownY gate) fun o ↦
      Runs M (layItems preFrobItems aTreeH)
        (ridePrefixH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 Bh 3471 3936))
        (RidePreRep M o) :=
  ridePrefixGH1_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi
    Bh 3471 3936 Bh_lt (by norm_num) (by norm_num) aTreeH gate hg

end Lvm6.Node

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (qsig6)

/-- What one build of the deployed Wave 1A circuit hands the guard. -/
structure FamOutH where
  o : Lvm6.RideH1.Q.RidePreOutC
  ps : Ptr
  so : SigOut × WalkC

/-- **The deployed Wave 1A circuit with its outputs** (proof helper; `famQ6H`'s families, same order). -/
def famQ6Ho (lay : Lay) : BM FamOutH :=
  node6EH (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun o ↦
    layerLinkH >>= fun _ ↦ getPtr >>= fun ps ↦ qsig6 sigI sigIl sbC >>= fun so ↦
      sigLeafCopy6 dstC (sgC + 597) (pbC + 1) >>= fun _ ↦ ccGoH o lay ccbC gateC >>= fun _ ↦ pure ⟨o, ps, so⟩

/-- **`famQ6Ho` with its outputs dropped is `famQ6H`.** -/
theorem famQ6Ho_unit (lay : Lay) : (famQ6Ho lay >>= fun _ ↦ (pure () : BM Unit)) = famQ6H lay := by
  simp only [famQ6Ho, famQ6H, famRH, bm_bind_assoc, bm_pure_bind, bm_getPtr_bind, bm_bind_pure_unit]

theorem famQ6Ho_segs (lay : Lay) (p : Ptr) : (famQ6Ho lay p).2 = (famQ6H lay p).2 := by
  rw [← famQ6Ho_unit lay, bind_apply]
  simp only [pure_apply, List.append_nil]

/-- **The same Wave 1A program** (and blob). -/
theorem progQ6H_eq_o (lay : Lay) : progQ6H lay = Lvm.VF.toProgramF nK 0 (famQ6Ho lay) := by
  unfold progQ6H Lvm.VF.toProgramF
  rw [famQ6Ho_segs]

/-- `famQ6Ho`'s output, by steps along its binds (no evaluation of the families). -/
theorem famQ6Ho_out (lay : Lay) (p : Ptr) :
    (famQ6Ho lay p).1 = ⟨(n6H lay p).1, pSH lay p, (qsig6 sigI sigIl sbC (pSH lay p)).1⟩ := by
  unfold famQ6Ho
  rw [fst_bind, fst_bind, fst_bind]
  dsimp only [getPtr]
  rw [fst_bind, fst_bind, fst_bind]
  dsimp only [pure_apply]
  simp only [pSH, pLH, n6H, Ptr.adv_nil]

theorem famQ6Ho_ps (lay : Lay) (p : Ptr) : (famQ6Ho lay p).1.ps = pSH lay p := by
  rw [famQ6Ho_out]

theorem famQ6Ho_so (lay : Lay) (p : Ptr) : (famQ6Ho lay p).1.so = (qsig6 sigI sigIl sbC (pSH lay p)).1 := by
  rw [famQ6Ho_out]

theorem famQ6Ho_o (lay : Lay) (p : Ptr) : (famQ6Ho lay p).1.o = (n6H lay p).1 := by
  rw [famQ6Ho_out]

/-- **The Wave 1A families of the deployed circuit at their pointers** (`famQ6_parts` at Wave 1A). -/
theorem famQ6H_parts {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} (h : OkAt c M (famQ6H lay) p) :
    OkAt c M (n6H lay) p ∧ OkAt c M layerLinkH (pLH lay p) ∧
      OkAt c M (qsig6 sigI sigIl sbC) (pSH lay p) ∧ OkAt c M (sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pYH lay p) ∧
      OkAt c M (ccGoH (n6H lay p).1 lay ccbC gateC) (pCH lay p) := by
  obtain ⟨h1, h2⟩ := ok_bind' (m := n6H lay) (f := fun o ↦ famRH >>= fun _ ↦ ccGoH o lay ccbC gateC) h
  obtain ⟨h3, h4⟩ := ok_bind' (m := famRH) (f := fun _ ↦ ccGoH (n6H lay p).1 lay ccbC gateC) h2
  obtain ⟨h5, h6⟩ := ok_bind' (m := layerLinkH) (f := fun _ ↦
    (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := ok_bind' (m := qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := ok_bind' (m := qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

end Lvm6.Node.Dep
