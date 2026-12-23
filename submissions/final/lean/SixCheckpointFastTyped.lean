import SixCheckpointFastCaller
import Lvm6VTwBClaims

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty
open Lvm.Typed (xVars yVars)

def publicA (Ti : TInst6) (x : Hdr) := Cert.pwOfW (QD.pubBase Ti) (Lvm6.hdrBytes (hdrAOf x accZ)).toArray
def publicB (Ti : TInst6) (x : Hdr) (yB : FE2) : PwFn :=
  ⟨Cert.pwOfW (QD.pubBase Ti) (Lvm6.hdrBytes (hdrBOf x accZ yB.toE2)).toArray⟩

theorem wordsA (Ti : TInst6) (x : Hdr) : publicA Ti x = pwAOf Ti (hdrAOf x accZ) := by
  simp only [publicA,pwAOf,Cert.pwOfW_eq,Cert.pwOfA_toArray]
theorem wordsB (Ti : TInst6) (x : Hdr) (yB : FE2) : (publicB Ti x yB).f = pwBOf Ti x accZ yB.toE2 := by
  simp only [publicB,pwBOf,Cert.pwOfW_eq,Cert.pwOfA_toArray]

/-- The two serialized headers are shared by all 1,024 word reads in each public column. -/
def virtualHeaders (Ti : TInst6) (headerA headerB : Array UInt8) (ry : List FE2) (tx : FE2) : FE2 :=
  let pb := QD.pubBase Ti
  virtBFSB Ti (Cert.pwOfW pb headerA) (fun _ => ⟨Cert.pwOfW pb headerB⟩) ry tx 0

def fastTyped (Ti : TInst6) (evG : FE2 → List FE2 → FE2) (x : Hdr) (yB : FE2) (ro : RideOutF) : VF OutBF :=
  VF.bind fReadF fun vW =>
    let tx := ro.xpt.getD xVars 0
    let d := evG ro.γ (ro.xpt.take xVars ++ ro.ry)
    let headerA := (Lvm6.hdrBytes (hdrAOf x accZ)).toArray
    let headerB := (Lvm6.hdrBytes (hdrBOf x accZ yB.toE2)).toArray
    let virt := virtualHeaders Ti headerA headerB ro.ry tx
    let rv := ro.wfin * d⁻¹ + virt + vW
    VF.guard (decide (ro.wfin = d * (rv + vW + virt))) (VF.pure ⟨ro.ry ++ [tx],[rv],vW⟩)

theorem typedTwin (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (ev : List FE2 → FE2) (htab : PhiOk ev Ti.Q Ti.lay) (evG : FE2 → List FE2 → FE2)
    (hG : ∀ g p, evG g p = phiG4F ev g p) (x : Hdr) (yB : FE2) (ro : RideOutF)
    (hry : ro.ry.length = yVars) :
    TwinF outBD (typed Ti x yB.toE2 ro.dec) (fastTyped Ti evG x yB ro) := by
  have hv : virtualHeaders Ti (Lvm6.hdrBytes (hdrAOf x accZ)).toArray
      (Lvm6.hdrBytes (hdrBOf x accZ yB.toE2)).toArray ro.ry (ro.xpt.getD xVars 0) =
      virtBFSB Ti (publicA Ti x) (fun _ => publicB Ti x yB) ro.ry (ro.xpt.getD xVars 0) 0 := rfl
  unfold typed fastTyped publicPart
  refine tw_bind tw_e2Read fun vW => ?_
  simp only [hv,hG,virtBFSB_eq,wordsA,wordsB]
  simp only [VBMulti.RideOutF.dec]
  have hd : FE2.toE2 (phiG4F ev ro.γ (ro.xpt.take xVars ++ ro.ry)) =
      PhB.phiG4E Ti.Q Ti.lay (FE2.toE2 ro.γ) ((ro.xpt.map FE2.toE2).take xVars ++ ro.ry.map FE2.toE2) := by
    rw [toE2_phiG4F htab, List.map_append, List.map_take]
  have hvirt : FE2.toE2 (virtBF Ti (pwAOf Ti (hdrAOf x accZ)) (fun _ => pwBOf Ti x accZ yB.toE2) ro.ry (ro.xpt.getD xVars 0) 0) =
      PhB.virtB Ti (pwAOf Ti (hdrAOf x accZ)) (fun _ => pwBOf Ti x accZ yB.toE2) (ro.ry.map FE2.toE2) ((ro.xpt.map FE2.toE2).getD xVars 0) (FE2.toE2 0) := by
    rw [← toE2_getD]
    exact toE2_virtBF hok hlay (pwAOf Ti (hdrAOf x accZ)) (fun _ => pwBOf Ti x accZ yB.toE2) (fun _ => pwBOf Ti x accZ yB.toE2) (fun _ => rfl) _ hry _ _
  have hrv : FE2.toE2 (ro.wfin * (phiG4F ev ro.γ (ro.xpt.take xVars ++ ro.ry))⁻¹ +
        virtBF Ti (pwAOf Ti (hdrAOf x accZ)) (fun _ => pwBOf Ti x accZ yB.toE2) ro.ry (ro.xpt.getD xVars 0) 0 + vW) =
      FE2.toE2 ro.wfin * (PhB.phiG4E Ti.Q Ti.lay (FE2.toE2 ro.γ)
          ((ro.xpt.map FE2.toE2).take xVars ++ ro.ry.map FE2.toE2))⁻¹ +
        PhB.virtB Ti (pwAOf Ti (hdrAOf x accZ)) (fun _ => pwBOf Ti x accZ yB.toE2) (ro.ry.map FE2.toE2) ((ro.xpt.map FE2.toE2).getD xVars 0) (FE2.toE2 0) +
        FE2.toE2 vW := by
    rw [toE2_add', toE2_add', toE2_mul', FE2.toE2_inv, hd, hvirt]
  simp only [toE2_zero'] at hvirt hrv
  refine tw_guard _ _ ?_ (tw_pure (by
    simp only [outBD, List.map_append, List.map_cons, List.map_nil, toE2_getD, hrv]))
  rw [← hrv, ← hd, ← hvirt, ← toE2_add', ← toE2_add', ← toE2_mul']
  exact toE2_eq_iff _ _

end Lvm6.KBB.Six.Fast
