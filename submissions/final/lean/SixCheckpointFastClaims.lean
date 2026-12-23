import SixCheckpointFastCaller
import Lvm6VTwBClaims
import SixCheckpointClaims

section
-- SixCheckpointFastTyped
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

end

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Finset
open Lvm.Typed (yVars)

private theorem decFinSum {ι : Type} (s : Finset ι) (f : ι → FE2) :
    FE2.toE2 (∑ i ∈ s, f i) = ∑ i ∈ s, FE2.toE2 (f i) := map_sum tE f s

def segmentSelector (m : ℕ) (sl : List FE2) := (bitsF m 3 : List FE2) ++ sl.drop 3

def fastMiddle (r sl : List FE2) (v : FE2) : FClaim :=
  let wt := fun m x => (cOutDFB r (segmentSelector m sl) 0).f x
  ⟨fun x => (∑ m ∈ range 4, eqAtF (sl.take 3) m * wt m x) +
    segmentWeightF (sl.take 3) 4 * wt 4 x + segmentWeightF (sl.take 3) 5 * wt 7 x, v⟩

private theorem outWeightCongr (a b : KBB.SpOutB) (hr : a.1 = b.1) (hs : a.2.2.1.sl = b.2.2.1.sl) (x : List E2) :
    (SPB.cOutD a).1 x = (SPB.cOutD b).1 x := by
  have hp : SPB.cOutP a = SPB.cOutP b := by funext pt; simp only [SPB.cOutP,hr,hs]
  simp only [SPB.cOutD,hr,hs,hp]

private theorem basisDec (r sl : List FE2) (m : ℕ) (x : List E2) :
    ((cOutDFB r (segmentSelector m sl) 0).f (x.map FE2.ofE2)).toE2 = oldWeight (r.map FE2.toE2) (sl.map FE2.toE2) m x := by
  let c : LClaim := ⟨0, [], [], .mat #[]⟩
  let o : List FE2 × List FE2 × (HeadOutF × EndOutBF) :=
    (r, [], ⟨segmentSelector m sl, 0, c, [], 0⟩, ⟨[], [], [], 0⟩)
  have he := congrArg (fun cl : StackClaim6 => cl.1 x) (cOutDF_dec o)
  change ((cOutDF r (segmentSelector m sl) 0).f (x.map FE2.ofE2)).toE2 = _ at he
  rw [cOutDFB_eq]
  rw [he]
  exact outWeightCongr (spDB o) (atSegment (r.map FE2.toE2) (sl.map FE2.toE2) m 0) rfl (by
    simp only [atSegment,spDB,coreDB,HeadOutF.dec,o,segmentSelector,List.map_append,List.map_drop,decBits]) x


theorem fastMiddle_dec (r sl : List FE2) (v : FE2) :
    (fastMiddle r sl v).dec = middleClaim (r.map FE2.toE2) (sl.map FE2.toE2) v.toE2 := by
  refine Prod.ext (funext fun x => ?_) rfl
  simp only [FClaim.dec,fastMiddle,middleClaim,toE2_add',toE2_mul',decFinSum,basisDec,toE2_eqAtF,
    segmentWeightF_dec,List.map_take]

def accCoeffU : Option FE2 → FE2 → FE2
  | none, c => 1 + c
  | some t, c => (1 + c) * (1 + t)⁻¹

def accCoeffV : Option FE2 → FE2 → FE2
  | none, _ => 1
  | some t, c => (1 + c) * (1 + t)⁻¹ + c * t⁻¹

theorem uDec (o : Option FE2) (c : FE2) : (accCoeffU o c).toE2 = accU (o.map FE2.toE2) c.toE2 := by
  cases o <;> simp only [accCoeffU,accU,Option.map_none,Option.map_some,toE2_one',toE2_add',toE2_mul',FE2.toE2_inv]

theorem vDec (o : Option FE2) (c : FE2) : (accCoeffV o c).toE2 = accV (o.map FE2.toE2) c.toE2 := by
  cases o <;> simp only [accCoeffV,accV,Option.map_none,Option.map_some,toE2_one',toE2_add',toE2_mul',FE2.toE2_inv]

def modeAt (a : AccOutF) (i : ℕ) := ((a.hosts.map some) ++ [none,none]).getD i none

theorem modeDec (a : AccOutF) (i : ℕ) :
    (modeAt a i).map FE2.toE2 = (a.dec.hosts.map some ++ [none,none]).getD i none := by
  have he : (a.hosts.map some ++ [none,none]).map (Option.map FE2.toE2) =
      a.dec.hosts.map some ++ [none,none] := by simp [AccOutF.dec, List.map_map]
  rw [← he,modeAt,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (a.hosts.map some ++ [none,none])[i]? <;> rfl

def leafCoefficient (a : AccOutF) (l : ℕ) :=
  eqAtF a.zs l * accCoeffV (modeAt a (l/2)) (a.pt.getD (l/2) 0)
def leafAddress (l : ℕ) (high : ℕ) := accCell (l % 2) (15 + high + 2 * accPerm.getD (l / 2) 0)

def fastLeaf (a : AccOutF) : FClaim :=
  ⟨fun x => ∑ l ∈ range 86, leafCoefficient a l *
      (eqAtF x (leafAddress l 0) + FE2.ofE2 e2Y * eqAtF x (leafAddress l 1)),
   a.leafV + ∑ l ∈ range 128, eqAtF a.zs l *
      (if l/2 < 43 then accCoeffU (modeAt a (l/2)) (a.pt.getD (l/2) 0) else 1)⟩

theorem fastLeaf_dec (a : AccOutF) : (fastLeaf a).dec = leafClaimB a.dec := by
  refine Prod.ext (funext fun x => ?_) ?_
  · simp only [FClaim.dec,fastLeaf,leafCoefficient,leafAddress,leafClaimB,leafWtB,decFinSum,
      toE2_add',toE2_mul',FE2.toE2_ofE2,toE2_eqAtF,map_toE2_ofE2,vDec,modeDec,toE2_getD,AccOutF.dec]
  · simp only [FClaim.dec,fastLeaf,leafClaimB,leafValB,toE2_add',decFinSum,toE2_mul',
      toE2_eqAtF,AccOutF.dec]
    apply congrArg (FE2.toE2 a.leafV + ·)
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp only [uDec,modeDec,toE2_getD,AccOutF.dec,toE2_one']

def fastLanes (Ti : TInst6) (t : ℕ) (ry x : List FE2) :=
  ∑ l ∈ Ico 15 101, eqAtF ry (QD.pubBase Ti + l) * eqAtF x (accCell t l)

theorem fastLanes_dec (Ti : TInst6) (t : ℕ) (ry : List FE2) (x : List E2) :
    (fastLanes Ti t ry (x.map FE2.ofE2)).toE2 = laneWeight Ti t (ry.map FE2.toE2) x := by
  simp only [fastLanes,laneWeight,decFinSum,toE2_mul',toE2_eqAtF,map_toE2_ofE2]

def fastRegion (Ti : TInst6) (o : OutBF) : FClaim :=
  let tx := o.ry2.getD yVars 0
  let ry := o.ry2.take yVars
  ⟨fun x => (regionTotalF (regClaimBFF Ti) o.ry2 0).f x +
    eqAtF [tx] 0 * fastLanes Ti 0 ry x + eqAtF [tx] 1 * fastLanes Ti 1 ry x, sumF o.rv⟩

theorem fastRegion_dec (Ti : TInst6) (hs : QD.StreamRegs6 Ti) (hc : regChkB Ti = true) (o : OutBF) :
    (fastRegion Ti o).dec = region Ti (outBD o).ry2 (sumF (outBD o).rv) := by
  have he := claimsBF_dec Ti o
  rw [← claimsBFF_eq Ti hs hc] at he
  simp only [claimsBFF,claimsOnStackB,List.map_cons,List.map_nil,List.cons.injEq,and_true] at he
  refine Prod.ext (funext fun x => ?_) (toE2_sumF _)
  have hw := congrArg (fun z : StackClaim6 => z.1 x) he
  change ((regionTotalF (regClaimBFF Ti) o.ry2 0).f (x.map FE2.ofE2)).toE2 =
    (regionTotalB Ti (outBD o).ry2 0).1 x at hw
  simp only [FClaim.dec,fastRegion,region,hw,toE2_add',toE2_mul',toE2_eqAtF,fastLanes_dec,
    List.map_cons,List.map_nil,List.map_take,toE2_getD,outBD,cB]

def remaining (Ti : TInst6) (s : SpongeF) (o : OutBF) : List FClaim :=
  [fastMiddle s.caller.1 s.caller.2.2.head.sl s.caller.2.2.head.cout, cLinkDF s.link,fastLeaf s.caller.2.2.acc,fastRegion Ti o]

theorem remaining_dec (Ti : TInst6) (hs : QD.StreamRegs6 Ti) (hc : regChkB Ti = true) (s : SpongeF) (o : OutBF) :
    (remaining Ti s o).map FClaim.dec = afterFrob Ti (s.dec,outBD o) := by
  simp only [remaining,List.map_cons,List.map_nil,afterFrob,fastMiddle_dec,cLinkDF_dec,fastLeaf_dec,
    fastRegion_dec Ti hs hc]
  rfl

end Lvm6.KBB.Six.Fast
