-- Bind the H19 verifier to both projected copies. Adapted from #229 CombinedWire and the twin proofs.
import R16Bind
import Subfield32TwinVTwBFast
import Lvm6VPhiE8
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
namespace Lvm6.H19.Fold
open Lvm6.H19.Deploy Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open Lvm6.Ty (TInst6)
def fastClaims (Ti : TInst6) : OutBF → List FClaim :=
  let tab := (pieceTabB Ti .com).map pieceFastOf
  fun o =>
    let c := regClaimTabL Ti .com tab o.ry2 0
    let f := regGuardB Ti .sflat o.ry2 0
    let s := regGuardB Ti .sigma o.ry2 0
    let k := regGuardB Ti .ks o.ry2 0
    ⟨fun X => c.f X + f.f X + s.f X + k.f X, sumF o.rv⟩ :: o.cl

theorem fast_eq (Ti : TInst6) (h : regChkB Ti = true) (o : OutBF) :
    fastClaims Ti o = claimsBF Ti o := by
  have hcom : ∀ t ∈ [0,1], regPiecesB Ti .com t = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1 .com (by simp))
  rw [← claimsBFF_eq Ti h]
  simp only [fastClaims, claimsBFF, regionTotalF, regGuardB, regClaimTabL_eq, regClaimTabG_eq Ti .com hcom]

theorem fast_dec (Ti : TInst6) (h : regChkB Ti = true) (o : OutBF) :
    (fastClaims Ti o).map FClaim.dec = PhB.claimsOnStackB Ti (outBD o) :=
  (congrArg (List.map FClaim.dec) (fast_eq Ti h o)).trans (claimsBF_dec Ti o)

def moveCol (t : ℕ) : ColSrc → ColSrc
  | .com false off => .com false ((PhB.vB t off).getD 0)
  | .com true off => .com false ((PhB.vB t (Node.R14.recOff24 + off)).getD 0)
  | c => c

/-- **A P17 table relocated to copy `t`** (`r3mb::relocate_b`). -/
def moveTab (t : ℕ) (tb : Tab) : Tab where
  τ := tb.τ
  cols := tb.cols.map (moveCol t)
  cons := tb.cons
  reads := tb.reads.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  seeds := tb.seeds.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  deg := ⟨tb.deg.1, fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.1 r0 h0,
    fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.2 r0 h0⟩

def tabs (d : Payload) : List Tab :=
  d.ti.mbT.map (moveTab 0) ++ d.ti.mbT.map (moveTab 1)

def specInst (d : Payload) (x : Hdr) : ProgB.InstB :=
  ⟨d.ti, PhB.pwAOf d.ti x, PhB.pwBOf d.ti x, tabs d, accFix x⟩

def fastInst (d : Payload) (x : Hdr) : ProgB.InstB :=
  ⟨d.ti, Cert.pwOfW (QD.pubBase d.ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase d.ti) a,
    tabs d, accFix x⟩

theorem inst_eq (d : Payload) : fastInst d = specInst d := by
  funext x
  simp only [fastInst, specInst, PhB.pwAOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]
  rfl

def pw (d : Payload) (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase d.ti) a⟩

theorem pw_eq (d : Payload) (x : Hdr) (pB : List FE2) (y : FE2) :
    (pw d x pB y).f = (specInst d x).pwB (pB.map FE2.toE2) (FE2.toE2 y) := by
  simp only [pw, specInst, PhB.pwBOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]

noncomputable def ty (d : Payload) (_ : Hdr) := PhB.claimsOnStackB d.ti

def typed (d : Payload) (_ : Hdr) := fastClaims d.ti

def valid (d : Payload) := baseOK d && hotOK d.lay && regChkB d.ti

theorem parts {d : Payload} (h : valid d = true) :
    baseOK d = true ∧ hotOK d.lay = true ∧ regChkB d.ti = true := by
  simpa only [valid, Bool.and_eq_true, and_assoc] using h

theorem inst_ok (d : Payload) (h : valid d = true) (x : Hdr) :
    InstOkB (specInst d x) d.pt.eval8 := by
  have g := (bound d (parts h).1).1
  exact ⟨⟨g.layout,g.one⟩,g.tyLay,g.tyLay.1,
    fun pt => (PT.eval8_eq _ pt).trans (phiChk_ok g.layout g.phi pt)⟩

def eval (d : Payload) := d.pt.eval11 d.pt.prepare10 d.pt.prepare11

theorem eval_eq (d : Payload) : eval d = d.pt.eval8 :=
  funext fun pt => PT.eval11_wf _ _ _ (PT.prepare10_wf _) (PT.prepare11_wf _) pt

noncomputable def program (d : Payload) := Subfield32.SpecB.progB (specInst d) (ty d)

def finish (d : Payload) :=
  Subfield32.Fast.FBcB (fastInst d) (eval d) (typed d) (pw d)

theorem refinement (d : Payload) (hg : valid d = true) (π : ByteArray) (acc : List NV) :
    finish d π acc = V.replay (program d ((bl π).take (V.hdrLen (toVB P17B))))
      (acc.map (NV.val π)).reverse := by
  rw [finish, inst_eq, eval_eq, Subfield32.Fast.FBcB_eq _ _ _ _ (pw_eq d)]
  exact Subfield32.Fast.FBc_eq (specInst d) (ty d) (maokB (specInst d)) d.pt.eval8
    (inst_ok d hg) (typed d) (fun _ o => fast_dec d.ti (parts hg).2.2 o) π acc

#print axioms inst_ok
#print axioms fast_dec
#print axioms refinement
end Lvm6.H19.Fold
