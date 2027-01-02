import OpeningTrace76Past
import Machine76
import Batteries.Tactic.OpenPrivate
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.XDesc
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
open private Packed674.Machine.inner_header Packed674.Machine.vInner4_runSeq_accept_hdr from SparseVerifier
theorem inner_accepts (plan : Option Checked) (vk c : Digest) (p : Signed)
    (h : VInner4Acc vk c p = true) : accV (program plan) vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := Packed674.Machine.vInner4_runSeq_accept_hdr hseq
  obtain ⟨hs, tag⟩ := Packed674.Machine.inner_header hsz hhdr
  have hb : Cert.isB p.π = false := by simp [Cert.isB,tag]
  have hu : Unified.tag p.π = false := by simp [Unified.tag,tag]
  have ok := JointInner.preserve (accV_sparse_of_VInner4Acc vk c p h)
  unfold accV accWith at ok ⊢
  rw [V_S _ _ _ _ hs,program,dispatch_eq,hb,hu]
  rw [V_S _ _ _ _ hs] at ok
  exact ok
def driver (plan : Option Checked) : InnerCompatible := ⟨program plan,inner_accepts plan⟩
abbrev Extract := Digest → Proof → Log → Option Wit
def outside (plan : Option Checked) (code : XIR) (projected : Extract) : Extract :=
  fun c pi L =>
    if isS pi then
      if Unified.tag pi then search (accV (program plan)) (Unified.readDigestAt pi 72) c
      else if JointInner.tag pi then
        match JointInner.parse pi with
        | none => none
        | some p => extractor code (accV (program plan)) c (if c = p.a then p.left else p.right) L
      else if Cert.isB pi then projected c pi L
      else extractor code (accV (program plan)) c pi L
    else WitnessSending.decode pi
open Lvm6.Inner4Ary.Phases (FInner4)
open private Packed674.JointInner.View.ksRegAffInner4B_of_accept_final from JointDispatch
theorem ordinary_size {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    π.size ≠ 161872 := by
  have hKs : ksRegAffInner4B = true := Packed674.JointInner.View.ksRegAffInner4B_of_accept_final hacc
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π' acc; simp [guardGate4, FInner4Concrete, hKs]
  have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
    have h := hacc
    rwa [hGateEq] at h
  obtain ⟨h16, hszHdr, hhdr, hbMode, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
  have hfb4 := not_fullBad4_of_not_fullBad hfb
  obtain ⟨-, -, -, -, nsFin, hEv, hExt, hRG, hW⟩ := μI_inner4_extract_rich hfb4 hμ4 hacc'
  have sz := (Lvm6.Inner4Ary.XSpec.walkHist4_align hbMode h16 hszHdr rfl hW).1
  rw [sz]
  split <;> decide
def extract (plan : Option Checked) (child code : XIR) (projected : Extract) :=
  PublicMachine.E child code (outside plan code projected)
theorem witness (plan : Option Checked) (child code : XIR) (projected : Extract)
    (vk c : Digest) (pi : Proof) (L : Log) (hs : isS pi = false)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨w,hw,hr⟩ := V_W_runLog (program plan) vk c pi hs ok
  refine ⟨w,?_,hr⟩
  unfold extract PublicMachine.E
  split
  · next d =>
    have short : pi.size < 2^64 := lt_of_le_of_lt d.1 (by unfold outCap; decide)
    rw [PublicMachine.witness_den child code c pi L short hs,hw]
  · simp [outside,hs,hw]
theorem ordinary (plan : Option Checked) (child code : XIR) (projected : Extract)
    (vk c : Digest) (pi : Proof) (L : Log) (hl : L.length ≤ logCap)
    (hf : ¬ FullBad L) (hi : μI_inner4 L < 1)
    (hs : isS pi = true) (hb : Cert.isB pi = false) (untag : ¬ Unified.tag pi = true)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  rw [V_S _ _ _ _ hs,program,dispatch_eq,ite_eq_right (by simp [hb]),ite_eq_right untag] at ok
  rw [JointInner.dispatch] at ok
  unfold extract PublicMachine.E
  split at ok
  next tag =>
    by_cases d : InDomFinal c pi L
    · have pos : 0 < pi.size := by
        unfold JointInner.verify at ok
        split at ok
        · simp [OProg.runLog] at ok
        next p h => rw [(JointInner.View.parsed_pair h).1]; decide
      rw [ite_eq_left d]
      apply PublicMachine.legacy_den child code d hs hb pos
      intro state inv empty room
      have ne : pi.size ≠ 161872 := by
        unfold JointInner.verify at ok
        split at ok
        · simp [OProg.runLog] at ok
        next p h => rw [(JointInner.View.parsed_pair h).1]; decide
      exact ⟨ne,(JointInner.View.joint_from (driver plan) hf hi ok d state inv empty room).2⟩
    · rw [ite_eq_right d,outside,ite_eq_left hs,ite_eq_right untag,ite_eq_left tag]
      exact JointInner.extract_ok (driver plan) code hl hf hi ok
  next tag =>
    rw [sparse_unchanged vk c pi hb,CombinedWire.VScFinal_notB vk c pi hb] at ok
    by_cases d : InDomFinal c pi L
    · have pos := (VInner4Fast_guardGate_accept ok).1
      rw [ite_eq_left d]
      apply PublicMachine.legacy_den child code d hs hb (by omega)
      intro state inv empty room
      exact ⟨ordinary_size hf hi ok,
        (JointInner.View.ordinary_from (driver plan) hf hi ok d state inv empty room).2⟩
    · rw [ite_eq_right d,outside,ite_eq_left hs,ite_eq_right untag,ite_eq_right tag,
        ite_eq_right (by simp [hb])]
      exact sparse_inner4_branch_extract (driver plan) code hl hf hi hs hb ok
end Trial.Entry.Public
