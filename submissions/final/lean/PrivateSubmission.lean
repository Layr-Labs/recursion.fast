import PrivateRecovery
import PrivateSmall
import PrivateOutside
import PrivateUnified
import Batteries.Tactic.OpenPrivate
/-! ## Submission -/

section
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip Lvm6.CombinedCert Lvm6.CompactB Lvm.Nb
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


def outside (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  if isS pi then
    if Unified.tag pi then search (accV dispatch) (Unified.readDigestAt pi 72) c
    else if JointInner.tag pi then
      match JointInner.parse pi with
      | none => none
      | some p => extractor Tagged.trial_terminal (accV dispatch) c (if c = p.a then p.left else p.right) L
    else if Cert.isB pi then projected c pi L
    else extractor Tagged.trial_terminal (accV dispatch) c pi L
  else WitnessSending.decode pi

def machineExtract := Unified.Machine.E Tagged.trial_terminal outside

def submission : Submission :=
  { XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Tagged.trial_terminal) with
    V := VTw.VwithS dispatch }

theorem submission_eq :
    submission = XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Tagged.trial_terminal) := by
  simp only [submission,VTw.VwithS_eq,VTw.VwithT_eq]
  rfl

theorem computes : Computes submission.ext submission.E submission.fuel := by
  rw [submission_eq]
  exact Unified.Machine.computes Tagged.trial_terminal Tagged.trial_resources.1 outside

theorem complete14 (vk : Digest) :
    CompleteWithError (Rel (submission.acc vk)) (submission.P vk) (submission.V vk) submission.δ := by
  have zero : submission.δ = 0 := rfl
  rw [zero,submission_eq]
  exact complete dispatch _ rfl rfl rfl vk

open Lvm.FS Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext

def Intermediate (off : Log → Prop) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    μI_inner4 L < 1 → isS pi = true → Cert.isB pi = false →
    (Unified.dispatch vk c pi).runLog L = some true →
    ∃ w, machineExtract c pi L = some w ∧ Rel (accV dispatch vk) c w

end Packed674.Columns14.PrivateEntry

end

/-! ## Intermediate -/

section
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open private Packed674.Machine.inner_header Packed674.Machine.vInner4_runSeq_accept_hdr from SparseVerifier

theorem inner_accepts (vk c : Digest) (p : Signed) (h : VInner4Acc vk c p = true) :
    accV dispatch vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := Packed674.Machine.vInner4_runSeq_accept_hdr hseq
  obtain ⟨hs, tag⟩ := Packed674.Machine.inner_header hsz hhdr
  have hb : Cert.isB p.π = false := by simp [Cert.isB,tag]
  have ok := Unified.preserve (JointInner.preserve (accV_sparse_of_VInner4Acc vk c p h))
  unfold accV accWith at ok ⊢
  rw [V_S dispatch _ _ _ hs,unchanged _ _ _ hb,← V_S Unified.dispatch _ _ _ hs]
  exact ok

def driver : InnerCompatible := ⟨dispatch,inner_accepts⟩

theorem outside_eq : outside = Unified.Machine.outsideWith dispatch outside := by
  funext c pi L
  rw [Unified.Machine.outsideWith]
  split
  next h =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [outside,ite_eq_left a,ite_eq_left b]
  · rfl

theorem intermediate {off : Log → Prop} {f : Log → ℝ≥0} (vk : Digest) :
    Intermediate off (FiatShamir.combined f) vk := by
  intro L c pi hl _ hf small hi hs hb ok
  unfold FiatShamir.combined at small
  rw [Unified.dispatch] at ok
  split at ok
  next tagged =>
    let S := XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Tagged.trial_terminal)
    have eq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
    have inner : ∀ a b p, VInner4Acc a b p = true → S.acc a b p = true := by
      rw [eq]; exact inner_accepts
    rw [machineExtract,outside_eq,← eq]
    exact Unified.Machine.entry_sound S (base:=dispatch) rfl rfl inner Tagged.trial_terminal outside
      vk c pi L hs tagged (BipBridge.notStateHit_of_notFullBad hf)
      (FiatShamir.recovery_at (not_fullBad4_of_not_fullBad hf)
        (lt_of_le_of_lt le_add_self small) vk pi) ok
  next untag =>
    rw [JointInner.dispatch] at ok
    unfold machineExtract Unified.Machine.E
    split at ok
    next tag =>
      by_cases d : InDomFinal c pi L
      · have pos : 0 < pi.size := by
          unfold JointInner.verify at ok
          split at ok
          · simp [OProg.runLog] at ok
          next p h => rw [(JointInner.View.parsed_pair h).1]; decide
        rw [ite_eq_left d]
        exact Unified.Machine.legacy_den Tagged.trial_terminal d hs hb pos
          (JointInner.View.joint_from driver hf hi ok d)
      · rw [ite_eq_right d,outside,ite_eq_left hs,ite_eq_right untag,ite_eq_left tag]
        exact JointInner.extract_ok driver Tagged.trial_terminal hl hf hi ok
    next tag =>
      rw [sparse_unchanged vk c pi hb,CombinedWire.VScFinal_notB vk c pi hb] at ok
      by_cases d : InDomFinal c pi L
      · have pos := (VInner4Fast_guardGate_accept ok).1
        rw [ite_eq_left d]
        exact Unified.Machine.legacy_den Tagged.trial_terminal d hs hb (by omega)
          (JointInner.View.ordinary_from driver hf hi ok d)
      · rw [ite_eq_right d,outside,ite_eq_left hs,ite_eq_right untag,ite_eq_right tag,
          ite_eq_right (by simp [hb])]
        exact sparse_inner4_branch_extract driver Tagged.trial_terminal hl hf hi hs hb ok

end Packed674.Columns14.PrivateEntry
end

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip Lvm6.CombinedCert Lvm6.CompactB Lvm.Nb
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


open Lvm.FS Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext

attribute [local irreducible] JointDomain.price JointDomain.Replay.route Internal.verify layout Tagged.trial_terminal

theorem recover_log (vk : Digest)
    (previous : Intermediate (fun L => BadOff L ∨ JointLate.Bad L)
      (FiatShamir.combined (JointDomain.price (JointDomain.Replay.route vk).events)) vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap) (ho : ¬ (BadOff L ∨ JointLate.Bad L))
    (small : joint (FiatShamir.combined (JointDomain.price (JointDomain.Replay.route vk).events)) L < 1) (ok : (Vwith dispatch vk c pi).runLog L = some true) :
    ∃ w, machineExtract c pi L = some w ∧ Rel (accV dispatch vk) c w := by
  obtain ⟨clean,budget,inner⟩ := joint_small (f := FiatShamir.combined (JointDomain.price (JointDomain.Replay.route vk).events)) (L := L) small
  have short : InDomFinal c pi L → pi.size < 2^64 :=
    fun d => lt_of_le_of_lt d.1 (by unfold outCap; decide)
  cases hs : isS pi
  · obtain ⟨w,hw,hr⟩ := V_W_runLog dispatch vk c pi hs ok
    refine ⟨w,?_,hr⟩
    unfold machineExtract Unified.Machine.E
    split
    · next d => rw [Unified.Machine.witness_den Tagged.trial_terminal c pi L (short d) hs,hw]
    · simp [outside,hs,hw]
  rw [V_S dispatch vk c pi hs] at ok
  cases hb : Cert.isB pi
  · rw [unchanged _ _ _ hb] at ok
    exact previous L c pi hl ho clean budget inner hs hb ok
  obtain ⟨flag,pos,layoutOk,accepted⟩ := terminal_accepted hb ok
  unfold FiatShamir.combined at budget
  have recovered := rows (vk := vk) (c := c) (pi := pi) hl (fun bad => ho (.inr bad)) clean (lt_of_le_of_lt le_self_add budget)
    flag layoutOk accepted
  unfold machineExtract Unified.Machine.E
  by_cases d : InDomFinal c pi L
  · obtain ⟨w,hw,hm⟩ := finish outside clean hb ok recovered
    refine ⟨w,?_,hw⟩
    rw [ite_eq_left d,branch_den _ _ hs hb pos (short d),ite_eq_left rfl]
    exact hm d
  · have tags : Unified.tag pi = false ∧ JointInner.tag pi = false := by
      simp only [Cert.isB,beq_iff_eq] at hb
      simp [Unified.tag,JointInner.tag,hb]
    rw [ite_eq_right d,outside,ite_eq_left hs,tags.1,tags.2,ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true,ite_eq_left hb]
    obtain ⟨w,hw,eq⟩ := projected_rel outside clean hb ok (later_small clean hb ok) recovered
    exact ⟨w,eq,hw⟩

theorem certified : CertificateR XB.declared6B submission := by
  rw [submission_eq]
  let E := machineExtract
  let ext := Unified.Machine.machine Tagged.trial_terminal
  have hε : (XB.submissionOfB dispatch E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε dispatch E ext
  have hδ : (XB.submissionOfB dispatch E ext).δ = 0 := submissionOf_δ dispatch E ext
  have run := Unified.Machine.computes Tagged.trial_terminal Tagged.trial_resources.1 outside
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε,acc_eq dispatch _ rfl rfl]
    exact JointDomain.variable_ks (load_budget JointDomain.small)
      (JointDomain.unifiedLaw (JointDomain.Replay.route vk).events)
      (query_bound vk) (recover_log vk (intermediate vk))
  · rw [hδ]
    exact complete dispatch _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, Tagged.private_program_size⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end Packed674.Columns14.PrivateEntry
