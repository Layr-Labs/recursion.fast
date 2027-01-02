import S2Recovery
import S2Outside
import S2SpeedDispatch
import S2Unified
import Batteries.Tactic.OpenPrivate

/-! ## S2Submission: Complete 2-layer (`S2`, `H0=25/H1=23`, `C0=31`, byte-aligned)
submission, extractor (`outside2L`, `machineExtract2L`), intermediate delegation,
full `recover_log2L`, and `certified2L : CertificateR XB.declared6B submission2L`.
Zero 3-layer PCS imports. -/

namespace Packed674.S2.Submission2L
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm.Nb
open Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.CombinedCert Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.XDesc Lvm6.Inner4Ary.Whir4Ext
open Packed674 Packed674.Machine
open Packed674.S2 Packed674.S2.Verifier2L Packed674.S2.TerminalXIR2L
open Packed674.S2.Outside2L Packed674.S2.History2L Packed674.S2.Events2L
open Packed674.S2.Recovery2L Packed674.S2.JointDomain2L Packed674.S2.JointLate2L
open Packed674.S2.Accepted2L Packed674.S2.Run2L
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

open private Packed674.Machine.inner_header Packed674.Machine.vInner4_runSeq_accept_hdr from SparseVerifier

def outside2L (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  if isS pi then
    if Unified.tag pi then search (accV dispatch2L) (Unified.readDigestAt pi 72) c
    else if JointInner.tag pi then
      match JointInner.parse pi with
      | none => none
      | some p => extractor trial_terminal2L (accV dispatch2L) c (if c = p.a then p.left else p.right) L
    else if Cert.isB pi then projected2L c pi L
    else extractor trial_terminal2L (accV dispatch2L) c pi L
  else WitnessSending.decode pi

def machineExtract2L := Unified.Machine.E trial_terminal2L outside2L

def submission2L : Submission :=
  { XB.submissionOfB dispatch2L machineExtract2L (Unified.Machine.machine trial_terminal2L) with
    V := VTw.VwithS dispatch2L }

theorem submission2L_eq :
    submission2L = XB.submissionOfB dispatch2L machineExtract2L (Unified.Machine.machine trial_terminal2L) := by
  simp only [submission2L, VTw.VwithS_eq, VTw.VwithT_eq]
  rfl

theorem computes2L : Computes submission2L.ext submission2L.E submission2L.fuel := by
  rw [submission2L_eq]
  exact Unified.Machine.computes trial_terminal2L trial_resources2L.1 outside2L

theorem complete2L (vk : Digest) :
    CompleteWithError (Rel (submission2L.acc vk)) (submission2L.P vk) (submission2L.V vk) submission2L.δ := by
  have zero : submission2L.δ = 0 := rfl
  rw [zero, submission2L_eq]
  exact complete dispatch2L _ rfl rfl rfl vk

def Intermediate2L (off : Log → Prop) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    μI_inner4 L < 1 → isS pi = true → Cert.isB pi = false →
    (Unified.dispatch vk c pi).runLog L = some true →
    ∃ w, machineExtract2L c pi L = some w ∧ Rel (accV dispatch2L vk) c w

theorem inner_accepts2L (vk c : Digest) (p : Signed) (h : VInner4Acc vk c p = true) :
    accV dispatch2L vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := Packed674.Machine.vInner4_runSeq_accept_hdr hseq
  obtain ⟨hs, tag⟩ := Packed674.Machine.inner_header hsz hhdr
  have hb : Cert.isB p.π = false := by simp [Cert.isB, tag]
  have ok := Unified.preserve (JointInner.preserve (accV_sparse_of_VInner4Acc vk c p h))
  unfold accV accWith at ok ⊢
  rw [V_S dispatch2L _ _ _ hs, unchanged2L _ _ _ hb, ← V_S Unified.dispatch _ _ _ hs]
  exact ok

def driver2L : InnerCompatible := ⟨dispatch2L, inner_accepts2L⟩

theorem outside2L_eq : outside2L = Unified.Machine.outsideWith dispatch2L outside2L := by
  funext c pi L
  rw [Unified.Machine.outsideWith]
  split
  next h =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    rw [outside2L, ite_eq_left a, ite_eq_left b]
  · rfl

theorem intermediate2L {off : Log → Prop} {f : Log → ℝ≥0} (vk : Digest) :
    Intermediate2L off (FiatShamir.combined f) vk := by
  intro L c pi hl _ hf small hi hs hb ok
  unfold FiatShamir.combined at small
  rw [Unified.dispatch] at ok
  split at ok
  next tagged =>
    let S := XB.submissionOfB dispatch2L machineExtract2L (Unified.Machine.machine trial_terminal2L)
    have eq : S.acc = accV dispatch2L := acc_eq dispatch2L _ rfl rfl
    have inner : ∀ a b p, VInner4Acc a b p = true → S.acc a b p = true := by
      rw [eq]; exact inner_accepts2L
    rw [machineExtract2L, outside2L_eq, ← eq]
    exact Unified.Machine.entry_sound S (base := dispatch2L) rfl rfl inner trial_terminal2L outside2L
      vk c pi L hs tagged (BipBridge.notStateHit_of_notFullBad hf)
      (FiatShamir.recovery_at (not_fullBad4_of_not_fullBad hf)
        (lt_of_le_of_lt le_add_self small) vk pi) ok
  next untag =>
    rw [JointInner.dispatch] at ok
    unfold machineExtract2L Unified.Machine.E
    split at ok
    next tag =>
      by_cases d : InDomFinal c pi L
      · have pos : 0 < pi.size := by
          unfold JointInner.verify at ok
          split at ok
          · simp [OProg.runLog] at ok
          next p h => rw [(JointInner.View.parsed_pair h).1]; decide
        rw [ite_eq_left d]
        exact Unified.Machine.legacy_den trial_terminal2L d hs hb pos
          (JointInner.View.joint_from driver2L hf hi ok d)
      · rw [ite_eq_right d, outside2L, ite_eq_left hs, ite_eq_right untag, ite_eq_left tag]
        exact JointInner.extract_ok driver2L trial_terminal2L hl hf hi ok
    next tag =>
      rw [sparse_unchanged vk c pi hb, CombinedWire.VScFinal_notB vk c pi hb] at ok
      by_cases d : InDomFinal c pi L
      · have pos := (VInner4Fast_guardGate_accept ok).1
        rw [ite_eq_left d]
        exact Unified.Machine.legacy_den trial_terminal2L d hs hb (by omega)
          (JointInner.View.ordinary_from driver2L hf hi ok d)
      · rw [ite_eq_right d, outside2L, ite_eq_left hs, ite_eq_right untag, ite_eq_right tag,
          ite_eq_right (by simp [hb])]
        exact sparse_inner4_branch_extract driver2L trial_terminal2L hl hf hi hs hb ok

theorem projected_rel2L (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L) (hb : Cert.isB pi = true)
    (accepted : (dispatch2L vk c pi).runLog L = some true)
    (later : Later2L pi L)
    (recovered : ∀ front, Columns14.Internal.expand (Columns14.Internal.unpackHeader vk c pi) = some front →
      Recovered2L L c pi front) :
    ∃ w, Rel (accV dispatch2L vk) c w ∧ projected2L c pi L = some w := by
  obtain ⟨flag, _, valid, ok⟩ := terminal_accepted2L hb accepted
  obtain ⟨_, _, front, a, st, u, initial, last, r, eq, t, hexp, hfsz, hhdr, _, _, _, _, _, _,
    _, _, guard, _⟩ := accepted_opening2L ok
  have len : Verifier2L.minPhysicalSize ≤ pi.size := (layout2L_spec valid hexp).1
  obtain ⟨cs, tail0, poly1, T₀, T₁, facts, grid, result⟩ := (recovered front hexp).rows
  have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1
  simp only [Lvm6.V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs, ks⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := flag
  obtain ⟨h, checked⟩ := Shared.PrivateGrid.checked_packet live gs ks (header_key2L hfsz hhdr) result grid
  exact projected2L_of_facts outside clean (layout2L_upper valid) len later facts checked

attribute [local irreducible] price2L route2L verify2L layout2L trial_terminal2L

theorem recover_log2L (vk : Digest)
    (previous : Intermediate2L (fun L => BadOff L ∨ JointLate2L.Bad L)
      (FiatShamir.combined (price2L (route2L vk).events)) vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap) (ho : ¬ (BadOff L ∨ JointLate2L.Bad L))
    (small : joint (FiatShamir.combined (price2L (route2L vk).events)) L < 1)
    (ok : (Vwith dispatch2L vk c pi).runLog L = some true) :
    ∃ w, machineExtract2L c pi L = some w ∧ Rel (accV dispatch2L vk) c w := by
  obtain ⟨clean, budget, inner⟩ := joint_small (f := FiatShamir.combined (price2L (route2L vk).events)) (L := L) small
  have short : InDomFinal c pi L → pi.size < 2 ^ 64 :=
    fun d => lt_of_le_of_lt d.1 (by unfold outCap; decide)
  cases hs : isS pi
  · obtain ⟨w, hw, hr⟩ := V_W_runLog dispatch2L vk c pi hs ok
    refine ⟨w, ?_, hr⟩
    unfold machineExtract2L Unified.Machine.E
    split
    · next d => rw [Unified.Machine.witness_den trial_terminal2L c pi L (short d) hs, hw]
    · simp [outside2L, hs, hw]
  rw [V_S dispatch2L vk c pi hs] at ok
  cases hb : Cert.isB pi
  · rw [unchanged2L _ _ _ hb] at ok
    exact previous L c pi hl ho clean budget inner hs hb ok
  obtain ⟨flag, pos, layoutOk, accepted⟩ := terminal_accepted2L hb ok
  unfold FiatShamir.combined at budget
  have recovered := rows2L (vk := vk) (c := c) (pi := pi) hl (fun bad => ho (.inr bad)) clean
    (lt_of_le_of_lt le_self_add budget) flag layoutOk accepted
  unfold machineExtract2L Unified.Machine.E
  by_cases d : InDomFinal c pi L
  · obtain ⟨w, hw, hm⟩ := finish2L outside2L clean hb ok recovered
    refine ⟨w, ?_, hw⟩
    rw [ite_eq_left d, branch_den _ _ hs hb pos (short d), ite_eq_left rfl]
    exact hm d
  · have tags : Unified.tag pi = false ∧ JointInner.tag pi = false := by
      simp only [Cert.isB, beq_iff_eq] at hb
      simp [Unified.tag, JointInner.tag, hb]
    rw [ite_eq_right d, outside2L, ite_eq_left hs, tags.1, tags.2, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, ite_eq_left hb]
    obtain ⟨w, hw, eq⟩ := projected_rel2L outside2L clean hb ok (later_small2L clean hb ok) recovered
    exact ⟨w, eq, hw⟩

theorem certified2L : CertificateR XB.declared6B submission2L := by
  rw [submission2L_eq]
  let E := machineExtract2L
  let ext := Unified.Machine.machine trial_terminal2L
  have hε : (XB.submissionOfB dispatch2L E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε dispatch2L E ext
  have hδ : (XB.submissionOfB dispatch2L E ext).δ = 0 := submissionOf_δ dispatch2L E ext
  have run := Unified.Machine.computes trial_terminal2L trial_resources2L.1 outside2L
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε, acc_eq dispatch2L _ rfl rfl]
    exact variable_ks2L (load_budget small2L)
      (unifiedLaw2L (route2L vk).events)
      (query_bound2L vk) (recover_log2L vk (intermediate2L vk))
  · rw [hδ]
    exact complete dispatch2L _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, private_program_size2L⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end
end Packed674.S2.Submission2L
