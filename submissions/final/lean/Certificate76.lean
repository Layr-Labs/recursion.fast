import Legacy76
import Evidence76
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
variable (plan : Option Checked) (child code : XIR) (projected : Extract)
def candidate := PublicMachine.submissionOf76 (program plan) (extract plan child code projected)
  (PublicMachine.machine child code)
structure Recovery (off : Log → Prop) (price : Log → ℝ≥0) (vk : Digest) : Prop where
  intermediate : ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L →
    price L < 1 → μI_inner4 L < 1 → isS pi = true → Cert.isB pi = false →
    Unified.tag pi = true → (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true →
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w
  terminal : ∀ (t : Checked), plan = some t → ∀ L c pi, L.length ≤ logCap → ¬ off L →
    ¬ FullBad L → price L < 1 → μI_inner4 L < 1 → isS pi = true → Cert.isB pi = true →
    (verify t.val vk c pi).runLog L = some true →
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w
theorem recovery_log {off : Log → Prop} {price : Log → ℝ≥0} {vk : Digest}
    (recover : Recovery plan child code projected off price vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap)
    (ho : ¬ off L) (small : joint price L < 1)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨clean,budget,inner⟩ := joint_small small
  cases hs : isS pi
  · exact witness plan child code projected vk c pi L hs ok
  cases hb : Cert.isB pi
  · by_cases tag : Unified.tag pi = true
    · rw [V_S _ _ _ _ hs,program,dispatch,ite_eq_right (by simp [hb]),ite_eq_left tag] at ok
      exact recover.intermediate L c pi hl ho clean budget inner hs hb tag ok
    · exact ordinary plan child code projected vk c pi L hl clean inner hs hb tag ok
  · obtain ⟨t,ht,run⟩ := selected hs hb ok
    exact recover.terminal t ht L c pi hl ho clean budget inner hs hb run
theorem assemble (hc : PublicMachine.ChildOk child) (ht : PublicMachine.TerminalOk76 code)
    (size : sizeIR code + sizeIR child ≤ 613583)
    (off : Log → Prop) (load : LoadBudget off) (price : Digest → Log → ℝ≥0)
    (law : ∀ vk, Columns14.JointDomain.MaskLaw (price vk))
    (recover : ∀ vk, Recovery plan child code projected off (price vk) vk) :
    CertificateR PublicMachine.declared76 (candidate plan child code projected) := by
  unfold candidate
  let E := extract plan child code projected
  let ext := PublicMachine.machine child code
  have hε : (PublicMachine.submissionOf76 (program plan) E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε (program plan) E ext
  have hδ : (PublicMachine.submissionOf76 (program plan) E ext).δ = 0 := submissionOf_δ (program plan) E ext
  have run := PublicMachine.computes child code hc ht (outside plan code projected)
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε,acc_eq (program plan) _ rfl rfl]
    exact Columns14.JointDomain.variable_ks load (law vk)
      (fun H c pi => bound plan vk c pi H) (recovery_log plan child code projected (recover vk))
  · rw [hδ]
    exact fallback_ok plan _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, ?_⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.fuel76, extractorBudget]; omega
    · change (PublicMachine.machine child code).body.size ≤ progCap
      rw [PublicMachine.program_words,progCap]
      omega
  · refine ⟨?_, by simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76]; push_cast; norm_num
    · simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76, PublicMachine.fuel76]
    · simp only [PublicMachine.declared76, extractorBudget]; omega
end Trial.Entry.Public
end
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.Inner4Ary
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {plan : Option Checked} {child code : XIR} {projected : Extract}
  {vk c : Digest} {pi : Proof} {L : Log}
theorem child_header (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true) :
    ∃ h, Unified.parse pi = some h ∧ h.wire = pi ∧ h.vk = vk ∧
      Unified.readDigestAt pi 72 = vk ∧ (c = h.A ∨ c = h.B) ∧ pi.size = 161872 ∧
      (Trial.Replay.replay76 h).runLog L = some true := by
  unfold Unified.verify at ok
  cases read : Unified.parse pi with
  | none => simp [read,OProg.runLog] at ok
  | some h =>
    simp only [read,Joint.select] at ok
    split at ok
    next key =>
      split at ok
      next member =>
        have fields : h.wire = pi ∧ h.vk = Unified.readDigestAt pi 72 := by
          unfold Unified.parse at read
          split_ifs at read
          cases Option.some.inj read
          exact ⟨rfl,rfl⟩
        refine ⟨h,rfl,fields.1,key,fields.2.symm.trans key,member,?_,ok⟩
        rw [← fields.1]
        dsimp only [Trial.Replay.replay76] at ok
        split at ok
        next valid =>
          simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
          exact valid.1.1.1
        · simp [OProg.runLog] at ok
      · simp [OProg.runLog] at ok
    · simp [OProg.runLog] at ok
theorem child_branch (hs : isS pi = true) (hb : Cert.isB pi = false)
    (tag : Unified.tag pi = true)
    (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true)
    (existsW : ∃ w, Rel (accV (program plan) vk) c w)
    (decode : InDomFinal c pi L → ∀ s : St, Inv s.M → s.o = #[] →
      XB.mem6B + mpwX * (extractorInput c pi L).length ≤ s.M.size →
      ∃ w, decodeWit (semXIR (extractorInput c pi L).toArray child s).o.toList = some w ∧
        Rel (accV (program plan) vk) c w) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨_,_,_,_,key,_,sz,_⟩ := child_header ok
  unfold extract PublicMachine.E
  by_cases hd : InDomFinal c pi L
  · have small : pi.size < 2^64 := by rw [sz]; decide
    rw [ite_eq_left hd,branch_den code (PublicMachine.combined child) hs hb
      (by rw [sz]; decide) small,ite_eq_right Bool.false_ne_true]
    let inp := extractorInput c pi L
    let s := initStFinal inp
    have inv : Inv s.M := initStFinal_inv inp
    have test := (PublicMachine.check_sem c pi L s inv small).mpr sz
    rw [PublicMachine.combined,semXIR_seq,semXIR_ite,ite_eq_right test]
    let z := semXIR inp.toArray PublicMachine.checkLength s
    have mem : z.M.size = XB.mem6B + mpwX * inp.length := (size_sem ..).trans (initStFinal_size inp)
    have empty : z.o = #[] := (sem_o inp.toArray PublicMachine.checkLength s (by decide)).trans
      (initStFinal_o inp)
    exact decode hd z (inv_sem _ PublicMachine.check_wf inv) empty mem.symm.le
  · rw [ite_eq_right hd,outside,ite_eq_left hs,ite_eq_left tag,key]
    let S := candidate plan child code projected
    have eq : S.acc = accV (program plan) := acc_eq (program plan) _ rfl rfl
    rw [← eq] at existsW ⊢
    exact search_spec_acc (A := S.acc) (vk := vk) (c := c)
      (fun _ _ hp => sFits_of_acc (S := S) (by change 16384 ≤ 2^16; decide) hp) existsW
theorem terminal_branch (hs : isS pi = true) (hb : Cert.isB pi = true)
    (pos : 0 < pi.size)
    (decode : InDomFinal c pi L →
      let inp := extractorInput c pi L
      ∃ w, decodeWit (semXIR inp.toArray code (initStFinal inp)).o.toList = some w ∧
        Rel (accV (program plan) vk) c w)
    (large : ¬ InDomFinal c pi L →
      ∃ w, projected c pi L = some w ∧ Rel (accV (program plan) vk) c w) :
    ∃ w, extract plan child code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  unfold extract PublicMachine.E
  by_cases hd : InDomFinal c pi L
  · have small : pi.size < 2^64 := lt_of_le_of_lt hd.1 (by unfold outCap; decide)
    rw [ite_eq_left hd,branch_den code (PublicMachine.combined child) hs hb pos small,ite_eq_left rfl]
    exact decode hd
  · have tags : Unified.tag pi = false ∧ JointInner.tag pi = false := by
      simp only [Cert.isB,beq_iff_eq] at hb
      simp [Unified.tag,JointInner.tag,hb]
    rw [ite_eq_right hd,outside,ite_eq_left hs,tags.1,tags.2,
      ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,ite_eq_left hb]
    exact large hd
end Trial.Entry.Public
end
