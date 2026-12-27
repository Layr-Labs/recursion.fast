import UnifiedCharge
import PackedBundle0362
import SparsePack028
import SparsePack025

section ScopeUnifiedTerminalLaw
namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk

variable {L : Log} {q : ByteArray}

theorem unchained_skip (f : Dispatch) (h : ¬ Chain L q) (a : Digest) :
    (schedule (demands f)).issue L q a = .done false := by
  change (selectTest (demands f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    simp only [demands,ite_eq_right h,ite_self] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem unchained_plans (r : Policies) (ne : L ≠ []) (h : ¬ Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) = Plans.value (policies r) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := Future.key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (policies r) u (L ++ [(q,d)]) =
      Plans.funds (policies r) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip ((r u i).issue i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

attribute [local irreducible] policies packedPolicies Plans.value bindingCost

theorem terminal_separate (extra : Chain.Extras) {retro : Log → Prop} (hr : RetroLaw retro) :
    FiatShamir.TerminalSeparate (jointPotential extra (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (FiatShamir.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (FiatShamir.quiet_short L q h))
    have noChain : ¬ Chain L q := fun h => active (FiatShamir.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      apply active
      apply FiatShamir.quiet_odd
      rcases merkle_size h with e|e <;> rw [e]
    let r := packedPolicies extra
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (policies r) (L ++ [(q,d)]) +
      risk (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [jointPotential,withDomain,r]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    rw [unchained_plans r ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [jointPotential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost

theorem unifiedLaw (extra : Chain.Extras) {retro : Log → Prop} (hr : RetroLaw retro) :
    MaskLaw (FiatShamir.combined (jointPotential extra (bindingCost retro))) :=
  FiatShamir.combine (jointLaw extra retro hr) (terminal_separate extra hr)

end
end Packed674.Machine
end ScopeUnifiedTerminalLaw

section ScopeUnifiedSecurity
namespace Packed674.Unified
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 9000

theorem recursive_complete (S : Submission) (hV : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (hP : S.P = fun _ _ w => .ret (WitnessSending.encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  Lvm.T.complete dispatch S hV hq hP vk

theorem query_bound (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((Vwith dispatch vk c π).queries H).length ≤ qVlvm := by
  refine V_queries_le dispatch H ?_ vk c π
  intro k d p hs
  unfold dispatch
  split
  · exact (queries k d p H).trans (by decide)
  unfold JointInner.dispatch
  split
  · exact (JointInner.cost H k d p).trans (by decide)
  · exact Packed674.sparse_queries H k d p

/-- Only witness-sending and the pre-existing proof formats remain to be
    supplied by the fallback. The unified branch uses the actual query log. -/
theorem security_of_fallback (S : Submission) (hv : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (terminal : XIR) (legacy : Digest → Proof → Log → Option Wit) (vk : Digest)
    {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0}
    (law : MaskLaw (FiatShamir.combined f))
    (fallback : ∀ L c π, L.length ≤ logCap → ¬ off L → ¬ FullBad L →
      f L < 1 → μI_inner4 L < 1 → ¬ (isS π = true ∧ tag π = true) →
      (S.V vk c π).runLog L = some true →
      ∃ w, Machine.E terminal (Machine.outside legacy) c π L = some w ∧ Rel (S.acc vk) c w) :
    KS (Rel (S.acc vk)) (S.V vk) (Machine.E terminal (Machine.outside legacy))
      ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks load law (by rw [hv]; exact query_bound vk) ?_
  intro L c π hl ho small ok
  obtain ⟨clean,both,inner⟩ := joint_small small
  unfold FiatShamir.combined at both
  by_cases h : isS π = true ∧ tag π = true
  · exact FiatShamir.extract_log S hv hq terminal legacy vk c π L h.1 h.2 clean
      (lt_of_le_of_lt le_add_self both) ok
  exact fallback L c π hl ho clean (lt_of_le_of_lt le_self_add both) inner h ok

end Packed674.Unified
end ScopeUnifiedSecurity

section ScopeUnifiedLegacy
namespace Packed674.Unified.Machine
open Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open Lvm6.Inner4Ary.XDesc (decInner4 decOk4_main sizeIR_decInner4_le)
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable (terminal : XIR)
attribute [local irreducible] combined JointInner.View.decoder semXIR initStFinal checkLength decoder

theorem witness_den (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX (Packed674.Machine.program terminal combined) c π L = RecursionFast.WitnessSending.decode π := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  rw [Eden, den]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ]
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  have hfK := (parseFinalIR_flags c π L hπ s0 h0).1
  rw [Packed674.Machine.program, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 ho1 hfK
  have hk0 : rd s1.M rIsK = 0 := by
    by_contra hne
    have hs := hfK.mp hne
    rw [hW] at hs; cases hs
  rw [ite_eq_left hk0, wIR_sem _ s1 h1 (by rw [hw]; omega), ho1, hw, WitnessSending.decode]
  congr 1
  refine List.ext_getElem (by
    simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
    rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
  simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
  exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)

/-- The extra guard is the only program executed before the legacy decoder.
    Its temporary registers need not retain their initial values. -/
theorem legacy_den {vk c : Digest} {π : Proof} {L : Log} (hd : InDomFinal c π L)
    (hs : isS π = true) (hb : Cert.isB π = false) (pos : 0 < π.size)
    (accept : ∀ s : St, Inv s.M → s.o = #[] →
      XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
      π.size ≠ 166408 ∧
      ∃ w, decodeWit (semXIR (extractorInput c π L).toArray JointInner.View.decoder s).o.toList =
        some w ∧ Rel (accV sparseV vk) c w) :
    ∃ w, Eden XB.mem6B mpwX (Packed674.Machine.program terminal combined) c π L = some w ∧
      Rel (accV sparseV vk) c w := by
  have small : π.size < 2^64 := lt_of_le_of_lt hd.1 (by unfold outCap; decide)
  let inp := extractorInput c π L
  let s := initStFinal inp
  have inv : Inv s.M := initStFinal_inv inp
  let z := semXIR inp.toArray checkLength s
  have mem : z.M.size = XB.mem6B + mpwX * inp.length := (size_sem ..).trans (initStFinal_size inp)
  have empty : z.o = #[] := (sem_o inp.toArray checkLength s (by unfold checkLength; decide)).trans (initStFinal_o inp)
  obtain ⟨ne,w,hw,hr⟩ := accept z (inv_sem _ check_wf inv) empty mem.symm.le
  have zero := not_ne_iff.mp (mt (check_sem c π L s inv small).mp ne)
  refine ⟨w,?_,hr⟩
  rw [inner_den terminal combined hs hb pos small,combined,semXIR_seq,semXIR_ite,ite_eq_left zero]
  unfold z s inp at hw
  exact hw

end Packed674.Unified.Machine
end ScopeUnifiedLegacy

section ScopeUnifiedFallback
namespace Packed674.Unified
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The terminal may extract the same signed joint packet in both slots.
    The verifier on the children here is the full recursive dispatch. -/
def Finish (off : Log → Prop) (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π ρ, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    PolyInput π ρ L → isS ρ = true →
    Cert.isB ρ = true → V.flagB = true →
    highGuard ρ = true →
    (Packed674.Front.verify vk c ρ).runLog L = some true →
    ∃ w, Rel (accV dispatch vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)

theorem fits {vk c : Digest} {p : Signed} (h : accV dispatch vk c p = true) : SFits p := by
  have heq : (XB.submissionOfB dispatch (EXFinal (accV dispatch)) extXFinal).acc = accV dispatch :=
    acc_eq dispatch _ rfl rfl
  rw [← heq] at h
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) h

/-- Out-of-domain search uses the authenticated header of each proof format.
    Only the terminal branch can require the extended acceptance predicate. -/
def legacy (terminal : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π then
    if JointInner.tag π then
      match JointInner.parse π with
      | none => none
      | some p => extractor terminal (accV sparseV) c (if c = p.a then p.left else p.right) L
    else if Cert.isB π then search (accV dispatch) (hdrKeyFinal π) c
    else extractor terminal (accV sparseV) c π L
  else WitnessSending.decode π

theorem sound (S : Submission) (hv : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    {off : Log → Prop} (load : LoadBudget off) (terminal : XIR) (vk : Digest)
    {f : Log → ℝ≥0} (law : MaskLaw (FiatShamir.combined f)) (finish : Finish off terminal f vk) :
    KS (Rel (S.acc vk)) (S.V vk)
      (Machine.E terminal (Machine.outside (legacy terminal))) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine security_of_fallback S hv hq terminal (legacy terminal) vk load law ?_
  intro L c π hl ho hf ht hi old hacc
  rw [hv] at hacc
  rw [acc_eq dispatch S hv hq]
  have small : InDomFinal c π L → π.size < 2^64 :=
    fun d => lt_of_le_of_lt d.1 (by unfold outCap; decide)
  have no : (isS π && tag π) ≠ true := by simpa only [Ne,Bool.and_eq_true] using old
  simp only [Machine.E,Machine.outside,ite_eq_right no]
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog dispatch vk c π hs hacc
    refine ⟨w,?_,hr⟩
    split
    · next d => rw [Machine.witness_den terminal c π L (small d) hs,hw]
    · simp [legacy,hs,hw]
  have untag : tag π ≠ true := fun h => old ⟨hs,h⟩
  rw [V_S dispatch vk c π hs,dispatch,ite_eq_right untag,JointInner.dispatch] at hacc
  split at hacc
  · next eq =>
    have hb : Cert.isB π = false := by
      simp only [JointInner.tag,beq_iff_eq] at eq
      simp [Cert.isB,eq]
    by_cases d : InDomFinal c π L
    · have pos : 0 < π.size := by
        unfold JointInner.verify at hacc
        split at hacc
        · simp [OProg.runLog] at hacc
        next p h => rw [(JointInner.View.parsed_pair h).1]; decide
      obtain ⟨w,he,hr⟩ := Machine.legacy_den terminal d hs hb pos
        (JointInner.View.joint_from hf hi hacc d)
      exact ⟨w,by rw [ite_eq_left d]; exact he,lift_rel (JointInner.lift_rel hr)⟩
    · obtain ⟨w,he,hr⟩ := JointInner.extract_ok terminal hl hf hi hacc
      refine ⟨w,?_,lift_rel (JointInner.lift_rel hr)⟩
      rw [ite_eq_right d,legacy,ite_eq_left hs,ite_eq_left eq]
      exact he
  rename_i eq
  cases hb : Cert.isB π
  · rw [sparse_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    by_cases d : InDomFinal c π L
    · have pos := (Inner4Ary.VInner4Fast_guardGate_accept hacc).1
      obtain ⟨w,he,hr⟩ := Machine.legacy_den terminal d hs hb (by omega)
        (JointInner.View.ordinary_from hf hi hacc d)
      exact ⟨w,by rw [ite_eq_left d]; exact he,lift_rel (JointInner.lift_rel hr)⟩
    · obtain ⟨w,he,hr⟩ := sparse_inner4_branch_extract terminal hl hf hi hs hb hacc
      exact ⟨w,by simp [legacy,d,hs,hb,eq,he],lift_rel (JointInner.lift_rel hr)⟩
  · unfold sparseV at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,len,key⟩ := hg
      have pos : 0 < π.size := by omega
      have unique : (L.map Prod.snd).Nodup := Classical.byContradiction fun bad =>
        hf (.inr (.inl bad))
      obtain ⟨ρ,input,magic,mode,guarded,verified⟩ := PolyPack.body_accept len unique hacc
      obtain ⟨w,hw,hm⟩ := finish L c π ρ hl ho hf ht input magic mode flag guarded verified
      by_cases d : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [ite_eq_left d,terminal_den _ _ hs hb pos (small d)]
        exact hm d
      · rw [ite_eq_right d,legacy,ite_eq_left hs,ite_eq_right eq,ite_eq_left hb,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => fits hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

end Packed674.Unified
end ScopeUnifiedFallback
