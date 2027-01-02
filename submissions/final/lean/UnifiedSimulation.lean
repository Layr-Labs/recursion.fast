import UnifiedForest
import UnifiedDecoderSound
import UnifiedRefinement
import UnifiedEntry
import UnifiedCharge
import PackedBundle0362
import JointDispatch
section
section ScopeUnifiedSimulation
namespace Packed674.FiatShamir
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open Lvm6.Inner4Ary.Whir4Ext
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal
open Lvm6.V (Val replay replayP tt keepPs addPs)
open Transcript (digestBytes_size win_digestBytes_append find_index_of_find?_some idx_lt_of_inWins4)
theorem recovery_at {L : Log} (hb : ¬ FullBad4 L) (small : jointPotential L < 1)
    (vk : Digest) (π : Proof) : Unified.Machine.RecoveryAt vk π L := by
  classical
  intro h read _key valid ns det check _off _caps _sources
  obtain ⟨run,guard,_⟩ := Unified.decision_checks check
  obtain ⟨hSL,hSP,_,_⟩ := guardInner4All_ok guard
  have low : Transcript.sumT4 terminalFormat hSL hSP L < 1 := by
    unfold jointPotential Transcript.potential at small
    rw [ite_eq_right hb,dite_eq_left ⟨hSL,hSP⟩] at small
    exact small
  have seed := seed_valid read valid
  let x : Pair := (Unified.nodeHeader h, Unified.treeHeader h)
  obtain ⟨e0,e1,q0,q1,all⟩ := det
  obtain ⟨i,_,hi,eq0⟩ := find_index_of_find?_some q0
  obtain ⟨j,_,hj,eq1⟩ := find_index_of_find?_some q1
  simp only [decide_eq_true_eq] at eq0 eq1
  rcases e0 with ⟨_,a0⟩
  rcases e1 with ⟨_,a1⟩
  simp only at eq0 eq1
  subst eq0
  subst eq1
  have sz : (Lvm.digestBytes a0 ++ Unified.transcriptHeader h).size ≤ queryCap := by
    rw [ByteArray.size_append,digestBytes_size,seed.2.1]; decide
  have lo : 32 ≤ (Lvm.digestBytes a0 ++ Unified.transcriptHeader h).size := by
    rw [ByteArray.size_append,digestBytes_size]; omega
  have win := inWins4_fs_state lo sz
  rw [win_digestBytes_append] at win
  have root : IsNode4 L j (.prog 0 x ⟨argument 0 x, [], []⟩) :=
    Transcript.IsNode4.seed (idx_lt_of_inWins4 hb hi hj win) hi hj sz seed
  let start : NS4 := ⟨Unified.headerBytes,ByteArray.empty,a1,[],[],[]⟩
  have walk : (walk4 h.wire Unified.shape.levels Unified.schedule start
      (fun s => .ret (decide (s = ns)))).runLog L = some true := by
    unfold start
    rw [all]; simp [OProg.runLog]
  have aligned : openBufAlignedAux4 Unified.schedule true = true := by decide +kernel
  obtain ⟨nsFin,mid,eq,vals,buf,simulate⟩ :=
    Transcript.walk4_walkSim (fmt := terminalFormat) (b := 0) (x := x) hb h.wire Unified.shape.levels
      (fun l hl => by simp [Unified.shape] at hl; rcases hl with rfl | rfl <;> decide)
      Unified.schedule true start _ aligned (fun _ => rfl) walk
  simp only [OProg.runLog,Option.some.injEq,decide_eq_true_eq] at eq
  subst nsFin
  have replayed : replay (argument 0 x) (valsOfNV4 h.wire ns.acc) = true := by
    rw [argument,← runVF4_eq_replay (Unified.twin hSL hSP x.1 x.2)]
    exact run
  rw [vals,show valsOfNV4 h.wire start.acc = [] from rfl,List.nil_append,Lvm6.V.replay_eq] at replayed
  have trace : replayP (argument 0 x) mid = some (true,[]) := by
    cases hr : replayP (argument 0 x) mid with
    | none => rw [hr] at replayed; simp at replayed
    | some pr =>
      rw [hr] at replayed
      rcases pr with ⟨ok,rst⟩
      cases rst with
      | cons _ _ => simp at replayed
      | nil => simp at replayed; subst replayed; rfl
  have init : Transcript.WalkSim4W terminalFormat L h.wire 0 x start (Unified.schedule.flatMap rdWidths4Item) mid := ⟨{
    j := j, s := ⟨argument 0 x,[],[]⟩, h_cur := [], p_cur := argument 0 x,
    rds := [], capBytes := [], hNode := root, hj := ⟨_,hj⟩,
    hOpens := Relation.ReflTransGen.refl, hRds := rfl, hRdsLen := fun _ h => (by cases h),
    hWidths := rfl, hCapsLen := rfl, hCommits := rfl, hCapEq := fun _ h => (by simp [start] at h),
    hEvAcc := List.Forall₂.nil, hReplay := trace }⟩
  obtain ⟨last⟩ := simulate init
  have done := Transcript.rds_nil_of_buf_zero last buf
  have rep := last.hReplay
  rw [done] at rep
  simp only [List.map_nil,List.nil_append] at rep
  cases terminal : last.p_cur with
  | ret ok =>
    rw [terminal] at rep
    simp only [Lvm6.V.replayP,Option.some.injEq,Prod.mk.injEq] at rep
    obtain ⟨rfl,_⟩ := rep
    have result := Transcript.of_return terminalFormat hSL hSP hb low last.hNode
      (h := last.h_cur) ⟨terminal ▸ last.hOpens,fun _ _ _ a => by cases a⟩
    refine ⟨last.h_cur,⟨?_,last.hCommits,?_⟩,result⟩
    · have corr := last.hEvAcc
      rw [done] at corr
      simpa using corr
    · intro idx hi
      obtain ⟨co,ht,lv,lb,cb,cap,_,_,wire,_,_,word⟩ := last.hCapEq idx hi
      exact ⟨co,ht,lv,lb,cap,wire ▸ word⟩
  | fail | read _ | sample _ | grind _ _ | commit _ _ _ | query _ _ _ =>
    rw [terminal] at rep; simp [Lvm6.V.replayP] at rep
end Packed674.FiatShamir
end ScopeUnifiedSimulation
section ScopeUnifiedLogSound
namespace Packed674.FiatShamir
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open RecursionFast.WitnessSending Lvm6.UnifiedPot
open Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem extract_log (S : Submission) (hv : S.V = Vwith dispatch) (qv : S.qV = qVlvm)
    (terminal : XIR) (legacy : Digest → Proof → Log → Option Wit)
    (vk c : Digest) (π : Proof) (L : Log)
    (hs : isS π = true) (tagged : tag π = true)
    (clean : ¬ FullBad L) (small : jointPotential L < 1)
    (ok : (S.V vk c π).runLog L = some true) :
    ∃ w, Unified.Machine.E terminal (Unified.Machine.outside legacy) c π L = some w ∧
      Rel (S.acc vk) c w := by
  rw [hv,V_S dispatch vk c π hs,dispatch,ite_eq_left tagged] at ok
  exact Unified.Machine.entry_sound S hv qv (inner_accepts S hv qv) terminal legacy vk c π L hs tagged
    (BipBridge.notStateHit_of_notFullBad clean)
    (recovery_at (not_fullBad4_of_not_fullBad clean) small vk π) ok
end Packed674.FiatShamir
end ScopeUnifiedLogSound
end
section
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
      exact active (FiatShamir.quiet_odd L q (merkle_size h).odd)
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
theorem legacy_den {base : SProg} {vk c : Digest} {π : Proof} {L : Log} (hd : InDomFinal c π L)
    (hs : isS π = true) (hb : Cert.isB π = false) (pos : 0 < π.size)
    (accept : ∀ s : St, Inv s.M → s.o = #[] →
      XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
      π.size ≠ 166408 ∧
      ∃ w, decodeWit (semXIR (extractorInput c π L).toArray JointInner.View.decoder s).o.toList =
        some w ∧ Rel (accV base vk) c w) :
    ∃ w, Eden XB.mem6B mpwX (Packed674.Machine.program terminal combined) c π L = some w ∧
      Rel (accV base vk) c w := by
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
  rw [branch_den terminal combined hs hb pos small, ite_eq_right Bool.false_ne_true,
    combined, semXIR_seq, semXIR_ite, ite_eq_left zero]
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
def Finish (off : Log → Prop) (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    SparseInput π → isS (Chain.sparseRestore π) = true →
    Cert.isB (Chain.sparseRestore π) = true → V.flagB = true →
    highGuard (Chain.sparseRestore π) = true →
    (Packed674.Front.verify vk c (Chain.sparseRestore π)).runLog L = some true →
    ∃ w, Rel (accV dispatch vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)
theorem fits {vk c : Digest} {p : Signed} (h : accV dispatch vk c p = true) : SFits p := by
  have heq : (XB.submissionOfB dispatch (EXFinal (accV dispatch)) extXFinal).acc = accV dispatch :=
    acc_eq dispatch _ rfl rfl
  rw [← heq] at h
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) h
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
  simp only [Machine.E,Machine.outside,Machine.outsideWith,ite_eq_right no]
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
        (JointInner.View.joint_from sparseInner hf hi hacc d)
      exact ⟨w,by rw [ite_eq_left d]; exact he,lift_rel (JointInner.lift_rel hr)⟩
    · obtain ⟨w,he,hr⟩ := JointInner.extract_ok sparseInner terminal hl hf hi hacc
      refine ⟨w,?_,lift_rel (JointInner.lift_rel hr)⟩
      rw [ite_eq_right d,legacy,ite_eq_left hs,ite_eq_left eq]
      exact he
  rename_i eq
  cases hb : Cert.isB π
  · rw [sparse_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    by_cases d : InDomFinal c π L
    · have pos := (Inner4Ary.VInner4Fast_guardGate_accept hacc).1
      obtain ⟨w,he,hr⟩ := Machine.legacy_den terminal d hs hb (by omega)
        (JointInner.View.ordinary_from sparseInner hf hi hacc d)
      exact ⟨w,by rw [ite_eq_left d]; exact he,lift_rel (JointInner.lift_rel hr)⟩
    · obtain ⟨w,he,hr⟩ := sparse_inner4_branch_extract sparseInner terminal hl hf hi hs hb hacc
      exact ⟨w,by simpa [legacy,d,hs,hb,eq,sparseInner] using he,lift_rel (JointInner.lift_rel hr)⟩
  · unfold sparseV at hacc
    rw [ite_eq_left hb] at hacc
    dsimp only at hacc
    simp only [Chain.sparseRestoreFast_eq] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,check,magic,mode,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := finish L c π hl ho hf ht (sparse_checked_fast π check) magic mode flag guarded (limit_accept L _ _ hacc)
      by_cases d : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [ite_eq_left d,branch_den _ _ hs hb pos (small d), ite_eq_left rfl]
        exact hm d
      · rw [ite_eq_right d,legacy,ite_eq_left hs,ite_eq_right eq,ite_eq_left hb,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => fits hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc
end Packed674.Unified
end ScopeUnifiedFallback
end
