import ColumnProjection
import ColumnInputs
import ColumnChain
import PackedBundle0308
import PackedBundle0338
import CompactWitness
import ColumnProgram
import TerminalWiring

/-! ## Front -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option autoImplicit false

/-- Run the production compact front against the new seed and pass its logical
claim to the shortened reader. The callback also allows a differential test
of the reduced equation before timing the public MLE evaluation. -/
def afterSeedWith (live : Bool) (capture : Hdr → VF Compact.Result) (front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  let ns : NS := ⟨840,c.pending,c.st,[],[],[],0⟩
  driveN front [] Front.schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    match (VF.guard live (capture x)) front last.acc.reverse with
    | some (r,[]) =>
      let target := (r.outputs x).1
      let cursor := { c with st := last.st, pending := last.buf }
      ((Reader.opening14 Front.packedSize target initial).run.run cursor).bind fun result =>
        match result.1 with
        | some eq => .ret (check x r eq)
        | none => .ret false
    | _ => .ret false

def afterSeed14 := afterSeedWith Unified.Terminal.liveOk (Compact.capture Compact.eval)

def verifyWith (vk stmt : Digest) (pi : ByteArray) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  -- The extractor reads two words past the bounded front window.
  if pi.size < shortFrontBytes + 16 then .ret false else
  match Input.restore pi, Front.expand pi with
  | some logical, some front =>
    let hdr := front.extract 0 840
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk stmt hdr &&
        (Extractor.replayPrefix pi == Machine.Chain.virtualPrefix logical front) then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := logical, st, k := Front.packedSize, path := Front.packedSize+13768 }
      ((Packed674.Wire.seed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => afterSeed14 front r.2 initial check
        | none => .ret false
    else .ret false
  | _, _ => .ret false

theorem extractor_window (vk stmt : Digest) (pi : ByteArray)
    (check : Hdr → Compact.Result → Equation → Bool) (tr : List (ByteArray × Digest))
    (ok : (verifyWith vk stmt pi check).runSeq tr = some true) :
    shortFrontBytes + 16 ≤ pi.size := by
  by_contra! h
  rw [verifyWith,ite_eq_left h] at ok
  cases tr <;> simp [OProg.runSeq] at ok

def verify14 (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  limit qVlvm (verifyWith vk stmt pi fun x r eq => project14 (r.claim x) eq == eq.required)

def fastCheck (_ : Hdr) (r : Compact.Result) (eq : Equation) : Bool :=
  r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
    eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) && cachedProject r eq == eq.required

def verifyFast14 (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  limit qVlvm (verifyWith vk stmt pi fastCheck)

theorem queries14 (H : ByteArray → Digest) (vk stmt : Digest) (pi : ByteArray) :
    ((verify14 vk stmt pi).queries H).length ≤ qVlvm :=
  limit_queries H _ _

theorem queriesFast14 (H : ByteArray → Digest) (vk stmt : Digest) (pi : ByteArray) :
    ((verifyFast14 vk stmt pi).queries H).length ≤ qVlvm :=
  limit_queries H _ _

end Packed674.Columns14

end

/-! ## Accepted -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

abbrev Check := Hdr → Compact.Result → Equation → Bool
attribute [local irreducible] Compact.eval Unified.Terminal.liveOk Front.expand Input.restore Reader.opening14 Compact.capture Front.schedule P17B driveN Packed674.Wire.seed

/-- All views of the accepted proof, including the original machine input,
the restored wire and the compact circuit front. -/
structure Accepted (L : Log) (vk c : Digest) (pi : Proof) (check : Check) : Prop where
  window : shortFrontBytes + 16 ≤ pi.size
  start : ∃ logical front a st u initial,
    Input.restore pi = some logical ∧ Front.expand pi = some front ∧
    front.size = Front.logicalSize ∧
    hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (front.extract 0 840) = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ front.extract 0 840,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (Packed674.Wire.seed .first)
      {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768} initial u ∧
    Extractor.replayPrefix pi = Machine.Chain.virtualPrefix logical front ∧
    (afterSeed14 front u initial check).runLog L = some true

theorem accepted {L : Log} {vk c : Digest} {pi : Proof} {check : Check}
    (h : (verifyWith vk c pi check).runLog L = some true) : Accepted L vk c pi check := by
  unfold verifyWith at h
  split at h
  · cases h
  next room =>
    refine ⟨by omega,?_⟩
    split at h
    · next logical front he hf =>
      dsimp only at h
      split at h
      next checked =>
        obtain ⟨valid,same⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨a,ha,h₁⟩ := Layer.query_inv h
        obtain ⟨st,hst,h₂⟩ := Layer.query_inv h₁
        obtain ⟨⟨initial,u⟩,seed,rest⟩ := Packed674.Wire.bind_inv h₂
        cases initial with
        | none => cases rest
        | some v =>
          have len := Front.expand_size hf
          have sz : 8 ≤ (front.extract 0 840).size := by simp [ByteArray.size_extract,len,Front.logicalSize]
          obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
          exact ⟨logical,front,a,st,u,v,he,hf,len,valid,ha,hst,⟨_,chain_start hi sz valid,hst⟩,seed,beq_iff_eq.mp same,rest⟩
      next => cases h
    · cases h

theorem after_seed (active : Bool) (capture : Hdr → VF Compact.Result) {L : Log} {front : ByteArray} {u : Packed674.Wire.Cursor}
    {initial : Digest × Array Sample} {check : Check}
    (h : (afterSeedWith active capture front u initial check).runLog L = some true) :
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    ∃ last : NS, ∃ r : Compact.Result, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      active = true ∧
      capture x front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (Reader.opening14 Front.packedSize (r.outputs x).1 initial)
        {u with st := last.st,pending := last.buf} eq t ∧ check x r eq = true := by
  unfold afterSeedWith at h
  obtain ⟨last,hk,ha,hr⟩ := Front.walk_tracks front Front.schedule Front.simple_schedule (Front.startState u) _ h
  dsimp only at hk
  split at hk
  · cases hk
  next ok =>
    simp at ok
    split at hk
    next r claim =>
      have live := Front.live_guard claim
      rw [live] at claim
      obtain ⟨⟨result,t⟩,success,accept⟩ := Packed674.Wire.bind_inv hk
      cases result with
      | none => cases accept
      | some eq =>
        exact ⟨last,r,eq,t,ha,hr,ok.1,ok.2,live,claim,success,Option.some.inj accept⟩
    next => cases hk

end Packed674.Columns14

end

/-! ## Wiring -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.V Lvm6.X Lvm6.CompactB
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

attribute [local irreducible] liveOk liveLay Compact.eval Compact.capture Front.expand Reader.opening14
  fastProject semXIR decodeWit Install.finish Unified.Emit.packet

/-- Claims recovered from any candidate tuple use only base-field limbs.
This includes the zero pages outside the physical rectangle. -/
theorem low_recovered (z : Idx → E2) (i : Nat) (_ : i < 2^21) :
    recover z i ∈ Lvm6.Subfield32.low := by
  unfold recover restore
  split
  · unfold expand
    split
    · exact decode_low ..
    · exact zero_mem _
  · exact zero_mem _

theorem fastCheck_spec {x : Hdr} {r : Compact.Result} {eq : Equation}
    (ok : fastCheck x r eq = true) :
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 (r.claim x) eq = eq.required := by
  simp only [fastCheck,cachedProject_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hb,ht⟩,len⟩,sz⟩,valid⟩ := ok
  have n : eq.alphas.toList.length = 12 := by rw [Array.length_toList,len]
  exact ⟨n,sz,(fastProject_eq x r (r.mle x) eq n sz hb ht).symm.trans valid⟩

theorem fastCheck_weight {x : Hdr} {r : Compact.Result} {eq : Equation}
    (ok : fastCheck x r eq = true) (a b c : BEEP.Block)
    (ha : eq.alphas.toList = a.alphas ++ b.alphas ++ c.alphas) :
    eq.required.toE2 =
      BEEP.projected a (initialWeight (r.claim x) eq.lambda.toE2) (BEEP.baseView b c eq.poly) := by
  obtain ⟨_,sz,he⟩ := fastCheck_spec ok
  rw [← he,project14_weight _ (r.mle x) a b c eq sz ha]

theorem fast_accepted {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verifyFast14 vk c pi).runLog L = some true) :
    Accepted L vk c pi fastCheck :=
  accepted (limit_accept L _ qVlvm h)

theorem Accepted.live {L : Log} {vk c : Digest} {pi : Proof} {check : Check}
    (ok : Accepted L vk c pi check) : liveOk = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rest⟩ := ok.start
  obtain ⟨_,_,_,_,_,_,_,_,live,_⟩ := after_seed liveOk (Compact.capture Compact.eval) rest
  exact live

/-- The same compact circuit checks the child packets for both layouts. -/
theorem checked14 {L : Log} {vk c : Digest} {pi front : Proof} {q : Stack}
    (ok : Accepted L vk c pi fastCheck) (flag : V.flagB = true)
    (expanded : Front.expand pi = some front)
    (good : Grid.Compact.good Compact.columns liveLay (hdrView P17B (hdrBytesB front)) q) :
    ∃ h, Unified.Emit.Checked vk c q h := by
  obtain ⟨_,base,aliasesOK,_⟩ := live_sound ok.live
  obtain ⟨_,f,_,_,_,_,_,hf,_,header,_⟩ := ok.start
  have e := Option.some.inj (hf.symm.trans expanded)
  subst f
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  exact grid_checked (expanded_header expanded header) gs ks base aliasesOK good

theorem emit14 {L : Log} {vk c : Digest} {pi front : Proof}
    (ok : (verifyFast14 vk c pi).runLog L = some true) (flag : V.flagB = true)
    (expanded : Front.expand pi = some front)
    (I : Array Word) (s : X.St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    (good : Grid.Compact.good Compact.columns liveLay (hdrView P17B (hdrBytesB front))
      (recover (extend (extract T)))) :
    ∃ w, Rel (accV Unified.dispatch vk) c w ∧
      decodeWit (semXIR I Install.finish s).o.toList = some w := by
  obtain ⟨h,checked⟩ := checked14 (fast_accepted ok) flag expanded good
  exact ⟨_,checked.rel,Install.finish_sem I s hs hz empty T hd atMem checked⟩

end Packed674.Columns14

end

/-! ## Submission -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip Lvm6.CombinedCert Lvm6.CompactB Lvm.Nb
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Only tag 3 changes. All intermediate proofs retain the existing verifier. -/
def dispatch : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ hdrKey6BC pi = vk then verifyFast14 vk c pi
    else .ret false
  else Unified.dispatch vk c pi

theorem unchanged (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    dispatch vk c pi = Unified.dispatch vk c pi := by simp [dispatch,h]

theorem query_bound (vk : Digest) (H : ByteArray → Digest) (c : Digest) (pi : Proof) :
    ((Vwith dispatch vk c pi).queries H).length ≤ qVlvm := by
  refine V_queries_le dispatch H ?_ vk c pi
  intro k d p hs
  unfold dispatch
  split
  · split
    · exact queriesFast14 H k d p
    · exact Nat.zero_le _
  · have old := Unified.query_bound k H d p
    rw [V_S Unified.dispatch k d p hs] at old
    exact old

theorem terminal_accepted {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Cert.isB pi = true) (ok : (dispatch vk c pi).runLog L = some true) :
    V.flagB = true ∧ 0 < pi.size ∧ hdrKey6BC pi = vk ∧ Accepted L vk c pi fastCheck := by
  rw [dispatch,ite_eq_left hb] at ok
  split at ok
  next guard => exact ⟨guard.1,guard.2.1,guard.2.2,fast_accepted ok⟩
  · cases ok

/-- Out-of-domain search uses the verifier for this layout. -/
def outside (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  if isS pi then
    if Unified.tag pi then search (accV dispatch) (Unified.readDigestAt pi 72) c
    else if JointInner.tag pi then
      match JointInner.parse pi with
      | none => none
      | some p => extractor Input.terminal (accV dispatch) c (if c = p.a then p.left else p.right) L
    else if Cert.isB pi then search (accV dispatch) (hdrKeyFinal pi) c
    else extractor Input.terminal (accV dispatch) c pi L
  else WitnessSending.decode pi

def machineExtract := Unified.Machine.E Input.terminal outside

def submission : Submission :=
  { XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Input.terminal) with
    V := VTw.VwithS dispatch }

theorem submission_eq :
    submission = XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Input.terminal) := by
  simp only [submission,VTw.VwithS_eq,VTw.VwithT_eq]
  rfl

theorem computes : Computes submission.ext submission.E submission.fuel := by
  rw [submission_eq]
  exact Unified.Machine.computes Input.terminal Input.resources.1 outside

theorem complete14 (vk : Digest) :
    CompleteWithError (Rel (submission.acc vk)) (submission.P vk) (submission.V vk) submission.δ := by
  have zero : submission.δ = 0 := rfl
  rw [zero,submission_eq]
  exact complete dispatch _ rfl rfl rfl vk

open Lvm.FS Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext

theorem fits {vk c : Digest} {p : Signed} (h : accV dispatch vk c p = true) : SFits p := by
  have heq : (XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Input.terminal)).acc =
      accV dispatch := acc_eq dispatch _ rfl rfl
  rw [← heq] at h
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) h

/-- On clean logs the short terminal must recover a valid pair, with the
machine producing that very pair whenever the tape is in its domain. -/
def Finish (off : Log → Prop) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    isS pi = true → Cert.isB pi = true → V.flagB = true → Accepted L vk c pi fastCheck →
    ∃ w, Rel (accV dispatch vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray Input.terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

def Intermediate (off : Log → Prop) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    μI_inner4 L < 1 → isS pi = true → Cert.isB pi = false →
    (Unified.dispatch vk c pi).runLog L = some true →
    ∃ w, machineExtract c pi L = some w ∧ Rel (accV dispatch vk) c w

theorem recover_log {off : Log → Prop} {f : Log → ℝ≥0} {vk : Digest}
    (finish : Finish off f vk) (previous : Intermediate off f vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap) (ho : ¬ off L)
    (small : joint f L < 1) (ok : (Vwith dispatch vk c pi).runLog L = some true) :
    ∃ w, machineExtract c pi L = some w ∧ Rel (accV dispatch vk) c w := by
  obtain ⟨clean,budget,inner⟩ := joint_small small
  have short : InDomFinal c pi L → pi.size < 2^64 :=
    fun d => lt_of_le_of_lt d.1 (by unfold outCap; decide)
  cases hs : isS pi
  · obtain ⟨w,hw,hr⟩ := V_W_runLog dispatch vk c pi hs ok
    refine ⟨w,?_,hr⟩
    unfold machineExtract Unified.Machine.E
    split
    · next d => rw [Unified.Machine.witness_den Input.terminal c pi L (short d) hs,hw]
    · simp [outside,hs,hw]
  rw [V_S dispatch vk c pi hs] at ok
  cases hb : Cert.isB pi
  · rw [unchanged _ _ _ hb] at ok
    exact previous L c pi hl ho clean budget inner hs hb ok
  obtain ⟨flag,pos,key,accepted⟩ := terminal_accepted hb ok
  obtain ⟨w,hw,hm⟩ := finish L c pi hl ho clean budget hs hb flag accepted
  unfold machineExtract Unified.Machine.E
  by_cases d : InDomFinal c pi L
  · refine ⟨w,?_,hw⟩
    rw [ite_eq_left d,branch_den _ _ hs hb pos (short d),ite_eq_left rfl]
    exact hm d
  · have tags : Unified.tag pi = false ∧ JointInner.tag pi = false := by
      simp only [Cert.isB,beq_iff_eq] at hb
      simp [Unified.tag,JointInner.tag,hb]
    rw [ite_eq_right d,outside,ite_eq_left hs,tags.1,tags.2,ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true,ite_eq_left hb,hdrKeyFinal,ite_eq_left hb,key]
    exact search_spec_acc (fun _ _ hp => fits hp) ⟨w,hw⟩

/-- The probability law and the two successful-log cases are the remaining
inputs to the contract proof. The verifier, machine and budgets are fixed. -/
theorem certificate_of_recovery {off : Log → Prop} {f : Log → ℝ≥0}
    (load : LoadBudget off) (law : MaskLaw f)
    (previous : ∀ vk, Intermediate off f vk) (finish : ∀ vk, Finish off f vk) :
    CertificateR XB.declared6B submission := by
  rw [submission_eq]
  let E := machineExtract
  let ext := Unified.Machine.machine Input.terminal
  have hε : (XB.submissionOfB dispatch E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε dispatch E ext
  have hδ : (XB.submissionOfB dispatch E ext).δ = 0 := submissionOf_δ dispatch E ext
  have run := Unified.Machine.computes Input.terminal Input.resources.1 outside
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε,acc_eq dispatch _ rfl rfl]
    exact variable_ks load law (query_bound vk) (recover_log (finish vk) (previous vk))
  · rw [hδ]
    exact complete dispatch _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, Unified.Machine.program_size Input.terminal Input.resources.2⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end Packed674.Columns14

end

/-! ## Intermediate -/

section
namespace Packed674.Columns14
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
    let S := XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Input.terminal)
    have eq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
    have inner : ∀ a b p, VInner4Acc a b p = true → S.acc a b p = true := by
      rw [eq]; exact inner_accepts
    rw [machineExtract,outside_eq,← eq]
    exact Unified.Machine.entry_sound S (base:=dispatch) rfl rfl inner Input.terminal outside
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
        exact Unified.Machine.legacy_den Input.terminal d hs hb pos
          (JointInner.View.joint_from driver hf hi ok d)
      · rw [ite_eq_right d,outside,ite_eq_left hs,ite_eq_right untag,ite_eq_left tag]
        exact JointInner.extract_ok driver Input.terminal hl hf hi ok
    next tag =>
      rw [sparse_unchanged vk c pi hb,CombinedWire.VScFinal_notB vk c pi hb] at ok
      by_cases d : InDomFinal c pi L
      · have pos := (VInner4Fast_guardGate_accept ok).1
        rw [ite_eq_left d]
        exact Unified.Machine.legacy_den Input.terminal d hs hb (by omega)
          (JointInner.View.ordinary_from driver hf hi ok d)
      · rw [ite_eq_right d,outside,ite_eq_left hs,ite_eq_right untag,ite_eq_right tag,
          ite_eq_right (by simp [hb])]
        exact sparse_inner4_branch_extract driver Input.terminal hl hf hi hs hb ok

end Packed674.Columns14

end
