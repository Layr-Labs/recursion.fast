import UnifiedSecurity
import PackedBundle0363
import SparseInstall
import UnifiedUnpack
import JointXTerminal

section ScopeUnifiedCertificate
namespace Packed674.Unified
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def machineExtract (terminal : XIR) := Machine.E terminal (Machine.outside (legacy terminal))

def submission (terminal : XIR) : Submission :=
  { XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal) with
    V := VTw.VwithS dispatch }

theorem submission_eq (terminal : XIR) :
    submission terminal = XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal) := by
  simp only [submission,VTw.VwithS_eq,VTw.VwithT_eq]
  rfl

/-- All obligations except terminal recovery and its static bounds are
    discharged here, including extraction outside the machine domain. -/
theorem certificate (terminal : XIR) (ok : TerminalOk terminal)
    (size : sizeIR terminal ≤ 487841)
    (finish : ∀ vk, Finish (fun L => BadOff L ∨ Packed674.Late.Bad L) terminal
      (jointPotential Binding.extra (bindingCost Binding.retro)) vk) :
    CertificateR XB.declared6B (submission terminal) := by
  rw [submission_eq]
  let E := machineExtract terminal
  let ext := Machine.machine terminal
  have hε : (XB.submissionOfB dispatch E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε dispatch E ext
  have hδ : (XB.submissionOfB dispatch E ext).δ = 0 := submissionOf_δ dispatch E ext
  have computes := Machine.computes terminal ok (Machine.outside (legacy terminal))
  refine ⟨⟨fun vk => ?_, fun vk => ?_, computes, ?_⟩, ?_⟩
  · rw [hε]
    exact sound (XB.submissionOfB dispatch E ext) rfl rfl (load_budget Binding.small)
      terminal vk (unifiedLaw Binding.extra Binding.retro_law) (finish vk)
  · rw [hδ]
    exact complete dispatch _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, Machine.program_size terminal size⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

end Packed674.Unified
end ScopeUnifiedCertificate

section ScopeUnifiedFinish
namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.JointInner.View (endProgram end_resources)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def finishUsing (install : XIR) : XIR := .seq (normalization 0) (.seq install (.seq unpack emit))
def finishWith (r : Sparse.Routing) : XIR := finishUsing r.install
def finishUnary : XIR := finishWith Sparse.routing
def terminal : XIR := endProgram finishUnary

attribute [local irreducible] normalization Sparse.Routing.install unpack emit

theorem finishUsing_static (install : XIR) (t : Nat)
    (bounds : WF install ∧ NoLoopT install ∧ hasOut install = false ∧
      sizeIR install ≤ 25090 ∧ cost install t ≤ 4211202) :
    SafeStage (finishUsing install) ∧ outs (finishUsing install) t ≤ outCap ∧ sizeIR (finishUsing install) ≤ 124908 ∧
    Lvm.X.cost (finishUsing install) t ≤ 832000000000 := by
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := bounds
  obtain ⟨ew,en,ec,eo⟩ := bounded t
  have uw : WF unpack := by unfold unpack; exact ⟨XB.wf_unpackIR _ _,XB.wf_unpackIR _ _⟩
  have un : NoLoopT unpack := by unfold unpack; exact ⟨XB.noLoopT_unpackIR _ _,XB.noLoopT_unpackIR _ _⟩
  have fixed : NoLoopT (finishUsing install) := ⟨nl,b,un,en⟩
  refine ⟨⟨⟨wf,a,uw,ew⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · simp only [finishUsing,outs,no_outputs _ _ no,no_outputs _ _ c,unpack,XB.outs_unpackIR,zero_add]
    exact eo
  · simp only [finishUsing,sizeIR,sz,unpack,XB.sizeIR_unpackIR,measured.1]
    omega
  · have bd : 57176+32*(Basis.conversionCost 0+1) ≤ 831000000000 := by decide
    rw [finishUsing,Lvm.X.cost,Lvm.X.cost,Lvm.X.cost,ct,ec,unpack,Lvm.X.cost,XB.cost_unpackIR,XB.cost_unpackIR]
    unfold XB.halfStrideB
    exact (Nat.add_le_add (Nat.add_le_add bd (Nat.add_le_add (Nat.add_le_add e (le_refl _)) (le_refl _))) (le_refl _)).trans (by decide)

theorem finish_static (r : Sparse.Routing) (t : Nat) :
    SafeStage (finishWith r) ∧ outs (finishWith r) t ≤ outCap ∧ sizeIR (finishWith r) ≤ 124908 ∧
    Lvm.X.cost (finishWith r) t ≤ 832000000000 := by
  obtain ⟨a,b,c,d,e⟩ := r.install_static t
  exact finishUsing_static r.install t ⟨a,b,c,by omega,by omega⟩

def terminalWords : Nat := 455899

theorem terminal_size : sizeIR terminal = terminalWords := by decide +kernel

theorem resources : TerminalOk terminal ∧ sizeIR terminal ≤ 487841 :=
  ⟨(end_resources finishUnary (finish_static Sparse.routing)).1,by rw [terminal_size]; decide⟩

end Packed674.Unified.Emit
end ScopeUnifiedFinish

section ScopeUnifiedFinishSem
namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def output (q : Stack) (h : Header) : Wit := .node h.A h.B (packet q) (packet q)

structure Checked (vk c : Digest) (q : Stack) (h : Header) : Prop where
  key : h.vk = vk
  statement : c = nodeStmt h.A h.B
  read : parse (packet q).π = some h
  size : (packet q).π.size < 2^64
  count : (packet q).tr.length ≤ qVlvm
  cap : ∀ e ∈ (packet q).tr, e.1.size ≤ queryCap
  signed : SigOk vk (traceDigest (packet q).tr) (packet q).σ = true
  replayed : (replay decision h).runSeq (packet q).tr = some true

attribute [local irreducible] packet unpack finishUnary emit normalization Sparse.Routing.install semXIR decodeWit

theorem Checked.rel {vk c : Digest} {q : Stack} {h : Header} (ok : Checked vk c q h) :
    Rel (accV dispatch vk) c (output q h) := by
  let S := XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)
  have eq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
  rw [← eq,ok.statement,← ok.key]
  exact (single_replay S rfl h _ ok.read).mpr
    ⟨ok.size,ok.count,ok.cap,by rw [ok.key]; exact ok.signed,ok.replayed⟩

theorem packet_padded (q : Stack) : packet (padded q) = packet q := by
  unfold packet lane
  rw [padded_unpack]

theorem finishUsing_sem (install : XIR) (silent : hasOut install = false) (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (q : Stack) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    (copy : ∀ a : St, X.Inv a.M → XB.mem6B ≤ a.M.size →
      (∀ i < 32, ∀ j < Basis.dim 0, rdK a.M (Basis.slot 0 i+j) = gridValue 0 (decoded 0 T) i j) →
      X.Inv (semXIR I install a).M ∧ XB.HeapHoldsB (semXIR I install a).M (padded q))
    {vk c : Digest} {h : Header} (ok : Checked vk c q h) :
    decodeWit (semXIR I (finishUsing install) s).o.toList = some (output q h) := by
  let a := semXIR I (normalization 0) s
  let b := semXIR I install a
  let z := semXIR I unpack b
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hb,heap⟩ := copy a ha size data
  have room : XB.mem6B ≤ b.M.size := by unfold b; rw [size_sem]; exact size
  have no : b.o = #[] := by
    unfold b a
    rw [sem_o _ _ _ silent,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  obtain ⟨hz',out,got⟩ := unpack_sem I b hb room _ heap
  rw [packet_padded] at got
  have read : parse (child z.M tB6 (tB6+34875)).π = some h := by rw [got]; exact ok.read
  have eq := node_sem I z hz' tB6 (tB6+34875) (by decide)
    (by change tB6 + 34875 < 2^40; decide) (by decide) (by decide)
  rw [binding _ _ _ h read,got,out,no,Array.toList_empty,List.nil_append] at eq
  rw [finishUsing,semXIR_seq,semXIR_seq,semXIR_seq,emit]
  change decodeWit (semXIR I (nodeOut tB6 (tB6+34875)) z).o.toList = _
  rw [eq]
  exact decodeWit_witWords _ (fits_of_rel ok.rel)

theorem finish_sem (r : Sparse.Routing) (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (q : Stack) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    (children : q = r.stack (stackOf (stackPacked T)))
    {vk c : Digest} {h : Header} (ok : Checked vk c q h) :
    decodeWit (semXIR I (finishWith r) s).o.toList = some (output q h) := by
  subst q
  exact finishUsing_sem r.install (r.install_static 0).2.2.1 I s hs hz empty _ T hd atMem
    (r.install_sem T I) ok

end Packed674.Unified.Emit
end ScopeUnifiedFinishSem

section ScopeUnifiedPacket
namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm6
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

attribute [local irreducible] packet lengths parse replay

theorem packet_lengths (q : Stack) : (packet q).tr.map (fun e => e.1.size) = lengths := by
  unfold packet
  exact trace_sizes_of_words (lane q)

private theorem member_le_max {x : Nat} {xs : List Nat} (h : x ∈ xs) (a : Nat) :
    x ≤ xs.foldl max a := by
  have init (b : Nat) (ys : List Nat) : b ≤ ys.foldl max b := by
    induction ys generalizing b with
    | nil => exact le_rfl
    | cons y ys ih => exact le_trans (le_max_left _ _) (ih _)
  induction xs generalizing a with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact le_trans (le_max_right _ _) (init _ _)
    · exact ih m _

theorem packet_bounds (q : Stack) :
    (packet q).tr.length = 1585 ∧ ∀ e ∈ (packet q).tr, e.1.size ≤ 8304 := by
  have h := packet_lengths q
  refine ⟨by simpa only [List.length_map] using
    (congrArg List.length h).trans lengths_checked.2.1,?_⟩
  intro e he
  have hx : e.1.size ∈ lengths := h ▸ List.mem_map_of_mem (f := fun z => z.1.size) he
  exact (member_le_max hx 0).trans_eq lengths_checked.2.2

/-- All resource checks follow from the fixed trace layout and replay.
    The circuit only has to establish the authenticated statement and run. -/
theorem checked_of_replay {vk c : Digest} {q : Stack} {h : Header}
    (key : h.vk = vk) (statement : c = nodeStmt h.A h.B) (read : parse (packet q).π = some h)
    (signed : SigOk vk (traceDigest (packet q).tr) (packet q).σ = true)
    (run : (replay decision h).runSeq (packet q).tr = some true) : Checked vk c q h := by
  have valid : validHeader h = true := by
    cases hv : validHeader h
    · simp [replay,hv] at run
      cases ht : (packet q).tr <;> simp [ht,OProg.runSeq] at run
    · rfl
  simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
  have wire : h.wire = (packet q).π := by
    unfold parse at read
    split_ifs at read
    cases Option.some.inj read
    rfl
  have sz := valid.1.1.1
  rw [wire] at sz
  obtain ⟨n,cap⟩ := packet_bounds q
  exact ⟨key,statement,read,by rw [sz]; decide,by rw [n]; decide,
    fun e he => (cap e he).trans (by decide),signed,run⟩

end Packed674.Unified.Emit
end ScopeUnifiedPacket

section ScopeUnifiedOuter
namespace Packed674.Unified.Emit
open Packed674.JointInner.View (endProgram end_eq)
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

variable {c vk : Digest} {π : Proof} {L : Log} {a : Packet} {u : Assignment keys}
    {extra : Chain.Extras}

def data (e : Packet.Roots a L) (u : Assignment keys) :=
  Sparse.logical (stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)))

attribute [local irreducible] endProgram beforeFinish semXIR decodeWit
theorem recover (h : Packet.Paid a L (Chain.sparseRestore π) vk c u extra) (wire : SparseInput π) (e : Packet.Roots a L)
    (bd : Packet.Openings e extra) (vis : Packet.Visible e u) (dom : InDomFinal c π L)
    {hdr : Header} (checked : Checked vk c (data e u) hdr) :
    decodeWit (semXIR (extractorInput c π L).toArray (endProgram finishUnary)
      (initStFinal (extractorInput c π L))).o.toList = some (output (data e u) hdr) := by
  let T := (e.inputs u).message 0 a.exec.first.block
  have sched : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block = T :=
    fun r _ => ⟨_,_,_,_,h.scheduled e bd vis r,rfl⟩
  have result := obtained h.valid wire dom.1 dom.2.1 dom.2.2 _ sched
  have sz : XB.mem6B ≤ (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).M.size := by
    rw [size_sem,initStFinal_size]; omega
  have empty : (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).o = #[] := by
    rw [sem_o _ _ _ beforeFinish_quiet,initStFinal_o]
  change decodeWit (semXIR (crTape c π L) (endProgram finishUnary)
    (initStFinal (extractorInput c π L))).o.toList = _
  rw [end_eq]
  generalize semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L)) = s at result sz empty ⊢
  obtain ⟨d,msg,got⟩ := result
  have atT : DecodedAt 0 T s.M := msg ▸ got.2.2.2
  have deg : DegLE (Recovery.degree 0) T := msg ▸ got.2.1
  exact finish_sem Sparse.routing _ s got.1 sz empty _ T deg atT rfl checked

/-- This must follow from the terminal circuit constraints on the recovered
    stack. No random-oracle property of the private trace is required. -/
def Wiring (vk : Digest) (extra : Chain.Extras) : Prop :=
  ∀ {L : Log} {π : Proof} {c : Digest} {a : Packet} {u : Assignment keys},
    V.flagB = true → Packed674.Front.Accepted L vk c π →
    Packet.Paid a L π vk c u extra → ∀ e : Packet.Roots a L, Packet.Openings e extra →
    ∃ hdr, Checked vk c (data e u) hdr

attribute [local irreducible] keys Table.complete coordinates policies packedPolicies
theorem terminal_finish (off : Log → Prop) (additional : Log → ℝ≥0)
    (opening : OpeningLaw vk extra off additional) (wire : Wiring vk extra) :
    Finish (fun L => BadOff L ∨ off L) terminal (jointPotential extra additional) vk := by
  intro L c π cap good clean budget input signed term flag guard verify
  have front := Packed674.Front.accepted verify
  obtain ⟨a,e,u,paid,paths,visible⟩ :=
    joint_choice opening cap good clean budget signed term flag guard front
  obtain ⟨hdr,ok⟩ := wire flag front paid e paths
  exact ⟨output (data e u) hdr,ok.rel,fun dom => recover paid input e paths visible dom ok⟩

theorem certificate_of_wiring (wire : ∀ vk, Wiring vk Binding.extra) :
    CertificateR XB.declared6B (submission terminal) :=
  certificate terminal resources.1 resources.2 fun vk =>
    terminal_finish Packed674.Late.Bad (bindingCost Binding.retro) (Binding.opening vk) (wire vk)

end
end Packed674.Unified.Emit
end ScopeUnifiedOuter
