import TerminalParse
import UnifiedRefinement

section ScopeTerminalReplay
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Asm
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

theorem schedule_alignment :
    plan.getD 1 default = ⟨.fs 0 0, 32 + headerBytes⟩ ∧
    plan.drop 2 = (walkPlan4Sim shape.levels ⟨2,1,0,[],0⟩ schedule).1 ∧
    schedOk4B shape.levels openings ⟨2,1,0,[],0⟩ 0 0 none schedule = true := by
  decide +kernel

private theorem trace_drop_cons {tr : Trace} {i : ℕ} (hi : i < tr.length) :
    tr.drop i = (Lvm.Replay.qOf tr i, Lvm.Replay.aOf tr i) :: tr.drop (i+1) := by
  rw [List.drop_eq_getElem_cons hi]
  congr 1
  simp only [Lvm.Replay.qOf,Lvm.Replay.aOf,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

def Walk (h : Header) (P : List PE6) (os : List Open4Q) (ws : List Word) : Prop :=
  let tr := decode6 P ws
  let ns : NS4 := ⟨headerBytes, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩
  Inv4 P os shape.levels ws ⟨2,1,0,[],0⟩ 0 0 none ns schedule →
    (walk4 h.wire shape.levels schedule ns
      (fun fin => .ret (decide (fin.off = h.wire.size) && decision h fin.acc))).runSeq
        (tr.drop 2) = some true

attribute [local irreducible] decision schedule shape walk4 reassemble4

/-- Only the two initial challenges are discharged here. The walk starts
    with the authenticated header absorbed and the trace cursor at entry 2. -/
theorem replay_start {h : Header} {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hP1 : P.getD 1 default = ⟨.fs 0 0,32+headerBytes⟩)
    (hDrop2 : P.drop 2 = (walkPlan4Sim shape.levels ⟨2,1,0,[],0⟩ schedule).1)
    (hSchOk : schedOk4B shape.levels os ⟨2,1,0,[],0⟩ 0 0 none schedule = true)
    (valid : validHeader h = true) (wire : h.wire = reassemble4 P (decode6 P ws))
    (walk : Walk h P os ws) :
    (replay decision h).runSeq (decode6 P ws) = some true := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  obtain ⟨hP2,h0,_,_⟩ := plan4OkB_facts hplan
  have hbody1 : (bodyTo4 tr P 1).length = 0 := by
    rw [bodyTo4_succ,h0]; simp [bodyTo4, Link4.contrib4]
  have hbody2 : (bodyTo4 tr P 2).length = headerBytes := by
    rw [bodyTo4_succ,List.length_append,hbody1,Nat.zero_add,
      contrib4_fs_len hlink.size (by omega) (by rw [hP1]), hP1]
    dsimp only
    omega
  have hpiGe : headerBytes ≤ π.size := by rw [← hbody2]; exact bodyTo4_len_le_size tr P hP2
  have htr01 : tr = (Lvm.Replay.qOf tr 0, Lvm.Replay.aOf tr 0) ::
      (Lvm.Replay.qOf tr 1, Lvm.Replay.aOf tr 1) :: tr.drop 2 := by
    have h0' := trace_drop_cons (tr := tr) (i := 0) (by rw [decode6_length]; omega)
    have h1' := trace_drop_cons (tr := tr) (i := 1) (by rw [decode6_length]; omega)
    simpa [List.drop_zero] using h0'.trans (congrArg _ h1')
  have hq0 : Lvm.Replay.qOf tr 0 = ⟨q0Inner4.toArray⟩ := qOf_zero_of_laneLink4 hplan hlink
  have hq1 : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ π.extract 0 headerBytes := by
    have h := qOf_fs_eq4 hplan hlink (i := 1) (by omega) (by rw [hP1])
    dsimp only at h
    rw [hP1, hbody1, Nat.zero_add, Nat.add_sub_cancel_left] at h
    exact h
  have hemp2 : π.extract (bodyTo4 tr P 2).length ((bodyTo4 tr P 2).length + 0) = ByteArray.empty :=
    extract_zero_empty π (bodyTo4 tr P 2).length
  have hInv0 : Inv4 P os shape.levels ws ⟨2, 1, 0, [], 0⟩ 0 0 none
      ⟨headerBytes, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ schedule := by
    refine ⟨le_rfl, hP2, by decide, by decide, by simp only [Nat.add_zero]; exact hbody2.symm, hpiGe, rfl,
      by exact hemp2.symm, rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
      fun _ h => by simp at h, hDrop2, hSchOk⟩
  have eq : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ transcriptHeader h := by
    rw [transcriptHeader,wire]
    exact hq1
  unfold replay
  rw [ite_eq_left valid,htr01,OProg.runSeq,ite_eq_left hq0,OProg.runSeq,ite_eq_left eq]
  exact walk hInv0

end Packed674.Unified.Terminal
end ScopeTerminalReplay

section ScopeTerminalEvents
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000

/-- Each event consumes exactly the arithmetic cells selected by the
    verifier cursor. Cap, position and opening events use their own layouts. -/
def Event (M : Mem) (P : List PE6) (os : List Open4Q) (L : List Lev4) (ws : List Word)
    (w : WS4Sim) (openIdx : Nat) (it : Item4) (vs : List V.Val) : Prop :=
  let w' := (stepPlan4 L w it).2
  match it with
       | .E n =>
         EvMatch M (layItems [.E n] (laneW4 P w)) ((vs).map toEv) ∧
         NoRows (vs) ∧ PowLay M (layItems [.E n] (laneW4 P w)) ∧
         layEnd [.E n] (laneW4 P w) = laneW4 P w'
       | .K n =>
         EvMatch M (layItems [.K n] (laneW4 P w)) ((vs).map toEv) ∧
         NoRows (vs) ∧ PowLay M (layItems [.K n] (laneW4 P w)) ∧
         layEnd [.K n] (laneW4 P w) = laneW4 P w'
       | .G g =>
         EvMatch M (layItems [.G g] (laneW4 P w)) ((vs).map toEv) ∧
         NoRows (vs) ∧ PowLay M (layItems [.G g] (laneW4 P w)) ∧
         layEnd [.G g] (laneW4 P w) = laneW4 P w'
       | .D n =>
         EvMatch M (layItems [.D n] (laneW4 P w)) ((vs).map toEv) ∧
         NoRows (vs) ∧ PowLay M (layItems [.D n] (laneW4 P w)) ∧
         layEnd [.D n] (laneW4 P w) = laneW4 P w'
       | .B =>
         EvMatch M (layItems [.B] (laneW4 P w)) ((vs).map toEv) ∧
         NoRows (vs) ∧ PowLay M (layItems [.B] (laneW4 P w)) ∧
         layEnd [.B] (laneW4 P w) = laneW4 P w'
       | .cap4 idx =>
         vs = [.cap (L.getD idx default).ht ((L.getD idx default).leafB / 8)]
       | .pos idx g =>
         EvMatch M (layItems [.G g, .D ((L.getD idx default).draws - 1)] (laneW4 P w)) ((vs).map toEv) ∧
         NoRows (vs) ∧
         PowLay M (layItems [.G g, .D ((L.getD idx default).draws - 1)] (laneW4 P w))
       | .open4 idx =>
         let o := os.getD openIdx default
         vs = [.rows idx
           ((List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h)
           (rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1)))]

def Events (M : Mem) (P : List PE6) (os : List Open4Q) (L : List Lev4) (ws : List Word) :
    WS4Sim → Nat → List Item4 → List V.Val → Prop
  | _,_,[],vs => vs = []
  | w,j,it::rest,vs =>
      ∃ head tail, vs = head ++ tail ∧ Event M P os L ws w j it head ∧
        Events M P os L ws (stepPlan4 L w it).2 (stepMeta4 0 j none it).2.1 rest tail

theorem simulate {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)
    {w : WS4Sim} {n j : Nat} {lp : Option Nat} {ns : NS4} {R : List Item4}
    (inv : Inv4 P os L ws w n j lp ns R) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    ∃ (fin : NS4) (vs : List V.Val), Events M P os L ws w j R vs ∧ fin.off = π.size ∧
      valsOfNV4 π fin.acc = valsOfNV4 π ns.acc ++ vs ∧
      ∀ k : NS4 → OProg Bool, (walk4 π L R ns k).runSeq (tr.drop w.i) = (k fin).runSeq [] := by
  induction R generalizing w n j lp ns with
  | nil =>
    obtain ⟨_,le,_,_,hoff,_,_,_,_,_,_,drop,buf⟩ := inv
    have eq : w.i = P.length := by
      have n := congrArg List.length drop
      simp only [List.length_drop,walkPlan4Sim,List.length_nil] at n
      omega
    have b : w.buf = 0 := by simpa only [schedOk4B,beq_iff_eq] using buf
    refine ⟨ns,[],rfl,?_,(List.append_nil _).symm,?_⟩
    · simpa only [reassemble4,ByteArray.size,List.size_toArray,eq,b,Nat.add_zero] using hoff
    · intro k
      rw [eq, List.drop_eq_nil_of_le (by rw [decode6_length])]
      rfl
  | cons it rest ih =>
    obtain ⟨seg,next,acc,ni,run,hs⟩ := sim_stepItem4 hplan hlink hM hpow it inv
    obtain ⟨fin,tail,ev,sz,vals,restRun⟩ := ih ni
    let π := reassemble4 P (decode6 P ws)
    refine ⟨fin,valsOfNV4 π seg ++ tail,?_,sz,?_,?_⟩
    · refine ⟨_,_,rfl,?_,?_⟩
      · cases it <;> exact hs
      · have idx : (stepMeta4 0 j none it).2.1 = (stepMeta4 n j lp it).2.1 := by cases it <;> rfl
        rw [idx]
        exact ev
    · rw [vals,acc]
      simp only [valsOfNV4,List.reverse_append,List.map_append,List.append_assoc,π]
    · intro k
      rw [walk4,run,restRun]

/-- Remaining arithmetic obligation, expressed in the specification
    verifier's typed values. There is no oracle or trace hypothesis here. -/
def Arithmetic (M : Mem) (h : Header) : Prop :=
  ∀ vs, Events M plan openings shape.levels (wsOf M) ⟨2,1,0,[],0⟩ 0 schedule vs →
    V.replay (Unified.program (nodeHeader h) (treeHeader h)) vs = true

attribute [local irreducible] Emit.plan Emit.openings shape schedule Emit.packet reassemble4 walk4
  decision Unified.program programF guardInner4All ksRegAffInner4B

theorem walk_of_arithmetic {h : Header} {M : Mem}
    (guard : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (tr : TraceFacts (wsOf M))
    (wire : h.wire = reassemble4 plan (decode6 plan (wsOf M)))
    (arith : Arithmetic M h) : Walk h plan openings (wsOf M) := by
  intro inv
  have hm : ∀ i < (wsOf M).length, M.k i = laneK (wsOf M) i := fun i hi => by
    simpa only [sbC,zero_add] using (laneK_wsOf M (j := i) (by rw [wsOf_length] at hi; exact hi)).symm
  obtain ⟨fin,vs,ev,sz,vals,run⟩ := simulate Emit.geometry.2.2.1 tr.chain hm tr.proofOfWork inv
  have e : valsOfNV4 h.wire fin.acc = vs := by
    rw [wire,vals,valsOfNV4_nil,List.nil_append]
  obtain ⟨gl,gp,_,_⟩ := guardInner4All_ok guard
  have ok : decision h fin.acc = true := by
    unfold decision
    rw [runVF4_eq_replay (Unified.twin gl gp _ _),e,arith vs ev,guard,ks]
    rfl
  change (walk4 h.wire _ _ _ _).runSeq _ = some true
  rw [wire,run]
  simp only [OProg.runSeq,sz,ok,decide_true,Bool.and_self]

end Packed674.Unified.Terminal
end ScopeTerminalEvents
