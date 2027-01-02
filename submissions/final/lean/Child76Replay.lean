import Child76Parse
import SparsePack013
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Whir4Ext (ofVF)
open Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan cfg replay76 program76)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
def active := items cfg.shape
def levels76 := cfg.shape.levels
def finish76 (h : Header) (fin : NS4) : Bool :=
  decide (fin.off = h.wire.size) &&
  runVF4 (ofVF (program76 (nodeHeader h) (treeHeader h))) h.wire fin.acc &&
  guardInner4All && ksRegAffInner4B
theorem replay_eq (h : Header) :
    replay76 h = if valid76 h then
      .query ⟨q0Inner4.toArray⟩ fun d =>
        .query (Lvm.digestBytes d ++ transcriptHeader h) fun st =>
          walk4 h.wire levels76 active ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
            (fun fin => .ret (finish76 h fin))
    else .ret false := rfl
theorem alignment :
    plan.getD 1 default = ⟨.fs 0 0, 32 + headerBytes⟩ ∧
    plan.drop 2 = (walkPlan4Sim levels76 ⟨2,1,0,[],0⟩ active).1 ∧
    schedOk4B levels76 Auth.openings ⟨2,1,0,[],0⟩ 0 0 none active = true := by
  decide +kernel
private theorem trace_drop_cons {tr : RecursionFast.Trace} {i : ℕ} (hi : i < tr.length) :
    tr.drop i = (Lvm.Replay.qOf tr i, Lvm.Replay.aOf tr i) :: tr.drop (i+1) := by
  rw [List.drop_eq_getElem_cons hi]
  congr 1
  simp only [Lvm.Replay.qOf,Lvm.Replay.aOf,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]
def Walk76 (h : Header) (P : List PE6) (os : List Open4Q) (ws : List Word) : Prop :=
  let tr := decode6 P ws
  let ns : NS4 := ⟨headerBytes, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩
  Inv4 P os levels76 ws ⟨2,1,0,[],0⟩ 0 0 none ns active →
    (walk4 h.wire levels76 active ns
      (fun fin => .ret (finish76 h fin))).runSeq
        (tr.drop 2) = some true
attribute [local irreducible] finish76 active levels76 walk4 reassemble4
theorem replay_start {h : Header} {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hP1 : P.getD 1 default = ⟨.fs 0 0,32+headerBytes⟩)
    (hDrop2 : P.drop 2 = (walkPlan4Sim levels76 ⟨2,1,0,[],0⟩ active).1)
    (hSchOk : schedOk4B levels76 os ⟨2,1,0,[],0⟩ 0 0 none active = true)
    (valid : valid76 h = true) (wire : h.wire = reassemble4 P (decode6 P ws))
    (walk : Walk76 h P os ws) :
    (replay76 h).runSeq (decode6 P ws) = some true := by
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
  have hInv0 : Inv4 P os levels76 ws ⟨2, 1, 0, [], 0⟩ 0 0 none
      ⟨headerBytes, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ active := by
    refine ⟨le_rfl, hP2, by decide, by decide, by simp only [Nat.add_zero]; exact hbody2.symm, hpiGe, rfl,
      by exact hemp2.symm, rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
      fun _ h => by simp at h, hDrop2, hSchOk⟩
  have eq : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ transcriptHeader h := by
    rw [transcriptHeader,wire]
    exact hq1
  rw [replay_eq]
  rw [ite_eq_left valid,htr01,OProg.runSeq,ite_eq_left hq0,OProg.runSeq,ite_eq_left eq]
  exact walk hInv0
def Arithmetic76 (M : Mem) (h : Header) : Prop :=
  ∀ acc, Events M plan Auth.openings levels76 (wsOf M) ⟨2,1,0,[],0⟩ 0 active
    (valsOfNV4 h.wire acc) →
    runVF4 (ofVF (program76 (nodeHeader h) (treeHeader h))) h.wire acc = true
attribute [local irreducible] Trial.Replay.plan Auth.openings program76 guardInner4All ksRegAffInner4B
theorem walk_of_events {h : Header} {M : Mem} {a b : Array Nat}
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (tr : Trace M a b)
    (wire : h.wire = reassemble4 plan (decode6 plan (wsOf M)))
    (arith : Arithmetic76 M h) : Walk76 h plan Auth.openings (wsOf M) := by
  intro inv
  have hm : ∀ i < (wsOf M).length, M.k i = laneK (wsOf M) i := fun i hi => by
    simpa only [sbC,zero_add] using (laneK_wsOf M (j := i) (by rw [wsOf_length] at hi; exact hi)).symm
  obtain ⟨fin,vs,ev,sz,vals,run⟩ := simulate Auth.geometry.1 tr.auth.chain hm tr.pow inv
  have e : valsOfNV4 h.wire fin.acc = vs := by
    rw [wire,vals,valsOfNV4_nil,List.nil_append]
  have ok : finish76 h fin = true := by
    unfold finish76
    rw [arith fin.acc (by rwa [e]),gs,ks,wire,sz]
    simp
  change (walk4 h.wire _ _ _ _).runSeq _ = some true
  rw [wire,run]
  simp only [OProg.runSeq,ok]
theorem packet_replay {M : Mem} {a b : Array Nat}
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (tr : Trace M a b) (facts : HeaderFacts76 M sigI4)
    (arith : Arithmetic76 M (head76 M)) :
    (replay76 (head76 M)).runSeq (packet M).tr = some true := by
  obtain ⟨first,drop,sch⟩ := alignment
  exact replay_start Auth.geometry.1 tr.auth.chain first drop sch
    (packet_parse M facts).2 rfl (walk_of_events gs ks tr rfl arith)
end Trial.Entry.Child76
