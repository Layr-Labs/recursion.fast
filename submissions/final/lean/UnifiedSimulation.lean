import UnifiedForest
import UnifiedDecoderSound
import UnifiedSeed
import UnifiedRefinement
import UnifiedEntry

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

/-- Both reductions and the machine history come from the same verifier
    run in the actual oracle log, independently of any signing key. -/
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

/-- On every actual log below the collision and potential thresholds the
    combined extractor returns the requested witness, for any public key. -/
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
