import ExtractChild76
import Joint
namespace Packed674.ExtractChild76
open Packed674.Unified Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm Lvm6.V
open _root_.Trial.Replay (cfg replay76 program76)
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.XSpec
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open private Lvm6.Inner4Ary.XSpec.AlignSt4 Lvm6.Inner4Ary.XSpec.AlignSt4.mk Lvm6.Inner4Ary.XSpec.extract_empty_eq
  Lvm6.Inner4Ary.XSpec.fmAns_succ_of_find from Lvm6Inner4XSpec
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 200000
open private Lvm6.Inner4Ary.Whir4Ext.walk4_det from Lvm6Inner4Whir4Ext
def proofSize := 161872
def query (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (message p).1 ((message p).1 + (message p).2)
def WalkEnd (h : Header) (L : Log) (ns : NS4) : Prop :=
  ∃ e0 e1,
    L.find? (fun e => decide (e.1 = ⟨q0Inner4.toArray⟩)) = some e0 ∧
    L.find? (fun e => decide (e.1 = Lvm.digestBytes e0.2 ++ transcriptHeader h)) = some e1 ∧
    ∀ k : NS4 → OProg Bool,
      (walk4 h.wire cfg.shape.levels schedule
        ⟨headerBytes, ByteArray.empty, e1.2, [], [], []⟩ k).runLog L = (k ns).runLog L
theorem aligned : schedAlignOk4 cfg.shape.levels schedule true none = true ∧
    endOff4 cfg.shape.levels schedule headerBytes = proofSize ∧
    capsAux4 cfg.shape.levels schedule headerBytes =
      [(952,22,6,776),(68904,20,6,1024)] := by decide +kernel
theorem align_run (h : Header) (L : Log)
    (accepted : (replay76 h).runLog L = some true) :
    h.wire.size = proofSize ∧ h.A = nodeStmt (nodeHeader h).c' (nodeHeader h).h ∧
    h.B = leafStmt (treeHeader h).h (2^17) ∧ ∃ ns : NS4,
      WalkEnd h L ns ∧ runVF4 (ofVF (program76 (nodeHeader h) (treeHeader h))) h.wire ns.acc = true ∧
      guardInner4All = true ∧ Node.ksRegAffInner4B = true ∧ ns.off = proofSize ∧
      ns.caps = [(952,22,6,776),(68904,20,6,1024)] ∧
      List.Forall₂ (NV4MatchesSrc4 query h.wire L) ns.acc.reverse sources := by
  dsimp only [replay76] at accepted
  split at accepted
  next valid =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
    have size : h.wire.size = proofSize := valid.1.1.1
    refine ⟨size,valid.1.2,valid.2,?_⟩
    rw [OProg.runLog, Option.bind_eq_some_iff] at accepted
    obtain ⟨e0,hq0,accepted⟩ := accepted
    rw [OProg.runLog, Option.bind_eq_some_iff] at accepted
    obtain ⟨e1,hst,hrun⟩ := accepted
    have hfm0 : fmAns (query h.wire) zeroDL L 0 = some e0.2 := by
      simp only [fmAns,query,↓reduceIte,← q0Inner4_eq_toQ,hq0]; rfl
    have hfm1 : fmAns (query h.wire) zeroDL L 1 = some e1.2 := by
      have hf1 : L.find? (fun x => decide (x.1 = query h.wire 1 e0.2)) = some e1 := by
        exact hst
      exact Lvm6.Inner4Ary.XSpec.fmAns_succ_of_find hfm0 hf1
    have hA0 : Lvm6.Inner4Ary.XSpec.AlignSt4 query messages h.wire L cfg.shape.levels schedule
        headerBytes 0 1 true none ⟨headerBytes, ByteArray.empty, e1.2, [], [], []⟩ :=
      Lvm6.Inner4Ary.XSpec.AlignSt4.mk rfl (by rw [size]; decide) (Nat.zero_le _)
        (by rw [Nat.sub_zero, Lvm6.Inner4Ary.XSpec.extract_empty_eq])
        (fun _ => rfl) hfm1 rfl (fun _ e => by cases e)
    classical
    obtain ⟨final,hk,det⟩ := Lvm6.Inner4Ary.Whir4Ext.walk4_det h.wire cfg.shape.levels schedule _ _ hrun
    have test : (walk4 h.wire cfg.shape.levels schedule
        ⟨headerBytes, ByteArray.empty, e1.2, [], [], []⟩
        (fun ns => .ret (decide (ns = final)))).runLog L = some true := by
      rw [det]; simp [OProg.runLog]
    obtain ⟨ns,evs,eq,ho,_,hc,ha,hf⟩ :=
      walk4_align (fun p hp a => by simp [query,message,show p ≠ 0 by omega])
        (fun l hl => by simp [Trial.Config.shape] at hl; rcases hl with rfl | rfl <;> decide)
        schedule headerBytes 0 1 true none _ _ aligned.1 hA0 test
    simp only [OProg.runLog,Option.some.injEq,decide_eq_true_eq] at eq
    subst ns
    simp only [OProg.runLog,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at hk
    rw [aligned.2.1] at ho
    rw [aligned.2.2,List.nil_append] at hc
    exact ⟨final,⟨e0,e1,hq0,hst,det⟩,hk.1.1.2,hk.1.2,hk.2,ho,hc,by simpa [ha,sources] using hf⟩
  · simp [OProg.runLog] at accepted
end Packed674.ExtractChild76
