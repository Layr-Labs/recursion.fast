import UnifiedFront
import SparsePack000

namespace Packed674.Unified.Machine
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

/-- Pin the final state for every continuation, including opening checks
    that are invisible in the arithmetic event list. -/
def WalkEnd (h : Header) (L : Log) (ns : NS4) : Prop :=
  ∃ e0 e1,
    L.find? (fun e => decide (e.1 = ⟨q0Inner4.toArray⟩)) = some e0 ∧
    L.find? (fun e => decide (e.1 = Lvm.digestBytes e0.2 ++ transcriptHeader h)) = some e1 ∧
    ∀ k : NS4 → OProg Bool,
      (walk4 h.wire shape.levels schedule
        ⟨headerBytes, ByteArray.empty, e1.2, [], [], []⟩ k).runLog L = (k ns).runLog L

theorem aligned : schedAlignOk4 shape.levels schedule true none = true ∧
    endOff4 shape.levels schedule headerBytes = proofSize ∧
    capsAux4 shape.levels schedule headerBytes =
      [(952,22,6,1552),(68992,20,6,512)] := by decide +kernel

/-- This uses the actual query log. No signature or private replay is
    assumed to supply Fiat–Shamir answers. -/
theorem align_run (check : Header → List NV4 → Bool) (h : Header) (L : Log)
    (accepted : (replay check h).runLog L = some true) :
    h.wire.size = proofSize ∧ ∃ ns : NS4,
      WalkEnd h L ns ∧ check h ns.acc = true ∧ ns.off = proofSize ∧
      ns.caps = [(952,22,6,1552),(68992,20,6,512)] ∧
      List.Forall₂ (NV4MatchesSrc4 query h.wire L) ns.acc.reverse sources := by
  unfold replay at accepted
  split_ifs at accepted with valid
  · have size : h.wire.size = proofSize := by
      simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
      exact valid.1.1.1
    refine ⟨size,?_⟩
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
    have hA0 : Lvm6.Inner4Ary.XSpec.AlignSt4 query messages h.wire L shape.levels schedule
        headerBytes 0 1 true none ⟨headerBytes, ByteArray.empty, e1.2, [], [], []⟩ :=
      Lvm6.Inner4Ary.XSpec.AlignSt4.mk rfl (by rw [size]; decide) (Nat.zero_le _)
        (by rw [Nat.sub_zero, Lvm6.Inner4Ary.XSpec.extract_empty_eq])
        (fun _ => rfl) hfm1 rfl (fun _ e => by cases e)
    classical
    obtain ⟨final,hk,det⟩ := Lvm6.Inner4Ary.Whir4Ext.walk4_det h.wire shape.levels schedule _ _ hrun
    have test : (walk4 h.wire shape.levels schedule
        ⟨headerBytes, ByteArray.empty, e1.2, [], [], []⟩
        (fun ns => .ret (decide (ns = final)))).runLog L = some true := by
      rw [det]; simp [OProg.runLog]
    obtain ⟨ns,evs,eq,ho,_,hc,ha,hf⟩ :=
      walk4_align (fun p hp a => by simp [query,message,show p ≠ 0 by omega])
        (fun l hl => by simp [shape] at hl; rcases hl with rfl | rfl <;> decide)
        schedule headerBytes 0 1 true none _ _ aligned.1 hA0 test
    simp only [OProg.runLog,Option.some.injEq,decide_eq_true_eq] at eq
    subst ns
    simp only [OProg.runLog,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at hk
    rw [aligned.2.1] at ho
    rw [aligned.2.2,List.nil_append] at hc
    exact ⟨final,⟨e0,e1,hq0,hst,det⟩,hk.2,ho,hc,by simpa [ha,sources] using hf⟩
  · simp [OProg.runLog] at accepted

end Packed674.Unified.Machine
