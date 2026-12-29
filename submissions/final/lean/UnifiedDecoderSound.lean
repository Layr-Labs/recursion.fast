import SparsePack012
import UnifiedDispatch

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open RecursionFast.WitnessSending
open Lvm6.Inner4Ary.XSpec
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Remaining real-log obligation, stated for the accepted arithmetic
    events. The same history must supply the words and both reductions. -/
def RecoveredRun (h : Header) (L : Log) (ns : NS4) : Prop :=
  ∃ ev, History h.wire L ns ev ∧
    recovered (nodeHeader h) (treeHeader h) ev ∧ descentEvidence ev

def RecoveryAt (vk : Digest) (π : Proof) (L : Log) : Prop :=
  ∀ h, parse π = some h → h.vk = vk → validHeader h = true →
      ∀ ns : NS4, WalkEnd h L ns → decision h ns.acc = true → ns.off = proofSize →
      ns.caps = [(952,22,6,1552),(68992,20,6,512)] →
      List.Forall₂ (NV4MatchesSrc4 query h.wire L) ns.acc.reverse sources →
      RecoveredRun h L ns

theorem decoder_sound (S : Submission) (inner : ∀ vk c p, Lvm6.Inner4Ary.Node.VInner4Acc vk c p = true → S.acc vk c p = true)
    (vk c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (recovery : RecoveryAt vk π L)
    (ok : (verifier vk c π).runLog L = some true)
    (s : St) (inv : Inv s.M) (empty : s.o = #[])
    (hsz : logBase + L.length + L.length ≤ s.M.size) (space : 2^36 ≤ s.M.size) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder s).o.toList = some w ∧
      Rel (S.acc vk) c w := by
  cases read : parse π with
  | none => simp [verifier,verify,read,OProg.runLog] at ok
  | some h =>
    by_cases key : h.vk = vk
    · by_cases member : c = h.A ∨ c = h.B
      · simp only [verifier,verify,read,key,ite_true,Joint.select,member] at ok
        have valid : validHeader h = true := by
          cases v : validHeader h
          · simp [replay,v,OProg.runLog] at ok
          · rfl
        obtain ⟨sz,ns,det,check,off,caps,events⟩ := align_run decision h L ok
        obtain ⟨ev,hist,good,evidence⟩ := recovery h read key valid ns det check off caps events
        have wire : h.wire = π := by
          unfold parse at read
          split_ifs at read
          cases Option.some.inj read
          rfl
        rw [wire] at sz events hist
        obtain ⟨ti,to',ts,q,joint,stored⟩ :=
          decode_stack sz hq ht nh caps events hist good evidence s inv empty hsz space
        rw [decoder,semXIR_seq,semXIR_seq,output_sem c π L h read sz member _ q ti to' (by rw [ts]; exact space) stored]
        obtain ⟨_,guard,ks⟩ := decision_checks check
        simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
        obtain ⟨a,children,n,b⟩ := witness_good S h _ _ q (inner h.vk)
          guard ks rfl (by simp [nodeHeader]) valid.1.2 valid.2 joint
        rw [key] at children
        exact Joint.project_sound (Rel (S.acc vk)) h.A h.B c _ _
          ⟨a,children⟩ ⟨by rw [n]; decide,b⟩ member
      · simp [verifier,verify,read,key,Joint.select,member,OProg.runLog] at ok
    · simp [verifier,verify,read,key,OProg.runLog] at ok

end Packed674.Unified.Machine
