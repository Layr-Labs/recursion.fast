import SparsePack012
import UnifiedDispatch
import UnifiedForest
section
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open RecursionFast.WitnessSending
open Lvm6.Inner4Ary.XSpec
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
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
end
section
namespace Packed674.FiatShamir
open RecursionFast Lvm6 Lvm6.Inner4Ary Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem header_read (p : Proof) (sz : headerBytes ≤ p.size) (i : ℕ) (bound : i+32 ≤ headerBytes) :
    readDigestAt (p.extract 0 headerBytes) i = readDigestAt p i := by
  apply Vector.ext
  intro k hk
  have limit : i + k < min headerBytes p.data.size - 0 := by
    change headerBytes ≤ p.data.size at sz
    omega
  simp only [readDigestAt,Vector.getElem_ofFn,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
    Array.getElem?_extract,limit,↓reduceIte,Nat.zero_add]
theorem seed_valid {π : Proof} {h : Header} (read : parse π = some h)
    (valid : validHeader h = true) :
    ValidSeedHdr4 (transcriptHeader h) 0 (nodeHeader h,treeHeader h) := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  cases Option.some.inj read
  simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
  have sz : headerBytes ≤ π.size := by rw [valid.1.1.1]; decide
  have bound : 7 < min headerBytes π.data.size - 0 := by
    change headerBytes ≤ π.data.size at sz
    have : headerBytes = 952 := rfl
    omega
  refine ⟨?_,?_,rfl,?_⟩
  · have eq : (π.extract 0 8).data.getD 7 0 = 50 := by rw [bad.2]; decide
    have b : 7 < min 8 π.data.size - 0 := by
      change headerBytes ≤ π.data.size at sz
      have : headerBytes = 952 := rfl
      omega
    simpa only [transcriptHeader,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
      Array.getElem?_extract,b,bound,↓reduceIte] using eq
  · simp only [transcriptHeader,ByteArray.size_extract,min_eq_left sz,Nat.sub_zero]
  · simp only [seedPair,transcriptHeader,nodeHeader,treeHeader,ByteArray.extract_extract,
      Nat.zero_add,min_eq_left (by decide : 920 ≤ headerBytes),
      header_read π sz 72 (by decide),header_read π sz 104 (by decide),
      header_read π sz 136 (by decide),header_read π sz 168 (by decide)]
end Packed674.FiatShamir
end
