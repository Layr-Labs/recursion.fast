import UnifiedDecoderSound
import UnifiedCombined

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6 Lvm6.X Lvm6.Inner4Ary
open Lvm6.CombinedCert Lvm6.CompactB RecursionFast.WitnessSending
open Packed674.Machine (branch_den)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Only tapes outside the contract's machine domain may use search. The
    verification key for this branch is the one in the parsed argument. -/
def outsideWith (base : SProg) (legacy : Digest → Proof → Log → Option Wit) (c : Digest) (π : Proof)
    (L : Log) : Option Wit :=
  if isS π && tag π then search (accV base) (readDigestAt π 72) c
  else legacy c π L

def outside := outsideWith dispatch

private theorem in_domain (S : Submission)
    (inner : ∀ vk c p, Lvm6.Inner4Ary.Node.VInner4Acc vk c p = true → S.acc vk c p = true)
    (terminal : XIR) (vk c : Digest) (π : Proof) (L : Log)
    (hs : isS π = true) (tagged : tag π = true) (hd : InDomFinal c π L)
    (sz : π.size = proofSize) (nh : ¬ StateHit L) (recovery : RecoveryAt vk π L)
    (ok : (verifier vk c π).runLog L = some true) :
    ∃ w, Eden XB.mem6B mpwX (Packed674.Machine.program terminal combined) c π L = some w ∧
      Rel (S.acc vk) c w := by
  have nb : Cert.isB π = false := by
    simp only [tag,beq_iff_eq] at tagged
    rw [Cert.isB,tagged]; decide
  have small : π.size < 2^64 := by rw [sz]; decide
  rw [branch_den terminal combined hs nb (by rw [sz]; decide) small, ite_eq_right Bool.false_ne_true]
  let inp := extractorInput c π L
  let s := initStFinal inp
  have inv : Inv s.M := initStFinal_inv inp
  have test := (check_sem c π L s inv small).mpr sz
  rw [combined,semXIR_seq,semXIR_ite,ite_eq_right test]
  let z := semXIR inp.toArray checkLength s
  have mem : z.M.size = XB.mem6B + mpwX * inp.length := (size_sem ..).trans (initStFinal_size inp)
  have length : 5 * L.length ≤ inp.length := by
    have := length_logEntries L
    unfold inp
    rw [tape_eq]
    simp only [List.length_append,logWords,List.length_cons]
    omega
  have empty : z.o = #[] := (sem_o inp.toArray checkLength s (by decide)).trans (initStFinal_o inp)
  have big : logBase + L.length + L.length ≤ z.M.size := by
    rw [mem]; simp only [logBase,XB.mem6B,mpwX]; omega
  have space : 2^36 ≤ z.M.size := by rw [mem]; exact Nat.le_add_right_of_le (by decide)
  have answer := decoder_sound S inner vk c π L hd.2.1 hd.2.2 nh recovery ok z (inv_sem _ check_wf inv) empty big space
  unfold z s inp at answer
  exact answer

theorem entry_sound (S : Submission) {base : SProg} (hv : S.V = Vwith base) (qv : S.qV = qVlvm)
    (inner : ∀ vk c p, Lvm6.Inner4Ary.Node.VInner4Acc vk c p = true → S.acc vk c p = true)
    (terminal : XIR) (legacy : Digest → Proof → Log → Option Wit)
    (vk c : Digest) (π : Proof) (L : Log)
    (hs : isS π = true) (tagged : tag π = true)
    (nh : ¬ StateHit L) (recovery : RecoveryAt vk π L)
    (ok : (verifier vk c π).runLog L = some true) :
    ∃ w, E terminal (outsideWith base legacy) c π L = some w ∧ Rel (S.acc vk) c w := by
  have accepted := ok
  cases read : parse π with
  | none => simp [verifier,verify,read,OProg.runLog] at ok
  | some h =>
    by_cases key : h.vk = vk
    · by_cases member : c = h.A ∨ c = h.B
      · simp only [verifier,verify,read,key,ite_true,Joint.select,member] at ok
        obtain ⟨size,ns,det,check,off,caps,events⟩ := align_run decision h L ok
        have fields : h.wire = π ∧ h.vk = readDigestAt π 72 := by
          unfold parse at read
          split_ifs at read
          cases Option.some.inj read
          exact ⟨rfl,rfl⟩
        rw [fields.1] at size
        by_cases hd : InDomFinal c π L
        · rw [E,ite_eq_left hd]
          exact in_domain S inner terminal vk c π L hs tagged hd size nh recovery accepted
        have valid : validHeader h = true := by
          cases v : validHeader h
          · simp [replay,v,OProg.runLog] at ok
          · rfl
        obtain ⟨_,_,⟨q,_,joint⟩,_⟩ := recovery h read key valid ns det check off caps events
        obtain ⟨_,guard,ks⟩ := decision_checks check
        simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
        obtain ⟨a,children,n,b⟩ := witness_good S h _ _ q (inner h.vk)
          guard ks rfl (by simp [nodeHeader]) valid.1.2 valid.2 joint
        rw [key] at children
        have existsW : ∃ w, Rel (S.acc vk) c w := by
          rcases member with rfl | rfl
          · exact ⟨(witnessOf (nodeHeader h) q).toChildren.wit,a,children⟩
          · exact ⟨.leaf (witnessOf (nodeHeader h) q).xs,by rw [n]; decide,b⟩
        rw [E,ite_eq_right hd,outsideWith,hs,tagged,Bool.true_and,ite_eq_left rfl,← fields.2,key,← acc_eq base S hv qv]
        exact search_spec_acc (A := S.acc) (vk := vk) (c := c) (fun _ _ hp => sFits_of_acc (S := S) (by rw [qv]; decide) hp) existsW
      · simp [verifier,verify,read,key,Joint.select,member,OProg.runLog] at ok
    · simp [verifier,verify,read,key,OProg.runLog] at ok

end Packed674.Unified.Machine
