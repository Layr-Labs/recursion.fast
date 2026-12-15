-- From an accepted H19 transcript to the projected terminal extraction.
-- Integration of R15Pick with #229's truncated FS and subfield soundness argument.
import R16Wire
import R15Pick
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Linked
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert (schemeBU)
open Lvm6.H19.Deploy
open Lvm6.H19.Fold (valid program specInst)
open Lvm6.Subfield32.Snd (ExtB RGB GoodPB)
open Lvm6.Subfield32.Deployed (IDB IDBc)

theorem accepted_history (S : Scheme) (tr : S.Stmt → BipMode) (c : Digest) (π : Proof) (L : Log)
    (ha : (VBip S tr c π).runLog L = some true) :
    ∃ x h, ExBip S tr (fun _ x h => (x,h)) c π L = some (x,h) := by
  rw [runLog_VBip] at ha
  unfold ExBip
  rcases he : S.hdr π with _ | ⟨x,b⟩
  · rw [he] at ha; cases ha
  rw [he] at ha
  dsimp only at ha ⊢
  split at ha
  · rename_i hp
    rw [ite_eq_left hp]
    obtain ⟨a,ha₀,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨s,hs,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨v,h⟩,hr,heq⟩ := Option.map_eq_some_iff.mp ha
    change v = true at heq
    subst v
    refine ⟨x,h,?_⟩
    rw [ha₀, Option.bind_some, hs, Option.bind_some, hr]
    rfl
  · cases ha

theorem terminal_history (o : Option Payload) (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (ha : (Wire.choose o vk c π).runLog L = some true) :
    ∃ d, o = some d ∧ valid d = true ∧ π.size ∈ sizesBC ∧
      ∃ front raw x h, expandFront π = some front ∧ FrontMatches front raw ∧
        isS raw = true ∧ Cert.isB raw = true ∧
        (VBip (schemeBU Φ vk (program d) (Wire.pre (valid d) vk)) (fun _ => .bip224) c raw).runLog L = some true ∧
        ExBip (schemeBU Φ vk (program d) (Wire.pre (valid d) vk)) (fun _ => .bip224) (fun _ x h => (x,h)) c raw L =
          some (x,h) ∧ HdrTapeC (extractorInput c π L).toArray (hdrView P17B x) := by
  obtain ⟨d,hd,hg,hs,f,r,hex,his,hb,-,hm,hraw⟩ := Wire.accepted o Φ L vk c π ha
  obtain ⟨x,h,he⟩ := accepted_history _ _ _ _ _ hraw
  exact ⟨d,hd,hg,hs,f,r,x,h,hex,hm,his,hb,hraw,he,
    hdrTapeBC (sizesBC_ok _ hs).1 hex hm (ExBip_hdrB he).1⟩

-- The deployment-specific Follows, QLen, transcript header and pinned claim
-- arguments are discharged here rather than left to the union proof.
open LeanVM.Protocol.Whir.Sound Lvm6.FD Lvm.Nb
theorem projected_terminal_aux (P : List UInt8 → VerifierProgram Bool)
    (hf : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hq : Wire.QLenAll P) (prog : Wide.Family24) (other : Outside)
    (d : Payload) (Φ : Phases) (vk : Digest)
    {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (he : ExBip (schemeBU Φ vk P (Wire.pre (valid d) vk)) (fun _ => .bip224)
      (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : π.size ∈ sizesBC) (hex : expandFront π = some front) (hm : FrontMatches front raw)
    (hd : W.InDomW c π L) (hb : ¬ BadBip L) (his : isS π = true)
    (ht : ExtB (specInst d (hdrView P17B x)) h ∧ RGB h) :
    joined prog other c π L = some (terminalWit (hdrView P17B x) (pick6 IDB h)) := by
  obtain ⟨⟨hp,-⟩,cl,ma,agree,gw⟩ := ht
  exact joined_terminal prog other Φ vk P (Wire.pre (valid d) vk)
    (hf x) (hq.q x) he hs hex hm hd hb hp ma agree gw his _
    (hdrTapeBC (sizesBC_ok _ hs).1 hex hm (ExBip_hdrB he).1)

theorem projected_terminal (prog : Wide.Family24) (other : Outside)
    (d : Payload) (Φ : Phases) (vk : Digest)
    {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (he : ExBip (schemeBU Φ vk (program d) (Wire.pre (valid d) vk)) (fun _ => .bip224)
      (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : π.size ∈ sizesBC) (hex : expandFront π = some front) (hm : FrontMatches front raw)
    (hd : W.InDomW c π L) (hb : ¬ BadBip L) (his : isS π = true)
    (ht : ExtB (specInst d (hdrView P17B x)) h ∧ RGB h) :
    joined prog other c π L = some (terminalWit (hdrView P17B x) (pick6 IDB h)) := by
  exact projected_terminal_aux (program d) (Wire.follows d) (Wire.qlen d)
    prog other d Φ vk he hs hex hm hd hb his ht

theorem picked {d : Payload} {x : Hdr} {h : List Ev} (ht : ExtB (specInst d x) h) :
    ∃ pB : List E2, pB.length = Ty.phiVarsE ∧ GoodPB (specInst d x) pB (pick6 IDB h) := by
  obtain ⟨hp,q,hq,pB,hlen,good⟩ := ht
  have pick : pick6 IDB h = q := Cert.pick6_eq (I := IDBc) hp hq
  exact ⟨pB, hlen, pick.symm ▸ good⟩

#print axioms accepted_history
#print axioms terminal_history
#print axioms projected_terminal_aux
#print axioms projected_terminal
#print axioms picked
end Lvm6.H19.Linked
