-- From an accepted H19 transcript to the projected terminal extraction.
-- Integration of R15Pick with #229's truncated FS and subfield soundness argument.
import R16Join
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


open RecursionFast Lvm Lvm.Loop Lvm.Typed Lvm.Loop.Build Lvm.Har LeanVM.Protocol LeanVM.Parameters
open Lvm6.Node.R14 Lvm6.Node.Mb Lvm6.Node.Dep Lvm6.Ty
open Lvm6.H19.Terminal
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.FD Lvm.Nb

def BothRows (d : Payload) (x : Hdr) (pB : List E2) (q : Stack) : Prop :=
  ∀ t < 2, OkAt (ctxOf d.ti.Q)
    (Lvm6.Node.memTi d.ti L6 (PhB.pwOfB d.ti (PhB.pwAOf d.ti x)
      (PhB.pwBOf d.ti x pB) pB t) (toPair24 (view page t q)))
    (famQ24 d.lay d.ti.mbT) ⟨nK,0⟩

theorem selected_rows {d : Payload} (ho : actual = some d) (hv : valid d = true)
    {x : Hdr} {h : List Ev} (ht : ExtB (specInst d x) h) :
    ∃ pB : List E2, pB.length = phiVarsE ∧ GoodPB (specInst d x) pB (pick6 IDB h)
      ∧ BothRows d x pB (pick6 IDB h) := by
  obtain ⟨pB,hlen,hgood⟩ := picked ht
  obtain ⟨ha,hb,-⟩ := Fold.parts hv
  obtain ⟨hτ,hw⟩ := hgood.2.1
  exact ⟨pB,hlen,hgood,Copies.both_copies ho ha hb _ _ _ _ _ hτ hw⟩

theorem terminal_complete (prog : Wide.Family24) (other : Outside)
    (d : Payload) (ho : actual = some d) (hv : valid d = true) (Φ : Phases) (vk : RecursionFast.Digest)
    {c : RecursionFast.Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (he : ExBip (schemeBU Φ vk (program d) (Wire.pre (valid d) vk)) (fun _ => .bip224)
      (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : π.size ∈ sizesBC) (hex : expandFront π = some front) (hm : FrontMatches front raw)
    (hd : W.InDomW c π L) (hb : ¬ BadBip L) (his : isS π = true)
    (hr : (program d x).Reachable h) (ha : (program d x).after h = some (.ret true))
    (hD : (Wire.terminalSpec d hv x).D [] h) :
    joined prog other c π L = some (terminalWit (hdrView P17B x) (pick6 IDB h)) ∧
    ∃ pB : List E2, pB.length = phiVarsE ∧ GoodPB (specInst d (hdrView P17B x)) pB (pick6 IDB h)
      ∧ BothRows d (hdrView P17B x) pB (pick6 IDB h) := by
  have ht := (Wire.terminalSpec d hv x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨projected_terminal prog other d Φ vk he hs hex hm hd hb his ht,
    selected_rows ho hv ht.1⟩

#print axioms selected_rows
#print axioms terminal_complete
end Lvm6.H19.Linked
