import Child76Replay
import Sponge76Execution
import OpeningTrace76Past
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.T Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192
def output (M : Mem) : Wit := .node (head76 M).A (head76 M).B (packet M) (packet M)
attribute [local irreducible] packet Replay.replay76 guardInner4All ksRegAffInner4B
theorem rel {M : Mem} {a b : Array Nat} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (tr : Trace M a b) (facts : HeaderFacts76 M sigI4)
    (key : (head76 M).vk = vk)
    (statement : c = nodeStmt (head76 M).A (head76 M).B)
    (signed : SigOk (head76 M).vk (traceDigest (packet M).tr) (packet M).σ = true)
    (arith : Arithmetic76 M (head76 M)) :
    Rel (accV (Public.program plan) vk) c (output M) := by
  obtain ⟨len,cap⟩ := packet_bounds M
  have eq := acc_eq (Public.program plan) S hv hq
  rw [← eq,statement,← key,output]
  refine (signed_child true (Public.select plan) S hv (head76 M) (packet M) (packet_parse M facts).1).mpr
    ⟨?_,?_,cap,signed,packet_replay gs ks tr facts arith⟩
  · rw [packet_size]; decide
  · rw [len,hq]; decide
open Capture.Sponge in
theorem rel_of_wiring {a b : Array Nat} {ly : Lay} {u : Nat → FK} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ha : a.size = 7) (hb : b.size = 4) (guard : guarded a b ly = true)
    (one : u ly.one = 1) (wire : Ty.WiringRelE (DynamicMatrix.Child.child a b) ly u)
    (flag : (memOf ly u).k (pbC+1) = 1)
    (z : Idx → E2) (s : valid z) (w : SignatureWiring z (memOf ly u).k)
    (hw : StreamWiring z (memOf ly u)) (key : digAt (memOf ly u).k sigI4.vk = vk)
    (state : c = stDigest (rowState z 2487))
    (arith : Arithmetic76 (memOf ly u) (head76 (memOf ly u))) :
    Rel (accV (Public.program plan) vk) c (output (memOf ly u)) := by
  have sat := guarded_sound guard one wire
  have tr := sat.trace flag ha hb
  obtain ⟨facts,node,signed⟩ := authenticate_of_cells z sat flag ha hb s w hw
  exact rel (M := memOf ly u) (vk := vk) (c := c) plan S hv hq gs ks tr facts (facts.key.trans key) (state.trans node) signed arith
end Trial.Entry.Child76
