import Child76Relation
import Sponge76Wiring
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.T Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
open Capture.Sponge
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
def packetWitness (p : Signed) : Wit :=
  .node (readDigestAt p.π 8) (readDigestAt p.π 40) p p
noncomputable def stackWitness (q : Stack) := packetWitness (stackPacket q)
private theorem from_parse (p : Signed) (h : Header) (eq : parse p.π = some h) :
    Wit.node h.A h.B p p = packetWitness p := by
  unfold parse at eq
  split at eq
  · exact nomatch eq
  · rw [← Option.some.inj eq]
    rfl
theorem output_eq {M : Mem} (f : HeaderFacts76 M sigI4) :
    output M = packetWitness (packet M) :=
  from_parse (packet M) (head76 M) (packet_parse M f).1
attribute [local irreducible] packet stackPacket guardInner4All ksRegAffInner4B
theorem rel_stack {a b : Array Nat} {ly : Lay} {u : Nat → FK} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ha : a.size = 7) (hb : b.size = 4) (guard : guarded a b ly = true)
    (one : u ly.one = 1) (wire : Ty.WiringRelE (DynamicMatrix.Child.child a b) ly u)
    (flag : (memOf ly u).k (pbC+1) = 1)
    (z : Idx → E2) (s : valid z) (ok : aliases ly = true)
    (read : readsScalar z u) (key : digAt (memOf ly u).k sigI4.vk = vk)
    (dig : ∀ l < 4, Capture.stack z (cell l 2487) = (digWordK c l).toBF64)
    (arith : Arithmetic76 (memOf ly u) (head76 (memOf ly u))) :
    Rel (accV (Public.program plan) vk) c (stackWitness (Bridge.unpack z)) := by
  have sat := guarded_sound guard one wire
  have tr := sat.trace flag ha hb
  obtain ⟨facts,node,signed⟩ := authenticated z (stmt := c) sat flag ha hb ok read s dig
  have same := packet_eq z (M := memOf ly u) (cells_of z (ly := ly) (u := u) ok read)
  rw [← same] at signed
  rw [stackWitness,← same,← output_eq facts]
  exact rel (M := memOf ly u) (vk := vk) (c := c) plan S hv hq gs ks tr facts
    (facts.key.trans key) node signed arith
end Trial.Entry.Child76
