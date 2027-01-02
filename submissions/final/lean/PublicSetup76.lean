import GuardChecks76
import OpeningTrace76Relation
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674
open LeanVM.Parameters Lvm.E2V LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Packed674.BEEP Machine Machine.Future
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Packed674.Unified.Terminal Lvm6.Inner4Ary.Ty2 Lvm6.Whir Basis
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.Node.Dep Lvm6.Node Lvm6.Q
open Trial.Entry.Opening.Trace.Route
open DynamicMatrix.Child
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
open Opening76Domain (Live points primary Events)
open Lvm6.Balanced.Table (Assignment)
attribute [local irreducible] Opening76Domain.keys Opening76Domain.maskLimit
structure ReadyPlan where
  u : Shape.Setup
  checks : Shape.checks u.ly.val = true
  flag : Lvm6.V.flagB = true
  gs : guardInner4All = true
  ks : ksRegAffInner4B = true
private theorem inner_flags (flag : Lvm6.V.flagB = true) :
    guardInner4All = true ∧ ksRegAffInner4B = true := by
  simp only [Lvm6.V.flagB,Bool.and_eq_true] at flag
  exact flag.1.1.1.1.1
def preparePlan (u : Option Shape.Setup) : Option ReadyPlan := do
  let s ← u
  if flag : Lvm6.V.flagB = true then
    if checks : Shape.checks s.ly.val = true then
      return ⟨s,checks,flag,(inner_flags flag).1,(inner_flags flag).2⟩
    else none
  else none
theorem Record76.Valid.ready_relation {p : ReadyPlan}
    {L : Log} {d : Record76 L} {z : Assignment Opening76Domain.keys} {vk c : Digest} {pi : Proof}
    (valid : d.Valid p.u.template vk c pi)
    (S : Submission) (hv : S.V = Vwith (program (some p.u.template))) (hq : S.qV = qVlvm)
    (x : Lvm6.Hdr)
    (live : Live (openingEvents vk x p.flag p.u.template p.u.s p.u.small) L z) :
    Rel (accV (program (some p.u.template)) vk) c (d.witness (points z)) :=
  valid.setup_relation S hv hq p.gs p.ks p.flag
    (Shape.checks_ok _ p.checks _ _ valid.left valid.right)
    (Shape.checks_alias _ p.checks) x live
end Trial.Entry.Public
