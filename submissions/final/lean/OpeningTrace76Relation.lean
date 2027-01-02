import LiveCertificate76
import SingleHidden76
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
variable {L : Log} {d : Record76 L} {z : Assignment Opening76Domain.keys}
    {vk c : Digest} {pi : Proof} {t : Checked}
noncomputable def openingEvents (vk : Digest) (x : Lvm6.Hdr) (flag : Lvm6.V.flagB = true)
    (t : Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool) : Events :=
  scheduled vk t.val (Opening76Domain.gridSource vk x flag t s small)
theorem Record76.Valid.scheduled_relation
    (valid : d.Valid t vk c pi)
    (S : Submission) (hv : S.V = Vwith (program (some t))) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (flag : Lvm6.V.flagB = true)
    (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small d.p.left d.p.right)
    (guard : Child76.guarded d.p.left d.p.right ly.val.val = true)
    (ok : aliases ly.val.val = true) (slots_ok : Child76.Refine.SlotsOk ly.val.val)
    (x : Lvm6.Hdr)
    (prepared : DynamicMatrix.Child.ready s t.val small d.p.left d.p.right = some ly)
    (live : Live (openingEvents vk x flag t s small) L z) :
    Rel (accV (program (some t)) vk) c (d.witness (points z)) := by
  let grid := Opening76Domain.gridSource vk x flag t s small
  let rest := Opening76Domain.seedEvents
    (Opening76Domain.switchEvents vk t.val (roundEvents (Opening.Trace.Route.tests vk t.val)))
  refine valid.relation live S hv hq gs ks flag s small ly guard ok slots_ok x ?_ ?_ ?_
  · intro hist len prior
    exact Opening76Domain.fixed vk x flag t s small (u := z) (i := primary z) (rest := rest)
      live.safe.clean valid.prefixOk valid.root₀.atRoot ly prepared len prior
  · exact Opening76Domain.first_fixed vk x flag t s small (u := z) (i := primary z) (rest := rest)
  · exact issued grid valid live
theorem Record76.Valid.setup_relation {u : Shape.Setup}
    (valid : d.Valid u.template vk c pi)
    (S : Submission) (hv : S.V = Vwith (program (some u.template))) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (flag : Lvm6.V.flagB = true)
    (guard : Child76.guarded d.p.left d.p.right u.ly.val = true)
    (ok : aliases u.ly.val = true) (x : Lvm6.Hdr)
    (live : Live (openingEvents vk x flag u.template u.s u.small) L z) :
    Rel (accV (program (some u.template)) vk) c (d.witness (points z)) :=
  valid.scheduled_relation S hv hq gs ks flag u.s u.small ⟨u.ly,valid.left,valid.right⟩
    guard ok u.checked_slots.2 x (u.ready_eq _ _ valid.left valid.right) live
end Trial.Entry.Public
