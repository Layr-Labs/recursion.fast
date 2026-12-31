import PrivateEvents
import PrivateStart
import PrivateQuota

-- The grid and parent digest follow from the same selected opening.
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid Packed674.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {L : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}
    {token : ByteArray} {vk stmt : Digest}

attribute [local irreducible] JointDomain.Replay.route Table.complete JointDomain.coordinates
  JointDomain.Seed.select recover extend extract Internal.checkedData Unified.Terminal.liveOk

theorem Start.good (h : Start vk stmt token L v π front c w initial last r eq e)
    (entry : TrialRoot (tree 0) L initial.1 j)
    (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    {s : Stack} (hs : s = recover (extend (extract (JointDomain.Seed.select
      (JointDomain.coordinates (Table.complete L u) 0)
      (JointDomain.Seed.rowsBefore L 0 (j.val+1) initial.1) initial.2.toList))))
    (holds : (Internal.frontClaim r front).dec.Holds 21 s) :
    Packed674.Shared.PrivateGrid.good (Internal.headerView front) s ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st s 2501) := by
  let i := JointDomain.primary (Table.complete L u)
  have low : IsLowB s := by rw [hs]; exact low_recovered _
  obtain ⟨t,hist,tr⟩ := h.before.trail h.ver
  rw [target,ite_eq_right (by decide)] at hist
  have prior := prior_of hist tr.len
  have fixed := grid_start h.key h.clean h.seed h.view h.before entry tr i hs low h.live h.matrix
  exact BEEP.Grid.privateOpened
    (f := JointDomain.issue (JointDomain.Replay.route vk).events (Table.complete L u) i)
    h.clean (sel.1 i) low h.live h.matrix h.trace
    (BEEP.TrialProof.seed_run h.seed.source.1 h.seed.source.2).2.2.2 prior fixed h.cap h.flag holds

end
end Packed674.Columns14.SharedChain
