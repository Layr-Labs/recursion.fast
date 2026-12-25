import PackedBundle0353

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Subfield32.Fast Lvm6.PhB Lvm6.Tower32
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

theorem frontWitness_replay {x : Hdr} {raw : ByteArray} {tr : List NV}
    {cl : FClaim} {dot : Dot7} (flag : Lvm6.V.flagB = true)
    (ok : frontWitness x raw tr = some ((cl,dot),[])) :
    ∃ c : FClaim, cl = Packed674.Unified.Terminal.Grid.physical c ∧
      replayP (frontProgram x) (tr.map (NV.val raw)) = some (c.dec,[]) := by
  have checked : Packed674.Unified.Terminal.liveOk = true := by
    unfold frontWitness Packed674.Unified.Terminal.Grid.sparseRetained at ok
    exact Packed674.Front.live_guard ok
  obtain ⟨c,eq,fast⟩ := Packed674.Unified.Terminal.Grid.retained_original checked ok
  refine ⟨c,eq,?_⟩
  change frontFast x raw tr = some (c,[]) at fast
  have rel := tw_front x flag checked raw tr
  rw [fast] at rel
  generalize replayP (frontProgram x) (tr.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some e => exact congrArg some (Prod.ext e.1.symm e.2)

end Packed674.BEEP
