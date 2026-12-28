import PrivateCapture
import PackedBundle0362

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open Packed674.Shared.PrivateGrid Packed674.Columns14.Internal
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def privateGroups : List Group :=
  (Columns14.Internal.schedule.flatMap atoms).foldr addAtom []

theorem privateGrouped : Columns14.Internal.schedule.flatMap atoms = privateGroups.flatMap code := by decide +kernel
theorem privateDraws : (privateGroups.map width).sum = 120 := by decide +kernel
theorem privateOk : privateGroups.all (fun g => !g.1.isEmpty && g.1.all (· != 0)) := by decide +kernel
theorem privateAligned : privateGroups.all (fun g => decide (g.1.sum % 8 = 0)) := by decide +kernel

def privateStart (b : Wire.Cursor) : NS := ⟨120,b.pending,b.st,[],[],[],0⟩

theorem privateReplay {stmt : Digest} {raw : ByteArray} {ns : List NV}
    {r : Compact.Result × Extra} (valid : Unified.Terminal.liveOk = true)
    (cap : Columns14.Internal.capture stmt raw ns = some (r,[])) :
    ∃ e, captured stmt raw r e ∧ replayP front (ns.map (NV.val raw)) = some (e,[]) := by
  have rel := capture_twin stmt valid raw ns
  rw [cap] at rel
  generalize replayP front (ns.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some h => exact ⟨z.1,h.1,congrArg some (Prod.ext rfl h.2)⟩

variable {L t : Log}
theorem privateFinish {f : Dispatch} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (demands f)) L).failed = false)
    {x : Hdr} {s : Stack} {stmt : Digest} (low : IsLowB s)
    (valid : Unified.Terminal.liveOk = true) (check : checkedData.1 = true)
    {b : Wire.Cursor} {z : NS} {raw : ByteArray}
    (tr : Trace L raw (privateStart b) z (privateGroups.flatMap code))
    (pending : b.pending.size = 96) (prior : Prior L b.st t)
    (fixed : Fixed f (sampleTest (frontSpec valid check x stmt s low)) L t privateGroups [] (privateStart b))
    {r : Compact.Result × Extra} (cap : Columns14.Internal.capture stmt raw z.acc.reverse = some (r,[]))
    (holds : ∀ e, captured stmt raw r e → Shape e.p → e.holds x stmt s) :
    Shared.PrivateGrid.good x s ∧ stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st s 2501) := by
  obtain ⟨e,eq,rep⟩ := privateReplay valid cap
  by_contra bad
  let S := frontSpec valid check x stmt s low
  have simple : ∀ a ∈ z.acc.reverse, simpleNV a :=
    fun a ha => tr.simple (by simp [privateStart]) a (List.mem_reverse.mp ha)
  obtain ⟨hr,he⟩ := reach_simple front raw e _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V initial (evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd =>
      (S.post hr he hd).2 (holds e eq (S.post hr he hd).1)))
  have startV : S.V initial [] = 0 := le_bot_iff.mp (S.start_V initial bad)
  have miss := flow S clean live tr privateOk privateAligned (by change b.pending.size % 8 = 0; rw [pending]) fixed prior .nil
    (show S.V initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show front.after (evs raw z) ≠ none from he ▸ by simp)
  exact miss endV

end
end Packed674.BEEP.Grid
