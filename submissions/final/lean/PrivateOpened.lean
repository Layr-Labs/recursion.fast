import PrivateFlow
import PrivateOpening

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

variable {L t : Log}
theorem privateOpened {f : Dispatch} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (demands f)) L).failed = false)
    {x : Hdr} {s : Stack} {stmt : Digest} (low : IsLowB s)
    (valid : Unified.Terminal.liveOk = true) (check : checkedData.1 = true)
    {b : Wire.Cursor} {z : NS} {raw : ByteArray}
    (tr : Trace L raw (privateStart b) z (privateGroups.flatMap code))
    (pending : b.pending.size = 96) (prior : Prior L b.st t)
    (fixed : Fixed f (sampleTest (frontSpec valid check x stmt s low)) L t privateGroups [] (privateStart b))
    {r : Compact.Result × Extra} (cap : Columns14.Internal.capture stmt raw z.acc.reverse = some (r,[]))
    (flag : Lvm6.V.flagB = true)
    (opened : (r.2.combined (r.1.claim x)).dec.Holds 21 s) :
    Shared.PrivateGrid.good x s ∧ stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st s 2501) := by
  exact privateFinish clean live low valid check tr pending prior fixed cap
    (final_opening x flag stmt s raw r opened)

end
end Packed674.BEEP.Grid
