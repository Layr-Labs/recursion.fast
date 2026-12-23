-- The message format (`Fmt`) of the deployed `P17T24` scheme (logCap = 2^120 port).
import Lvm6Fmt
import R16K

set_option autoImplicit false

namespace Lvm6.H19

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm6.Ty Lvm6.X Lvm6.X.Wide Lvm6.X.ScheduleChain V.T24N

/-- `P17T24`'s operation list at its own caps and widths: every node segment's caps at `offs3`. -/
theorem fmt_T24 : fmtOk id 8 (V.capOfL Node.R14.P17T24.levs) offs3 false
    (opsOf Node.R14.P17T24.levs (Node.R14.sched6T24 Node.R14.P17T24))
    (V.widths (Node.R14.sched6T24 Node.R14.P17T24)) = true := by
  decide +kernel

/-- **The format of the deployed scheme** under any certificate (no 32-byte segment). -/
noncomputable def fmtT24 (i : Hdr → TyInst6) (vk : Digest) {R : Digest → Wit → Prop}
    (K : KCert (scheme i vk) R) : Scheme.Fmt K :=
  fmtOfOps K offs3 128 offs3_le (by norm_num) (fun _ => id) 8
    (fun _ => opsOf Node.R14.P17T24.levs (Node.R14.sched6T24 Node.R14.P17T24))
    (fun _ => V.widths (Node.R14.sched6T24 Node.R14.P17T24)) (fun _ => false)
    (fun x => prog6_sched24 i vk x) (fun _ _ => rfl) (fun _ => fmt_T24) fun _ h => by cases h

end Lvm6.H19
