import Lvm6AsmSpec
import Lvm6QAccept
import Lvm6FormatP17
set_option autoImplicit false
namespace Lvm6.Node
open RecursionFast Lvm.T Lvm6.Q
abbrev P6:List PE6:=planOf P17
structure ChildOk (Φ:Phases) (vk c:Digest) (tr:Trace) (σ:Sig):Prop where
  link:LinkOk6 P6 c tr
  hdr:ChildHdr6 vk c tr
  pow:PowOK6 P6 tr
  dec:F6 Φ P17 vk (reassemble6 P6 tr) (accOf P17 (reassemble6 P6 tr) tr)=true
  sig:SigOk vk (traceDigest tr) σ=true
def Stmt.hdrOk_of_childHdr6:Prop :=
  ∀ (vk c:Digest) (tr:Trace),LinkOk6 P6 c tr→ChildHdr6 vk c tr →
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17.logN) vk c ((reassemble6 P6 tr).extract 0 (hdrLen P17))=true
def Stmt.isS_of_childHdr6:Prop :=
  ∀ (vk c:Digest) (tr:Trace),LinkOk6 P6 c tr→ChildHdr6 vk c tr→isS (reassemble6 P6 tr)=true
end Lvm6.Node
