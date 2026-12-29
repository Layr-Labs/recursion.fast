import ProjectedOrigin
import Lvm6UnionBV
namespace Lvm6.ProjectedOrigin
open RecursionFast ProjectedTranscript
def ProjectedGate (P:Log) (q:ByteArray):Prop :=
  ∃ n,gate P q n∧2≤n ∧ ∃ (h st:Digest) (hdr:ByteArray),
    Cert.isBH (Lvm.Replay.bl hdr)=true∧(Lvm.digestBytes h ++ hdr,st)∈P ∧
    ProjectedParser.Extends P st (previous q) (n-2)
theorem ProjectedGate.chain {P:Log} {q:ByteArray} (hg:ProjectedGate P q) :
    select q = .chain:=hg.choose_spec.1.1
end Lvm6.ProjectedOrigin
